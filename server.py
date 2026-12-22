"""Single-instance Sportathon pilot. Run with Python 3.11+."""
import base64
import hashlib
import hmac
import itertools
import json
import os
import re
import secrets
import sqlite3
import time
from datetime import datetime, timedelta
from http.cookies import SimpleCookie
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CONFIG = json.loads(Path(os.getenv('SPORTATHON_CONFIG', ROOT/'event.json')).read_text())
DB = Path(os.getenv('SPORTATHON_DB', ROOT/'data'/'sportathon.sqlite'))
DB.parent.mkdir(parents=True, exist_ok=True)
ADMIN = os.getenv('SPORTATHON_ADMIN_CODE', '')
SECURE = os.getenv('SPORTATHON_SECURE_COOKIE', '0') == '1'
COOKIE = '__Host-sportathon' if SECURE else 'sportathon'
FORMATS = [
    ('Chess', 'Indoor', 1, 'Individual'),
    *[('Carrom', 'Indoor', size, fmt) for size, fmt in [(1, 'Men’s Singles'), (1, 'Women’s Singles'), (2, 'Mixed Doubles')]],
    *[('Table Tennis', 'Indoor', size, fmt) for size, fmt in [(1, 'Men’s Singles'), (1, 'Women’s Singles'), (2, 'Men’s Doubles'), (2, 'Women’s Doubles'), (2, 'Mixed Doubles')]],
    *[(name, 'Outdoor', 6, 'Mixed Team') for name in ['Box Cricket', 'Futsal', 'Volleyball', 'Tug of War', 'Kho-Kho']],
    ('Basketball', 'Outdoor', 6, 'Modified Team'),
    ('Badminton', 'Outdoor', 2, 'Doubles'),
]
HTML = (ROOT/'index.html').read_bytes()
INLINE_SCRIPT = HTML.split(b'<script>', 1)[1].split(b'</script>', 1)[0]
SCRIPT_HASH = base64.b64encode(hashlib.sha256(INLINE_SCRIPT).digest()).decode()
INITIAL = dict(people={}, teams={}, requests={}, tickets={}, fixtures=[], sessions={}, stage='open')
STAGES = {'open': ['lock-entries'], 'locked': ['generate-fixtures'], 'draft': ['validate-conflicts'],
          'validated': ['approve-fixtures'], 'approved': ['publish-fixtures'], 'published': []}


def validate(ok, message):
    if not ok:
        raise ValueError(message)


def uid():
    return secrets.token_hex(12)


def digest(value):
    return hashlib.sha256(value.encode()).hexdigest()


def text(body, key, limit):
    value = body.get(key)
    validate(isinstance(value, str) and 0 < len(value.strip()) <= limit, f'Check the {key} field.')
    return value.strip()


def games(location):
    disabled = CONFIG['disabled_by_location'].get(location, [])
    return [dict(id=str(n), name=name, category=kind, size=size, format=fmt,
                 available=bool(location) and name != 'Badminton' and name not in disabled and str(n) not in disabled,
                 composition='At least one woman' if fmt == 'Mixed Team' else fmt,
                 deadline=CONFIG['deadline'], rules=CONFIG['rulebook'])
            for n, (name, kind, size, fmt) in enumerate(FORMATS, 1)]


def session(state, user=None, admin=False):
    token = secrets.token_urlsafe(32)
    now = time.time()
    state['sessions'] = {key: value for key, value in state['sessions'].items() if value['until'] > now}
    state['sessions'][digest(token)] = dict(user=user, admin=admin, until=now + 30*86400)
    return token


def registered(person, game):
    return any(e['id'] == game for e in person.get('entries', []))


def same_pool(a, b):
    return a['location'] == b['location'] and a['lob'] == b['lob']


def rostered(state, person, game):
    return sum(person['id'] in t['members'] and t['game'] == game for t in state['teams'].values())


def capacity(state, person, game):
    name, kind, size, fmt = FORMATS[int(game)-1]
    return rostered(state, person, game) < (2 if kind == 'Outdoor' and size == 6 and person['woman'] else 1)


def open_roster(team):
    return len(team['members']) < FORMATS[int(team['game'])-1][2]


def roster_ready(state, team):
    _, _, size, fmt = FORMATS[int(team['game'])-1]
    members = [state['people'][m] for m in team['members']]
    women = sum(m['woman'] for m in members)
    return len(members) == size and (fmt != 'Mixed Team' or women >= 1) and (fmt != 'Mixed Doubles' or women == 1)


def eligible(state, candidate, team):
    return bool(candidate and same_pool(candidate, team) and registered(candidate, team['game'])
                and candidate['id'] not in team['members'] and open_roster(team)
                and capacity(state, candidate, team['game']))


def team_view(state, t, person):
    mine = person['id'] in t['members']
    can_nominate = mine and roster_ready(state, t) and not t.get('captain') and not t.get('nominee')
    nominee = t.get('nominee')
    nominees = []
    if nominee:
        if not t['accepted']:
            actions = ['accept-nomination'] if person['id'] == nominee else []
            label = 'Awaiting nominee acceptance'
        else:
            actions = ['vote-captain'] if person['id'] not in t['votes'] and not t.get('captain') else []
            label = f"{len(t['votes'])} approval(s)"
        nominees.append(dict(id=t['id'], name=state['people'][nominee]['name'], status=label, actions=actions))
    status = 'Participation Confirmed' if t.get('approved') else 'Awaiting Organizer Approval' if t.get('captain') else 'Captain Selection Pending' if roster_ready(state, t) else 'Team Formation in Progress'
    actions = ['invite-player'] if person['id'] == t['owner'] and open_roster(t) else []
    if can_nominate:
        actions.append('nominate-self')
    return dict(id=t['id'], name=t['name'], game=t['game'], status=status,
                captain=state['people'].get(t.get('captain'), {}).get('name'),
                members=[dict(id=m, name=state['people'][m]['name']) for m in t['members']],
                actions=actions, nominees=nominees)


def bootstrap(state, ident):
    people, teams = state['people'], state['teams']
    p = people.get(ident.get('user'))
    location = p['location'] if p else ''
    published = state['fixtures'] if state['stage'] == 'published' else []
    def public_fixture(match):
        return {key: value for key, value in match.items() if key not in ('members', 'start_iso', 'end_iso', 'report_iso', 'loc', 'lob_a', 'lob_b')}
    def participant_fixtures():
        return [public_fixture(m) for m in published if p and p['id'] in m['members']]
    nominators = [person for person in people.values() if person.get('entries')]
    counts = {loc: sum(person['location'] == loc for person in nominators) for loc in CONFIG['locations']}
    result = dict(locations=CONFIG['locations'], lobs=CONFIG['lobs'], games=games(location),
                  rulebook=CONFIG['rulebook'], outdoorException=location in CONFIG['outdoor_exceptions'],
                  dashboard=dict(deadline=CONFIG['deadline'], locationRegistrations=counts, lobCount=len({x['lob'] for x in nominators}), teamCount=len(teams),
                                 announcements=[dict(title='Self-entered registration', text='Employee details are entered directly and are subject to organizer review.')]),
                  fixtures=[public_fixture(m) for m in published] if p or ident.get('admin') else [], myFixtures=participant_fixtures(),
                  brackets=[], standings=standings(published))
    if p:
        result['profile'] = {k: p[k] for k in ('id','name','sapId','email','location','lob','serviceLine')}
        if p.get('entries'):
            result['registration'] = dict(entries=p['entries'])
        result['teams'] = [team_view(state, t, p) for t in teams.values() if p['id'] in t['members']]
        result['openTeams'] = [dict(id=t['id'], name=t['name'], game=t['game'], status='Seeking players') for t in teams.values() if eligible(state,p,t)]
        result['players'] = [
            dict(id=q['id'], name=q['name'], location=q['location'], lob=q['lob'], game=e['id'])
            for q in people.values() if q['discoverable'] and q['id'] != p['id'] and same_pool(p,q)
            for e in q.get('entries', []) if registered(p,e['id']) and capacity(state,q,e['id'])
        ]
        result['notifications'] = [
            dict(id=r['id'], title=r['title'], text=r['status'], actions=['accept-request','decline-request'] if r['status']=='Pending' else [])
            for r in state['requests'].values() if r['to']==p['id']
        ]
        result['myResults'] = [dict(title=m['a']+' vs '+m['b'], text=m['result']) for m in published if m.get('result') and p['id'] in m['members']]
        result['tickets'] = [dict(id=t['id'], category=t['category'], status=t['status']) for t in state['tickets'].values() if t['owner']==p['id']]
    if ident.get('admin'):
        result['organizer'] = dict(
            fixtureStatus=state['stage'].title(), actions=STAGES[state['stage']],
            draftFixtures=[public_fixture(m) for m in state['fixtures']] if state['stage']!='published' else [],
            metrics={'Profiles':len(people),'Nominations':len(nominators),'Teams':len(teams)},
            publishedFixtures=[public_fixture(m) for m in published],
            records=[dict(id=t['id'],title=t['name'],description=t['location']+' / '+t['lob']+' · captain selected',actions=['approve-team'])
                     for t in teams.values() if t.get('captain') and not t.get('approved')]
                    + [dict(id=t['id'], title=t['category'], description=t['description'], actions=['close-ticket'])
                       for t in state['tickets'].values() if t['status']=='Open'])
    return result


def standings(fixtures):
    rows = {}
    for m in fixtures:
        if not m.get('winner'):
            continue
        for side in ('a','b'):
            for scope, location, sport in [('Overall','',''),('Location',m['loc'],''),('Game',m['loc'],m['sport'])]:
                lob = m['lob_'+side]
                key = (scope,location,sport,lob)
                row = rows.setdefault(key,dict(scope=scope,location=location,game=sport,lob=lob,played=0,wins=0))
                row['played'] += 1
                row['wins'] += int(m['winner']==side)
    # Display outcomes while the championship formula is pending.
    return sorted(rows.values(), key=lambda r: (r['scope'],r['location'],r['game'],-r['wins'],r['lob']))


def make_fixtures(state):
    pools = {}
    for t in state['teams'].values():
        if t.get('approved'):
            pools.setdefault((t['location'],t['game']),[]).append(dict(t))
    for p in state['people'].values():
        for entry in p.get('entries', []):
            if FORMATS[int(entry['id'])-1][2]==1:
                pools.setdefault((p['location'],entry['id']),[]).append(dict(name=p['name'],lob=p['lob'],members=[p['id']]))
    draft = []
    used_slots = set()
    for (loc, game), entrants in sorted(pools.items()):
        sport = FORMATS[int(game)-1][0]
        for a,b in sorted(itertools.combinations(entrants,2), key=lambda pair: pair[0]['lob']==pair[1]['lob']):
            members = a['members']+b['members']
            validate(len(set(members)) == len(members), f'{sport}, {loc}: competing rosters share a player. Resolve the rosters before scheduling.')
            for i, slot in enumerate(CONFIG['fixture_slots']):
                if i in used_slots or slot['location']!=loc or sport not in slot['sports']:
                    continue
                start = datetime.fromisoformat(slot['start'])
                finish = datetime.fromisoformat(slot['end'])
                report = start-timedelta(minutes=15)
                venue = slot['venue']
                if any(report < datetime.fromisoformat(m['end_iso']) and datetime.fromisoformat(m['report_iso']) < finish
                       and (set(members).intersection(m['members']) or (m['loc']==loc and m['venue']==venue)) for m in draft):
                    continue
                used_slots.add(i)
                draft.append(dict(id=uid(),a=a['name'],b=b['name'],loc=loc,lob_a=a['lob'],lob_b=b['lob'],sport=sport,round='Round robin',
                                  date=start.date().isoformat(),start=start.strftime('%H:%M'),report=report.strftime('%H:%M'),venue=venue,
                                  start_iso=start.isoformat(),report_iso=report.isoformat(),end_iso=finish.isoformat(),
                                  members=members,status='Draft',rules=CONFIG['rulebook']))
                break
            else:
                raise ValueError(f'No conflict-free slot for {sport} in {loc}. Add approved venue slots first.')
    validate(draft,'No eligible opponents yet. Approve teams and check the location and game pools.')
    return draft


def command(s, ident, b):
    action = b.get('action')
    people, teams = s['people'], s['teams']
    p = people.get(ident.get('user'))
    admin = ident.get('admin')
    deadline = CONFIG['deadline']
    registration_open = s['stage']=='open' and (not deadline or datetime.now().astimezone() < datetime.fromisoformat(deadline))
    if action == 'sign-out':
        s['sessions'].pop(ident.get('session_key'),None)
        return {'message':'Signed out.'}, ''
    if action == 'register-profile':
        validate(registration_open and not p, 'Registration is closed or these details have already been saved.')
        email = text(b,'email',150).lower()
        sap = text(b,'sapId',30).upper()
        validate(re.fullmatch(r'[A-Z0-9-]{2,30}',sap), 'Enter a valid SAP ID.')
        validate(re.fullmatch(r'[^\s@]+@[^\s@]+',email) and email.split('@')[-1] in CONFIG['email_domains'], 'Enter your HCLTech work email.')
        validate(not any(x['email']==email or x['sapId']==sap for x in people.values()), 'These details are already registered. Use your private return code or contact the organizer.')
        validate(b.get('location') in CONFIG['locations'] and b.get('lob') in CONFIG['lobs'], 'Select your location and LoB.')
        code = secrets.token_urlsafe(24)
        key = uid()
        people[key] = dict(id=key, name=text(b,'name',100), email=email, sapId=sap, location=b['location'], lob=b['lob'],
                           serviceLine=text(b,'serviceLine',100), discoverable=b.get('discoverable')=='on', woman=b.get('woman')=='on', recovery=digest(code))
        return {'message':'Employee details saved. Copy this private return code to resume later: '+code}, session(s,key,admin)
    if action == 'resume':
        code = digest(text(b,'code',100))
        found = next((x for x in people.values() if hmac.compare_digest(x['recovery'],code)),None)
        validate(found, 'Return code not recognized.')
        return {'message':'Registration restored.'}, session(s,found['id'],admin)
    if action == 'organizer-login':
        validate(len(ADMIN)>=24 and hmac.compare_digest(ADMIN,text(b,'code',200)), 'Organizer access code not recognized.')
        return {'message':'Organizer access enabled.'}, session(s,ident.get('user'),True)
    if action in {'approve-team','close-ticket','record-result'} or action in {a for items in STAGES.values() for a in items}:
        validate(admin,'Organizer access required.')
        if action == 'approve-team':
            team = teams.get(b.get('id'))
            validate(team and team.get('captain') and roster_ready(s,team) and s['stage'] in ('open','locked'),'Team is unavailable or ineligible.')
            team['approved'] = True
        elif action == 'close-ticket':
            ticket = s['tickets'].get(b.get('id'))
            validate(ticket,'Ticket unavailable.')
            ticket['status'] = 'Closed'
        elif action == 'record-result':
            match = next((m for m in s['fixtures'] if m['id']==b.get('matchId')),None)
            validate(s['stage']=='published' and match and b.get('winner') in ('a','b'),'Select a published match and winner.')
            match.update(winner=b['winner'], result=text(b,'result',300), status='Result recorded')
        else:
            validate(action in STAGES[s['stage']], 'This fixture step is unavailable.')
            if action == 'generate-fixtures':
                validate(not any(t.get('captain') and not t.get('approved') for t in teams.values()),'Review teams awaiting approval before generation.')
                s['fixtures'] = make_fixtures(s)
            if action == 'publish-fixtures':
                for m in s['fixtures']:
                    m['status'] = 'Published'
            s['stage'] = {'lock-entries':'locked','generate-fixtures':'draft','validate-conflicts':'validated','approve-fixtures':'approved','publish-fixtures':'published'}[action]
        return {'message':'Organizer action saved.'}, None
    validate(p,'Enter your employee details first.')
    pid = p['id']
    game = b.get('game')
    t = teams.get(b.get('id'))
    if action in ('register','create-team','invite-player','join-team','accept-request','nominate-self','nominate-member','accept-nomination','vote-captain'):
        validate(s['stage']=='open','Entries are locked.')
    if action == 'register':
        validate(registration_open and not p.get('entries'), 'Nominations are closed or already submitted.')
        entries = b.get('entries')
        catalog = {g['id']:g for g in games(p['location']) if g['available']}
        validate(b.get('accept') is True and isinstance(entries,list) and len(entries)<=4 and all(isinstance(e,dict) and isinstance(e.get('id'),str) and e['id'] in catalog for e in entries),'Check the game choices and accept the rules.')
        ids = {e['id'] for e in entries}
        indoor = sum(catalog[g]['category']=='Indoor' for g in ids)
        outdoor = len(ids)-indoor
        validate(len(ids)==len(entries) and 1<=indoor<=2 and (0 if p['location'] in CONFIG['outdoor_exceptions'] else 1)<=outdoor<=2,'Choose the required number of unique indoor and outdoor games.')
        p['entries'] = [dict(id=e['id'], preference=text(e,'preference',60), status='Registered' if catalog[e['id']]['size']==1 else 'Looking for Team') for e in entries]
    elif action == 'create-team':
        validate(registered(p,game) and FORMATS[int(game)-1][2]>1 and capacity(s,p,game),'This format is unavailable or your roster limit is reached.')
        key = uid()
        teams[key] = dict(id=key,game=game,location=p['location'],lob=p['lob'],name=text(b,'name',64),owner=pid,members=[pid])
    elif action in ('invite-player','join-team','connect'):
        target = people.get(b.get('id'))
        request_team = t
        if action == 'invite-player':
            request_team = teams.get(b.get('teamId'))
            validate(request_team and request_team['owner']==pid and target and target['discoverable'] and eligible(s,target,request_team),'Player or team is unavailable.')
        if action == 'join-team':
            validate(t and eligible(s,p,t),'You are ineligible to join this team.')
            target = people[t['owner']]
        if action == 'connect':
            validate(target and target['id']!=pid and target['discoverable'] and same_pool(p,target) and registered(p,game) and registered(target,game),'Player is unavailable.')
        other = target['id']
        tid = request_team['id'] if request_team else None
        validate(not any(r['kind']==action and r['from']==pid and r['to']==other and r['team']==tid and r['status']=='Pending' for r in s['requests'].values()), 'A matching request is already pending.')
        key = uid()
        s['requests'][key] = dict(id=key,kind=action,team=tid, title=p['name']+' · '+action.replace('-',' '), status='Pending', **{'from':pid,'to':other})
    elif action in ('accept-request','decline-request'):
        r = s['requests'].get(b.get('id'))
        validate(r and r['to']==pid and r['status']=='Pending','Request unavailable.')
        if action=='accept-request' and r['kind']!='connect':
            team = teams.get(r['team'])
            candidate = p if r['kind']=='invite-player' else people[r['from']]
            validate(team and eligible(s,candidate,team),'Roster or player is no longer eligible.')
            proposed = {**team,'members':team['members']+[candidate['id']]}
            validate(open_roster(proposed) or roster_ready(s,proposed),'The last roster place must satisfy the game composition rule.')
            team['members'].append(candidate['id'])
        r['status'] = 'Accepted' if action=='accept-request' else 'Declined'
    elif action in ('nominate-self','nominate-member','accept-nomination','vote-captain'):
        team = t if action!='nominate-member' else teams.get(b.get('teamId'))
        validate(team and pid in team['members'] and roster_ready(s,team) and not team.get('captain'),'Team is ineligible for captain selection.')
        if action.startswith('nominate'):
            nominee = pid if action=='nominate-self' else b.get('memberId')
            validate(not team.get('nominee') and nominee in team['members'],'A nomination already exists or the player is unavailable.')
            team.update(nominee=nominee,accepted=nominee==pid,votes=[])
        elif action=='accept-nomination':
            validate(team.get('nominee')==pid and not team['accepted'],'Nomination unavailable.')
            team['accepted']=True
        else:
            validate(team.get('accepted') and pid not in team['votes'],'Voting is unavailable.')
            team['votes'].append(pid)
            if len(team['votes'])>len(team['members'])/2:
                team['captain']=team['nominee']
    elif action == 'open-ticket':
        key=uid()
        s['tickets'][key]=dict(id=key,owner=pid,category=text(b,'category',60),description=text(b,'description',1500),status='Open')
    else:
        raise ValueError('Action unavailable.')
    return {'message':'Saved.'}, None


class Handler(BaseHTTPRequestHandler):
    def send_data(self, status, body, content_type, token=None):
        self.send_response(status)
        self.send_header('Content-Type',content_type)
        self.send_header('Content-Length',str(len(body)))
        self.send_header('Cache-Control','no-store')
        self.send_header('X-Content-Type-Options','nosniff')
        self.send_header('Content-Security-Policy',f"default-src 'self'; script-src 'sha256-{SCRIPT_HASH}'; style-src 'self' 'unsafe-inline'; img-src 'self' data:; frame-ancestors 'none'; base-uri 'none'")
        if token is not None:
            ttl = 2592000 if token else 0
            self.send_header('Set-Cookie', f'{COOKIE}={token}; Path=/; Max-Age={ttl}; HttpOnly; SameSite=Strict'+('; Secure' if SECURE else ''))
        self.end_headers()
        self.wfile.write(body)

    def api(self, post):
        token = None
        try:
            with sqlite3.connect(DB,timeout=15) as database:
                database.execute('BEGIN IMMEDIATE' if post else 'BEGIN')
                s = json.loads(database.execute('SELECT value FROM state WHERE id=1').fetchone()[0])
                cookies=SimpleCookie(self.headers.get('Cookie',''))
                item=cookies.get(COOKIE)
                ident=s['sessions'].get(digest(item.value),{}) if item else {}
                if ident.get('until',0)<=time.time():
                    ident={}
                else:
                    ident={**ident,'session_key':digest(item.value)}
                if post:
                    validate(self.headers.get('Sec-Fetch-Site') in (None,'same-origin') and self.headers.get_content_type()=='application/json','Unsupported request.')
                    size=int(self.headers.get('Content-Length','0'))
                    validate(0<size<=16000,'Invalid request size.')
                    b=json.loads(self.rfile.read(size))
                    validate(isinstance(b,dict),'Invalid request.')
                    data,token=command(s,ident,b)
                    database.execute('UPDATE state SET value=? WHERE id=1',(json.dumps(s),))
                else:
                    data=bootstrap(s,ident)
            status=200
        except (ValueError,TypeError,json.JSONDecodeError) as error:
            data,status={'message':str(error) or 'Invalid request.'},400
        except Exception:
            self.log_error('Sportathon could not process a request.')
            data,status={'message':'Sportathon could not complete this request.'},500
        self.send_data(status,json.dumps(data).encode(),'application/json; charset=utf-8',token)

    def do_GET(self):
        if self.path=='/api/bootstrap':
            self.api(False)
            return
        if self.path in ('/', '/index.html'):
            self.send_data(200,HTML,'text/html; charset=utf-8')
            return
        self.send_error(404)

    def do_POST(self):
        if self.path=='/api/commands':
            self.api(True)
        else:
            self.send_error(404)


if __name__=='__main__':
    with sqlite3.connect(DB) as database:
        database.execute('PRAGMA journal_mode=WAL')
        database.execute('CREATE TABLE IF NOT EXISTS state (id INTEGER PRIMARY KEY, value TEXT NOT NULL)')
        database.execute('INSERT OR IGNORE INTO state VALUES (1,?)',(json.dumps(INITIAL),))
    host = os.getenv('SPORTATHON_HOST','127.0.0.1')
    port = int(os.getenv('PORT','8000'))
    with ThreadingHTTPServer((host,port),Handler) as server:
        print(f'Sportathon listening on {host}:{port}',flush=True)
        server.serve_forever()
