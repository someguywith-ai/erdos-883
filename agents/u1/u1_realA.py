#!/usr/bin/env python3
"""U1 real-A test of the strip construction (O3 PROOFS.md A.4-A.5), written from the proof text.

For each n, build adversarial A with r = k-1 (all deletions in T, D = 0) or small D, k <= q,
run the strip strategy literally (u* = cert-heaviest, j = min(k, m+1), TU/UU/fallback shape,
grid kappa_U, kappa_T, base = top N_U / N_T, extras as one run), and try to complete a real
C_{2m+1} by bipartite matching of connectors. Every produced cycle is verified independently.

usage: u1_realA.py NLO NHI STEP [seed]
"""
import sys, random, math
from fractions import Fraction as Fr
from math import gcd

G = Fr(1, 200)
PR31 = [5, 7, 11, 13, 17, 19, 23, 29, 31]

def primes5(x):
    ps = []; p = 5
    y = x
    while y % 2 == 0: y //= 2
    while y % 3 == 0: y //= 3
    d = 5
    while d * d <= y:
        if y % d == 0:
            ps.append(d)
            while y % d == 0: y //= d
        d += 2
    if y > 1: ps.append(y)
    return ps

def rho(x):
    r = 1.0
    for p in primes5(x): r *= 1 - 1 / p
    return r

def cert(x):
    big = 1.0; small = 1.0
    for p in primes5(x):
        if p <= 31: small *= 1 - 1 / p
        else: big *= 1 - 1 / p
    if big < 0.9: return 0.5
    return max(0.5, 0.9 * small)

def interleave(asc):
    """asc ascending; heavy/light path H1 L1 H2 L2 ... (H1 = heaviest)."""
    N = len(asc); out = []
    lo, hi = 0, N - 1
    while lo <= hi:
        out.append(asc[hi]); hi -= 1
        if lo <= hi: out.append(asc[lo]); lo += 1
    return out

def hopcroft_karp(adj, nleft):
    INF = 10**9
    matchL = [-1] * nleft; matchR = {}
    def bfs():
        from collections import deque
        dist = [INF] * nleft; dq = deque()
        for u in range(nleft):
            if matchL[u] == -1: dist[u] = 0; dq.append(u)
        found = False
        while dq:
            u = dq.popleft()
            for v in adj[u]:
                w = matchR.get(v, -1)
                if w == -1: found = True
                elif dist[w] == INF: dist[w] = dist[u] + 1; dq.append(w)
        return found, dist
    def dfs(u, dist):
        stack = [(u, iter(adj[u]))]; path = []
        while stack:
            x, it = stack[-1]
            advanced = False
            for v in it:
                w = matchR.get(v, -1)
                if w == -1:
                    # augment along stack
                    cur_v = v
                    for (xx, _) in reversed(stack):
                        prev = matchL[xx]; matchL[xx] = cur_v; matchR[cur_v] = xx; cur_v = prev
                    return True
                if dist[w] == dist[x] + 1:
                    stack.append((w, iter(adj[w]))); advanced = True; break
            if not advanced:
                dist[x] = INF; stack.pop()
        return False
    res = 0
    while True:
        found, dist = bfs()
        if not found: break
        for u in range(nleft):
            if matchL[u] == -1 and dfs(u, dist): res += 1
    return res, matchL

class World:
    def __init__(self, n):
        self.n = n; self.q = Fr(n, 6)
        self.units = [x for x in range(1, n + 1) if x % 2 and x % 3]
        self.T = [x for x in range(3, n + 1, 6)]
        self.E = [x for x in range(2, n + 1) if x % 6 in (2, 4)]
        self.S = [x for x in range(6, n + 1, 6)]
        self.cert = {x: cert(x) for x in self.units + self.T}
        self.rho = {x: rho(x) for x in self.units + self.T}

def strategy(Wd, U, TA, delE, m, pick='light', rng=None):
    """returns (cycle list, info) or (None, reason)."""
    n, q = Wd.n, Wd.q
    k = len(U); r = len(Wd.T) - len(TA); D = k - 1 - r
    key = lambda x: (Wd.cert[x], Wd.rho[x], x)
    Us = sorted(U, key=key)
    ustar = Us[-1]
    j = min(k, m + 1); t = m + 1 - j
    TAs = sorted(TA, key=key)
    tu = [x for x in TAs if gcd(x, ustar) == 1]
    uu = [x for x in Us[:-1] if gcd(x, ustar) == 1]
    choose = (lambda L: L[0]) if pick == 'light' else (lambda L: L[-1]) if pick == 'heavy' else (lambda L: rng.choice(L))
    shape = None
    if t >= 1 and tu: shape = 'TU'
    elif uu: shape = 'UU'
    elif tu and t == 0:
        shape = 'TU'; j = m; t = 1   # fallback (m,1)
    if shape is None: return None, 'no defect partner'
    if shape == 'TU':
        tdef = choose(tu); udash = None
        Upp = Us; Tpp = [x for x in TAs if x != tdef]; fU, fT = 0, 1
    else:
        udash = choose(uu); tdef = None
        Upp = [x for x in Us if x != udash]; Tpp = TAs; fU, fT = 1, 0
    kpp = len(Upp); rpp = r + fT
    kU = G * math.floor(Fr(kpp) / (G * q))
    kT = max(kU, G * math.ceil((Fr(rpp) + Fr(1, 3)) / (G * q)))
    kT = min(kT, Fr(1))
    NU = math.floor(kU * q); NT = max(0, math.floor((1 - kT) * q))
    Jo = Upp[len(Upp) - (j - fU):] if j - fU > 0 else []
    Bo = Tpp[len(Tpp) - (t - fT):] if t - fT > 0 else []
    assert len(Jo) == j - fU and len(Bo) == t - fT, (len(Jo), j - fU, len(Bo), t - fT)
    assert ustar in Jo
    def path(vecasc, Nb):
        if len(vecasc) > Nb:
            ex = vecasc[:len(vecasc) - Nb]; base = vecasc[len(vecasc) - Nb:]
        else:
            ex = []; base = vecasc
        return interleave(base) + list(reversed(ex)), len(ex)
    Upath, eU = path(Jo, NU)        # starts at u* (H1), extras run at the far end
    assert Upath[0] == ustar
    Tpath, eT = path(Bo, NT)
    # cycle as list of L-vertices; 'direct' marks the edge cyc[0]-cyc[1] as the defect edge
    if shape == 'TU':
        cyc = [ustar, tdef] + Tpath + list(reversed(Upath))[:-1]   # ..., bridge path back to u*, close at u*
    elif Bo:
        cyc = [ustar, udash] + Tpath + list(reversed(Upath))[:-1]
    else:
        cyc = [ustar, udash] + list(reversed(Upath))[:-1]
    # cyc[0]=u*, cyc[1]=partner (direct edge), then demands between consecutive cyc[i],cyc[i+1] for i>=1, and cyc[-1]-cyc[0]
    assert len(cyc) == m + 1 and len(set(cyc)) == m + 1, (len(cyc), m + 1)
    return (cyc, shape, eU, eT, NU, NT, kU, kT), None

def complete(Wd, Aset, cyc):
    n = Wd.n; m = len(cyc) - 1
    unitset = set(Wd.units)
    pairs = [(cyc[i], cyc[i + 1]) for i in range(1, m)] + [(cyc[-1], cyc[0])]
    Ein = [x for x in Wd.E if x in Aset]; Ev = [x for x in Wd.E + Wd.S if x in Aset]
    adj = []; sizes = []
    for a, b in pairs:
        pool = Ev if (a in unitset and b in unitset) else Ein
        X = [x for x in pool if gcd(x, a) == 1 and gcd(x, b) == 1]
        adj.append(X); sizes.append(len(X))
    srt = sorted(sizes)
    lemmaG = min(s - (i + 1) for i, s in enumerate(srt))
    res, matchL = hopcroft_karp(adj, len(pairs))
    if res < len(pairs): return None, lemmaG
    full = [cyc[0], cyc[1]]
    for i in range(1, m):
        full += [matchL[i - 1], cyc[i + 1]]
    full.append(matchL[m - 1])
    return full, lemmaG

def verify(Aset, full, m):
    if len(full) != 2 * m + 1 or len(set(full)) != len(full): return False
    if any(x not in Aset for x in full): return False
    return all(gcd(full[i], full[(i + 1) % len(full)]) == 1 for i in range(len(full)))

def build_A(Wd, k, D, uchoice, tchoice, echoice, rng):
    n = Wd.n
    units = Wd.units
    if uchoice == 'lowcert':
        U = sorted(units, key=lambda x: (Wd.cert[x], rng.random()))[:k]
    elif uchoice == 'random':
        U = rng.sample(units, k)
    elif uchoice == 'share':   # units with small primes first (multiples of 5, then 7, ...)
        U = sorted(units, key=lambda x: (min([p for p in primes5(x)] or [10**9]), rng.random()))[:k]
        if 1 in units and 1 not in U: pass
    elif uchoice == 'mult5':   # all units share the prime 5 -> no UU partner for u*
        U = rng.sample([x for x in units if x % 5 == 0], k)
    elif uchoice == 'no1low':
        U = sorted([x for x in units if x != 1], key=lambda x: (Wd.rho[x], rng.random()))[:k]
    r = k - 1 - D
    ustar = max(U, key=lambda x: (Wd.cert[x], Wd.rho[x], x))
    if tchoice == 'heavy':
        delT = sorted(Wd.T, key=lambda x: (-Wd.cert[x], rng.random()))[:r]
    elif tchoice == 'kill':    # delete T coprime to u* first (kills TU partners), then heaviest
        delT = sorted(Wd.T, key=lambda x: (gcd(x, ustar) != 1, -Wd.cert[x], rng.random()))[:r]
    else:
        delT = rng.sample(Wd.T, r)
    if D > 0:
        if echoice == 'smooth':   # delete evens with no prime >= 5 (universal candidates)
            pool = sorted(Wd.E + Wd.S, key=lambda x: (len(primes5(x)), rng.random()))
        else:
            pool = rng.sample(Wd.E + Wd.S, len(Wd.E + Wd.S))
        delE = pool[:D]
    else:
        delE = []
    dT = set(delT); dE = set(delE)
    TA = [x for x in Wd.T if x not in dT]
    Aset = set(U) | set(TA) | (set(Wd.E + Wd.S) - dE)
    return U, TA, delE, Aset

def run(n, rng, trials):
    Wd = World(n); q = Wd.q; fq = math.floor(q)
    stats = dict(inst=0, ok=0, fail_match=0, fail_defect=0, minG=None)
    fails = []
    for _ in range(trials):
        k = rng.randint(max(2, math.ceil(0.05 * float(q))), min(fq, len(Wd.T)))
        D = 0 if rng.random() < 0.6 else rng.randint(0, max(0, min(k - 1, math.floor(float(q) / 20) - 1)))
        uc = rng.choice(['lowcert', 'random', 'share', 'no1low'])
        tc = rng.choice(['heavy', 'kill', 'random'])
        ec = rng.choice(['smooth', 'random'])
        ms = [fq, fq - 1, max(2, math.ceil(0.95 * float(q))), rng.randint(2, fq), k - 1, k]
        U, TA, delE, Aset = build_A(Wd, k, D, uc, tc, ec, rng)
        for m in set(x for x in ms if 2 <= x <= fq):
            for pick in ('light', 'heavy'):
                stats['inst'] += 1
                out, why = strategy(Wd, U, TA, delE, m, pick)
                if out is None:
                    stats['fail_defect'] += 1; fails.append((n, k, D, m, uc, tc, ec, pick, why)); continue
                cyc = out[0]
                full, lg = complete(Wd, Aset, cyc)
                stats['minG'] = lg if stats['minG'] is None else min(stats['minG'], lg)
                if full is None:
                    stats['fail_match'] += 1; fails.append((n, k, D, m, uc, tc, ec, pick, 'no SDR', out[1:], lg)); continue
                if not verify(Aset, full, m):
                    stats['fail_match'] += 1; fails.append((n, k, D, m, uc, tc, ec, pick, 'VERIFY FAILED')); continue
                stats['ok'] += 1
                stats[out[1] + ('fb' if (out[1] == 'TU' and len(cyc) - 1 == m and m + 1 <= len(U) and False) else '')] = stats.get(out[1], 0) + 1
    return stats, fails

if __name__ == '__main__':
    lo, hi, step = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    trials = int(sys.argv[5]) if len(sys.argv) > 5 else 4
    rng = random.Random(seed)
    tot = dict(inst=0, ok=0, fail_match=0, fail_defect=0)
    for n in range(lo, hi + 1, step):
        st, fl = run(n, rng, trials)
        for kk in tot: tot[kk] += st[kk]
        print(n, st, flush=True)
        for f in fl[:5]: print("   FAIL", f, flush=True)
    print("TOTAL", tot)
