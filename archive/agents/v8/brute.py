# Brute-force sanity checks for Erdos #883 formalization (small n).
import itertools, math, sys
def f(n): return n//2 + n//3 - n//6
def has_cycle(A, k):
    A = sorted(A); adj = {a: [b for b in A if b != a and math.gcd(a, b) == 1] for a in A}
    # cycle of length k with distinct vertices; start at min vertex of cycle
    for s in A:
        def dfs(v, path, seen):
            if len(path) == k:
                return math.gcd(v, s) == 1
            for w in adj[v]:
                if w > s and w not in seen:
                    seen.add(w); path.append(w)
                    if dfs(w, path, seen): return True
                    seen.discard(w); path.pop()
            return False
        if dfs(s, [s], {s}): return True
    return False
def bipartite(A):
    A = list(A); col = {}
    for s in A:
        if s in col: continue
        col[s] = 0; st = [s]
        while st:
            v = st.pop()
            for w in A:
                if w != v and math.gcd(v, w) == 1:
                    if w not in col: col[w] = 1 - col[v]; st.append(w)
                    elif col[w] == col[v]: return False
    return True
N = int(sys.argv[1]) if len(sys.argv) > 1 else 18
for n in range(1, N + 1):
    ext = [x for x in range(1, n + 1) if x % 2 == 0 or x % 3 == 0]
    assert len(ext) == f(n), n
    assert bipartite(ext), n
    # odd-cycle-free => no C_{2m+1}, so threshold f(n) is sharp (for n with n//6>=1)
    ms = range(1, n // 6 + 1)
    bad = 0; cnt = 0
    for A in itertools.combinations(range(1, n + 1), f(n) + 1):
        cnt += 1
        for m in ms:
            if not has_cycle(A, 2 * m + 1): bad += 1; print("COUNTEREXAMPLE", n, A, m); break
    # range sharpness: ext + {1} has |A|=f(n)+1 but no C_{2(n//6+1)+1}? (report)
    A1 = ext + [1]
    longest = max([k for k in range(3, n + 2, 2) if has_cycle(A1, k)], default=None)
    print(f"n={n} f={f(n)} n//6={n//6} sets={cnt} bad={bad} ext+{{1}} longest odd cycle={longest} (2*(n//6)+1={2*(n//6)+1})")
