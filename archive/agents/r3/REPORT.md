# R3: exhaustive verification n=42..47 (agent R3, round 2)
Files: kill.c (method), brute2.c (independent brute force for validation), val.py, out_36.txt, out_42..47.txt.

## Method (rigorous reformulation)
|A| >= f+1 <=> complement D=[n]\A has |D| <= N-1, N = #units (coprime to 6). Claim "every A, |A|=f+1, contains C_{2m+1}" (monotone, so >= f+1 follows)
<=> for each m<=q=floor(n/6): NO D with |D|<=N-1 makes G([n]\D) C_{2m+1}-free. kill.c decides this per (n,m) by hitting-set branching:
find a (2m+1)-cycle C in the current graph (exact DFS; "no cycle" is only declared after a complete unrestricted search); some vertex of C must lie in D; branch on it (depth <= N-1).
Symmetry (proved): vertices with equal radical are false twins (identical neighbourhoods, mutually non-adjacent), so swapping two is a graph automorphism of G([n]); hence WLOG the deleted members of each radical class form a fixed prefix, branches are over CLASSES of the cycle, and in branch i the classes of branches <i are frozen (standard hitting-set branching: solution D' with d'>=d, branch on least i with d'_{K_i}>d_{K_i}). Budget N-1 covers all k>=1 (k=1 i.e. |D|=0 also included; no separate Theorem-1 run needed). The cycle-finder heuristic (min number of non-frozen classes, capped DFS steps) only affects speed, not soundness.
Result "none" for (n,m) = exhaustive proof that no deletion set of size <= N-1 kills C_{2m+1}, i.e. every A with |A|>=f(n)+1 contains C_{2m+1}.

## Results (all m=1..q, q=7 for n=42..47)
| n | N | f | budget | m=1..7 | search nodes at m=7 | failures |
|---|---|---|---|---|---|---|
| 42 | 14 | 28 | 13 | all "none" | 781,301 | 0 |
| 43 | 15 | 28 | 14 | all "none" | 1,482,056 | 0 |
| 44 | 15 | 29 | 14 | all "none" | 1,468,233 | 0 |
| 45 | 15 | 30 | 14 | all "none" | 1,119,978 | 0 |
| 46 | 15 | 31 | 14 | all "none" | 1,120,511 | 0 |
| 47 | 16 | 31 | 15 | all "none" | 2,042,332 | 0 |
FULLY EXHAUSTIVE for n=42..47 (not a heuristic). "Number of configurations" = search nodes (full per-m node counts in out_4*.txt); naive subset counts would be C(n,f+1) (~1e12 at n=47). Together with T3 (n<=41), n=6..47 is now exhaustively verified; n1 = 48 gap closed.

## Validation
- n=36 (and n=30, 41) rerun: all m "none", agreeing with T3's brute force (0 failures n<=41).
- 120 random tests (n=14..22, random vertex subset W, random budget 1..6, m=1..3) comparing kill.c with independent brute2.c (enumerates all D): 120/120 agree, 49 killable / 71 not (non-trivial both ways).
- Full-universe n=20,22,24, m=1..3 brute2: budget N-1 none, budget N killable (deleting all units gives bipartite). kill.c agrees (n=12,18,24 budget N killable; negative control budget N at n=42 m=1..3 and n=47 m=1..2: KILLABLE as expected; the m=7 control exceeded the 100s timebox and was not completed).
- Not done: kill.c without symmetry (too slow at n>=26), so symmetry is validated by the random-W tests (which keep twin classes) and by the proof above, not by a nosym rerun at n=36.
