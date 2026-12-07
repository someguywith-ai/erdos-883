# R7: extending the exhaustive hitting-set search (round 3)
Files: kill.c (R3 original, copied), kill2.c (optimised, used for all results), kill3.c (packing-bound experiment, not used), brute/brute2 (T3/R3 brute force), val2.py, run.sh/job.sh/ctl*.sh, out_N.txt (per n, all m, with wall time), o_N_m.txt (per-(n,m) jobs, n>=55), control.txt, all_6_41.txt.

## Result
**ALL m=1..floor(n/6) exhaustively verified ("none": no D, |D|<=N-1, with G([n]\D) C_{2m+1}-free) for every n = 42..53** (so n=6..53 now complete, with T3 for n<=41 and R3/R7 for 42..47).
n=54: m=1..8 done, m=9 NOT completed (killed after ~70 CPU-min, ~1h wall, at the time-box; no verdict) -> n=54 is NOT verified. 
Largest n with all m verified: **53**. First infeasible n (within 2h on a heavily loaded shared box, load 8-12): 54, stopping point = m=9 search tree (m=8 at n=54 had 58.07M nodes, so m=9 est. >2e8 nodes; was still running).
Extra partial data (n>=55): m=1..8 "none" for n=55 (m=8: 101,378,565 nodes, 908 s wall) and n=56 m=1..8 "none"; m=9 jobs for n=55 and 56 unfinished (killed). Other o_5x files = partial per-m results, not complete n.
Limit note: kill.c uses 64-bit masks, so n<=64 and m=11 (n>=66) would need rewrite anyway.

## Optimisation (soundness unchanged: only the cycle-choice heuristic changed)
kill2.c = kill.c + (a) the J-search (min #non-frozen classes of the branching cycle) starts at the parent's J instead of 0 (HD=0), (b) DFS cap CAP=100 steps instead of 3000 (exhaustive J==L search for "no cycle" still unrestricted, so "killable" verdicts stay exact). Speed: n=42 all m 155 s -> 2.0 s (~75x), n=47 ~10 s. Node counts rise (n=42 m=7: 0.78M -> 2.05M) but node cost drops ~200x. A disjoint-cycle-packing bound (kill3.c, PB) cuts nodes 5x at n=48 m=7 (6.7M->1.2M) but costs about as much time as it saves; not used. Memoisation/other ideas not tried. The tree grows ~x3 per m and ~x1.5-2 per n step with fixed m.

## Runtime (wall, shared machine; includes contention)
n=42 2.0s, 43 2.2s, 44 2.7s, 45 5.2s, 46 7.7s, 47 10.9s, 48 134s (first with m=8: 17.9M nodes), 49 51s, 50 69s, 51 212s, 52 444s, 53 401s (m=8: 58.07M nodes at n=53 and 54).
Node counts at top m: n=42 m=7 2,051,543; 47 m=7 6,706,073; 48 m=8 17,852,956; m=8: n=49 32,524,155, n=50 32,524,158, n=51 32,522,690; 53 m=8 58,073,682.

## Validation
- Reproduced R3 n=42..47: all m "none" (verdicts equal; R3's original kill reproduced n=42 node counts exactly, 2m35s).
- n=6..41 all m with kill2: 126 (n,m) cases, all "none", 0 killable; equal to T3/brute.c verdict (brute.c, full enumeration of all |A|=f+1 sets, 0 failures) for n=12,18,20,22,24,26,28,30.
- kill2 vs independent brute2 on 120 random (n=14..22, random vertex subset, random budget, m=1..3): 120/120 agree, 49 killable.
- kill2 without symmetry (nosym) at n=18,22,24: all m "none", agrees with symmetric run.
- Control (budget N, must be KILLABLE): n=12,18,24,30,36,41,42,43,44,45,46,47,48: every m<=6 KILLABLE (74 cases, see control.txt). m=7 controls for n=42..45 TIMED OUT at 300 s (the killing set = all units is found last by DFS order); NOT completed, so no m>=7 control exists. For n>=49 no control run.
