# V1 sanity audit (transcribed by the lead)

**Verdict.** No soundness issue.
- VERIFIED: UpTo600/500, UpTo84/53, mainConjecture_of_supplies' (a conditional reduction only), L4 Sieve, L5 Domination.
- P4 C(n): verified by spot-check (11 values of n, plus full coverage and log cross-match).

**Evidence**
- Defs is faithful; sanity tests are in Sanity.lean. Injectivity matters, and the variant with a non-strict threshold is false at n=6.
- Grep for trust-weakening constructs across 854 files: none found.
- #print axioms: standard on every headline theorem.
- Independent kernel replay (Replay.lean, Kernel.Environment.replay): OK for all 36 top-level modules and 6 certificate modules.
- Induction chain: 547 steps contiguous over 54..600, with 0 anomalies.
- P4 outputs reproduce exactly.

**Issues (low)**
- L1: the Erdos883.Good name clash (Lists vs TreeCert).
- L2: L4 and L5 are not yet linked to any end-to-end theorem. "Lean-proved" means n <= 600 (all m) and m=1 (all n).
- L3: the claim that P4 matches P2's logs holds for mode P only; P2's old mode-E log came from an older binary.

**Not done.** A full C(n) re-run; replay of every certificate module; a human-level audit of the C(n) => statement argument for n > 600.
