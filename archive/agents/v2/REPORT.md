# V2 audit (transcribed by the lead)

**Verdict.** No soundness issues. VERIFIED:
- Cn.mainConjectureUpTo_1700;
- CnP.mainConjectureUpTo_P800;
- the GoodL rename, Main.lean and check_all.sh.

**Evidence**
- Syntactic type equality with Defs.MainConjectureUpTo; no shadowing.
- Grep plus a transitive closure of the proof terms: no unsafe, partial or extra axioms.
- #print axioms: standard on all headline theorems and soundness lemmas.
- Kernel replay: 11 top-level modules and 11 certificates, including the largest, plus a negative control.
- Chain checks: 54..1700 has 1647 steps with 0 anomalies; 601..800 has 33 intervals with 0 anomalies.
- Maths spot-checks: hc_le_sum uses certified prime factors; cnCheckP_sound is correctly quantified over each interval.

**Issues (hygiene only)**
- H1: stale CnPMain olean. FIXED by the lead (rebuilt CnPMain and the root module).
- H2: check_all.sh and MainAxioms did not cover P800. FIXED by the lead.
- H3: stray certificates G0695 and P0606.
- H4: a docstring says "626", which should be 630.
