# L10 report: verified mode-P checker (transcribed by the lead)

**Result.** `Erdos883.CnP.mainConjectureUpTo_P800 : MainConjectureUpTo 800` (CnPMain.lean).
- Standard axioms; the lead verified it.
- This links L4's sieve bounds end to end.

**Proved checker**
- CnPRho: certified rho5 lower bounds.
- CnPCheck: cnCheckP_sound, one certificate per n-interval [nL,nH]. Pool bounds are exact floors of the sieve formulas, derived from L4's LEv_lower etc.; omega bounds come from Split.
- CnPGroup: coarse grouping, proved sound (weighted Hall test).

**Certificates**
- CnPCerts/I0605..I0695: ungrouped, 601-700.
- CnPCerts/G0701..G0797: grouped, 701-800.
- One certificate per [6k-1, 6k+1] interval.

**Cost**
- About 85 s per interval grouped and 150 s ungrouped, against 200-240 s for mode E.
- Grouped leaf counts grow about n^1.07.

**Issue.** validB's Nodup check is quadratic, and the base check OOM'd at n=3001 (11.8 GB). It needs a sorted-permutation check before going much above n of about 1000.

**Design note for 140,316 and the asymptotic certificate**
- Still to formalize: m-range boxes, family C (Lemma D), chunked base data, and constant factors.
- With those: about 300 CPU-h to reach 81,577, and about 1,000-1,200 CPU-h to reach 140,316.
- The asymptotic certificate needs n-uniform rho-quantile and CRT-atom lemmas plus the Cell Lemma: several thousand lines. If it is formalized, the finite range only needs to reach 81,577.
