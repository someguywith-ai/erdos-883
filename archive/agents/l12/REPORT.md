# L12 report: m-range + family-C verified checker (transcribed by the lead)

**Result**
- CnCheck4.lean (namespace CnP4): leaf4_sound, chkT4_sound, cnCheck4_sound.
- It covers families A and B over m-ranges and family C with the CORRECTED pad (kBC, proved).
- CnP4.mainConjectureUpTo_Q1750 : MainConjectureUpTo 1750 (CnCheck4Main), built from Cn.mainConjectureUpTo_1700 plus 8 interval certificates Q1703..Q1745 on L13's base B03001.
- Standard axioms; the lead verified it.

**Gains.** Leaves are 10x fewer at n=1001 and 26x fewer at n=81575. Kernel time is about 37 s per interval near 3000, against about 600 s with L10's leaves.

**Projection to 81,577.** About 3,400 CPU-h, or about 1,200 CPU-h with sliced table reads. L10's earlier 300 CPU-h estimate was about 10x too optimistic.

**Open issues**
- Certificate files peak at 3.6-4.1 GB; they need splitting into part files.
- Intervals must be [6k-1, 6k+1]; any other choice costs about 100x.
- Old-format Q0701 and Q1001 peak at 3.7 GB.

No new counterexample to P2.
