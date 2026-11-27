# L13 report: scalable mode-P base data (transcribed by the lead)

**Modules**
- CnP2Rho: rho2_sound (prime table to 1000; exact below 10^6).
- CnP2Base: chunked BaseOK; baseOK_of, baseOK_restrict (one base serves a whole plateau), baseOK_omega, baseOK_of_baseP; chkBoxG2 / boxOK_of_chkG2; StmtR assembly.
- CnP2Fast: qvS_eq.

All standard axioms; the lead verified this.

**Kernel-checked bases**

| Base | Wall time | Peak RSS |
|---|---|---|
| B03001 | 9 s | 1.94 GB |
| B10001 | 18 s | 2.02 GB |
| B30001 | 43 s | 2.21 GB |
| B80001 | 163 s | 2.40 GB |
| B100001 | about 3 min | 2.54 GB |

L10's baseP needed 11.8 GB at 3001.

**Intervals.** G02999 and G02993 (n near 3000) were kernel-checked, about 10 min each with L10's grouped leaves.

**Widening.** Not worth it across NT steps (6.5x worse). Sharing one base across about 10% of a plateau costs only +2-5% leaves.

**Projection.** Leaves per aligned interval:

| n | Leaves | Cost per interval |
|---|---|---|
| 1e4 | 39K | about 1 CPU-h |
| 8e4 | about 370K | about 30 CPU-h |

The bottleneck is now leaves, not base data, which is what L12's m-range and family-C work addresses.
