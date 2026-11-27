# L11 report (transcribed by orchestrator)

Result: `Erdos883.Cn.mainConjectureUpTo_4800 : MainConjectureUpTo 4800` (lean/Erdos883/CnMainX.lean).
Axioms [propext, Classical.choice, Quot.sound]; no sorry / native_decide. Re-verified by orchestrator.

- Mode E 1701–1800: CnMain regenerated with `_1800`; new CnSplit.lean (chkB3 / boxOK_splitD / boxOK_splitR)
  splits the large-m chkM3 check so certificates peak at 1.4–1.7 GB (with `Elab.async false`).
- Mode P 1801–4800: 501 interval certs CnCertsX/Q1799..Q4799 (L12 cn4_gen, CnCheck4), namespace CnX;
  bases BX03301..BX04801 (300-wide, L13 cnp2_gen) because B10001 was too slow above 3001.
  Lean peak memory 1.92 GB. 540–840 s per 100 n, growing slowly with n.
- Issues: one early unguarded run (4.2 GB) coincided with an OOM kill; briefly 2 Lean processes; ~10 min lost to a pgrep bug.
- Resume: delete agents/l11/STOPX, run agents/l11/driverx.sh 1800 <last>.
