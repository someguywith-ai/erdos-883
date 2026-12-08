# Lean development for Erdős #883 (Question 1)

**Main theorem:** `Erdos883.erdos883 : MainConjecture`, in `Erdos883/Final.lean`.
**Definitions:** `Erdos883/Defs.lean`.
**Fully unfolded restatement:** `Erdos883Explicit.lean`.
**Formal Conjectures statement, verbatim:** `Erdos883/FormalConjectures883.lean` (`Erdos883.erdos_883.parts.i`).

```bash
lake exe cache get
lake build Erdos883.Final              # prints: 'Erdos883.erdos883' depends on axioms: [propext, Classical.choice, Quot.sound]
lake env lean Erdos883Explicit.lean
```

`lake build` with no target builds the default root `Erdos883.lean`, which imports `Erdos883.Final`.

## How the final theorem is assembled

```
Final.erdos883
 └─ AsymBoxT10.mainConjecture_of_certs   (every soundness / regime proposition is a theorem)
     ├─ AsymBoxCertAll.boxCertificates_holds      box certificates, n ≥ 81578   (AsymBoxCert*, ~850 modules)
     ├─ MidCertsAll.midBoxCerts / midStripCerts / midSmallKCerts    4801 ≤ n < 81578 (MidCerts/)
     └─ MidFinal.erdos883_of_open
         └─ MidMain.mainConjecture_of_open
             ├─ Main.erdos883_upTo_4800             n ≤ 4800
             ├─ TheoremP.mainConjectureAt_one       m = 1
             ├─ AsymBoundary.caseK / caseR          κ > 2, ρ_T > 1
             ├─ Mid* regimes                        4801 ≤ n < 81578
             └─ AsymBoundary.asymTop_of_remaining'  n ≥ 81578
```

## File map

| Layer | Files |
|---|---|
| Definitions | `Defs.lean`: `f`, `HasCycle`, `MainConjecture`, `MainConjectureAt`, `MainConjectureUpTo` |
| m = 1 (triangles) | `TheoremP.lean`, `LengthIdentity.lean` |
| Small n by search trees | `SmallN`, `Cert*`, `Certs/`, `UpTo23`, `TreeCert*`, `Certs2/`, `UpToN53`; `Certs3/` → `UpToN84` (an independent cross-check) |
| Small n by C(n) certificates | `CnBasic`, `CnModel`, `CnShapes`, `CnCheck*`, `CnTop`, `CnLift`, `CnP*`, `CnCerts*/`, `CnPCerts/`, `CnP2Certs/`, `CnMain`, `CnMainX` (n ≤ 10000) |
| Reduction framework | `Lists`, `LemmaG`, `Assembly*`, `Bridge`, `Domination`, `Sieve`, `SieveW`, `Link*` |
| Mid range 4801 ≤ n < 81578 | `MidSpec`, `MidModel`, `MidBox`, `MidFast`, `MidChains`, `MidCertLib`, `MidSound*`, `MidCerts/`, `MidCertsAll`, `MidMain`, `MidFinal` |
| Large n ≥ 81578: model and lemmas | `AsymSpec`, `AsymCRT`, `AsymRankin`, `AsymReduce`, `AsymBoundary`, `CellShapes`, `ShiftLemma`, `AsymSound*`, `AsymSoundCerts/` |
| Large n: strip and tail (Theorem Z2) | `AsymZ2*`, `AsymZ2StripCerts/` |
| Large n: boxes | `AsymBox`, `AsymBoxModel`, `AsymBoxC*`, `AsymBoxZ*`, `AsymBoxSound`, `AsymBoxFinal`, `AsymBoxT1`–`T10`, `AsymBoxCert*`, `AsymBoxCertAll` |
| Summary | `Main.lean` (small-n theorems), `MainAxioms.lean`, `Final.lean` |

Every certificate module is a finite check discharged by `decide +kernel`. Nothing uses `native_decide`.
Some files are imported but not used by `erdos883`, for example `UpToN84` (a cross-check) and older reductions. They do not affect the result.

## Trust

- **Axioms:** `#print axioms Erdos883.erdos883` lists exactly `propext`, `Classical.choice` and `Quot.sound`.
- **Kernel replay:** an independent audit replayed every non-certificate module through the kernel in a fresh environment, plus 53 random certificate modules, with no rejections. See `../docs/VERIFICATION.md`.
- **Comments:** some comments in the development record the order in which it was built. For example, a proposition may be described as "open" in a spec file. These comments are historical. The axiom check is what certifies the result.
