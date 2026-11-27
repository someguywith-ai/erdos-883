#!/usr/bin/env python3
"""F1: generate the Lean certificate files of one mid-range interval under lean/Erdos883/MidCerts/.
usage: gen_mid.py N1 N2 e W [--boxes minM.json] [--strip stripM.json] [--cols 1-39]
Produces:
  B<N>D/C*/.lean   : L13 base tables for N = N1, N2 (scripts/cnp2_gen, renamed to namespace Erdos883.MidCerts)
  I<N1>.lean       : interval I, model mdl (two-sided table model), validity `valid`
  I<N1>A<ia>.lean  : box rows of column ia (one `decide +kernel` per row of 20 boxes) + column theorem
  I<N1>Box.lean    : all non-strip boxes
  I<N1>S<ia>.lean  : strip box ia;  I<N1>Strip.lean : all strip boxes;  I<N1>K.lean : small kappa
  I<N1>All.lean    : the three certificate statements for the interval"""
import sys, os, json, re, subprocess, argparse
ap = argparse.ArgumentParser()
ap.add_argument('N1', type=int); ap.add_argument('N2', type=int); ap.add_argument('e', type=int); ap.add_argument('W', type=int)
ap.add_argument('--boxes'); ap.add_argument('--strip'); ap.add_argument('--cols', default='1-39'); ap.add_argument('--kM', default='50')
A = ap.parse_args()
LEAN = '/home/user/erdos883/lean'; OD = LEAN + '/Erdos883/MidCerts'; os.makedirs(OD, exist_ok=True)
TMP = '/tmp/claude-0/f1gen'; os.makedirs(TMP, exist_ok=True)
tag = 'I%05d' % A.N1
NS = 'Erdos883.MidCerts.' + tag
HDR = 'set_option maxRecDepth 100000\nset_option Elab.async false\n'

def base(N):
    mod = 'B%05d' % N
    out = subprocess.run([LEAN + '/scripts/cnp2_gen', 'base', str(N), TMP, mod, '1000', '8'], capture_output=True, text=True, check=True).stdout
    m = re.search(r'N=(\d+) NT=(\d+)', out); nU, nT = int(m.group(1)), int(m.group(2))
    pref = {}
    for fn in os.listdir(TMP):
        if not (fn.startswith(mod) and fn.endswith('.lean')): continue
        s = open(os.path.join(TMP, fn)).read()
        s = s.replace('Erdos883.CnP2Certs.', 'Erdos883.MidCerts.').replace('namespace Erdos883.CnP2.' + mod, 'namespace Erdos883.MidCerts.' + mod).replace('end Erdos883.CnP2.' + mod, 'end Erdos883.MidCerts.' + mod)
        if fn == mod + '.lean':
            for cl, ln, name in re.findall(r'theorem (p([UT])\d+) : PrefE \d+ p[UT] Q[UT] (\d+) ', s) and [(c, l, n) for (n, c, l) in re.findall(r'theorem (p([UT])\d+) : PrefE \d+ p[UT] Q[UT] (\d+) ', s)]:
                pass
            for name, cl, ln in re.findall(r'theorem (p([UT])\d+) : PrefE \d+ p[UT] Q[UT] (\d+) ', s):
                if int(ln) == (nU if cl == 'U' else nT): pref[cl] = name
            s = s[:s.index('theorem ok')] + 'end Erdos883.MidCerts.' + mod + '\n'
        open(os.path.join(OD, fn), 'w').write(s)
    return mod, nU, nT, pref

def model():
    b1, nU1, nT1, p1 = base(A.N1); b2, nU2, nT2, p2 = base(A.N2)
    s = f'''import Erdos883.MidCertLib
import Erdos883.MidCerts.{b1}
import Erdos883.MidCerts.{b2}

/-! Mid-range certificate, interval `[{A.N1}, {A.N2}]` (F1, agents/f1/gen_mid.py): the two-sided table
model and its validity. -/

{HDR}
namespace {NS}

open Erdos883.Mid Erdos883.CnP2 Erdos883.Cn Erdos883.CnP

/-- The interval (an element of `Mid.ivs`). -/
abbrev I : Iv := ⟨{A.N1}, {A.N2}, {A.e}, {A.W}⟩

theorem mem_ivs : I ∈ ivs := by decide

/-- The two-sided model from L13 base tables at `N₁ = {A.N1}` and `N₂ = {A.N2}`. -/
def mdl : Model :=
  twoSided I (tabOS {b1}.QU {nU1}) (tabOS {b2}.QU {nU2}) (tabOS {b1}.QT {nT1}) (tabOS {b2}.QT {nT2})

theorem crossU : tabV {b2}.QU 0 ≤ tabV {b1}.QU 0 := by decide +kernel
theorem crossT : tabV {b2}.QT 0 ≤ tabV {b1}.QT 0 := by decide +kernel

theorem valid : ModelValid I mdl :=
  twoSided_valid I
    (clsHyp_U {b1}.{p1['U']} {b2}.{p2['U']} (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossU)
    (clsHyp_T {b1}.{p1['T']} {b2}.{p2['T']} (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossT)

end {NS}
'''
    open(f'{OD}/{tag}.lean', 'w').write(s)

def kind(k): return 'Kind.' + k
def boxes(fn, cols):
    d = json.load(open(fn)); R = {}
    for ix, st, info in d['res']:
        if st == 'ok': R[tuple(ix)] = (info[2], info[1])
        elif st != 'strip': raise SystemExit('box not ok: %s' % (ix,))
    for ia in cols:
        lines = []
        for ib in range(0, min(ia, 19) + 1):
            for sg in range(4):
                hs = []
                for ic in range(5 * sg, 5 * sg + 5):
                    M, opt = R.get((ia, ib, ic), (12, ['UU', 0, 0]))
                    hs.append(f'({M}, {kind(opt[0])}, {opt[1]}, {"true" if opt[2] else "false"})')
                lines.append(f'theorem r{ia:02d}_{ib:02d}_{sg} : boxSegOK I mdl {ia} {ib} {5 * sg}\n    [{", ".join(hs)}] = true := by\n  decide +kernel\n')
        nb = min(ia, 19) + 1
        col = f'''theorem col{ia:02d} : ∀ ib, ib ≤ {ia} → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox {ia} ib ic →
    BoxPasses I mdl {ia} ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [{", ".join(f"boxRow_of_segs (boxSeg_sound r{ia:02d}_{ib:02d}_0) (boxSeg_sound r{ia:02d}_{ib:02d}_1) (boxSeg_sound r{ia:02d}_{ib:02d}_2) (boxSeg_sound r{ia:02d}_{ib:02d}_3)" for ib in range(nb))}]
'''
        # split the rows of a column into parts of at most 8 rows (kernel-memory bound per file)
        rows = list(range(nb)); parts = [rows[i:i + 8] for i in range(0, nb, 8)]
        for pi, prt in enumerate(parts):
            imp = f'Erdos883.MidCerts.{tag}' if pi == 0 else f'Erdos883.MidCerts.{tag}A{ia:02d}P{pi - 1}'
            body = '\n'.join(lines[4 * ib + k] for ib in prt for k in range(4))
            last = pi == len(parts) - 1
            fname = f'{tag}A{ia:02d}' if last else f'{tag}A{ia:02d}P{pi}'
            s = f'''import {imp}

/-! Box rows `ib ∈ [{prt[0]}, {prt[-1]}]` of column `ia = {ia}` on `[{A.N1}, {A.N2}]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

{HDR}
namespace {NS}

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

''' + body + '\n' + (col if last else '') + f'\nend {NS}\n'
            open(f'{OD}/{fname}.lean', 'w').write(s)
    if cols == list(range(1, 40)):
        s = '\n'.join(f'import Erdos883.MidCerts.{tag}A{ia:02d}' for ia in cols) + f'''

/-! All non-strip boxes on `[{A.N1}, {A.N2}]`. -/

namespace {NS}

open Erdos883.Mid Erdos883.Asym

theorem boxes : ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic := by
  apply boxCerts_of_cols
  intro ia h1 h2
  interval_cases ia
  exacts [{", ".join(f"col{ia:02d}" for ia in cols)}]

end {NS}
'''
        open(f'{OD}/{tag}Box.lean', 'w').write(s)

def strip(fn):
    d = json.load(open(fn))['res']
    for ia in range(1, 20):
        hs = d[str(ia)]
        assert all(h is not None for h in hs), ia
        L = len(hs)
        lines = [f'theorem t{ia:02d}_{i:02d} : stripOne I mdl {ia} {i} {a} {b} = true := by\n  decide +kernel\n'
                 for i, (a, b) in enumerate(hs)]
        fin = f'''theorem s{ia:02d} : StripPasses I mdl {ia} :=
  strip_of_all (L := {L}) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [{", ".join(f"⟨_, _, t{ia:02d}_{i:02d}⟩" for i in range(L))}])
'''
        s2 = f'''import Erdos883.MidCerts.{tag}

/-! Strip box `({ia}, {ia}, 19)` on `[{A.N1}, {A.N2}]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

{HDR}
namespace {NS}

open Erdos883.Mid

''' + '\n'.join(lines) + '\n' + fin + f'\nend {NS}\n'
        open(f'{OD}/{tag}S{ia:02d}.lean', 'w').write(s2)
    s2 = '\n'.join(f'import Erdos883.MidCerts.{tag}S{ia:02d}' for ia in range(1, 20)) + f'''

namespace {NS}

open Erdos883.Mid

theorem strips : ∀ ia, 1 ≤ ia → ia ≤ 19 → StripPasses I mdl ia := by
  intro ia h1 h2
  interval_cases ia
  exacts [{", ".join(f"s{ia:02d}" for ia in range(1, 20))}]

end {NS}
'''
    open(f'{OD}/{tag}Strip.lean', 'w').write(s2)

def smallk():
    KM = [int(x) for x in A.kM.split(',')] * 10 if ',' not in A.kM else [int(x) for x in A.kM.split(',')]
    s = f'''import Erdos883.MidCerts.{tag}

/-! Small-`κ` certificate on `[{A.N1}, {A.N2}]` (F1). -/

{HDR}
namespace {NS}

open Erdos883.Mid

{chr(10).join(f'theorem k{i} : smallkSubG (fastSlackI I) I mdl {KM[i]} ((({i} : ℕ) : ℚ) / 200) (min ((({i} : ℕ) : ℚ) / 200 + 1 / 200) H) = true := by{chr(10)}  decide +kernel{chr(10)}' for i in range(10))}
theorem smallk : SmallkPasses I mdl := smallkPasses_of_fast (fun i hi => by
  interval_cases i
  exacts [{', '.join(f'⟨_, k{i}⟩' for i in range(10))}])

end {NS}
'''
    open(f'{OD}/{tag}K.lean', 'w').write(s)
    s = f'''import Erdos883.MidCerts.{tag}Box
import Erdos883.MidCerts.{tag}Strip
import Erdos883.MidCerts.{tag}K

/-! The three certificate statements on `[{A.N1}, {A.N2}]` (F1). -/

namespace {NS}

open Erdos883.Mid Erdos883.Asym

theorem boxCert : ∃ mdl, ModelValid I mdl ∧
    ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic := ⟨mdl, valid, boxes⟩
theorem stripCert : ∃ mdl, ModelValid I mdl ∧ ∀ ia, 1 ≤ ia → ia ≤ 19 → StripPasses I mdl ia :=
  ⟨mdl, valid, strips⟩
theorem smallkCert : ∃ mdl, ModelValid I mdl ∧ SmallkPasses I mdl := ⟨mdl, valid, smallk⟩

end {NS}
'''
    open(f'{OD}/{tag}All.lean', 'w').write(s)

def rng(s):
    a, b = s.split('-'); return list(range(int(a), int(b) + 1))
model()
if A.boxes: boxes(A.boxes, rng(A.cols))
if A.strip: strip(A.strip)
smallk()
print('generated', tag)
