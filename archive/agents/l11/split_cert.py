#!/usr/bin/env python3
"""split_cert.py src.lean dst.lean BUDGET  (agent L11)
Rewrite a CnCerts2 certificate (CnCheck3 format) so that no single kernel check is too large:
every m whose tree cost (leaves * m) exceeds BUDGET is checked box by box with CnSplit.chkB3 and
glued with boxOK_splitD / boxOK_splitR; the statement is then proved via statement_of_suppAll.
The certificate data (uL, tL, tables, trees) is unchanged. Adds `set_option Elab.async false`
so that the kernel checks run one at a time (memory).
Usage with BUDGET=0 only prints the cost table."""
import sys, re

src, dst, budget = sys.argv[1], sys.argv[2], int(sys.argv[3])
s = open(src).read()
n = int(re.search(r"namespace Erdos883\.Cn\.N(\d+)", s).group(1))
uL = re.search(r"^def uL : List ℕ := \[([^\]]*)\]", s, re.M).group(1)
N = len(uL.split(","))
R = (n + 3) // 6
T = {int(k): [int(x) for x in v.split(",")] if v.strip() else []
     for k, v in re.findall(r"^def T(\d+) : List ℕ := \[([^\]]*)\]", s, re.M)}

def parse(t, i):
    c = t[i]
    if c == 0: return (0, None, None, None, i, i + 1, 0)
    if c == 1: return (1, None, None, None, i, i + 3, 1)
    assert c in (2, 3), (n, c)
    l = parse(t, i + 2); r = parse(t, l[5])
    return (c, t[i + 1], l, r, i, r[5], l[6] + r[6])

def ok_tree(m):
    t = T[m]; p = parse(t, 0); assert p[5] == len(t); return p

out_defs, out_thms = [], []
split_ms = {}
def emit(m, t, node, box, name):
    """returns a proof term of BoxOK n m box"""
    D0, D1, r0, r1 = box
    if node[6] * m <= budget or node[0] in (0, 1):
        k = len(out_defs)
        pn = "P%d_%d" % (m, k)
        out_defs.append("def %s : List ℕ := [%s]" % (pn, ",".join(map(str, t[node[4]:node[5]]))))
        bn = "b%d_%d" % (m, k)
        out_thms.append("theorem %s : chkB3 %d C %d %d %d %d %d %s = true := by decide +kernel"
                        % (bn, n, m, D0, D1, r0, r1, pn))
        return "(boxOK_of_chkB3 hv h1 h2 h3 h4 h5 %s)" % bn
    c, mid, l, r = node[:4]
    if c == 2:
        a = emit(m, t, l, (D0, mid, r0, r1), name); b = emit(m, t, r, (mid + 1, D1, r0, r1), name)
        return "(boxOK_splitD (mid := %d) %s %s)" % (mid, a, b)
    a = emit(m, t, l, (D0, D1, r0, mid), name); b = emit(m, t, r, (D0, D1, mid + 1, r1), name)
    return "(boxOK_splitR (mid := %d) %s %s)" % (mid, a, b)

mthm = re.findall(r"^theorem (m\w+) : chkM3 \d+ C (\d+) = true := by decide \+kernel$", s, re.M)
assert mthm
costs = []
for name, m in mthm:
    m = int(m); p = ok_tree(m); costs.append((p[6] * m, m, p[6]))
    if budget and p[6] * m > budget:
        d0 = len(out_defs)
        pf = emit(m, T[m], p, (0, N, 0, R), name)
        out_thms.append("theorem s%s : SuppAll %d %d :=\n  suppAll_of_boxOK hv (N := %d) (R := %d) (by decide +kernel) (by decide +kernel)\n    %s"
                        % (name, n, m, N, R, pf))
        split_ms[name] = len(out_defs) - d0
if not budget:
    for c in sorted(costs)[-8:]: print(n, "cost", c)
    sys.exit(0)

s = s.replace("import Erdos883.CnCheck3\n", "import Erdos883.CnSplit\n", 1)
s = s.replace("\nnamespace Erdos883.Cn.N%d\n" % n,
              "\nset_option Elab.async false\n\nnamespace Erdos883.Cn.N%d\n" % n, 1)
if split_ms:
    s = s.replace("checked with CnCheck2). -/",
                  "checked with CnCheck2; large `m` split into boxes by agent L11's CnSplit). -/", 1)
    # insert piece defs and box theorems before the statement / top theorem
    blk = "\n".join(out_defs) + "\n\n" + "\n".join(out_thms) + "\n"
    if "theorem statement" in s:
        i = s.index("\n/-- The main statement")
        s = s[:i] + "\n" + blk + s[i:]
        names = [nm for nm, _ in mthm]
        old = re.search(r"  statement_of_parts3 hv h1 h2 h3 h4 h5 \(by\n    intro m h1 h2\n    have h3 : m ≤ (\d+) := by omega\n    interval_cases m\n((?:    · exact m\w+\n)+)    \)\n", s)
        assert old, "statement shape"
        K = int(old.group(1))
        ex = re.findall(r"    · exact (m\w+)\n", old.group(2))
        assert ex == names and len(ex) == K
        new = "  statement_of_suppAll (by\n    intro m hm1 hm2\n    have hm3 : m ≤ %d := by omega\n    interval_cases m\n" % K
        for nm in ex:
            new += ("    · exact s%s\n" % nm) if nm in split_ms else ("    · exact suppAll_of_chkM3 hv h1 h2 h3 h4 h5 %s\n" % nm)
        new += "    )\n"
        s = s[:old.start()] + new + s[old.end():]
    else:
        assert len(mthm) == 1 and mthm[0][0] == "mtop"
        i = s.index("\ntheorem top")
        s = s[:i] + "\n" + blk + s[i:]
        k = s.count("  statement_one_m3 hv h1 h2 h3 h4 h5 mtop\n"); assert k == 1
        s = s.replace("  statement_one_m3 hv h1 h2 h3 h4 h5 mtop\n", "  statement_one_suppAll smtop\n")
    # drop the unsplit chkM3 theorems for split m (their trees are checked by pieces instead)
    for nm in split_ms:
        s, k = re.subn(r"^theorem %s : chkM3 \d+ C \d+ = true := by decide \+kernel\n" % nm, "", s, flags=re.M)
        assert k == 1
open(dst, "w").write(s)
print(n, "split", {k: v for k, v in split_ms.items()}, "maxcost", max(costs))
