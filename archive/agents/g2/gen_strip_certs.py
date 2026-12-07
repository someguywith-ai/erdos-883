# Generates lean/Erdos883/AsymZ2StripCerts/ZSxx.lean (strip certificates for n >= P7).
hint = {(6, 45): 8}
for ia in range(1, 20):
    L = []
    L.append("import Erdos883.AsymZ2StripTop\n")
    L.append("/-! Strip box `ia = %d`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/\n" % ia)
    L.append("set_option maxRecDepth 100000\nset_option Elab.async false\n")
    L.append("namespace Erdos883.AsymZ2StripCerts\n\nopen Erdos883.AsymZ2 Erdos883.Mid\n")
    for i in range(55):
        M = hint.get((ia, i), 6)
        L.append("theorem z%02d_%02d : stripOneZ %d %d %d %d = true := by\n  decide +kernel\n" % (ia, i, ia, i, M, M))
    L.append("theorem len%02d : (stripSubs %d).length = 55 := by decide +kernel\n" % (ia, ia))
    arms = "\n".join("  | %d, _ => exact ⟨%d, %d, z%02d_%02d⟩" % (i, hint.get((ia, i), 6), hint.get((ia, i), 6), ia, i) for i in range(55))
    L.append("theorem passes%02d : StripPassesZ %d := by\n  intro i hi\n  rw [len%02d] at hi\n  match i, hi with\n%s\n  | k + 55, h => exact absurd h (by omega)\n" % (ia, ia, ia, arms))
    L.append("end Erdos883.AsymZ2StripCerts\n")
    open('/home/user/erdos883/lean/Erdos883/AsymZ2StripCerts/ZS%02d.lean' % ia, 'w').write("\n".join(L))
