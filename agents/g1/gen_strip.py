# Generate strip certificate modules for G1 (AsymSoundCerts/...).
# usage: gen_strip.py hints.txt TAG N1 N2 e W outdir
# hints.txt lines: "ia i Mb Mt"
import sys, os, collections
hf, tag, N1, N2, e, W, outdir = sys.argv[1:8]
H = collections.defaultdict(dict)
for line in open(hf):
    p = line.split()
    if len(p) != 4: continue
    ia, i, mb, mt = map(int, p)
    H[ia][i] = (mb, mt)
I = f"(⟨{N1}, {N2}, {e}, {W}⟩ : Erdos883.Mid.Iv)"
os.makedirs(outdir, exist_ok=True)
for ia in range(1, 20):
    hs = H[ia]
    L = len(hs)
    assert sorted(hs) == list(range(L)), (ia, L)
    mod = f"{tag}S{ia:02d}"
    out = [f"import Erdos883.AsymSoundTab", "import Erdos883.MidCertLib", "",
           f"/-! Strip box `ia = {ia}` on `[{N1}, {N2}]` (G1, agents/g1/gen_strip.py). -/", "",
           "set_option maxRecDepth 100000", "set_option Elab.async false", "",
           f"namespace Erdos883.AsymSoundCerts.{tag}", "",
           "open Erdos883.Mid Erdos883.AsymSound", ""]
    for i in range(L):
        mb, mt = hs[i]
        out.append(f"theorem s{ia:02d}_{i:02d} : stripOne {I} (mdlA {I}) {ia} {i} {mb} {mt} = true := by\n  decide +kernel\n")
    out.append(f"theorem strip{ia:02d} : StripPasses {I} (mdlA {I}) {ia} :=")
    out.append(f"  strip_of_all (L := {L}) (by decide +kernel) (fun i hi => by")
    out.append(f"    interval_cases i")
    out.append("    exacts [" + ", ".join(f"⟨_, _, s{ia:02d}_{i:02d}⟩" for i in range(L)) + "])")
    out.append("")
    out.append(f"end Erdos883.AsymSoundCerts.{tag}")
    open(os.path.join(outdir, mod + ".lean"), "w").write("\n".join(out) + "\n")
print("ok")
