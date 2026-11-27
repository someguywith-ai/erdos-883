# T3 report (transcribed by lead from T3's hand-back; T3's own Write was rejected by the harness)
Pipeline: exact integers (inclusion-exclusion coprime counts), Lemma G with LB_(s) >= s+3, defect T-U and U-U incl. T-segment pads. Coprime graph; f(n)=n-#units (brute-checked n=4..22). U2(n) reproduces transcript table (4, 245, 18120).
Sweep: 7,852 distinct n in [12,355,620]: all n<3000, dense sampling to 20,000, 579 above (incl. 30030c±3, 6*2310c, six residues near 355,620). Only failure: n=13. Full (k,r,m,j) grid n=14..200 clean. => n1=14 on this pipeline (T3 states 48 to be safe w.r.t. brute-force range).
Exhaustive brute force: every A with |A|=f(n)+1 contains C_{2m+1} for all m<=q, for every n=6..41 (up to 1.8e10 subsets at n=41). n=42..47 NOT brute-forced.
Findings: T vertices as bridge links are essential (check fails at k~N otherwise); rho-ordered adversary is not the true worst case (hill-climb lowered slack, n=100: 6->4); U-U defect partner must be searched across all of U (local rho-window failed at k=|T|+1).
Caveats: sampled, no monotone argument extends finite checks to all n; proof-level gap = domination for exact LB and T-link legitimacy.
Files: pipeline.py, sample_results.jsonl, full_results.txt, brute.c, brute_out_*.txt
