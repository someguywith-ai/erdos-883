# Erdős #883 — working repository

Goal: complete (and honestly stress-test) the proof that for n >= n0 any A ⊆ {1..n} with |A| > f(n)
(f(n)=floor(n/2)+floor(n/3)-floor(n/6)=max |A| with G(A) bipartite; G(A): a~b iff gcd(a,b)=1) has G(A) ⊇ C_{2m+1}
for all 1 <= m <= floor(n/6).

Layout
- docs/handoff_dossier.pdf, docs/prior_transcript.txt : inherited state (read prior_transcript.txt first, ~770 lines)
- docs/STATE.md   : current proof status, DAG, open items (single source of truth; keep updated)
- docs/LOG.md     : append-only chronological log (every agent appends one entry per finding)
- src/            : inherited scripts (certify_883_bulk.py, defect.py, crt_all.py) -- DO NOT edit in place; copy to agents/<name>/
- agents/<name>/  : each agent's private workspace + REPORT.md
- results/        : raw outputs
Run scripts as:  cd src && python3 certify_883_bulk.py 31 0.10 4.64e-6 200 0.05 ;  python3 defect.py 31 0.10 4.64e-6
