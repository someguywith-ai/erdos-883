#!/usr/bin/env python3
"""Generate ci/base.txt and ci/shards/NN.txt for the sharded CI rebuild.

Run from the `lean/` directory:  python3 ci/make_partition.py
Deterministic: depends only on the Lean sources.

* base   = every module imported by at least 10 project modules, plus everything those import.
* final  = modules (outside the base) that transitively import 50 or more non-base modules:
           the top-level assembly, built last on top of everything else.
* shards = the remaining modules, grouped into import-connected components and packed into
           40 shards of similar total source size (a rough proxy for build time).
"""
import collections
import heapq
import os
import sys

IN_DEGREE = 10
TOP = 50
NSHARDS = 40


def main():
    files = [os.path.join(dp, f) for dp, _, fs in os.walk("Erdos883") for f in fs if f.endswith(".lean")]
    files.append("Erdos883.lean")
    imports, size = {}, {}
    for path in files:
        m = path[:-5].replace("/", ".")
        with open(path, encoding="utf-8") as fh:
            imports[m] = [ln.split()[1] for ln in fh if ln.startswith("import ")]
        size[m] = os.path.getsize(path)
    local = {m: [i for i in v if i in imports] for m, v in imports.items()}

    sys.setrecursionlimit(100000)
    closure = {}

    def clo(m):
        if m not in closure:
            s = set()
            for i in local[m]:
                s.add(i)
                s |= clo(i)
            closure[m] = frozenset(s)
        return closure[m]

    for m in sorted(local):
        clo(m)
    indeg = collections.Counter(i for v in local.values() for i in v)
    base = set()
    for m in local:
        if indeg[m] >= IN_DEGREE:
            base.add(m)
            base |= closure[m]
    top = {m for m in local if m not in base and len(closure[m] - base) >= TOP}
    rest = sorted(m for m in local if m not in base and m not in top)

    parent = {m: m for m in rest}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for m in rest:
        for i in local[m]:
            if i in parent:
                a, b = find(m), find(i)
                if a != b:
                    parent[max(a, b)] = min(a, b)
    comps = collections.defaultdict(list)
    for m in rest:
        comps[find(m)].append(m)
    comps = sorted(comps.values(), key=lambda c: (-sum(size[x] for x in c), min(c)))

    bins = [(0, i, []) for i in range(NSHARDS)]
    heapq.heapify(bins)
    for c in comps:
        w, i, lst = heapq.heappop(bins)
        lst.extend(c)
        heapq.heappush(bins, (w + sum(size[x] for x in c), i, lst))

    os.makedirs("ci/shards", exist_ok=True)
    with open("ci/base.txt", "w") as fh:
        fh.write("\n".join(sorted(base)) + "\n")
    for w, i, lst in sorted(bins, key=lambda b: b[1]):
        with open(f"ci/shards/{i:02d}.txt", "w") as fh:
            fh.write("\n".join(sorted(lst)) + "\n")
        print(f"shard {i:02d}: {len(lst):4d} modules, {w / 1e6:.2f} MB of source")
    print(f"base: {len(base)} modules; final job: {len(top)} modules")


if __name__ == "__main__":
    main()
