#!/usr/bin/env python3
"""Check that ci/base.txt and ci/shards/*.txt form a valid build partition.

Run from the `lean/` directory. It checks that:
  * the base set is closed under project imports;
  * every module in a shard imports only modules of the same shard, the base, or outside the project;
  * no module is listed twice.
Modules not listed anywhere are built by the final job (on top of all shards).
"""
import glob
import os
import sys


def module_of(path):
    return path[:-5].replace("/", ".")


def main():
    files = [os.path.join(dp, f) for dp, _, fs in os.walk("Erdos883") for f in fs if f.endswith(".lean")]
    files += ["Erdos883.lean"]
    imports = {}
    for path in files:
        with open(path, encoding="utf-8") as fh:
            imports[module_of(path)] = [ln.split()[1] for ln in fh if ln.startswith("import ")]
    local = {m: [i for i in v if i in imports] for m, v in imports.items()}

    def read(path):
        with open(path) as fh:
            return [ln.strip() for ln in fh if ln.strip()]

    base = set(read("ci/base.txt"))
    errors = []
    seen = set(base)
    for m in base:
        if m not in local:
            errors.append(f"base: unknown module {m}")
            continue
        for i in local[m]:
            if i not in base:
                errors.append(f"base: {m} imports {i}, which is not in the base")
    shards = sorted(glob.glob("ci/shards/*.txt"))
    for sh in shards:
        mods = set(read(sh))
        dup = mods & seen
        if dup:
            errors.append(f"{sh}: listed twice: {sorted(dup)[:5]}")
        seen |= mods
        for m in mods:
            if m not in local:
                errors.append(f"{sh}: unknown module {m}")
                continue
            for i in local[m]:
                if i not in mods and i not in base:
                    errors.append(f"{sh}: {m} imports {i} from outside its shard and the base")
    rest = set(local) - seen
    print(f"modules: {len(local)}; base: {len(base)}; shards: {len(shards)} "
          f"({len(seen) - len(base)} modules); final job: {len(rest)}")
    if errors:
        print("\n".join(errors[:50]))
        sys.exit(1)
    print("partition OK")


if __name__ == "__main__":
    main()
