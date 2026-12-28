"""Structural, replay, and dependency checks. Python 3.11+ and Lean 4.36."""
from pathlib import Path
import os
import json
import re
import subprocess
import sys
import tomllib


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def unique_fields(entries):
    require(len(dict(entries)) == len(entries), "Repeated JSON key")
    return dict(entries)


root = Path(".")
files = []
for folder, dirs, entries in os.walk(root):
    dirs[:] = [d for d in dirs if d not in {".lake", ".git"}]
    for d in dirs:
        require(not (Path(folder) / d).is_symlink(), f"Indirect directory {d}")
    files.extend(Path(folder) / f for f in entries if f.endswith(".lean"))
files.sort()
cfg = json.loads(Path("comparator.json").read_text(), object_pairs_hook=unique_fields)
names = cfg["theorem_names"]
legal = {"propext", "Quot.sound", "Classical.choice"}


def layout():
    for f in ["formalization.yaml", "README.md", "LICENSE", "comparator.json",
              "Challenge.lean", "Solution.lean", "Audit.lean"]:
        require(Path(f).is_file() and not Path(f).is_symlink(), f"Missing regular file {f}")
    require(set(cfg) == {"challenge_module", "solution_module", "theorem_names",
                         "permitted_axioms"}, "Unexpected comparator keys")
    require((cfg["challenge_module"], cfg["solution_module"]) == ("Challenge", "Solution"),
            "Unexpected modules")
    require(len(names) == len(set(names)) == 11, "Unexpected theorem list")
    require(set(cfg["permitted_axioms"]) == legal and len(cfg["permitted_axioms"]) == 3,
            "Unexpected list of permitted dependencies")
    lake = tomllib.loads(Path("lakefile.toml").read_text())
    require("allowNonModules" not in lake and "allowNonModules" not in Path("lakefile.toml").read_text(),
            "Unexpected module override")
    forbidden = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")
    for path in files:
        require(path.is_file() and not path.is_symlink() and
                not any(p.is_symlink() for p in path.parents), f"Indirect path {path}")
        source = path.read_text(encoding="utf-8")
        lines = source.splitlines()
        challenge = path == Path("Challenge.lean")
        require(lines[0] == "module", f"Header missing in {path}")
        require(len(lines) <= (1000 if challenge else 10000), f"Too many lines in {path}")
        if challenge:
            require(path.stat().st_size <= 100 * 1024, "Challenge exceeds 100 KiB")
            require(all(m.startswith("Mathlib.") for m in re.findall(
                r"(?m)^(?:public )?import (\S+)", source)), "Challenge imports project code")
            declarations = re.findall(r"(?m)^public theorem (\w+)", source)
            require(["AlmostPerfectNumbers." + t for t in declarations] == names,
                    "Different declarations in Challenge and comparator")
            require(forbidden.findall(source) == ["sorry"] * len(names), "Check template holes")
        else:
            require(not forbidden.search(source), f"Forbidden token in {path}")
        print(f"{path}: {len(lines)} lines, {path.stat().st_size} bytes")
    print(f"PASS {len(files)} regular Lean modules, 11 template holes only, 4 configuration keys")


def replay():
    for f in files:
        mod = ".".join(f.with_suffix("").parts)
        res = subprocess.run(["leanchecker", "--verbose", mod], check=True,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(f"replaying {mod}" in res.stdout.splitlines(), f"Incomplete replay of {mod}")
        print(res.stdout.strip(), flush=True)
    print(f"PASS {len(files)}/{len(files)} modules replayed")


def statements():
    for p in [Path('Solution.lean'),*sorted(Path('Almost').glob('*.lean'))]:
        prefix = []
        for ln in p.read_text().splitlines():
            if m := re.match(r"^namespace (\S+)$", ln):
                prefix.append(m.group(1))
            if re.match(r"^end (\S+)$", ln):
                prefix.pop()
            if m := re.match(r"^public theorem (\w+)\b", ln):
                yield ".".join(prefix + [m.group(1)])

def dependencies():
    report = subprocess.check_output(["lean", "Audit.lean"], text=True)
    print(report, end="")
    seen = set()
    used = set()
    for line in report.splitlines():
        hit = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line.strip())
        require(hit is not None, f"Unexpected audit output {line}")
        name, deps = hit.groups()
        dep_set = set(deps.split(", "))
        require(name not in seen and dep_set <= legal, f"Dependencies of {name}")
        used.update(dep_set)
        seen.add(name)
    require(seen == set(statements()) and set(names) <= seen, "Incomplete theorem audit")
    require(used == legal, "Unexpected aggregate dependency set")
    print(f"PASS {len(seen)} statements, exact standard dependency set")


if __name__ == "__main__":
    {"layout": layout, "replay": replay, "dependencies": dependencies}[sys.argv[1]]()
