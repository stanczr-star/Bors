#!/usr/bin/env python3
"""Select the mathlib cache and audit the declarations built by Lake."""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(".lake/cmp-audit")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "KineticCMP.Sharp.I_strictAnti",
    "KineticCMP.Sharp.I_tangent",
    "KineticCMP.Sharp.Q_surj",
    "KineticCMP.Sharp.Q_strictMono",
    "KineticCMP.Sharp.V_spec",
    "KineticCMP.Sharp.filled_ratios",
    "KineticCMP.Sharp.kineticW_lt_slope",
    "KineticCMP.Sharp.kineticW_strictMono",
    "KineticCMP.Sharp.kineticW_param",
    "KineticCMP.Sharp.slope_lt_ball",
    "KineticCMP.Sharp.ball_lt_envelope",
    "KineticCMP.Sharp.sharp_slope",
    "KineticCMP.Sharp.sharp_EOS",
    "KineticCMP.Sharp.cold_weight",
    "KineticCMP.Sharp.cold_ball",
    "KineticCMP.Sharp.cold_family",
    "KineticCMP.Sharp.fixed_ratio_enthalpy",
    "KineticCMP.Sharp.slope_lub_fixed",
    "KineticCMP.Sharp.slope_supremum",
    "KineticCMP.Sharp.L_support",
    "KineticCMP.Sharp.L_lower",
    "KineticCMP.Sharp.exact_minimum",
    "KineticCMP.Sharp.unique_minimizer",
    "KineticCMP.Sharp.min_strict",
    "KineticCMP.Sharp.M_bounds",
    "KineticCMP.Sharp.endpoint_order",
    "KineticCMP.Sharp.interval_iff",
    "KineticCMP.Sharp.ray_limit",
    "KineticCMP.Sharp.ray_infimum",
    "KineticCMP.Sharp.fixed_ray_infimum",
    "KineticCMP.Sharp.comparison_strict",
    "KineticCMP.Sharp.comparison_fixed_iff",
    "KineticCMP.Sharp.uniform_comparison_iff",
    "KineticCMP.Sharp.comparison_enthalpy_iff",
    "KineticCMP.Sharp.strict_open_iff",
    "KineticCMP.Sharp.outside_fails",
    "KineticCMP.Sharp.star_strict",
    "KineticCMP.Sharp.reverse_near_centre",
    "KineticCMP.Sharp.outside_star",
    "KineticCMP.Sharp.star_comparison_iff",
    "KineticCMP.Sharp.rational_certificate",
    "KineticCMP.Sharp.rational_upper",
    "KineticCMP.Sharp.M_enclosure",
    "KineticCMP.Sharp.k_enclosure",
    "KineticCMP.Sharp.two_fifths",
    "KineticCMP.Sharp.admissible_laws",
    "KineticCMP.Sharp.third_fails",
    "KineticCMP.RAR.first_vacuum_radius",
    "KineticCMP.RAR.vacuum_unique_density",
    "KineticCMP.RAR.Star.admissible_radii",
    "KineticCMP.RAR.center_unique",
    "KineticCMP.RAR.interior_unique",
    "KineticCMP.RAR.overlap",
    "KineticCMP.RAR.vacuum_unique",
    "KineticCMP.RAR.radius_maximal",
    "KineticCMP.RAR.density_param",
    "KineticCMP.RAR.enthalpy_param",
    "KineticCMP.RAR.no_infinite_branch",
    "KineticCMP.RAR.Branch.mass_radius_ceiling",
    "KineticCMP.RAR.Branch.finite_limits",
    "KineticCMP.RAR.extend_at",
    "KineticCMP.RAR.union_branch",
    "KineticCMP.RAR.finite_maximal",
    "KineticCMP.RAR.maximal_vacuum_limit",
    "KineticCMP.RAR.global_cutoff",
    "KineticCMP.RAR.global_density",
    "KineticCMP.RAR.global_enthalpy",
    "KineticCMP.RAR.Branch.unique_completion",
    "KineticCMP.RAR.Star.unique",
    "KineticCMP.RAR.Star.first_vacuum",
    "KineticCMP.RAR.Star.first_matter_zero",
    "KineticCMP.RAR.Star.radius_bound",
    "KineticCMP.RAR.Star.compactness",
    "KineticCMP.RAR.Star.mass_equation",
    "KineticCMP.RAR.Star.pressure_equation",
    "KineticCMP.RAR.Star.cutoff_deriv_zero",
    "KineticCMP.RAR.Star.density_deriv_zero",
    "KineticCMP.RAR.Star.pressure_deriv_zero",
    "KineticCMP.RAR.Star.no_light_rings",
    "KineticCMP.RAR.global_star",
    "KineticCMP.RAR.global_sonic",
    "KineticCMP.Reachable.compactness",
    "KineticCMP.regular_bounds",
    "KineticCMP.optical_bounds",
    "KineticCMP.Bounds.no_circle",
    "KineticCMP.no_schwarzschild_light_ring",
    "KineticCMP.XYReachable.no_interface_light_ring",
    "KineticCMP.XYReachable.bounds",
    "KineticCMP.piecewise_surface",
    "KineticCMP.sonic_crossing",
    "KineticCMP.RAR.sonic_crossing_RAR",
    "KineticCMP.RAR.physical_sonic_RAR",
    "KineticCMP.RAR.Branch.radial_bounds",
    "KineticCMP.RAR.Branch.surface_half",
    "KineticCMP.RAR.Branch.no_interior",
    "KineticCMP.RAR.Branch.no_exterior",
    "KineticCMP.RAR.Branch.no_light_rings",
    "KineticCMP.RAR.Branch.surface_deriv",
    "KineticCMP.RAR.Branch.increasing_optical_radius",
}

# The kernel's module data give the actual fully qualified names, independent of
# namespace nesting, attributes, comments and multiline theorem statements.
# Check every declaration here, including private helpers. Public theorems
# (including generated projections and equation lemmas) also get a text report.
DISCOVER = """import KineticCMP
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  for modName in #[MODULES] do
    let some idx := env.getModuleIdx? modName
      | throwError "module missing from KineticCMP imports: {modName}"
    let data := env.header.moduleData[idx.toNat]!
    let mut count := 0
    for c in data.constants do
      if let .axiomInfo _ := c then throwError "new axiom: {c.name}"
      for ax in (← collectAxioms c.name) do
        unless #[ALLOWED].contains ax do
          throwError "unexpected axiom {ax} in {c.name}"
      if let .thmInfo _ := c then
        if !isPrivateName c.name && !c.name.isInternal then
          -- Sibling modules can generate the same equation lemma. Attribute
          -- it once, to the module selected by the imported environment.
          let some owner := env.getModuleIdxFor? c.name
            | throwError "theorem without module: {c.name}"
          if owner == idx then
            IO.println s!"CMP-THEOREM {modName} {c.name}"
            count := count + 1
    IO.println s!"CMP-COUNT {modName} {count}"
"""


def sources():
    files = sorted(Path("KineticCMP").rglob("*.lean"))
    if not files:
        raise SystemExit("No KineticCMP source modules found")
    return [Path("KineticCMP.lean"), *files]


def cache_imports():
    pattern = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(Mathlib(?:\.\w+)*)\b", re.M)
    names = set()
    for path in [Path("RARTOVBase.lean"), Path("AppendixC.lean"), Path("PhysicalBridge.lean"),
                 *sources()]:
        names.update(pattern.findall(path.read_text(encoding="utf-8")))
    if not names:
        raise SystemExit("No mathlib imports found")
    print(*sorted(names), sep="\n")


def check_log(path):
    data = path.read_text(encoding="utf-8")
    if re.search(r"""declaration uses ['"]?sorry|sorryAx|\berror:""", data, re.I):
        raise SystemExit(f"Unfinished proof or compiler error in {path}")
    return data


def run_lean(source, log, code):
    path = OUT / source
    path.write_text(code, encoding="utf-8")
    result = subprocess.run(["lake", "env", "lean", str(path)], stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8")
    (OUT / log).write_text(result.stdout, encoding="utf-8")
    if result.returncode:
        raise SystemExit(f"{path} failed\n{result.stdout}")
    return check_log(OUT / log)


def inventory(data, modules):
    records = sorted(re.findall(r"^CMP-THEOREM (\S+) (.+)$", data, re.M))
    reports = re.findall(r"^CMP-COUNT (\S+) (\d+)$", data, re.M)
    counts = Counter(mod for mod, _ in records)
    if (Counter(mod for mod, _ in reports) != Counter(modules)
            or set(counts) - set(modules)
            or any(counts[mod] != int(n) for mod, n in reports)):
        raise SystemExit("Incomplete or inconsistent Lean module inventory")
    names = {name for _, name in records}
    if not names or len(names) != len(records):
        raise SystemExit("Empty or duplicate theorem inventory")
    if REQUIRED - names:
        raise SystemExit(f"Missing entry points: {sorted(REQUIRED - names)}")
    return records


def verify(data, expected):
    pattern = re.compile(r"^'(.+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                         r"does not depend on any axioms)\s*$", re.M)
    seen = Counter()
    for name, deps in pattern.findall(data):
        seen[name] += 1
        unexpected = {d.strip() for d in deps.split(",") if d.strip()} - ALLOWED
        if unexpected:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(unexpected)}")
    wanted = Counter(expected)
    if not wanted or seen != wanted:
        raise SystemExit(f"Incomplete axiom report. Missing {list(wanted - seen)}, "
                         f"extra or repeated {list(seen - wanted)}")


def audit():
    OUT.mkdir(parents=True, exist_ok=True)
    if (OUT / "build.log").exists():
        check_log(OUT / "build.log")
    modules = [".".join(p.with_suffix("").parts) for p in sources()]
    discover = DISCOVER.replace("MODULES", ", ".join("`" + m for m in modules))
    discover = discover.replace("ALLOWED", ", ".join("`" + a for a in sorted(ALLOWED)))
    records = inventory(run_lean("Discover.lean", "discovery.log", discover), modules)
    (OUT / "theorems.tsv").write_text(
        "module\ttheorem\n" + "".join(f"{m}\t{n}\n" for m, n in records), encoding="utf-8")
    names = [name for _, name in records]
    commands = "import KineticCMP\n\n" + "".join(f"#print axioms {n}\n" for n in names)
    verify(run_lean("AuditCMP.lean", "axioms.log", commands), names)
    for module, count in Counter(m for m, _ in records).items():
        print(f"{module}: {count}")
    print(f"PASS: {len(names)} public theorems checked. Allowed axioms: {sorted(ALLOWED)}")
    print(f"Full reports in {OUT}/")


if __name__ == "__main__":
    os.chdir(ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("imports", "audit"))
    args = parser.parse_args()
    if args.action == "imports":
        cache_imports()
    else:
        audit()
