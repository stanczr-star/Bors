"""Fail closed on unfinished proofs and unexpected transitive axiom dependencies."""
import re, sys
from pathlib import Path
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
required = {
    'RARTOV.AppendixB.exists_physical_regular_TOV',
    'RARTOV.AppendixB.polytropic_low_asymptotic',
    'RARTOV.AppendixB.radiation_relativistic_asymptotic',
    'RARTOV.moments_path_diagonal_compactness_certified',
    'RARTOV.AppendixC.pressure_weight_deriv',
    'RARTOV.AppendixC.density_weight_deriv',
    'RARTOV.AppendixC.strict_moment_CS',
    'RARTOV.AppendixC.fluid_lemma',
    'RARTOV.AppendixC.fluid_slope',
    'RARTOV.AppendixC.pressure_H_derivative',
    'RARTOV.AppendixC.variance_certificate',
    'RARTOV.AppendixC.fluid_excess_square',
    'RARTOV.AppendixB.hasDerivAt_densityEnergy',
    'RARTOV.AppendixB.hasDerivAt_pressureMass',
    'RARTOV.AppendixB.kinetic_EOS_field_domination',
    'RARTOV.AppendixC.density_H_derivative',
    'RARTOV.PhysicalBridge.phase_x_derivative',
    'RARTOV.PhysicalBridge.phase_y_derivative',
    'RARTOV.PhysicalBridge.radial_branch_compactness',
}
seen = set()
for file in sys.argv[1:]:
    data = Path(file).read_text()
    if re.search(r'declaration uses [\'\"]?sorry|sorryAx|\berror:', data, re.I):
        raise SystemExit(f'Unfinished proof or compiler error in {file}')
    for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", data):
        seen.add(name)
        unexpected = {d.strip() for d in deps.split(',') if d.strip()} - allowed
        if unexpected:
            raise SystemExit(f'{name}: unexpected axioms {unexpected}')
    seen.update(re.findall(r"'([^']+)' does not depend on any axioms", data))
if required - seen:
    raise SystemExit(f'Missing audit output: {sorted(required-seen)}')
print(f'PASS: {len(seen)} audited declarations; only allowed standard axioms.')
