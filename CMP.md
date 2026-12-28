# Lean proofs for the December kinetic manuscript

Dorota Bors and Robert Stańczy

*Kinetic moment estimates and a one-sided Lyapunov barrier for the relativistic fermionic Michie–King equation*

The numbering below follows the revised CMP manuscript of 28 December 2026.
The [original preprint](https://arxiv.org/abs/2611.28278) and the [earlier Lean project](https://github.com/stanczr-star/Bors/tree/b7c5fdcd863435fa9a4a245bbabc775d12dad498) identify the starting point for this extension.

See the [new proof guide](SHARP.md) for the sharp slope theorem, the exact interval of comparison laws and the rational certificates.

Read the [global existence and uniqueness guide](GLOBAL.md) for Corollary 1.3 and the proof that every regular cutoff star has a finite first vacuum radius.

## Reproduce the check

Use Bash 4 or later, Python 3, Git and [Elan](https://github.com/leanprover/elan).
From the directory containing this guide run

```bash
bash scripts/verify_cmp.sh
```

The script copies `RAR-TOV-with-Appendix-B 8.lean` to the import name `RARTOVBase.lean`, preserving the original. It stops if the two files already exist and differ. It then obtains the Mathlib cache for the actual imports, runs `lake build KineticCMP`, checks [four local examples](tests/CMPExamples.lean), [seven global examples](tests/GlobalExamples.lean) and [eleven extremal and comparison examples](tests/SharpExamples.lean) with warnings treated as errors, and audits the compiled declarations. The first run needs network access. The pins are Lean `v4.35.0-rc3` and Mathlib `5e72202a29439c40e312324b7ad3cfe0de53ddec`.

If the contents of this directory are installed at the root of a GitHub repository, use **Actions → Verify Kinetic CMP → Run workflow**. The [workflow](.github/workflows/verify-cmp.yml) also runs on pull requests and selected pushes to main and cmp-kinetic.

## Upload from an iPad

Use a fresh cmp-kinetic branch from main for each update. A push of Bors.zip at the branch root runs the importer. Upload the prepared archive unchanged. It contains the project files and Bors-update.json with the SHA-256 digests of the previous and proposed versions. The importer accepts the Bors-CMP-1 format and checks the verification inputs. It rejects conflicting changes and does not import workflow files. It commits the expanded sources and removes the transport ZIP from the branch tip.

After the import, a separate read-only job verifies the new commit. Open a pull request from cmp-kinetic into main after the checks pass. Review the diff, wait for the pull request checks and squash merge if available. A normal project ZIP or the earlier manual iPad archive lacks the required manifest.

After a build, use the following commands in a Lean file to inspect the central statements.

```lean
import KineticCMP

#check KineticCMP.Sharp.sharp_slope
#check KineticCMP.Sharp.slope_supremum
#check KineticCMP.Sharp.uniform_comparison_iff
#check KineticCMP.Sharp.star_comparison_iff
#check KineticCMP.RAR.global_density
#check KineticCMP.RAR.first_vacuum_radius
#check KineticCMP.RAR.global_sonic
#check KineticCMP.XYReachable.bounds
#check KineticCMP.RAR.Branch.radial_bounds
#check KineticCMP.RAR.Branch.radius
#check KineticCMP.RAR.Branch.no_light_rings
#check KineticCMP.RAR.physical_sonic_RAR

#print KineticCMP.RAR.Branch
#print KineticCMP.RAR.Vacuum
#print KineticCMP.Bounds
#print KineticCMP.PhysicalSonicConclusion
#print axioms KineticCMP.RAR.physical_sonic_RAR
```

## What the proof establishes

Use $x=2Gm/(rc^2)$, $y=8\pi G r^2\rho/c^2$, $w=P/(\rho c^2)$ and $a=d(P/c^2)/d\rho$. All table entries are relative to the `KineticCMP` namespace.

| Manuscript result | Lean declaration | Source |
|---|---|---|
| Theorem 1.1, strict inequalities and supremum | `Sharp.sharp_EOS`, `Sharp.slope_supremum`, `Sharp.fixed_ratio_enthalpy` | [Extremal](KineticCMP/Extremal.lean) |
| Theorem 1.2, smooth phase | `regular_bounds`, `RAR.Branch.radial_bounds` | [Path](KineticCMP/Path.lean) and [Radial](KineticCMP/Radial.lean) |
| Theorem 1.2, density jumps and vacuum limit | `XYReachable.bounds`, `piecewise_surface` | [Interfaces](KineticCMP/Interfaces.lean) and [Surface](KineticCMP/Surface.lean) |
| Corollary 1.3, existence, uniqueness and finite radius | `RAR.global_density`, `RAR.first_vacuum_radius` | [Global proof guide](GLOBAL.md) |
| Corollary 1.3, strict surface and radius estimates | `RAR.Branch.surface_half`, `RAR.Branch.radius` | [Radial](KineticCMP/Radial.lean) |
| Corollary 1.4 and Remark 8.1 | `optical_bounds`, `optical_refined_bound`, `optical_rate` | [Optics](KineticCMP/Optics.lean) |
| Pressure-matched phase interface | `XYReachable.no_interface_light_ring` | [Interfaces](KineticCMP/Interfaces.lean) |
| Matched fluid, surface and exterior | `RAR.Branch.surface_deriv`, `RAR.Branch.no_light_rings`, `RAR.Branch.increasing_optical_radius` | [Matching](KineticCMP/Matching.lean) |
| Dilute limits for the cutoff distribution | `RAR.sonicLaw`, `RAR.sonicB_eq` | [DiluteRAR](KineticCMP/DiluteRAR.lean) |
| Theorem 1.5, logarithmic and physical radius | `sonic_crossing`, `RAR.physical_sonic_RAR` | [Sonic](KineticCMP/Sonic.lean), [PhysicalSonic](KineticCMP/PhysicalSonic.lean) and [Results](KineticCMP/Results.lean) |
| Theorem 4.2, exact interval | `Sharp.uniform_comparison_iff`, `Sharp.comparison_strict`, `Sharp.outside_fails` | [Comparison](KineticCMP/Comparison.lean) |
| Proposition 4.3, rational enclosures | `Sharp.two_fifths`, `Sharp.M_enclosure`, `Sharp.k_enclosure` | [Enclosure](KineticCMP/Enclosure.lean) |
| Corollary 4.4, comparison along complete profiles | `Sharp.star_comparison_iff`, `Sharp.outside_star` | [StarComparison](KineticCMP/StarComparison.lean) |

### Compactness

Under the local slope hypothesis $0<w\le 1/3$ and $0<a\le 3w(1+w)/(1+9w)$, set $\tau=\max(1,y/x)$. The proof gives

$$
\frac{x}{1-x}<Z(\tau)=\frac{(3-\tau)(16\tau-7)}{6\tau(\tau+2)}\le 1,
\qquad x<\frac12.
$$

[Center](KineticCMP/Center.lean) derives $x\to0$ and $y/x\to3$ from the regular RAR mass equation. [Graph](KineticCMP/Graph.lean) checks the rational identities and positivity of the seventh-degree polynomial. [Fence](KineticCMP/Fence.lean) and [Compactness](KineticCMP/Compactness.lean) use a left-hand comparison at the first contact, including the corner at $y/x=1$. The argument derives strict entry from the limiting centre. It does not require an initial point below the graph.

For the general phase equations, `XYReachable` records the finite history up to any chosen interior radius. Each phase uses its own differentiable extension at its endpoints. A jump preserves $x$ and decreases $y$ weakly. At a continuous vacuum end, `piecewise_surface` uses continuity of $x$ and the left mass equation, so earlier density jumps are allowed. For the smooth cutoff family the surface estimate is $R>4Gm(R)/c^2$.

### Optical estimate

The full rational graph yields the exact inequalities

$$
3x+wy<\frac{1671}{1000}<\frac{41}{24}<2,\qquad
\frac{2-3x-wy}{2(1-x)}>\frac7{24}.
$$

`NullCircleAt` encodes the null condition and the radial geodesic equation for an equatorial circle. They imply $r\Phi'=1$. The formal proof excludes their simultaneous satisfaction. At a phase interface it assumes the two metric equations and equality of $x$ and $wy$ on the two traces.

For the cutoff star, `stellarPhi` uses $\Phi(R)-H$ inside and the Schwarzschild potential outside. The proof derives the common derivative at $R$ and strict increase of $r e^{-\Phi(r)}$ on all positive radii. It works with the two coordinate equations for circular orbits. A derivation of those equations from a general theory of Lorentzian manifolds lies outside the formalization.

### Sonic crossing

For fixed $\kappa>0$ and $\chi\ge0$, let $b=4a/(1+w)$. The differentiated integral estimates give $b/H,b'\to8/5$ and $w/H,w'\to2/7$ as $H\downarrow0$. Here primes are derivatives in $H$. The proof differentiates the singular third moment by isolating an integrable weight on a fixed interval.

[SonicBounds](KineticCMP/SonicBounds.lean) supplies a common dilute interval. [Enthalpy](KineticCMP/Enthalpy.lean) connects $H=-\log(1-\kappa u)$ to the radial potential equation. The threshold $H_*(\kappa,\chi)>0$ is existential and chosen before the branch and its physical scales. The auxiliary $1/1000$ bound in the proof is only one of several smallness conditions.

For $H_c<H_*$ the defect $(1+b)x+wy-b$ has exactly one zero and has positive radial derivative there. The proof gives unique critical points and strict global maxima on $(0,R)$ for $r^2\rho$ and $m/r$, respectively, at $0<r_s<r_m<R$. The compactness and optical estimates hold without this smallness restriction.

## Scope of the radial assumptions

`RAR.Branch` specifies positive physical scales, regular centre data, the open TOV domain $x<1$, the mass and cutoff differential equations, and a positive physical cutoff on $(0,R)$. Its definition contains neither the $1/2$ bound nor any crossing or maximum assumption. `RAR.exists_regular_branch` supplies a local branch from the earlier fixed-point construction.

`RAR.Vacuum` adds continuity of mass and cutoff at a finite $R$ and $u(R)=0$. Positivity of the total mass follows from the mass equation. The local estimates can be used with these endpoint data directly. For the RAR model the [global construction](GLOBAL.md) now derives the endpoint and uniqueness from the central datum. Numerical trajectories remain outside the formalization.

## Audit and provenance

The [audit](scripts/check_cmp.py) inspects the declarations of all extension modules, including private helpers. It rejects new axioms or dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. A second pass issues `#print axioms` for the public theorem inventory and checks completeness. Generated projections and equation lemmas also appear in this inventory.

Local reports are written under `.lake/cmp-audit/`. When the workflow runs on GitHub, the artifact `kinetic-cmp-verification` contains the reports and the dependency lock. Inspect `sharp-statements.log`, `statements.log`, `build.log`, `examples.log`, `audit.log`, `theorems.tsv` and `axioms.log`. Run `python3 scripts/check_cmp.py audit` to repeat just the audit after a successful build.

The proofs and verification tools were prepared with OpenAI ChatGPT assistance. Lean checks the formal statements. Their correspondence with the physical assumptions in the manuscript is a separate mathematical judgment.
