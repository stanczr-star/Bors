> This archival note covers the original Appendix C supplement. For the current proofs and build instructions see [SHARP.md](SHARP.md), [GLOBAL.md](GLOBAL.md), [CMP.md](CMP.md) and the [current local report](verification/Bors_Sharp_audit.txt).

# RAR–TOV formalization upgrade — candidate source

Companion to Dorota Bors and Robert Stańczy, [arXiv:2611.28278v1](https://arxiv.org/abs/2611.28278).

**Status: not yet compiled.** The original repository reports a successful build;
this supplement has not been executed with Lean. No claim of successful new
verification is made. The shell script and Python audit are locally syntax-tested.

## Install in the existing Bors GitHub repository

Copy the contents of this overlay to the root of `stanczr-star/Bors`, preserving
folders (especially `.github/workflows`). The existing `RAR-TOV-with-Appendix-B 8.lean`
must remain in place; it is copied at build time to `RARTOVBase.lean` to create a
normal Lean import name. Do not overwrite that original file. The overlay contains
no copy of the original source. It uses Lean 4.35.0-rc3 and the full Mathlib commit
recorded in the original file.

GitHub: **Actions → Verify RAR-TOV and Appendix C → Run workflow → main**.
Alternatively, use `bash scripts/verify.sh` in the repository with Elan installed.
After a successful run, retain the workflow URL and commit, `lake-manifest.json`,
and all audit reports. If compilation fails, the first Lean error should be
corrected before making any verification claim.

## What the supplement attempts to establish

| Manuscript item | Lean declaration | Scope |
|---|---|---|
| C.14, C.15 | `AppendixC.pressure_weight_deriv`, `density_weight_deriv` | Direct derivative of the weights after q=βξ; no new analytic assumptions |
| C.17 | `AppendixC.variance_certificate`, `fluid_excess_square` | Exact integral square and positive residual; q-coordinate form |
| C.9, strict form | `AppendixC.strict_moment_CS`, `fluid_lemma` | Strictness from nonconstant weight on a positive interval; reuses existing moving-cutoff differentiation |
| C.19 | `AppendixC.fluid_slope` | Strict slope envelope, purely hydrodynamic algebra |
| C.8, C.16 | `AppendixC.pressure_H_derivative`, `density_H_derivative` | Chain rule in actual inverse enthalpy variable |
| C.31–C.32 | `PhysicalBridge.phase_x_derivative`, `phase_y_derivative` | Convert radial equations to log-radius phase ODE |
| Main compactness theorem | `PhysicalBridge.radial_branch_compactness` | Apply already formalized sharp root to a finite physical radial branch, given positivity, wedge, horizon margin, and initial barrier entry |

## Mathematical note on the new strict inequality

With L=cutoff, f=energyOccupation, S=sigma, A=∫f S³, B=∫f S, C=∫f/S,
let t=B/A. Define V=∫₀ᴸ (f/S)(1−t S²)². Direct expansion gives
A V=AC−B². The function f(1−t S²)²/(L+1) is continuous and nonnegative,
positive at at least one of L/3 and 2L/3 because S²=q(q+2) is strictly
increasing. It is a pointwise lower bound for the singular square on (0,L).
This proves V>0 without relying on equality cases of Cauchy–Schwarz. The
hydrodynamic excess in C.17 is exactly Ckin V in the energy coordinate.
The analytic transport/differentiation lemmas are shared with the existing
kinetic proof; this is not a completely independent re-formalization of all
moving-endpoint calculus in the original ξ coordinate.

## Audit policy

The CI runs the original base and both supplement modules, prints transitive
axiom dependencies of the major theorems, and fails if a required audit line
is absent, an unfinished proof is reported, or a dependency outside propext,
Classical.choice, Quot.sound appears. This is not a proof of correspondence
between every manuscript assertion and Lean; that still requires review.

## Remaining work (even if CI succeeds)

- The exact slide-to-energy normalization and change of variables, including
  equivalence of the original densitySlide and pressureSlide definitions.
- Full independent original-coordinate Appendix C differentiation and the
  vacuum-normalized enthalpy integral (C.18), smoothness of every order, C.20,
  the higher-order relativistic correction (C.28–C.30), and the strict radiation
  comparison obstruction. Existing Appendix B covers leading endpoint laws.
- Derive all physical-branch hypotheses on arbitrary regular-center solutions
  and connect to their maximal continuation. No global existence, finite vacuum
  radius, or global uniqueness is claimed by this supplement.
- Conditional surface asymptotics and the simpler Lambert/barrier root, and
  the explicit mass–radius corollary from the sharp bound. The existing base
  contains the sharp root enclosure and conditional path theorem, not all of
  these additional results.

Do not change the manuscript acknowledgment to say that all of Appendix C is
Lean-verified until its statements are actually matched and checked.
