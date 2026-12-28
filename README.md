# Kinetic moments and relativistic compactness

[arXiv:2611.28278](https://arxiv.org/abs/2611.28278) · [Sharp slope and comparison](SHARP.md) · [Global stars](GLOBAL.md) · [Build guide](CMP.md)

Dorota Bors · University of Łódź, Poland<br>
Robert Stańczy · University of Wrocław, Poland

## Sharp pressure slope and exact linear comparison

For $w=P/(\rho c^2)$ and $a=d(P/c^2)/d\rho$, the kinetic integrals satisfy

$$
w<a<\frac{V(3+3w)}3<\frac{3w(1+w)}{1+9w}.
$$

At every fixed $0<w<1/3$, the least upper bound of $a$ is $V(3+3w)/3$. This value is approached at exactly the prescribed ratio, for each fixed $\chi\ge 0$, as $\kappa$ tends to zero from above.

The law $\Pi=k\rho$ dominates the vertical RAR field throughout $0<x<1$ and $0<y\le 3x$ exactly when $k\in[k_-,k_+]$. Both endpoint laws give strict comparison for finite states. Lean certifies the enclosures

$$
0.38457<k_-<0.38565,\qquad 0.86435<k_+<0.86676.
$$

In particular, $k=2/5$ works and $k=1/3$ fails. Even if one tests only points on complete regular stars, the interval is unchanged. For each excluded positive $k$, the comparison reverses near the centre of some regular star.

The [proof guide](SHARP.md) gives the exact definitions of $V$ and $k_\pm$, the proof for fixed pressure ratio, and the connection with Theorems 1.1 and 4.2, Proposition 4.3 and Corollary 4.4 of the revised paper. See [eleven checked applications](tests/SharpExamples.lean) and [the theorem statements](tests/SharpStatements.lean).

```lean
import KineticCMP
open KineticCMP.Sharp

#check sharp_slope
#check slope_supremum
#check fixed_ratio_enthalpy
#check uniform_comparison_iff
#check star_comparison_iff
```

## Global existence and the first vacuum radius

For every positive central density the static RAR equations have a unique regular cutoff star with a **finite first vacuum radius** $R$. Density and pressure reach zero together. The exterior has constant mass $M=m(R)$.

$$
\frac{2Gm(r)}{rc^2}<\frac12\quad (r>0),\qquad R>\frac{4GM}{c^2}.
$$

The [global proof guide](GLOBAL.md) explains the construction from central data. The [CMP proof guide](CMP.md) covers the compactness, optical and sonic estimates. The proofs use the kinetic integrals from the original project.

| Conclusion | Lean declaration in `KineticCMP.RAR` |
|---|---|
| Exactly one star for each positive central density or enthalpy | `global_density`, `global_enthalpy` |
| Unique completion of a local regular solution | `Branch.unique_completion` |
| Unique finite first vacuum radius and equality of the physical profiles | `first_vacuum_radius`, `vacuum_unique_density` |
| Classical mass and pressure equations through the surface | `Star.mass_equation`, `Star.pressure_equation` |
| Global compactness and absence of light rings | `global_star` |
| Unique transverse sonic crossing and ordered maxima for dilute stars | `global_sonic` |

The sharper interior optical estimate is $3x+wy<1671/1000$. The optical radius increases through the surface and throughout the Schwarzschild exterior. The dilute conclusion gives $0<r_s<r_m<R$ for the maxima of $r^2\rho$ and $m/r$. Only this last conclusion requires small central enthalpy.

### Verification

Run the following command at the repository root with Elan, Git, Bash 4 or later and Python 3 installed.

```bash
bash scripts/verify_cmp.sh
```

The [Verify Kinetic CMP workflow](.github/workflows/verify-cmp.yml) runs the same command. The [local audit](verification/Bors_Sharp_audit.txt) records the source hashes, the theorem statements, 22 example checks and the axiom dependencies of 384 public theorem declarations. These include compiler-generated lemmas. The results here describe a local Lean run. A GitHub Actions run can be inspected in the Actions tab after installation. The [global examples](tests/GlobalExamples.lean) show how to apply the results from central data.

### Polynomial bounds and numerical examples

The rational bounds in Proposition 4.3 are $7.75 < \mathcal M < 7.754$. The [standalone script](checks/check_polynomials.py) checks the two polynomial expansions, integrates the polynomials exactly and locates both endpoints by testing the quadratic. From the project root run

```bash
python3 checks/check_polynomials.py
```

This check uses only the standard library with Python 3.8 or later. The [computational supplement](checks/README.md) also explains how to reproduce the numerical profiles in Section 10.

## Earlier preprint and numerical trajectory

The original preprint develops kinetic moment identities, endpoint asymptotics, a
comparison with a linear equation of state, and a filled one-sided Lyapunov
barrier for the Tolman–Oppenheimer–Volkoff (TOV) system. For regular static
isotropic configurations, the resulting compactness bound is approximately
2Gm(r)/(r c²) < 0.6734385929. If a finite surface exists, the corresponding
mass–radius estimate is R > 2.9698327676 GM/c². The precise hypotheses and
exact definitions of the constants are stated in the manuscript.

### RAR–TOV trajectory and Lyapunov barrier

![RAR–TOV trajectory and filled Lyapunov barrier](rar-tov.png)

The red curve is an illustrative numerical trajectory.
The filled Lyapunov barrier gives the compactness bound
2Gm(r)/(rc²) < X* ≈ 0.67343859.
The numerical trajectory itself is not Lean-certified.

### Earlier RAR and Appendix C workflow

- **Status:** Success
- **Duration:** 2 minutes 47 seconds
- **Workflow:** Verify RAR-TOV and Appendix C #9
- **Commit:** `64eb878`
- The workflow covers selected Appendix C results and the physical TOV bridge.
- **Axiom audit:** Passed
- **Unfinished proofs in audited declarations:** None
- **Verification date:** 16 December 2026

<details>
<summary>Historical instructions for the separate LaTeX archive of the original preprint</summary>

The included PDF has 22 pages.

Package contents

Extract the ZIP before opening or compiling its source. Keep the files in
their existing relative locations inside RAR_Lyapunov_Appendix_C/.

File
This package contains the LaTeX source, compiled paper, and editable figure
for the cutoff Ruffini–Argüelles–Rueda (RAR), or relativistic fermionic
Michie–King, equation of state.

Purpose

README.md

This package guide.

rar-lyapunov-mass-radius.tex

Main article, including the introduction, acknowledgments, bibliography, and Appendices A–C.

rar-lyapunov-mass-radius.pdf

Compiled article.

graphics/filled-barrier.tex

Editable TikZ/PGFPlots source for the article's figure.

graphics/filled-barrier-standalone.tex

Wrapper for compiling the figure separately.

graphics/filled-barrier-standalone.pdf

Compiled vector figure.

Makefile

Optional commands for building the article and figure.

Appendices

Appendix A — Correction of the logarithmic coefficient.
Explains the coefficient required in the linear-comparator Lyapunov
potential.

Appendix B — The relativistic Michie–King/RAR equation of state from
slide 34. Presents the density and pressure integrals and their dilute
and relativistic endpoint regimes.

Appendix C — Direct density–pressure estimates in enthalpy variables.
Starts from the formulas of Bors and Stańczy and develops the
density–pressure lemma, compressibility and slope estimates, endpoint
asymptotics, the TOV equations in enthalpy form, and the comparison
leading to the filled barrier.

Requirements

Use a full TeX Live or MiKTeX installation, or Overleaf, with pdfLaTeX.

The article uses fontenc, inputenc, lmodern, microtype, geometry,
amsmath, amssymb, amsthm, mathtools, booktabs, tikz,
pgfplots, and hyperref. PGFPlots is configured with compatibility
level 1.18. The separate figure wrapper also requires standalone.

The bibliography is embedded in the article source; no separate .bib
file, BibTeX run, or Biber run is needed. latexmk and Make are optional
build conveniences.

Compile the article locally

Open a terminal in the extracted RAR_Lyapunov_Appendix_C folder and run:

latexmk -pdf -interaction=nonstopmode -halt-on-error rar-lyapunov-mass-radius.tex

Alternatively, run pdfLaTeX twice to resolve references:

pdflatex -interaction=nonstopmode -halt-on-error rar-lyapunov-mass-radius.tex
pdflatex -interaction=nonstopmode -halt-on-error rar-lyapunov-mass-radius.tex

Both methods write rar-lyapunov-mass-radius.pdf in the same folder.
If references remain unresolved after an edit, run pdfLaTeX again or use
latexmk to manage the required passes.

Compile on Overleaf

Create a project by uploading RAR_Lyapunov_Appendix_C.zip.

Select rar-lyapunov-mass-radius.tex inside the extracted project
folder as the main document.

Choose pdfLaTeX as the compiler and recompile.

Keep the graphics folder beside the main source file.

Edit or compile the figure

Edit graphics/filled-barrier.tex to change the figure. The main article
reads this TikZ source directly, so recompiling the article incorporates
the changes.

To regenerate the separate vector PDF, run from the package folder:

cd graphics
pdflatex -interaction=nonstopmode -halt-on-error filled-barrier-standalone.tex

The result is graphics/filled-barrier-standalone.pdf. The article does
not require this separate PDF to compile.

If Make and latexmk are installed, the supplied Makefile provides:

make paper
make figure
make

The last command builds both the article and the standalone figure.

Subject classifications

MSC2020: Primary 83C55; Secondary 34C11, 34A40, 85A15.

PACS: 04.40.Dg; 95.35.+d.

Acknowledgments

The manuscript credits ChatGPT (Astra) for the kinetic-moment lemma
and acknowledges AI assistance with LaTeX typesetting

</details>
