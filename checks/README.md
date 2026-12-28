# Computational supplement

Dorota Bors and Robert Stańczy<br>
*Kinetic moment estimates and a one-sided Lyapunov barrier for the relativistic fermionic Michie–King equation*

The first version is at https://arxiv.org/abs/2611.28278v1. The original phase portrait and selected Lean proofs are in https://github.com/stanczr-star/Bors. The figures are supplied with the manuscript sources. The Python scripts are optional. The accompanying [Lean project](../CMP.md) verifies the analytic results listed in Appendix B independently of these scripts.

## Exact check of Proposition 4.3

From this directory, run the following command with Python 3.8 or later.

    python3 check_polynomials.py

The script uses only the standard library. It evaluates the coefficient formula (4.10), the polynomial moments and the signs of the endpoint tests with exact rational arithmetic. Compare the output with polynomial_results.txt. The variable t in the script corresponds to the integration variable b in the article. Its polynomials A, B and P correspond to p, q and P.

## Additional checks and numerical calculations

Use Python 3.12 with assertions enabled. From the checks directory run

    python3 -m pip install -r requirements.txt
    python3 check_constants.py
    python3 comparison.py
    python3 reproduce.py
    python3 profiles.py

The file results.txt records a run in the preparation environment. Small differences in the last displayed numerical digits may occur across library versions.

* check_constants.py uses exact polynomial identities in SymPy and rational enclosures for logarithms. It checks signs on the rational graph, brackets the Lyapunov, Lambert and chord roots, checks the optical estimates including 1671/1000, and verifies the algebra of the sonic crossing argument. These checks cover selected steps. The manuscript contains the proofs.
* comparison.py supplies a second check of the lower bound by estimating the tangent line at v = 144/169. It then uses high-precision bisection to illustrate the sharp interval. Only the tangent-line check uses exact rational arithmetic.
* reproduce.py integrates the more relativistic trajectory twice and checks the crossings of the Lyapunov level and the stationary points of compactness.
* profiles.py uses two quadrature orders and integration tolerances to locate the stationary points of both rescaled density and compactness. It checks agreement to six decimal places and writes radial-profiles.pdf in the parent directory, replacing any file of the same name.
* rar_tov_trajectory.py provides the integration routine and plotting code. Running it directly renders the associated phase portrait as a PNG and a vector PDF in the checks directory. The article embeds the original GitHub PNG at revision b7c5fdc. A local render can differ in pixel dimensions, fonts and rounding.

Parameters are κ = χ = 1 and u_c = 0.01 or 0.99. Each example uses its own length scale c / √(8πGρ_c). The numerical integrations end at u = 10⁻⁸. The numerical examples do not determine the upper threshold for the dilute theorem. See the article for the scope of the Lean verification and the declaration of AI assistance.
