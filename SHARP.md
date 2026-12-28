# Fixed pressure ratio and exact comparison laws

Dorota Bors and Robert Stańczy · December 2026 CMP manuscript

Theorems 1.1 and 4.2 concern the original RAR kinetic integrals. The Lean namespace is `KineticCMP.Sharp`. The [examples](tests/SharpExamples.lean) demonstrate how to apply the theorems and the [statement file](tests/SharpStatements.lean) exposes the definitions and quantifiers.

## Theorem 1.1

Take $\kappa>0$, finite $\chi\ge 0$ and $0<u<1/\kappa$. Write $\Pi=P/c^2$, $w=\Pi/\rho$ and $a=d\Pi/d\rho$ along the equilibrium family. Define

$$
I(v)=\int_0^1 b^2\sqrt{1-v+vb^2}\,db,\qquad
Q(v)=1/I(v),\qquad V=Q^{-1}\text{ on }[3,4].
$$

For every finite state, `sharp_slope` and `sharp_EOS` prove

$$
w<a<\frac{V(3+3w)}{3}<\frac{3w(1+w)}{1+9w}.
$$

For each $w_0\in(0,1/3)$ the middle upper bound is the least upper bound of all slopes at that ratio. No finite RAR state attains it. The supremum stays the same when $\chi$ is fixed in advance. The enthalpy in `fixed_ratio_enthalpy` satisfies $w(H_\kappa)=w_0$ **for every** $\kappa>0$, and $a(H_\kappa)\to V(3+3w_0)/3$ as $\kappa\downarrow0$.

| Result | Lean declarations | Proof |
|---|---|---|
| Filled-ball integral and its inverse | `I_strictAnti`, `Q_surj`, `V_spec` | [Ball](KineticCMP/Ball.lean), [Extremal](KineticCMP/Extremal.lean) |
| Integral identities in the energy coordinate | `momentum_substitution`, `filled_ratios` | [Primitives](KineticCMP/Primitives.lean), [Filled](KineticCMP/Filled.lean) |
| Strict lower bound and unique cutoff at fixed ratio | `kineticW_lt_slope`, `kineticW_strictMono`, `kineticW_param` | [Lower](KineticCMP/Lower.lean) |
| Strict upper bound and improvement on the earlier envelope | `slope_lt_ball`, `ball_lt_envelope` | [Mixture](KineticCMP/Mixture.lean), [BallGap](KineticCMP/BallGap.lean) |
| Moving support and the cold limit | `cold_weight`, `cold_ball`, `cold_family` | [ColdMoments](KineticCMP/ColdMoments.lean), [Cold](KineticCMP/Cold.lean) |
| Least upper bound and nonattainment | `slope_lub_fixed`, `slope_supremum`, `fixed_ratio_enthalpy` | [Extremal](KineticCMP/Extremal.lean) |

### A direct upper-bound argument

The Lean proof uses the smooth RAR occupation directly. For $q>0$, set $\sigma=\sqrt{q(q+2)}$, $z=\sigma^2/(q+1)^2$, $S=(q+1)\sigma^3$, $T=(q+1)(\sigma^3+\sigma)$ and $D(q)=\int_0^q(\sigma(t)^3+\sigma(t))\,dt$. Then $S=zT$ and $D=S I(z)$. At $v=V(3+3w)$ the supporting line of $I$ has slope $-d<0$. Consequently

$$
d v^2 T+(I(v)-dv)S-D\ \ge\ d T(z-v)^2 .
$$

Integration against $-\partial_q f$ gives a strict inequality because $z$ is strictly increasing and the weight is positive. Integration by parts turns the integrals of $S,T,D$ into $4A+3B$, $4A+5B+C$, $A+B$, respectively. The identity $I(v)(4A+3B)=A+B$ cancels the last term and yields $3a<v$.

A two-variable covariance calculation proves $w<a$. Bracketing the moving support and applying dominated convergence to all three moments proves sharpness. The general equality classification for arbitrary nonsmooth monotone occupations in Lemma 3.1 is outside this proof. The result checked here is the full statement of Theorem 1.1 for RAR states.

## Theorem 4.2

Let $L(v)=Q(v)(Q(v)-2)$. The theorem `unique_minimizer` gives a unique minimizer on $(0,1]$ and `vStar_mem` places it strictly inside $(0,1)$. Write

$$
\mathcal M=\min_{0<v\le 1}\frac{L(v)}v,\qquad
k_{\pm}=\frac{\mathcal M-4\pm\sqrt{(\mathcal M-4)^2-12}}{6}.
$$

For $k>0$, `uniform_comparison_iff` characterizes the laws $\Pi=k\rho$ for which $F_{\rm RAR}\le F_k$ at every state and every point with $0<x<1$ and $0<y\le 3x$. Exactly the laws $k\in[k_-,k_+]$ work. Comparison is strict for every finite state, including at the endpoints. The same interval results when $\chi$ is prescribed, when states are specified by enthalpy, and when the top ray is removed.

| Result | Lean declarations | Proof |
|---|---|---|
| Unique minimum and strict bounds | `L_support`, `exact_minimum`, `L_lower`, `M_bounds` | [Minimum](KineticCMP/Minimum.lean), [BallGap](KineticCMP/BallGap.lean) |
| Infimum on the ray $y=3x$ | `fixed_ray_infimum`, `ray_infimum` | [SharpResults](KineticCMP/SharpResults.lean), [Comparison](KineticCMP/Comparison.lean) |
| Quadratic condition and field algebra | `interval_iff`, `strict_field`, `test_field` | [Linear](KineticCMP/Linear.lean) |
| Necessity, sufficiency and counterexamples | `uniform_comparison_iff`, `comparison_enthalpy_iff`, `comparison_strict`, `outside_fails`, `strict_open_iff` | [Comparison](KineticCMP/Comparison.lean), [SharpResults](KineticCMP/SharpResults.lean) |
| Restriction to complete stars | `star_comparison_iff`, `star_strict`, `outside_star` | [StarComparison](KineticCMP/StarComparison.lean) |

The proof of uniqueness uses strict supporting lines for $L$ and maximizes $v/L(v)$ on $[0,1]$. A polynomial bound at $v=99/100$ excludes the right endpoint. The cold limit makes the necessary condition $(1+k)(1+3k)/k\le\mathcal M$ sharp. The ordering $w<1/3<k_-$ extends strict comparison from the top ray to the entire wedge.

### Corollary 4.4 on regular stars

Fix $\chi\ge0$ and any positive $m_f,G,c,h_{\rm P}$. The same interval is necessary and sufficient when the test points are restricted to actual regular stars with varying $\kappa$ and central data. For each excluded $k$ and each $\varepsilon>0$, `outside_star` produces a complete star with $0<\kappa<\varepsilon$ for which $F_k<dy/ds$ for all sufficiently negative $s=\log r$. The proof uses the centre limit $y/x\to 3$ and continuity of the kinetic ratios. This compares the two fields at the same state. It gives no ordering of distinct stellar trajectories.

### Proposition 4.3 on rational bounds

[Rational](KineticCMP/Rational.lean) integrates a polynomial majorant and [Bracket](KineticCMP/Bracket.lean) tests a polynomial minorant at $v=853/1000$. Both check polynomial signs by explicit nonnegative Bernstein expansions. [Enclosure](KineticCMP/Enclosure.lean) then proves

$$
7.75<\mathcal M<7.754,\qquad
0.38457<k_-<0.38565,\qquad 0.86435<k_+<0.86676.
$$

These decimals are exact rationals in Lean. The finer decimal estimates printed in the manuscript are outside these certificates. The law $k=2/5$ is admissible and $k=1/3$ fails even on stellar profiles.

## Reproduction

Run `bash scripts/verify_cmp.sh` in the directory containing this guide with Git, Elan, Bash 4 or later and Python 3 installed. The initial download requires network access. The [local audit](verification/Bors_Sharp_audit.txt) records the inputs, statements and axiom dependencies. Compare its source hashes from this directory with `sha256sum -c verification/Sharp.sha256`. The workflow runs the same Lean build, example checks and declaration audit.

```lean
import KineticCMP
open KineticCMP.Sharp

#check sharp_EOS
#check slope_supremum
#check fixed_ratio_enthalpy
#check uniform_comparison_iff
#check star_comparison_iff
#check k_enclosure
#print axioms KineticCMP.Sharp.sharp_slope
#print axioms KineticCMP.Sharp.uniform_comparison_iff
```

OpenAI ChatGPT assisted with the proofs, code, tests and documentation. Lean checks the formal statements. Their interpretation in the physical model remains subject to mathematical review.
