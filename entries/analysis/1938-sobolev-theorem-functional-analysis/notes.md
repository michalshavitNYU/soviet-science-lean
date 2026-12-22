## Background

In the mid-1930s, while investigating the Cauchy problem for hyperbolic partial differential
equations and variational methods for elliptic equations, Sergei Lvovich Sobolev (1908–1989)
realized that classical pointwise derivatives are too rigid for existence and compactness
arguments. Earlier (1936), Sobolev had introduced generalized functions (distributions) to solve
hyperbolic equations weakly. In this landmark 1938 paper in *Matematicheskii Sbornik*, he
systematically defined the Banach spaces $W^{l, p}(\Omega)$ of functions possessing generalized
derivatives up to order $l$ in $L^p(\Omega)$ — now universally known as **Sobolev spaces** — and
established the **Sobolev embedding theorems** governing how weak $L^p$-differentiability controls
higher $L^q$-integrability, boundary traces, and classical continuity.

Together with subsequent developments by Kondrachov (compactness, 1945), Gagliardo and Nirenberg
(1958–1959, covering the endpoint $p = 1$ and interpolation inequalities), and Morrey (Hölder
continuity in the supercritical regime $lp > n$), Sobolev's 1938 theorem became the single most
fundamental functional-analytic tool in modern partial differential equations, calculus of
variations, and geometric analysis.

## What the paper does

1. **Integral representation and Riesz potentials.** On a domain $\Omega \subset \mathbb{R}^n$
   satisfying a cone condition, Sobolev derives an integral representation expressing a function
   $u \in W^{l, p}(\Omega)$ in terms of a polynomial of degree $< l$ plus a convolution-type
   potential of its $l$-th order generalized derivatives with a weakly singular kernel of order
   $|x - y|^{l - n}$.
2. **Fractional integration / Hardy–Littlewood–Sobolev estimates.** To bound these potential
   operators from $L^p$ to $L^q$, Sobolev proves (independently generalizing the 1D Hardy and
   Hardy–Littlewood inequalities to $\mathbb{R}^n$) that Riesz potentials of order $l$ map
   $L^p(\mathbb{R}^n)$ continuously into $L^q(\mathbb{R}^n)$ whenever $1 < p < q < \infty$ and
   $1/q = 1/p - l/n$.
3. **Sobolev embedding theorems.** From the integral representation and potential estimates,
   Sobolev proves the sharp regime-dependent embeddings for $W^{l, p}(\Omega)$:
   - **Subcritical regime ($lp < n$):** $W^{l, p}(\Omega) \hookrightarrow L^q(\Omega)$ for every
     $q \le p^* = \frac{np}{n - lp}$ (and traces on $s$-dimensional cross-sections when
     $s > n - lp$).
   - **Supercritical regime ($lp > n$):** $W^{l, p}(\Omega) \hookrightarrow C(\overline{\Omega})$
     (and, more sharply, into Hölder spaces $C^{0, \alpha}$ with $\alpha = l - n/p$ when
     $0 < l - n/p < 1$).
   - **Borderline regime ($lp = n$):** $W^{l, p}(\Omega) \hookrightarrow L^q(\Omega)$ for every
     finite $q < \infty$, though not into $L^\infty$ in dimension $n \ge 2$.

## What the Lean file proves

`SovietLean/Analysis/Sobolev1938Embedding.lean` formalizes five pillars of Sobolev's 1938
embedding theory: the complete 1D Sobolev–Morrey embedding theory on bounded intervals, 1D
Poincaré–Friedrichs and Poincaré–Wirtinger inequalities, 1D global $W^{1,1}(\mathbb{R})$ and
$W^{1,2}(\mathbb{R})$ Gagliardo–Nirenberg–Sobolev inequalities, general-$n$ critical exponent
arithmetic and dilation-scaling obstructions, and the 1D Hardy inequality with sharp constant
$(p/(p-1))^p$.

| Paper / Topic | Lean | Status |
|---|---|---|
| 1D Sobolev–Morrey Hölder bound $W^{1, p}(a,b) \hookrightarrow C^{0, 1-1/p}([a,b])$ ($p > 1$) | `sobolev_morrey_1d` | proved |
| 1D Sobolev $L^\infty$ embedding on $[a,b]$ ($p > 1$) | `sobolev_linfty_embedding_Icc` | proved |
| 1D Sobolev $L^\infty$ embedding on $[a,b]$ ($p = 1$ endpoint) | `sobolev_linfty_embedding_L1` | proved |
| Sharp 1D $L^p$ Poincaré–Friedrichs power bound (constant $(b-a)^p / p$) | `poincare_friedrichs_1d_rpow` | proved |
| 1D $L^p$ Poincaré–Friedrichs inequality ($u(a) = 0$ and $u(b) = 0$) | `poincare_friedrichs_1d`, `poincare_friedrichs_1d_right` | proved |
| Sharp 1D $L^2$ Poincaré–Friedrichs inequality (constant $(b-a)^2 / 2$) | `poincare_friedrichs_1d_L2` | proved |
| 1D Poincaré–Wirtinger inequalities ($L^p$ for $p \ge 1$ and $L^2$) | `poincare_wirtinger_1d_Lp`, `poincare_wirtinger_1d` | proved |
| Global 1D $W^{1,1}(\mathbb{R}) \hookrightarrow L^\infty(\mathbb{R})$ (one-sided & sharp constant $1/2$) | `sobolev_W11_linfty_real`, `sobolev_W11_linfty_real_atTop`, `sobolev_W11_linfty_sharp` | proved |
| Automatic decay $u(t)^2 \to 0$ at $\pm\infty$ for $u \in W^{1,2}(\mathbb{R})$ | `sobolev_W12_tendsto_zero_atTop`, `sobolev_W12_tendsto_zero_atBot` | proved |
| 1D Gagliardo–Nirenberg / Agmon inequality (sharp constant $1$) | `sobolev_gagliardo_nirenberg_1d` | proved |
| 1D embedding $W^{1,2}(\mathbb{R}) \hookrightarrow L^q(\mathbb{R})$ for all $2 \le q < \infty$ | `sobolev_W12_integrable_rpow`, `sobolev_W12_Lq_real` | proved |
| Critical Sobolev conjugate $p^* = np/(n-kp)$ (positivity, $1/p^* = 1/p - k/n$, $p < p^*$, iteration) | `sobolevConjugate_pos`, `sobolevConjugate_inv`, `lt_sobolevConjugate`, `sobolevConjugate_iter` | proved |
| $L^q(\mathbb{R}^n)$ dilation scaling identity for $u_\lambda(x) = u(\lambda x)$ | `integral_dilation_rpow` | proved |
| Dilation scaling necessity: $1/q = 1/p - k/n$, $kp < n$, $q = p^*$ | `sobolev_scaling_necessity`, `sobolev_scaling_necessity_eq` | proved |
| Subcritical / borderline / supercritical regime trichotomy & Morrey exponent $\alpha = k - n/p$ | `sobolev_regime_trichotomy`, `sobolev_morrey_exponent_mem_Ioo`, `morrey_scaling_necessity` | proved |
| 1D Hardy inequality with sharp constant $(p/(p-1))^p$ on $[\varepsilon, R]$, $[0, R]$, and $(0, \infty)$ | `hardy_inequality_1d_sub`, `hardy_inequality_1d_Icc`, `hardy_inequality_1d` | proved |

## How the formal statements match the paper

- **Classical $C^1$ representatives vs. weak derivatives.** Sobolev's 1938 paper defines $W^{l, p}$
  using generalized (weak) derivatives and approximates by smooth functions via mollification
  (Sobolev averages). In 1D, every $W^{1, p}$ function has an absolutely continuous representative;
  the Lean formalization states the 1D embeddings and Poincaré/Gagliardo–Nirenberg inequalities
  for $C^1$ functions (`∀ t, HasDerivAt u (u' t) t` with continuous `u'`), where all bounds hold
  with the exact same sharp constants and transfer immediately to $W^{1, p}$ by density.
- **Proof methods.**
  - The 1D Sobolev–Morrey Hölder inequality (`sobolev_morrey_1d`) combines the Fundamental Theorem
    of Calculus (`intervalIntegral.integral_eq_sub_of_hasDerivAt`) with Hölder's inequality
    (`MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`). Averaging $|u(x)| \le |u(y)| + |u(x) - u(y)|$
    over $y \in [a, b]$ and applying Hölder a second time yields the exact $L^\infty$ embedding
    `sobolev_linfty_embedding_Icc` (and `sobolev_linfty_embedding_L1` at $p = 1$).
  - The sharp $L^p$ Poincaré–Friedrichs inequality (`poincare_friedrichs_1d_rpow`) integrates the
    pointwise bound $|u(x)|^p \le (x - a)^{p-1} \int_a^b |u'|^p$ directly to obtain the sharp
    constant $(b - a)^p / p$, which specializes to $(b - a)^2 / 2$ in $L^2$
    (`poincare_friedrichs_1d_L2`).
  - For $u \in W^{1,2}(\mathbb{R})$, we first prove automatic vanishing $u(t)^2 \to 0$ as
    $t \to \pm\infty$ (`sobolev_W12_tendsto_zero_atTop`, `sobolev_W12_tendsto_zero_atBot`) from
    $2 u u' \in L^1(\mathbb{R})$ and $u^2 \in L^1(\mathbb{R})$, then apply the sharp $W^{1,1}$
    embedding (`sobolev_W11_linfty_sharp`) to $v = u^2$ followed by $L^2$ Cauchy–Schwarz to get
    the sharp Gagliardo–Nirenberg / Agmon bound `sobolev_gagliardo_nirenberg_1d` without assuming
    decay at infinity as an extra hypothesis.
  - The $n$-dimensional dilation scaling identity (`integral_dilation_rpow`) uses Haar measure
    scaling on $\mathbb{R}^n$ (`MeasureTheory.Measure.integral_comp_smul_of_nonneg`), and
    `sobolev_scaling_necessity` proves that any homogeneous inequality invariant under dilations
    $\lambda > 0$ forces the exact Sobolev conjugate exponent $q = p^*$ and $kp < n$.
  - The 1D Hardy inequality (`hardy_inequality_1d_sub`, `hardy_inequality_1d_Icc`,
    `hardy_inequality_1d`) is proved via $\delta$-regularized integration by parts on
    $x^{1 - p}(F(x) + \delta)^p$, dominated convergence as $\delta \to 0^+$, Hölder's inequality,
    the $\varepsilon \to 0^+$ limit via continuity of the primitive, and improper integration on
    $(0, \infty)$ (`integrableOn_Ioi_of_intervalIntegral_norm_bounded`,
    `intervalIntegral_tendsto_integral_Ioi`).

## To check

- Exact section and theorem numbering in Sobolev's 1938 Russian original (*Mat. Sb.* (N.S.)
  4(46), no. 3, pp. 471–497) and the 1963 AMS Translations Vol. 34 English translation (pp. 39–68).
