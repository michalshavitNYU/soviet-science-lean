## Background

In 1941, A. N. Kolmogorov published three short notes in *Doklady Akademii Nauk SSSR* (vols.
30, 31, and 32) that created the modern statistical theory of three-dimensional hydrodynamic
turbulence—universally known as **K41**. Together with A. M. Obukhov's simultaneous spectral
formulation (1941), these papers turned L. F. Richardson's qualitative cascade picture into
quantitative scaling laws and one of the very few exact, non-trivial asymptotic laws deduced
from the Navier–Stokes equations: the **4/5 law**.

Because the original papers are still in copyright, this entry hosts no translation or scan;
it provides mathematical notes and a complete Lean 4 formalization of the dimensional,
algebraic, and calculus deductions across all three notes, with every physical hypothesis
stated explicitly.

## What the three papers do

### Note 1: Local structure, microscales, and the 2/3 law (*Doklady* 30, 299–303)

Kolmogorov replaces the overly restrictive hypothesis of global isotropy with **local
isotropy** and **local homogeneity** for velocity increments
$\Delta u(x, r) = u(x + r) - u(x)$ at separations $r = |r|$ much smaller than the integral
length scale $L$ of the flow, at very large Reynolds number. From the kinematic viscosity
$\nu$ ($[\nu] = L^2 T^{-1}$) and the mean rate of energy dissipation per unit mass
$\varepsilon$ ($[\varepsilon] = L^2 T^{-3}$), he forms the unique internal **microscales**:
$$\eta = \left(\frac{\nu^3}{\varepsilon}\right)^{1/4}, \qquad
  v_\eta = (\nu \varepsilon)^{1/4}, \qquad
  \tau_\eta = \left(\frac{\nu}{\varepsilon}\right)^{1/2}$$
(Kolmogorov denotes the dissipation length $\eta$ by $\lambda$). These satisfy
$\mathrm{Re}_\eta = \eta v_\eta / \nu = 1$, $v_\eta = \eta / \tau_\eta$, and
$\varepsilon = \nu (v_\eta/\eta)^2 = v_\eta^2 / \tau_\eta = \eta^2 / \tau_\eta^3$.

Kolmogorov then postulates two similarity hypotheses for the longitudinal second-order
structure function $B_{dd}(r) = \langle [u_L(x + r e_1) - u_L(x)]^2 \rangle$:

1. **First Similarity Hypothesis:** For $r \ll L$, the distributions of velocity increments
   depend uniquely on $\nu$, $\varepsilon$, and $r$. By dimensional analysis,
   $$B_{dd}(\nu, \varepsilon, r) = (\nu \varepsilon)^{1/2} \beta_d\!\left(\frac{r}{\eta}\right)$$
   for a universal dimensionless function $\beta_d$.
2. **Second Similarity Hypothesis:** For $\eta \ll r \ll L$ (the *inertial subrange*), the
   distributions become independent of viscosity $\nu$. Dimensional analysis then forces
   **Kolmogorov's 2/3 law**:
   $$B_{dd}(r) = C (\varepsilon r)^{2/3}.$$

Finally, combining the 2/3 law with the kinematic isotropic incompressibility identity
$$B_{nn}(r) = B_{dd}(r) + \frac{r}{2} \frac{d B_{dd}}{dr}$$
yields the exact **4/3 transverse-to-longitudinal ratio** $B_{nn}(r) = \frac{4}{3} B_{dd}(r)$
in the inertial subrange (whereas in the smooth dissipative range $B_{dd}(r) \propto r^2$, it
gives $B_{nn}(r) = 2 B_{dd}(r)$).

### Note 2: Degeneration of isotropic turbulence and the 10/7 law (*Doklady* 31, 538–541)

Kolmogorov applies his similarity framework to freely decaying homogeneous isotropic
turbulence. Combining **Loitsyansky's invariant** (1939),
$$b(t) \cdot L(t)^5 = A = \text{const} > 0$$
(where $b(t) = \langle u_1^2 \rangle$ measures turbulent kinetic energy and $L(t)$ is the
integral length scale), with the high-Reynolds-number self-similar energy decay equation
$$\frac{db}{dt} = -c \, \frac{b(t)^{3/2}}{L(t)} \qquad (c > 0),$$
eliminating $L(t) = (A/b(t))^{1/5}$ yields $\dot b = -c A^{-1/5} b^{17/10}$. Integrating this
separable ODE gives **Kolmogorov's 10/7 decay law** and **2/7 scale growth**:
$$b(t) = b_0 \left(1 + \frac{t}{t_0}\right)^{-10/7}, \qquad
  L(t) = L_0 \left(1 + \frac{t}{t_0}\right)^{2/7}, \qquad
  t_0 = \frac{10 L_0}{7 c b_0^{1/2}}.$$
(Later work by Proudman and Reid (1954) and Batchelor and Proudman (1956) showed that
long-range pressure correlations can cause Loitsyansky's integral to vary slightly in time,
making the conservation hypothesis a genuinely non-trivial physical assumption.)

### Note 3: The Kármán–Howarth equation and the exact 4/5 law (*Doklady* 32, 19–21)

Starting from the Kármán–Howarth (1938) dynamical equation for isotropic turbulence,
Kolmogorov passes to the quasi-stationary regime ($\partial B_{dd}/\partial t \approx 0$ at
small scales $r \ll L$) written in structure-function form:
$$6\nu \left(\frac{d^2 B_{dd}}{dr^2} + \frac{4}{r} \frac{d B_{dd}}{dr}\right)
  - \left(\frac{d B_{ddd}}{dr} + \frac{4}{r} B_{ddd}\right) = 4 \varepsilon.$$
Multiplying by $r^4$ reveals an exact derivative:
$$\frac{d}{dr}\!\left(r^4 \left(6\nu \frac{d B_{dd}}{dr} - B_{ddd}(r)\right)\right)
  = 4 \varepsilon r^4.$$
Integrating from $0$ to $r$ and using regularity at the origin
($r^4(6\nu B_{dd}'(r) - B_{ddd}(r)) \to 0$ as $r \to 0^+$) gives the **integrated Kolmogorov
equation**:
$$B_{ddd}(r) - 6\nu \frac{d B_{dd}}{dr} = -\frac{4}{5} \varepsilon r.$$
Three celebrated consequences follow immediately:

1. **Exact 4/5 law:** In the inviscid limit $\nu \to 0^+$ at fixed $r > 0$ (with $B_{dd}'$
   bounded), or in the inertial-range limit $r/\eta \to \infty$ (where under the 2/3 law the
   viscous term is $6\nu B_{dd}'(r)/(\varepsilon r) = 4 C (\eta/r)^{4/3} \to 0$),
   $$\frac{B_{ddd}(r)}{\varepsilon r} \longrightarrow -\frac{4}{5}.$$
   Unlike the 2/3 law, the coefficient $-4/5$ is completely universal and fixed without any
   undetermined constant; its negative sign reflects the forward energy cascade from large to
   small scales.
2. **Dissipative-range quadratic law:** As $r \to 0^+$, if $B_{ddd}(r) = o(r)$ (smoothness and
   oddness actually give $O(r^3)$), the integrated equation forces
   $B_{dd}'(r)/r \to 2\varepsilon/(15\nu)$ and hence $B_{dd}(r)/r^2 \to \varepsilon/(15\nu)$,
   recovering Taylor's (1935) isotropic dissipation identity
   $\varepsilon = 15\nu \langle (\partial_1 u_1)^2 \rangle$.
3. **Inertial-range skewness:** Combining the 2/3 law and the 4/5 law gives a constant,
   universal negative skewness
   $$S = \frac{B_{ddd}(r)}{B_{dd}(r)^{3/2}} = -\frac{4}{5} C^{-3/2},$$
   and conversely, assuming constant skewness $S < 0$ in the inertial range, the 4/5 law
   recovers the 2/3 law with $C = (4 / (5(-S)))^{2/3}$.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| Note 1: Microscale Reynolds number $\mathrm{Re}_\eta = 1$ | `microscale_reynolds_one` | proved |
| Note 1: Microscale velocity relation $v_\eta = \eta/\tau_\eta$ | `microscale_velocity_eq` | proved |
| Note 1: Dissipation identities $\varepsilon = \nu(v_\eta/\eta)^2 = v_\eta^2/\tau_\eta = \eta^2/\tau_\eta^3$ | `microscale_dissipation_identities` | proved |
| Note 1: First Similarity Hypothesis $\implies B_{dd} = (\nu\varepsilon)^{1/2} \beta_d(r/\eta)$ | `first_similarity_law` | proved |
| Note 1: Second Similarity Hypothesis $\implies B_{dd} = C(\varepsilon r)^{2/3}$ (global & inertial subrange) | `kolmogorov_two_thirds_law`, `kolmogorov_two_thirds_law_inertial_range` | proved |
| Note 1: Incompressibility + 2/3 law $\implies B_{nn} = \frac{4}{3} B_{dd}$ | `transverse_ratio_two_thirds` | proved |
| Note 1: Incompressibility + dissipative $r^2 \implies B_{nn} = 2 B_{dd}$ | `transverse_ratio_dissipative` | proved |
| Note 2: 10/7 and 2/7 profiles verify Loitsyansky conservation and decay ODE | `kolmogorovDecay_loitsyansky`, `kolmogorovDecay_hasDerivAt`, `kolmogorovDecay_rate_eq` | proved |
| Note 2: Loitsyansky invariant + decay ODE $\implies$ 10/7 and 2/7 decay laws | `kolmogorov_decay_ten_sevenths_law` | proved |
| Note 3: Kármán–Howarth equation in flux-derivative form | `karman_howarth_flux_deriv` | proved |
| Note 3: Integrated Kolmogorov equation $B_{ddd} - 6\nu B_{dd}' = -\frac{4}{5}\varepsilon r$ | `integrated_kolmogorov_equation`, `kolmogorov_equation_from_karman_howarth` | proved |
| Note 3: Exact 4/5 law ($\nu = 0$, $\nu \to 0^+$, and $r/\eta \to \infty$ with $4C(\eta/r)^{4/3}$ correction) | `four_fifths_law_inviscid`, `four_fifths_law_inviscid_limit`, `viscous_correction_two_thirds`, `four_fifths_law_inertial_limit` | proved |
| Note 3: Dissipative-range limits $B_{dd}'(r)/r \to \frac{2\varepsilon}{15\nu}$ and $B_{dd}(r)/r^2 \to \frac{\varepsilon}{15\nu}$ | `dissipative_range_deriv_limit`, `dissipative_range_quadratic_limit` | proved |
| Note 3: Inertial-range skewness $S = -\frac{4}{5} C^{-3/2}$ and converse 2/3 law | `inertial_skewness`, `two_thirds_from_four_fifths_and_skewness` | proved |

## How the formal statements match the papers

- **Explicit physical hypotheses:** The derivation of the Kármán–Howarth equation from the
  three-dimensional Navier–Stokes equations (together with the ensemble-averaging,
  isotropy, and quasi-stationarity assumptions) is taken as an explicit hypothesis
  (`karmanHowarthEq`), just as in K41 Note 3, which quotes the equation from Kármán and
  Howarth (1938). Likewise, dimensional analysis is formalized directly as $(L, T)$-scale
  covariance (`IsScaleCovariant`) for functions of $(\nu, \varepsilon, r)$.
- **Inertial-range vs. global viscosity independence:** Physically, the Second Similarity
  Hypothesis holds only for $r \gg \eta$, not down to $r = \eta$. The Lean file proves both
  the idealized global version (`kolmogorov_two_thirds_law`, with $C = B_{dd}(1, 1, 1)$) and
  the localized inertial-subrange version (`kolmogorov_two_thirds_law_inertial_range`), which
  assumes $\nu$-independence only for $r \ge \xi_0 \eta(\nu, \varepsilon)$ and obtains
  $C = \xi_0^{-2/3} \beta_d(\xi_0)$.
- **Dissipative-range factor:** Because $B_{dd}(r) = \langle (\partial_1 u_1)^2 \rangle r^2 + o(r^2)$
  has derivative $B_{dd}'(r) \sim 2 \langle (\partial_1 u_1)^2 \rangle r$, substituting into
  $B_{ddd}(r) - 6\nu B_{dd}'(r) = -\frac{4}{5}\varepsilon r$ with $B_{ddd}(r) = o(r)$ gives
  $12\nu \langle (\partial_1 u_1)^2 \rangle = \frac{4}{5}\varepsilon$, i.e.,
  $\langle (\partial_1 u_1)^2 \rangle = \frac{\varepsilon}{15\nu}$ and
  $B_{dd}(r)/r^2 \to \frac{\varepsilon}{15\nu}$. In `dissipative_range_quadratic_limit`, this
  is deduced directly from the integrated Kolmogorov equation via strict monotonicity
  comparison on $[0, r]$, without assuming $B_{dd}$ is twice differentiable at $0$.
- **Notation:** Kolmogorov writes $\lambda$ for the length microscale in Note 1; since
  `λ` is reserved in Lean, the formalization names it `kolmogorovLength` ($\eta$ in modern
  turbulence literature).
- **Mathlib libraries used:** All proofs are self-contained over Mathlib's real power
  calculus (`Mathlib.Analysis.SpecialFunctions.Pow.Deriv`, `Pow.Asymptotics`) and Mean Value
  Theorem (`Mathlib.Analysis.Calculus.MeanValue`, `Deriv.MeanValue`).

## To check

- Exact Russian title wording of Note 2 on the original *Doklady* 31 (1941), p. 538 scan:
  some bibliographies include the full subtitle *О вырождении изотропной турбулентности в
  несжимаемой вязкой жидкости* ("in an incompressible viscous liquid"), while others use the
  shortened title *О вырождении изотропной турбулентности*.
- Exact equation numbers in the original Russian prints of Notes 1, 2, and 3 (e.g., whether
  the quasi-stationary Kármán–Howarth equation is numbered (3) and the integrated equation
  (5) or (6) in *Doklady* 32, pp. 19–21, and the exact equation numbers for the 4/3 ratio in
  *Doklady* 30, pp. 299–303) should be verified against scans of the 1941 *Doklady* issues.
- Whether a published English translation of Note 2 (*Doklady* 31, 538–541) appeared
  separately (for example in Friedlander and Topper, *Turbulence: Classic Papers on
  Statistical Theory*, 1961, or Kolmogorov's *Selected Works*, Vol. I).
