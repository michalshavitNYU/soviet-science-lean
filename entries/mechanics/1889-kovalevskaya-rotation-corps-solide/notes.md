## Background

Sofya Vasilyevna Kovalevskaya (1850–1891), who published in French as "Sophie Kowalevski", held a
chair in mathematics at Stockholm University from 1884 until her death. In 1886 the Paris Académie
des Sciences proposed the Prix Bordin competition topic: *"Perfectionner en un point important la
théorie du mouvement d'un corps solide."* Kovalevskaya's anonymous submission solved the problem
so decisively that at the solemn session of 24 December 1888 the Academy raised the prize from
3,000 to 5,000 francs (Footnote 1, p. 177). This 56-page *Acta Mathematica* memoir (pp. 177–232,
printed in early 1889) presents her solution in full.

For more than a century since Euler (1758) and Lagrange (1788), only two general cases of the
heavy rigid body about a fixed point were known to be completely integrable—each admitting a
fourth algebraic first integral in addition to the three universal integrals (energy, vertical
angular momentum, and the unit-sphere relation for the direction cosines). Kovalevskaya's insight
was to ask *when the general solution of the Euler–Poisson equations has only poles as movable
singularities in the complex time plane*—an approach that directly inaugurated what is now called
Painlevé analysis of integrable systems. She discovered a completely unexpected third integrable
case, $A = B = 2C$ with the centre of gravity in the equatorial plane ($z_0 = 0$), found its
quartic fourth integral, and integrated the equations explicitly by genus-2 hyperelliptic
(Rosenhain) theta functions.

## What the memoir does

The translated opening sections (§1–§2, pp. 177–191) proceed in two stages:

1. **§1 (pp. 177–183): The Euler–Poisson equations and the meromorphicity test.**
   Kovalevskaya writes the six-dimensional Euler–Poisson system (1) for the angular velocity
   $(p, q, r)$ and vertical direction cosines $(\gamma, \gamma', \gamma'')$, recalls the two
   previously integrable cases—Euler–Poisson ($x_0 = y_0 = z_0 = 0$) and Lagrange
   ($A = B$, $x_0 = y_0 = 0$)—and notes that in both cases all six variables are single-valued
   meromorphic functions of complex time. Testing Laurent expansions (2) around a movable pole,
   she finds pole orders $n_1 = n_2 = n_3 = 1$ for $(p, q, r)$ and $m_1 = m_2 = m_3 = 2$ for
   $(\gamma, \gamma', \gamma'')$. Analyzing the leading-coefficient system (3)–(8) (splitting into
   $A, B, C$ distinct vs. two moments equal) and the linearized recurrence for $(p_m, \dots, h_m)$
   on p. 183, she announces that five arbitrary constants occur only in the two classical cases
   and in the new case $A = B = 2C$, $z_0 = 0$.

2. **§2 (pp. 184–191): The fourth algebraic integral and reduction to hyperelliptic equations.**
   Rotating the equatorial axes so that $y_0 = 0$ and scaling length so that $C = 1$ (with
   $c_0 = Mg x_0$), the system simplifies to §2 Eq. (1), with the three classical integrals (2).
   Forming the complex combinations $x_1 = p + qi$, $x_2 = p - qi$, $y_1 = \gamma + \gamma' i$,
   $y_2 = \gamma - \gamma' i$, and $\xi_1 = x_1^2 + c_0 y_1$, $\xi_2 = x_2^2 + c_0 y_2$, she
   shows directly from (1) that
   $$\frac{d\xi_1}{dt} = -ri\xi_1, \qquad \frac{d\xi_2}{dt} = ri\xi_2,$$
   so that $\frac{d}{dt}(\xi_1 \xi_2) = 0$ and therefore
   $$\{(p + qi)^2 + c_0(\gamma + i\gamma')\}\{(p - qi)^2 + c_0(\gamma - i\gamma')\} = (p^2 - q^2 + c_0\gamma)^2 + (2pq + c_0\gamma')^2 = k^2 \tag{3}$$
   is a fourth algebraic first integral. Using the four integrals, she eliminates $r$ and
   $\gamma''$ in (4)–(4')–(5')–(6) via the quartic $R(x)$ and symmetric polynomials $R(x_1, x_2)$
   and $R_1(x_1, x_2)$, introduces the Kovalevskaya separation variables $s_1, s_2$ in (9), and
   transforms the flow into the genus-2 Abel–Jacobi (ultraelliptic / Rosenhain) equations (15).

3. **§3 and following (pp. 191–232, untranslated):** Using Weierstrass elliptic-function formulas
   for a quartic and Rosenhain's two-variable theta functions, Kovalevskaya expresses
   $p, q, r, \gamma, \gamma', \gamma''$ explicitly as single-valued meromorphic functions of time.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| §1, Eq. (1) — general Euler–Poisson system at time $t$ | `EulerPoissonAt` | def |
| §1, p. 179 — energy integral $Ap^2 + Bq^2 + Cr^2 - 2Mg(x_0\gamma + y_0\gamma' + z_0\gamma'')$ | `energy_hasDerivAt`, `energy_conserved` | proved |
| §1, p. 179 — area integral $Ap\gamma + Bq\gamma' + Cr\gamma''$ | `areaIntegral_hasDerivAt`, `areaIntegral_conserved` | proved |
| §2, Eq. (2) — geometric integral $\gamma^2 + \gamma'^2 + \gamma''^2$ | `directionCosineNormSq_hasDerivAt`, `directionCosineNormSq_conserved` | proved |
| §1, case 1 — Euler–Poisson fourth integral $A^2 p^2 + B^2 q^2 + C^2 r^2$ | `eulerIntegral_hasDerivAt`, `eulerIntegral_conserved` | proved |
| §1, case 2 — Lagrange fourth integral $r = \text{const}$ | `lagrangeIntegral_hasDerivAt`, `lagrangeIntegral_conserved` | proved |
| §2, Eq. (1) — Kovalevskaya specialization ($A = B = 2C, y_0 = z_0 = 0$) | `KovalevskayaAt`, `EulerPoissonAt.toKovalevskayaAt` | proved |
| §2, p. 184 — $2\frac{d}{dt}(p + qi) = -ri(p + qi) - c_0 i \gamma''$ | `hasDerivAt_two_mul_x₁` | proved |
| §2, p. 184 — $\frac{d}{dt}(\gamma + \gamma' i) = -ri(\gamma + \gamma' i) + \gamma'' i(p + qi)$ | `hasDerivAt_y₁` | proved |
| §2, p. 185 — $\frac{d\xi_1}{dt} = -ri\xi_1$ and $\frac{d\xi_2}{dt} = ri\xi_2$ | `hasDerivAt_ξ₁`, `hasDerivAt_ξ₂` | proved |
| §2, Eq. (3) — complex fourth integral $\frac{d}{dt}(\xi_1\xi_2) = 0$, $\xi_1\xi_2 = \text{const}$ | `hasDerivAt_ξ₁_mul_ξ₂`, `kovalevskaya_complex_conserved` | proved |
| §2, Eq. (3) — real polynomial form $(p^2 - q^2 + c_0\gamma)^2 + (2pq + c_0\gamma')^2$ | `ξ₁_mul_ξ₂_eq`, `kovalevskayaIntegral_hasDerivAt`, `kovalevskayaIntegral_conserved` | proved |
| §2, Eq. (3) — conservation for general $A = B = 2C, y_0 = z_0 = 0, C \neq 0$ | `kovalevskayaIntegral_conserved_of_eulerPoisson` | proved |
| §2, Eq. (4) — elimination formulas for $r^2$, $c_0 r\gamma''$, $c_0^2 \gamma''^2$ | `eq4_r_sq`, `eq4_c₀_r_γ''`, `eq4_c₀_sq_γ''_sq` | proved |
| §2, Eqs. (5') and (6) — quartic $R(x)$, bivariate $R_1(x_1, x_2)$ and $R(x_1, x_2)$ identities | `eq5'_relation`, `eq6_identity` | proved |
| §2, Eq. (14) — $-4(dx_1/dt)^2 = R(x_1) + (x_1 - x_2)^2\xi_1$ and companions | `eq14_dx₁_sq`, `eq14_dx₂_sq`, `eq14_dx₁_mul_dx₂` | proved |
| §2, Eqs. (7)–(10) — discriminant $W^2$, $\xi_1, \xi_2$, separation quadratic and Vieta relations for $s_1, s_2$ | `eq7_Wsq_factor`, `eq8_xi_roots`, `eq9_sepQuad_roots`, `sepQuad_vieta`, `eq10_Wsq_eq` | proved |
| §2, Eqs. (12)–(13) — cubic resolvent $S(s) = 4s^3 - g_2 s - g_3$ and Euler differential relations for $s_1, s_2$ | `eq12_phi3_s₁`, `eq12_phi3_s₂`, `eq13_euler_diff_s₁`, `eq13_euler_diff_s₂`, `eq13_div_form` | proved |
| §2, Eq. (15) — separated genus-2 hyperelliptic ODEs $(s_1 - s_2)^2(ds_i/dt)^2 = \Phi_5(s_i)$ and Rosenhain Abel–Jacobi system | `eq15_separated_odes`, `eq15_rosenhain_abel_jacobi`, `eq15_rosenhain_div` | proved |
| §1, Eqs. (3)–(5) & p. 180 — Laurent leading-order balance system, $3\times 3$ determinant $2(4 + p_0^2 + q_0^2 + r_0^2)$, and inertia relation | `LeadingBalance`, `leadingGammaMatrix_det`, `LeadingBalance.omega_sq`, `LeadingBalance.eq4`, `LeadingBalance.eq5`, `LeadingBalance.inertia_sq` | proved |
| §1, p. 182 — symmetric top ($A = B$) leading balances I & II, one-parameter Kovalevskaya family, and $A = 2C \Rightarrow z_0 = 0$ | `LeadingBalance.symmetric_r₀_mul_g₂`, `leadingBalance_sol1_general`, `leadingBalance_kovalevskaya_family`, `leadingBalance_kovalevskaya_forces_z₀_eq_zero`, `leadingBalance_sol2` | proved |
| §1, p. 183 — $6\times 6$ Kowalevski resonance matrix determinant for general $A = B$, Kovalevskaya $A = B = 2C$, Solution II, and exponent classification | `kowalevskiMatrix`, `kowalevskiMatrix_det_sol1_general`, `kowalevskiMatrix_det_kovalevskaya`, `kowalevskiMatrix_det_kovalevskaya_roots`, `kowalevskiMatrix_det_sol2_z₀_zero`, `kowalevski_exponents_classification` | proved |

How the formal statements match the paper:

- **Exact sign convention (`+c₀`, not `-c₀`).** In Kovalevskaya's §1 Eq. (1), the gravitational
  torque enters with a plus sign: $A\dot p = (B-C)qr + Mg(y_0\gamma'' - z_0\gamma')$, etc. (which
  corresponds to taking $(\gamma, \gamma', \gamma'')$ along the upward rather than downward
  vertical, or vice versa depending on sign convention for the torque). Consequently, in §2 Eq.
  (1), $2\dot q = -pr - c_0\gamma''$ and $\dot r = c_0\gamma'$, and her fourth integral (3) on p.
  185 has **plus** $c_0$:
  $$\xi_1 = (p + qi)^2 + c_0(\gamma + i\gamma'), \qquad (p^2 - q^2 + c_0\gamma)^2 + (2pq + c_0\gamma')^2 = k^2.$$
  Many modern textbooks reverse the sign of the gravity term in (1) and therefore write $-c_0$.
  The Lean file follows Kovalevskaya's scan verbatim.
- **Implicit form of §1 Eq. (1).** `EulerPoissonAt` states $A p' = (B - C)qr + Mg(y_0\gamma'' - z_0\gamma')$
  existentially in `p', q', r'` rather than dividing by $A, B, C$. Thus the three classical
  integrals and Euler's fourth integral require no non-vanishing assumptions on $A, B, C$. The
  hypothesis `C ≠ 0` is made explicit exactly where it is mathematically needed: for Lagrange's
  integral ($C\dot r = 0 \Rightarrow \dot r = 0$) and for specializing $A = B = 2C$ to
  `KovalevskayaAt (Mg * x₀ / C)`.
- **No scaling required for Kovalevskaya's integral.** In §2, Kovalevskaya rescales length so
  that $C = 1$ and $c_0 = Mg x_0$. `KovalevskayaAt c₀` matches §2 Eq. (1) verbatim, and
  `kovalevskayaIntegral_conserved_of_eulerPoisson` additionally proves conservation directly from
  `EulerPoissonAt (2 * C) (2 * C) C Mg x₀ 0 0` for any $C \neq 0$, with $c_0 = Mg x_0 / C$.
- **Pointwise and global formulations.** Every conservation law is proved both pointwise as
  `HasDerivAt F 0 t` (valid at a single time $t$ without requiring global existence on $\mathbb{R}$)
  and globally as `F t = F 0` for solutions defined for all $t \in \mathbb{R}$ (via Mathlib's
  `is_const_of_deriv_eq_zero`).
- **Nonnegativity and the constant $k^2$.** Kovalevskaya writes the constant of integration in (3)
  as $k^2$ with $k$ real. `ξ₁_mul_ξ₂_eq` and `kovalevskayaIntegral_nonneg` verify that for real
  states $(p, q, \gamma, \gamma')$, the complex product $\xi_1 \xi_2$ equals the sum of two real
  squares and is therefore nonnegative.
- **Separation of variables (7)–(15) without branch cuts.** The algebraic and differential
  reduction from `eq14_dx₁_sq` / `eq14_dx₂_sq` / `eq14_dx₁_mul_dx₂` to the genus-2 hyperelliptic
  equations (15) is carried out via the separation quadratic `sepQuad`, the cubic resolvent
  `phi3` ($S(s) = 4s^3 - g_2 s - g_3$), and the quintic `phi5` ($\Phi_5(s) = -S(s)(s - k_1)(s - k_2)$).
  `eq15_separated_odes` proves $(s_1 - s_2)^2(ds_1/dt)^2 = \Phi_5(s_1)$ and
  $(s_1 - s_2)^2(ds_2/dt)^2 = \Phi_5(s_2)$ directly from `KovalevskayaAt`, the four integrals, and
  `sepQuad = 0` without assuming $R(x_i) \neq 0$ or $S(s_i) \neq 0$; `eq15_rosenhain_abel_jacobi`
  and `eq15_rosenhain_div` then give Kovalevskaya's Rosenhain / Abel–Jacobi form (15).
- **§1 Laurent-series / Kowalevski exponent analysis.** `LeadingBalance` formalizes §1 Eq. (3)
  with `Mg` retained explicitly. `kowalevskiMatrix` formalizes the $6\times 6$ linearized
  recurrence matrix on p. 183 (with the sign erratum in the $x_0, y_0, z_0$ terms of the first
  three rows corrected). At Solution I for a symmetric body ($A = B, y_0 = z_0 = 0$), its
  determinant factors as
  $$C(m + 1)(m - 2)(m - 3)(m - 4)(Am - 2A + 2C)(Am + A - 2C),$$
  whose two non-universal roots $2 - 2C/A$ and $2C/A - 1$ are both nonnegative integers if and only
  if $A = 2C$ (Kovalevskaya) or $A = C$ (spherical), as proved in
  `kowalevski_exponents_classification`. At $A = 2C$, `leadingBalance_kovalevskaya_forces_z₀_eq_zero`
  proves that Solution I forces $z_0 = 0$ and frees $p_0 = c, q_0 = \varepsilon i c$, along which
  `kowalevskiMatrix_det_kovalevskaya` yields $4C^3 m(m + 1)(m - 1)(m - 2)(m - 3)(m - 4)$ with exact
  roots $\{-1, 0, 1, 2, 3, 4\}$.
- **What is not yet formalized.** The explicit integration of (15) via Weierstrass elliptic
  functions and Rosenhain two-variable theta functions in §3 and the remaining sections
  (pp. 191–232) is not yet translated or formalized.

## Remarks on the text

- **"Axes principaux de l'ellipsoïde d'inertie" (p. 177).** Kovalevskaya refers to $A, B, C$ as
  the "principal axes of the ellipsoid of inertia"; in standard modern English terminology these
  are the *principal moments of inertia* (the semi-axes of the inertia ellipsoid being
  $1/\sqrt{A}, 1/\sqrt{B}, 1/\sqrt{C}$).
- **Bivariate notation $R(x_1 x_2)$ and $R_1(x_1 x_2)$ (p. 186 ff.).** Throughout §2, Kovalevskaya
  prints $R(x_1 x_2)$ and $R_1(x_1 x_2)$ without a comma between the two arguments. As the
  explicit formulas on p. 186 show, both are symmetric polynomials in the pair $(x_1, x_2)$ rather
  than functions of the product $x_1 x_2$.
- **Reuse of the symbol $R_1$ (p. 190).** On p. 186, $R_1(x_1, x_2)$ denotes a bivariate
  polynomial; on p. 190, $R_1(s) = -S(s - k_1)(s - k_2)$ denotes the univariate quintic
  polynomial defining the genus-2 hyperelliptic curve in (15).
- **"M. Schwartz" (p. 191).** Printed with a `t`; this is Hermann Amandus Schwarz
  (*Formeln und Lehrsätze zum Gebrauche der elliptischen Functionen*, edited from Weierstrass's
  lectures).

## Errata in the original

Four apparent misprints were observed on pp. 177–191 of the *Acta Mathematica* scan (preserved in
the translation and flagged in translator's notes):

1. **p. 179, Eq. (4):** The last term prints $z_0(A p_0 g_0 - A q_0 f_0)$; the coefficient of
   $q_0 f_0$ should be $B$, i.e. $z_0(A p_0 g_0 - B q_0 f_0)$ (which is written correctly two
   lines later in the third equation of (5)).
2. **p. 179, bottom display:** The second algebraic integral prints
   $A x_0 p + B y_0 q + C z_0 r = l$, a misprint for the vertical angular momentum (area) integral
   $A p \gamma + B q \gamma' + C r \gamma'' = l$. The very next equation on p. 180,
   $A p_0 f_0 + B q_0 g_0 + C r_0 h_0 = 0$, uses the correct area integral.
3. **p. 183, linear system for $p_m, q_m, r_m, f_m, g_m, h_m$:** The first three equations print
   $-z_0 g_m + y_0 h_m$, $-x_0 h_m + z_0 f_m$, and $-y_0 f_m + x_0 g_m$ on the left-hand side.
   Since (1) has $+(y_0 \gamma'' - z_0 \gamma')$ etc. on the right-hand side, moving those terms
   to the left-hand side reverses their signs to $+z_0 g_m - y_0 h_m$, $+x_0 h_m - z_0 f_m$, and
   $+y_0 f_m - x_0 g_m$.
4. **p. 183, displayed Laurent series:** $\gamma = t^{-2} \sum f_m t^n$ prints the exponent $t^n$
   instead of $t^m$ (all five other series print $t^m$).

## To check

- **Second-reader review** of the AI-drafted translation of §1–§2 (pp. 177–191) against the
  *Acta Mathematica* scan.
- **Translation of §3 and the remaining sections (pp. 191–232)**, completing the memoir's explicit
  integration via Weierstrass elliptic functions and Rosenhain theta functions.
- **Comparison with existing English translation:** Graham Hesketh, arXiv:2603.07154 (2026), was
  not consulted or compared against the scan.
- **Exact section numbering beyond §3** was not audited against pp. 193–232 of the scan.
