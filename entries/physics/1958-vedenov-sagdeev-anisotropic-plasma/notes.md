## Background

In 1958, A. A. Vedenov and R. Z. Sagdeev published a landmark paper in the third volume of
Academician M. A. Leontovich's Soviet thermonuclear fusion collection *Fizika plazmy i problema
upravlyaemykh termoyadernykh reaktsii* (pp. 278–284; English translation by Pergamon Press, 1959,
pp. 332–339). Studying a collisionless magnetized plasma with an anisotropic ion velocity
distribution ($T_\perp \neq T_\parallel$, as produced in magnetic mirror traps, adiabatic
compression, or the solar wind), they established the **kinetic mirror instability** alongside the
**firehose (hose) instability** and uncovered one of the most famous quantitative discrepancies
between fluid and kinetic plasma theory: the factor-of-6 error in the Chew–Goldberger–Low (CGL)
double-adiabatic mirror threshold.

Because the paper is still in copyright, this entry hosts no translation or scan; it provides
mathematical notes and a complete Lean 4 formalization of the dispersion relations, bi-Maxwellian
velocity moments, kinetic and CGL mirror thresholds, and the full low-frequency
$(\beta_\parallel, \beta_\perp)$ stability diagram.

## What the paper does

### 1. Plasma parameters and anisotropy

Working in Gaussian (CGS) units for a uniform equilibrium magnetic field $B_0$ and mass density
$\rho$, the magnetic pressure, parallel and perpendicular plasma betas, Alfvén speed squared, and
anisotropy parameter are
$$P_B = \frac{B_0^2}{8\pi}, \qquad
  \beta_\parallel = \frac{8\pi P_\parallel}{B_0^2}, \qquad
  \beta_\perp = \frac{8\pi P_\perp}{B_0^2}, \qquad
  v_A^2 = \frac{B_0^2}{4\pi \rho}, \qquad
  A = \frac{P_\perp}{P_\parallel} - 1.$$
For a bi-Maxwellian ion species of number density $n$ and temperatures $(T_\parallel, T_\perp)$,
$P_\parallel = n T_\parallel$ and $P_\perp = n T_\perp$, so
$\beta_\perp / \beta_\parallel = P_\perp / P_\parallel = T_\perp / T_\parallel$.

### 2. Alfvén / firehose instability ($P_\parallel > P_\perp$)

Low-frequency shear Alfvén perturbations with parallel wavenumber $k_\parallel$ obey the
dispersion relation
$$\omega^2 = k_\parallel^2 \left(v_A^2 + \frac{P_\perp - P_\parallel}{\rho}\right)
  = k_\parallel^2 v_A^2 \left(1 + \frac{\beta_\perp - \beta_\parallel}{2}\right).$$
When parallel pressure sufficiently exceeds perpendicular pressure, centrifugal streaming along
curved field lines overcomes magnetic tension, driving the **firehose instability** ($\omega^2 < 0$):
$$P_\parallel - P_\perp > \frac{B_0^2}{4\pi}
  \quad\Longleftrightarrow\quad
  \beta_\parallel - \beta_\perp > 2,$$
with purely growing rate
$$\gamma = |k_\parallel| \sqrt{\frac{P_\parallel - P_\perp}{\rho} - v_A^2}
  = |k_\parallel| v_A \sqrt{\frac{\beta_\parallel - \beta_\perp}{2} - 1}.$$
In particular, an isotropic plasma ($P_\parallel = P_\perp$) recovers $\omega^2 = k_\parallel^2 v_A^2 > 0$,
and any low-beta plasma with $\beta_\parallel \le 2$ is unconditionally immune to firehose
instability.

### 3. Bi-Maxwellian velocity moments and the kinetic mirror instability ($T_\perp > T_\parallel$)

For a quasi-static compressional perturbation $\delta B_\parallel$ with $k_\perp \gg k_\parallel$,
guiding-center conservation of magnetic moment $\mu = m v_\perp^2 / (2 B)$ and total energy
$E = \frac{1}{2} m v_\parallel^2 + \mu B$ (assuming cold electrons, $E_\parallel = 0$) gives, via
Liouville's theorem for a bi-Maxwellian equilibrium $f_0 \propto \exp(-m v_\perp^2 / (2 T_\perp) - m v_\parallel^2 / (2 T_\parallel))$,
$$\delta f = \frac{1}{2} m v_\perp^2 \left(\frac{1}{T_\perp} - \frac{1}{T_\parallel}\right)
  f_0 \frac{\delta B_\parallel}{B_0}.$$
Integrating $\frac{1}{2} m v_\perp^2\,\delta f$ over velocity space yields
$$\frac{\delta P_\perp}{\delta B_\parallel / B_0}
  = \frac{n m^2}{4} \left(\frac{1}{T_\perp} - \frac{1}{T_\parallel}\right) \langle v_\perp^4 \rangle.$$
In cylindrical velocity coordinates, with $a = m / (2 T_\perp)$, the normalized 2D Maxwellian
perpendicular speed distribution $2 a v_\perp e^{-a v_\perp^2}\,dv_\perp$ has exact moments
$$\langle 1 \rangle = 1, \qquad
  \langle v_\perp^2 \rangle = \frac{1}{a} = \frac{2 T_\perp}{m}, \qquad
  \langle v_\perp^4 \rangle = \frac{2}{a^2} = 2 \langle v_\perp^2 \rangle^2$$
(equivalently $\int_0^\infty u^2 e^{-u}\,du = 2 (\int_0^\infty u e^{-u}\,du)^2$ in the dimensionless
energy variable $u = m v_\perp^2 / (2 T_\perp)$). Adding the magnetic pressure perturbation
$\delta(B^2 / (8\pi)) = (B_0^2 / (4\pi))(\delta B_\parallel / B_0)$ yields total perpendicular
pressure response
$$\frac{\delta P_{\mathrm{tot}}}{\delta B_\parallel / B_0}
  = \frac{B_0^2}{4\pi} \, \Lambda, \qquad
  \Lambda = 1 + \beta_\perp \left(1 - \frac{T_\perp}{T_\parallel}\right)
  = 1 + \frac{8\pi P_\perp}{B_0^2}\left(1 - \frac{P_\perp}{P_\parallel}\right).$$
Instability occurs when $\Lambda < 0$ (negative total perpendicular compressibility—particles
are expelled from magnetic crests into troughs by the mirror force $-\mu \nabla_\parallel B$),
giving the **Vedenov–Sagdeev (1958) mirror threshold**:
$$\frac{P_\perp^2}{P_\parallel} - P_\perp > \frac{B_0^2}{8\pi}
  \quad\Longleftrightarrow\quad
  \beta_\perp \left(\frac{T_\perp}{T_\parallel} - 1\right) > 1.$$
When finite parallel wavenumber $k_\parallel$ is retained, magnetic field-line bending adds a
strictly stabilizing term $(k_\parallel / k_\perp)^2 (1 + (\beta_\perp - \beta_\parallel)/2) > 0$
(in the $T_\perp > T_\parallel$ regime), so oblique modes are unstable precisely when
$$(k_\parallel / k_\perp)^2 < \frac{-\Lambda}{1 + (\beta_\perp - \beta_\parallel)/2}.$$

### 4. Exact kinetic vs. CGL double-adiabatic discrepancy (factor of 6)

Applying instead the Chew–Goldberger–Low (1956) double-adiabatic fluid closure
$$\frac{\delta P_\perp}{P_\perp} = \frac{\delta \rho}{\rho} + \frac{\delta B_\parallel}{B_0}, \qquad
  \frac{\delta P_\parallel}{P_\parallel} = 3 \frac{\delta \rho}{\rho} - 2 \frac{\delta B_\parallel}{B_0},$$
together with quasi-static parallel force balance
$\delta P_\parallel + (P_\perp - P_\parallel) \delta B_\parallel / B_0 = 0$, eliminates
$\delta \rho / \rho = (1 - P_\perp / (3 P_\parallel)) \delta B_\parallel / B_0$ and gives
$$\Lambda_{\mathrm{CGL}} = 1 + \beta_\perp \left(1 - \frac{P_\perp}{6 P_\parallel}\right),$$
whose instability threshold is
$$\frac{P_\perp^2}{6 P_\parallel} - P_\perp > \frac{B_0^2}{8\pi}
  \quad\Longleftrightarrow\quad
  \beta_\perp \left(\frac{T_\perp}{6 T_\parallel} - 1\right) > 1.$$
Comparing the two functionals gives the exact positive gap
$$\Lambda_{\mathrm{CGL}} - \Lambda_{\mathrm{kin}}
  = \frac{5}{6} \beta_\perp \frac{T_\perp}{T_\parallel} > 0.$$
Consequently, CGL fluid theory misses the entire kinetic mirror band
$$1 + \frac{1}{\beta_\perp} < \frac{T_\perp}{T_\parallel} \le 6 \left(1 + \frac{1}{\beta_\perp}\right).$$
In particular, whenever $1 < T_\perp / T_\parallel \le 6$, CGL predicts unconditional stability for
all $\beta_\perp > 0$, whereas kinetic theory yields mirror instability once
$\beta_\perp > (T_\perp / T_\parallel - 1)^{-1}$. (Physically, the missing factor of $6$ comes from
non-adiabatic parallel heat flux and resonant particles with $v_\parallel \approx 0$ trapped in
magnetic troughs, which CGL ignores by setting the parallel heat flux to zero.)

### 5. Full $(\beta_\parallel, \beta_\perp)$ stability diagram and high-$\beta$ isotropization

Combining the firehose and kinetic mirror boundaries partitions the $(\beta_\parallel, \beta_\perp)$
positive quadrant into:
- the **firehose-unstable region** $\beta_\parallel - \beta_\perp > 2$ (strictly below the diagonal
  $\beta_\perp = \beta_\parallel$),
- the **mirror-unstable region** $\beta_\perp (\beta_\perp / \beta_\parallel - 1) > 1$ (strictly
  above the diagonal $\beta_\perp = \beta_\parallel$), and
- the **low-frequency stability wedge** containing the entire isotropic diagonal:
  $$1 - \frac{2}{\beta_\parallel} \le \frac{T_\perp}{T_\parallel} \le 1 + \frac{1}{\beta_\perp},$$
  with sharp $\beta_\parallel$-only upper bound
  $\frac{T_\perp}{T_\parallel} \le \frac{1 + \sqrt{1 + 4/\beta_\parallel}}{2} \le 1 + \frac{1}{\beta_\parallel}$.

Thus every low-frequency stable plasma satisfies $|T_\perp / T_\parallel - 1| \le 2 / \beta_\parallel$,
forcing **high-$\beta$ isotropization**: as $\beta_\parallel \to \infty$, any low-frequency stable
anisotropic plasma must satisfy $T_\perp / T_\parallel \to 1$.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| Beta & Alfvén speed identities | `beta_ratio_eq_pressure_ratio`, `pressure_diff_div_rho_eq_alfven_beta` | proved |
| Firehose dispersion in beta form | `firehoseOmegaSq_eq_beta` | proved |
| Firehose criterion (pressure & beta forms) | `firehose_instability_iff_pressure`, `firehose_instability_iff_beta` | proved |
| Isotropic & low-$\beta_\parallel$ firehose stability | `firehose_stable_isotropic`, `no_firehose_of_betaPar_le_two` | proved |
| Exact firehose growth rate $\gamma$ | `firehose_growthRate_sq`, `firehose_growthRate_eq_beta` | proved |
| Exponential & bi-Maxwellian moment ratio $= 2$ | `expMoment_ratio_two`, `biMaxwell_fourth_to_second_moment_ratio` | proved |
| Kinetic mirror response $\Lambda$ from velocity integral | `kinetic_mirror_pressure_response` | proved |
| Vedenov–Sagdeev mirror criterion ($\beta$, $P$, $T$ forms) | `mirror_instability_iff_beta`, `mirror_instability_iff_pressure`, `mirror_instability_iff_temp` | proved |
| Necessity of $T_\perp > T_\parallel$ & monotonicity of $\Lambda$ | `mirror_requires_perp_gt_par`, `mirrorLambda_strictAnti_in_ratio`, `mirrorLambda_strictAnti_in_betaPerp` | proved |
| Oblique mirror-mode propagation angle threshold | `mirror_oblique_instability_iff` | proved |
| CGL double-adiabatic derivation & factor-of-6 gap | `cgl_mirror_from_double_adiabatic`, `cgl_mirror_instability_iff_pressure`, `cgl_minus_kinetic_mirrorLambda` | proved |
| CGL-stable yet kinetically mirror-unstable band | `cgl_stable_yet_kinetic_unstable_iff`, `cgl_stable_for_ratio_le_six_kinetic_unstable` | proved |
| Disjointness of firehose & mirror regions | `firehose_mirror_disjoint`, `isotropic_low_freq_stable` | proved |
| Stability wedge, sharp bound, & high-$\beta$ limit | `low_freq_stability_wedge_iff`, `low_freq_stable_sharp_upper_bound`, `low_freq_stable_anisotropy_envelope`, `high_beta_isotropization` | proved |

## How the formal statements match the paper

- **Gaussian (CGS) units:** All definitions (`magneticPressure`, `betaPar`, `betaPerp`,
  `alfvenSpeedSq`) use the exact Gaussian factors $8\pi$ and $4\pi$ of Vedenov and Sagdeev (1958).
- **Exact Lebesgue integrals for velocity moments:** Rather than postulating $\langle v_\perp^4 \rangle / \langle v_\perp^2 \rangle^2 = 2$, the Lean file evaluates the improper Lebesgue integrals on $(0, \infty)$ directly using Mathlib's `integral_Ioi_of_hasDerivAt_of_nonneg'` and substitutes the result into the linearized bi-Maxwellian perpendicular pressure response (`kinetic_mirror_pressure_response`).
- **Explicit physical hypotheses:** The linearized CGL double-adiabatic equations, parallel force balance, and low-frequency firehose/oblique-mirror dispersion relations are stated explicitly as hypotheses or definitions; every algebraic, integral, monotonicity, and asymptotic deduction is proved without `sorry`.

## To check

- Exact equation numbering in the 1958 Russian print (*Fizika plazmy i problema upravlyaemykh
  termoyadernykh reaktsii*, Vol. 3, pp. 278–284) and the 1959 Pergamon Press translation
  (Vol. 3, pp. 332–339), as well as the relationship to the concurrent short note in *Doklady
  Akademii Nauk SSSR* (translated in *Soviet Physics Doklady* 3, 278, 1958).
