## Background

In 1970, B. B. Kadomtsev and V. I. Petviashvili published a four-page landmark note in *Doklady
Akademii Nauk SSSR* (vol. 192, no. 4, pp. 753–756; English translation in *Soviet Physics –
Doklady* **15** (1970), 539–541) asking a fundamental physical question: **are one-dimensional
Korteweg–de Vries (KdV) solitary waves stable against slow transverse (two-dimensional)
perturbations?** To answer it, they derived the universal two-dimensional weakly nonlinear
dispersive wave equation now known as the **Kadomtsev–Petviashvili (KP) equation**:
$$\partial_x \bigl(u_t + 6 u u_x + u_{xxx}\bigr) + 3 s \, u_{yy} = 0, \qquad s \in \{+1, -1\}.$$
The sign $s$ distinguishes two fundamentally different physical regimes:

- **$s = +1$ (KP-II, negative dispersion):** applies when the phase velocity decreases with
  wavenumber (e.g. shallow-water gravity waves with weak surface tension, Bond number $B < 1/3$,
  or ion-acoustic waves). Kadomtsev and Petviashvili proved that KdV solitons are **transversely
  stable** in KP-II: bending perturbations propagate along the soliton front as stable
  oscillatory waves.
- **$s = -1$ (KP-I, positive dispersion):** applies when the phase velocity increases with
  wavenumber (e.g. shallow-water capillary-gravity waves with strong surface tension, $B > 1/3$,
  or magnetosonic waves). Kadomtsev and Petviashvili proved that KdV solitons are **transversely
  unstable** in KP-I, undergoing long-wavelength self-focusing / filamentation instability.

Beyond its immediate impact on plasma physics and fluid mechanics, the KP equation became the
prototypical $(2+1)$-dimensional integrable PDE: KP-II exhibits resonant Mach-stem Y-junction
interactions of oblique line solitons (Miles 1977), while KP-I admits nonsingular,
algebraically decaying two-dimensional **rational lump solitons** (Manakov, Zakharov, Bordag,
Its & Matveev 1977) that arise as the nonlinear saturated outcome of the Kadomtsev–Petviashvili
transverse instability.

Because the paper is still in copyright, this entry hosts no translation or scan; it provides
mathematical notes and a complete Lean 4 formalization of the linear dispersion theory, exact
oblique line solitons and 3-soliton resonance, the Kadomtsev–Petviashvili Fredholm solvability
derivation of the stability/instability dichotomy, and the exact 2D rational lump soliton of KP-I.

## What the paper does

### 1. The KP equation and its linear dispersion relation (§1)

Starting from weakly nonlinear, weakly dispersive waves propagating predominantly along the
$x$-axis with weak transverse variation in $y$, moving into the linear sound/long-wave frame
yields the canonical KP equation
$$\partial_x \bigl(u_t + 6 u u_x + u_{xxx}\bigr) + 3 s \, u_{yy} = 0.$$
Substituting a real harmonic plane wave $u(x, y, t) = \cos(k_x x + k_y y - \omega t)$ ($k_x \ne 0$)
into the linearized equation $\partial_x(u_t + u_{xxx}) + 3 s u_{yy} = 0$ produces the exact
residual $(k_x \omega + k_x^4 - 3 s k_y^2)\cos(k_x x + k_y y - \omega t)$, which vanishes
everywhere **if and only if** the KP linear dispersion relation holds:
$$\omega(k_x, k_y) = -k_x^3 + \frac{3 s k_y^2}{k_x}.$$
Its group velocity components are
$$\frac{\partial \omega}{\partial k_x} = -3 k_x^2 - \frac{3 s k_y^2}{k_x^2}, \qquad
  \frac{\partial \omega}{\partial k_y} = \frac{6 s k_y}{k_x}.$$
For $k_x > 0$ and $k_y \ne 0$, transverse modulation shifts $\omega$ upward relative to the 1D KdV
dispersion $-k_x^3$ in KP-II ($s > 0$) and downward in KP-I ($s < 0$).

### 2. Exact oblique line solitons and 3-soliton resonance

For any wavenumber $\kappa \in \mathbb{R}$ and transverse slope $p \in \mathbb{R}$, the tilted
solitary wave
$$u(x, y, t) = 2 \kappa^2 \operatorname{sech}^2\!\Bigl(\kappa \bigl(x + p y - c(\kappa, p)\,t\bigr)\Bigr),
  \qquad c(\kappa, p) = 4 \kappa^2 + 3 s p^2,$$
is an **exact solution** of the full nonlinear KP equation for every $s \in \mathbb{R}$.
Indeed, writing $f(z) = 2 \operatorname{sech}^2(z)$, the 1D KdV identity $f''' + 6 f f' = 4 f'$
reduces the bracket inside $\partial_x(\cdots)$ to
$$u_t + 6 u u_x + u_{xxx} = -3 s p^2 \kappa^3 f'(\theta),$$
whose $x$-derivative $-3 s p^2 \kappa^4 f''(\theta)$ cancels $3 s u_{yy} = +3 s p^2 \kappa^4 f''(\theta)$
identically. Setting $p = 0$ shows that the 1D KdV soliton $u_0(x - 4 \kappa^2 t) = 2 \kappa^2
\operatorname{sech}^2(\kappa(x - 4 \kappa^2 t))$ solves both KP-I and KP-II.

Moreover, tilting a line soliton ($p \ne 0$) **speeds it up** in KP-II ($c > 4 \kappa^2$ for
$s > 0$) and **slows it down** in KP-I ($c < 4 \kappa^2$ for $s < 0$). Writing the phase as
$\theta_i = \kappa_i x + \lambda_i y - \omega_i t$ with $\lambda_i = \kappa_i p_i$ and
$\omega_i = \kappa_i c(\kappa_i, p_i) = 4 \kappa_i^3 + 3 s \kappa_i p_i^2$, a wavevector triad
$\kappa_3 = \kappa_1 + \kappa_2$, $\lambda_3 = \lambda_1 + \lambda_2$ satisfies the exact
frequency-mismatch identity
$$\omega_1 + \omega_2 - \omega_3
  = \frac{3 \kappa_1 \kappa_2}{\kappa_1 + \kappa_2}
    \Bigl(s (p_1 - p_2)^2 - 4 (\kappa_1 + \kappa_2)^2\Bigr).$$
Consequently, for $\kappa_1, \kappa_2 > 0$:

- In **KP-II ($s = +1$)**, exact three-soliton Y-junction resonance ($\omega_1 + \omega_2 = \omega_3$)
  occurs if and only if $|p_1 - p_2| = 2 (\kappa_1 + \kappa_2)$ (Miles 1977 Mach-stem resonance).
- In **KP-I ($s = -1$)**, $\omega_1 + \omega_2 < \omega_3$ strictly, forbidding real Y-junction
  line-soliton resonances.

### 3. Transverse stability / instability dichotomy (1970, main result)

Consider a 1D KdV soliton $u_0(\xi) = 2 \kappa^2 \operatorname{sech}^2(\kappa \xi)$ ($\kappa > 0$)
propagating at speed $c = 4 \kappa^2$ in the moving coordinate $\xi = x - c t$. It solves the
stationary KdV equations
$$u_0'' + 3 u_0^2 - 4 \kappa^2 u_0 = 0, \qquad u_0''' + (6 u_0 - 4 \kappa^2) u_0' = 0.$$
Linearizing the moving-frame KP equation around $u_0$ for a normal mode
$u(\xi, y, t) = u_0(\xi) + \varepsilon \phi(\xi) e^{\Omega t + i k_y y}$ gives
$$\partial_\xi \bigl(\Omega \phi + \mathcal{L}[\phi]\bigr) = 3 s k_y^2 \phi,$$
where
$$M[g] := g'' + (6 u_0 - 4 \kappa^2) g, \qquad
  \mathcal{L}[g] := \partial_\xi(M[g]) = g''' + (6 u_0 - 4 \kappa^2) g' + 6 u_0' g,$$
and the formal $L^2$-adjoint is $\mathcal{L}^*[h] := -M[h'] = -h''' + (4 \kappa^2 - 6 u_0) h'$.
The spectral structure at the origin is completely explicit:

1. **Translation zero mode:** $M[u_0'] = 0$ and $\mathcal{L}[u_0'] = 0$.
2. **Adjoint zero mode:** $\mathcal{L}^*[u_0] = -M[u_0'] = 0$.
3. **Speed-variation generalized zero mode:** differentiating $u_{\mathrm{sol}}(c, \xi) =
   \frac{c}{2}\operatorname{sech}^2(\frac{\sqrt{c}}{2}\xi)$ with respect to $c$ at $c = 4\kappa^2$
   gives
   $$v_0(\xi) := \left.\frac{\partial u_{\mathrm{sol}}}{\partial c}\right|_{c = 4\kappa^2}
     = \frac{1}{2}\operatorname{sech}^2(\kappa \xi)\bigl(1 - \kappa \xi \tanh(\kappa \xi)\bigr)
     = \frac{1}{4\kappa^2}\Bigl(u_0(\xi) + \frac{1}{2}\xi u_0'(\xi)\Bigr),$$
   which satisfies $M[v_0] = u_0$ and $\mathcal{L}[v_0] = u_0'$.
4. **Exact Lagrange identity & Fredholm orthogonality:** for any $C^3$ function $\phi$,
   $$u_0\,\mathcal{L}[\phi] = \frac{d}{d\xi}\bigl(u_0 M[\phi] - u_0' \phi' + u_0'' \phi\bigr),$$
   so any decaying perturbation with vanishing boundary flux at $\pm\infty$ satisfies
   $\int_{-\infty}^{\infty} u_0(\xi)\,\mathcal{L}[\phi](\xi)\,d\xi = 0$.
5. **Exact soliton integrals:**
   $$\int_{-\infty}^{\infty} u_0(\xi)\,d\xi = 4 \kappa, \qquad
     \int_{-\infty}^{\infty} u_0(\xi)^2\,d\xi = \frac{16}{3}\kappa^3 = \frac{2}{3} c^{3/2}, \qquad
     \int_{-\infty}^{\infty} u_0(\xi) v_0(\xi)\,d\xi = \kappa = \frac{d}{dc}\!\left(\frac{1}{2} \int_{-\infty}^{\infty} u_{\mathrm{sol}}^2\,d\xi\right).$$

Expanding $\phi = \phi_0 + \phi_1 + \phi_2 + \cdots$ in small transverse wavenumber $k_y$ with
$\Omega = O(k_y)$ yields:

- **$O(1)$:** $\mathcal{L}[\phi_0] = 0 \implies \phi_0 = u_0'$ (rigid transverse shift of the soliton).
- **$O(k_y)$:** $\mathcal{L}[\phi_1] = -\Omega u_0' \implies \phi_1 = -\Omega v_0$ (local speed/amplitude modulation).
- **$O(k_y^2)$:** integrating $\partial_\xi(\Omega \phi_1 + \mathcal{L}[\phi_2]) = 3 s k_y^2 u_0'$ once gives
  $$\mathcal{L}[\phi_2] = \Omega^2 v_0 + 3 s k_y^2 u_0.$$

Applying Fredholm orthogonality against $u_0 \in \ker \mathcal{L}^*$ yields
$$\Omega^2 \int_{-\infty}^{\infty} u_0 v_0\,d\xi + 3 s k_y^2 \int_{-\infty}^{\infty} u_0^2\,d\xi = 0
  \;\iff\; \Omega^2 \kappa + 16 s \kappa^3 k_y^2 = 0,$$
giving the exact **Kadomtsev–Petviashvili transverse dispersion law**:
$$\Omega^2 = -16 s \kappa^2 k_y^2 = -4 s c k_y^2.$$
Thus, for every $\kappa > 0$ and $k_y \ne 0$:

- **KP-II ($s > 0$, e.g. $s = +1$):** $\Omega^2 < 0$, so no real exponential growth rate exists;
  transverse bends propagate as real oscillatory waves with $\omega = 4 \kappa \sqrt{s}\,|k_y|$
  (wave speed $4\kappa = 2\sqrt{c}$ for $s = +1$) — **transverse stability**.
- **KP-I ($s < 0$, e.g. $s = -1$):** $\Omega = 4 \kappa \sqrt{-s}\,|k_y| > 0$ ($\Omega = 4\kappa |k_y|$
  for $s = -1$) — **exponential transverse instability**.

### 4. Exact 2D rational lump soliton of KP-I ($s = -1$) and KP-II obstruction

In the unstable KP-I regime ($s = -1$), localized two-dimensional algebraic solitons exist for
every speed $c > 0$. Setting the positive-definite quadratic tau-function
$$D(x, y, t) = (x - c t)^2 + \frac{c}{3} y^2 + \frac{3}{c} \ge \frac{3}{c} > 0,$$
the Hirota transformation $u = 2 \partial_{xx} \log D$ produces the nonsingular **KP-I lump
soliton**:
$$u(x, y, t) = 4 \, \frac{-(x - c t)^2 + \frac{c}{3} y^2 + \frac{3}{c}}{\Bigl((x - c t)^2 + \frac{c}{3} y^2 + \frac{3}{c}\Bigr)^2}.$$
It solves the KP-I Hirota bilinear equation $(D_x D_t + D_x^4 - 3 D_y^2)\,D \cdot D = 0$ and the
full nonlinear KP-I PDE $\partial_x(u_t + 6 u u_x + u_{xxx}) - 3 u_{yy} = 0$ everywhere in
$\mathbb{R}^3$. Its global geometry exhibits:

- **Global peak** $u(c t, 0, t) = \frac{4 c}{3} > 0$, with $u(x, y, t) \le \frac{4 c}{3}$ everywhere.
- **Two symmetric negative troughs** along $y = 0$ at $x = c t \pm 3 / \sqrt{c}$, attaining the
  global minimum $-\frac{c}{6} < 0$, with $-\frac{c}{6} \le u(x, y, t)$ everywhere.
- **Algebraic $O(1/r^2)$ decay** in all directions: $|u(x, y, t)| \le 4 / D(x, y, t)$.
- **Zero longitudinal mass** along every horizontal line: $\int_{-\infty}^{\infty} u(x, y, t)\,dx = 0$.

Conversely, for a general quadratic tau-function $D(\xi, y) = \xi^2 + a y^2 + b$ ($\xi = x - v t$)
to solve the KP Hirota bilinear equation $(D_x D_t + D_x^4 + 3 s D_y^2)\,D \cdot D = 0$, the
coefficients must obey $v = -3 s a$ and $s a b = -1$. In KP-II ($s = +1$), this forces
$a b = -1 < 0$, proving that no positive-definite ($a, b > 0$) nonsingular rational lump
denominator exists in KP-II.

## What the Lean file proves

| Paper result | Lean declaration | Status |
|---|---|---|
| Exact KP group velocities $\partial\omega/\partial k_x$ and $\partial\omega/\partial k_y$ | `kpDispersion_hasDerivAt_kx`, `kpDispersion_hasDerivAt_ky` | proved |
| Linear KP plane-wave PDE derivatives & $\iff$ dispersion characterization | `kp_linear_plane_wave_residual`, `kp_linear_plane_wave_iff` | proved |
| Linear transverse dispersion sign dichotomy (KP-II vs KP-I) | `kp_dispersion_transverse_sign_dichotomy` | proved |
| Oblique line soliton speed $c(\kappa, p) = 4\kappa^2 + 3 s p^2$ & tilt dichotomy | `kp_oblique_speed_formula` | proved |
| Exact oblique line soliton solves full nonlinear KP everywhere in $\mathbb{R}^3$ | `kp_line_soliton_exact` | proved |
| 1D KdV 1-soliton solves both KP-I and KP-II | `kdv_soliton_solves_kp` | proved |
| 3-soliton Y-junction resonance identity, KP-II Miles criterion & KP-I prohibition | `kp_three_soliton_resonance_identity`, `kp2_miles_resonance_iff`, `kp1_no_three_soliton_resonance` | proved |
| Stationary KdV soliton ODEs ($u_0'' + 3 u_0^2 = 4\kappa^2 u_0$, $u_0''' + (6 u_0 - 4\kappa^2)u_0' = 0$) | `kdvSoliton_second_order_ode`, `kdvSoliton_third_order_ode` | proved |
| Translation, adjoint, and speed-variation modes ($M[u_0'] = 0$, $\mathcal{L}[u_0'] = 0$, $\mathcal{L}^*[u_0] = 0$, $\mathcal{L}[v_0] = u_0'$) | `kdv_translation_zero_mode`, `kdv_adjoint_zero_mode`, `solitonSpeedDeriv_eq_deriv_speed`, `kdv_linear_speed_mode` | proved |
| Exact KdV soliton integrals ($\int u_0 = 4\kappa$, $\int u_0^2 = \frac{16}{3}\kappa^3$, $\int u_0 v_0 = \kappa = \frac{d}{dc}(\frac{1}{2}P)$) | `kdv_soliton_mass_integral`, `kdv_soliton_momentum_integral`, `kdv_soliton_momentum_speed_deriv`, `kdv_soliton_speed_inner_product` | proved |
| Pointwise Lagrange identity & Fredholm orthogonality $\int u_0 \mathcal{L}[\phi] = 0$ | `kdv_lagrange_identity`, `kdv_fredholm_orthogonality` | proved |
| KP transverse dispersion law $\Omega^2 = -16 s \kappa^2 k_y^2 = -4 s c k_y^2$ | `kp_transverse_dispersion_from_solvability` | proved |
| KP-II stability, KP-I instability, and complete dichotomy ($\exists \Omega > 0 \iff s < 0$) | `kp2_transverse_stability`, `kp1_transverse_instability`, `kp_stability_dichotomy` | proved |
| KP-I lump nonsingularity, Hirota bilinear identity & exact nonlinear KP-I PDE | `kp1_lump_denom_pos`, `kp1_lump_hirota_bilinear`, `kp1_lump_solves_kp1` | proved |
| KP-I lump peak ($4c/3$), negative troughs ($-c/6$), algebraic decay ($|u| \le 4/D$), zero $x$-mass | `kp1_lump_peak`, `kp1_lump_troughs`, `kp1_lump_algebraic_decay`, `kp1_lump_zero_x_mass` | proved |
| KP-II quadratic Hirota obstruction ($s a b = -1$ forbids $a, b > 0$) | `kp2_no_positive_lump_denominator` | proved |

## How the formal statements match the paper

- **Canonical normalization:** Kadomtsev and Petviashvili (1970) write the equation in physical
  units with coefficients depending on the sound speed $c_0$ and dispersion length $\beta$. The
  formalization uses the standard rescaled canonical KP equation
  $\partial_x(u_t + 6 u u_x + u_{xxx}) + 3 s u_{yy} = 0$ ($s = +1$ for KP-II / negative
  dispersion, $s = -1$ for KP-I / positive dispersion), in which the KdV 1-soliton has the
  clean form $2 \kappa^2 \operatorname{sech}^2(\kappa(x - 4\kappa^2 t))$ and the transverse
  modulation law takes the exact form $\Omega^2 = -16 s \kappa^2 k_y^2 = -4 s c k_y^2$ (matching
  the small-$k_y$ asymptotics of Zakharov's 1975 exact KP-I spectrum).
- **Genuine `HasDerivAt` PDE verification:** Both `kp_line_soliton_exact` and `kp1_lump_solves_kp1`
  are certified through the `SolvesKPAt` predicate, which constructs explicit Mathlib
  `HasDerivAt` witnesses for every partial derivative ($u_t, u_x, u_{xx}, u_{xxx}, \partial_x(u_t + 6 u u_x + u_{xxx}), u_y, u_{yy}$)
  at every $(x, y, t) \in \mathbb{R}^3$.
- **Exact lump parameterization:** For the canonical KP-I coefficient $-3 u_{yy}$, a lump of
  speed $c > 0$ has tau-function $D = (x - c t)^2 + (c/3) y^2 + 3/c$, peak $4c/3$, and troughs
  $-c/6$ at $x = c t \pm 3/\sqrt{c}$ (rescaling $c \mapsto 3 c$ recovers the equivalent form
  $D = (x - 3 c t)^2 + c y^2 + 1/c$).
- **Rigorous improper integrals and Fredholm orthogonality:** All integrals over $\mathbb{R}$
  ($\int u_0$, $\int u_0^2$, $\int u_0 v_0$, $\int u_{\mathrm{lump}}\,dx$, and
  $\int u_0 \mathcal{L}[\phi]$) are proved as genuine Bochner/Lebesgue integrals via the improper
  Fundamental Theorem of Calculus (`integral_of_hasDerivAt_of_tendsto`), with explicit
  integrability proofs and boundary limits.

## To check

- Exact physical constants and equation numbering in the original 1970 Russian print
  (*Doklady Akademii Nauk SSSR* **192**:4, pp. 753–756) for mapping between the physical sound
  speed/dispersion parameters and the canonical rescaling $\partial_x(u_t + 6 u u_x + u_{xxx}) + 3 s u_{yy} = 0$.
