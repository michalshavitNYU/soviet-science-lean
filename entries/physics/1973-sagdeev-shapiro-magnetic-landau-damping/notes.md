## Background

In an unmagnetized collisionless plasma, a finite-amplitude monochromatic electrostatic wave
$\mathbf{E} = E_0 \sin(k x - \omega t)\,\hat{\mathbf{x}}$ traps resonant particles in its
potential troughs; as O'Neil (1965) and Mazitov (1965) showed, phase mixing of these trapped
particles arrests linear Landau damping on the bounce timescale $\tau_B \sim \omega_B^{-1}$
(where $\omega_B = \sqrt{q k E_0 / m}$).

In their 1973 *Pis'ma v ZhETF* note, R. Z. Sagdeev and V. D. Shapiro discovered a striking
singular perturbation effect: even an arbitrarily weak static magnetic field
$\mathbf{B} = B_0\,\hat{\mathbf{z}}$ directed perpendicular to the wave vector dramatically
alters the fate of trapped particles. While trapped in a wave trough ($v_x \approx v_\phi = \omega/k$),
a particle experiences the transverse Lorentz force $-q (v_\phi / c) B_0\,\hat{\mathbf{y}}$ and
is accelerated steadily along the wavefront—the mechanism later termed **surfatron** (or
wave-surfing) acceleration. As $|v_y|$ grows, the counteracting longitudinal Lorentz force
$q (v_y / c) B_0\,\hat{\mathbf{x}}$ tilts the effective wave potential until $|v_y|$ exceeds
the $E \times B$ drift velocity $c E_0 / B_0$, at which point the non-relativistic particle is
inevitably **detrapped**, escaping the wave trough with transverse kinetic energy
$\Delta \mathcal{E}_y \sim \frac{1}{2} m (c E_0 / B_0)^2 \propto B_0^{-2}$ and restoring
collisionless damping against nonlinear saturation.

A decade later, Katsouleas and Dawson (*Phys. Rev. Lett.* **51** (1983), 392–395) extended the
Sagdeev–Shapiro mechanism to the relativistic regime, discovering that because the relativistic
transverse velocity is bounded strictly below $c/\gamma_\phi$ (where
$\gamma_\phi = (1 - v_\phi^2/c^2)^{-1/2}$), magnetic detrapping is completely suppressed when
$E_0 > \gamma_\phi B_0$, allowing unlimited linear relativistic energy growth.

Because the 1973 paper is still in copyright, this entry hosts no translation or scan; it
provides mathematical notes and a complete Lean 4 formalization of the exact non-relativistic
dynamics, unconditional magnetic detrapping, static trapping threshold $\Omega \ge \omega_B$,
and the relativistic surfatron threshold $E_0 \ge \gamma_\phi B_0$.

## Mathematical summary

Consider a particle of charge $q > 0$ and mass $m > 0$ (Gaussian CGS units) in the electrostatic
wave $\mathbf{E} = E_0 \sin(k x - \omega t)\,\hat{\mathbf{x}}$ and transverse magnetic field
$\mathbf{B} = B_0\,\hat{\mathbf{z}}$, with cyclotron frequency $\Omega = q B_0 / (m c) > 0$,
bounce frequency $\omega_B = \sqrt{q k E_0 / m} > 0$, phase velocity $v_\phi = \omega / k > 0$,
and $E \times B$ velocity $v_{E \times B} = c E_0 / B_0 = q E_0 / (m \Omega) = \omega_B^2 / (k \Omega)$.

### 1. Exact Lorentz equations, phase reduction, and wave-frame Jacobi invariant

The non-relativistic equations of motion are
$$\ddot{x} = \frac{q E_0}{m} \sin(k x - \omega t) + \Omega \dot{y}, \qquad \ddot{y} = -\Omega \dot{x}.$$

1. **Canonical $y$-momentum conservation:** $\frac{d}{dt}(v_y + \Omega x) = 0$, hence
   $v_y(t) = v_{y0} - \Omega (x(t) - x_0)$ for all $t \in \mathbb{R}$.
2. **Reduced biased-pendulum ODE:** Substituting $v_y(t)$ into the equation for the wave-frame
   phase $\xi(t) = k x(t) - \omega t$ yields the exact closed second-order ODE
   $$\ddot{\xi} + \Omega^2 \xi = \omega_B^2 \sin\xi + k \Omega (v_{y0} + \Omega x_0) - \Omega^2 \omega t.$$
3. **Zero magnetic work & wave-frame Jacobi invariant:** In the laboratory frame,
   $\frac{d}{dt}[\frac{1}{2} m (v_x^2 + v_y^2)] = q E_0 v_x \sin\xi$. In the frame moving at
   $v_\phi \hat{\mathbf{x}}$, the wave mechanical energy
   $\mathcal{H}_{\text{wf}} = \frac{1}{2} m ((v_x - v_\phi)^2 + v_y^2) + \frac{q E_0}{k}\cos\xi$
   varies as $\dot{\mathcal{H}}_{\text{wf}} = -m \Omega v_\phi v_y$, reflecting the work of the
   motional electric field $E_y' = -(v_\phi / c) B_0$. Including its potential energy
   $m \Omega v_\phi y = q (v_\phi / c) B_0 y$ yields the exact conserved **wave-frame Jacobi
   integral**
   $$K(t) = \frac{1}{2} m \bigl((v_x - v_\phi)^2 + v_y^2\bigr) + \frac{q E_0}{k}\cos(k x - \omega t) + m \Omega v_\phi y(t) = \text{const}.$$

### 2. Transverse acceleration and unconditional non-relativistic detrapping

Rewriting canonical $y$-momentum conservation in terms of $\xi(t)$ gives
$$v_y(t) = v_{y0} - \Omega v_\phi t - \frac{\Omega}{k}(\xi(t) - \xi_0).$$
A stationary point of $\ddot{x} = 0$ exists iff $|v_y| \le c E_0 / B_0 = v_{E \times B}$.
In fact, from the exact $\xi$-ODE one obtains an **unconditional no-permanent-trapping
theorem**: if $|\xi(t)| \le M$ held for all $t \ge 0$, then for $t$ sufficiently large the
linearly growing drift term $-\Omega^2 \omega t$ dominates all bounded terms, forcing
$\ddot{\xi}(t) \le -1$ for all $t \ge T_0$ and hence $\xi(t) \to -\infty$, a contradiction.
Thus **no** non-relativistic trajectory can stay phase-trapped for all $t \ge 0$.

Starting from $v_{y0} = 0$ in a wave trough, the transverse speed reaches $v_{E \times B}$ at
$$t_{\text{detrap}} = \frac{\omega_B^2}{\Omega^2 \omega} = \frac{c E_0}{\Omega B_0 v_\phi}, \qquad
  \Delta \mathcal{E}_y = \frac{1}{2} m \left(\frac{c E_0}{B_0}\right)^2 = \frac{m \omega_B^4}{2 k^2 \Omega^2}.$$
The dimensionless number of bounce oscillations before detrapping is governed by
$\omega_B t_{\text{detrap}} = (\omega_B / \Omega)^2 (\omega_B / \omega)$, which exceeds $1$
precisely in the weak-field regime $\Omega / \omega_B < (\omega_B / \omega)^{1/2}$.

### 3. Static effective potential and strong-field trapping suppression ($\Omega \ge \omega_B$)

The autonomous restoring force $-\Omega^2 \xi + \omega_B^2 \sin\xi = -U_{\text{eff}}'(\xi)$
derives from the effective potential
$$U_{\text{eff}}(\xi) = \frac{1}{2}\Omega^2 \xi^2 + \omega_B^2 \cos\xi, \qquad
  U_{\text{eff}}''(\xi) = \Omega^2 - \omega_B^2 \cos\xi.$$
- **Strong field ($\Omega \ge \omega_B$):** When $\Omega > \omega_B$, $U_{\text{eff}}''(\xi) > 0$
  everywhere so $U_{\text{eff}}$ is strictly convex on $\mathbb{R}$. Even at the threshold
  $\Omega = \omega_B$, $U_{\text{eff}}'$ is strictly increasing (using $\sin b - \sin a < b - a$
  for $a < b$), so $\xi = 0$ is the unique critical point and strict global minimizer—secondary
  trapping wells vanish completely.
- **Weak field ($0 < \Omega < \omega_B$):** The origin $\xi = 0$ is an unstable local maximum
  ($U_{\text{eff}}''(0) = \Omega^2 - \omega_B^2 < 0$), and there is a unique symmetric pair of
  stable trapping wells $\pm \xi_*$ with $\xi_* \in (0, \pi)$ solving
  $\sin \xi_* = (\Omega^2 / \omega_B^2)\xi_*$, where $U_{\text{eff}}''(\pm \xi_*) > 0$ and
  $U_{\text{eff}}(\pm \xi_*) < U_{\text{eff}}(0)$.

### 4. Relativistic surfatron acceleration and the exact threshold $E_0 \ge \gamma_\phi B_0$

For a subluminal wave ($0 < v_\phi < c$, $\beta_\phi = v_\phi / c$,
$\gamma_\phi = (1 - \beta_\phi^2)^{-1/2} > 1$), a relativistic particle locked at $v_x \equiv v_\phi$
evolves according to $\dot{p}_y = -q \beta_\phi B_0$, so $p_y(t) = p_{y0} - q \beta_\phi B_0 t$,
$\gamma(t) = \gamma_\phi \sqrt{1 + (p_y(t)/(mc))^2}$, and $p_x(t) = \gamma(t) m v_\phi$.
Differentiating $p_x(t)$ and using $1 + \gamma_\phi^2 \beta_\phi^2 = \gamma_\phi^2$ gives the
exact longitudinal Lorentz force residual
$$\dot{p}_x - q \frac{v_y}{c} B_0 = -\gamma_\phi^2 q \frac{v_y}{c} B_0.$$
Because $v_x = v_\phi$ restricts the transverse velocity strictly to $|v_y(t)| < c / \gamma_\phi$
for all $t \in \mathbb{R}$, the required wave electric force obeys the universal bound
$$|F_{\text{req}}(t)| = \gamma_\phi^2 q \frac{|v_y(t)|}{c} B_0 < \gamma_\phi q B_0.$$
Hence:
- **Above threshold ($E_0 \ge \gamma_\phi B_0$):** The wave force $q E_0 \sin\xi$ suffices to
  hold $v_x = v_\phi$ for all $t \in \mathbb{R}$. As $t \to +\infty$, $v_y(t) \to -c / \gamma_\phi$,
  the equilibrium phase converges to $\arcsin(\gamma_\phi B_0 / E_0)$, and the relativistic
  energy $\mathcal{E}(t) = \gamma(t) m c^2$ grows linearly without bound at exact asymptotic rate
  $$\frac{\mathcal{E}(t)}{t} \longrightarrow \gamma_\phi q v_\phi B_0.$$
- **Below threshold ($0 < E_0 < \gamma_\phi B_0$):** Since $|v_y(t)| \to c/\gamma_\phi$, there is
  an explicit finite time $T$ beyond which $|F_{\text{req}}(t)| > q E_0$, so no wave phase can
  sustain $v_x = v_\phi$ and relativistic magnetic detrapping still occurs.

## What the Lean file proves

| Result | Lean declaration | Status |
|---|---|---|
| Canonical $y$-momentum conservation $v_y + \Omega x = \text{const}$ | `canonical_y_momentum_conserved` | proved |
| Reduced biased-pendulum ODE for $\xi = k x - \omega t$ | `wave_phase_ode` | proved |
| Instantaneous kinetic energy balance (zero magnetic work) | `kinetic_energy_rate` | proved |
| Wave-frame mechanical energy rate $\dot{\mathcal{H}}_{\text{wf}} = -m\Omega v_\phi v_y$ | `wave_frame_energy_rate` | proved |
| Exact wave-frame Jacobi invariant $K(t) = \text{const}$ | `wave_frame_jacobi_invariant` | proved |
| Transverse velocity growth in wave-frame phase coordinates | `trapped_transverse_velocity_growth` | proved |
| $E \times B$ velocity identities & force-balance equivalence | `exb_vel_identities`, `force_balance_iff` | proved |
| Bounded phase $\implies |v_y(t)| > c E_0 / B_0$ in finite time | `trapped_exceeds_exb_velocity` | proved |
| Unconditional non-relativistic magnetic detrapping | `no_permanent_nonrelativistic_trapping` | proved |
| Detrapping time, energy gain $\propto B_0^{-2}$, and multi-bounce criterion | `detrap_time_and_energy_gain` | proved |
| Static potential derivatives & strict convexity for $\Omega > \omega_B$ | `effectivePotential_secondDeriv`, `effectivePotential_strictConvex_of_gt` | proved |
| Strong-field suppression of trapping ($\Omega \ge \omega_B$) | `strong_field_unique_critical_point` | proved |
| Weak-field trapping wells ($0 < \Omega < \omega_B$, unique $\pm \xi_* \in (0,\pi)$) | `weak_field_trapping_wells_exist` | proved |
| Relativistic dispersion identity along phase-locked trajectory | `surfGamma_dispersion` | proved |
| Exact relativistic surfatron force identity | `surfPx_lorentz_residual` | proved |
| Relativistic velocity & force ceilings ($|v_y| < c/\gamma_\phi$, $|F_{\text{req}}| < \gamma_\phi q B_0$) | `surfVy_strict_bound`, `surfatron_required_force_bound` | proved |
| Relativistic unlimited-trapping sufficiency ($E_0 \ge \gamma_\phi B_0$) | `surfatron_unlimited_trapping_sufficient` | proved |
| Asymptotic locking phase $\arcsin(\gamma_\phi B_0 / E_0)$ & linear energy growth | `surfatron_asymptotic_phase`, `surfEnergy_asymptotic_rate` | proved |
| Finite-time detrapping below threshold ($E_0 < \gamma_\phi B_0$) | `surfatron_detrapping_below_threshold` | proved |

## How the formal statements match the paper

- **Gaussian CGS units and sign convention:** The Lean file uses Gaussian CGS units with a
  positively charged particle $q > 0$, $\mathbf{E} = E_0 \sin(k x - \omega t)\,\hat{\mathbf{x}}$,
  and $\mathbf{B} = B_0\,\hat{\mathbf{z}}$. For electrons ($q = -e < 0$), reversing the signs of
  $E_0$ and $B_0$ (or reflecting $y \mapsto -y$) produces identical equations with
  $\Omega = |q| B_0 / (m c) > 0$ and $\omega_B^2 = |q| k E_0 / m > 0$.
- **Unconditional detrapping without extra regularity assumptions:** The theorem
  `no_permanent_nonrelativistic_trapping` requires no upper bound on $|\dot{\xi}(t)|$: once
  $|\xi(t)| \le M$ forces $\ddot{\xi}(t) \le -1$ on $[T_0, \infty)$, two applications of the
  Mean Value Theorem (`antitoneOn_of_deriv_nonpos`) give an explicit quadratic upper bound
  $\xi(t) \le \xi(T_0) + \dot{\xi}(T_0)(t - T_0) - \frac{1}{2}(t - T_0)^2 \to -\infty$.
- **Relativistic phase-locking:** Section 4 formalizes the exact force balance along the
  constant-velocity surfing trajectory $v_x \equiv v_\phi$, establishing both directions of the
  famous $E_0 \ge \gamma_\phi B_0$ Katsouleas–Dawson (1983) relativistic extension of the
  Sagdeev–Shapiro (1973) mechanism.
- **Kinetic damping rate:** Sagdeev and Shapiro (1973) also compute the asymptotic nonlinear
  Landau damping decrement $\gamma$ by averaging particle energy absorption over the resonant
  electron distribution; the present Lean module focuses on the exact single-particle nonlinear
  dynamics, trapping/detrapping theorems, and relativistic surfatron threshold.
