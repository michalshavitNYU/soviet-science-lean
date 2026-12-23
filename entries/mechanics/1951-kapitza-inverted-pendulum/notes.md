## Background

In 1951, Pyotr Leonidovich Kapitza (1894–1984) published in *ZhETF* (*Zhurnal Eksperimental'noi i
Teoreticheskoi Fiziki*, **21**, no. 5, 588–597) — accompanied by a widely read pedagogical
exposition in *Uspekhi Fizicheskikh Nauk* (**44**, no. 1, 7–20) — a classic paper analyzing a
planar pendulum whose point of suspension vibrates rapidly in the vertical direction,
$y_p(t) = a \cos(\omega t)$. Although the linear stability of an inverted pendulum under vertical
vibration had been noted earlier via Mathieu functions (A. Stephenson, 1908), Kapitza was the
first to give a **physical, nonlinear, general method** explaining the phenomenon: separating the
motion into a slow angle $\varphi(t)$ and a fast driven oscillation $\xi(\varphi, t)$ and
averaging the resulting inertial torque over the rapid drive period $T = 2\pi/\omega$.

This **method of averaging and effective potential** yielded a strikingly simple criterion for
dynamic stabilization of the inverted vertical equilibrium $\varphi = \pi$:
$$a \omega > \sqrt{2 g \ell} \qquad\Longleftrightarrow\qquad a^2 \omega^2 > 2 g \ell.$$
Kapitza demonstrated the effect experimentally on a physical apparatus (during his years of house
arrest at Nikolina Gora) and recognized that the same vibrational effective potential applies
far beyond pendula — forming the conceptual foundation for the **ponderomotive potential** in
plasma physics, Paul ion traps, optical lattices, and vibrational mechanics (also enshrined in
Landau & Lifshitz, *Mechanics*, §30).

Because Kapitza's 1951 paper is still in copyright, this entry hosts no translation or scan; it
provides mathematical notes and a complete Lean 4 formalization covering the exact Lagrangian
derivation (§1), slow/fast period averaging and effective potential (§2), complete bifurcation
and potential-well analysis, global nonlinear Lyapunov stability and energy-trapping basin in the
averaged Hamiltonian, and the exact Mathieu linearization link.

## Mathematical summary

### 1. Exact Lagrangian and Euler–Lagrange equation (§1)

Consider a planar pendulum of mass $m > 0$ and length $\ell > 0$ in uniform gravity $g > 0$,
whose pivot moves vertically as $y_p(t) = a \cos(\omega t)$ with $a \ge 0$ and $\omega > 0$.
Measuring the angle $\theta$ from the downward vertical ($\theta = 0$ downward, $\theta = \pi$
inverted upward), the bob's Cartesian coordinates are
$$x(t) = \ell \sin\theta(t), \qquad y(t) = a \cos(\omega t) - \ell \cos\theta(t),$$
with velocities $\dot{x} = \ell \cos\theta\,\dot\theta$ and
$\dot{y} = -a\omega\sin(\omega t) + \ell \sin\theta\,\dot\theta$. The exact Lagrangian
$L(t, \theta, \dot\theta) = \frac{1}{2}m(\dot{x}^2 + \dot{y}^2) - m g y$ simplifies via
$\cos^2\theta + \sin^2\theta = 1$ to
$$L(t, \theta, \dot\theta)
  = \frac{1}{2} m \ell^2 \dot\theta^2
    - m a \omega \ell \sin(\omega t)\sin\theta\,\dot\theta
    + \frac{1}{2} m a^2 \omega^2 \sin^2(\omega t)
    - m g a \cos(\omega t)
    + m g \ell \cos\theta.$$
Computing $\partial L/\partial\dot\theta = m \ell^2 \dot\theta - m a \omega \ell \sin(\omega t)\sin\theta$
and $\partial L/\partial\theta = -m a \omega \ell \sin(\omega t)\cos\theta\,\dot\theta - m g \ell \sin\theta$,
the cross-terms cancel identically in the Euler–Lagrange equation
$\frac{d}{dt}(\partial L/\partial\dot\theta) - \partial L/\partial\theta = 0$, leaving Kapitza's
exact driven pendulum ODE:
$$\ell \ddot\theta + \bigl(g - a \omega^2 \cos(\omega t)\bigr)\sin\theta = 0.$$

### 2. Slow/fast averaging and Kapitza's effective potential (§2)

When $\omega \gg \sqrt{g/\ell}$ and $a \ll \ell$, Kapitza decomposes $\theta(t) = \varphi(t) + \xi(t)$
into a slow drift $\varphi$ and a fast driven oscillation
$$\xi(\varphi, t) = -\frac{a}{\ell}\sin\varphi\cos(\omega t),$$
which satisfies $\partial_{tt}\xi = \frac{a\omega^2}{\ell}\sin\varphi\cos(\omega t)$, balancing
the leading fast driving torque $m a \omega^2 \ell \cos(\omega t)\sin\varphi$. Expanding the
instantaneous torque
$$\tau(t) = -m g \ell \sin(\varphi + \xi) + m a \omega^2 \ell \cos(\omega t)\sin(\varphi + \xi)$$
to first order in $\xi$ via $\sin(\varphi + \xi) \approx \sin\varphi + \xi\cos\varphi$ and
averaging over one drive period $T = 2\pi/\omega$ using the exact identities
$$\frac{1}{T}\int_0^T \cos(\omega t)\,dt = 0, \qquad
  \frac{1}{T}\int_0^T \cos^2(\omega t)\,dt = \frac{1}{2}$$
yields the exact averaged torque
$$\bar{\tau}(\varphi)
  = -m g \ell \sin\varphi - \frac{1}{2} m a^2 \omega^2 \sin\varphi \cos\varphi
  = -V_{\mathrm{eff}}'(\varphi),$$
derived from **Kapitza's effective potential**
$$V_{\mathrm{eff}}(\varphi) = -m g \ell \cos\varphi + \frac{1}{4} m a^2 \omega^2 \sin^2\varphi.$$

### 3. Stability threshold, pitchfork bifurcation, and potential well (§2)

Introducing the dimensionless Kapitza parameter $\kappa_K = \frac{a^2 \omega^2}{2 g \ell}$, the
first and second derivatives of $V_{\mathrm{eff}}$ are
$$V_{\mathrm{eff}}'(\varphi) = m \sin\varphi\left(g\ell + \frac{1}{2}a^2\omega^2\cos\varphi\right), \qquad
  V_{\mathrm{eff}}''(\varphi) = m g \ell \cos\varphi + \frac{1}{2} m a^2 \omega^2 (\cos^2\varphi - \sin^2\varphi).$$
This gives a complete global picture of the equilibria on $(-\pi, \pi]$:

- **Downward equilibrium ($\varphi = 0$):** Always strictly stable, with
  $V_{\mathrm{eff}}''(0) = m(g\ell + \frac{1}{2}a^2\omega^2) > 0$ and small-oscillation frequency
  $\Omega_0^2 = \frac{g}{\ell} + \frac{a^2\omega^2}{2\ell^2}$.
- **Inverted equilibrium ($\varphi = \pi$):** Has stiffness
  $V_{\mathrm{eff}}''(\pi) = m(\frac{1}{2}a^2\omega^2 - g\ell)$, so
  $$V_{\mathrm{eff}}''(\pi) > 0
    \;\Longleftrightarrow\; a^2 \omega^2 > 2 g \ell
    \;\Longleftrightarrow\; a \omega > \sqrt{2 g \ell}
    \;\Longleftrightarrow\; \kappa_K > 1,$$
  with stabilized small-oscillation frequency
  $\Omega_\pi^2 = \frac{a^2\omega^2}{2\ell^2} - \frac{g}{\ell} > 0$.
- **Subcritical pitchfork bifurcation at $\kappa_K = 1$:**
  - For $a^2\omega^2 \le 2 g \ell$ (including at the critical threshold $a^2\omega^2 = 2g\ell$), the
    exact factorization
    $$V_{\mathrm{eff}}(\varphi) - V_{\mathrm{eff}}(\pi)
      = \frac{1}{4} m (1 + \cos\varphi)\bigl(a^2\omega^2(1 - \cos\varphi) - 4g\ell\bigr)$$
    shows $V_{\mathrm{eff}}(\varphi) < V_{\mathrm{eff}}(\pi)$ for all $\varphi \in (-\pi, \pi)$:
    the inverted state is a strict global maximum.
  - For $a^2\omega^2 > 2 g \ell$, two symmetric **pitchfork saddle equilibria**
    $\pm\varphi_*$ with $\varphi_* = \arccos\!\bigl(-\frac{2g\ell}{a^2\omega^2}\bigr) \in (\frac{\pi}{2}, \pi)$
    and $V_{\mathrm{eff}}''(\pm\varphi_*) < 0$ bifurcate away from $\pi$. Completing the square in
    $\cos\varphi$ gives
    $$V_{\mathrm{eff}}(\varphi)
      = V_{\mathrm{eff}}(\varphi_*)
        - \frac{1}{4} m a^2 \omega^2 \left(\cos\varphi + \frac{2g\ell}{a^2\omega^2}\right)^2,$$
    proving that $\varphi = \pi$ is a strict minimum across the entire open inverted basin
    $(\varphi_*, 2\pi - \varphi_*) \subset (\frac{\pi}{2}, \frac{3\pi}{2})$ of exact well depth
    $$\Delta V = V_{\mathrm{eff}}(\varphi_*) - V_{\mathrm{eff}}(\pi)
      = \frac{m (a^2\omega^2 - 2 g \ell)^2}{4 a^2 \omega^2} > 0.$$

### 4. Nonlinear Lyapunov stability and energy-trapping basin

In the averaged Kapitza Hamiltonian $H(\varphi, \dot\varphi) = \frac{1}{2} m \ell^2 \dot\varphi^2 + V_{\mathrm{eff}}(\varphi)$,
total energy is exactly conserved along solutions of $m \ell^2 \ddot\varphi = -V_{\mathrm{eff}}'(\varphi)$.
Combining conservation of $H$ with the Intermediate Value Theorem yields two nonlinear stability
results whenever $a^2\omega^2 > 2g\ell$:

1. **Global energy-trapping basin:** Any trajectory starting in $(\varphi_*, 2\pi - \varphi_*)$
   with $H(\varphi(0), \dot\varphi(0)) < V_{\mathrm{eff}}(\varphi_*)$ can never cross the saddle
   barriers $\varphi_*$ or $2\pi - \varphi_*$, and therefore remains trapped inside
   $(\varphi_*, 2\pi - \varphi_*) \subset (\frac{\pi}{2}, \frac{3\pi}{2})$ for all $t \in \mathbb{R}$.
2. **Nonlinear $\varepsilon$–$\delta$ Lyapunov stability:** For every $\varepsilon > 0$, there exists
   $\delta > 0$ such that every solution with $|\varphi(0) - \pi| < \delta$ and
   $|\dot\varphi(0)| < \delta$ satisfies $|\varphi(t) - \pi| < \varepsilon$ and
   $|\dot\varphi(t)| < \varepsilon$ for all $t \in \mathbb{R}$.

### 5. Exact parametric resonance / Mathieu linearization link

Setting $\theta(t) = \pi + \delta(t)$ in the exact (unaveraged) driven ODE and using
$\sin(\pi + \delta) = -\sin\delta$ gives
$$\ddot\delta + \left(-\frac{g}{\ell} + \frac{a\omega^2}{\ell}\cos(\omega t)\right)\sin\delta = 0.$$
Linearizing at $\delta = 0$ yields the exact **Mathieu equation**
$$\ddot\delta + \left(-\frac{g}{\ell} + \frac{a\omega^2}{\ell}\cos(\omega t)\right)\delta = 0.$$
Under the canonical time rescaling $\tau = \omega t / 2$, $u(\tau) = \delta(2\tau/\omega)$
satisfies $u''(\tau) + (\alpha_M - 2 q_M \cos(2\tau))\,u(\tau) = 0$ with
$\alpha_M = -\frac{4g}{\ell\omega^2}$ and $q_M = -\frac{2a}{\ell}$, and Kapitza's stability
threshold is literally identical to the famous asymptotic lower stability boundary of the
Ince–Strutt Mathieu chart:
$$\alpha_M + \frac{q_M^2}{2} > 0 \qquad\Longleftrightarrow\qquad a^2\omega^2 > 2 g \ell.$$

## What the Lean file proves

| Paper | Lean declaration | Status |
|---|---|---|
| §1 — Exact driven-pendulum Lagrangian | `kapitzaLagrangian`, `bobX_hasDerivAt`, `bobY_hasDerivAt` | proved |
| §1 — Exact Euler–Lagrange ODE $\ell\ddot\theta + (g - a\omega^2\cos\omega t)\sin\theta = 0$ | `kapitza_euler_lagrange_eq` | proved |
| §2 — Fast oscillation $\xi$ solves driven equation | `fast_oscillation_solves_driven` | proved |
| §2 — Period averages of $\cos(\omega t)$ and $\cos^2(\omega t)$ | `avg_cos_zero`, `avg_cos_sq_half` | proved |
| §2 — Kapitza effective potential & derivatives | `kapitzaEffPot`, `kapitzaEffPot_deriv`, `kapitzaEffPot_secondDeriv` | proved |
| §2 — Period-averaged first-order torque $= -V_{\mathrm{eff}}'(\varphi)$ | `kapitza_averaged_torque` | proved |
| §2 — Classification of all equilibria on $(-\pi, \pi]$ | `kapitza_critical_points` | proved |
| §2 — Downward equilibrium always stable ($V_{\mathrm{eff}}''(0) > 0$) | `kapitza_downward_always_stable` | proved |
| §2 — Inverted stability threshold $V_{\mathrm{eff}}''(\pi) > 0 \iff a\omega > \sqrt{2g\ell}$ | `kapitza_inverted_stability_iff` | proved |
| §2 — Pitchfork equilibria $\pm\varphi_*$ are hyperbolic saddles | `kapitza_pitchfork_saddle` | proved |
| §2 — Exact inverted well depth $\Delta V = m(a^2\omega^2 - 2g\ell)^2/(4a^2\omega^2)$ | `kapitzaEffPot_well_depth` | proved |
| §2 — Strict well minimum on entire basin $(\varphi_*, 2\pi - \varphi_*)$ | `kapitza_inverted_strict_local_min`, `kapitza_inverted_strict_min_on_basin` | proved |
| §2 — Strict global maximum on $(-\pi, \pi)$ for $a^2\omega^2 \le 2g\ell$ | `kapitza_inverted_strict_local_max` | proved |
| §2 — Small-oscillation frequencies $\Omega_0^2$, $\Omega_\pi^2$ | `kapitza_small_oscillation_freq` | proved |
| §2 — Averaged Hamiltonian conservation | `kapitzaHam_conserved` | proved |
| §2 — Global energy-trapping basin in $(\varphi_*, 2\pi - \varphi_*)$ | `kapitza_inverted_trapping_basin` | proved |
| §2 — Nonlinear $\varepsilon$–$\delta$ Lyapunov stability of $(\pi, 0)$ | `kapitza_inverted_lyapunov_stable` | proved |
| §2 — Exact Mathieu linearization & canonical boundary match | `kapitza_mathieu_linearization`, `kapitza_mathieu_canonical_form`, `kapitza_mathieu_boundary_iff` | proved |

## How the formal statements match the paper

- **Genuine calculus throughout:** The Euler–Lagrange equation (`kapitza_euler_lagrange_eq`) is
  proved directly by differentiating `kapitzaLagrangian` via `HasDerivAt` and `deriv` rather than
  positing the ODE; similarly, the period averages (`avg_cos_zero`, `avg_cos_sq_half`,
  `kapitza_averaged_torque`) are proved as genuine Lebesgue interval integrals over $[0, 2\pi/\omega]$.
- **Global rather than infinitesimal potential-well analysis:** Completing the square in
  $\cos\varphi$ (`kapitzaEffPot_complete_square`) and factoring $V_{\mathrm{eff}}(\varphi) - V_{\mathrm{eff}}(\pi)$
  (`kapitzaEffPot_sub_pi`) avoid any Taylor-remainder approximation, yielding exact global
  inequalities across the full basin $(\varphi_*, 2\pi - \varphi_*)$ above threshold and across
  all of $(-\pi, \pi)$ at and below threshold (including the degenerate critical point
  $a^2\omega^2 = 2g\ell$).
- **What is not yet formalized:** Rigorous Bogoliubov–Mitropolsky averaging error bounds between
  exact unaveraged solutions and averaged trajectories for finite $\omega$, and Floquet
  monodromy-matrix analysis of the upper parametric instability boundary of the Mathieu equation
  (where $a/\ell$ is no longer small), are left for future formalization.
