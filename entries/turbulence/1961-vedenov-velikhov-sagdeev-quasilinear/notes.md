## Background

In 1961–1962, A. A. Vedenov, E. P. Velikhov, and R. Z. Sagdeev published a trio of foundational
papers—*Nuclear Fusion* **1** (2), 82–100 (1961); *Uspekhi Fizicheskikh Nauk* **73** (4),
701–766 (1961; *Sov. Phys. Uspekhi* **4**, 332–369); and their 1961 Salzburg IAEA Conference
paper *Nuclear Fusion* 1962 Suppl., Pt. 2, 465–475—introducing the **quasilinear theory** of
weakly turbulent collisionless plasmas (independently formulated by W. E. Drummond and D. Pines,
*Nuclear Fusion* 1962 Suppl., Pt. 3, 1049–1057).

Linear Vlasov–Poisson theory predicts exponential growth (or Landau damping) of electrostatic
Langmuir oscillations at rate $\gamma_k \propto f_0'(\omega_p / k)$, which cannot persist
indefinitely for a bump-on-tail electron beam where $f_0'(v) > 0$. Vedenov, Velikhov, and
Sagdeev closed the problem by computing the lowest-order nonlinear back-reaction of a broad
random-phase wave spectrum on the space-averaged electron distribution function $f(v, t)$: the
waves induce velocity-space diffusion of resonant electrons, flattening the positive slope
$\partial_v f > 0$ into a **quasilinear plateau** ($\partial_v f = 0$) where wave growth ceases
self-consistently.

Because the original papers are still in copyright, this entry hosts no translation or scan; it
provides mathematical notes and a complete Lean 4 formalization of the 1D electrostatic
quasilinear PDE system, its exact conservation laws and Lyapunov monotonicity, its pointwise
invariant, and the exact plateau relaxation and energy-partition theorems.

## Mathematical formulation

### 1. The 1D quasilinear system in phase-velocity coordinates

For one-dimensional Langmuir oscillations with frequency $\omega_k \approx \omega_p =
\sqrt{4\pi n_0 e^2 / m}$, wave-particle resonance selects phase velocity $v = \omega_p / k$
on a resonant velocity interval $[v_1, v_2] \subset (0, \infty)$ (so $k = \omega_p / v$ and
$|dk / dv| = \omega_p / v^2$). Let $\varepsilon_k(k, t) = |E_k(t)|^2 / (4\pi)$ be the total
Langmuir wave energy density per unit wavenumber $dk$, and pass to the **phase-velocity
spectral wave energy density**
$$W(v, t) := \varepsilon_k\!\left(\frac{\omega_p}{v}, t\right) \frac{\omega_p}{v^2} \ge 0.$$
In these coordinates, total wave energy is $\int_{v_1}^{v_2} W(v, t)\,dv$ and total wave
momentum is $\int_{v_1}^{v_2} \frac{k}{\omega_p} W(v, t)\,dv = \int_{v_1}^{v_2}
\frac{W(v, t)}{v}\,dv$.

Setting the CGS coupling constant $c_0 := \frac{\pi \omega_p}{n_0} > 0$, the standard CGS
quasilinear diffusion coefficient $D_{\mathrm{CGS}} = \frac{4\pi^2 e^2}{m^2 v} \varepsilon_k$
and Landau growth rate $\gamma_{\mathrm{CGS}} = \frac{\pi \omega_p^3}{2 n_0 k^2} \partial_v f$
take the compact forms (verified algebraically in `cgs_coupling_identities`):
$$D(v, t) = \frac{c_0}{m}\, v\, W(v, t), \qquad
  2\gamma(v, t) = c_0\, v^2\, \partial_v f(v, t).$$
The coupled Vedenov–Velikhov–Sagdeev quasilinear equations are
$$\partial_t f = \partial_v\!\bigl(D\,\partial_v f\bigr), \qquad
  \partial_t W = 2\gamma\,W.$$
Crucially, the single coupling relation between $D$ and $2\gamma$ implies the pointwise
**flux–rate identity** (`quasilinear_flux_energy_identity`, `quasilinear_flux_eq_wave_rate`):
$$m v\, J(v, t) = 2\gamma(v, t)\, W(v, t) = \partial_t W(v, t), \qquad
  J := D\,\partial_v f.$$

### 2. Pointwise invariant and exact integral conservation laws

Substituting $J = \frac{1}{m v}\partial_t W$ into $\partial_t f = \partial_v J$ and commuting
mixed partials yields the **Vedenov–Velikhov–Sagdeev pointwise quasilinear invariant**
(`quasilinear_pointwise_invariant`, `quasilinear_invariant_const_in_time`):
$$\partial_t\!\left(f(v, t) - \partial_v\!\left(\frac{W(v, t)}{m v}\right)\right) = 0.$$

On a resonant interval $[v_1, v_2] \subset (0, \infty)$ with zero boundary wave energy
$W(v_1, t) = W(v_2, t) = 0$ (which automatically enforces zero boundary particle flux
$J(v_1, t) = J(v_2, t) = 0$), integrating $\varphi(v)\,\partial_v J$ by parts for $\varphi(v)
= 1,\, m v,\, \frac{1}{2} m v^2$ proves three simultaneous exact conservation laws:

1. **Particle number:** $\displaystyle \frac{d}{dt}\int_{v_1}^{v_2} f(v, t)\,dv = 0$.
2. **Total momentum (particles + waves):**
   $$\frac{d}{dt}\left(\int_{v_1}^{v_2} m v\, f(v, t)\,dv +
     \int_{v_1}^{v_2} \frac{W(v, t)}{v}\,dv\right) = 0.$$
3. **Total energy (particles + waves):**
   $$\frac{d}{dt}\left(\int_{v_1}^{v_2} \frac{1}{2} m v^2\, f(v, t)\,dv +
     \int_{v_1}^{v_2} W(v, t)\,dv\right) = 0.$$

### 3. Quasilinear $H$-theorem, enstrophy decay, and plateau equilibria

The same integration-by-parts identity with $\varphi(v) = f(v, t)$ and
$\varphi(v) = -(1 + \ln f(v, t))$ establishes two irreversible Lyapunov laws whenever
$W(v, t) \ge 0$:

- **$L^2$ enstrophy decay** (`enstrophy_dissipation_identity`, `enstrophy_nonincreasing`):
  $$\frac{d}{dt}\int_{v_1}^{v_2} \frac{1}{2} f(v, t)^2\,dv
    = -\int_{v_1}^{v_2} D(v, t)\,(\partial_v f(v, t))^2\,dv \le 0,$$
  with equality if and only if $W(v, t)\,(\partial_v f(v, t))^2 = 0$ identically on
  $[v_1, v_2]$ (`enstrophy_stationary_iff_plateau`): relaxation ceases precisely when $f$ has
  flattened to a plateau ($\partial_v f = 0$) wherever wave energy is present ($W > 0$).
- **Boltzmann $H$-theorem** (`boltzmann_entropy_production_identity`,
  `boltzmann_entropy_nondecreasing`): for $f > 0$,
  $$\frac{d}{dt}\int_{v_1}^{v_2} (-f \ln f)\,dv
    = \int_{v_1}^{v_2} \frac{D(v, t)}{f(v, t)}\,(\partial_v f(v, t))^2\,dv \ge 0.$$
- Conversely, every constant velocity-space plateau on $(v_1, v_2)$ is an exact stationary
  state with $\partial_t f = 0$ and $\partial_t W = 0$ (`plateau_is_stationary`).

### 4. Exact plateau construction and energy partitions

Integrating the conserved invariant $f_\infty - \partial_v(W_\infty / (m v)) = f_0(v)$ from
$v_1$ to $v$ with infinitesimal initial wave energy ($W(v, 0) \to 0$) and boundary condition
$W_\infty(v_1) = W_\infty(v_2) = 0$ uniquely determines both the plateau height and the final
Langmuir wave spectrum:
$$f_\infty = \frac{1}{v_2 - v_1}\int_{v_1}^{v_2} f_0(u)\,du, \qquad
  W_\infty(v) = m v \int_{v_1}^{v} \bigl(f_\infty - f_0(u)\bigr)\,du.$$
This closed-form plateau state satisfies exact particle, momentum, and energy conservation
(`plateau_particle_number_conservation`, `plateau_momentum_conservation`,
`plateau_energy_conservation`), satisfies $W_\infty(v_1) = W_\infty(v_2) = 0$, and generates
strictly positive wave energy $W_\infty(v) > 0$ throughout $(v_1, v_2)$ for any continuous
strictly increasing bump-on-tail distribution $f_0$ (`plateau_wave_energy_pos_of_strictMono`).

Evaluating the plateau construction on the normalized power-law beam family
$f_n(v) = n_b \frac{n + 1}{v_b^{n+1}} v^n$ on $[0, v_b]$ yields the exact closed-form wave
spectrum and energy partition (`powerBeam_plateau_wave_energy`, `powerBeam_energy_fractions`):
$$W_\infty(n, v) = m n_b \frac{v^2}{v_b}\left(1 - \left(\frac{v}{v_b}\right)^n\right), \qquad
  \frac{E_{w,\infty}(n)}{E_0(n)} = \frac{2n}{3(n + 1)}, \qquad
  \frac{E_{p,\infty}}{E_0(n)} = \frac{n + 3}{3(n + 1)}.$$
Two celebrated regimes follow immediately:

1. **Linear ramp ($n = 1$, $f_0(v) = a v$ on $[0, v_2]$):**
   $W_\infty(v) = \frac{1}{2} m a v^2 (v_2 - v)$, with exactly **$1/3$** of the initial kinetic
   energy going into Langmuir waves and **$2/3$** remaining in the particles
   (`linearRamp_energy_partition`).
2. **Cold-beam limit ($n \to \infty$):**
   For every $v \in [0, v_b)$, $W_\infty(n, v) \to m n_b v^2 / v_b$ (the VVS $W_\infty \propto
   v^2 \iff \varepsilon_k \propto k^{-4}$ spectrum, `powerBeam_wave_spectrum_limit`), while
   **$2/3$** of the beam kinetic energy $E_{\mathrm{beam}} = \frac{1}{2} m n_b v_b^2$ is
   transferred into Langmuir waves and **$1/3$** remains in the flattened beam particles
   (`coldBeam_two_thirds_energy_limit`). Moreover, `narrowBeam_energy_partition_bounds` proves
   that this $2/3$–$1/3$ partition is **universal** (shape-independent): for *any* continuous
   nonnegative beam supported in $[v_b - \varepsilon, v_b]$,
   $$1 - \frac{v_b^2}{3(v_b - \varepsilon)^2} \le \frac{E_{w,\infty}}{E_0} \le \frac{2}{3}.$$

> **Physical note on the 2/3 wave energy:** For Langmuir waves, the total wave energy density
> $\varepsilon_k = |E_k|^2 / (4\pi)$ is equally partitioned between electrostatic field energy
> $|E_k|^2 / (8\pi)$ and coherent non-resonant oscillation ("sloshing") kinetic energy of the
> background plasma electrons. Thus the $2/3$ total wave energy fraction splits into $1/3$
> electrostatic field energy and $1/3$ background sloshing energy, leaving $1/3$ in the
> resonant beam particles.

## What the Lean file proves

| Paper / Physics Result | Lean | Status |
|---|---|---|
| CGS Langmuir-wave coupling constants (`D`, `2γ`, `m v D f' = 2 γ W`) | `cgs_coupling_identities` | proved |
| Pointwise energy-flux identity `m v J = 2 γ W` and `J = ∂_t W / (m v)` | `quasilinear_flux_energy_identity`, `quasilinear_flux_eq_wave_rate` | proved |
| Pointwise quasilinear invariant `∂_t (f - ∂_v (W / (m v))) = 0` | `quasilinear_pointwise_invariant`, `quasilinear_invariant_const_in_time` | proved |
| Exact conservation of particle number `∫ f dv` | `particle_number_conservation` | proved |
| Exact conservation of total momentum `∫ m v f dv + ∫ (W / v) dv` | `total_momentum_conservation` | proved |
| Exact conservation of total energy `∫ (1/2) m v² f dv + ∫ W dv` | `total_energy_conservation` | proved |
| `L²` enstrophy decay `-∫ D (∂_v f)² dv ≤ 0` | `enstrophy_dissipation_identity`, `enstrophy_nonincreasing` | proved |
| Enstrophy stationarity iff plateau (`W (∂_v f)² = 0`) | `enstrophy_stationary_iff_plateau` | proved |
| Boltzmann `H`-theorem `dS/dt = ∫ (D / f) (∂_v f)² dv ≥ 0` | `boltzmann_entropy_production_identity`, `boltzmann_entropy_nondecreasing` | proved |
| Every velocity-space plateau is an exact stationary state | `plateau_is_stationary` | proved |
| Plateau particle conservation, boundary vanishing, and invariant | `plateau_particle_number_conservation`, `plateau_wave_energy_boundary`, `plateau_invariant_identity` | proved |
| Exact momentum and energy conservation of the plateau state | `plateau_momentum_conservation`, `plateau_momentum_conservation_pos`, `plateau_energy_conservation` | proved |
| Strict positivity `W_∞(v) > 0` for bump-on-tail `f₀` | `plateau_wave_energy_pos_of_strictMono` | proved |
| Power-law beam spectrum & quadratic cold-beam spectral limit | `powerBeam_plateau_height`, `powerBeam_plateau_wave_energy`, `powerBeam_wave_spectrum_limit` | proved |
| Linear ramp (`n = 1`): exact `1/3` wave, `2/3` particle energy | `linearRamp_energy_partition` | proved |
| Cold-beam limit (`n → ∞`): exact `2/3` wave, `1/3` particle energy | `powerBeam_energy_fractions`, `coldBeam_two_thirds_energy_limit` | proved |
| Shape-independent narrow-beam energy partition bounds (`→ 2/3`) | `narrowBeam_energy_partition_bounds` | proved |

## How the formal statements match the papers

- **Explicit regularity hypotheses:** The derivation of the quasilinear PDE system from the
  Vlasov–Poisson equations (via the random-phase approximation and separation of slow/fast
  timescales) is taken as the starting PDE (`QuasilinearPDE`), with explicit $C^1$/regularity
  hypotheses bundled in `QuasilinearRegularAt`. Every conservation law, $H$-theorem identity,
  invariant deduction, plateau construction, and energy-partition theorem is then proved
  rigorously from scratch using Mathlib's parametric interval integrals and Fundamental Theorem
  of Calculus, with zero `sorry` and only standard axioms.
- **Wave momentum vs. energy coordinates:** Because $W_\infty(v) = v\,P_\infty(v)$ with
  $P_\infty(v) = m\int_{v_1}^v (f_\infty - f_0(u))\,du$, separating `plateauWaveMomentum` and
  `plateauWaveEnergy` allows the plateau momentum and energy conservation theorems to hold on
  any interval $[v_1, v_2]$ including $v_1 = 0$ (needed for the ramp and beam limits on
  $[0, v_b]$), while `plateau_momentum_conservation_pos` recovers the explicit $W_\infty(v)/v$
  form whenever $v_1 > 0$.
- **To check:** Exact equation numbering across the three original 1961–1962 prints (*Nuclear
  Fusion* **1** (2), 82–100; *UFN* **73** (4), 701–766; *Nuclear Fusion* 1962 Suppl., Pt. 2,
  465–475) can be cross-referenced directly against scans of the Russian originals.
