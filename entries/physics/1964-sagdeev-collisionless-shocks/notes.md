## Background

In 1964, Roald Zinnurovich Sagdeev published his landmark monograph-length review
«Коллективные процессы и ударные волны в разреженной плазме» (*Voprosy teorii plazmy*,
vol. 4, pp. 20–80, ed. M. A. Leontovich; translated into English in *Reviews of Plasma Physics*,
Vol. 4, pp. 23–91, 1966). Building on his 1958 theory of perpendicular cold magnetosonic
solitons ($M_A < 2$), Sagdeev formulated the general theory of **collisionless shock waves**
in rarefied plasmas, where dispersive nonlinear steepening is balanced not by binary collisions
but by collective plasma waves, microinstabilities, and anomalous dissipation.

The analytical centerpiece of the review is the **Sagdeev pseudopotential method** (mechanical
particle-in-a-well analogy) applied to nonlinear **ion-acoustic waves** in a two-component
plasma with hot isothermal (Boltzmann) electrons ($T_e \gg T_i$) and cold fluid ions. This
method simultaneously produces the exact finite-amplitude existence window $1 < M < M_*$
(with $M_* \approx 1.5852$), the small-amplitude Korteweg–de Vries ($\operatorname{sech}^2$)
limit, the wave-breaking / ion-reflection threshold at $M = M_*$, and the oscillatory
collisionless shock profile when weak collective dissipation is present.

Because the original paper is still in copyright, this entry hosts no translation or scan;
it provides mathematical notes and a complete Lean 4 formalization of these results without
`sorry`.

## Mathematical summary

### 1. Steady ion-acoustic equations and the Sagdeev pseudopotential

Consider a one-dimensional steady wave propagating at speed $u > 0$ into a uniform unmagnetized
plasma of density $n_0$ and electron temperature $T_e \gg T_i$. Passing to the wave frame and
introducing dimensionless variables
$$\varphi = \frac{e \Phi}{T_e}, \qquad \xi = \frac{x}{\lambda_D}, \qquad M = \frac{u}{c_s},$$
where $\lambda_D = (T_e / 4\pi n_0 e^2)^{1/2}$ is the electron Debye length and
$c_s = (T_e / m_i)^{1/2}$ is the ion-acoustic speed, the plasma equations read:

- **Boltzmann electrons:** $n_e(\varphi) = e^\varphi$.
- **Cold fluid ions:** continuity $n_i v_i = M$ and energy conservation
  $\frac{1}{2} v_i^2 + \varphi = \frac{1}{2} M^2$, which yield
  $$v_i(\varphi) = \sqrt{M^2 - 2\varphi}, \qquad
    n_i(\varphi) = \left(1 - \frac{2\varphi}{M^2}\right)^{-1/2}
    \qquad \left(\varphi < \frac{M^2}{2}\right).$$
- **Poisson's equation:**
  $$\frac{d^2 \varphi}{d\xi^2} = n_e(\varphi) - n_i(\varphi)
    = e^\varphi - \left(1 - \frac{2\varphi}{M^2}\right)^{-1/2}.$$

Introducing the **Sagdeev pseudopotential**
$$V_M(\varphi) = 1 - e^\varphi + M^2 \left(1 - \sqrt{1 - \frac{2\varphi}{M^2}}\right),$$
we have $V_M(0) = 0$ and $V_M'(\varphi) = n_i(\varphi) - n_e(\varphi)$ on $\varphi < M^2/2$,
so Poisson's equation is Newton's equation of motion $\varphi'' = -V_M'(\varphi)$ for a unit-mass
pseudoparticle of coordinate $\varphi$ and "time" $\xi$. Integrating once with upstream boundary
conditions $\varphi(\xi) \to 0$ and $\varphi'(\xi) \to 0$ as $\xi \to -\infty$ gives the exact
**energy first integral**:
$$\frac{1}{2} \left(\frac{d\varphi}{d\xi}\right)^2 + V_M(\varphi) = 0.$$

### 2. Supersonic lower bound ($M > 1$), rarefactive exclusion, and well geometry

Differentiating twice at the undisturbed state gives
$$V_M''(\varphi) = \frac{1}{M^2}\left(1 - \frac{2\varphi}{M^2}\right)^{-3/2} - e^\varphi,
  \qquad V_M''(0) = \frac{1}{M^2} - 1 = -\frac{M^2 - 1}{M^2},$$
so $V_M''(0) < 0 \iff M > 1$. Globally, passing to the positive ion-speed variable
$s = \sqrt{1 - 2\varphi / M^2}$ transforms the sign of $V_M'(\varphi) = n_i - n_e$ into the sign
of the elementary function
$$h_M(s) = -\ln s - \frac{M^2}{2}(1 - s^2), \qquad h_M'(s) = \frac{M^2 s^2 - 1}{s}.$$
Three exact global structural facts follow immediately:

1. **Subsonic and sonic exclusion ($0 < M \le 1$):** For $s \in (0, 1)$, $h_M'(s) < 0$ and
   $h_M(1) = 0$, so $V_M'(\varphi) > 0$ on $(0, M^2/2)$ and $V_M(\varphi) > 0$ throughout
   $(0, M^2/2]$. No compressive solitary wave can exist at subsonic or sonic speed.
2. **Rarefactive exclusion ($\varphi < 0$, $M \ge 1$):** For $s > 1$, $h_M'(s) > 0$, so
   $V_M'(\varphi) > 0$ on $(-\infty, 0)$ and hence $V_M(\varphi) < 0$ for all $\varphi < 0$.
   No negative turning point exists, ruling out rarefactive solitons.
3. **Supersonic potential well ($M > 1$):** $h_M$ decreases on $(0, 1/M]$, increases on
   $[1/M, 1]$, satisfies $h_M(1/M) < 0 = h_M(1)$, and is positive at $s_1 = e^{-M^2} < 1/M$.
   Hence there is a unique equilibrium $\varphi_0 \in (0, M^2/2)$ where
   $n_i(\varphi_0) = n_e(\varphi_0) = e^{\varphi_0} > 1$; $V_M$ is strictly decreasing on
   $[0, \varphi_0]$ (to a negative minimum $V_M(\varphi_0) < 0$) and strictly increasing on
   $[\varphi_0, M^2/2]$.

### 3. Exact critical Mach number $M_* \approx 1.5852$ and existence window

A compressive solitary wave can turn around before the ion-reflection barrier $\varphi = M^2/2$
if and only if $V_M(M^2/2) > 0$, where
$$V_M\!\left(\frac{M^2}{2}\right) = 1 + M^2 - e^{M^2/2}.$$
Setting $x = M^2/2$, the function $f(x) = 1 + 2x - e^x$ increases on $(-\infty, \ln 2]$ from
$f(0) = 0$ and strictly decreases on $[\ln 2, \infty)$, crossing zero at a unique $x_* > \ln 2$.
Thus there is a **unique critical Mach number $M_* > 1$** solving
$$e^{M_*^2 / 2} = 1 + M_*^2, \qquad 1.585 < M_* < 1.586 \quad (M_* \approx 1.5852).$$

- **Existence window ($1 < M < M_*$):** $V_M(M^2/2) > 0$, so there is a **unique** interior
  turning point $\varphi_{\max} \in (0, M^2/2)$ with $V_M(\varphi_{\max}) = 0$, $V_M < 0$ on
  $(0, \varphi_{\max})$, $V_M'(\varphi_{\max}) > 0$, and positive crest ion velocity
  $v_i(\varphi_{\max}) > 0$.
- **Critical threshold ($M = M_*$):** $V_{M_*}(M_*^2/2) = 0$ and $v_i(M_*^2/2) = 0$, marking
  exact ion reflection at the wave crest.
- **Supercritical wave breaking ($M > M_*$):** $V_M(\varphi) < 0$ throughout $(0, M^2/2]$, so
  no laminar solitary wave exists; ions are reflected and the wave breaks.

### 4. Small-amplitude KdV limit

Computing the third derivative $V_M'''(0) = (3 - M^4) / M^4$ yields $V_1'''(0) = 2$ at the sonic
threshold, so for small supersonic excess $\delta = M - 1 > 0$ the cubic Taylor expansion of
$V_M(\varphi)$ reduces to the KdV pseudopotential
$$V_{\mathrm{KdV},\delta}(\varphi) = -\delta \varphi^2 + \frac{1}{3} \varphi^3.$$
Its exact solitary-wave solution is
$$\varphi_{\mathrm{KdV}}(\xi) = 3\delta \operatorname{sech}^2\!\left(\sqrt{\frac{\delta}{2}}\,\xi\right),$$
which satisfies both $\frac{1}{2}(\varphi_{\mathrm{KdV}}')^2 + V_{\mathrm{KdV},\delta}(\varphi_{\mathrm{KdV}}) = 0$
and $\varphi_{\mathrm{KdV}}'' = 2\delta \varphi_{\mathrm{KdV}} - \varphi_{\mathrm{KdV}}^2$,
with peak amplitude $\varphi_{\max} = 3\delta = 3(M - 1)$ and characteristic width
$\Delta = \sqrt{2/\delta} \propto \delta^{-1/2}$.

### 5. Oscillatory collisionless shock via weak dissipation

When weak collective dissipation (viscosity or anomalous resistivity, parameterized by $\nu > 0$)
is included, the steady profile satisfies the damped mechanical equation
$$\varphi'' + \nu \varphi' = -V_M'(\varphi) = n_e(\varphi) - n_i(\varphi).$$
The pseudopotential energy $E(\xi) = \frac{1}{2}(\varphi'(\xi))^2 + V_M(\varphi(\xi))$ obeys
$$\frac{dE}{d\xi} = -\nu (\varphi'(\xi))^2 \le 0.$$
Consequently, a pseudoparticle released from the upstream equilibrium ($\varphi, \varphi' \to 0$,
$E \to 0$ as $\xi \to -\infty$) with any nontrivial motion ($\varphi'(\xi_0) \ne 0$) loses
mechanical energy strictly ($E(\xi) < 0$ for all $\xi > \xi_0$), can never climb back to the
upstream state $\varphi = 0$, and once inside $(0, \varphi_{\max})$ remains permanently trapped
in the compressive well $(0, \varphi_{\max})$ oscillating around the downstream compressed
equilibrium $\varphi_0 > 0$ where $n_e(\varphi_0) = n_i(\varphi_0) > 1$. This is Sagdeev's
celebrated mechanism for **oscillatory laminar collisionless shock waves**.

## What the Lean file proves

| Result in Sagdeev (1964) | Lean declaration | Status |
|---|---|---|
| Cold-ion continuity $n_i v_i = M$, energy $\frac{1}{2}v_i^2 + \varphi = \frac{1}{2}M^2$, and $n_i = (1 - 2\varphi/M^2)^{-1/2}$ | `ion_continuity_and_energy` | proved |
| Pseudopotential derivative $V_M'(\varphi) = n_i(\varphi) - n_e(\varphi)$ | `hasDerivAt_sagdeevPotential` | proved |
| Exact energy first integral $\frac{1}{2}(\varphi')^2 + V_M(\varphi) = 0$ | `sagdeev_energy_first_integral` | proved |
| $V_M''(0) = -(M^2 - 1)/M^2 < 0 \iff M > 1$ | `sagdeevPotential_secondDeriv_zero`, `supersonic_necessity_local` | proved |
| Subsonic/sonic exclusion ($0 < M \le 1 \implies V_M > 0$ on $(0, M^2/2]$) | `no_subsonic_compressive_soliton` | proved |
| Rarefactive exclusion ($M \ge 1 \implies V_M < 0$ on $(-\infty, 0)$) | `no_rarefactive_soliton` | proved |
| Supersonic potential-well geometry (unique minimum $\varphi_0$ with $n_i(\varphi_0) = n_e(\varphi_0) > 1$) | `supersonic_well_structure` | proved |
| Unique critical Mach number $M_* > 1$ solving $e^{M_*^2/2} = 1 + M_*^2$ | `existsUnique_criticalMach`, `criticalMach_spec` | proved |
| Certified bounds $1.585 < M_* < 1.586$ | `criticalMach_bounds` | proved |
| Exact soliton existence window ($1 < M < M_*$) | `ion_acoustic_soliton_window_iff` | proved |
| Unique smooth turning point $\varphi_{\max} \in (0, M^2/2)$ with $V_M'(\varphi_{\max}) > 0$ and $v_i(\varphi_{\max}) > 0$ | `soliton_turning_point_unique` | proved |
| Supercritical wave breaking ($M > M_* \implies V_M < 0$ on $(0, M^2/2]$) | `supercritical_no_soliton` | proved |
| Exact ion-reflection threshold at $M = M_*$ ($V_{M_*}(M_*^2/2) = 0$, $v_i = 0$) | `critical_mach_reflection_threshold` | proved |
| Third derivative $V_M'''(0) = (3 - M^4)/M^4$ (giving cubic term $\frac{1}{3}\varphi^3$ at $M = 1$) | `hasDerivAt_sagdeevPotential_secondDeriv`, `sagdeevPotential_thirdDeriv_zero` | proved |
| Explicit KdV $\operatorname{sech}^2$ soliton verifies energy integral, ODE, and peak $3\delta$ | `kdvSoliton_energy_integral`, `kdvSoliton_ode`, `kdvSoliton_peak_and_bounds` | proved |
| Dissipative energy decay $E'(\xi) = -\nu (\varphi'(\xi))^2 \le 0$ and monotonicity | `dissipative_energy_hasDerivAt`, `dissipative_energy_antitone` | proved |
| Permanent shock trapping inside $(0, \varphi_{\max})$ around the downstream compressed state | `dissipative_shock_trapping` | proved |

## How the formal statements match the paper

- **Numerical certification of $M_*$:** Sagdeev (1964) reports the critical Mach number as
  $M_* \approx 1.6$ (more precisely $1.5852\ldots$). In Lean, `criticalMach_bounds` proves the
  rigorous interval $1.585 < M_* < 1.586$ from Mathlib's Taylor bounds on `Real.exp`
  (`Real.exp_bound` at $x_1/2 = 1.585^2/4 \le 1$ and `Real.sum_le_exp_of_nonneg` at
  $x_2 = 1.586^2/2$), without any external numeric oracle.
- **Global sign analysis via $s = \sqrt{1 - 2\varphi/M^2}$:** Rather than relying on a local
  expansion or graphical inspection of $V_M(\varphi)$, the Lean proof works in the variable
  $s = \sqrt{1 - 2\varphi/M^2}$ via $h_M(s) = -\ln s - \frac{M^2}{2}(1 - s^2)$, establishing
  global monotonicity on $[0, \varphi_0]$ and $[\varphi_0, M^2/2]$, global subsonic exclusion,
  and global rarefactive exclusion in a unified elementary way.
- **Shock trapping:** Sagdeev's damped-oscillator analogy is formalized directly from the
  dissipative ODE $\varphi'' + \nu \varphi' = n_e(\varphi) - n_i(\varphi)$: monotonic energy
  dissipation plus non-constancy forces $E(\xi) < 0$ downstream, and the Intermediate Value
  Theorem then guarantees that any trajectory entering $(0, \varphi_{\max})$ can cross neither
  $\varphi = 0$ nor $\varphi = \varphi_{\max}$ for all later $\xi$.
- **Relation to Sagdeev (1958):** Sagdeev's earlier 1958 paper treated cold perpendicular
  magnetosonic solitons with Alfvén Mach number bound $M_A < 2$; the present 1964 review
  generalizes the pseudopotential method to ion-acoustic waves ($M_* \approx 1.5852$) and
  dissipative collisionless shocks.

## To check

- Exact section and equation numbers in the original 1964 Russian edition (*Voprosy teorii
  plazmy*, vol. 4, pp. 20–80) vs. the 1966 English edition (*Reviews of Plasma Physics*, Vol. 4,
  pp. 23–91) for the ion-acoustic Sagdeev potential, the critical Mach number equation
  $e^{M_*^2/2} = 1 + M_*^2$, and the damped-oscillator shock section.
