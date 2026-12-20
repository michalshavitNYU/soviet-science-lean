## Background

In 1958, R. Z. Sagdeev published «О нелинейных движениях разреженной плазмы в магнитном поле»
in Volume 4 of the landmark Soviet compilation *Физика плазмы и проблема управляемых
термоядерных реакций* (edited by M. A. Leontovich; translated into English by Pergamon Press
as *Plasma Physics and the Problem of Controlled Thermonuclear Reactions*, Vol. 4, 1960).
Together with the simultaneous independent work of J. H. Adlam and J. E. Allen (1958), this
paper launched the modern theory of **nonlinear collisionless plasma waves**, **magnetosonic
solitons**, and **collisionless shock waves** (developed further in Sagdeev's famous 1964
*Reviews of Plasma Physics* Vol. 4 monograph).

Sagdeev's key conceptual innovation was reducing the nonlinear two-fluid Maxwell system for
a stationary wave to the motion of a classical particle in an effective potential well—now
universally called the **Sagdeev pseudopotential** $\Phi_{M_A}(h)$—and showing that smooth
single-fluid solitary waves break at the exact critical Alfvén–Mach number $M_A = 2$, where
the charge-separation electrostatic potential hill equals the upstream ion kinetic energy and
ions stagnate and reflect.

Because the original paper is still in copyright, this entry hosts no translation or scan; it
provides mathematical notes and a complete Lean 4 formalization of the exact algebraic,
calculus, dynamical-systems, and closed-form soliton deductions.

## What the paper does

### 1. Steady-state cold quasineutral two-fluid reduction

Consider a one-dimensional stationary wave propagating along $x$ at constant speed $u > 0$,
perpendicular to a uniform upstream magnetic field $\mathbf{H}_0 = (0, 0, H_0)$, in a cold,
collisionless, quasineutral plasma ($n_e = n_i = n$, $T_e = T_i = 0$, $m_e \ll M_i$). Working
in the wave frame $\xi = (x - u t) / \delta_e$ normalized to the electron inertial skin depth
$\delta_e = c / \omega_{pe} = \sqrt{m_e c^2 / (4\pi n_0 e^2)}$, introduce the Alfvén–Mach
number $M_A = u / v_A$ (where $v_A = H_0 / \sqrt{4\pi n_0 M_i}$) and dimensionless fields:
$$h = \frac{H}{H_0}, \qquad w = \frac{v_x}{u}, \qquad \nu = \frac{n}{n_0}, \qquad
  \tilde{\varphi} = \frac{e\varphi}{\frac{1}{2} M_i u^2}.$$
Steady continuity ($\nu w = 1$), total longitudinal momentum conservation
($M_A^2(w - 1) + \frac{1}{2}(h^2 - 1) = 0$), and ion energy conservation
($\frac{1}{2} M_i v_x^2 + e\varphi = \frac{1}{2} M_i u^2$) determine $w$, $\nu$, and
$\tilde{\varphi}$ algebraically in terms of $h$:
$$w(h) = 1 - \frac{h^2 - 1}{2 M_A^2}, \qquad
  \nu(h) = \frac{1}{w(h)}, \qquad
  \tilde{\varphi}(h) = 1 - w(h)^2.$$
Positive ion velocity $w(h) > 0$ requires $h^2 < 1 + 2 M_A^2$, i.e.
$h < h_{\text{break}} := \sqrt{1 + 2 M_A^2}$ for $h \ge 0$; at $h = h_{\text{break}}$, $w = 0$,
$\nu \to \infty$, and $\tilde{\varphi} = 1$ ($e\varphi = \frac{1}{2} M_i u^2$).

### 2. Nonlinear wave ODE and Sagdeev pseudopotential

Eliminating the transverse electron velocity $v_{ey}$ between Ampère's law
$dH/d\xi = (4\pi n e / c) v_{ey}$ and the transverse electron momentum equation
$m_e v_x \, dv_{ey}/d\xi = (e/c)(v_x H - u H_0)$ yields the exact dimensionless second-order
nonlinear ODE
$$\frac{d}{d\xi}\!\left(w(h)\frac{dh}{d\xi}\right) = h - \frac{1}{w(h)}.$$
Multiplying by $w(h) h'$ gives an exact derivative,
$$\frac{d}{d\xi}\!\left[\frac{1}{2}\left(w(h)\frac{dh}{d\xi}\right)^2 + \Phi_{M_A}(h)\right] = 0,$$
where the **Sagdeev pseudopotential** is
$$\Phi_{M_A}(h) = \frac{(h^2 - 1)^2}{8 M_A^2} - \frac{(h - 1)^2}{2}
  = \frac{(h - 1)^2}{2}\!\left(\frac{(h + 1)^2}{4 M_A^2} - 1\right),$$
satisfying $\Phi'_{M_A}(h) = 1 - h\,w(h)$ and $\Phi''_{M_A}(1) = -(M_A^2 - 1)/M_A^2$.
For solitary waves ($h \to 1$, $h' \to 0$ as $\xi \to \pm\infty$), the integration constant
vanishes, giving the exact energy first integral
$$\frac{1}{2}\left(w(h)\frac{dh}{d\xi}\right)^2 + \Phi_{M_A}(h) = 0.$$

### 3. Soliton amplitude and the critical Alfvén–Mach number $M_A = 2$

The factored form of $\Phi_{M_A}$ immediately determines the existence, amplitude, and
wave-breaking threshold of compressive solitary waves ($h > 1$):

1. **Alfvén-supersonic necessity ($M_A > 1$):** For $0 < M_A \le 1$, $\Phi_{M_A}(h) > 0$ for
   all $h > 1$, so no compressive zero-energy wave exists. For $M_A > 1$, $\Phi''_{M_A}(1) < 0$
   and $\Phi_{M_A}(h) < 0$ precisely on the open well $1 < h < h_{\max}$, with exact crest
   magnetic field
   $$h_{\max} = 2 M_A - 1$$
   and strictly restoring slope $\Phi'_{M_A}(h_{\max}) = 2(M_A - 1)^2 / M_A > 0$.
2. **Exact crest velocity and electrostatic potential:** At $h = h_{\max} = 2 M_A - 1$,
   $$w(h_{\max}) = \frac{2 - M_A}{M_A}, \qquad
     \tilde{\varphi}(h_{\max}) = \frac{4(M_A - 1)}{M_A^2}.$$
3. **Critical Alfvén–Mach number $M_A = 2$:** Smooth single-fluid flow ($w > 0$ throughout the
   pulse) holds if and only if $M_A < 2$. At $M_A = 2$:
   $$h_{\max} = h_{\text{break}} = 3 \quad (H_{\max} = 3 H_0), \qquad
     w(3) = 0, \qquad
     \tilde{\varphi}(3) = 1 \quad \left(e\varphi_{\max} = \frac{1}{2} M_i u^2\right).$$
   For $M_A > 2$, wave breaking occurs at $h_{\text{break}} = \sqrt{1 + 2 M_A^2} < 2 M_A - 1$
   strictly before the turning point, where $\Phi_{M_A}(h_{\text{break}}) < 0$ forces
   $|h'| \to \infty$ (ion reflection and multi-stream overturning).

### 4. Exact arbitrary-amplitude closed-form soliton (Lagrangian & Eulerian)

In the fluid-velocity-weighted (Lagrangian) coordinate $\tau$ defined by $d\xi/d\tau = w(h(\tau))$,
the first integral becomes $\frac{1}{2}(dh/d\tau)^2 + \Phi_{M_A}(h) = 0$ and the second-order
ODE becomes $d^2 h/d\tau^2 = h\,w(h) - 1 = -\Phi'_{M_A}(h)$. With inverse width
$\kappa = \sqrt{M_A^2 - 1} / M_A$, this admits the exact arbitrary-amplitude closed-form
parametric solution:
$$h(\tau) = 1 + \frac{2(M_A^2 - 1)}{M_A \cosh(\kappa\tau) + 1}, \qquad
  \xi(\tau) = \tau - \frac{2\sqrt{M_A^2 - 1}\,\sinh(\kappa\tau)}{M_A \cosh(\kappa\tau) + 1}.$$
For every $1 < M_A < 2$, $\xi'(\tau) = w(h(\tau)) \ge (2 - M_A)/M_A > 0$, so $\xi : \mathbb{R} \to \mathbb{R}$
is a smooth strictly increasing bijection and $H(\xi) := h(\xi^{-1}(\xi))$ is a global smooth
even Eulerian solitary wave on $\mathbb{R}$ with $H(0) = 2 M_A - 1$. At $M_A = 2$, $\xi'(0) = 0$
(cusp formation), and for $M_A > 2$, $\xi'(0) = (2 - M_A)/M_A < 0$ (profile overturning).

### 5. Small-amplitude KdV limit

Expanding $h = 1 + \delta$ gives the exact quartic identity
$$\Phi_{M_A}(1 + \delta) = -\frac{M_A^2 - 1}{2 M_A^2}\,\delta^2
  + \frac{1}{2 M_A^2}\,\delta^3 + \frac{1}{8 M_A^2}\,\delta^4.$$
For small supercriticality $M_A - 1 \ll 1$, dropping the $O(\delta^4)$ term yields the
Korteweg–de Vries stationary soliton equation, solved explicitly by
$$\delta(\xi) = (M_A^2 - 1)\operatorname{sech}^2\!\left(\frac{\sqrt{M_A^2 - 1}}{2 M_A}\,\xi\right),$$
whose peak $\delta(0) = M_A^2 - 1$ matches the exact peak $h_{\max} - 1 = 2(M_A - 1)$ with
ratio $2 / (M_A + 1) \to 1$ as $M_A \to 1^+$, and whose width scales as
$\Delta \sim \delta_e / \sqrt{M_A^2 - 1} \propto (h_{\max} - 1)^{-1/2}$.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| Momentum conservation $M_A^2(w - 1) + \frac{1}{2}(h^2 - 1) = 0 \iff w = 1 - \frac{h^2 - 1}{2 M_A^2}$ | `momentum_conservation_iff` | proved |
| Continuity $\nu w = 1$ and ion energy $\tilde{\varphi} = 1 - w^2$ | `continuity_eq`, `electrostaticPotential_from_ion_energy` | proved |
| Velocity positivity $w(h) > 0 \iff h^2 < 1 + 2 M_A^2$ & stagnation at $h_{\text{break}}$ | `fluidVelocity_pos_iff`, `fluidVelocity_at_breakingField` | proved |
| Factored Sagdeev potential $\Phi_{M_A}(h)$, $\Phi'_{M_A}(h) = 1 - h w(h)$, $\Phi''_{M_A}(1) < 0 \iff M_A > 1$ | `sagdeevPotential_factored`, `hasDerivAt_sagdeevPotential`, `sagdeevPotential_second_deriv_at_one_neg_iff` | proved |
| Exact energy first integral $\frac{1}{2}(w h')^2 + \Phi_{M_A}(h) = 0$ from the wave ODE | `sagdeev_energy_hasDerivAt_zero`, `sagdeev_first_integral` | proved |
| Sub-Alfvénic non-existence ($M_A \le 1$) and potential well $1 < h < 2 M_A - 1$ | `no_compressive_soliton_of_subAlfvenic`, `sagdeevPotential_neg_iff_of_gt_one`, `soliton_amplitude_bound` | proved |
| Crest values $w = \frac{2 - M_A}{M_A}$, $\tilde{\varphi} = \frac{4(M_A - 1)}{M_A^2}$, and critical Mach number $M_A = 2$ | `crest_values_at_maxField`, `fluidVelocity_at_maxField_pos_iff`, `critical_mach_two_breaking` | proved |
| Supercritical breaking $h_{\text{break}} \le 2 M_A - 1$ (strict for $M_A > 2$) | `supercritical_wave_breaking`, `strictly_supercritical_wave_breaking` | proved |
| Exact closed-form Lagrangian soliton $h(\tau)$, $\xi(\tau)$ & ODEs | `exactSolitonField_energy_eq`, `exactSolitonField_second_ode`, `exactSolitonCoord_hasDerivAt`, `exactSolitonCoord_deriv_at_zero` | proved |
| Global smooth Eulerian soliton existence on $\mathbb{R}$ for $1 < M_A < 2$ | `exists_eulerian_soliton` | proved |
| Exact quartic expansion around $h = 1$ and explicit KdV $\operatorname{sech}^2$ soliton | `sagdeevPotential_shift_one`, `kdvSoliton_energy_eq`, `kdvSoliton_second_ode`, `small_amplitude_width_scaling` | proved |

## How the formal statements match the paper

- **Explicit physical reduction:** The formalization starts from the steady-state cold
  quasineutral two-fluid conservation laws and dimensionless nonlinear magnetosonic ODE
  (neglecting displacement current $v_A \ll c$ and electron mass $m_e \ll M_i$ in longitudinal
  momentum), matching Sagdeev's (1958) physical regime directly.
- **Global Eulerian existence via the exact parametric map:** Rather than stopping at the
  implicit quadrature for $\xi(h)$, `exists_eulerian_soliton` inverts the explicit closed-form
  map $\xi(\tau) = \tau - 2\sqrt{M_A^2 - 1}\sinh(\kappa\tau)/(M_A\cosh(\kappa\tau) + 1)$ via
  strict monotonicity and the Intermediate Value Theorem for $1 < M_A < 2$, producing a global
  smooth Eulerian solution $H(\xi)$ of the original ODE on all of $\mathbb{R}$.
- **Mathlib libraries used:** All proofs are self-contained over Mathlib's real calculus,
  hyperbolic functions (`Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp`), inverse
  function differentiation (`Mathlib.Analysis.Calculus.Deriv.Inverse`), and Intermediate Value
  Theorem (`Mathlib.Topology.Order.IntermediateValue`).

## To check

- Exact Russian title wording on p. 384 of the 1958 Vol. 4 print: some bibliographies include
  the leading preposition «О нелинейных движениях разреженной плазмы в магнитном поле», while
  others omit it («Нелинейные движения разреженной плазмы в магнитном поле»).
- Exact publication year of the Pergamon Press Vol. 4 English translation (cited variously as
  1960 or 1961 depending on printing/copyright page) and exact equation numbering in the 1958
  Russian print (pp. 384–390).
