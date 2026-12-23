module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue

/-!
# P. L. Kapitza (1951), *Dynamic stability of a pendulum with an oscillating point of suspension*

Original title: *Динамическая устойчивость маятника при колеблющейся точке подвеса*
(*Dinamicheskaya ustoichivost' mayatnika pri koleblyushcheisya tochke podvesa*),
*Zhurnal Eksperimental'noi i Teoreticheskoi Fiziki (ZhETF)* **21** (1951), no. 5, 588–597
(companion exposition: *Uspekhi Fizicheskikh Nauk* **44** (1951), no. 1, 7–20).

Entry: `entries/mechanics/1951-kapitza-inverted-pendulum/`.

**Overview.** In 1951, Pyotr Leonidovich Kapitza analyzed a rigid planar pendulum of mass $m$ and
length $\ell$ whose pivot oscillates vertically with small amplitude $a$ and high frequency
$\omega$, $y_p(t) = a \cos(\omega t)$. Separating the motion into a slow drift $\varphi(t)$ and a
fast driven oscillation $\xi(\varphi, t) = -(a/\ell)\sin\varphi \cos(\omega t)$, Kapitza
introduced his general **method of averaging & effective potential** (later generalized to the
ponderomotive force in plasma and optical physics) and proved that the **inverted equilibrium**
$\varphi = \pi$ becomes dynamically stable whenever the peak pivot velocity exceeds the critical
threshold $a \omega > \sqrt{2 g \ell}$ (equivalently $a^2 \omega^2 > 2 g \ell$).

## Main results formalized

1. **Exact Lagrangian & Euler–Lagrange Equation (§1 — `kapitzaLagrangian`,
   `kapitza_euler_lagrange_eq`):**
   From the exact Cartesian kinematics $x = \ell \sin\theta$, $y = a \cos(\omega t) - \ell \cos\theta$,
   we compute $\partial L/\partial \dot\theta$, $\partial L/\partial \theta$, and
   $\frac{d}{dt}(\partial L/\partial \dot\theta) - \partial L/\partial \theta = 0$ via genuine
   `HasDerivAt`, recovering Kapitza's exact driven pendulum equation
   $\ell \ddot\theta + (g - a \omega^2 \cos(\omega t)) \sin\theta = 0$.
2. **Slow/Fast Averaging & Exact Effective Potential (§2 — `fast_oscillation_solves_driven`,
   `avg_cos_zero`, `avg_cos_sq_half`, `kapitza_averaged_torque`, `kapitzaEffPot`,
   `kapitzaEffPot_deriv`, `kapitzaEffPot_secondDeriv`):**
   We verify that $\xi(\varphi, t) = -(a/\ell)\sin\varphi\cos(\omega t)$ solves the fast driven
   equation $\partial_{tt}\xi = (a\omega^2/\ell)\sin\varphi\cos(\omega t)$, compute the exact
   period averages of $\cos(\omega t)$ and $\cos^2(\omega t)$ over $T = 2\pi/\omega$, and prove
   that the period-averaged first-order torque equals $-V_{\mathrm{eff}}'(\varphi)$ for Kapitza's
   effective potential $V_{\mathrm{eff}}(\varphi) = -m g \ell \cos\varphi + \frac{1}{4} m a^2
   \omega^2 \sin^2\varphi$.
3. **Stability Threshold, Pitchfork Bifurcation & Potential Well (§2 — `kapitza_critical_points`,
   `kapitza_downward_always_stable`, `kapitza_inverted_stability_iff`,
   `kapitza_inverted_strict_local_min`, `kapitza_inverted_strict_local_max`,
   `kapitzaEffPot_well_depth`, `kapitza_pitchfork_saddle`, `kapitza_small_oscillation_freq`):**
   We classify all equilibria on $(-\pi, \pi]$ (downward $\varphi = 0$, inverted $\varphi = \pi$,
   and for $a^2\omega^2 \ge 2g\ell$ the two symmetric pitchfork saddles $\pm\varphi_*$ with
   $\cos\varphi_* = -2g\ell/(a^2\omega^2)$), prove the exact stability criterion
   $V_{\mathrm{eff}}''(\pi) > 0 \iff a^2 \omega^2 > 2 g \ell \iff a \omega > \sqrt{2 g \ell}$,
   establish the strict global well $V_{\mathrm{eff}}(\pi) < V_{\mathrm{eff}}(\varphi)$ throughout
   the basin $(\varphi_*, 2\pi - \varphi_*)$ of depth
   $\Delta V = m(a^2\omega^2 - 2g\ell)^2/(4a^2\omega^2)$, prove strict global maximality at $\pi$
   when $a^2\omega^2 \le 2g\ell$, and derive the exact small-oscillation frequencies
   $\Omega_0^2 = g/\ell + a^2\omega^2/(2\ell^2)$ and $\Omega_\pi^2 = a^2\omega^2/(2\ell^2) - g/\ell$.
4. **Nonlinear Lyapunov Stability & Energy-Trapping Basin (`kapitzaHam`, `kapitzaHam_conserved`,
   `kapitza_inverted_trapping_basin`, `kapitza_inverted_lyapunov_stable`):**
   We prove exact conservation of the averaged Kapitza Hamiltonian
   $H = \frac{1}{2} m \ell^2 \dot\varphi^2 + V_{\mathrm{eff}}(\varphi)$, an explicit global
   energy-trapping basin theorem showing that every trajectory starting in
   $(\varphi_*, 2\pi - \varphi_*)$ with $H < V_{\mathrm{eff}}(\varphi_*)$ remains trapped in the
   inverted well for all $t \in \mathbb{R}$, and full $\varepsilon$–$\delta$ nonlinear Lyapunov
   stability of $(\pi, 0)$ whenever $a^2\omega^2 > 2g\ell$.
5. **Exact Parametric Resonance / Mathieu Linearization (`kapitza_mathieu_linearization`,
   `kapitza_mathieu_canonical_form`, `kapitza_mathieu_boundary_iff`):**
   Linearizing the exact unaveraged driven pendulum around $\theta = \pi + \delta$ yields the
   Mathieu equation $\ddot\delta + (-g/\ell + (a\omega^2/\ell)\cos(\omega t))\delta = 0$, whose
   canonical rescaling $\tau = \omega t / 2$ has Mathieu parameters $\alpha_M = -4g/(\ell\omega^2)$
   and $q_M = -2a/\ell$, matching the asymptotic stability boundary
   $\alpha_M + q_M^2/2 > 0 \iff a^2\omega^2 > 2g\ell$.
-/

@[expose] public section

open Real Set Filter Topology intervalIntegral

namespace SovietLean.Kapitza1951

noncomputable section

/-! ### Section 1: Exact Lagrangian and Euler–Lagrange Equation (1951, §1) -/

/-- Vertical position of the harmonically oscillating suspension pivot:
`y_p(t) = a * cos (ω * t)`. -/
def pivotY (a ω t : ℝ) : ℝ :=
  a * Real.cos (ω * t)

/-- Horizontal Cartesian coordinate of the pendulum bob (`θ = 0` downward, `θ = π` inverted):
`x(θ) = ℓ * sin θ`. -/
def bobX (ℓ θ : ℝ) : ℝ :=
  ℓ * Real.sin θ

/-- Vertical Cartesian coordinate of the pendulum bob:
`y(t, θ) = a * cos (ω * t) - ℓ * cos θ`. -/
def bobY (ℓ a ω t θ : ℝ) : ℝ :=
  pivotY a ω t - ℓ * Real.cos θ

/-- Horizontal velocity of the pendulum bob along a trajectory `θ(t)`. -/
theorem bobX_hasDerivAt (ℓ : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ)
    (hθ : HasDerivAt θ (θ' t) t) :
    HasDerivAt (fun s => bobX ℓ (θ s)) (ℓ * Real.cos (θ t) * θ' t) t := by
  unfold bobX
  have h1 : HasDerivAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * θ' t) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ
  simpa [mul_assoc] using h1.const_mul ℓ

/-- Vertical velocity of the pendulum bob along a trajectory `θ(t)`. -/
theorem bobY_hasDerivAt (ℓ a ω : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ)
    (hθ : HasDerivAt θ (θ' t) t) :
    HasDerivAt (fun s => bobY ℓ a ω s (θ s))
      (-a * ω * Real.sin (ω * t) + ℓ * Real.sin (θ t) * θ' t) t := by
  unfold bobY pivotY
  have hωt : HasDerivAt (fun s => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hpiv : HasDerivAt (fun s => a * Real.cos (ω * s)) (-a * ω * Real.sin (ω * t)) t := by
    have hcos : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t hωt
    convert hcos.const_mul a using 1
    ring
  have hbob : HasDerivAt (fun s => ℓ * Real.cos (θ s)) (-ℓ * Real.sin (θ t) * θ' t) t := by
    have hcos : HasDerivAt (fun s => Real.cos (θ s)) (-Real.sin (θ t) * θ' t) t :=
      (Real.hasDerivAt_cos (θ t)).comp t hθ
    convert hcos.const_mul ℓ using 1
    ring
  convert hpiv.sub hbob using 1
  ring

/-- Exact Lagrangian `L(t, θ, θ') = T - U` of a planar pendulum of mass `m` and length `ℓ`
with vertically oscillating pivot `y_p(t) = a * cos (ω * t)`:
`L = (1/2) m ((ℓ cos θ θ')² + (-a ω sin(ω t) + ℓ sin θ θ')²) - m g (a cos(ω t) - ℓ cos θ)`. -/
def kapitzaLagrangian (m ℓ g a ω t θ θ' : ℝ) : ℝ :=
  (1 / 2) * m * ((ℓ * Real.cos θ * θ') ^ 2 +
    (-a * ω * Real.sin (ω * t) + ℓ * Real.sin θ * θ') ^ 2) -
  m * g * (a * Real.cos (ω * t) - ℓ * Real.cos θ)

/-- Simplified form of `kapitzaLagrangian` using `cos² θ + sin² θ = 1`. -/
lemma kapitzaLagrangian_eq (m ℓ g a ω t θ θ' : ℝ) :
    kapitzaLagrangian m ℓ g a ω t θ θ' =
      (1 / 2) * m * ℓ ^ 2 * θ' ^ 2 -
      m * a * ω * ℓ * Real.sin (ω * t) * Real.sin θ * θ' +
      (1 / 2) * m * a ^ 2 * ω ^ 2 * (Real.sin (ω * t)) ^ 2 -
      m * g * a * Real.cos (ω * t) +
      m * g * ℓ * Real.cos θ := by
  unfold kapitzaLagrangian
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    (1 / 2) * m * ((ℓ * Real.cos θ * θ') ^ 2 +
        (-a * ω * Real.sin (ω * t) + ℓ * Real.sin θ * θ') ^ 2) -
      m * g * (a * Real.cos (ω * t) - ℓ * Real.cos θ)
        = (1 / 2) * m * ℓ ^ 2 * θ' ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
          m * a * ω * ℓ * Real.sin (ω * t) * Real.sin θ * θ' +
          (1 / 2) * m * a ^ 2 * ω ^ 2 * (Real.sin (ω * t)) ^ 2 -
          m * g * a * Real.cos (ω * t) +
          m * g * ℓ * Real.cos θ := by ring
    _ = _ := by rw [hsc, mul_one]

/-- Generalized canonical momentum `p_θ = ∂L/∂θ'` of Kapitza's driven pendulum. -/
def kapitzaMomentum (m ℓ a ω t θ θ' : ℝ) : ℝ :=
  m * ℓ ^ 2 * θ' - m * a * ω * ℓ * Real.sin (ω * t) * Real.sin θ

/-- Generalized force `∂L/∂θ` of Kapitza's driven pendulum. -/
def kapitzaGenForce (m ℓ g a ω t θ θ' : ℝ) : ℝ :=
  -m * a * ω * ℓ * Real.sin (ω * t) * Real.cos θ * θ' - m * g * ℓ * Real.sin θ

/-- Exact partial derivative `∂L/∂θ' = kapitzaMomentum`. -/
theorem kapitzaLagrangian_hasDerivAt_vel (m ℓ g a ω t θ θ' : ℝ) :
    HasDerivAt (fun v => kapitzaLagrangian m ℓ g a ω t θ v)
      (kapitzaMomentum m ℓ a ω t θ θ') θ' := by
  have hfun : (fun v => kapitzaLagrangian m ℓ g a ω t θ v) =
      fun v => (1 / 2) * m * ℓ ^ 2 * v ^ 2 -
        m * a * ω * ℓ * Real.sin (ω * t) * Real.sin θ * v +
        ((1 / 2) * m * a ^ 2 * ω ^ 2 * (Real.sin (ω * t)) ^ 2 -
          m * g * a * Real.cos (ω * t) + m * g * ℓ * Real.cos θ) := by
    funext v
    rw [kapitzaLagrangian_eq]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun v => (1 / 2) * m * ℓ ^ 2 * v ^ 2)
      ((1 / 2) * m * ℓ ^ 2 * (2 * θ')) θ' := by
    simpa [pow_one] using ((hasDerivAt_pow 2 θ').const_mul ((1 / 2) * m * ℓ ^ 2))
  have h2 : HasDerivAt (fun v => m * a * ω * ℓ * Real.sin (ω * t) * Real.sin θ * v)
      (m * a * ω * ℓ * Real.sin (ω * t) * Real.sin θ * 1) θ' :=
    (hasDerivAt_id θ').const_mul (m * a * ω * ℓ * Real.sin (ω * t) * Real.sin θ)
  have h3 := hasDerivAt_const θ' ((1 / 2) * m * a ^ 2 * ω ^ 2 * (Real.sin (ω * t)) ^ 2 -
    m * g * a * Real.cos (ω * t) + m * g * ℓ * Real.cos θ)
  convert (h1.sub h2).add h3 using 1
  unfold kapitzaMomentum
  ring

/-- Exact partial derivative `∂L/∂θ = kapitzaGenForce`. -/
theorem kapitzaLagrangian_hasDerivAt_pos (m ℓ g a ω t θ θ' : ℝ) :
    HasDerivAt (fun q => kapitzaLagrangian m ℓ g a ω t q θ')
      (kapitzaGenForce m ℓ g a ω t θ θ') θ := by
  have hfun : (fun q => kapitzaLagrangian m ℓ g a ω t q θ') =
      fun q => ((1 / 2) * m * ℓ ^ 2 * θ' ^ 2 +
        (1 / 2) * m * a ^ 2 * ω ^ 2 * (Real.sin (ω * t)) ^ 2 -
        m * g * a * Real.cos (ω * t)) -
        (m * a * ω * ℓ * Real.sin (ω * t) * θ') * Real.sin q +
        (m * g * ℓ) * Real.cos q := by
    funext q
    rw [kapitzaLagrangian_eq]
    ring
  rw [hfun]
  have hc := hasDerivAt_const θ ((1 / 2) * m * ℓ ^ 2 * θ' ^ 2 +
    (1 / 2) * m * a ^ 2 * ω ^ 2 * (Real.sin (ω * t)) ^ 2 -
    m * g * a * Real.cos (ω * t))
  have hs := (Real.hasDerivAt_sin θ).const_mul (m * a * ω * ℓ * Real.sin (ω * t) * θ')
  have hco := (Real.hasDerivAt_cos θ).const_mul (m * g * ℓ)
  convert (hc.sub hs).add hco using 1
  unfold kapitzaGenForce
  ring

/-- Total time derivative `d/dt (∂L/∂θ')` along a twice-differentiable trajectory `θ(t)`. -/
theorem kapitzaMomentum_hasDerivAt (m ℓ a ω : ℝ) (θ θ' θ'' : ℝ → ℝ) (t : ℝ)
    (hθ : HasDerivAt θ (θ' t) t) (hθ' : HasDerivAt θ' (θ'' t) t) :
    HasDerivAt (fun s => kapitzaMomentum m ℓ a ω s (θ s) (θ' s))
      (m * ℓ ^ 2 * θ'' t - m * a * ω ^ 2 * ℓ * Real.cos (ω * t) * Real.sin (θ t) -
        m * a * ω * ℓ * Real.sin (ω * t) * Real.cos (θ t) * θ' t) t := by
  unfold kapitzaMomentum
  have h1 : HasDerivAt (fun s => m * ℓ ^ 2 * θ' s) (m * ℓ ^ 2 * θ'' t) t :=
    hθ'.const_mul (m * ℓ ^ 2)
  have hωt : HasDerivAt (fun s => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hsinω : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hωt
  have hsinθ : HasDerivAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * θ' t) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ
  have hprod : HasDerivAt (fun s => Real.sin (ω * s) * Real.sin (θ s))
      (Real.cos (ω * t) * ω * Real.sin (θ t) +
        Real.sin (ω * t) * (Real.cos (θ t) * θ' t)) t :=
    hsinω.mul hsinθ
  have h2 := hprod.const_mul (m * a * ω * ℓ)
  have heq : (fun s => m * ℓ ^ 2 * θ' s - m * a * ω * ℓ * Real.sin (ω * s) * Real.sin (θ s)) =
      fun s => m * ℓ ^ 2 * θ' s - (m * a * ω * ℓ) * (Real.sin (ω * s) * Real.sin (θ s)) := by
    funext s; ring
  rw [heq]
  convert h1.sub h2 using 1
  ring

/-- **Kapitza (1951, §1): Exact Euler–Lagrange Equation of the Vertically Driven Pendulum.**
Computing `d/dt (∂L/∂θ') - ∂L/∂θ = 0` directly from `kapitzaLagrangian` via genuine derivatives
yields Kapitza's exact driven pendulum ODE:
`ℓ * θ''(t) + (g - a * ω² * cos (ω * t)) * sin (θ t) = 0`. -/
theorem kapitza_euler_lagrange_eq (m ℓ g a ω : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (θ θ' θ'' : ℝ → ℝ) (t : ℝ)
    (hθ : HasDerivAt θ (θ' t) t) (hθ' : HasDerivAt θ' (θ'' t) t) :
    deriv (fun s => deriv (fun v => kapitzaLagrangian m ℓ g a ω s (θ s) v) (θ' s)) t -
      deriv (fun q => kapitzaLagrangian m ℓ g a ω t q (θ' t)) (θ t) = 0 ↔
    ℓ * θ'' t + (g - a * ω ^ 2 * Real.cos (ω * t)) * Real.sin (θ t) = 0 := by
  have hmom : (fun s => deriv (fun v => kapitzaLagrangian m ℓ g a ω s (θ s) v) (θ' s)) =
      fun s => kapitzaMomentum m ℓ a ω s (θ s) (θ' s) := by
    funext s
    exact (kapitzaLagrangian_hasDerivAt_vel m ℓ g a ω s (θ s) (θ' s)).deriv
  rw [hmom, (kapitzaMomentum_hasDerivAt m ℓ a ω θ θ' θ'' t hθ hθ').deriv,
    (kapitzaLagrangian_hasDerivAt_pos m ℓ g a ω t (θ t) (θ' t)).deriv]
  unfold kapitzaGenForce
  have hfact :
      (m * ℓ ^ 2 * θ'' t - m * a * ω ^ 2 * ℓ * Real.cos (ω * t) * Real.sin (θ t) -
          m * a * ω * ℓ * Real.sin (ω * t) * Real.cos (θ t) * θ' t) -
        (-m * a * ω * ℓ * Real.sin (ω * t) * Real.cos (θ t) * θ' t -
          m * g * ℓ * Real.sin (θ t)) =
      (m * ℓ) * (ℓ * θ'' t + (g - a * ω ^ 2 * Real.cos (ω * t)) * Real.sin (θ t)) := by
    ring
  rw [hfact, mul_eq_zero]
  have hmℓ : m * ℓ ≠ 0 := ne_of_gt (mul_pos hm hℓ)
  simp [hmℓ]

/-! ### Section 2: Slow/Fast Averaging and Exact Effective Potential (1951, §2) -/

/-- Kapitza's fast driven oscillation component at fixed slow angle `φ`:
`ξ(φ, t) = -(a / ℓ) * sin φ * cos (ω * t)`. -/
def fastOsc (ℓ a ω φ t : ℝ) : ℝ :=
  -(a / ℓ) * Real.sin φ * Real.cos (ω * t)

/-- First time derivative of Kapitza's fast oscillation `ξ(φ, t)`. -/
lemma fastOsc_hasDerivAt (ℓ a ω φ t : ℝ) :
    HasDerivAt (fun s => fastOsc ℓ a ω φ s)
      ((a * ω / ℓ) * Real.sin φ * Real.sin (ω * t)) t := by
  unfold fastOsc
  have hωt : HasDerivAt (fun s => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hωt
  convert hcos.const_mul (-(a / ℓ) * Real.sin φ) using 1
  ring

/-- **Kapitza (1951, §2): Fast Oscillation Solves the Driven Equation.**
At fixed slow coordinate `φ`, `ξ(φ, t) = -(a / ℓ) * sin φ * cos (ω * t)` satisfies
`∂_{tt} ξ = (a * ω² / ℓ) * sin φ * cos (ω * t)`, balancing the fast pivot-acceleration torque
`m a ω² ℓ sin φ cos (ω t)`. -/
theorem fast_oscillation_solves_driven (ℓ a ω φ t : ℝ) :
    HasDerivAt (fun s => deriv (fun u => fastOsc ℓ a ω φ u) s)
      ((a * ω ^ 2 / ℓ) * Real.sin φ * Real.cos (ω * t)) t := by
  have hderiv : (fun s => deriv (fun u => fastOsc ℓ a ω φ u) s) =
      fun s => (a * ω / ℓ) * Real.sin φ * Real.sin (ω * s) := by
    funext s
    exact (fastOsc_hasDerivAt ℓ a ω φ s).deriv
  rw [hderiv]
  have hωt : HasDerivAt (fun s => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hsin : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hωt
  convert hsin.const_mul ((a * ω / ℓ) * Real.sin φ) using 1
  ring

/-- Exact period average of `cos (ω * t)` over one drive period `T = 2 π / ω` vanishes. -/
theorem avg_cos_zero (ω : ℝ) (hω : ω ≠ 0) :
    (1 / (2 * Real.pi / ω)) * ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.cos (ω * t) = 0 := by
  have hF : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi / ω),
      HasDerivAt (fun s => Real.sin (ω * s) / ω) (Real.cos (ω * t)) t := by
    intro t _
    have hωt : HasDerivAt (fun s => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hsin : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t hωt
    convert hsin.div_const ω using 1
    field_simp [hω]
  have hint : IntervalIntegrable (fun t => Real.cos (ω * t)) MeasureTheory.volume
      0 (2 * Real.pi / ω) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have h2pi : ω * (2 * Real.pi / ω) = 2 * Real.pi := by field_simp [hω]
  rw [h2pi, mul_zero, Real.sin_two_pi, Real.sin_zero]
  ring

/-- Exact period average of `(cos (ω * t))²` over one drive period `T = 2 π / ω` equals `1 / 2`. -/
theorem avg_cos_sq_half (ω : ℝ) (hω : ω ≠ 0) :
    (1 / (2 * Real.pi / ω)) * ∫ t in (0 : ℝ)..(2 * Real.pi / ω), (Real.cos (ω * t)) ^ 2 =
      1 / 2 := by
  have hF : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi / ω),
      HasDerivAt (fun s => s / 2 + Real.sin (2 * ω * s) / (4 * ω))
        ((Real.cos (ω * t)) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t :=
      (hasDerivAt_id t).div_const 2
    have h2ωt : HasDerivAt (fun s => 2 * ω * s) (2 * ω) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * ω)
    have hsin : HasDerivAt (fun s => Real.sin (2 * ω * s) / (4 * ω))
        (Real.cos (2 * ω * t) * (2 * ω) / (4 * ω)) t :=
      ((Real.hasDerivAt_sin (2 * ω * t)).comp t h2ωt).div_const (4 * ω)
    convert h1.add hsin using 1
    have h2cos : Real.cos (2 * ω * t) = 2 * (Real.cos (ω * t)) ^ 2 - 1 := by
      rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul]
    rw [h2cos]
    field_simp [hω]
    ring
  have hint : IntervalIntegrable (fun t => (Real.cos (ω * t)) ^ 2) MeasureTheory.volume
      0 (2 * Real.pi / ω) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have h4pi : 2 * ω * (2 * Real.pi / ω) = 4 * Real.pi := by field_simp [hω]; ring
  have hsin4 : Real.sin (4 * Real.pi) = 0 := by
    have : (4 : ℝ) * Real.pi = (4 : ℤ) * Real.pi := by norm_num
    rw [this, Real.sin_int_mul_pi]
  rw [h4pi, hsin4, mul_zero, Real.sin_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hω, hpi]
  ring

/-- **Kapitza's Effective Potential (1951, §2):**
`V_eff(φ) = -m * g * ℓ * cos φ + (1 / 4) * m * a² * ω² * (sin φ)²`. -/
def kapitzaEffPot (m ℓ g a ω φ : ℝ) : ℝ :=
  -m * g * ℓ * Real.cos φ + (1 / 4) * m * a ^ 2 * ω ^ 2 * (Real.sin φ) ^ 2

/-- First derivative of Kapitza's effective potential:
`V_eff'(φ) = m * g * ℓ * sin φ + (1 / 2) * m * a² * ω² * sin φ * cos φ`. -/
def kapitzaEffPotDeriv (m ℓ g a ω φ : ℝ) : ℝ :=
  m * g * ℓ * Real.sin φ + (1 / 2) * m * a ^ 2 * ω ^ 2 * Real.sin φ * Real.cos φ

/-- Second derivative of Kapitza's effective potential:
`V_eff''(φ) = m * g * ℓ * cos φ + (1 / 2) * m * a² * ω² * (cos² φ - sin² φ)`. -/
def kapitzaEffPotSecondDeriv (m ℓ g a ω φ : ℝ) : ℝ :=
  m * g * ℓ * Real.cos φ +
    (1 / 2) * m * a ^ 2 * ω ^ 2 * ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2)

/-- Exact first derivative `HasDerivAt` of `kapitzaEffPot`. -/
theorem kapitzaEffPot_deriv (m ℓ g a ω φ : ℝ) :
    HasDerivAt (kapitzaEffPot m ℓ g a ω) (kapitzaEffPotDeriv m ℓ g a ω φ) φ := by
  unfold kapitzaEffPot kapitzaEffPotDeriv
  have h1 : HasDerivAt (fun x => -m * g * ℓ * Real.cos x)
      (-m * g * ℓ * (-Real.sin φ)) φ :=
    (Real.hasDerivAt_cos φ).const_mul (-m * g * ℓ)
  have hsin2 : HasDerivAt (fun x => (Real.sin x) ^ 2) (2 * Real.sin φ * Real.cos φ) φ := by
    convert (Real.hasDerivAt_sin φ).pow 2 using 1
    ring
  have h2 := hsin2.const_mul ((1 / 4) * m * a ^ 2 * ω ^ 2)
  convert h1.add h2 using 1
  ring

/-- Exact second derivative `HasDerivAt` of `kapitzaEffPot`. -/
theorem kapitzaEffPot_secondDeriv (m ℓ g a ω φ : ℝ) :
    HasDerivAt (kapitzaEffPotDeriv m ℓ g a ω) (kapitzaEffPotSecondDeriv m ℓ g a ω φ) φ := by
  unfold kapitzaEffPotDeriv kapitzaEffPotSecondDeriv
  have h1 : HasDerivAt (fun x => m * g * ℓ * Real.sin x) (m * g * ℓ * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul (m * g * ℓ)
  have hsc : HasDerivAt (fun x => Real.sin x * Real.cos x)
      (Real.cos φ * Real.cos φ + Real.sin φ * (-Real.sin φ)) φ :=
    (Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_cos φ)
  have h2 := hsc.const_mul ((1 / 2) * m * a ^ 2 * ω ^ 2)
  have heq : (fun x => m * g * ℓ * Real.sin x +
        (1 / 2) * m * a ^ 2 * ω ^ 2 * Real.sin x * Real.cos x) =
      fun x => m * g * ℓ * Real.sin x +
        ((1 / 2) * m * a ^ 2 * ω ^ 2) * (Real.sin x * Real.cos x) := by
    funext x; ring
  rw [heq]
  convert h1.add h2 using 1
  ring

/-- **Kapitza (1951, §2): Exact Averaged Torque and Effective Potential Derivation.**
Expanding the instantaneous torque
`-m g ℓ sin(φ + ξ) + m a ω² ℓ cos(ω t) sin(φ + ξ)` to first order in Kapitza's fast oscillation
`ξ(φ, t) = -(a / ℓ) sin φ cos(ω t)` and averaging over one drive period `T = 2 π / ω` yields
exactly `-V_eff'(φ) = -m g ℓ sin φ - (1/2) m a² ω² sin φ cos φ`. -/
theorem kapitza_averaged_torque (m ℓ g a ω φ : ℝ) (hℓ : ℓ ≠ 0) (hω : ω ≠ 0) :
    (1 / (2 * Real.pi / ω)) *
      ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        (-m * g * ℓ * (Real.sin φ + fastOsc ℓ a ω φ t * Real.cos φ) +
         m * a * ω ^ 2 * ℓ * Real.cos (ω * t) *
           (Real.sin φ + fastOsc ℓ a ω φ t * Real.cos φ)) =
      -kapitzaEffPotDeriv m ℓ g a ω φ := by
  set T : ℝ := 2 * Real.pi / ω
  have hT_ne : T ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω
  set c0 : ℝ := -m * g * ℓ * Real.sin φ
  set c1 : ℝ := m * g * a * Real.sin φ * Real.cos φ + m * a * ω ^ 2 * ℓ * Real.sin φ
  set c2 : ℝ := -m * a ^ 2 * ω ^ 2 * Real.sin φ * Real.cos φ
  have hintegrand :
      (fun t => -m * g * ℓ * (Real.sin φ + fastOsc ℓ a ω φ t * Real.cos φ) +
        m * a * ω ^ 2 * ℓ * Real.cos (ω * t) *
          (Real.sin φ + fastOsc ℓ a ω φ t * Real.cos φ)) =
      fun t => c0 + c1 * Real.cos (ω * t) + c2 * (Real.cos (ω * t)) ^ 2 := by
    funext t
    unfold fastOsc
    simp only [c0, c1, c2]
    field_simp [hℓ]
    ring
  rw [hintegrand]
  have hi0 : IntervalIntegrable (fun _ : ℝ => c0) MeasureTheory.volume 0 T :=
    intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun t => c1 * Real.cos (ω * t)) MeasureTheory.volume 0 T :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t => c2 * (Real.cos (ω * t)) ^ 2) MeasureTheory.volume 0 T :=
    (continuous_const.mul ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcos0 := avg_cos_zero ω hω
  have hcos2 := avg_cos_sq_half ω hω
  have hint1 : ∫ t in (0 : ℝ)..T, Real.cos (ω * t) = 0 := by
    have h1 : (1 / T) * ∫ t in (0 : ℝ)..T, Real.cos (ω * t) = 0 := hcos0
    exact (mul_eq_zero.mp h1).resolve_left (one_div_ne_zero hT_ne)
  have hint2 : ∫ t in (0 : ℝ)..T, (Real.cos (ω * t)) ^ 2 = T / 2 := by
    have h2 : (1 / T) * ∫ t in (0 : ℝ)..T, (Real.cos (ω * t)) ^ 2 = 1 / 2 := hcos2
    have := congrArg (T * ·) h2
    field_simp [hT_ne] at this ⊢
    linarith
  rw [hint1, hint2]
  unfold kapitzaEffPotDeriv
  simp only [c0, c2]
  field_simp [hT_ne]
  ring

/-! ### Section 3: Stability Threshold, Pitchfork Bifurcation & Potential Well (1951, §2) -/

/-- Dimensionless Kapitza stability parameter `κ_K = a² * ω² / (2 * g * ℓ)`.
The inverted pendulum is dynamically stabilized precisely when `κ_K > 1`. -/
def kapitzaParam (ℓ g a ω : ℝ) : ℝ :=
  a ^ 2 * ω ^ 2 / (2 * g * ℓ)

/-- `κ_K > 1` is equivalent to Kapitza's threshold `a² * ω² > 2 * g * ℓ`. -/
lemma kapitzaParam_gt_one_iff (ℓ g a ω : ℝ) (hℓ : 0 < ℓ) (hg : 0 < g) :
    1 < kapitzaParam ℓ g a ω ↔ 2 * g * ℓ < a ^ 2 * ω ^ 2 := by
  unfold kapitzaParam
  rw [one_lt_div (by positivity)]

/-- Helper: `a² * ω² ≠ 0` implies `a ≠ 0` and `ω ≠ 0`. -/
lemma ne_zero_of_sq_mul_sq_ne_zero {a ω : ℝ} (h : a ^ 2 * ω ^ 2 ≠ 0) : a ≠ 0 ∧ ω ≠ 0 :=
  ⟨fun ha => h (by simp [ha]), fun hω => h (by simp [hω])⟩

/-- Pitchfork saddle angle `φ_* = arccos (-2 * g * ℓ / (a² * ω²)) ∈ (π / 2, π)`
bounding the inverted potential well when `a² * ω² > 2 * g * ℓ`. -/
def kapitzaSaddleAngle (ℓ g a ω : ℝ) : ℝ :=
  Real.arccos (-2 * g * ℓ / (a ^ 2 * ω ^ 2))

/-- Exact cosine of the pitchfork saddle angle `φ_*`. -/
lemma cos_kapitzaSaddleAngle (ℓ g a ω : ℝ) (hℓ : 0 < ℓ) (hg : 0 < g)
    (hthresh : 2 * g * ℓ < a ^ 2 * ω ^ 2) :
    Real.cos (kapitzaSaddleAngle ℓ g a ω) = -2 * g * ℓ / (a ^ 2 * ω ^ 2) := by
  unfold kapitzaSaddleAngle
  have haω : 0 < a ^ 2 * ω ^ 2 := lt_trans (by positivity) hthresh
  apply Real.cos_arccos
  · rw [le_div_iff₀ haω]; linarith
  · rw [div_le_iff₀ haω]; linarith [mul_pos hg hℓ]

/-- Above threshold (`a² * ω² > 2 * g * ℓ`), the pitchfork saddle angle satisfies
`π / 2 < φ_* < π`. -/
lemma kapitzaSaddleAngle_mem_Ioo (ℓ g a ω : ℝ) (hℓ : 0 < ℓ) (hg : 0 < g)
    (hthresh : 2 * g * ℓ < a ^ 2 * ω ^ 2) :
    Real.pi / 2 < kapitzaSaddleAngle ℓ g a ω ∧ kapitzaSaddleAngle ℓ g a ω < Real.pi := by
  set φs := kapitzaSaddleAngle ℓ g a ω
  have hcos : Real.cos φs = -2 * g * ℓ / (a ^ 2 * ω ^ 2) :=
    cos_kapitzaSaddleAngle ℓ g a ω hℓ hg hthresh
  have haω : 0 < a ^ 2 * ω ^ 2 := lt_trans (by positivity) hthresh
  have hnonneg : 0 ≤ φs := Real.arccos_nonneg _
  have hle_pi : φs ≤ Real.pi := Real.arccos_le_pi _
  constructor
  · by_contra hle
    push Not at hle
    have hcos_nonneg : 0 ≤ Real.cos φs :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
    have hcos_neg : Real.cos φs < 0 := by
      rw [hcos, div_lt_iff₀ haω]
      linarith [mul_pos hg hℓ]
    linarith
  · apply lt_of_le_of_ne hle_pi
    intro heq
    rw [heq, Real.cos_pi] at hcos
    have hgt : -1 < -2 * g * ℓ / (a ^ 2 * ω ^ 2) := by
      rw [lt_div_iff₀ haω]; linarith
    linarith

/-- Exact algebraic factorization of `V_eff(φ) - V_eff(π)`:
`V_eff(φ) - V_eff(π) = (1 / 4) * m * (1 + cos φ) * (a² * ω² * (1 - cos φ) - 4 * g * ℓ)`. -/
lemma kapitzaEffPot_sub_pi (m ℓ g a ω φ : ℝ) :
    kapitzaEffPot m ℓ g a ω φ - kapitzaEffPot m ℓ g a ω Real.pi =
      (1 / 4) * m * (1 + Real.cos φ) * (a ^ 2 * ω ^ 2 * (1 - Real.cos φ) - 4 * g * ℓ) := by
  unfold kapitzaEffPot
  rw [Real.cos_pi, Real.sin_pi]
  have hsq : (Real.sin φ) ^ 2 = 1 - (Real.cos φ) ^ 2 := Real.sin_sq φ
  rw [hsq]
  ring

/-- Exact completing-the-square identity around the pitchfork saddle cosine
`c_* = -2 * g * ℓ / (a² * ω²)`:
`V_eff(φ) = (1/4) m a² ω² + m g² ℓ² / (a² ω²) - (1/4) m a² ω² (cos φ + 2 g ℓ / (a² ω²))²`. -/
lemma kapitzaEffPot_complete_square (m ℓ g a ω φ : ℝ) (haω : a ^ 2 * ω ^ 2 ≠ 0) :
    kapitzaEffPot m ℓ g a ω φ =
      (1 / 4) * m * a ^ 2 * ω ^ 2 + m * g ^ 2 * ℓ ^ 2 / (a ^ 2 * ω ^ 2) -
      (1 / 4) * m * a ^ 2 * ω ^ 2 * (Real.cos φ + 2 * g * ℓ / (a ^ 2 * ω ^ 2)) ^ 2 := by
  unfold kapitzaEffPot
  obtain ⟨ha_ne, hω_ne⟩ := ne_zero_of_sq_mul_sq_ne_zero haω
  have hsq : (Real.sin φ) ^ 2 = 1 - (Real.cos φ) ^ 2 := Real.sin_sq φ
  rw [hsq]
  field_simp [ha_ne, hω_ne]
  ring

/-- Symmetry of Kapitza's effective potential about `φ = π`: `V_eff(2π - φ) = V_eff(φ)`. -/
lemma kapitzaEffPot_two_pi_sub (m ℓ g a ω φ : ℝ) :
    kapitzaEffPot m ℓ g a ω (2 * Real.pi - φ) = kapitzaEffPot m ℓ g a ω φ := by
  unfold kapitzaEffPot
  rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  ring

/-- **Classification of All Critical Points of Kapitza's Effective Potential on `(-π, π]`.**
`V_eff'(φ) = 0` holds iff `φ = 0` (downward equilibrium), `φ = π` (inverted equilibrium),
or `a² * ω² ≥ 2 * g * ℓ` and `cos φ = -2 * g * ℓ / (a² * ω²)` (the two symmetric pitchfork
saddle equilibria `±φ_*`). -/
theorem kapitza_critical_points (m ℓ g a ω φ : ℝ)
    (hm : 0 < m) (hℓ : 0 < ℓ) (hg : 0 < g)
    (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    kapitzaEffPotDeriv m ℓ g a ω φ = 0 ↔
      φ = 0 ∨ φ = Real.pi ∨
        (2 * g * ℓ ≤ a ^ 2 * ω ^ 2 ∧ Real.cos φ = -2 * g * ℓ / (a ^ 2 * ω ^ 2)) := by
  unfold kapitzaEffPotDeriv
  have hfact : m * g * ℓ * Real.sin φ + (1 / 2) * m * a ^ 2 * ω ^ 2 * Real.sin φ * Real.cos φ =
      m * Real.sin φ * (g * ℓ + (1 / 2) * a ^ 2 * ω ^ 2 * Real.cos φ) := by ring
  rw [hfact, mul_eq_zero, mul_eq_zero]
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hsin_iff : Real.sin φ = 0 ↔ φ = 0 ∨ φ = Real.pi := by
    constructor
    · intro hsin
      rcases lt_trichotomy φ 0 with hlt | rfl | hgt
      · exfalso
        have hneg : Real.sin φ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hlt hφ.1
        linarith
      · exact Or.inl rfl
      · rcases lt_or_eq_of_le hφ.2 with hlt' | rfl
        · exfalso
          have hpos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hgt hlt'
          linarith
        · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Real.sin_zero
      · exact Real.sin_pi
  constructor
  · rintro ((h0 | hsin) | hcos)
    · exact absurd h0 hm_ne
    · rcases hsin_iff.mp hsin with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · right; right
      have haω_pos : 0 < a ^ 2 * ω ^ 2 := by
        by_contra hle
        push Not at hle
        have hzero : a ^ 2 * ω ^ 2 = 0 := le_antisymm hle (by positivity)
        have hrew : g * ℓ + 1 / 2 * a ^ 2 * ω ^ 2 * Real.cos φ =
            g * ℓ + (1 / 2) * (a ^ 2 * ω ^ 2) * Real.cos φ := by ring
        rw [hrew, hzero] at hcos
        have : 0 < g * ℓ := mul_pos hg hℓ
        linarith
      obtain ⟨ha_ne, hω_ne⟩ := ne_zero_of_sq_mul_sq_ne_zero (ne_of_gt haω_pos)
      have hcos_eq : Real.cos φ = -2 * g * ℓ / (a ^ 2 * ω ^ 2) := by
        field_simp [ha_ne, hω_ne]
        linarith
      have hge : 2 * g * ℓ ≤ a ^ 2 * ω ^ 2 := by
        have hlb : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
        rw [hcos_eq, le_div_iff₀ haω_pos] at hlb
        linarith
      exact ⟨hge, hcos_eq⟩
  · rintro (rfl | rfl | ⟨hge, hcos_eq⟩)
    · exact Or.inl (Or.inr Real.sin_zero)
    · exact Or.inl (Or.inr Real.sin_pi)
    · right
      have haω_pos : 0 < a ^ 2 * ω ^ 2 := lt_of_lt_of_le (by positivity) hge
      obtain ⟨ha_ne, hω_ne⟩ := ne_zero_of_sq_mul_sq_ne_zero (ne_of_gt haω_pos)
      rw [hcos_eq]
      field_simp [ha_ne, hω_ne]
      ring

/-- **Downward Equilibrium Always Stable:**
`V_eff''(0) = m * (g * ℓ + a² * ω² / 2) > 0` for all drive parameters `a, ω`. -/
theorem kapitza_downward_always_stable (m ℓ g a ω : ℝ)
    (hm : 0 < m) (hℓ : 0 < ℓ) (hg : 0 < g) :
    kapitzaEffPotSecondDeriv m ℓ g a ω 0 = m * (g * ℓ + a ^ 2 * ω ^ 2 / 2) ∧
    0 < kapitzaEffPotSecondDeriv m ℓ g a ω 0 := by
  have heq : kapitzaEffPotSecondDeriv m ℓ g a ω 0 = m * (g * ℓ + a ^ 2 * ω ^ 2 / 2) := by
    unfold kapitzaEffPotSecondDeriv
    rw [Real.cos_zero, Real.sin_zero]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  positivity

/-- Exact second derivative of Kapitza's effective potential at the inverted equilibrium `φ = π`:
`V_eff''(π) = m * (a² * ω² / 2 - g * ℓ)`. -/
lemma kapitzaEffPotSecondDeriv_pi (m ℓ g a ω : ℝ) :
    kapitzaEffPotSecondDeriv m ℓ g a ω Real.pi = m * (a ^ 2 * ω ^ 2 / 2 - g * ℓ) := by
  unfold kapitzaEffPotSecondDeriv
  rw [Real.cos_pi, Real.sin_pi]
  ring

/-- **Kapitza's Inverted-Pendulum Stability Criterion (1951, §2 — Main Theorem):**
The inverted equilibrium `φ = π` has strictly positive effective stiffness `V_eff''(π) > 0`
if and only if `a² * ω² > 2 * g * ℓ`, equivalently `a * ω > √(2 * g * ℓ)`. -/
theorem kapitza_inverted_stability_iff (m ℓ g a ω : ℝ)
    (hm : 0 < m) (hℓ : 0 < ℓ) (hg : 0 < g) (ha : 0 ≤ a) (hω : 0 < ω) :
    (0 < kapitzaEffPotSecondDeriv m ℓ g a ω Real.pi ↔ 2 * g * ℓ < a ^ 2 * ω ^ 2) ∧
    (2 * g * ℓ < a ^ 2 * ω ^ 2 ↔ Real.sqrt (2 * g * ℓ) < a * ω) := by
  have h1 : 0 < kapitzaEffPotSecondDeriv m ℓ g a ω Real.pi ↔ 2 * g * ℓ < a ^ 2 * ω ^ 2 := by
    rw [kapitzaEffPotSecondDeriv_pi, mul_pos_iff_of_pos_left hm]
    constructor <;> intro h <;> linarith
  have h2 : 2 * g * ℓ < a ^ 2 * ω ^ 2 ↔ Real.sqrt (2 * g * ℓ) < a * ω := by
    have h2gl : 0 < 2 * g * ℓ := by positivity
    constructor
    · intro hlt
      have haω_pos : 0 < a * ω := by
        by_contra hle
        push Not at hle
        have hzero : a * ω = 0 := le_antisymm hle (mul_nonneg ha hω.le)
        have hsq0 : a ^ 2 * ω ^ 2 = 0 := by
          calc a ^ 2 * ω ^ 2 = (a * ω) ^ 2 := by ring
            _ = 0 := by rw [hzero, zero_pow two_ne_zero]
        linarith
      rw [Real.sqrt_lt' haω_pos]
      linarith [show (a * ω) ^ 2 = a ^ 2 * ω ^ 2 by ring]
    · intro hlt
      have haω_pos : 0 < a * ω := lt_of_le_of_lt (Real.sqrt_nonneg _) hlt
      have hsq : 2 * g * ℓ < (a * ω) ^ 2 := (Real.sqrt_lt' haω_pos).mp hlt
      linarith [show (a * ω) ^ 2 = a ^ 2 * ω ^ 2 by ring]
  exact ⟨h1, h2⟩

/-- **Pitchfork Saddle Instability Above Threshold:**
When `a² * ω² > 2 * g * ℓ`, the two bifurcating equilibria `±φ_*` are strictly hyperbolic
saddles (`V_eff'(φ_*) = 0` and `V_eff''(φ_*) < 0`). -/
theorem kapitza_pitchfork_saddle (m ℓ g a ω : ℝ)
    (hm : 0 < m) (hℓ : 0 < ℓ) (hg : 0 < g) (hthresh : 2 * g * ℓ < a ^ 2 * ω ^ 2) :
    kapitzaEffPotDeriv m ℓ g a ω (kapitzaSaddleAngle ℓ g a ω) = 0 ∧
    kapitzaEffPotSecondDeriv m ℓ g a ω (kapitzaSaddleAngle ℓ g a ω) < 0 := by
  have haω : 0 < a ^ 2 * ω ^ 2 := lt_trans (by positivity) hthresh
  obtain ⟨ha_ne, hω_ne⟩ := ne_zero_of_sq_mul_sq_ne_zero (ne_of_gt haω)
  have hcos := cos_kapitzaSaddleAngle ℓ g a ω hℓ hg hthresh
  constructor
  · unfold kapitzaEffPotDeriv
    rw [hcos]
    field_simp [ha_ne, hω_ne]
    ring
  · unfold kapitzaEffPotSecondDeriv
    have hsq : (Real.sin (kapitzaSaddleAngle ℓ g a ω)) ^ 2 =
        1 - (Real.cos (kapitzaSaddleAngle ℓ g a ω)) ^ 2 := Real.sin_sq _
    rw [hsq, hcos]
    have hsimp : m * g * ℓ * (-2 * g * ℓ / (a ^ 2 * ω ^ 2)) +
        1 / 2 * m * a ^ 2 * ω ^ 2 *
          ((-2 * g * ℓ / (a ^ 2 * ω ^ 2)) ^ 2 - (1 - (-2 * g * ℓ / (a ^ 2 * ω ^ 2)) ^ 2)) =
        -(1 / 2) * m * ((a ^ 2 * ω ^ 2) ^ 2 - (2 * g * ℓ) ^ 2) / (a ^ 2 * ω ^ 2) := by
      field_simp [ha_ne, hω_ne]
      ring
    rw [hsimp]
    have hnum : 0 < (a ^ 2 * ω ^ 2) ^ 2 - (2 * g * ℓ) ^ 2 := by
      have : (a ^ 2 * ω ^ 2) ^ 2 - (2 * g * ℓ) ^ 2 =
          (a ^ 2 * ω ^ 2 - 2 * g * ℓ) * (a ^ 2 * ω ^ 2 + 2 * g * ℓ) := by ring
      rw [this]
      exact mul_pos (by linarith) (by positivity)
    exact div_neg_of_neg_of_pos (by nlinarith) haω

/-- **Exact Depth of Kapitza's Inverted Potential Well:**
`ΔV = V_eff(φ_*) - V_eff(π) = m * (a² * ω² - 2 * g * ℓ)² / (4 * a² * ω²) > 0`. -/
theorem kapitzaEffPot_well_depth (m ℓ g a ω : ℝ)
    (hm : 0 < m) (hℓ : 0 < ℓ) (hg : 0 < g) (hthresh : 2 * g * ℓ < a ^ 2 * ω ^ 2) :
    kapitzaEffPot m ℓ g a ω (kapitzaSaddleAngle ℓ g a ω) -
      kapitzaEffPot m ℓ g a ω Real.pi =
      m * (a ^ 2 * ω ^ 2 - 2 * g * ℓ) ^ 2 / (4 * a ^ 2 * ω ^ 2) ∧
    0 < kapitzaEffPot m ℓ g a ω (kapitzaSaddleAngle ℓ g a ω) -
      kapitzaEffPot m ℓ g a ω Real.pi := by
  have haω : 0 < a ^ 2 * ω ^ 2 := lt_trans (by positivity) hthresh
  have haω_ne : a ^ 2 * ω ^ 2 ≠ 0 := ne_of_gt haω
  obtain ⟨ha_ne, hω_ne⟩ := ne_zero_of_sq_mul_sq_ne_zero haω_ne
  have hcos := cos_kapitzaSaddleAngle ℓ g a ω hℓ hg hthresh
  have heq : kapitzaEffPot m ℓ g a ω (kapitzaSaddleAngle ℓ g a ω) -
      kapitzaEffPot m ℓ g a ω Real.pi =
      m * (a ^ 2 * ω ^ 2 - 2 * g * ℓ) ^ 2 / (4 * a ^ 2 * ω ^ 2) := by
    rw [kapitzaEffPot_complete_square m ℓ g a ω (kapitzaSaddleAngle ℓ g a ω) haω_ne,
      kapitzaEffPot_complete_square m ℓ g a ω Real.pi haω_ne, hcos, Real.cos_pi]
    field_simp [ha_ne, hω_ne]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hdiff : 0 < a ^ 2 * ω ^ 2 - 2 * g * ℓ := by linarith
  exact div_pos (mul_pos hm (sq_pos_of_pos hdiff)) (by linarith)

/-- Helper: for any angle `φ ∈ (φ_*, 2π - φ_*)`, we have `cos φ < cos φ_* = -2 g ℓ / (a² ω²)`,
and if `φ ≠ π` then `-1 < cos φ`. -/
lemma cos_lt_saddle_on_basin (ℓ g a ω φ : ℝ) (hℓ : 0 < ℓ) (hg : 0 < g)
    (hthresh : 2 * g * ℓ < a ^ 2 * ω ^ 2)
    (hφ : φ ∈ Set.Ioo (kapitzaSaddleAngle ℓ g a ω) (2 * Real.pi - kapitzaSaddleAngle ℓ g a ω)) :
    Real.cos φ < -2 * g * ℓ / (a ^ 2 * ω ^ 2) ∧ (φ ≠ Real.pi → -1 < Real.cos φ) := by
  set φs := kapitzaSaddleAngle ℓ g a ω
  have hφs_mem := kapitzaSaddleAngle_mem_Ioo ℓ g a ω hℓ hg hthresh
  have hφs_nonneg : 0 ≤ φs := by linarith [Real.pi_pos]
  have hcos_s := cos_kapitzaSaddleAngle ℓ g a ω hℓ hg hthresh
  rcases lt_trichotomy φ Real.pi with hlt | rfl | hgt
  · have hφ_nonneg : 0 ≤ φ := by linarith [hφ.1]
    have h1 : Real.cos φ < Real.cos φs :=
      Real.strictAntiOn_cos ⟨hφs_nonneg, hφs_mem.2.le⟩ ⟨hφ_nonneg, hlt.le⟩ hφ.1
    have h2 : Real.cos Real.pi < Real.cos φ :=
      Real.strictAntiOn_cos ⟨hφ_nonneg, hlt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt
    rw [hcos_s] at h1
    rw [Real.cos_pi] at h2
    exact ⟨h1, fun _ => h2⟩
  · have haω : 0 < a ^ 2 * ω ^ 2 := lt_trans (by positivity) hthresh
    have hlt' : -1 < -2 * g * ℓ / (a ^ 2 * ω ^ 2) := by
      rw [lt_div_iff₀ haω]; linarith
    rw [Real.cos_pi]
    exact ⟨hlt', fun h => absurd rfl h⟩
  · set ψ := 2 * Real.pi - φ
    have hψ_gt : φs < ψ := by linarith [hφ.2]
    have hψ_lt : ψ < Real.pi := by linarith
    have hψ_nonneg : 0 ≤ ψ := by linarith
    have hcos_eq : Real.cos φ = Real.cos ψ := by
      simp [ψ]
    have h1 : Real.cos ψ < Real.cos φs :=
      Real.strictAntiOn_cos ⟨hφs_nonneg, hφs_mem.2.le⟩ ⟨hψ_nonneg, hψ_lt.le⟩ hψ_gt
    have h2 : Real.cos Real.pi < Real.cos ψ :=
      Real.strictAntiOn_cos ⟨hψ_nonneg, hψ_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hψ_lt
    rw [hcos_s] at h1
    rw [Real.cos_pi] at h2
    rw [hcos_eq]
    exact ⟨h1, fun _ => h2⟩

/-- **Strict Local Minimum Theorem on the Full Inverted Basin (1951, §2):**
Whenever `a² * ω² > 2 * g * ℓ`, the inverted equilibrium `φ = π` is a **strict minimum** of
`V_eff` across the entire open basin `(φ_*, 2π - φ_*)` (and more generally for every angle `φ`
with `cos φ ≠ -1` and `cos φ ≤ -2 * g * ℓ / (a² * ω²)`), with exact potential well depth
`ΔV = m * (a² * ω² - 2 * g * ℓ)² / (4 * a² * ω²)`. -/
theorem kapitza_inverted_strict_local_min (m ℓ g a ω φ : ℝ)
    (hm : 0 < m) (hℓ : 0 < ℓ) (hg : 0 < g)
    (hthresh : 2 * g * ℓ < a ^ 2 * ω ^ 2)
    (hneq : Real.cos φ ≠ -1) (hbasin : Real.cos φ ≤ -2 * g * ℓ / (a ^ 2 * ω ^ 2)) :
    kapitzaEffPot m ℓ g a ω Real.pi < kapitzaEffPot m ℓ g a ω φ := by
  have haω : 0 < a ^ 2 * ω ^ 2 := lt_trans (by positivity) hthresh
  have haω_ne : a ^ 2 * ω ^ 2 ≠ 0 := ne_of_gt haω
  have hgt_neg1 : -1 < Real.cos φ := lt_of_le_of_ne (Real.neg_one_le_cos φ) hneq.symm
  rw [kapitzaEffPot_complete_square m ℓ g a ω Real.pi haω_ne,
    kapitzaEffPot_complete_square m ℓ g a ω φ haω_ne, Real.cos_pi]
  set c := Real.cos φ
  set r := 2 * g * ℓ / (a ^ 2 * ω ^ 2)
  have h1 : c + r ≤ 0 := by
    have : r = -(-2 * g * ℓ / (a ^ 2 * ω ^ 2)) := by ring
    linarith
  have h2 : -1 + r < c + r := by linarith
  have hsq_lt : (c + r) ^ 2 < (-1 + r) ^ 2 := by
    nlinarith
  have hc_pos : 0 < (1 / 4) * m * a ^ 2 * ω ^ 2 := by
    have : (1 / 4) * m * a ^ 2 * ω ^ 2 = (1 / 4) * m * (a ^ 2 * ω ^ 2) := by ring
    rw [this]
    exact mul_pos (by positivity) haω
  nlinarith

/-- Strict potential well inequalities on the open inverted basin `(φ_*, 2π - φ_*)`:
for every `φ ∈ (φ_*, 2π - φ_*)` with `φ ≠ π`,
`V_eff(π) < V_eff(φ) < V_eff(φ_*)`. -/
theorem kapitza_inverted_strict_min_on_basin (m ℓ g a ω φ : ℝ)
    (hm : 0 < m) (hℓ : 0 < ℓ) (hg : 0 < g)
    (hthresh : 2 * g * ℓ < a ^ 2 * ω ^ 2)
    (hφ : φ ∈ Set.Ioo (kapitzaSaddleAngle ℓ g a ω) (2 * Real.pi - kapitzaSaddleAngle ℓ g a ω))
    (hneq : φ ≠ Real.pi) :
    kapitzaEffPot m ℓ g a ω Real.pi < kapitzaEffPot m ℓ g a ω φ ∧
    kapitzaEffPot m ℓ g a ω φ < kapitzaEffPot m ℓ g a ω (kapitzaSaddleAngle ℓ g a ω) := by
  have haω : 0 < a ^ 2 * ω ^ 2 := lt_trans (by positivity) hthresh
  have haω_ne : a ^ 2 * ω ^ 2 ≠ 0 := ne_of_gt haω
  have ⟨hcos_lt, hgt_neg1⟩ := cos_lt_saddle_on_basin ℓ g a ω φ hℓ hg hthresh hφ
  constructor
  · exact kapitza_inverted_strict_local_min m ℓ g a ω φ hm hℓ hg hthresh
      (ne_of_gt (hgt_neg1 hneq)) hcos_lt.le
  · rw [kapitzaEffPot_complete_square m ℓ g a ω φ haω_ne,
      kapitzaEffPot_complete_square m ℓ g a ω (kapitzaSaddleAngle ℓ g a ω) haω_ne,
      cos_kapitzaSaddleAngle ℓ g a ω hℓ hg hthresh]
    have hzero : -2 * g * ℓ / (a ^ 2 * ω ^ 2) + 2 * g * ℓ / (a ^ 2 * ω ^ 2) = 0 := by ring
    rw [hzero, zero_pow two_ne_zero, mul_zero, sub_zero]
    have hne : Real.cos φ + 2 * g * ℓ / (a ^ 2 * ω ^ 2) ≠ 0 := by
      have : Real.cos φ + 2 * g * ℓ / (a ^ 2 * ω ^ 2) < 0 := by
        have h : -(-2 * g * ℓ / (a ^ 2 * ω ^ 2)) = 2 * g * ℓ / (a ^ 2 * ω ^ 2) := by ring
        linarith
      exact ne_of_lt this
    have hsq_pos : 0 < (Real.cos φ + 2 * g * ℓ / (a ^ 2 * ω ^ 2)) ^ 2 := sq_pos_of_ne_zero hne
    have hc_pos : 0 < (1 / 4) * m * a ^ 2 * ω ^ 2 := by
      have : (1 / 4) * m * a ^ 2 * ω ^ 2 = (1 / 4) * m * (a ^ 2 * ω ^ 2) := by ring
      rw [this]
      exact mul_pos (by positivity) haω
    nlinarith

/-- **Unstable Below or At Threshold (1951, §2):**
Whenever `a² * ω² ≤ 2 * g * ℓ`, the inverted state `φ = π` is a **strict global maximum** of
`V_eff` on `(-π, π)`: `V_eff(φ) < V_eff(π)` for every `φ ∈ (-π, π)` (including at the critical
pitchfork threshold `a² * ω² = 2 * g * ℓ`). -/
theorem kapitza_inverted_strict_local_max (m ℓ g a ω φ : ℝ)
    (hm : 0 < m) (hℓ : 0 < ℓ) (hg : 0 < g)
    (hbelow : a ^ 2 * ω ^ 2 ≤ 2 * g * ℓ)
    (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi) :
    kapitzaEffPot m ℓ g a ω φ < kapitzaEffPot m ℓ g a ω Real.pi := by
  have hcos_gt : -1 < Real.cos φ := by
    rcases le_or_gt 0 φ with hnonneg | hneg
    · have := Real.strictAntiOn_cos ⟨hnonneg, hφ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hφ.2
      rwa [Real.cos_pi] at this
    · have h1 : 0 ≤ -φ := by linarith
      have h2 : -φ < Real.pi := by linarith [hφ.1]
      have := Real.strictAntiOn_cos ⟨h1, h2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ h2
      rwa [Real.cos_pi, Real.cos_neg] at this
  have hsub := kapitzaEffPot_sub_pi m ℓ g a ω φ
  have h1 : 0 < (1 / 4) * m * (1 + Real.cos φ) := by
    have : 0 < 1 + Real.cos φ := by linarith
    positivity
  have h2 : a ^ 2 * ω ^ 2 * (1 - Real.cos φ) - 4 * g * ℓ < 0 := by
    have hlt2 : 1 - Real.cos φ < 2 := by linarith
    rcases eq_or_lt_of_le (show 0 ≤ a ^ 2 * ω ^ 2 by positivity) with hzero | hpos
    · rw [← hzero]; linarith [mul_pos hg hℓ]
    · have : a ^ 2 * ω ^ 2 * (1 - Real.cos φ) < a ^ 2 * ω ^ 2 * 2 :=
        mul_lt_mul_of_pos_left hlt2 hpos
      linarith
  have hneg : (1 / 4) * m * (1 + Real.cos φ) *
      (a ^ 2 * ω ^ 2 * (1 - Real.cos φ) - 4 * g * ℓ) < 0 :=
    mul_neg_of_pos_of_neg h1 h2
  linarith

/-- **Exact Small-Oscillation Frequencies (1951, §2):**
In the averaged pendulum equation `m ℓ² φ'' = -V_eff'(φ)`:
- About the downward equilibrium `φ = 0`:
  `Ω_0² = V_eff''(0) / (m ℓ²) = g / ℓ + a² ω² / (2 ℓ²) > 0`.
- About the dynamically stabilized inverted equilibrium `φ = π` (`a² ω² > 2 g ℓ`):
  `Ω_π² = V_eff''(π) / (m ℓ²) = a² ω² / (2 ℓ²) - g / ℓ > 0`. -/
theorem kapitza_small_oscillation_freq (m ℓ g a ω : ℝ)
    (hm : 0 < m) (hℓ : 0 < ℓ) (hg : 0 < g) :
    kapitzaEffPotSecondDeriv m ℓ g a ω 0 / (m * ℓ ^ 2) =
      g / ℓ + a ^ 2 * ω ^ 2 / (2 * ℓ ^ 2) ∧
    0 < g / ℓ + a ^ 2 * ω ^ 2 / (2 * ℓ ^ 2) ∧
    kapitzaEffPotSecondDeriv m ℓ g a ω Real.pi / (m * ℓ ^ 2) =
      a ^ 2 * ω ^ 2 / (2 * ℓ ^ 2) - g / ℓ ∧
    (2 * g * ℓ < a ^ 2 * ω ^ 2 ↔ 0 < a ^ 2 * ω ^ 2 / (2 * ℓ ^ 2) - g / ℓ) := by
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hℓ_ne : ℓ ≠ 0 := ne_of_gt hℓ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(kapitza_downward_always_stable m ℓ g a ω hm hℓ hg).1]
    field_simp [hm_ne, hℓ_ne]
  · positivity
  · rw [kapitzaEffPotSecondDeriv_pi]
    field_simp [hm_ne, hℓ_ne]
  · have hrew : a ^ 2 * ω ^ 2 / (2 * ℓ ^ 2) - g / ℓ =
        (a ^ 2 * ω ^ 2 - 2 * g * ℓ) / (2 * ℓ ^ 2) := by
      field_simp [hℓ_ne]
    rw [hrew, div_pos_iff_of_pos_right (by positivity)]
    constructor <;> intro h <;> linarith

/-! ### Section 4: Nonlinear Lyapunov Stability & Energy-Trapping Basin -/

/-- Averaged Kapitza Hamiltonian:
`H(φ, φ') = (1 / 2) * m * ℓ² * φ'² + V_eff(φ)`. -/
def kapitzaHam (m ℓ g a ω φ φ' : ℝ) : ℝ :=
  (1 / 2) * m * ℓ ^ 2 * φ' ^ 2 + kapitzaEffPot m ℓ g a ω φ

/-- Exact time derivative of the averaged Kapitza Hamiltonian vanishes along solutions of
`m * ℓ² * φ''(t) = -V_eff'(φ(t))`. -/
lemma kapitzaHam_hasDerivAt_zero (m ℓ g a ω : ℝ) (φ φ' φ'' : ℝ → ℝ) (t : ℝ)
    (hφ : HasDerivAt φ (φ' t) t) (hφ' : HasDerivAt φ' (φ'' t) t)
    (hode : m * ℓ ^ 2 * φ'' t = -kapitzaEffPotDeriv m ℓ g a ω (φ t)) :
    HasDerivAt (fun s => kapitzaHam m ℓ g a ω (φ s) (φ' s)) 0 t := by
  unfold kapitzaHam
  have hkin : HasDerivAt (fun s => (1 / 2) * m * ℓ ^ 2 * (φ' s) ^ 2)
      ((1 / 2) * m * ℓ ^ 2 * (2 * φ' t * φ'' t)) t := by
    have hsq : HasDerivAt (fun s => (φ' s) ^ 2) (2 * φ' t * φ'' t) t := by
      convert hφ'.pow 2 using 1
      ring
    exact hsq.const_mul ((1 / 2) * m * ℓ ^ 2)
  have hpot : HasDerivAt (fun s => kapitzaEffPot m ℓ g a ω (φ s))
      (kapitzaEffPotDeriv m ℓ g a ω (φ t) * φ' t) t :=
    (kapitzaEffPot_deriv m ℓ g a ω (φ t)).comp t hφ
  convert hkin.add hpot using 1
  symm
  calc
    (1 / 2) * m * ℓ ^ 2 * (2 * φ' t * φ'' t) + kapitzaEffPotDeriv m ℓ g a ω (φ t) * φ' t
        = (m * ℓ ^ 2 * φ'' t + kapitzaEffPotDeriv m ℓ g a ω (φ t)) * φ' t := by ring
    _ = 0 := by rw [hode]; ring

/-- **Exact Conservation of the Averaged Kapitza Hamiltonian:**
Every global solution `(φ, φ')` of the averaged Kapitza equation `m ℓ² φ'' = -V_eff'(φ)`
conserves `H(φ(t), φ'(t)) = H(φ(0), φ'(0))` for all `t ∈ ℝ`. -/
theorem kapitzaHam_conserved (m ℓ g a ω : ℝ) (φ φ' φ'' : ℝ → ℝ)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hode : ∀ t, m * ℓ ^ 2 * φ'' t = -kapitzaEffPotDeriv m ℓ g a ω (φ t))
    (t : ℝ) :
    kapitzaHam m ℓ g a ω (φ t) (φ' t) = kapitzaHam m ℓ g a ω (φ 0) (φ' 0) := by
  have hderiv : ∀ s : ℝ, deriv (fun u => kapitzaHam m ℓ g a ω (φ u) (φ' u)) s = 0 := fun s =>
    (kapitzaHam_hasDerivAt_zero m ℓ g a ω φ φ' φ'' s (hφ s) (hφ' s) (hode s)).deriv
  have hdiff : Differentiable ℝ (fun u => kapitzaHam m ℓ g a ω (φ u) (φ' u)) := fun s =>
    (kapitzaHam_hasDerivAt_zero m ℓ g a ω φ φ' φ'' s (hφ s) (hφ' s) (hode s)).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff hderiv t 0

/-- Intermediate-value helper: a continuous curve starting inside `(α, β)` that exits `(α, β)`
at some time `t ∈ ℝ` must hit either `α` or `β` at some intermediate time `s`. -/
lemma continuous_hit_boundary_of_not_mem_Ioo {f : ℝ → ℝ} {α β t : ℝ}
    (hf : Continuous f) (h0 : f 0 ∈ Set.Ioo α β) (ht : f t ∉ Set.Ioo α β) :
    ∃ s : ℝ, f s = α ∨ f s = β := by
  have hor : f t ≤ α ∨ β ≤ f t := by
    by_contra h
    push Not at h
    exact ht h
  rcases hor with hle | hge
  · rcases le_total 0 t with h0t | ht0
    · obtain ⟨s, _, hs⟩ :=
        intermediate_value_Icc' h0t hf.continuousOn ⟨hle, h0.1.le⟩
      exact ⟨s, Or.inl hs⟩
    · obtain ⟨s, _, hs⟩ :=
        intermediate_value_Icc ht0 hf.continuousOn ⟨hle, h0.1.le⟩
      exact ⟨s, Or.inl hs⟩
  · rcases le_total 0 t with h0t | ht0
    · obtain ⟨s, _, hs⟩ :=
        intermediate_value_Icc h0t hf.continuousOn ⟨h0.2.le, hge⟩
      exact ⟨s, Or.inr hs⟩
    · obtain ⟨s, _, hs⟩ :=
        intermediate_value_Icc' ht0 hf.continuousOn ⟨h0.2.le, hge⟩
      exact ⟨s, Or.inr hs⟩

/-- **Explicit Basin-of-Attraction Energy Trapping Theorem:**
Above Kapitza's threshold (`a² * ω² > 2 * g * ℓ`), any solution `(φ, φ')` of the averaged Kapitza
equation starting inside the inverted basin `(φ_*, 2π - φ_*)` with total energy strictly below
the saddle energy `V_eff(φ_*)` remains trapped inside `(φ_*, 2π - φ_*)` for ALL `t ∈ ℝ`
(the inverted pendulum never falls down!). -/
theorem kapitza_inverted_trapping_basin (m ℓ g a ω : ℝ)
    (hm : 0 < m) (hℓ : 0 < ℓ) (hg : 0 < g)
    (hthresh : 2 * g * ℓ < a ^ 2 * ω ^ 2)
    (φ φ' φ'' : ℝ → ℝ)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hode : ∀ t, m * ℓ ^ 2 * φ'' t = -kapitzaEffPotDeriv m ℓ g a ω (φ t))
    (hinit_pos : φ 0 ∈ Set.Ioo (kapitzaSaddleAngle ℓ g a ω)
      (2 * Real.pi - kapitzaSaddleAngle ℓ g a ω))
    (hinit_energy : kapitzaHam m ℓ g a ω (φ 0) (φ' 0) <
      kapitzaEffPot m ℓ g a ω (kapitzaSaddleAngle ℓ g a ω)) :
    ∀ t : ℝ,
      φ t ∈ Set.Ioo (kapitzaSaddleAngle ℓ g a ω) (2 * Real.pi - kapitzaSaddleAngle ℓ g a ω) ∧
      Real.pi / 2 < φ t ∧ φ t < 3 * Real.pi / 2 := by
  have hφs_mem := kapitzaSaddleAngle_mem_Ioo ℓ g a ω hℓ hg hthresh
  intro t
  have hmem : φ t ∈ Set.Ioo (kapitzaSaddleAngle ℓ g a ω)
      (2 * Real.pi - kapitzaSaddleAngle ℓ g a ω) := by
    by_contra hnot
    have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt
    obtain ⟨s, hs⟩ := continuous_hit_boundary_of_not_mem_Ioo hcont hinit_pos hnot
    have hVs : kapitzaEffPot m ℓ g a ω (φ s) =
        kapitzaEffPot m ℓ g a ω (kapitzaSaddleAngle ℓ g a ω) := by
      rcases hs with h1 | h2
      · rw [h1]
      · rw [h2, kapitzaEffPot_two_pi_sub]
    have hkin_nonneg : 0 ≤ (1 / 2) * m * ℓ ^ 2 * (φ' s) ^ 2 := by positivity
    have hcons := kapitzaHam_conserved m ℓ g a ω φ φ' φ'' hφ hφ' hode s
    have hle : kapitzaEffPot m ℓ g a ω (kapitzaSaddleAngle ℓ g a ω) ≤
        kapitzaHam m ℓ g a ω (φ s) (φ' s) := by
      unfold kapitzaHam
      linarith
    linarith
  exact ⟨hmem, by linarith [hmem.1, hφs_mem.1], by linarith [hmem.2, hφs_mem.1]⟩

/-- **Nonlinear ε–δ Lyapunov Stability of the Inverted Equilibrium (1951, §2):**
Whenever `a² * ω² > 2 * g * ℓ`, the inverted state `(φ, φ') = (π, 0)` is nonlinearly Lyapunov
stable in the averaged Kapitza Hamiltonian system: for every `ε > 0`, there exists `δ > 0` such
that every solution starting with `|φ(0) - π| < δ` and `|φ'(0)| < δ` satisfies
`|φ(t) - π| < ε` and `|φ'(t)| < ε` for ALL `t ∈ ℝ`. -/
theorem kapitza_inverted_lyapunov_stable (m ℓ g a ω : ℝ)
    (hm : 0 < m) (hℓ : 0 < ℓ) (hg : 0 < g)
    (hthresh : 2 * g * ℓ < a ^ 2 * ω ^ 2) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ (φ φ' φ'' : ℝ → ℝ),
        (∀ t, HasDerivAt φ (φ' t) t) →
        (∀ t, HasDerivAt φ' (φ'' t) t) →
        (∀ t, m * ℓ ^ 2 * φ'' t = -kapitzaEffPotDeriv m ℓ g a ω (φ t)) →
        |φ 0 - Real.pi| < δ → |φ' 0| < δ →
        ∀ t : ℝ, |φ t - Real.pi| < ε ∧ |φ' t| < ε := by
  intro ε hε
  set φs := kapitzaSaddleAngle ℓ g a ω
  have hφs_mem := kapitzaSaddleAngle_mem_Ioo ℓ g a ω hℓ hg hthresh
  set r : ℝ := min ε (Real.pi - φs)
  have hr_pos : 0 < r := lt_min hε (by linarith [hφs_mem.2])
  have hr_le_ε : r ≤ ε := min_le_left _ _
  have hr_le_gap : r ≤ Real.pi - φs := min_le_right _ _
  -- Boundary potential barrier ΔE = V_eff(π - r) - V_eff(π) > 0
  have hcos_bdry_le : Real.cos (Real.pi - r) ≤ -2 * g * ℓ / (a ^ 2 * ω ^ 2) := by
    have hφs_le : φs ≤ Real.pi - r := by linarith
    have hφs_nonneg : 0 ≤ φs := by linarith [Real.pi_pos, hφs_mem.1]
    have hlt_pi : Real.pi - r < Real.pi := by linarith
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨hφs_nonneg, hφs_mem.2.le⟩ ⟨by linarith, hlt_pi.le⟩ hφs_le
    rwa [cos_kapitzaSaddleAngle ℓ g a ω hℓ hg hthresh] at hanti
  have hcos_bdry_ne : Real.cos (Real.pi - r) ≠ -1 := by
    have hlt_pi : Real.pi - r < Real.pi := by linarith
    have h0_le : 0 ≤ Real.pi - r := by linarith [Real.pi_pos, hφs_mem.1]
    have hgt := Real.strictAntiOn_cos ⟨h0_le, hlt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt_pi
    rw [Real.cos_pi] at hgt
    exact ne_of_gt hgt
  set ΔE : ℝ := kapitzaEffPot m ℓ g a ω (Real.pi - r) - kapitzaEffPot m ℓ g a ω Real.pi
  have hΔE_pos : 0 < ΔE :=
    sub_pos.mpr (kapitza_inverted_strict_local_min m ℓ g a ω (Real.pi - r)
      hm hℓ hg hthresh hcos_bdry_ne hcos_bdry_le)
  set Ebound : ℝ := min ΔE ((1 / 2) * m * ℓ ^ 2 * ε ^ 2)
  have hEb_pos : 0 < Ebound := lt_min hΔE_pos (by positivity)
  -- Continuity of V_eff at π gives δ₁ > 0
  have hV_cont : ContinuousAt (kapitzaEffPot m ℓ g a ω) Real.pi :=
    (kapitzaEffPot_deriv m ℓ g a ω Real.pi).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hV_cont (Ebound / 2) (by linarith)
  set δ₂ : ℝ := Real.sqrt (Ebound / (m * ℓ ^ 2))
  have hδ₂_pos : 0 < δ₂ := Real.sqrt_pos.mpr (div_pos hEb_pos (by positivity))
  refine ⟨min (min δ₁ δ₂) r, lt_min (lt_min hδ₁_pos hδ₂_pos) hr_pos, ?_⟩
  intro φ φ' φ'' hφ hφ' hode hq0 hv0 t
  have hq0_δ₁ : |φ 0 - Real.pi| < δ₁ :=
    lt_of_lt_of_le hq0 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hv0_δ₂ : |φ' 0| < δ₂ :=
    lt_of_lt_of_le hv0 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hq0_r : |φ 0 - Real.pi| < r := lt_of_lt_of_le hq0 (min_le_right _ _)
  -- Total initial energy satisfies H(0) < V_eff(π) + Ebound
  have hV0_lt : kapitzaEffPot m ℓ g a ω (φ 0) - kapitzaEffPot m ℓ g a ω Real.pi < Ebound / 2 := by
    have hdist : dist (kapitzaEffPot m ℓ g a ω (φ 0)) (kapitzaEffPot m ℓ g a ω Real.pi) <
        Ebound / 2 := hδ₁ (by simpa [Real.dist_eq] using hq0_δ₁)
    rw [Real.dist_eq] at hdist
    exact lt_of_le_of_lt (le_abs_self _) hdist
  have hK0_lt : (1 / 2) * m * ℓ ^ 2 * (φ' 0) ^ 2 < Ebound / 2 := by
    have hv_sq : (φ' 0) ^ 2 < Ebound / (m * ℓ ^ 2) := by
      have habs : (φ' 0) ^ 2 = |φ' 0| ^ 2 := (sq_abs _).symm
      rw [habs]
      have h1 : |φ' 0| ^ 2 < δ₂ ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (φ' 0)]) hv0_δ₂
      rwa [Real.sq_sqrt (div_pos hEb_pos (by positivity)).le] at h1
    have hmℓ2 : 0 < m * ℓ ^ 2 := by positivity
    have hmul : m * ℓ ^ 2 * (φ' 0) ^ 2 < Ebound := by
      rwa [lt_div_iff₀' hmℓ2] at hv_sq
    linarith
  have hH0_lt : kapitzaHam m ℓ g a ω (φ 0) (φ' 0) <
      kapitzaEffPot m ℓ g a ω Real.pi + Ebound := by
    unfold kapitzaHam
    linarith
  -- Trajectory stays in (π - r, π + r) for all t ∈ ℝ
  have hφ_in : φ t ∈ Set.Ioo (Real.pi - r) (Real.pi + r) := by
    by_contra hnot
    have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt
    have h0_mem : φ 0 ∈ Set.Ioo (Real.pi - r) (Real.pi + r) := by
      rw [abs_lt] at hq0_r
      exact ⟨by linarith, by linarith⟩
    obtain ⟨s, hs⟩ := continuous_hit_boundary_of_not_mem_Ioo hcont h0_mem hnot
    have hVs : kapitzaEffPot m ℓ g a ω (φ s) = kapitzaEffPot m ℓ g a ω (Real.pi - r) := by
      rcases hs with h1 | h2
      · rw [h1]
      · rw [h2, show Real.pi + r = 2 * Real.pi - (Real.pi - r) by ring,
          kapitzaEffPot_two_pi_sub]
    have hkin_nonneg : 0 ≤ (1 / 2) * m * ℓ ^ 2 * (φ' s) ^ 2 := by positivity
    have hcons := kapitzaHam_conserved m ℓ g a ω φ φ' φ'' hφ hφ' hode s
    have hEb_le_ΔE : Ebound ≤ ΔE := min_le_left _ _
    have hle : kapitzaEffPot m ℓ g a ω (Real.pi - r) ≤
        kapitzaHam m ℓ g a ω (φ s) (φ' s) := by
      unfold kapitzaHam
      linarith
    linarith
  have hqt : |φ t - Real.pi| < ε := by
    rw [abs_lt]
    exact ⟨by linarith [hφ_in.1], by linarith [hφ_in.2]⟩
  -- Velocity bound from V_eff(φ(t)) ≥ V_eff(π) inside the inverted basin
  have hVt_ge : kapitzaEffPot m ℓ g a ω Real.pi ≤ kapitzaEffPot m ℓ g a ω (φ t) := by
    rcases eq_or_ne (φ t) Real.pi with heq | hne
    · rw [heq]
    · have hmem_basin : φ t ∈ Set.Ioo φs (2 * Real.pi - φs) :=
        ⟨by linarith [hφ_in.1], by linarith [hφ_in.2]⟩
      exact (kapitza_inverted_strict_min_on_basin m ℓ g a ω (φ t)
        hm hℓ hg hthresh hmem_basin hne).1.le
  have hvt : |φ' t| < ε := by
    have hcons := kapitzaHam_conserved m ℓ g a ω φ φ' φ'' hφ hφ' hode t
    have hEb_le_kin : Ebound ≤ (1 / 2) * m * ℓ ^ 2 * ε ^ 2 := min_le_right _ _
    have hkin_lt : (1 / 2) * m * ℓ ^ 2 * (φ' t) ^ 2 < (1 / 2) * m * ℓ ^ 2 * ε ^ 2 := by
      unfold kapitzaHam at hcons
      linarith
    have hsq_lt : (φ' t) ^ 2 < ε ^ 2 :=
      lt_of_mul_lt_mul_left hkin_lt (by positivity : (0 : ℝ) ≤ (1 / 2) * m * ℓ ^ 2)
    rw [← sq_abs (φ' t)] at hsq_lt
    nlinarith [abs_nonneg (φ' t)]
  exact ⟨hqt, hvt⟩

/-! ### Section 5: Exact Parametric Resonance / Mathieu Linearization Link -/

/-- Exact nonlinear restoring term in the inverted-offset equation `θ(t) = π + δ(t)`:
`F(t, δ) = (-g / ℓ + (a * ω² / ℓ) * cos (ω * t)) * sin δ`. -/
def kapitzaInvertedRestoring (ℓ g a ω t δ : ℝ) : ℝ :=
  (-g / ℓ + (a * ω ^ 2 / ℓ) * Real.cos (ω * t)) * Real.sin δ

/-- **Kapitza (1951): Exact Mathieu Linearization About the Inverted Equilibrium.**
1. Writing `θ(t) = π + δ(t)`, the exact unaveraged driven pendulum ODE
   `ℓ * θ''(t) + (g - a * ω² * cos (ω * t)) * sin (θ t) = 0` is literally equivalent to
   `δ''(t) + (-g / ℓ + (a * ω² / ℓ) * cos (ω * t)) * sin (δ t) = 0`.
2. Linearizing the restoring force `F(t, δ)` at `δ = 0` via `HasDerivAt` gives the exact
   Mathieu coefficient `-g / ℓ + (a * ω² / ℓ) * cos (ω * t)`, yielding the linearized
   **Mathieu equation** `δ''(t) + (-g / ℓ + (a * ω² / ℓ) * cos (ω * t)) * δ(t) = 0`. -/
theorem kapitza_mathieu_linearization (ℓ g a ω t δ δ'' : ℝ) (hℓ : 0 < ℓ) :
    (ℓ * δ'' + (g - a * ω ^ 2 * Real.cos (ω * t)) * Real.sin (Real.pi + δ) = 0 ↔
      δ'' + kapitzaInvertedRestoring ℓ g a ω t δ = 0) ∧
    HasDerivAt (fun x => kapitzaInvertedRestoring ℓ g a ω t x)
      (-g / ℓ + (a * ω ^ 2 / ℓ) * Real.cos (ω * t)) 0 := by
  have hℓ_ne : ℓ ≠ 0 := ne_of_gt hℓ
  constructor
  · unfold kapitzaInvertedRestoring
    rw [add_comm Real.pi δ, Real.sin_add_pi]
    have hfact : ℓ * δ'' + (g - a * ω ^ 2 * Real.cos (ω * t)) * -Real.sin δ =
        ℓ * (δ'' + (-g / ℓ + a * ω ^ 2 / ℓ * Real.cos (ω * t)) * Real.sin δ) := by
      field_simp [hℓ_ne]
      ring
    rw [hfact, mul_eq_zero]
    simp [hℓ_ne]
  · unfold kapitzaInvertedRestoring
    have h := (Real.hasDerivAt_sin 0).const_mul (-g / ℓ + (a * ω ^ 2 / ℓ) * Real.cos (ω * t))
    simpa [Real.cos_zero] using h

/-- Standard canonical Mathieu parameter `α_M = -4 * g / (ℓ * ω²)` under `τ = ω * t / 2`. -/
def mathieuAlpha (ℓ g ω : ℝ) : ℝ :=
  -4 * g / (ℓ * ω ^ 2)

/-- Standard canonical Mathieu parameter `q_M = -2 * a / ℓ` under `τ = ω * t / 2`. -/
def mathieuQ (ℓ a : ℝ) : ℝ :=
  -2 * a / ℓ

/-- **Canonical Mathieu Equation Under Time Rescaling `τ = ω * t / 2`:**
Setting `u(τ) = δ(2 * τ / ω)`, the linearized inverted-pendulum ODE
`δ''(t) + (-g / ℓ + (a * ω² / ℓ) * cos (ω * t)) * δ(t) = 0` at `t = 2 * τ / ω` is equivalent to
the canonical Mathieu equation
`u''(τ) + (α_M - 2 * q_M * cos (2 * τ)) * u(τ) = 0`. -/
theorem kapitza_mathieu_canonical_form (ℓ g a ω : ℝ) (hℓ : 0 < ℓ) (hω : 0 < ω)
    (δ δ' δ'' : ℝ → ℝ) (τ : ℝ)
    (hδ : ∀ s, HasDerivAt δ (δ' s) s)
    (hδ' : ∀ s, HasDerivAt δ' (δ'' s) s) :
    let u : ℝ → ℝ := fun s => δ (2 * s / ω)
    let u' : ℝ → ℝ := fun s => (2 / ω) * δ' (2 * s / ω)
    let u'' : ℝ → ℝ := fun s => (4 / ω ^ 2) * δ'' (2 * s / ω)
    HasDerivAt u (u' τ) τ ∧
    HasDerivAt u' (u'' τ) τ ∧
    (δ'' (2 * τ / ω) + (-g / ℓ + (a * ω ^ 2 / ℓ) * Real.cos (ω * (2 * τ / ω))) * δ (2 * τ / ω) = 0 ↔
      u'' τ + (mathieuAlpha ℓ g ω - 2 * mathieuQ ℓ a * Real.cos (2 * τ)) * u τ = 0) := by
  have hℓ_ne : ℓ ≠ 0 := ne_of_gt hℓ
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  have hscale : HasDerivAt (fun s => 2 * s / ω) (2 / ω) τ := by
    have h1 : HasDerivAt (fun s => 2 * s) 2 τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
    exact h1.div_const ω
  have hu : HasDerivAt (fun s => δ (2 * s / ω)) ((2 / ω) * δ' (2 * τ / ω)) τ := by
    have hcomp : HasDerivAt (fun s => δ (2 * s / ω)) (δ' (2 * τ / ω) * (2 / ω)) τ :=
      (hδ (2 * τ / ω)).comp τ hscale
    convert hcomp using 1
    ring
  have hu' : HasDerivAt (fun s => (2 / ω) * δ' (2 * s / ω))
      ((4 / ω ^ 2) * δ'' (2 * τ / ω)) τ := by
    have hcomp : HasDerivAt (fun s => δ' (2 * s / ω)) (δ'' (2 * τ / ω) * (2 / ω)) τ :=
      (hδ' (2 * τ / ω)).comp τ hscale
    convert hcomp.const_mul (2 / ω) using 1
    ring
  refine ⟨hu, hu', ?_⟩
  unfold mathieuAlpha mathieuQ
  have harg : ω * (2 * τ / ω) = 2 * τ := by field_simp [hω_ne]
  rw [harg]
  have hfact :
      (4 / ω ^ 2) * δ'' (2 * τ / ω) +
        (-4 * g / (ℓ * ω ^ 2) - 2 * (-2 * a / ℓ) * Real.cos (2 * τ)) * δ (2 * τ / ω) =
      (4 / ω ^ 2) *
        (δ'' (2 * τ / ω) + (-g / ℓ + a * ω ^ 2 / ℓ * Real.cos (2 * τ)) * δ (2 * τ / ω)) := by
    field_simp [hℓ_ne, hω_ne]
    ring
  rw [hfact, mul_eq_zero]
  have h4 : (4 : ℝ) / ω ^ 2 ≠ 0 := by positivity
  simp [h4]

/-- **Kapitza's Threshold Matches the Asymptotic Mathieu Stability Boundary:**
In canonical Mathieu parameters `(α_M, q_M)`, Kapitza's inverted-pendulum threshold
`a² * ω² > 2 * g * ℓ` is identically equivalent to the famous lower stability boundary
`α_M + q_M² / 2 > 0` of the Ince–Strutt Mathieu stability chart. -/
theorem kapitza_mathieu_boundary_iff (ℓ g a ω : ℝ) (hℓ : 0 < ℓ) (hω : 0 < ω) :
    0 < mathieuAlpha ℓ g ω + (mathieuQ ℓ a) ^ 2 / 2 ↔ 2 * g * ℓ < a ^ 2 * ω ^ 2 := by
  unfold mathieuAlpha mathieuQ
  have hℓ_ne : ℓ ≠ 0 := ne_of_gt hℓ
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  have heq : -4 * g / (ℓ * ω ^ 2) + (-2 * a / ℓ) ^ 2 / 2 =
      2 * (a ^ 2 * ω ^ 2 - 2 * g * ℓ) / (ℓ ^ 2 * ω ^ 2) := by
    field_simp [hℓ_ne, hω_ne]
    ring
  rw [heq, div_pos_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> linarith

end

end SovietLean.Kapitza1951
