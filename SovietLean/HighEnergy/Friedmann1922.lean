module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Calculus.Darboux
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Friedmann (1922), *Über die Krümmung des Raumes*

Entry: `entries/high-energy/1922-friedmann-kruemmung-des-raumes/`.

**Setting.** Friedmann looks for solutions of Einstein's equations with cosmological term,
(A), for incoherent matter at rest, (C), in a world whose space has constant positive curvature
that may depend on time. With time orthogonal to space and `M = 1` the line element is

  `dτ² = -(R(x₄)²/c²) (dx₁² + sin²x₁ dx₂² + sin²x₁ sin²x₂ dx₃²) + dx₄²`.   (D₃)

The field equations then reduce (§2, no. 2) to two ordinary differential equations for the
"radius of curvature" `R(t)` (Friedmann writes `t` for `x₄`, `R' = dR/dx₄`):

  `R'²/R² + 2RR''/R² + c²/R² - λ = 0`,          (4)  [(A) with `i = k = 1, 2, 3`]
  `3R'²/R² + 3c²/R² - λ = κ c² ρ`,              (5)  [(A) with `i = k = 4`]

and integrating (4) gives

  `(1/c²) (dR/dt)² = (A - R + (λ/(3c²)) R³) / R`,  `A` an arbitrary constant.   (6)

From (5) and (6), `ρ = 3A/(κR³)` (8), and with the total mass `M̄` of space, `A = κM̄/(6π²)` (9).
In §1 he recovers Einstein's static cylinder world, `λ = c²/R²`, `ρ = 2/(κR²)`, `M̄ = 4π²R/κ`.
In §2, nos. 3–6, he classifies the non-stationary worlds by the positive roots of
`A - x + (λ/(3c²)) x³ = 0`: the curves `y x³ - x + A = 0` (10) have their maximum at
`x = 3A/2, y = 4/(27A²)`, which gives the critical value `λ₁ = 4c²/(9A²)`. For `λ > λ₁` the
world is *monotonic of the first kind*; for `λ < 0` the radius oscillates between `0` and the
root `x₀ ∈ (0, A)`: the *periodic world*, with period `t_π` (14); for small `λ`, `t_π ≈ πA/c` (15).

**What is not formalized.** Mathlib has no Lorentzian geometry, so the reduction of Einstein's
equations (A)–(D₃) to (4), (5) is not formalized. We take (4), (5), (6) as Friedmann writes them,
as relations between the numbers `R, R', R''` at a time `t`, and prove what follows from them.
Lean reserves the letter `λ`, so the cosmological constant is called `lam`; `κ` is Einstein's
constant. Nothing is rescaled: `c`, `κ`, `λ`, `A` are kept as in the paper.

## Formal version

| Paper | Lean | Status |
|---|---|---|
| (4) ⇒ (6): `R R'² + c²R - (λ/3) R³` has derivative `0` | `energy_hasDerivAt` | proved |
| (4) ⇒ (6): the first integral, `= c²A` | `eq6_of_eq4` | proved |
| (6) ⇒ (4) where `R' ≠ 0` (the converse, "Da R' nicht = 0 ist") | `eq4_of_eq6` | proved |
| (5), (6) ⇒ (8): `ρ = 3A/(κR³)` | `density_eq` | proved |
| the volume of space is `2π²R³` (used for `M̄`) | `volume_of_space` | proved |
| (8) ⇒ (9): `A = κM̄/(6π²)`; `A > 0` iff `M̄ > 0` | `A_eq_mass`, `A_pos_iff` | proved |
| §2.1: static world: (4) with `R' = R'' = 0` iff `λ = c²/R²` | `static_eq4_iff` | proved |
| §2.1: then `ρ = 2/(κR²)`, `M̄ = 4π²R/κ` (Einstein) | `static_density`, `static_mass` | proved |
| (10): `(x - A)/x³ ≤ 4/(27A²)` | `cubic_max` | proved |
| (10): equality only at `x = 3A/2` | `cubic_max_eq_iff` | proved |
| §2.4: for `λ > λ₁` the radicand of (7) has no positive root | `radicand_pos` | proved |
| §2.4: hence the world is monotonic (`R` strictly monotone) | `monotonic_world` | proved |
| §2.3: for `λ < 0` there is a root `x₀ ∈ (0, A)` | `exists_root_of_neg` | proved |
| §2.6, `λ = 0`: an explicit periodic solution of (6) (cycloid) | `periodicWorld_eq6` | proved |
| ... `R = 0` at `t = 0` | `periodicWorld_zero` | proved |
| ... `R = 0` again at `t = πA/c`, (15) | `periodicWorld_period` | proved |
| ... maximum `A` at `t = πA/(2c)` | `periodicWorld_half` | proved |
| ... period `πA/c`, (15) | `periodicWorld_periodic` | proved |
| ... `0 ≤ R ≤ A` | `periodicWorld_le` | proved |
| §2.3: unique roots `Θ(λ, A) ∈ (0, 3A/2)` and `ϑ(λ, A) ∈ (3A/2, ∞)` | `existsUnique_thetaRoot`, `existsUnique_varthetaRoot`, `existsUnique_pos_root_of_neg` | proved |
| §2.3: `Θ(λ, A)` strictly increasing in `λ` and `A` | `thetaRoot_strictMono_lam`, `thetaRoot_strictMono_A` | proved |
| §2.3: `ϑ(λ, A)` strictly decreasing in `λ` and `A` | `varthetaRoot_strictAnti_lam`, `varthetaRoot_strictAnti_A` | proved |
| (14), `λ = 0`: `√(x/(A - x))` integrable on `(0, A)`, integral `πA/2`, `(2/c)∫ = πA/c` | `period_integral_zero_integrableOn`, `period_integral_zero_Ioo`, `eq14_zero`, `periodicWorld_friedmann_eq` | proved |
| (12), §2.4: `t'` strictly increasing in `R₀`, decreasing in `A` and `λ` | `creationTime_strictMono_R0`, `creationTime_strictAnti_A`, `creationTime_strictAnti_lam` | proved |
| (12), §2.4: finite bound if `A > 2R₀/3`; `t'(λ) → +∞` as `λ → λ₁⁺` if `A ≤ 2R₀/3` | `creationTime_le_critical_of_lt`, `creationTime_tendsto_atTop` | proved |
| (14), §2.6: finite positive period `t_π` for every `λ < λ₁` (`= πA/c` at `λ = 0`) | `timeIntegrand_integrableOn_thetaRoot`, `halfPeriod_pos`, `worldPeriod_zero_eq` | proved |
| §2.6: continuous periodic solution `R(t)` of (6) for every `λ < λ₁` (in particular every `λ < 0`) | `generalPeriodicWorld_eq6`, `generalPeriodicWorld_periodic`, `generalPeriodicWorld_bounds`, `periodic_world_of_neg` | proved |

Notes on matching the source.

* (4), (5), (6) are stated as Friedmann prints them, with divisions. Hypotheses `R ≠ 0`,
  `c ≠ 0`, `κ ≠ 0` are made explicit where the paper divides by these quantities.
* Derivatives are `HasDerivAt`: `R'` is the derivative of `R`, `R''` that of `R'`. The first
  integral is proved on a closed time interval on which `R ≠ 0`.
* The total mass is *defined* as `M̄ = 2π²R³ρ`, density times the volume of space; that this
  volume is `2π²R³` for the metric (D₃) (spatial line element `R²(dx₁² + ...)` in the units of
  `ds`) is proved separately as an iterated integral over Friedmann's coordinate ranges (§1.4).
* For `λ = 0` Friedmann writes no closed form; the solution of (7) is the cycloid
  `R = (A/2)(1 - cos η)`, `t = (A/(2c))(η - sin η)`. We define `R(t)` by inverting
  `η ↦ η - sin η` and prove (6) at every `t` with `R(t) ≠ 0`. Its period `πA/c` is exactly
  Friedmann's (15); we also evaluate the improper integral (14) directly via the substitution
  `x = A sin² θ` on `(0, π/2)`, showing `(2/c) ∫₀^A √(x/(A - x)) dx = πA/c`.
* In §2.3, Friedmann reads the monotonicity of the positive roots `Θ(λ, A)` and `ϑ(λ, A)` from
  the graph of the cubic family (10), `y = (x - A)/x³`. We formalize this directly via the
  strict monotonicity of `x ↦ (x - A)/x³` on `(0, 3A/2]` and `[3A/2, ∞)`.
* In §2.4, the creation time (12) is formalized as `creationTime c lam A R₀`. For `A ≤ 2R₀/3`,
  factoring the radicand around the double root `x₀ = 3A/2` at `λ = λ₁ = 4c²/(9A²)` yields a
  logarithmic lower bound proving `creationTime c lam A R₀ → +∞` as `λ → λ₁⁺`.
* In §2.6, for every `λ < λ₁` (in particular every `λ < 0`), factoring the radicand as
  `(x₀ - x) Q(x)` with `Q` uniformly positive on `[0, x₀]` shows that the improper half-period
  integral `t_half` is finite and positive. Inverting the ascent-time map `r ↦ (1/c)∫₀^r` on
  `[0, x₀]` and extending symmetrically and periodically gives a continuous periodic scale factor
  `generalPeriodicWorld c lam A` with period `t_π = 2 t_half` (14) solving (6) at every `t`
  where `R(t) ≠ 0`, including the smooth turning points `R(t) = x₀` where `R'(t) = 0`.
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace SovietLean.Friedmann1922

/-! ### The equations (4), (5), (6) -/

/-- Eq. (4): `R'²/R² + 2RR''/R² + c²/R² - λ = 0`, the equations (A) with `i = k = 1, 2, 3`. -/
def eq4 (c lam R R' R'' : ℝ) : Prop :=
  R' ^ 2 / R ^ 2 + 2 * R * R'' / R ^ 2 + c ^ 2 / R ^ 2 - lam = 0

/-- Eq. (5): `3R'²/R² + 3c²/R² - λ = κc²ρ`, the equation (A) with `i = k = 4`. -/
def eq5 (κ c lam ρ R R' : ℝ) : Prop :=
  3 * R' ^ 2 / R ^ 2 + 3 * c ^ 2 / R ^ 2 - lam = κ * c ^ 2 * ρ

/-- Eq. (6): `(1/c²)(dR/dt)² = (A - R + (λ/(3c²)) R³)/R`. -/
def eq6 (c lam A R R' : ℝ) : Prop :=
  1 / c ^ 2 * R' ^ 2 = (A - R + lam / (3 * c ^ 2) * R ^ 3) / R

/-- The quantity `R R'² + c² R - (λ/3) R³`, which (4) keeps constant; it equals `c² A`. -/
noncomputable def energy (c lam : ℝ) (R R' : ℝ → ℝ) (s : ℝ) : ℝ :=
  R s * R' s ^ 2 + c ^ 2 * R s - lam / 3 * R s ^ 3

/-- Along a solution of (4), the quantity `R R'² + c²R - (λ/3)R³` has derivative zero. -/
theorem energy_hasDerivAt {R R' : ℝ → ℝ} {R'' c lam t : ℝ}
    (h1 : HasDerivAt R (R' t) t) (h2 : HasDerivAt R' R'' t) (hR : R t ≠ 0)
    (h4 : eq4 c lam (R t) (R' t) R'') :
    HasDerivAt (energy c lam R R') 0 t := by
  have h := ((h1.mul (h2.pow 2)).add (h1.const_mul (c ^ 2))).sub ((h1.pow 3).const_mul (lam / 3))
  unfold energy
  convert h using 1
  unfold eq4 at h4
  field_simp at h4
  simp only [Pi.pow_apply]
  push_cast
  linear_combination (-(R' t)) * h4

/-- (4) ⇒ (6), "die Integration der Gleichung (4)": on a time interval where `R ≠ 0`, every
solution of (4) satisfies (6) with the constant `A = (R R'² + c²R - (λ/3)R³)/c²`. -/
theorem eq6_of_eq4 {R R' R'' : ℝ → ℝ} {c lam a b : ℝ} (hc : c ≠ 0)
    (hR : ∀ s ∈ Icc a b, R s ≠ 0)
    (h1 : ∀ s ∈ Icc a b, HasDerivAt R (R' s) s)
    (h2 : ∀ s ∈ Icc a b, HasDerivAt R' (R'' s) s)
    (h4 : ∀ s ∈ Icc a b, eq4 c lam (R s) (R' s) (R'' s)) :
    ∀ s ∈ Icc a b, eq6 c lam (energy c lam R R' a / c ^ 2) (R s) (R' s) := by
  have hd : ∀ s ∈ Icc a b, HasDerivAt (energy c lam R R') 0 s := fun s hs ↦
    energy_hasDerivAt (h1 s hs) (h2 s hs) (hR s hs) (h4 s hs)
  have hconst := constant_of_has_deriv_right_zero
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
  intro s hs
  have hE := hconst s hs
  have hRs := hR s hs
  unfold eq6
  rw [← hE]
  unfold energy
  field_simp
  ring

/-- (6) ⇒ (4) where `R' ≠ 0`: differentiating (6) gives back (4). This is why Friedmann notes
`R' ≠ 0` before integrating. -/
theorem eq4_of_eq6 {R R' : ℝ → ℝ} {R'' c lam A t : ℝ} (hc : c ≠ 0) (hR' : R' t ≠ 0)
    (h1 : HasDerivAt R (R' t) t) (h2 : HasDerivAt R' R'' t)
    (h6 : ∀ᶠ s in 𝓝 t, R s ≠ 0 ∧ eq6 c lam A (R s) (R' s)) :
    eq4 c lam (R t) (R' t) R'' := by
  have hRt : R t ≠ 0 := h6.self_of_nhds.1
  -- (6) in polynomial form: `R R'² = c²A - c²R + (λ/3) R³` near `t`
  have hev : (fun s ↦ c ^ 2 * A - c ^ 2 * R s + lam / 3 * R s ^ 3) =ᶠ[𝓝 t]
      fun s ↦ R s * R' s ^ 2 := by
    filter_upwards [h6] with s ⟨hs, h⟩
    unfold eq6 at h
    field_simp at h
    linear_combination (-1 / 3 : ℝ) * h
  have hL := h1.mul (h2.pow 2)
  have hRhs := (((hasDerivAt_const t (c ^ 2 * A)).sub (h1.const_mul (c ^ 2))).add
    ((h1.pow 3).const_mul (lam / 3))).congr_of_eventuallyEq hev.symm
  have huniq := hL.unique hRhs
  simp only [Pi.pow_apply] at huniq
  push_cast at huniq
  unfold eq4
  have hfac : R' t * (R' t ^ 2 + 2 * R t * R'' + c ^ 2 - lam * R t ^ 2) = 0 := by
    linear_combination huniq
  have h0 : R' t ^ 2 + 2 * R t * R'' + c ^ 2 - lam * R t ^ 2 = 0 :=
    (mul_eq_zero.1 hfac).resolve_left hR'
  field_simp
  linear_combination h0

/-! ### Density and mass, (8) and (9) -/

/-- (5), (6) ⇒ (8): `ρ = 3A/(κR³)`. -/
theorem density_eq {κ c lam ρ A R R' : ℝ} (hκ : κ ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0)
    (h5 : eq5 κ c lam ρ R R') (h6 : eq6 c lam A R R') : ρ = 3 * A / (κ * R ^ 3) := by
  unfold eq5 at h5
  unfold eq6 at h6
  field_simp at h5 h6
  have : R' ^ 2 = c ^ 2 * (A - R) / R + lam * R ^ 2 / 3 := by
    field_simp; linear_combination h6
  rw [this] at h5
  field_simp at h5
  have h7 : c ^ 2 * (κ * R ^ 3 * ρ - 3 * A) = 0 := by linear_combination (-1 : ℝ) * h5
  have h8 : κ * R ^ 3 * ρ - 3 * A = 0 := (mul_eq_zero.1 h7).resolve_left (by positivity)
  field_simp
  linear_combination h8

/-- The volume of space at radius `R`: with spatial line element
`R²(dx₁² + sin²x₁ dx₂² + sin²x₁ sin²x₂ dx₃²)` and Friedmann's ranges `x₁, x₂ ∈ (0, π)`,
`x₃ ∈ (0, 2π)` (§1.4), the volume element is `R³ sin²x₁ sin x₂`, and the volume is `2π²R³`. -/
theorem volume_of_space (R : ℝ) :
    ∫ x₁ in (0 : ℝ)..π, ∫ x₂ in (0 : ℝ)..π, ∫ _x₃ in (0 : ℝ)..(2 * π),
      R ^ 3 * sin x₁ ^ 2 * sin x₂ = 2 * π ^ 2 * R ^ 3 := by
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_sin_sq]
  simp
  ring

/-- The total mass of space, `M̄ = ρ · 2π²R³` (density times the volume of `volume_of_space`). -/
noncomputable def totalMass (R ρ : ℝ) : ℝ := 2 * π ^ 2 * R ^ 3 * ρ

/-- (8) ⇒ (9): `A = κM̄/(6π²)`. -/
theorem A_eq_mass {κ A R : ℝ} (hκ : κ ≠ 0) (hR : R ≠ 0) :
    A = κ * totalMass R (3 * A / (κ * R ^ 3)) / (6 * π ^ 2) := by
  unfold totalMass
  field_simp
  ring

/-- "Ist `M̄` positiv, so wird `A` auch positiv" (for `κ > 0`). -/
theorem A_pos_iff {κ A R : ℝ} (hκ : 0 < κ) (hR : R ≠ 0) :
    0 < A ↔ 0 < totalMass R (3 * A / (κ * R ^ 3)) := by
  have h := A_eq_mass (A := A) hκ.ne' hR
  constructor
  · intro hA
    by_contra hM
    push Not at hM
    have : κ * totalMass R (3 * A / (κ * R ^ 3)) / (6 * π ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hκ.le hM) (by positivity)
    linarith
  · intro hM
    rw [h]
    positivity

/-! ### The static world (§2, no. 1): Einstein's cylinder world -/

/-- A constant radius solves (4) iff `λ = c²/R²`. -/
theorem static_eq4_iff {c lam R : ℝ} : eq4 c lam R 0 0 ↔ lam = c ^ 2 / R ^ 2 := by
  unfold eq4
  constructor <;> intro h <;> simp at * <;> linarith

/-- Einstein's density `ρ = 2/(κR²)` from (5) in the static world. -/
theorem static_density {κ c lam ρ R : ℝ} (hκ : κ ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0)
    (hlam : lam = c ^ 2 / R ^ 2) (h5 : eq5 κ c lam ρ R 0) : ρ = 2 / (κ * R ^ 2) := by
  unfold eq5 at h5
  subst hlam
  field_simp at h5
  have h7 : c ^ 2 * (κ * R ^ 2 * ρ - 2) = 0 := by linear_combination (-1 : ℝ) * h5
  have h8 : κ * R ^ 2 * ρ - 2 = 0 := (mul_eq_zero.1 h7).resolve_left (by positivity)
  field_simp
  linear_combination h8

/-- Einstein's total mass `M̄ = 4π²R/κ` of the cylinder world. -/
theorem static_mass {κ R : ℝ} (hκ : κ ≠ 0) (hR : R ≠ 0) :
    totalMass R (2 / (κ * R ^ 2)) = 4 * π ^ 2 * R / κ := by
  unfold totalMass
  field_simp
  ring

/-! ### The roots of `A - x + (λ/(3c²)) x³` (§2, nos. 3–6) -/

/-- The radicand of (7): `A - x + (λ/(3c²)) x³`. -/
noncomputable def radicand (c lam A x : ℝ) : ℝ := A - x + lam / (3 * c ^ 2) * x ^ 3

/-- The family (10), `y x³ - x + A = 0`, i.e. `y = (x - A)/x³`, has its maximum
`y = 4/(27A²)` at `x = 3A/2`. -/
theorem cubic_max {A x : ℝ} (hA : 0 < A) (hx : 0 < x) : (x - A) / x ^ 3 ≤ 4 / (27 * A ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (2 * x - 3 * A), mul_nonneg (sq_nonneg (2 * x - 3 * A))
    (by linarith : (0 : ℝ) ≤ x + 3 * A)]

/-- The maximum in (10) is attained only at `x = 3A/2`. -/
theorem cubic_max_eq_iff {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    (x - A) / x ^ 3 = 4 / (27 * A ^ 2) ↔ x = 3 * A / 2 := by
  constructor
  · intro h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have hfac : (2 * x - 3 * A) ^ 2 * (x + 3 * A) = 0 := by linear_combination (-1 : ℝ) * h
    have : (2 * x - 3 * A) ^ 2 = 0 :=
      (mul_eq_zero.1 hfac).resolve_right (by linarith)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  · rintro rfl
    field_simp
    ring

/-- §2, no. 4: for `λ > λ₁ = 4c²/(9A²)` the equation `A - x + (λ/(3c²)) x³ = 0` has no
positive root; the radicand is positive for all `x > 0`. -/
theorem radicand_pos {c lam A x : ℝ} (hc : c ≠ 0) (hA : 0 < A) (hx : 0 < x)
    (hlam : 4 * c ^ 2 / (9 * A ^ 2) < lam) : 0 < radicand c lam A x := by
  unfold radicand
  have hm := cubic_max hA hx
  have hc2 : 0 < c ^ 2 := by positivity
  have hy : 4 / (27 * A ^ 2) < lam / (3 * c ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hlam
    nlinarith
  have : (x - A) / x ^ 3 < lam / (3 * c ^ 2) := lt_of_le_of_lt hm hy
  rw [div_lt_iff₀ (by positivity)] at this
  linarith

/-- At `λ = λ₁` the radicand has the double root `x = 3A/2`. -/
theorem radicand_critical {c A : ℝ} (hc : c ≠ 0) :
    radicand c (4 * c ^ 2 / (9 * A ^ 2)) A (3 * A / 2) = 0 := by
  unfold radicand
  field_simp
  ring

/-- §2, no. 3: for negative `λ` the equation `A - x + (λ/(3c²)) x³ = 0` has a root `x₀` in
`(0, A)`. -/
theorem exists_root_of_neg {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A) (hlam : lam < 0) :
    ∃ x₀ ∈ Ioo 0 A, radicand c lam A x₀ = 0 := by
  have hcont : ContinuousOn (radicand c lam A) (Icc 0 A) := by
    unfold radicand; fun_prop
  have h0 : radicand c lam A 0 = A := by simp [radicand]
  have hAv : radicand c lam A A < 0 := by
    unfold radicand
    have : lam / (3 * c ^ 2) < 0 := div_neg_of_neg_of_pos hlam (by positivity)
    nlinarith [pow_pos hA 3]
  have := intermediate_value_Ioo' hA.le hcont
  obtain ⟨x, hx, hx0⟩ := this ⟨hAv, by rw [h0]; exact hA⟩
  exact ⟨x, hx, hx0⟩

/-- §2, no. 4, the monotonic world of the first kind: if `λ > λ₁ = 4c²/(9A²)` and `R > 0`
satisfies (6) on a time interval, then `R` is strictly monotone there. -/
theorem monotonic_world {R R' : ℝ → ℝ} {c lam A a b : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hlam : 4 * c ^ 2 / (9 * A ^ 2) < lam)
    (hR : ∀ s ∈ Icc a b, 0 < R s)
    (h1 : ∀ s ∈ Icc a b, HasDerivAt R (R' s) s)
    (h6 : ∀ s ∈ Icc a b, eq6 c lam A (R s) (R' s)) :
    StrictMonoOn R (Icc a b) ∨ StrictAntiOn R (Icc a b) := by
  have hne : ∀ s ∈ Icc a b, R' s ≠ 0 := by
    intro s hs h0
    have h := h6 s hs
    unfold eq6 at h
    rw [h0] at h
    have hp := radicand_pos hc hA (hR s hs) hlam
    unfold radicand at hp
    have : 0 < (A - R s + lam / (3 * c ^ 2) * R s ^ 3) / R s := div_pos hp (hR s hs)
    simp at h
    linarith
  have hcont : ContinuousOn R (Icc a b) := fun s hs ↦ (h1 s hs).continuousAt.continuousWithinAt
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc a b)
    (fun s hs ↦ (h1 s hs).hasDerivWithinAt) hne with hneg | hpos
  · right
    refine strictAntiOn_of_deriv_neg (convex_Icc a b) hcont fun s hs ↦ ?_
    have hs' := interior_subset hs
    rw [(h1 s hs').deriv]
    exact hneg s hs'
  · left
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun s hs ↦ ?_
    have hs' := interior_subset hs
    rw [(h1 s hs').deriv]
    exact hpos s hs'

/-! ### The periodic world for `λ = 0` (§2, no. 6): the cycloid -/

/-- `φ(η) = η - sin η`; the cycloid has `t = (A/(2c)) φ(η)`. -/
noncomputable def phi (η : ℝ) : ℝ := η - sin η

theorem phi_strictMono : StrictMono phi := by
  intro a b hab
  unfold phi
  have hd : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have h := abs_sin_lt_abs (x := (b - a) / 2) (by positivity)
  have hss : sin b - sin a = 2 * sin ((b - a) / 2) * cos ((b + a) / 2) := sin_sub_sin b a
  have hcos := abs_cos_le_one ((b + a) / 2)
  have : |sin b - sin a| < b - a := by
    rw [hss, abs_mul, abs_mul, abs_two]
    rw [abs_of_pos (by linarith : (0 : ℝ) < (b - a) / 2)] at h
    nlinarith [abs_nonneg (sin ((b - a) / 2)), abs_nonneg (cos ((b + a) / 2))]
  linarith [le_abs_self (sin b - sin a)]

theorem phi_continuous : Continuous phi := by unfold phi; fun_prop

theorem phi_surjective : Function.Surjective phi := by
  refine phi_continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono (fun η ↦ ?_) (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    simp only [id, phi]; linarith [sin_le_one η]
  · refine tendsto_atBot_mono (fun η ↦ ?_) (tendsto_atBot_add_const_right _ 1 tendsto_id)
    simp only [id, phi]; linarith [neg_one_le_sin η]

/-- `η ↦ η - sin η` as an order isomorphism of `ℝ`. -/
noncomputable def phiIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective phi phi_strictMono phi_surjective

/-- The inverse `ψ = φ⁻¹`. -/
noncomputable def psi (u : ℝ) : ℝ := phiIso.symm u

theorem phi_psi (u : ℝ) : phi (psi u) = u := phiIso.apply_symm_apply u

theorem psi_phi (η : ℝ) : psi (phi η) = η := phiIso.symm_apply_apply η

theorem psi_continuous : Continuous psi := phiIso.symm.continuous

/-- The world radius of the periodic world with `λ = 0`, as a function of time:
`R(t) = (A/2)(1 - cos η)` where `t = (A/(2c))(η - sin η)`. -/
noncomputable def periodicWorld (A c t : ℝ) : ℝ := A / 2 * (1 - cos (psi (2 * c * t / A)))

/-- For `λ = 0`, `R(t)` solves Friedmann's equation (6) at every time with `R(t) ≠ 0`. -/
theorem periodicWorld_eq6 {A c t : ℝ} (hA : A ≠ 0) (hc : c ≠ 0)
    (hR : periodicWorld A c t ≠ 0) :
    ∃ R', HasDerivAt (periodicWorld A c) R' t ∧ eq6 c 0 A (periodicWorld A c t) R' := by
  set u := 2 * c * t / A with hu
  set η := psi u with hη
  have hcos : 1 - cos η ≠ 0 := by
    intro h; apply hR; unfold periodicWorld; rw [← hu, ← hη, h, mul_zero]
  -- derivative of `ψ` at `u`
  have hphi : HasDerivAt phi (1 - cos η) η := by
    unfold phi; exact (hasDerivAt_id' η).sub (hasDerivAt_sin η)
  have hpsi : HasDerivAt psi (1 - cos η)⁻¹ u :=
    HasDerivAt.of_local_left_inverse psi_continuous.continuousAt hphi hcos
      (Eventually.of_forall phi_psi)
  have hu' : HasDerivAt (fun t ↦ 2 * c * t / A) (2 * c / A) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * c)).div_const A
  have hcomp := hpsi.comp t hu'
  have hR' := ((hcomp.cos).const_sub 1).const_mul (A / 2)
  refine ⟨_, hR', ?_⟩
  unfold eq6 periodicWorld
  simp only [Function.comp_apply, ← hu, ← hη]
  have hs : sin η ^ 2 = (1 - cos η) * (1 + cos η) := by nlinarith [sin_sq_add_cos_sq η]
  field_simp
  rw [hs]
  ring

theorem periodicWorld_zero (A c : ℝ) : periodicWorld A c 0 = 0 := by
  have : psi 0 = 0 := by simpa [phi] using psi_phi 0
  simp [periodicWorld, this]

/-- The radius returns to zero at `t = πA/c`, Friedmann's period (15) (exact for `λ = 0`). -/
theorem periodicWorld_period {A c : ℝ} (hA : A ≠ 0) (hc : c ≠ 0) :
    periodicWorld A c (π * A / c) = 0 := by
  have h1 : 2 * c * (π * A / c) / A = phi (2 * π) := by
    simp [phi]; field_simp
  simp [periodicWorld, h1, psi_phi]

/-- At half the period, `t = πA/(2c)`, the radius reaches its maximum `A`. -/
theorem periodicWorld_half {A c : ℝ} (hA : A ≠ 0) (hc : c ≠ 0) :
    periodicWorld A c (π * A / (2 * c)) = A := by
  have h1 : 2 * c * (π * A / (2 * c)) / A = phi π := by
    simp [phi]; field_simp
  simp [periodicWorld, h1, psi_phi]
  ring

/-- `R` is periodic with period `t_π = πA/c`. -/
theorem periodicWorld_periodic {A c : ℝ} (hA : A ≠ 0) (hc : c ≠ 0) (t : ℝ) :
    periodicWorld A c (t + π * A / c) = periodicWorld A c t := by
  have hshift : ∀ u, psi (u + 2 * π) = psi u + 2 * π := by
    intro u
    have : u + 2 * π = phi (psi u + 2 * π) := by
      simp only [phi]; rw [sin_add_two_pi]; have := phi_psi u; unfold phi at this; linarith
    rw [this, psi_phi]
  have h1 : 2 * c * (t + π * A / c) / A = 2 * c * t / A + 2 * π := by
    field_simp
  simp only [periodicWorld, h1, hshift, cos_add_two_pi]

/-- The radius stays between `0` and `A` (here `x₀ = A`). -/
theorem periodicWorld_le {A : ℝ} (hA : 0 ≤ A) (c t : ℝ) :
    0 ≤ periodicWorld A c t ∧ periodicWorld A c t ≤ A := by
  unfold periodicWorld
  have h1 := cos_le_one (psi (2 * c * t / A))
  have h2 := neg_one_le_cos (psi (2 * c * t / A))
  constructor <;> nlinarith

/-! ### Roots `Θ(λ, A)` and `ϑ(λ, A)` and their monotonicity (§2, no. 3) -/

/-- The curve family (10) solved for `y = λ/(3c²)`: `y = (x - A) / x³`. -/
noncomputable def cubicCurve (A x : ℝ) : ℝ := (x - A) / x ^ 3

private lemma radicand_eq_zero_iff_cubicCurve {c lam A x : ℝ} (hc : c ≠ 0) (hx : 0 < x) :
    radicand c lam A x = 0 ↔ cubicCurve A x = lam / (3 * c ^ 2) := by
  unfold radicand cubicCurve
  have hx3 : x ^ 3 ≠ 0 := by positivity
  have hc2 : 3 * c ^ 2 ≠ 0 := by positivity
  constructor
  · intro h
    rw [div_eq_div_iff hx3 hc2]
    field_simp at h
    linarith
  · intro h
    rw [div_eq_div_iff hx3 hc2] at h
    field_simp
    linarith

private lemma cubicCurve_hasDerivAt {A x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (cubicCurve A) ((3 * A - 2 * x) / x ^ 4) x := by
  unfold cubicCurve
  have h1 : HasDerivAt (fun x ↦ x - A) 1 x := (hasDerivAt_id x).sub_const A
  have h2 : HasDerivAt (fun x ↦ x ^ 3) (3 * x ^ 2) x := by
    simpa using (hasDerivAt_pow 3 x)
  have h := h1.div h2 (pow_ne_zero 3 hx)
  convert h using 1
  field_simp
  ring

private lemma cubicCurve_strictMonoOn {A : ℝ} :
    StrictMonoOn (cubicCurve A) (Ioc 0 (3 * A / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (3 * A / 2)) ?_ ?_
  · intro x hx
    exact (cubicCurve_hasDerivAt hx.1.ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hx0 : 0 < x := hx.1
    rw [(cubicCurve_hasDerivAt hx0.ne').deriv]
    exact div_pos (by linarith [hx.2]) (by positivity)

private lemma cubicCurve_strictAntiOn {A : ℝ} (hA : 0 < A) :
    StrictAntiOn (cubicCurve A) (Ici (3 * A / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (3 * A / 2)) ?_ ?_
  · intro x hx
    have hx0 : 0 < x := by linarith [Set.mem_Ici.1 hx]
    exact (cubicCurve_hasDerivAt hx0.ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.1 hx]
    rw [(cubicCurve_hasDerivAt hx0.ne').deriv]
    exact div_neg_of_neg_of_pos (by linarith [Set.mem_Ioi.1 hx]) (by positivity)

private lemma cubicCurve_at_critical {A : ℝ} (hA : 0 < A) :
    cubicCurve A (3 * A / 2) = 4 / (27 * A ^ 2) := by
  unfold cubicCurve
  field_simp
  ring

/-- §2, no. 3: for every `λ < λ₁ = 4c²/(9A²)`, the equation `A - x + (λ/(3c²)) x³ = 0` has a
unique root `x₀ = Θ(λ, A)` in `(0, 3A/2)`. -/
theorem existsUnique_thetaRoot {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    ∃! x, x ∈ Ioo 0 (3 * A / 2) ∧ radicand c lam A x = 0 := by
  have hy : lam / (3 * c ^ 2) < 4 / (27 * A ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hlam
    nlinarith
  have hrad_hi : radicand c lam A (3 * A / 2) < 0 := by
    have hcrit := radicand_critical (c := c) (A := A) hc
    unfold radicand at hcrit ⊢
    have h1 : lam / (3 * c ^ 2) * (3 * A / 2) ^ 3 <
        4 * c ^ 2 / (9 * A ^ 2) / (3 * c ^ 2) * (3 * A / 2) ^ 3 := by
      gcongr
    linarith
  have hrad_0 : 0 < radicand c lam A 0 := by simp [radicand, hA]
  have hcont : ContinuousOn (radicand c lam A) (Icc 0 (3 * A / 2)) := by
    unfold radicand; fun_prop
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' (by linarith : (0 : ℝ) ≤ 3 * A / 2) hcont
    ⟨hrad_hi, hrad_0⟩
  refine ⟨x, ⟨hx, hx0⟩, ?_⟩
  rintro x' ⟨hx', hx'0⟩
  have h1 := (radicand_eq_zero_iff_cubicCurve hc hx.1).1 hx0
  have h2 := (radicand_eq_zero_iff_cubicCurve hc hx'.1).1 hx'0
  exact cubicCurve_strictMonoOn.injOn ⟨hx'.1, hx'.2.le⟩ ⟨hx.1, hx.2.le⟩ (h2.trans h1.symm)

/-- §2, no. 3: for `0 < λ < λ₁ = 4c²/(9A²)`, the equation `A - x + (λ/(3c²)) x³ = 0` has a
unique root `x₀' = ϑ(λ, A)` in `(3A/2, ∞)`. -/
theorem existsUnique_varthetaRoot {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A) (hlam0 : 0 < lam)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    ∃! x, x ∈ Ioi (3 * A / 2) ∧ radicand c lam A x = 0 := by
  have hy_pos : 0 < lam / (3 * c ^ 2) := div_pos hlam0 (by positivity)
  have hrad_lo : radicand c lam A (3 * A / 2) < 0 := by
    have hcrit := radicand_critical (c := c) (A := A) hc
    unfold radicand at hcrit ⊢
    have h1 : lam / (3 * c ^ 2) * (3 * A / 2) ^ 3 <
        4 * c ^ 2 / (9 * A ^ 2) / (3 * c ^ 2) * (3 * A / 2) ^ 3 := by
      gcongr
    linarith
  set M := max (3 * A / 2 + 1) (Real.sqrt (3 * c ^ 2 / lam) + 1) with hM_def
  have hM_gt : 3 * A / 2 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_pos : 0 < M := by linarith
  have hM_sq : 3 * c ^ 2 / lam < M ^ 2 := by
    have h1 : Real.sqrt (3 * c ^ 2 / lam) < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h2 : 0 ≤ Real.sqrt (3 * c ^ 2 / lam) := Real.sqrt_nonneg _
    have h3 : (Real.sqrt (3 * c ^ 2 / lam)) ^ 2 < M ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (by positivity)] at h3
  have hrad_hi : 0 < radicand c lam A M := by
    unfold radicand
    have h1 : 1 < lam / (3 * c ^ 2) * M ^ 2 := by
      rw [div_lt_iff₀ hlam0] at hM_sq
      rw [div_mul_eq_mul_div, one_lt_div (by positivity)]
      linarith
    have h2 : M < lam / (3 * c ^ 2) * M ^ 3 := by
      have : 1 * M < lam / (3 * c ^ 2) * M ^ 2 * M := by gcongr
      linarith
    linarith
  have hcont : ContinuousOn (radicand c lam A) (Icc (3 * A / 2) M) := by
    unfold radicand; fun_prop
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hM_gt.le hcont ⟨hrad_lo, hrad_hi⟩
  refine ⟨x, ⟨hx.1, hx0⟩, ?_⟩
  rintro x' ⟨hx', hx'0⟩
  have h1 := (radicand_eq_zero_iff_cubicCurve hc (by linarith [hx.1])).1 hx0
  have h2 := (radicand_eq_zero_iff_cubicCurve hc (by linarith [Set.mem_Ioi.1 hx'])).1 hx'0
  exact (cubicCurve_strictAntiOn hA).injOn (le_of_lt hx') (le_of_lt hx.1) (h2.trans h1.symm)

/-- §2, no. 3: for `λ < 0`, the equation `A - x + (λ/(3c²)) x³ = 0` has a unique positive root,
which lies in `(0, A)`. -/
theorem existsUnique_pos_root_of_neg {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A) (hlam : lam < 0) :
    ∃! x, 0 < x ∧ radicand c lam A x = 0 := by
  have hlam' : lam < 4 * c ^ 2 / (9 * A ^ 2) := lt_trans hlam (by positivity)
  obtain ⟨x₀, ⟨hx₀_mem, hx₀_root⟩, hx₀_uniq⟩ := existsUnique_thetaRoot hc hA hlam'
  refine ⟨x₀, ⟨hx₀_mem.1, hx₀_root⟩, ?_⟩
  rintro x ⟨hx_pos, hx_root⟩
  have hx_lt_A : x < A := by
    unfold radicand at hx_root
    have hneg : lam / (3 * c ^ 2) * x ^ 3 < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hlam (by positivity)) (pow_pos hx_pos 3)
    linarith
  exact hx₀_uniq x ⟨⟨hx_pos, by linarith⟩, hx_root⟩

/-- Friedmann's smaller positive root `x₀ = Θ(λ, A)` in `(0, 3A/2)` for `λ < 4c²/(9A²)`. -/
noncomputable def thetaRoot (c lam A : ℝ) : ℝ :=
  if h : c ≠ 0 ∧ 0 < A ∧ lam < 4 * c ^ 2 / (9 * A ^ 2) then
    (existsUnique_thetaRoot h.1 h.2.1 h.2.2).exists.choose
  else 0

/-- Friedmann's larger positive root `x₀' = ϑ(λ, A)` in `(3A/2, ∞)` for `0 < λ < 4c²/(9A²)`. -/
noncomputable def varthetaRoot (c lam A : ℝ) : ℝ :=
  if h : c ≠ 0 ∧ 0 < A ∧ 0 < lam ∧ lam < 4 * c ^ 2 / (9 * A ^ 2) then
    (existsUnique_varthetaRoot h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
  else 0

lemma thetaRoot_spec {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    thetaRoot c lam A ∈ Ioo 0 (3 * A / 2) ∧ radicand c lam A (thetaRoot c lam A) = 0 := by
  have h : thetaRoot c lam A = (existsUnique_thetaRoot hc hA hlam).exists.choose :=
    dite_eq_left_of_eq_true (eq_true ⟨hc, hA, hlam⟩)
  rw [h]
  exact (existsUnique_thetaRoot hc hA hlam).exists.choose_spec

theorem thetaRoot_mem {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    thetaRoot c lam A ∈ Ioo 0 (3 * A / 2) :=
  (thetaRoot_spec hc hA hlam).1

theorem radicand_thetaRoot {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    radicand c lam A (thetaRoot c lam A) = 0 :=
  (thetaRoot_spec hc hA hlam).2

theorem thetaRoot_eq_of_root {c lam A x : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) (hx : x ∈ Ioo 0 (3 * A / 2))
    (hroot : radicand c lam A x = 0) : x = thetaRoot c lam A := by
  have hspec := thetaRoot_spec hc hA hlam
  exact (existsUnique_thetaRoot hc hA hlam).unique ⟨hx, hroot⟩ hspec

theorem thetaRoot_zero {c A : ℝ} (hc : c ≠ 0) (hA : 0 < A) :
    thetaRoot c 0 A = A := by
  symm
  refine thetaRoot_eq_of_root hc hA (by positivity) ⟨hA, by linarith⟩ ?_
  simp [radicand]

theorem thetaRoot_mem_of_neg {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A) (hlam : lam < 0) :
    thetaRoot c lam A ∈ Ioo 0 A := by
  have hlam' : lam < 4 * c ^ 2 / (9 * A ^ 2) := lt_trans hlam (by positivity)
  have ⟨hmem, hroot⟩ := thetaRoot_spec hc hA hlam'
  refine ⟨hmem.1, ?_⟩
  unfold radicand at hroot
  have hneg : lam / (3 * c ^ 2) * thetaRoot c lam A ^ 3 < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hlam (by positivity)) (pow_pos hmem.1 3)
  linarith

lemma varthetaRoot_spec {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A) (hlam0 : 0 < lam)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    varthetaRoot c lam A ∈ Ioi (3 * A / 2) ∧ radicand c lam A (varthetaRoot c lam A) = 0 := by
  have h : varthetaRoot c lam A = (existsUnique_varthetaRoot hc hA hlam0 hlam).exists.choose :=
    dite_eq_left_of_eq_true (eq_true ⟨hc, hA, hlam0, hlam⟩)
  rw [h]
  exact (existsUnique_varthetaRoot hc hA hlam0 hlam).exists.choose_spec

theorem varthetaRoot_mem {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A) (hlam0 : 0 < lam)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    varthetaRoot c lam A ∈ Ioi (3 * A / 2) :=
  (varthetaRoot_spec hc hA hlam0 hlam).1

theorem radicand_varthetaRoot {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A) (hlam0 : 0 < lam)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    radicand c lam A (varthetaRoot c lam A) = 0 :=
  (varthetaRoot_spec hc hA hlam0 hlam).2

/-- §2, no. 3: `Θ(λ, A)` is strictly increasing in `λ` (for fixed `A > 0` and `λ < λ₁`). -/
theorem thetaRoot_strictMono_lam {c lam₁ lam₂ A : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (h12 : lam₁ < lam₂) (h2 : lam₂ < 4 * c ^ 2 / (9 * A ^ 2)) :
    thetaRoot c lam₁ A < thetaRoot c lam₂ A := by
  have h1 : lam₁ < 4 * c ^ 2 / (9 * A ^ 2) := lt_trans h12 h2
  have ⟨hm1, hr1⟩ := thetaRoot_spec hc hA h1
  have ⟨hm2, hr2⟩ := thetaRoot_spec hc hA h2
  have hc1 := (radicand_eq_zero_iff_cubicCurve hc hm1.1).1 hr1
  have hc2 := (radicand_eq_zero_iff_cubicCurve hc hm2.1).1 hr2
  have hlt : cubicCurve A (thetaRoot c lam₁ A) < cubicCurve A (thetaRoot c lam₂ A) := by
    rw [hc1, hc2]
    exact div_lt_div_of_pos_right h12 (by positivity)
  exact cubicCurve_strictMonoOn.lt_iff_lt ⟨hm1.1, hm1.2.le⟩ ⟨hm2.1, hm2.2.le⟩ |>.1 hlt

/-- §2, no. 3: `Θ(λ, A)` is strictly increasing in `A` (for fixed `λ < 4c²/(9A₂²)`). -/
theorem thetaRoot_strictMono_A {c lam A₁ A₂ : ℝ} (hc : c ≠ 0) (hA₁ : 0 < A₁) (hA12 : A₁ < A₂)
    (hlam : lam < 4 * c ^ 2 / (9 * A₂ ^ 2)) :
    thetaRoot c lam A₁ < thetaRoot c lam A₂ := by
  have hA₂ : 0 < A₂ := lt_trans hA₁ hA12
  have hlam1 : lam < 4 * c ^ 2 / (9 * A₁ ^ 2) := by
    refine lt_trans hlam ?_
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
  have ⟨hm1, hr1⟩ := thetaRoot_spec hc hA₁ hlam1
  have ⟨hm2, hr2⟩ := thetaRoot_spec hc hA₂ hlam
  have hc1 := (radicand_eq_zero_iff_cubicCurve hc hm1.1).1 hr1
  have hc2 := (radicand_eq_zero_iff_cubicCurve hc hm2.1).1 hr2
  have hlt : cubicCurve A₂ (thetaRoot c lam A₁) < cubicCurve A₂ (thetaRoot c lam A₂) := by
    rw [hc2, ← hc1]
    unfold cubicCurve
    exact div_lt_div_of_pos_right (by linarith) (pow_pos hm1.1 3)
  exact cubicCurve_strictMonoOn.lt_iff_lt
    ⟨hm1.1, by linarith [hm1.2]⟩ ⟨hm2.1, hm2.2.le⟩ |>.1 hlt

/-- §2, no. 3: `ϑ(λ, A)` is strictly decreasing in `λ` (for fixed `A > 0` and `0 < λ < λ₁`). -/
theorem varthetaRoot_strictAnti_lam {c lam₁ lam₂ A : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (h0 : 0 < lam₁) (h12 : lam₁ < lam₂) (h2 : lam₂ < 4 * c ^ 2 / (9 * A ^ 2)) :
    varthetaRoot c lam₂ A < varthetaRoot c lam₁ A := by
  have h1 : lam₁ < 4 * c ^ 2 / (9 * A ^ 2) := lt_trans h12 h2
  have h02 : 0 < lam₂ := lt_trans h0 h12
  have ⟨hm1, hr1⟩ := varthetaRoot_spec hc hA h0 h1
  have ⟨hm2, hr2⟩ := varthetaRoot_spec hc hA h02 h2
  have hc1 := (radicand_eq_zero_iff_cubicCurve hc (by linarith [Set.mem_Ioi.1 hm1])).1 hr1
  have hc2 := (radicand_eq_zero_iff_cubicCurve hc (by linarith [Set.mem_Ioi.1 hm2])).1 hr2
  have hlt : cubicCurve A (varthetaRoot c lam₁ A) < cubicCurve A (varthetaRoot c lam₂ A) := by
    rw [hc1, hc2]
    exact div_lt_div_of_pos_right h12 (by positivity)
  exact ((cubicCurve_strictAntiOn hA).lt_iff_gt (le_of_lt hm1) (le_of_lt hm2)).1 hlt

/-- §2, no. 3: `ϑ(λ, A)` is strictly decreasing in `A` (for fixed `0 < λ < 4c²/(9A₂²)`). -/
theorem varthetaRoot_strictAnti_A {c lam A₁ A₂ : ℝ} (hc : c ≠ 0) (hA₁ : 0 < A₁) (hA12 : A₁ < A₂)
    (h0 : 0 < lam) (hlam : lam < 4 * c ^ 2 / (9 * A₂ ^ 2)) :
    varthetaRoot c lam A₂ < varthetaRoot c lam A₁ := by
  have hA₂ : 0 < A₂ := lt_trans hA₁ hA12
  have hlam1 : lam < 4 * c ^ 2 / (9 * A₁ ^ 2) := by
    refine lt_trans hlam ?_
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
  have ⟨hm1, hr1⟩ := varthetaRoot_spec hc hA₁ h0 hlam1
  have ⟨hm2, hr2⟩ := varthetaRoot_spec hc hA₂ h0 hlam
  have hm1_pos : 0 < varthetaRoot c lam A₁ := by linarith [Set.mem_Ioi.1 hm1]
  have hm2_pos : 0 < varthetaRoot c lam A₂ := by linarith [Set.mem_Ioi.1 hm2]
  have hc1 := (radicand_eq_zero_iff_cubicCurve hc hm1_pos).1 hr1
  have hc2 := (radicand_eq_zero_iff_cubicCurve hc hm2_pos).1 hr2
  have hlt : cubicCurve A₁ (varthetaRoot c lam A₁) < cubicCurve A₁ (varthetaRoot c lam A₂) := by
    rw [hc1, ← hc2]
    unfold cubicCurve
    exact div_lt_div_of_pos_right (by linarith) (pow_pos hm2_pos 3)
  have hm2_ge : varthetaRoot c lam A₂ ∈ Ici (3 * A₁ / 2) := by
    change 3 * A₁ / 2 ≤ varthetaRoot c lam A₂
    linarith [Set.mem_Ioi.1 hm2, hA12]
  exact ((cubicCurve_strictAntiOn hA₁).lt_iff_gt (le_of_lt hm1) hm2_ge).1 hlt

/-! ### Improper period integral (14) for `λ = 0` -/

private lemma sin_sq_image_Ioo {A : ℝ} (hA : 0 < A) :
    (fun θ ↦ A * sin θ ^ 2) '' Ioo 0 (π / 2) = Ioo 0 A := by
  ext x
  constructor
  · rintro ⟨θ, ⟨hθ0, hθpi⟩, rfl⟩
    have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
    have hs1 : sin θ < 1 := by
      rw [← sin_pi_div_two]
      exact strictMonoOn_sin ⟨by linarith [pi_pos], hθpi.le⟩ ⟨by linarith [pi_pos], le_rfl⟩ hθpi
    have hsq0 : 0 < sin θ ^ 2 := sq_pos_of_pos hs0
    have hsq1 : sin θ ^ 2 < 1 := by nlinarith
    exact ⟨mul_pos hA hsq0, by nlinarith⟩
  · rintro ⟨hx0, hxA⟩
    have hu0 : 0 < Real.sqrt (x / A) := Real.sqrt_pos.2 (div_pos hx0 hA)
    have hu1 : Real.sqrt (x / A) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hA]
      exact hxA
    refine ⟨arcsin (Real.sqrt (x / A)), ⟨?_, ?_⟩, ?_⟩
    · rw [← arcsin_zero]
      exact arcsin_lt_arcsin (by linarith) hu0 hu1.le
    · rw [← arcsin_one]
      exact arcsin_lt_arcsin (by linarith) hu1 le_rfl
    · dsimp only
      rw [sin_arcsin (by linarith) hu1.le, Real.sq_sqrt (div_nonneg hx0.le hA.le)]
      field_simp

private lemma sin_sq_injOn_Ioo {A : ℝ} (hA : 0 < A) :
    InjOn (fun θ ↦ A * sin θ ^ 2) (Ioo 0 (π / 2)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  have hs1 : 0 < sin θ₁ := sin_pos_of_pos_of_lt_pi h₁.1 (by linarith [h₁.2, pi_pos])
  have hs2 : 0 < sin θ₂ := sin_pos_of_pos_of_lt_pi h₂.1 (by linarith [h₂.2, pi_pos])
  have hsq : sin θ₁ ^ 2 = sin θ₂ ^ 2 := mul_left_cancel₀ hA.ne' heq
  have hs : sin θ₁ = sin θ₂ := by nlinarith
  exact strictMonoOn_sin.injOn
    ⟨by linarith [h₁.1, pi_pos], h₁.2.le⟩ ⟨by linarith [h₂.1, pi_pos], h₂.2.le⟩ hs

private lemma sin_sq_hasDerivWithinAt (A θ : ℝ) :
    HasDerivWithinAt (fun θ ↦ A * sin θ ^ 2) (2 * A * sin θ * cos θ) (Ioo 0 (π / 2)) θ := by
  have h : HasDerivAt (fun θ ↦ A * sin θ ^ 2) (A * (2 * sin θ ^ 1 * cos θ)) θ :=
    ((hasDerivAt_sin θ).pow 2).const_mul A
  exact (by convert h using 1; ring : HasDerivAt _ _ _).hasDerivWithinAt

private lemma sin_sq_integrand_eq {A θ : ℝ} (hA : 0 < A) (hθ : θ ∈ Ioo 0 (π / 2)) :
    |2 * A * sin θ * cos θ| • Real.sqrt (A * sin θ ^ 2 / (A - A * sin θ ^ 2)) =
      2 * A * sin θ ^ 2 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hsub : A - A * sin θ ^ 2 = A * cos θ ^ 2 := by nlinarith [sin_sq_add_cos_sq θ]
  have hdiv : A * sin θ ^ 2 / (A - A * sin θ ^ 2) = (sin θ / cos θ) ^ 2 := by
    rw [hsub]; field_simp
  rw [smul_eq_mul, abs_of_pos (by positivity), hdiv,
    Real.sqrt_sq (div_nonneg hs.le hc.le)]
  field_simp

/-- Eq. (14) for `λ = 0`: the improper integrand `√(x / (A - x))` is integrable on `(0, A)`. -/
theorem period_integral_zero_integrableOn {A : ℝ} (hA : 0 < A) :
    MeasureTheory.IntegrableOn (fun x ↦ Real.sqrt (x / (A - x))) (Ioo 0 A) := by
  rw [← sin_sq_image_Ioo hA,
    MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ sin_sq_hasDerivWithinAt A θ) (sin_sq_injOn_Ioo hA)]
  have hcont : ContinuousOn (fun θ ↦ 2 * A * sin θ ^ 2) (Icc 0 (π / 2)) := by fun_prop
  have hint : MeasureTheory.IntegrableOn (fun θ ↦ 2 * A * sin θ ^ 2) (Ioo 0 (π / 2)) :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  refine hint.congr_fun (fun θ hθ ↦ (sin_sq_integrand_eq hA hθ).symm) measurableSet_Ioo

/-- Eq. (14) for `λ = 0`: `∫ x in Ioo 0 A, √(x / (A - x)) = π A / 2`, proved by the
trigonometric substitution `x = A sin² θ`, `θ ∈ (0, π/2)`. -/
theorem period_integral_zero_Ioo {A : ℝ} (hA : 0 < A) :
    ∫ x in Ioo 0 A, Real.sqrt (x / (A - x)) = π * A / 2 := by
  rw [← sin_sq_image_Ioo hA,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ sin_sq_hasDerivWithinAt A θ) (sin_sq_injOn_Ioo hA)]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
    (fun θ hθ ↦ sin_sq_integrand_eq hA hθ)]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
  rw [intervalIntegral.integral_const_mul, integral_sin_sq]
  simp only [sin_zero, cos_pi_div_two, mul_zero, zero_mul, sub_zero, zero_add]
  ring

/-- Eq. (14) ⇒ (15) for `λ = 0`: the world-period integral equals `π A / c`. -/
theorem eq14_zero {c A : ℝ} (hc : c ≠ 0) (hA : 0 < A) :
    2 / c * ∫ x in Ioo 0 A, Real.sqrt (x / (A - x)) = π * A / c := by
  rw [period_integral_zero_Ioo hA]
  field_simp

/-- Interval-integral form of Eq. (14) for `λ = 0`:
`(2 / c) ∫₀^A √(x / (A - x)) dx = π A / c`. -/
theorem eq14_zero_interval {c A : ℝ} (hc : c ≠ 0) (hA : 0 < A) :
    2 / c * ∫ x in (0 : ℝ)..A, Real.sqrt (x / (A - x)) = π * A / c := by
  rw [intervalIntegral.integral_of_le hA.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact eq14_zero hc hA

/-- Direct verification for the cycloid `R(t) = periodicWorld A c t` at `λ = 0`:
wherever `R(t) ≠ 0`, `(R'(t))² / R(t)² = (A - R(t)) c² / R(t)³`, and its exact period
`π A / c` equals the improper integral (14). -/
theorem periodicWorld_friedmann_eq {A c t : ℝ} (hA : 0 < A) (hc : c ≠ 0)
    (hR : periodicWorld A c t ≠ 0) :
    ∃ R', HasDerivAt (periodicWorld A c) R' t ∧
      R' ^ 2 / periodicWorld A c t ^ 2 =
        (A - periodicWorld A c t) * c ^ 2 / periodicWorld A c t ^ 3 ∧
      periodicWorld A c (t + 2 / c * ∫ x in Ioo 0 A, Real.sqrt (x / (A - x))) =
        periodicWorld A c t := by
  obtain ⟨R', hderiv, h6⟩ := periodicWorld_eq6 hA.ne' hc hR
  refine ⟨R', hderiv, ?_, ?_⟩
  · unfold eq6 at h6
    field_simp at h6 ⊢
    linear_combination (1 / 3 : ℝ) * h6
  · rw [eq14_zero hc hA]
    exact periodicWorld_periodic hA.ne' hc t

/-! ### Time since the creation of the world, Eq. (12) (§2, no. 4) -/

/-- The integrand of Friedmann's time integral (7), (11), (12), (14):
`√(x / (A - x + (λ/(3c²)) x³))`. -/
noncomputable def timeIntegrand (c lam A x : ℝ) : ℝ :=
  Real.sqrt (x / radicand c lam A x)

/-- Eq. (12), "die Zeit seit der Erschaffung der Welt" (time since creation):
`t' = (1/c) ∫₀^{R₀} √(x / (A - x + (λ/(3c²)) x³)) dx`. -/
noncomputable def creationTime (c lam A R₀ : ℝ) : ℝ :=
  1 / c * ∫ x in (0 : ℝ)..R₀, timeIntegrand c lam A x

private lemma radicand_sub_critical {c lam A x : ℝ} (hc : c ≠ 0) (hA : A ≠ 0) :
    radicand c lam A x =
      (2 * x - 3 * A) ^ 2 * (x + 3 * A) / (27 * A ^ 2) +
        (lam - 4 * c ^ 2 / (9 * A ^ 2)) / (3 * c ^ 2) * x ^ 3 := by
  unfold radicand
  field_simp
  ring

private lemma radicand_pos_of_nonneg {c lam A x : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hlam : 4 * c ^ 2 / (9 * A ^ 2) < lam) (hx : 0 ≤ x) :
    0 < radicand c lam A x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp [radicand, hA]
  · exact radicand_pos hc hA hxpos hlam

private lemma radicand_pos_critical_of_lt {c A x : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hx0 : 0 ≤ x) (hx1 : x < 3 * A / 2) :
    0 < radicand c (4 * c ^ 2 / (9 * A ^ 2)) A x := by
  rw [radicand_sub_critical hc hA.ne']
  simp only [sub_self, zero_div, zero_mul, add_zero]
  have h1 : 0 < (2 * x - 3 * A) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have h2 : 0 < x + 3 * A := by linarith
  positivity

private lemma timeIntegrand_continuousOn_of_gt {c lam A R₀ : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hlam : 4 * c ^ 2 / (9 * A ^ 2) < lam) :
    ContinuousOn (timeIntegrand c lam A) (Icc 0 R₀) := by
  unfold timeIntegrand
  refine ContinuousOn.sqrt ?_
  refine ContinuousOn.div continuousOn_id (by unfold radicand; fun_prop) ?_
  intro x hx
  exact (radicand_pos_of_nonneg hc hA hlam hx.1).ne'

/-- §2, no. 4, property 1: for `λ > λ₁`, the time since creation (12) is strictly increasing
in `R₀`. -/
theorem creationTime_strictMono_R0 {c lam A R₁ R₂ : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : 4 * c ^ 2 / (9 * A ^ 2) < lam) (hR₁ : 0 ≤ R₁) (hR12 : R₁ < R₂) :
    creationTime c lam A R₁ < creationTime c lam A R₂ := by
  unfold creationTime
  have hcont : ContinuousOn (timeIntegrand c lam A) (Icc 0 R₂) :=
    timeIntegrand_continuousOn_of_gt hc.ne' hA hlam
  have h01 : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume 0 R₁ :=
    (hcont.mono (Icc_subset_Icc_right hR12.le)).intervalIntegrable_of_Icc hR₁
  have h12 : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume R₁ R₂ :=
    (hcont.mono (Icc_subset_Icc_left hR₁)).intervalIntegrable_of_Icc hR12.le
  rw [← intervalIntegral.integral_add_adjacent_intervals h01 h12]
  have hpos : 0 < ∫ x in R₁..R₂, timeIntegrand c lam A x := by
    refine intervalIntegral.integral_pos hR12 (hcont.mono (Icc_subset_Icc_left hR₁))
      (fun x _ ↦ Real.sqrt_nonneg _) ⟨R₂, ⟨hR12.le, le_rfl⟩, ?_⟩
    exact Real.sqrt_pos.2 (div_pos (by linarith) (radicand_pos hc.ne' hA (by linarith) hlam))
  have hc1 : 0 < 1 / c := by positivity
  nlinarith

/-- §2, no. 4, property 2: for `λ > 4c²/(9A₁²)`, the time since creation (12) is strictly
decreasing in `A` (i.e. as the total mass increases). -/
theorem creationTime_strictAnti_A {c lam A₁ A₂ R₀ : ℝ} (hc : 0 < c) (hA₁ : 0 < A₁)
    (hA12 : A₁ < A₂) (hlam : 4 * c ^ 2 / (9 * A₁ ^ 2) < lam) (hR₀ : 0 < R₀) :
    creationTime c lam A₂ R₀ < creationTime c lam A₁ R₀ := by
  have hA₂ : 0 < A₂ := lt_trans hA₁ hA12
  have hlam₂ : 4 * c ^ 2 / (9 * A₂ ^ 2) < lam := by
    refine lt_trans ?_ hlam
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
  unfold creationTime
  have hcont₁ : ContinuousOn (timeIntegrand c lam A₁) (Icc 0 R₀) :=
    timeIntegrand_continuousOn_of_gt hc.ne' hA₁ hlam
  have hcont₂ : ContinuousOn (timeIntegrand c lam A₂) (Icc 0 R₀) :=
    timeIntegrand_continuousOn_of_gt hc.ne' hA₂ hlam₂
  have hlt : ∫ x in (0 : ℝ)..R₀, timeIntegrand c lam A₂ x <
      ∫ x in (0 : ℝ)..R₀, timeIntegrand c lam A₁ x := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hR₀
      hcont₂ hcont₁ ?_ ⟨R₀, ⟨hR₀.le, le_rfl⟩, ?_⟩
    · intro x hx
      unfold timeIntegrand
      have hp1 : 0 < radicand c lam A₁ x := radicand_pos_of_nonneg hc.ne' hA₁ hlam hx.1.le
      have hle : radicand c lam A₁ x ≤ radicand c lam A₂ x := by unfold radicand; linarith
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hx.1.le hp1 hle)
    · unfold timeIntegrand
      have hp1 : 0 < radicand c lam A₁ R₀ := radicand_pos hc.ne' hA₁ hR₀ hlam
      have hp2 : 0 < radicand c lam A₂ R₀ := radicand_pos hc.ne' hA₂ hR₀ hlam₂
      have hlt_r : radicand c lam A₁ R₀ < radicand c lam A₂ R₀ := by unfold radicand; linarith
      exact Real.sqrt_lt_sqrt (div_nonneg hR₀.le hp2.le) (div_lt_div_of_pos_left hR₀ hp1 hlt_r)
  exact mul_lt_mul_of_pos_left hlt (by positivity)

/-- §2, no. 4, property 3: for `λ₁ < λ₂` above `4c²/(9A²)`, the time since creation (12) is
strictly decreasing in `λ`. -/
theorem creationTime_strictAnti_lam {c lam₁ lam₂ A R₀ : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam₁ : 4 * c ^ 2 / (9 * A ^ 2) < lam₁) (hlam12 : lam₁ < lam₂) (hR₀ : 0 < R₀) :
    creationTime c lam₂ A R₀ < creationTime c lam₁ A R₀ := by
  have hlam₂ : 4 * c ^ 2 / (9 * A ^ 2) < lam₂ := lt_trans hlam₁ hlam12
  unfold creationTime
  have hcont₁ : ContinuousOn (timeIntegrand c lam₁ A) (Icc 0 R₀) :=
    timeIntegrand_continuousOn_of_gt hc.ne' hA hlam₁
  have hcont₂ : ContinuousOn (timeIntegrand c lam₂ A) (Icc 0 R₀) :=
    timeIntegrand_continuousOn_of_gt hc.ne' hA hlam₂
  have hlt : ∫ x in (0 : ℝ)..R₀, timeIntegrand c lam₂ A x <
      ∫ x in (0 : ℝ)..R₀, timeIntegrand c lam₁ A x := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hR₀
      hcont₂ hcont₁ ?_ ⟨R₀, ⟨hR₀.le, le_rfl⟩, ?_⟩
    · intro x hx
      unfold timeIntegrand
      have hp1 : 0 < radicand c lam₁ A x := radicand_pos_of_nonneg hc.ne' hA hlam₁ hx.1.le
      have hle : radicand c lam₁ A x ≤ radicand c lam₂ A x := by
        unfold radicand
        have : lam₁ / (3 * c ^ 2) * x ^ 3 ≤ lam₂ / (3 * c ^ 2) * x ^ 3 := by
          gcongr; exact pow_nonneg hx.1.le 3
        linarith
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hx.1.le hp1 hle)
    · unfold timeIntegrand
      have hp1 : 0 < radicand c lam₁ A R₀ := radicand_pos hc.ne' hA hR₀ hlam₁
      have hp2 : 0 < radicand c lam₂ A R₀ := radicand_pos hc.ne' hA hR₀ hlam₂
      have hlt_r : radicand c lam₁ A R₀ < radicand c lam₂ A R₀ := by
        unfold radicand
        have : lam₁ / (3 * c ^ 2) * R₀ ^ 3 < lam₂ / (3 * c ^ 2) * R₀ ^ 3 := by
          gcongr
        linarith
      exact Real.sqrt_lt_sqrt (div_nonneg hR₀.le hp2.le) (div_lt_div_of_pos_left hR₀ hp1 hlt_r)
  exact mul_lt_mul_of_pos_left hlt (by positivity)

/-- §2, no. 4: if `A > 2R₀/3`, the critical integrand at `λ₁ = 4c²/(9A²)` is continuous on
`[0, R₀]` and bounds `creationTime c lam A R₀` from above for all `λ ≥ λ₁`. -/
theorem creationTime_le_critical_of_lt {c lam A R₀ : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hR₀ : 0 ≤ R₀) (hAR : 2 * R₀ / 3 < A) (hlam : 4 * c ^ 2 / (9 * A ^ 2) ≤ lam) :
    creationTime c lam A R₀ ≤ creationTime c (4 * c ^ 2 / (9 * A ^ 2)) A R₀ := by
  have hcont_crit : ContinuousOn (timeIntegrand c (4 * c ^ 2 / (9 * A ^ 2)) A) (Icc 0 R₀) := by
    unfold timeIntegrand
    refine ContinuousOn.sqrt ?_
    refine ContinuousOn.div continuousOn_id (by unfold radicand; fun_prop) ?_
    intro x hx
    exact (radicand_pos_critical_of_lt hc.ne' hA hx.1 (by linarith [hx.2])).ne'
  have hcont_lam : ContinuousOn (timeIntegrand c lam A) (Icc 0 R₀) := by
    unfold timeIntegrand
    refine ContinuousOn.sqrt ?_
    refine ContinuousOn.div continuousOn_id (by unfold radicand; fun_prop) ?_
    intro x hx
    have hpc : 0 < radicand c (4 * c ^ 2 / (9 * A ^ 2)) A x :=
      radicand_pos_critical_of_lt hc.ne' hA hx.1 (by linarith [hx.2])
    have hle : radicand c (4 * c ^ 2 / (9 * A ^ 2)) A x ≤ radicand c lam A x := by
      unfold radicand
      have : 4 * c ^ 2 / (9 * A ^ 2) / (3 * c ^ 2) * x ^ 3 ≤ lam / (3 * c ^ 2) * x ^ 3 := by
        gcongr; exact pow_nonneg hx.1 3
      linarith
    linarith
  unfold creationTime
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on hR₀
    (hcont_lam.intervalIntegrable_of_Icc hR₀) (hcont_crit.intervalIntegrable_of_Icc hR₀) ?_
  intro x hx
  unfold timeIntegrand
  have hpc : 0 < radicand c (4 * c ^ 2 / (9 * A ^ 2)) A x :=
    radicand_pos_critical_of_lt hc.ne' hA hx.1 (by linarith [hx.2])
  have hle : radicand c (4 * c ^ 2 / (9 * A ^ 2)) A x ≤ radicand c lam A x := by
    unfold radicand
    have : 4 * c ^ 2 / (9 * A ^ 2) / (3 * c ^ 2) * x ^ 3 ≤ lam / (3 * c ^ 2) * x ^ 3 := by
      gcongr; exact pow_nonneg hx.1 3
    linarith
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hx.1 hpc hle)

/-- §2, no. 4: if `A ≤ 2R₀/3`, the time since creation (12) diverges to `+∞` as `λ → λ₁⁺`
where `λ₁ = 4c²/(9A²)`. -/
theorem creationTime_tendsto_atTop {c A R₀ : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hAR : A ≤ 2 * R₀ / 3) :
    Tendsto (fun lam ↦ creationTime c lam A R₀) (𝓝[>] (4 * c ^ 2 / (9 * A ^ 2))) atTop := by
  set lam₁ := 4 * c ^ 2 / (9 * A ^ 2)
  set x₀ := 3 * A / 2
  set a := 3 * A / 4
  have ha_pos : 0 < a := by positivity
  have hax₀ : a < x₀ := by simp only [a, x₀]; linarith
  have hx₀R₀ : x₀ ≤ R₀ := by simp only [x₀]; linarith
  set C := 3 * A / (2 * Real.sqrt 2 * c)
  have hC_pos : 0 < C := by positivity
  -- Lower bound `creationTime c lam A R₀ ≥ C * log ((a + ε lam) / ε lam)` for `lam > lam₁`
  let eps : ℝ → ℝ := fun lam ↦ Real.sqrt (27 * A ^ 4 / (16 * c ^ 2) * (lam - lam₁))
  have hbound : ∀ lam ∈ Ioi lam₁,
      C * Real.log ((a + eps lam) / eps lam) ≤ creationTime c lam A R₀ := by
    intro lam hlam
    have hlam' : lam₁ < lam := hlam
    have hδ : 0 < lam - lam₁ := sub_pos.2 hlam'
    have hε : 0 < eps lam := Real.sqrt_pos.2 (by positivity)
    have hε_sq : (eps lam) ^ 2 = 27 * A ^ 4 / (16 * c ^ 2) * (lam - lam₁) :=
      Real.sq_sqrt (by positivity)
    have hcont : ContinuousOn (timeIntegrand c lam A) (Icc 0 R₀) :=
      timeIntegrand_continuousOn_of_gt hc.ne' hA hlam'
    have hI0a : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume 0 a :=
      (hcont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc ha_pos.le
    have hIax : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume a x₀ :=
      (hcont.mono (Icc_subset_Icc ha_pos.le hx₀R₀)).intervalIntegrable_of_Icc hax₀.le
    have hIxR : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume x₀ R₀ :=
      (hcont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hx₀R₀
    have hsplit : ∫ x in (0 : ℝ)..R₀, timeIntegrand c lam A x =
        (∫ x in (0 : ℝ)..a, timeIntegrand c lam A x) +
        (∫ x in a..x₀, timeIntegrand c lam A x) +
        (∫ x in x₀..R₀, timeIntegrand c lam A x) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hI0a hIax,
        intervalIntegral.integral_add_adjacent_intervals (hI0a.trans hIax) hIxR]
    have hnonneg1 : 0 ≤ ∫ x in (0 : ℝ)..a, timeIntegrand c lam A x :=
      intervalIntegral.integral_nonneg ha_pos.le (fun _ _ ↦ Real.sqrt_nonneg _)
    have hnonneg3 : 0 ≤ ∫ x in x₀..R₀, timeIntegrand c lam A x :=
      intervalIntegral.integral_nonneg hx₀R₀ (fun _ _ ↦ Real.sqrt_nonneg _)
    -- Compare `timeIntegrand` with `(3A / (2√2)) * (x₀ - x + ε)⁻¹` on `[a, x₀]`
    have hinv_cont : ContinuousOn (fun x ↦ (x₀ - x + eps lam)⁻¹) (Icc a x₀) := by
      refine ContinuousOn.inv₀ (by fun_prop) ?_
      intro x hx
      linarith [hx.2]
    have hinv_eq : ∫ x in a..x₀, (x₀ - x + eps lam)⁻¹ = Real.log ((a + eps lam) / eps lam) := by
      have hderiv : ∀ x ∈ uIcc a x₀,
          HasDerivAt (fun x ↦ -Real.log (x₀ - x + eps lam)) (x₀ - x + eps lam)⁻¹ x := by
        intro x hx
        rw [uIcc_of_le hax₀.le] at hx
        have hpos : x₀ - x + eps lam ≠ 0 := by linarith [hx.2]
        have hlin : HasDerivAt (fun x ↦ x₀ - x + eps lam) (-1) x := by
          simpa using ((hasDerivAt_const x x₀).sub (hasDerivAt_id x)).add_const (eps lam)
        have hlog := (hlin.log hpos).neg
        convert hlog using 1
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hinv_cont.intervalIntegrable_of_Icc hax₀.le)]
      have h1 : x₀ - x₀ + eps lam = eps lam := by ring
      have h2 : x₀ - a + eps lam = a + eps lam := by simp only [x₀, a]; ring
      rw [h1, h2, Real.log_div (by linarith) hε.ne']
      ring
    have hmono : (3 * A / (2 * Real.sqrt 2)) * ∫ x in a..x₀, (x₀ - x + eps lam)⁻¹ ≤
        ∫ x in a..x₀, timeIntegrand c lam A x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hax₀.le
        ((hinv_cont.intervalIntegrable_of_Icc hax₀.le).const_mul _) hIax ?_
      intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have hrad_pos : 0 < radicand c lam A x := radicand_pos hc.ne' hA hx_pos hlam'
      have hrad_le : radicand c lam A x ≤ 2 / (3 * A) * (x₀ - x + eps lam) ^ 2 := by
        rw [radicand_sub_critical hc.ne' hA.ne']
        have hterm1 : (2 * x - 3 * A) ^ 2 * (x + 3 * A) / (27 * A ^ 2) ≤
            2 / (3 * A) * (x₀ - x) ^ 2 := by
          have h1 : (2 * x - 3 * A) ^ 2 = 4 * (x₀ - x) ^ 2 := by simp only [x₀]; ring
          have h2 : x + 3 * A ≤ 9 * A / 2 := by
            have hx2 : x ≤ 3 * A / 2 := hx.2
            linarith
          rw [h1]
          have h3 : 4 * (x₀ - x) ^ 2 * (x + 3 * A) ≤ 4 * (x₀ - x) ^ 2 * (9 * A / 2) := by
            gcongr
          calc 4 * (x₀ - x) ^ 2 * (x + 3 * A) / (27 * A ^ 2)
              ≤ 4 * (x₀ - x) ^ 2 * (9 * A / 2) / (27 * A ^ 2) := by gcongr
            _ = 2 / (3 * A) * (x₀ - x) ^ 2 := by field_simp; ring
        have hterm2 : (lam - lam₁) / (3 * c ^ 2) * x ^ 3 ≤ 2 / (3 * A) * (eps lam) ^ 2 := by
          have hx3 : x ^ 3 ≤ x₀ ^ 3 := pow_le_pow_left₀ hx_pos.le hx.2 3
          calc (lam - lam₁) / (3 * c ^ 2) * x ^ 3
              ≤ (lam - lam₁) / (3 * c ^ 2) * x₀ ^ 3 := by gcongr
            _ = 2 / (3 * A) * (eps lam) ^ 2 := by
                rw [hε_sq]; simp only [x₀]; field_simp; ring
        have hsq : (x₀ - x) ^ 2 + (eps lam) ^ 2 ≤ (x₀ - x + eps lam) ^ 2 := by
          have hsub : 0 ≤ x₀ - x := sub_nonneg.2 hx.2
          nlinarith
        have hterm2' : (lam - 4 * c ^ 2 / (9 * A ^ 2)) / (3 * c ^ 2) * x ^ 3 ≤
            2 / (3 * A) * (eps lam) ^ 2 := hterm2
        have hmul : 2 / (3 * A) * ((x₀ - x) ^ 2 + (eps lam) ^ 2) ≤
            2 / (3 * A) * (x₀ - x + eps lam) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        linarith
      have hdenom_pos : 0 < x₀ - x + eps lam := by linarith [hx.2]
      have hdiv_ge : (3 * A / (2 * Real.sqrt 2) * (x₀ - x + eps lam)⁻¹) ^ 2 ≤
          x / radicand c lam A x := by
        have hstep1 : a / (2 / (3 * A) * (x₀ - x + eps lam) ^ 2) ≤ x / radicand c lam A x := by
          exact div_le_div₀ hx_pos.le hx.1 hrad_pos hrad_le
        have heq : (3 * A / (2 * Real.sqrt 2) * (x₀ - x + eps lam)⁻¹) ^ 2 =
            a / (2 / (3 * A) * (x₀ - x + eps lam) ^ 2) := by
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          simp only [a]
          rw [mul_pow, div_pow, mul_pow, mul_pow, hsq2]
          field_simp
          ring
        linarith
      unfold timeIntegrand
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * A / (2 * Real.sqrt 2) * (x₀ - x + eps lam)⁻¹)]
      exact Real.sqrt_le_sqrt hdiv_ge
    unfold creationTime
    rw [hsplit]
    rw [hinv_eq] at hmono
    have hC_eq : C = 1 / c * (3 * A / (2 * Real.sqrt 2)) := by
      simp only [C]; field_simp
    rw [hC_eq, mul_assoc]
    have hc_inv : 0 < 1 / c := by positivity
    nlinarith
  -- Show `C * log ((a + eps lam) / eps lam) → +∞` as `lam → lam₁⁺`
  have htend_eps : Tendsto eps (𝓝[>] lam₁) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous eps := by unfold eps; fun_prop
      have h0 : eps lam₁ = 0 := by simp [eps]
      simpa [h0] using (hcont.continuousAt (x := lam₁)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      have hδ : 0 < lam - lam₁ := sub_pos.2 hlam
      exact Real.sqrt_pos.2 (by positivity)
  have htend_ratio : Tendsto (fun lam ↦ (a + eps lam) / eps lam) (𝓝[>] lam₁) atTop := by
    have hinv : Tendsto (fun y : ℝ ↦ y⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have h1 : Tendsto (fun y : ℝ ↦ a * y⁻¹ + 1) (𝓝[>] 0) atTop :=
      (hinv.const_mul_atTop ha_pos).atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun lam ↦ a * (eps lam)⁻¹ + 1) (𝓝[>] lam₁) atTop := h1.comp htend_eps
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hδ : 0 < lam - lam₁ := sub_pos.2 hlam
    have hε : eps lam ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp
  have htend_rhs : Tendsto (fun lam ↦ C * Real.log ((a + eps lam) / eps lam))
      (𝓝[>] lam₁) atTop :=
    (Real.tendsto_log_atTop.comp htend_ratio).const_mul_atTop hC_pos
  exact tendsto_atTop_mono' _ (eventually_of_mem self_mem_nhdsWithin hbound) htend_rhs

/-! ### World period Eq. (14) and periodic world for all `λ < λ₁` (§2, no. 6) -/

/-- Half of Friedmann's world period (14):
`t_half = (1/c) ∫₀^{Θ(λ, A)} √(x / (A - x + (λ/(3c²)) x³)) dx`. -/
noncomputable def halfPeriod (c lam A : ℝ) : ℝ :=
  1 / c * ∫ x in (0 : ℝ)..(thetaRoot c lam A), timeIntegrand c lam A x

/-- Friedmann's world period (14):
`t_π = (2/c) ∫₀^{Θ(λ, A)} √(x / (A - x + (λ/(3c²)) x³)) dx`. -/
noncomputable def worldPeriod (c lam A : ℝ) : ℝ :=
  2 * halfPeriod c lam A

/-- The ascent-time integral `(1/c) ∫₀^r √(x / radicand(x)) dx` for `r ∈ [0, Θ(λ, A)]`. -/
noncomputable def ascentTime (c lam A r : ℝ) : ℝ :=
  1 / c * ∫ x in (0 : ℝ)..r, timeIntegrand c lam A x

private lemma radicand_factor_thetaRoot {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) (x : ℝ) :
    radicand c lam A x =
      (thetaRoot c lam A - x) *
        (1 - lam / (3 * c ^ 2) * (thetaRoot c lam A ^ 2 + thetaRoot c lam A * x + x ^ 2)) := by
  have hroot : radicand c lam A (thetaRoot c lam A) = 0 := radicand_thetaRoot hc hA hlam
  unfold radicand at hroot ⊢
  linear_combination hroot

private lemma radicand_quad_bounds {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    ∃ m M, 0 < m ∧ 0 < M ∧
      ∀ x ∈ Icc 0 (thetaRoot c lam A),
        m ≤ 1 - lam / (3 * c ^ 2) * (thetaRoot c lam A ^ 2 + thetaRoot c lam A * x + x ^ 2) ∧
        1 - lam / (3 * c ^ 2) * (thetaRoot c lam A ^ 2 + thetaRoot c lam A * x + x ^ 2) ≤ M := by
  set x₀ := thetaRoot c lam A
  have hx₀ : x₀ ∈ Ioo 0 (3 * A / 2) := thetaRoot_mem hc hA hlam
  have hroot : radicand c lam A x₀ = 0 := radicand_thetaRoot hc hA hlam
  have hx₀_pos : 0 < x₀ := hx₀.1
  have hq_end : 1 - lam / (3 * c ^ 2) * (3 * x₀ ^ 2) = (3 * A - 2 * x₀) / x₀ := by
    unfold radicand at hroot
    have hx₀_ne : x₀ ≠ 0 := hx₀_pos.ne'
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    field_simp at hroot ⊢
    linear_combination -1 * hroot
  have hq_end_pos : 0 < (3 * A - 2 * x₀) / x₀ := div_pos (by linarith [hx₀.2]) hx₀_pos
  refine ⟨min 1 ((3 * A - 2 * x₀) / x₀), 1 + |lam| / c ^ 2 * x₀ ^ 2,
    lt_min one_pos hq_end_pos, by positivity, ?_⟩
  intro x hx
  have hq_nonneg : 0 ≤ x₀ ^ 2 + x₀ * x + x ^ 2 := by nlinarith [hx.1, hx₀_pos]
  have hq_le : x₀ ^ 2 + x₀ * x + x ^ 2 ≤ 3 * x₀ ^ 2 := by nlinarith [hx.1, hx.2, hx₀_pos]
  constructor
  · by_cases hlam0 : lam ≤ 0
    · have h1 : lam / (3 * c ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlam0 (by positivity)
      have h2 : lam / (3 * c ^ 2) * (x₀ ^ 2 + x₀ * x + x ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h1 hq_nonneg
      exact le_trans (min_le_left _ _) (by linarith)
    · push Not at hlam0
      have h1 : 0 < lam / (3 * c ^ 2) := div_pos hlam0 (by positivity)
      have h2 : lam / (3 * c ^ 2) * (x₀ ^ 2 + x₀ * x + x ^ 2) ≤
          lam / (3 * c ^ 2) * (3 * x₀ ^ 2) := mul_le_mul_of_nonneg_left hq_le h1.le
      exact le_trans (min_le_right _ _) (by linarith [hq_end])
  · have h1 : -lam ≤ |lam| := neg_le_abs lam
    have h2 : -(lam / (3 * c ^ 2)) ≤ |lam| / (3 * c ^ 2) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : -(lam / (3 * c ^ 2)) * (x₀ ^ 2 + x₀ * x + x ^ 2) ≤
        |lam| / (3 * c ^ 2) * (3 * x₀ ^ 2) := by
      calc -(lam / (3 * c ^ 2)) * (x₀ ^ 2 + x₀ * x + x ^ 2)
          ≤ |lam| / (3 * c ^ 2) * (x₀ ^ 2 + x₀ * x + x ^ 2) :=
            mul_le_mul_of_nonneg_right h2 hq_nonneg
        _ ≤ |lam| / (3 * c ^ 2) * (3 * x₀ ^ 2) :=
            mul_le_mul_of_nonneg_left hq_le (by positivity)
    have h4 : |lam| / (3 * c ^ 2) * (3 * x₀ ^ 2) = |lam| / c ^ 2 * x₀ ^ 2 := by
      field_simp
    linarith

lemma radicand_pos_of_lt_thetaRoot {c lam A x : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) (hx0 : 0 ≤ x) (hx1 : x < thetaRoot c lam A) :
    0 < radicand c lam A x := by
  obtain ⟨m, _, hm, _, hbounds⟩ := radicand_quad_bounds hc hA hlam
  rw [radicand_factor_thetaRoot hc hA hlam x]
  have hq := (hbounds x ⟨hx0, hx1.le⟩).1
  exact mul_pos (sub_pos.2 hx1) (lt_of_lt_of_le hm hq)

private lemma timeIntegrand_continuousOn_Ico_thetaRoot {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    ContinuousOn (timeIntegrand c lam A) (Ico 0 (thetaRoot c lam A)) := by
  unfold timeIntegrand
  refine ContinuousOn.sqrt ?_
  refine ContinuousOn.div continuousOn_id (by unfold radicand; fun_prop) ?_
  intro x hx
  exact (radicand_pos_of_lt_thetaRoot hc hA hlam hx.1 hx.2).ne'

/-- §2, no. 6: for every `λ < λ₁ = 4c²/(9A²)` (in particular for every `λ < 0`), the improper
world-period integrand `√(x / (A - x + (λ/(3c²)) x³))` is integrable on `(0, Θ(λ, A))`. -/
theorem timeIntegrand_integrableOn_thetaRoot {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    MeasureTheory.IntegrableOn (timeIntegrand c lam A) (Ioo 0 (thetaRoot c lam A)) := by
  set x₀ := thetaRoot c lam A
  have hx₀_pos : 0 < x₀ := (thetaRoot_mem hc hA hlam).1
  obtain ⟨m, _, hm, _, hbounds⟩ := radicand_quad_bounds hc hA hlam
  have hrpow_ii : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 x₀ :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hcomp_ii : IntervalIntegrable (fun x : ℝ ↦ (x₀ - x) ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume 0 x₀ := by
    have h := (hrpow_ii.comp_sub_left x₀).symm
    simpa only [sub_zero, sub_self] using h
  have hdom_ii : IntervalIntegrable
      (fun x : ℝ ↦ Real.sqrt (x₀ / m) * (x₀ - x) ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 x₀ :=
    hcomp_ii.const_mul (Real.sqrt (x₀ / m))
  have hdom : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ Real.sqrt (x₀ / m) * (x₀ - x) ^ (-(1 / 2 : ℝ))) (Ioo 0 x₀) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀_pos.le).1 hdom_ii).mono_set
      Ioo_subset_Ioc_self
  have hmeas : MeasureTheory.AEStronglyMeasurable (timeIntegrand c lam A)
      (MeasureTheory.volume.restrict (Ioo 0 x₀)) :=
    ((timeIntegrand_continuousOn_Ico_thetaRoot hc hA hlam).mono
      Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
  refine hdom.mono' hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
  unfold timeIntegrand
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsub_pos : 0 < x₀ - x := sub_pos.2 hx.2
  have hrad_ge : m * (x₀ - x) ≤ radicand c lam A x := by
    rw [radicand_factor_thetaRoot hc hA hlam x]
    have hq := (hbounds x ⟨hx.1.le, hx.2.le⟩).1
    nlinarith
  have hrad_pos : 0 < radicand c lam A x := radicand_pos_of_lt_thetaRoot hc hA hlam hx.1.le hx.2
  have hdiv : x / radicand c lam A x ≤ x₀ / (m * (x₀ - x)) := by
    calc x / radicand c lam A x
        ≤ x / (m * (x₀ - x)) := div_le_div_of_nonneg_left hx.1.le (by positivity) hrad_ge
      _ ≤ x₀ / (m * (x₀ - x)) := div_le_div_of_nonneg_right hx.2.le (by positivity)
  have hrhs : Real.sqrt (x₀ / (m * (x₀ - x))) =
      Real.sqrt (x₀ / m) * (x₀ - x) ^ (-(1 / 2 : ℝ)) := by
    rw [div_mul_eq_div_div, Real.sqrt_div (by positivity),
      Real.rpow_neg hsub_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [← hrhs]
  exact Real.sqrt_le_sqrt hdiv

private lemma timeIntegrand_intervalIntegrable_thetaRoot {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume 0 (thetaRoot c lam A) := by
  have hx₀_pos : 0 < thetaRoot c lam A := (thetaRoot_mem hc hA hlam).1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀_pos.le]
  exact (timeIntegrand_integrableOn_thetaRoot hc hA hlam).congr_set_ae
    MeasureTheory.Ioo_ae_eq_Ioc.symm

/-- §2, no. 6: for every `λ < λ₁ = 4c²/(9A²)` (in particular every `λ < 0`), the half-period
integral is finite and strictly positive. -/
theorem halfPeriod_pos {c lam A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    0 < halfPeriod c lam A := by
  set x₀ := thetaRoot c lam A
  have hx₀_pos : 0 < x₀ := (thetaRoot_mem hc.ne' hA hlam).1
  have hint := timeIntegrand_intervalIntegrable_thetaRoot hc.ne' hA hlam
  have h1 : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume 0 (x₀ / 2) :=
    hint.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hx₀_pos.le]; constructor <;> linarith))
  have h2 : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume (x₀ / 2) x₀ :=
    hint.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hx₀_pos.le]; constructor <;> linarith))
  have hsplit : ∫ x in (0 : ℝ)..x₀, timeIntegrand c lam A x =
      (∫ x in (0 : ℝ)..(x₀ / 2), timeIntegrand c lam A x) +
      (∫ x in (x₀ / 2)..x₀, timeIntegrand c lam A x) :=
    (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hcont : ContinuousOn (timeIntegrand c lam A) (Icc 0 (x₀ / 2)) :=
    (timeIntegrand_continuousOn_Ico_thetaRoot hc.ne' hA hlam).mono
      (fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
  have hpos1 : 0 < ∫ x in (0 : ℝ)..(x₀ / 2), timeIntegrand c lam A x := by
    refine intervalIntegral.integral_pos (by linarith) hcont
      (fun _ _ ↦ Real.sqrt_nonneg _) ⟨x₀ / 2, ⟨by linarith, le_rfl⟩, ?_⟩
    exact Real.sqrt_pos.2 (div_pos (by linarith)
      (radicand_pos_of_lt_thetaRoot hc.ne' hA hlam (by linarith) (by linarith)))
  have hnonneg2 : 0 ≤ ∫ x in (x₀ / 2)..x₀, timeIntegrand c lam A x :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ ↦ Real.sqrt_nonneg _)
  unfold halfPeriod
  have hc1 : 0 < 1 / c := by positivity
  nlinarith

/-- §2, no. 6: the world period `t_π = 2 t_half` is strictly positive for every `λ < λ₁`. -/
theorem worldPeriod_pos {c lam A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    0 < worldPeriod c lam A := by
  unfold worldPeriod
  linarith [halfPeriod_pos hc hA hlam]

/-- Eq. (14) at `λ = 0` matches Eq. (15) exactly: `worldPeriod c 0 A = π A / c`. -/
theorem worldPeriod_zero_eq {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    worldPeriod c 0 A = π * A / c := by
  unfold worldPeriod halfPeriod timeIntegrand
  rw [thetaRoot_zero hc.ne' hA]
  have hrad : (fun x ↦ Real.sqrt (x / radicand c 0 A x)) = (fun x ↦ Real.sqrt (x / (A - x))) := by
    ext x; simp [radicand]
  rw [hrad, ← eq14_zero_interval hc.ne' hA]
  ring

/-! #### Ascent map, its inverse, and the periodic scale factor `R(t)` for all `λ < λ₁` -/

private lemma ascentTime_continuousOn {c lam A : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    ContinuousOn (ascentTime c lam A) (Icc 0 (thetaRoot c lam A)) := by
  have hx₀_pos : 0 < thetaRoot c lam A := (thetaRoot_mem hc hA hlam).1
  have hint : MeasureTheory.IntegrableOn (timeIntegrand c lam A) (uIcc 0 (thetaRoot c lam A)) := by
    rw [uIcc_of_le hx₀_pos.le]
    exact (timeIntegrand_integrableOn_thetaRoot hc hA hlam).congr_set_ae
      MeasureTheory.Ioo_ae_eq_Icc.symm
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le hx₀_pos.le] at hprim
  exact continuousOn_const.mul hprim

private lemma ascentTime_strictMonoOn {c lam A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    StrictMonoOn (ascentTime c lam A) (Icc 0 (thetaRoot c lam A)) := by
  set x₀ := thetaRoot c lam A
  have hx₀_pos : 0 < x₀ := (thetaRoot_mem hc.ne' hA hlam).1
  have hint := timeIntegrand_intervalIntegrable_thetaRoot hc.ne' hA hlam
  intro r₁ hr₁ r₂ hr₂ h12
  set rm := (r₁ + r₂) / 2
  have hrm1 : r₁ < rm := by simp only [rm]; linarith
  have hrm2 : rm < r₂ := by simp only [rm]; linarith
  have hrm_lt : rm < x₀ := by linarith [hr₂.2]
  have h01 : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume 0 r₁ :=
    hint.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hx₀_pos.le]; exact hr₁))
  have h1m : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume r₁ rm :=
    hint.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le hx₀_pos.le]; exact hr₁)
      (by rw [uIcc_of_le hx₀_pos.le]; exact ⟨by linarith [hr₁.1], hrm_lt.le⟩))
  have hm2 : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume rm r₂ :=
    hint.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le hx₀_pos.le]; exact ⟨by linarith [hr₁.1], hrm_lt.le⟩)
      (by rw [uIcc_of_le hx₀_pos.le]; exact hr₂))
  have hsplit : ∫ x in (0 : ℝ)..r₂, timeIntegrand c lam A x =
      (∫ x in (0 : ℝ)..r₁, timeIntegrand c lam A x) +
      (∫ x in r₁..rm, timeIntegrand c lam A x) +
      (∫ x in rm..r₂, timeIntegrand c lam A x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals h01 h1m,
      intervalIntegral.integral_add_adjacent_intervals (h01.trans h1m) hm2]
  have hcont : ContinuousOn (timeIntegrand c lam A) (Icc r₁ rm) :=
    (timeIntegrand_continuousOn_Ico_thetaRoot hc.ne' hA hlam).mono
      (fun x hx ↦ ⟨by linarith [hr₁.1, hx.1], lt_of_le_of_lt hx.2 hrm_lt⟩)
  have hpos : 0 < ∫ x in r₁..rm, timeIntegrand c lam A x := by
    refine intervalIntegral.integral_pos hrm1 hcont
      (fun _ _ ↦ Real.sqrt_nonneg _) ⟨rm, ⟨hrm1.le, le_rfl⟩, ?_⟩
    exact Real.sqrt_pos.2 (div_pos (by linarith [hr₁.1])
      (radicand_pos_of_lt_thetaRoot hc.ne' hA hlam (by linarith [hr₁.1]) hrm_lt))
  have hnonneg : 0 ≤ ∫ x in rm..r₂, timeIntegrand c lam A x :=
    intervalIntegral.integral_nonneg hrm2.le (fun _ _ ↦ Real.sqrt_nonneg _)
  unfold ascentTime
  rw [hsplit]
  have hc1 : 0 < 1 / c := by positivity
  nlinarith

private lemma ascentTime_hasDerivAt {c lam A r : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) (hr : r ∈ Ioo 0 (thetaRoot c lam A)) :
    HasDerivAt (ascentTime c lam A) (1 / c * timeIntegrand c lam A r) r := by
  have hx₀_pos : 0 < thetaRoot c lam A := (thetaRoot_mem hc.ne' hA hlam).1
  have hint : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume 0 r :=
    (timeIntegrand_intervalIntegrable_thetaRoot hc.ne' hA hlam).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hx₀_pos.le]; exact ⟨hr.1.le, hr.2.le⟩))
  have hcont_open : ContinuousOn (timeIntegrand c lam A) (Ioo 0 (thetaRoot c lam A)) :=
    (timeIntegrand_continuousOn_Ico_thetaRoot hc.ne' hA hlam).mono Ioo_subset_Ico_self
  have hmeas := hcont_open.stronglyMeasurableAtFilter isOpen_Ioo (μ := MeasureTheory.volume) r hr
  have hcont_at : ContinuousAt (timeIntegrand c lam A) r :=
    hcont_open.continuousAt (isOpen_Ioo.mem_nhds hr)
  exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at).const_mul (1 / c)

lemma existsUnique_ascentRadius {c lam A s : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) (hs : s ∈ Icc 0 (halfPeriod c lam A)) :
    ∃! r, r ∈ Icc 0 (thetaRoot c lam A) ∧ ascentTime c lam A r = s := by
  have hx₀_pos : 0 < thetaRoot c lam A := (thetaRoot_mem hc.ne' hA hlam).1
  have h0 : ascentTime c lam A 0 = 0 := by simp [ascentTime]
  have h1 : ascentTime c lam A (thetaRoot c lam A) = halfPeriod c lam A := rfl
  have hcont := ascentTime_continuousOn hc.ne' hA hlam
  obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc hx₀_pos.le hcont (by rw [h0, h1]; exact hs)
  refine ⟨r, ⟨hr, hrs⟩, ?_⟩
  rintro r' ⟨hr', hr's⟩
  exact (ascentTime_strictMonoOn hc hA hlam).injOn hr' hr (hr's.trans hrs.symm)

/-- The inverse of the ascent-time map on `[0, halfPeriod c lam A]`, giving the expanding branch
of the world radius `R(t)` from `0` to `Θ(λ, A)`. -/
noncomputable def ascentRadius (c lam A s : ℝ) : ℝ :=
  if h : 0 < c ∧ 0 < A ∧ lam < 4 * c ^ 2 / (9 * A ^ 2) ∧ s ∈ Icc 0 (halfPeriod c lam A) then
    (existsUnique_ascentRadius h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
  else 0

private lemma ascentRadius_spec {c lam A s : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) (hs : s ∈ Icc 0 (halfPeriod c lam A)) :
    ascentRadius c lam A s ∈ Icc 0 (thetaRoot c lam A) ∧
      ascentTime c lam A (ascentRadius c lam A s) = s := by
  have h : ascentRadius c lam A s =
      (existsUnique_ascentRadius hc hA hlam hs).exists.choose :=
    dite_eq_left_of_eq_true (eq_true ⟨hc, hA, hlam, hs⟩)
  rw [h]
  exact (existsUnique_ascentRadius hc hA hlam hs).exists.choose_spec

private lemma ascentRadius_ascentTime {c lam A r : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) (hr : r ∈ Icc 0 (thetaRoot c lam A)) :
    ascentRadius c lam A (ascentTime c lam A r) = r := by
  have hx₀_pos : 0 < thetaRoot c lam A := (thetaRoot_mem hc.ne' hA hlam).1
  have hmono := ascentTime_strictMonoOn hc hA hlam
  have h0 : ascentTime c lam A 0 = 0 := by simp [ascentTime]
  have hs : ascentTime c lam A r ∈ Icc 0 (halfPeriod c lam A) := by
    refine ⟨?_, ?_⟩
    · rw [← h0]; exact hmono.monotoneOn ⟨le_rfl, hx₀_pos.le⟩ hr hr.1
    · exact hmono.monotoneOn hr ⟨hx₀_pos.le, le_rfl⟩ hr.2
  have hspec := ascentRadius_spec hc hA hlam hs
  exact (existsUnique_ascentRadius hc hA hlam hs).unique hspec ⟨hr, rfl⟩

private lemma ascentRadius_zero {c lam A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    ascentRadius c lam A 0 = 0 := by
  have hx₀_pos : 0 < thetaRoot c lam A := (thetaRoot_mem hc.ne' hA hlam).1
  have h := ascentRadius_ascentTime hc hA hlam (r := 0) ⟨le_rfl, hx₀_pos.le⟩
  simpa [ascentTime] using h

private lemma ascentRadius_halfPeriod {c lam A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    ascentRadius c lam A (halfPeriod c lam A) = thetaRoot c lam A := by
  have hx₀_pos : 0 < thetaRoot c lam A := (thetaRoot_mem hc.ne' hA hlam).1
  exact ascentRadius_ascentTime hc hA hlam ⟨hx₀_pos.le, le_rfl⟩

private lemma ascentRadius_strictMonoOn {c lam A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    StrictMonoOn (ascentRadius c lam A) (Icc 0 (halfPeriod c lam A)) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have ⟨hr₁, ht₁⟩ := ascentRadius_spec hc hA hlam hs₁
  have ⟨hr₂, ht₂⟩ := ascentRadius_spec hc hA hlam hs₂
  exact (ascentTime_strictMonoOn hc hA hlam).lt_iff_lt hr₁ hr₂ |>.1 (by rw [ht₁, ht₂]; exact h12)

private lemma ascentRadius_mem_Ioo {c lam A s : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) (hs : s ∈ Ioo 0 (halfPeriod c lam A)) :
    ascentRadius c lam A s ∈ Ioo 0 (thetaRoot c lam A) := by
  have hT : 0 < halfPeriod c lam A := halfPeriod_pos hc hA hlam
  have hmono := ascentRadius_strictMonoOn hc hA hlam
  constructor
  · rw [← ascentRadius_zero hc hA hlam]
    exact hmono ⟨le_rfl, hT.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
  · rw [← ascentRadius_halfPeriod hc hA hlam]
    exact hmono ⟨hs.1.le, hs.2.le⟩ ⟨hT.le, le_rfl⟩ hs.2

private lemma ascentRadius_continuousOn {c lam A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    ContinuousOn (ascentRadius c lam A) (Icc 0 (halfPeriod c lam A)) := by
  set x₀ := thetaRoot c lam A
  set T := halfPeriod c lam A
  have hx₀_pos : 0 < x₀ := (thetaRoot_mem hc.ne' hA hlam).1
  have hmono := ascentTime_strictMonoOn hc hA hlam
  have h0 : ascentTime c lam A 0 = 0 := by simp [ascentTime]
  let e : Icc 0 x₀ ≃o Icc 0 T :=
    { toFun := fun r ↦ ⟨ascentTime c lam A r.1,
        ⟨by have := hmono.monotoneOn ⟨le_rfl, hx₀_pos.le⟩ r.2 r.2.1; linarith [h0],
         hmono.monotoneOn r.2 ⟨hx₀_pos.le, le_rfl⟩ r.2.2⟩⟩
      invFun := fun s ↦ ⟨ascentRadius c lam A s.1, (ascentRadius_spec hc hA hlam s.2).1⟩
      left_inv := fun r ↦ Subtype.ext (ascentRadius_ascentTime hc hA hlam r.2)
      right_inv := fun s ↦ Subtype.ext (ascentRadius_spec hc hA hlam s.2).2
      map_rel_iff' := fun {r₁ r₂} ↦ hmono.le_iff_le r₁.2 r₂.2 }
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp e.toHomeomorph.symm.continuous

private lemma ascentRadius_hasDerivAt {c lam A s : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) (hs : s ∈ Ioo 0 (halfPeriod c lam A)) :
    HasDerivAt (ascentRadius c lam A)
      ((1 / c * timeIntegrand c lam A (ascentRadius c lam A s))⁻¹) s := by
  set r := ascentRadius c lam A s
  have hr : r ∈ Ioo 0 (thetaRoot c lam A) := ascentRadius_mem_Ioo hc hA hlam hs
  have hT_deriv : HasDerivAt (ascentTime c lam A) (1 / c * timeIntegrand c lam A r) r :=
    ascentTime_hasDerivAt hc hA hlam hr
  have hT_ne : 1 / c * timeIntegrand c lam A r ≠ 0 := by
    have hti_pos : 0 < timeIntegrand c lam A r :=
      Real.sqrt_pos.2 (div_pos hr.1 (radicand_pos_of_lt_thetaRoot hc.ne' hA hlam hr.1.le hr.2))
    positivity
  have hcont_at : ContinuousAt (ascentRadius c lam A) s :=
    ((ascentRadius_continuousOn hc hA hlam).mono Ioo_subset_Icc_self).continuousAt
      (isOpen_Ioo.mem_nhds hs)
  have hev : ∀ᶠ u in 𝓝 s, ascentTime c lam A (ascentRadius c lam A u) = u := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    exact (ascentRadius_spec hc hA hlam ⟨hu.1.le, hu.2.le⟩).2
  exact HasDerivAt.of_local_left_inverse hcont_at hT_deriv hT_ne hev

private lemma ascentRadius_tendsto_slope_peak {c lam A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    Tendsto (fun s ↦ (ascentRadius c lam A s - thetaRoot c lam A) / (s - halfPeriod c lam A))
      (𝓝[<] (halfPeriod c lam A)) (𝓝 0) := by
  set x₀ := thetaRoot c lam A
  set T := halfPeriod c lam A
  have hx₀_pos : 0 < x₀ := (thetaRoot_mem hc.ne' hA hlam).1
  have hT_pos : 0 < T := halfPeriod_pos hc hA hlam
  obtain ⟨_, M, _, hM, hbounds⟩ := radicand_quad_bounds hc.ne' hA hlam
  set K := 2 / c * Real.sqrt (x₀ / (2 * M))
  have hK_pos : 0 < K := by positivity
  set s_mid := ascentTime c lam A (x₀ / 2)
  have hs_mid_lt : s_mid < T :=
    ascentTime_strictMonoOn hc hA hlam ⟨by linarith, by linarith⟩ ⟨hx₀_pos.le, le_rfl⟩
      (by linarith)
  have hs_mid_pos : 0 < s_mid := by
    rw [← show ascentTime c lam A 0 = 0 by simp [ascentTime]]
    exact ascentTime_strictMonoOn hc hA hlam ⟨le_rfl, hx₀_pos.le⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have hhint := timeIntegrand_intervalIntegrable_thetaRoot hc.ne' hA hlam
  -- Bound the slope on `(s_mid, T)`
  have hslope_le : ∀ s ∈ Ioo s_mid T,
      0 ≤ (ascentRadius c lam A s - x₀) / (s - T) ∧
      (ascentRadius c lam A s - x₀) / (s - T) ≤
        Real.sqrt (x₀ - ascentRadius c lam A s) / K := by
    intro s hs
    have hs_mem : s ∈ Ioo 0 T := ⟨lt_trans hs_mid_pos hs.1, hs.2⟩
    set r := ascentRadius c lam A s
    have hr_mem : r ∈ Ioo 0 x₀ := ascentRadius_mem_Ioo hc hA hlam hs_mem
    have hr_ge : x₀ / 2 < r := by
      have h1 : ascentRadius c lam A s_mid = x₀ / 2 :=
        ascentRadius_ascentTime hc hA hlam ⟨by linarith, by linarith⟩
      rw [← h1]
      exact ascentRadius_strictMonoOn hc hA hlam ⟨hs_mid_pos.le, hs_mid_lt.le⟩
        ⟨hs_mem.1.le, hs_mem.2.le⟩ hs.1
    have hT_sub : T - s = 1 / c * ∫ x in r..x₀, timeIntegrand c lam A x := by
      have h0r : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume 0 r :=
        hhint.mono_set (uIcc_subset_uIcc_left
          (by rw [uIcc_of_le hx₀_pos.le]; exact ⟨hr_mem.1.le, hr_mem.2.le⟩))
      have hrx : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume r x₀ :=
        hhint.mono_set (uIcc_subset_uIcc_right
          (by rw [uIcc_of_le hx₀_pos.le]; exact ⟨hr_mem.1.le, hr_mem.2.le⟩))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h0r hrx
      have htr : ascentTime c lam A r = s :=
        (ascentRadius_spec hc hA hlam ⟨hs_mem.1.le, hs_mem.2.le⟩).2
      have hT_def : T = 1 / c * ∫ x in (0 : ℝ)..x₀, timeIntegrand c lam A x := rfl
      unfold ascentTime at htr
      rw [hT_def, ← hsplit, ← htr]
      ring
    -- Lower bound `∫_r^{x₀} timeIntegrand ≥ √(x₀/(2M)) * 2 √(x₀ - r)`
    have hrpow_ii : IntervalIntegrable (fun x : ℝ ↦ (x₀ - x) ^ (-(1 / 2 : ℝ)))
        MeasureTheory.volume r x₀ := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)))
          MeasureTheory.volume 0 (x₀ - r) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h1 := (h0.comp_sub_left x₀).symm
      simpa only [sub_zero, sub_sub_cancel] using h1
    have hrpow_eval : ∫ x in r..x₀, (x₀ - x) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt (x₀ - r) := by
      rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) x₀]
      simp only [sub_self]
      rw [integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))]
      rw [Real.zero_rpow (by norm_num), sub_zero]
      have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [hexp, ← Real.sqrt_eq_rpow]
      ring
    have hrx_ii : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume r x₀ :=
      hhint.mono_set (uIcc_subset_uIcc_right
        (by rw [uIcc_of_le hx₀_pos.le]; exact ⟨hr_mem.1.le, hr_mem.2.le⟩))
    have hint_ge : Real.sqrt (x₀ / (2 * M)) * (2 * Real.sqrt (x₀ - r)) ≤
        ∫ x in r..x₀, timeIntegrand c lam A x := by
      rw [← hrpow_eval, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict hr_mem.2.le
        (hrpow_ii.const_mul _) hrx_ii ?_
      have hae : ∀ᵐ x ∂MeasureTheory.volume.restrict (Icc r x₀), x ∈ Ioo r x₀ := by
        rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc]
        exact MeasureTheory.ae_restrict_mem measurableSet_Ioo
      filter_upwards [hae] with x hx
      have hx_pos : 0 < x := lt_trans hr_mem.1 hx.1
      have hsub_pos : 0 < x₀ - x := sub_pos.2 hx.2
      have hrad_pos : 0 < radicand c lam A x :=
        radicand_pos_of_lt_thetaRoot hc.ne' hA hlam hx_pos.le hx.2
      have hrad_le : radicand c lam A x ≤ M * (x₀ - x) := by
        rw [radicand_factor_thetaRoot hc.ne' hA hlam x]
        have hq := (hbounds x ⟨hx_pos.le, hx.2.le⟩).2
        nlinarith
      have hdiv_ge : (x₀ / 2) / (M * (x₀ - x)) ≤ x / radicand c lam A x := by
        calc (x₀ / 2) / (M * (x₀ - x))
            ≤ x / (M * (x₀ - x)) :=
              div_le_div_of_nonneg_right (by linarith [hr_ge, hx.1]) (by positivity)
          _ ≤ x / radicand c lam A x :=
              div_le_div_of_nonneg_left hx_pos.le hrad_pos hrad_le
      have hlhs : Real.sqrt (x₀ / (2 * M)) * (x₀ - x) ^ (-(1 / 2 : ℝ)) =
          Real.sqrt ((x₀ / 2) / (M * (x₀ - x))) := by
        have h1 : (x₀ / 2) / (M * (x₀ - x)) = (x₀ / (2 * M)) / (x₀ - x) := by field_simp
        rw [h1, Real.rpow_neg hsub_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
          ← Real.sqrt_div (by positivity)]
      rw [hlhs]
      exact Real.sqrt_le_sqrt hdiv_ge
    have hTs_ge : K * Real.sqrt (x₀ - r) ≤ T - s := by
      rw [hT_sub]
      have hK_eq : K * Real.sqrt (x₀ - r) =
          1 / c * (Real.sqrt (x₀ / (2 * M)) * (2 * Real.sqrt (x₀ - r))) := by
        simp only [K]; ring
      rw [hK_eq]
      exact mul_le_mul_of_nonneg_left hint_ge (by positivity)
    have hrew : (r - x₀) / (s - T) = (x₀ - r) / (T - s) := by
      have hne1 : s - T ≠ 0 := sub_ne_zero.2 hs.2.ne
      have hne2 : T - s ≠ 0 := sub_ne_zero.2 hs.2.ne'
      field_simp
      ring
    rw [hrew]
    constructor
    · exact div_nonneg (sub_nonneg.2 hr_mem.2.le) (sub_nonneg.2 hs.2.le)
    · have hsub_pos : 0 < x₀ - r := sub_pos.2 hr_mem.2
      have hsq_pos : 0 < Real.sqrt (x₀ - r) := Real.sqrt_pos.2 hsub_pos
      calc (x₀ - r) / (T - s)
          ≤ (x₀ - r) / (K * Real.sqrt (x₀ - r)) :=
            div_le_div_of_nonneg_left hsub_pos.le (by positivity) hTs_ge
        _ = Real.sqrt (x₀ - r) / K := by
            have hsq : Real.sqrt (x₀ - r) ^ 2 = x₀ - r := Real.sq_sqrt hsub_pos.le
            field_simp
            linarith
  have htend_r' : Tendsto (ascentRadius c lam A) (𝓝[<] T) (𝓝 x₀) := by
    have hc_at : Tendsto (ascentRadius c lam A) (𝓝[Icc 0 T] T)
        (𝓝 (ascentRadius c lam A T)) :=
      (ascentRadius_continuousOn hc hA hlam T ⟨hT_pos.le, le_rfl⟩).tendsto
    have hT_eq : ascentRadius c lam A T = x₀ := ascentRadius_halfPeriod hc hA hlam
    rw [hT_eq] at hc_at
    have hmem : Ioo s_mid T ∈ 𝓝[<] T := Ioo_mem_nhdsLT hs_mid_lt
    have hle : 𝓝[<] T ≤ 𝓝[Icc 0 T] T :=
      le_inf nhdsWithin_le_nhds
        (Filter.le_principal_iff.2
          (Filter.mem_of_superset hmem (fun s hs ↦ ⟨le_trans hs_mid_pos.le hs.1.le, hs.2.le⟩)))
    exact hc_at.mono_left hle
  have htend_ub : Tendsto (fun s ↦ Real.sqrt (x₀ - ascentRadius c lam A s) / K)
      (𝓝[<] T) (𝓝 0) := by
    have h1 : Tendsto (fun s ↦ x₀ - ascentRadius c lam A s) (𝓝[<] T) (𝓝 (x₀ - x₀)) :=
      tendsto_const_nhds.sub htend_r'
    rw [sub_self] at h1
    have h2 : Tendsto (fun s ↦ Real.sqrt (x₀ - ascentRadius c lam A s) / K)
        (𝓝[<] T) (𝓝 (Real.sqrt 0 / K)) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp h1).div_const K
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_ub ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hs_mid_lt] with s hs
    exact (hslope_le s hs).1
  · filter_upwards [Ioo_mem_nhdsLT hs_mid_lt] with s hs
    exact (hslope_le s hs).2

/-- Folded time coordinate in `[0, T]`, periodic with period `2T` and symmetric about `T`. -/
noncomputable def foldTime (T t : ℝ) : ℝ :=
  min (t - 2 * T * ↑⌊t / (2 * T)⌋) (2 * T - (t - 2 * T * ↑⌊t / (2 * T)⌋))

private lemma foldTime_mem {T : ℝ} (hT : 0 < T) (t : ℝ) : foldTime T t ∈ Icc 0 T := by
  unfold foldTime
  set k : ℤ := ⌊t / (2 * T)⌋
  have h1 : (k : ℝ) ≤ t / (2 * T) := Int.floor_le _
  have h2 : t / (2 * T) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h2T : 0 < 2 * T := by positivity
  have hu0 : 0 ≤ t - 2 * T * (k : ℝ) := by
    have := (le_div_iff₀ h2T).1 h1; linarith
  have hu2 : t - 2 * T * (k : ℝ) < 2 * T := by
    have := (div_lt_iff₀ h2T).1 h2; linarith
  constructor
  · exact le_min hu0 (by linarith)
  · by_cases hle : t - 2 * T * (k : ℝ) ≤ T
    · exact le_trans (min_le_left _ _) hle
    · exact le_trans (min_le_right _ _) (by linarith)

private lemma foldTime_zero {T : ℝ} (hT : 0 < T) : foldTime T 0 = 0 := by
  unfold foldTime
  simp only [zero_div, Int.floor_zero, Int.cast_zero, mul_zero, sub_zero]
  exact min_eq_left (by linarith)

private lemma foldTime_self {T : ℝ} (hT : 0 < T) : foldTime T T = T := by
  unfold foldTime
  have hdiv : T / (2 * T) = 1 / 2 := by field_simp
  have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by norm_num, by norm_num⟩
  rw [hdiv, hfl]
  simp only [Int.cast_zero, mul_zero, sub_zero]
  have : 2 * T - T = T := by ring
  rw [this, min_self]

private lemma foldTime_periodic {T : ℝ} (hT : 0 < T) (t : ℝ) :
    foldTime T (t + 2 * T) = foldTime T t := by
  unfold foldTime
  have h2T : 2 * T ≠ 0 := by positivity
  have hdiv : (t + 2 * T) / (2 * T) = t / (2 * T) + 1 := by field_simp
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  have heq : t + 2 * T - 2 * T * ((⌊t / (2 * T)⌋ : ℝ) + 1) =
      t - 2 * T * (⌊t / (2 * T)⌋ : ℝ) := by ring
  rw [heq]

private lemma foldTime_two_mul {T : ℝ} (hT : 0 < T) : foldTime T (2 * T) = 0 := by
  simpa using (foldTime_periodic hT 0).trans (foldTime_zero hT)

private lemma floor_const_on_Ico {T : ℝ} (hT : 0 < T) (k : ℤ) {s : ℝ}
    (hs1 : 2 * T * (k : ℝ) ≤ s) (hs2 : s < 2 * T * ((k : ℝ) + 1)) :
    ⌊s / (2 * T)⌋ = k := by
  rw [Int.floor_eq_iff]
  have h2T : 0 < 2 * T := by positivity
  constructor
  · rw [le_div_iff₀ h2T]; linarith
  · rw [div_lt_iff₀ h2T]; linarith

private lemma foldTime_continuous {T : ℝ} (hT : 0 < T) : Continuous (foldTime T) := by
  rw [continuous_iff_continuousAt]
  intro t
  set k : ℤ := ⌊t / (2 * T)⌋
  set u := t - 2 * T * (k : ℝ)
  have h2T : 0 < 2 * T := by positivity
  have hu0 : 0 ≤ u := by
    have := (le_div_iff₀ h2T).1 (Int.floor_le (t / (2 * T))); linarith
  have hu2 : u < 2 * T := by
    have := (div_lt_iff₀ h2T).1 (Int.lt_floor_add_one (t / (2 * T))); linarith
  rcases hu0.eq_or_lt with hu_eq | hu_pos
  · -- Near `t = 2*T*k`, `foldTime T s = |s - t|`
    have ht_eq : t = 2 * T * (k : ℝ) := by linarith
    have hev : foldTime T =ᶠ[𝓝 t] fun s ↦ |s - t| := by
      filter_upwards [Ioo_mem_nhds (by linarith : t - T < t) (by linarith : t < t + T)] with s hs
      by_cases hst : t ≤ s
      · have hfl : ⌊s / (2 * T)⌋ = k :=
          floor_const_on_Ico hT k (by linarith) (by linarith [hs.2])
        unfold foldTime
        rw [hfl]
        rw [abs_of_nonneg (sub_nonneg.2 hst)]
        have h1 : s - 2 * T * (k : ℝ) = s - t := by linarith
        rw [h1, min_eq_left (by linarith [hs.2])]
      · push Not at hst
        have hfl : ⌊s / (2 * T)⌋ = k - 1 := by
          refine floor_const_on_Ico hT (k - 1) ?_ ?_
          · push_cast; linarith [hs.1]
          · push_cast; linarith
        unfold foldTime
        rw [hfl]
        rw [abs_of_neg (sub_neg.2 hst)]
        push_cast
        have h1 : s - 2 * T * ((k : ℝ) - 1) = 2 * T + (s - t) := by linarith
        rw [h1, min_eq_right (by linarith [hs.1])]
        ring
    exact (continuous_id.sub continuous_const).abs.continuousAt.congr hev.symm
  · -- On `(2*T*k, 2*T*(k+1))`, `⌊s/(2*T)⌋ = k` is locally constant
    have hev : foldTime T =ᶠ[𝓝 t]
        fun s ↦ min (s - 2 * T * (k : ℝ)) (2 * T - (s - 2 * T * (k : ℝ))) := by
      filter_upwards [Ioo_mem_nhds (by linarith : 2 * T * (k : ℝ) < t)
        (by linarith : t < 2 * T * ((k : ℝ) + 1))] with s hs
      unfold foldTime
      rw [floor_const_on_Ico hT k hs.1.le hs.2]
    have hcont : Continuous
        (fun s ↦ min (s - 2 * T * (k : ℝ)) (2 * T - (s - 2 * T * (k : ℝ)))) :=
      (continuous_id.sub continuous_const).min
        (continuous_const.sub (continuous_id.sub continuous_const))
    exact hcont.continuousAt.congr hev.symm

/-- §2, no. 6: the periodic world radius `R(t)` for any `λ < λ₁ = 4c²/(9A²)` (in particular
for every `λ < 0`), defined by inverting the elliptic integral (7) on `[0, t_half]` and
extending symmetrically and periodically with period `t_π = 2 t_half` (14). -/
noncomputable def generalPeriodicWorld (c lam A t : ℝ) : ℝ :=
  ascentRadius c lam A (foldTime (halfPeriod c lam A) t)

/-- §2, no. 6: `generalPeriodicWorld c lam A` is continuous on `ℝ`. -/
theorem generalPeriodicWorld_continuous {c lam A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    Continuous (generalPeriodicWorld c lam A) := by
  have hT := halfPeriod_pos hc hA hlam
  exact (ascentRadius_continuousOn hc hA hlam).comp_continuous (foldTime_continuous hT)
    (foldTime_mem hT)

/-- §2, no. 6: `R(0) = 0`. -/
theorem generalPeriodicWorld_zero {c lam A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    generalPeriodicWorld c lam A 0 = 0 := by
  unfold generalPeriodicWorld
  rw [foldTime_zero (halfPeriod_pos hc hA hlam), ascentRadius_zero hc hA hlam]

/-- §2, no. 6: at half the period `t = t_half`, `R` reaches its maximum `x₀ = Θ(λ, A)`. -/
theorem generalPeriodicWorld_half {c lam A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    generalPeriodicWorld c lam A (halfPeriod c lam A) = thetaRoot c lam A := by
  unfold generalPeriodicWorld
  rw [foldTime_self (halfPeriod_pos hc hA hlam), ascentRadius_halfPeriod hc hA hlam]

/-- §2, no. 6: `R` returns to `0` at `t = t_π = worldPeriod c lam A`. -/
theorem generalPeriodicWorld_period {c lam A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) :
    generalPeriodicWorld c lam A (worldPeriod c lam A) = 0 := by
  unfold generalPeriodicWorld worldPeriod
  rw [foldTime_two_mul (halfPeriod_pos hc hA hlam), ascentRadius_zero hc hA hlam]

/-- §2, no. 6: `R(t)` is periodic with period `t_π = worldPeriod c lam A`. -/
theorem generalPeriodicWorld_periodic {c lam A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) (t : ℝ) :
    generalPeriodicWorld c lam A (t + worldPeriod c lam A) =
      generalPeriodicWorld c lam A t := by
  unfold generalPeriodicWorld worldPeriod
  rw [foldTime_periodic (halfPeriod_pos hc hA hlam)]

/-- §2, no. 6: the radius oscillates between `0` and `x₀ = Θ(λ, A)`. -/
theorem generalPeriodicWorld_bounds {c lam A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2)) (t : ℝ) :
    0 ≤ generalPeriodicWorld c lam A t ∧
      generalPeriodicWorld c lam A t ≤ thetaRoot c lam A :=
  (ascentRadius_spec hc hA hlam (foldTime_mem (halfPeriod_pos hc hA hlam) t)).1

/-- §2, no. 6: for every `λ < λ₁ = 4c²/(9A²)` (including every `λ < 0`), `generalPeriodicWorld`
solves Friedmann's equation (6) at every time `t` where `R(t) ≠ 0`, including the smooth maxima
`R(t) = Θ(λ, A)` where `R'(t) = 0`. -/
theorem generalPeriodicWorld_eq6 {c lam A t : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlam : lam < 4 * c ^ 2 / (9 * A ^ 2))
    (hR : generalPeriodicWorld c lam A t ≠ 0) :
    ∃ R', HasDerivAt (generalPeriodicWorld c lam A) R' t ∧
      eq6 c lam A (generalPeriodicWorld c lam A t) R' := by
  set T := halfPeriod c lam A
  set x₀ := thetaRoot c lam A
  have hT : 0 < T := halfPeriod_pos hc hA hlam
  have h2T : 0 < 2 * T := by positivity
  set k : ℤ := ⌊t / (2 * T)⌋
  set u := t - 2 * T * (k : ℝ)
  have hu0 : 0 ≤ u := by
    have := (le_div_iff₀ h2T).1 (Int.floor_le (t / (2 * T))); linarith
  have hu2 : u < 2 * T := by
    have := (div_lt_iff₀ h2T).1 (Int.lt_floor_add_one (t / (2 * T))); linarith
  have hu_pos : 0 < u := by
    rcases hu0.eq_or_lt with hu_eq | hpos
    · exfalso; apply hR
      unfold generalPeriodicWorld foldTime
      have : t - 2 * T * (k : ℝ) = 0 := hu_eq.symm
      rw [show (⌊t / (2 * T)⌋ : ℤ) = k from rfl, this, min_eq_left (by linarith),
        ascentRadius_zero hc hA hlam]
    · exact hpos
  rcases lt_trichotomy u T with hu_lt | hu_eq | hu_gt
  · -- Ascending branch: `0 < u < T`
    have hu_mem : u ∈ Ioo 0 T := ⟨hu_pos, hu_lt⟩
    have hfold_ev : foldTime T =ᶠ[𝓝 t] fun s ↦ s - 2 * T * (k : ℝ) := by
      filter_upwards [Ioo_mem_nhds (by linarith : 2 * T * (k : ℝ) < t)
        (by linarith : t < 2 * T * (k : ℝ) + T)] with s hs
      unfold foldTime
      rw [floor_const_on_Ico hT k hs.1.le (by linarith [hs.2])]
      exact min_eq_left (by linarith [hs.2])
    have hR_ev : generalPeriodicWorld c lam A =ᶠ[𝓝 t]
        ascentRadius c lam A ∘ fun s ↦ s - 2 * T * (k : ℝ) := by
      filter_upwards [hfold_ev] with s hs
      unfold generalPeriodicWorld
      simp only [Function.comp_apply]
      rw [show halfPeriod c lam A = T from rfl, hs]
    have hlin : HasDerivAt (fun s ↦ s - 2 * T * (k : ℝ)) 1 t :=
      (hasDerivAt_id' t).sub_const (2 * T * (k : ℝ))
    have hder_a := ascentRadius_hasDerivAt hc hA hlam hu_mem
    have hder : HasDerivAt (generalPeriodicWorld c lam A)
        ((1 / c * timeIntegrand c lam A (ascentRadius c lam A u))⁻¹ * 1) t :=
      (HasDerivAt.comp t hder_a hlin).congr_of_eventuallyEq hR_ev
    have hfold_t : foldTime T t = u := hfold_ev.self_of_nhds
    have hRt : generalPeriodicWorld c lam A t = ascentRadius c lam A u := by
      unfold generalPeriodicWorld
      rw [show halfPeriod c lam A = T from rfl, hfold_t]
    have hr_mem : ascentRadius c lam A u ∈ Ioo 0 x₀ := ascentRadius_mem_Ioo hc hA hlam hu_mem
    have hrad_pos : 0 < radicand c lam A (ascentRadius c lam A u) :=
      radicand_pos_of_lt_thetaRoot hc.ne' hA hlam hr_mem.1.le hr_mem.2
    refine ⟨_, hder, ?_⟩
    rw [hRt]
    unfold eq6 timeIntegrand
    unfold radicand at hrad_pos ⊢
    rw [mul_one, inv_pow, mul_pow, Real.sq_sqrt (div_nonneg hr_mem.1.le hrad_pos.le)]
    field_simp
  · -- Peak: `u = T`, `R(t) = x₀`, `R'(t) = 0`
    have ht_eq : t = 2 * T * (k : ℝ) + T := by linarith
    have hfold_ev : foldTime T =ᶠ[𝓝 t] fun s ↦ T - |s - t| := by
      filter_upwards [Ioo_mem_nhds (by linarith : t - T < t) (by linarith : t < t + T)] with s hs
      unfold foldTime
      rw [floor_const_on_Ico hT k (by linarith [hs.1]) (by linarith [hs.2])]
      have h1 : s - 2 * T * (k : ℝ) = T + (s - t) := by linarith
      rw [h1]
      by_cases hst : t ≤ s
      · rw [abs_of_nonneg (sub_nonneg.2 hst), min_eq_right (by linarith)]
        ring
      · push Not at hst
        rw [abs_of_neg (sub_neg.2 hst), min_eq_left (by linarith)]
        ring
    have hfold_t : foldTime T t = T := by
      simpa using hfold_ev.self_of_nhds
    have hRt : generalPeriodicWorld c lam A t = x₀ := by
      unfold generalPeriodicWorld
      rw [show halfPeriod c lam A = T from rfl, hfold_t, ascentRadius_halfPeriod hc hA hlam]
    have hder : HasDerivAt (generalPeriodicWorld c lam A) 0 t := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hslope_peak := ascentRadius_tendsto_slope_peak hc hA hlam
      have htend_abs : Tendsto (fun s ↦ T - |s - t|) (𝓝[≠] t) (𝓝[<] T) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hcont : Continuous (fun s ↦ T - |s - t|) :=
            continuous_const.sub (continuous_id.sub continuous_const).abs
          simpa using (hcont.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          have hne : s - t ≠ 0 := sub_ne_zero.2 hs
          have habs : 0 < |s - t| := abs_pos.2 hne
          change T - |s - t| < T
          linarith
      have hcomp : Tendsto
          (fun s ↦ (ascentRadius c lam A (T - |s - t|) - x₀) / (T - |s - t| - T))
          (𝓝[≠] t) (𝓝 0) :=
        hslope_peak.comp htend_abs
      have hcomp_abs : Tendsto
          (fun s ↦ |(ascentRadius c lam A (T - |s - t|) - x₀) / (T - |s - t| - T)|)
          (𝓝[≠] t) (𝓝 0) := by
        simpa using hcomp.abs
      refine squeeze_zero_norm' ?_ hcomp_abs
      have hmem : {s | foldTime T s = T - |s - t|} ∈ 𝓝[≠] t :=
        nhdsWithin_le_nhds hfold_ev
      filter_upwards [hmem, self_mem_nhdsWithin] with s hs hne
      rw [slope_def_field, hRt]
      unfold generalPeriodicWorld
      rw [show halfPeriod c lam A = T from rfl, hs, Real.norm_eq_abs, abs_div, abs_div]
      have h1 : |T - |s - t| - T| = |s - t| := by
        have : T - |s - t| - T = -|s - t| := by ring
        rw [this, abs_neg, abs_abs]
      rw [h1]
    refine ⟨0, hder, ?_⟩
    rw [hRt]
    have hroot : radicand c lam A x₀ = 0 := radicand_thetaRoot hc.ne' hA hlam
    unfold eq6
    unfold radicand at hroot
    rw [hroot]
    ring
  · -- Descending branch: `T < u < 2 * T`
    set v := 2 * T - u
    have hv_mem : v ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
    have hfold_ev : foldTime T =ᶠ[𝓝 t] fun s ↦ 2 * T * ((k : ℝ) + 1) - s := by
      filter_upwards [Ioo_mem_nhds (by linarith : 2 * T * (k : ℝ) + T < t)
        (by linarith : t < 2 * T * ((k : ℝ) + 1))] with s hs
      unfold foldTime
      rw [floor_const_on_Ico hT k (by linarith [hs.1]) hs.2]
      rw [min_eq_right (by linarith [hs.1])]
      ring
    have hR_ev : generalPeriodicWorld c lam A =ᶠ[𝓝 t]
        ascentRadius c lam A ∘ fun s ↦ 2 * T * ((k : ℝ) + 1) - s := by
      filter_upwards [hfold_ev] with s hs
      unfold generalPeriodicWorld
      simp only [Function.comp_apply]
      rw [show halfPeriod c lam A = T from rfl, hs]
    have hlin : HasDerivAt (fun s ↦ 2 * T * ((k : ℝ) + 1) - s) (-1) t :=
      (hasDerivAt_id' t).const_sub (2 * T * ((k : ℝ) + 1))
    have hv_eq : 2 * T * ((k : ℝ) + 1) - t = v := by simp only [v, u]; ring
    have hder_a := ascentRadius_hasDerivAt hc hA hlam hv_mem
    rw [← hv_eq] at hder_a
    have hder : HasDerivAt (generalPeriodicWorld c lam A)
        ((1 / c * timeIntegrand c lam A (ascentRadius c lam A (2 * T * ((k : ℝ) + 1) - t)))⁻¹ *
          (-1)) t :=
      (HasDerivAt.comp t hder_a hlin).congr_of_eventuallyEq hR_ev
    have hfold_t : foldTime T t = v := by
      rw [← hv_eq]; exact hfold_ev.self_of_nhds
    have hRt : generalPeriodicWorld c lam A t = ascentRadius c lam A v := by
      unfold generalPeriodicWorld
      rw [show halfPeriod c lam A = T from rfl, hfold_t]
    have hr_mem : ascentRadius c lam A v ∈ Ioo 0 x₀ := ascentRadius_mem_Ioo hc hA hlam hv_mem
    have hrad_pos : 0 < radicand c lam A (ascentRadius c lam A v) :=
      radicand_pos_of_lt_thetaRoot hc.ne' hA hlam hr_mem.1.le hr_mem.2
    refine ⟨_, hder, ?_⟩
    rw [hRt, hv_eq]
    unfold eq6 timeIntegrand
    unfold radicand at hrad_pos ⊢
    rw [mul_neg_one, neg_sq, inv_pow, mul_pow, Real.sq_sqrt (div_nonneg hr_mem.1.le hrad_pos.le)]
    field_simp

/-- §2, no. 6 (bundled summary for every `λ < 0`): for every `λ < 0` and `A > 0`, the cubic
`A - x + (λ/(3c²)) x³` has a unique positive root `x₀ ∈ (0, A)`, the half-period integral
`t_half = (1/c) ∫₀^{x₀} √(x / radicand) dx` is finite and strictly positive, and there exists a
continuous periodic scale factor `R : ℝ → ℝ` with finite period `t_π = 2 t_half` oscillating
between `0` and `x₀` that solves Friedmann's equation (6) wherever `R(t) ≠ 0`. -/
theorem periodic_world_of_neg {c lam A : ℝ} (hc : 0 < c) (hA : 0 < A) (hlam : lam < 0) :
    thetaRoot c lam A ∈ Ioo 0 A ∧
      MeasureTheory.IntegrableOn (timeIntegrand c lam A) (Ioo 0 (thetaRoot c lam A)) ∧
      0 < worldPeriod c lam A ∧
      Continuous (generalPeriodicWorld c lam A) ∧
      generalPeriodicWorld c lam A 0 = 0 ∧
      generalPeriodicWorld c lam A (halfPeriod c lam A) = thetaRoot c lam A ∧
      (∀ t, generalPeriodicWorld c lam A (t + worldPeriod c lam A) =
        generalPeriodicWorld c lam A t) ∧
      (∀ t, 0 ≤ generalPeriodicWorld c lam A t ∧
        generalPeriodicWorld c lam A t ≤ thetaRoot c lam A) ∧
      (∀ t, generalPeriodicWorld c lam A t ≠ 0 →
        ∃ R', HasDerivAt (generalPeriodicWorld c lam A) R' t ∧
          eq6 c lam A (generalPeriodicWorld c lam A t) R') := by
  have hlam' : lam < 4 * c ^ 2 / (9 * A ^ 2) := lt_trans hlam (by positivity)
  exact ⟨thetaRoot_mem_of_neg hc.ne' hA hlam,
    timeIntegrand_integrableOn_thetaRoot hc.ne' hA hlam',
    worldPeriod_pos hc hA hlam',
    generalPeriodicWorld_continuous hc hA hlam',
    generalPeriodicWorld_zero hc hA hlam',
    generalPeriodicWorld_half hc hA hlam',
    generalPeriodicWorld_periodic hc hA hlam',
    generalPeriodicWorld_bounds hc hA hlam',
    fun _ hR ↦ generalPeriodicWorld_eq6 hc hA hlam' hR⟩

end SovietLean.Friedmann1922
