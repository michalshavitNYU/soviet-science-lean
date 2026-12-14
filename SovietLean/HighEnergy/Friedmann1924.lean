module

public import SovietLean.HighEnergy.Friedmann1922
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Friedmann (1924), *Über die Möglichkeit einer Welt mit konstanter negativer Krümmung des Raumes*

Entry: `entries/high-energy/1924-friedmann-negative-kruemmung/`.
Companion of `SovietLean.HighEnergy.Friedmann1922` (entry `1922-friedmann-kruemmung-des-raumes`).

**Setting.** Friedmann keeps the field equations (A), (B), (C) of his 1922 note and replaces the
spherical space by a space of constant *negative* curvature `-1/R²`, written in the half-space
(Poincaré) form

  `ds² = R²(dx₁² + dx₂² + dx₃²)/x₃² + M² dx₄²`                    (D′)
  `dτ² = -(R²/c²)(dx₁² + dx₂² + dx₃²)/x₃² + M² dx₄²`              (D″)

with `R = R(x₄)` and `M` a function of all four coordinates. (D′) is a definite form, (D″) the
indefinite one obtained "by a change of notation".

* **§2, nos. 1–2: stationary worlds** (`R' = 0`). In the form (D′) the equations (A) with
  `i, k = 1, 2, 3` give the system (2) for `M`; with `M = (P + Q)/x₃ + L` (1) and (3) Friedmann
  obtains (4), from which `λR² = 3` [printed `λR³ = 3`, (5)] when `M` depends on `x₁` or `x₂`,
  and then the single equation

    `∂L/∂x₃ + L/x₃ = 2n`                                       (6)

  whose solutions are `L = L₀(x₄)/x₃ + x₃` for `n = 1` (7) and `L = L₀(x₄)/x₃` for `n = 0` (8).
  In both cases the density is zero, (D′₁), (D′₂). If `M` depends only on `x₃, x₄` there are two
  cases, `λR² = 3, M = M₀(x₄)/x₃` (density zero) and `λR² = 1, M = M(x₄)`. In the second, after
  passing to (D″) with `M = 1`,

    `λ = -c²/R²`,   `ρ = -2/(κR²)`                               (D″₃)

  so the density is negative. *Conclusion:* a stationary world of constant negative spatial
  curvature has zero or negative density.

* **§2, no. 3: non-stationary worlds.** With `M = 1`, in the form (D′) the equations reduce to

    `R'²/R² + 2RR''/R² + 1/R² - λ = 0`,                         (9)

  which is (4) of the 1922 note with `c = 1`. In the form (D″) the equation (unnumbered) is

    `R'²/R² + 2RR''/R² - c²/R² - λ = 0`,

  whose integral (unnumbered) is

    `R'²/c² = (A + R + (λ/(3c²)) R³)/R`,   `A` an arbitrary constant,

  and the density is

    `ρ = 3A/(κR³)`.                                              (10)

  So for `A > 0` the density is positive: non-stationary worlds of constant negative curvature
  with positive density exist.

**What is not formalized.** Mathlib has no Lorentzian geometry, so the passage from Einstein's
equations (A)–(C) and the metrics (D′), (D″) to the differential equations for `M` and `R` is not
formalized. We take the stationary partial differential equations (unnumbered off-diagonal system
and Eq. (2)) and the ordinary differential equations for `R` as Friedmann prints them and prove
everything that follows from them.

Friedmann does not print the `i = k = 4` equation that he uses to compute `ρ`. For the
non-stationary (D″) form with `M = 1` we use

  `3R'²/R² - 3c²/R² - λ = κc²ρ`                                  (`eq44`, not printed)

which is (5) of the 1922 note with `c²` replaced by `-c²` (the curvature `+1/R²` replaced by
`-1/R²`). For a stationary metric in the definite form (D′), the Gauss–Codazzi `(4,4)` Einstein
equation is independent of the lapse `M`:

  `3/R² - λ = κc²ρ`                                              (`eq44Stationary`, not printed)

which passes to `eq44` (with `R' = 0`) under Friedmann's substitution `R² ↦ -R²/c²`. Both are
explicit hypotheses of every theorem that uses them, and they reproduce every density printed in
the paper: `ρ = 0` for (D′₁) and (D′₂), `ρ = -2/(κR²)` in (D″₃), and `ρ = 3A/(κR³)` in (10).

Lean reserves the letter `λ`, so the cosmological constant is called `lam`; `κ` is Einstein's
constant. Nothing is rescaled.

## Formal version

| Paper | Lean | Status |
|---|---|---|
| §2.1: off-diagonal PDEs ⇒ (1) `M = (P + Q)/x₃ + L` | `eq1_of_stationaryOffDiag` | proved |
| §2.1: converse (1) ⇒ off-diagonal PDEs | `stationaryOffDiag_of_eq1` | proved |
| (2) ⇒ (3): `P, Q` quadratic in `x₁, x₂` with equal leading coeff. | `eq3_of_eq2` | proved |
| (1)–(3) ⇒ (4) (with printed-omitted factor `L` restored) | `eq4_of_eq2` | proved |
| (4) ⇒ (5): `λR² = 3` (correcting misprint `λR³ = 3`) | `eq5_of_eq4` | proved |
| (4), (5) ⇔ (6): `∂L/∂x₃ + L/x₃ = 2n` | `eq6_of_eq4_eq5` | proved |
| (6): `L = L₀/x₃ + n x₃` solves `∂L/∂x₃ + L/x₃ = 2n` | `eq6_solution` | proved |
| (6): every solution on `x₃ > 0` has this form | `eq6_general` | proved |
| (6) ⇒ (7), (8): the cases `n = 1`, `n = 0` | `eq7_of_eq6`, `eq8_of_eq6` | proved |
| (D′₁), (D′₂) solve Eq. (2) with `λR² = 3` | `stationaryM_solves_eq2` | proved |
| §2.2: `M = M(x₃)` gives `λR² = 3, M₀/x₃` or `λR² = 1, M₀` | `stationary_indep_cases` | proved |
| §2.2: `λR² = 3` ⇒ `ρ = 0` (D′) | `stationary_density_zero_of_eq5` | proved |
| §2.2: (D′₁) has `ρ = 0` | `stationaryD1_density_zero` | proved |
| §2.2: (D′₂) has `ρ = 0` | `stationaryD2_density_zero` | proved |
| §2.2: `λ = -3c²/R²` ⇒ `ρ = 0` (D″) | `stationary_density_zero_indefinite` | proved |
| (9) is (4) of the 1922 note with `c = 1` | `eq9_iff_eq4` | proved |
| §2.3: `RR'² - c²R - (λ/3)R³` is constant along (D″) | `energy_hasDerivAt` | proved |
| §2.3: the first integral `R'²/c² = (A + R + (λ/(3c²))R³)/R` | `eqA_of_eqR` | proved |
| §2.3: converse where `R' ≠ 0` | `eqR_of_eqA` | proved |
| (10): `ρ = 3A/(κR³)` | `density_eq` | proved |
| (10): `ρ > 0` iff `A > 0` | `density_pos_iff` | proved |
| (D″₃): constant `R` solves the (D″) equation iff `λ = -c²/R²` | `static_iff` | proved |
| (D″₃): then `ρ = -2/(κR²)` | `static_density` | proved |
| §2.2: no static (D″) world with `ρ ≥ 0` | `static_density_neg` | proved |
| for `λ ≥ 0, A ≥ 0`: the radicand has no positive root | `radicand_pos` | proved |
| ... so the world is monotonic | `monotonic_world` | proved |
| for `λ < 0, A > 0`: a positive root `x₀` exists | `exists_root_of_neg` | proved |
| ... and `R` is bounded | `bounded_of_neg` | proved |
| `λ = 0`: the hyperbolic cycloid solves the first integral | `openWorld_eqA` | proved |
| ... `R = (A/2)(cosh η - 1)` at `t = (A/(2c))(sinh η - η)` | `openWorld_param` | proved |
| ... `R(0) = 0` | `openWorld_zero` | proved |
| ... `R` strictly increasing for `t ≥ 0` | `openWorld_strictMonoOn` | proved |
| ... `R → ∞` as `t → ∞` | `openWorld_tendsto` | proved |
| `λ < 0, A ≥ 0`: unique root `x₁ > 0` | `existsUnique_root_of_neg` | proved |
| ... factorization around `x₁` | `radicand_factor` | proved |
| ... half-period integral finite | `timeIntegrand_intervalIntegrable` | proved |
| ... half-period positive | `halfPeriod_pos` | proved |
| ... periodic `R(t)` solves `eqA` | `negLamPeriodicWorld_eqA` | proved |
| ... periodic with period `2 t_half` | `negLamPeriodicWorld_periodic` | proved |
| ... `R(0) = 0`, `R(t_π) = 0` | `negLamPeriodicWorld_zero`, `negLamPeriodicWorld_period` | proved |
| ... `R(t_half) = x₁` | `negLamPeriodicWorld_half` | proved |
| ... `0 ≤ R(t) ≤ x₁` | `negLamPeriodicWorld_bounds` | proved |
| `λ < 0, A = 0`: exact sine solution | `emptyNegLamWorld_eqA`, `emptyNegLamWorld_eqR` | proved |
| ... closed-form period `π√(-3/λ)` | `halfPeriod_zero_eq`, `negLamPeriod_zero_eq` | proved |
| ... matches `negLamPeriodicWorld` | `negLamPeriodicWorld_zero_eq_sin` | proved |
| ... full-line `|sin|` formula | `negLamPeriodicWorld_zero_eq_abs_sin` | proved |

Notes on matching the source.

* In Eq. (3) Friedmann omits `x₁`, `x₂` in print (`a₁ + b₁`, `a₂ + b₂`); in Eq. (4) he omits the
  factor `L` on the middle right-hand term `(1 - λR²)/x₃² · L`; in Eq. (5) he prints `λR³ = 3`
  for `λR² = 3`. All three are restored in the formal statements and noted in `notes.md`.
* The classification for `λ ≥ 0` and `λ < 0`, the explicit `λ = 0` solution, and the periodic
  world construction for `λ < 0` are **not printed** in the 1924 note: Friedmann only says that
  "the whole discussion" of the 1922 equation (4) carries over to (9). For the (D″) form the
  radicand is `A + x + (λ/(3c²))x³` instead of `A - x + (λ/(3c²))x³`, and these theorems record
  what the transfer gives.
* For `λ = 0` the first integral is solved by `R = (A/2)(cosh η - 1)`, `t = (A/(2c))(sinh η - η)`,
  the hyperbolic analogue of the cycloid of `Friedmann1922.periodicWorld`. We define `R(t)` by
  inverting `η ↦ sinh η - η` (strictly increasing by Mathlib's `Real.sinh_sub_id_strictMono`).
* For `λ < 0` and `A ≥ 0`, we invert the improper half-period integral
  `T(x) = (1/c) ∫₀ˣ √(u / (A + u + (λ/(3c²)) u³)) du` on `[0, x₁]` and extend symmetrically with
  period `t_π = 2 T(x₁)`; the turning-point derivative `R'(t_half) = 0` follows from the
  `(x₁ - u)^(-1/2)` lower bound on the integrand near `x₁`. At `A = 0` the integral evaluates in
  closed form via `Real.arcsin` to `t_π = π √(-3/λ)` and `R(t) = √(-3c²/λ) |sin(√(-λ/3) t)|`.
* Hypotheses `R ≠ 0`, `c ≠ 0`, `κ ≠ 0` are explicit where the paper divides by these quantities.
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace SovietLean.Friedmann1924

/-! ### The stationary world: the equation (6) for `L` and its solutions (7), (8) -/

/-- Eq. (6): `∂L/∂x₃ + L/x₃ = 2n`, at the point `x₃ = x`, with `L' = ∂L/∂x₃`. -/
def eq6 (n x L L' : ℝ) : Prop := L' + L / x = 2 * n

/-- `L = L₀/x₃ + n x₃` solves (6) at every `x₃ ≠ 0`. For `n = 1` this is (7), for `n = 0` (8). -/
theorem eq6_solution (n L₀ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ L₀ / y + n * y) (-L₀ / x ^ 2 + n) x ∧
      eq6 n x (L₀ / x + n * x) (-L₀ / x ^ 2 + n) := by
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun y ↦ L₀ / y) (-L₀ / x ^ 2) x := by
      have := (hasDerivAt_inv hx).const_mul L₀
      convert this using 1
      · ext y; simp [div_eq_mul_inv]
      · field_simp
    convert h1.add ((hasDerivAt_id' x).const_mul n) using 1
    ring
  · unfold eq6
    field_simp
    ring

/-- Every solution of (6) on the half-space `x₃ > 0` is `L = L₀/x₃ + n x₃` for a constant `L₀`
(constant in `x₃`; in the paper `L₀` depends on `x₄`). -/
theorem eq6_general {n : ℝ} {L L' : ℝ → ℝ}
    (hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt L (L' x) x)
    (h6 : ∀ x ∈ Ioi (0 : ℝ), eq6 n x (L x) (L' x)) :
    ∃ L₀, ∀ x ∈ Ioi (0 : ℝ), L x = L₀ / x + n * x := by
  -- `x L - n x²` has derivative `x (L' + L/x - 2n) = 0`
  have hg : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y ↦ y * L y - n * y ^ 2) 0 x := by
    intro x hx
    have h := ((hasDerivAt_id' x).mul (hd x hx)).sub ((hasDerivAt_pow 2 x).const_mul n)
    convert h using 1
    have hx0 : x ≠ 0 := ne_of_gt hx
    have h6x := h6 x hx
    unfold eq6 at h6x
    field_simp at h6x
    push_cast
    linear_combination (-1 : ℝ) * h6x
  obtain ⟨a, ha⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hg x hx).deriv)
  refine ⟨a, fun x hx ↦ ?_⟩
  have h := ha x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  field_simp
  linear_combination h

/-- (6) ⇒ (7): for `n = 1`, `L = L₀/x₃ + x₃`. -/
theorem eq7_of_eq6 {L L' : ℝ → ℝ}
    (hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt L (L' x) x)
    (h6 : ∀ x ∈ Ioi (0 : ℝ), eq6 1 x (L x) (L' x)) :
    ∃ L₀, ∀ x ∈ Ioi (0 : ℝ), L x = L₀ / x + x := by
  simpa using eq6_general hd h6

/-- (6) ⇒ (8): for `n = 0`, `L = L₀/x₃`. -/
theorem eq8_of_eq6 {L L' : ℝ → ℝ}
    (hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt L (L' x) x)
    (h6 : ∀ x ∈ Ioi (0 : ℝ), eq6 0 x (L x) (L' x)) :
    ∃ L₀, ∀ x ∈ Ioi (0 : ℝ), L x = L₀ / x := by
  simpa using eq6_general hd h6

/-! ### The non-stationary world: equation (9) and its form for (D″) -/

/-- Eq. (9), in the form (D′): `R'²/R² + 2RR''/R² + 1/R² - λ = 0`. -/
def eq9 (lam R R' R'' : ℝ) : Prop :=
  R' ^ 2 / R ^ 2 + 2 * R * R'' / R ^ 2 + 1 / R ^ 2 - lam = 0

/-- "die letztere geht genau in Gl. (9) über, wenn man dort `c = 1` setzt": (9) is the 1922
equation (4) with `c = 1`. -/
theorem eq9_iff_eq4 {lam R R' R'' : ℝ} :
    eq9 lam R R' R'' ↔ SovietLean.Friedmann1922.eq4 1 lam R R' R'' := by
  unfold eq9 SovietLean.Friedmann1922.eq4
  norm_num

/-- §2, no. 3, the equation for `R` in the form (D″) (unnumbered):
`R'²/R² + 2RR''/R² - c²/R² - λ = 0`. -/
def eqR (c lam R R' R'' : ℝ) : Prop :=
  R' ^ 2 / R ^ 2 + 2 * R * R'' / R ^ 2 - c ^ 2 / R ^ 2 - lam = 0

/-- §2, no. 3, its integral (unnumbered): `R'²/c² = (A + R + (λ/(3c²)) R³)/R`. -/
def eqA (c lam A R R' : ℝ) : Prop :=
  R' ^ 2 / c ^ 2 = (A + R + lam / (3 * c ^ 2) * R ^ 3) / R

/-- The equation (A) with `i = k = 4` for (D″) with `M = 1`, which Friedmann uses but does not
print: `3R'²/R² - 3c²/R² - λ = κc²ρ`. (The 1922 equation (5) with `c²` replaced by `-c²`.) -/
def eq44 (κ c lam ρ R R' : ℝ) : Prop :=
  3 * R' ^ 2 / R ^ 2 - 3 * c ^ 2 / R ^ 2 - lam = κ * c ^ 2 * ρ

/-- The quantity `R R'² - c² R - (λ/3) R³`, which the (D″) equation keeps constant; it equals
`c² A`. (In 1922 the middle sign was `+`.) -/
noncomputable def energy (c lam : ℝ) (R R' : ℝ → ℝ) (s : ℝ) : ℝ :=
  R s * R' s ^ 2 - c ^ 2 * R s - lam / 3 * R s ^ 3

/-- Along a solution of the (D″) equation, `R R'² - c²R - (λ/3)R³` has derivative zero. -/
theorem energy_hasDerivAt {R R' : ℝ → ℝ} {R'' c lam t : ℝ}
    (h1 : HasDerivAt R (R' t) t) (h2 : HasDerivAt R' R'' t) (hR : R t ≠ 0)
    (hE : eqR c lam (R t) (R' t) R'') :
    HasDerivAt (energy c lam R R') 0 t := by
  have h := ((h1.mul (h2.pow 2)).sub (h1.const_mul (c ^ 2))).sub ((h1.pow 3).const_mul (lam / 3))
  unfold energy
  convert h using 1
  unfold eqR at hE
  field_simp at hE
  simp only [Pi.pow_apply]
  push_cast
  linear_combination (-(R' t)) * hE

/-- "Die Integration dieser Gleichung liefert uns die Beziehung": on a time interval where
`R ≠ 0`, every solution of the (D″) equation satisfies `R'²/c² = (A + R + (λ/(3c²))R³)/R`, with
the constant `A = (R R'² - c²R - (λ/3)R³)/c²`. -/
theorem eqA_of_eqR {R R' R'' : ℝ → ℝ} {c lam a b : ℝ} (hc : c ≠ 0)
    (hR : ∀ s ∈ Icc a b, R s ≠ 0)
    (h1 : ∀ s ∈ Icc a b, HasDerivAt R (R' s) s)
    (h2 : ∀ s ∈ Icc a b, HasDerivAt R' (R'' s) s)
    (hE : ∀ s ∈ Icc a b, eqR c lam (R s) (R' s) (R'' s)) :
    ∀ s ∈ Icc a b, eqA c lam (energy c lam R R' a / c ^ 2) (R s) (R' s) := by
  have hd : ∀ s ∈ Icc a b, HasDerivAt (energy c lam R R') 0 s := fun s hs ↦
    energy_hasDerivAt (h1 s hs) (h2 s hs) (hR s hs) (hE s hs)
  have hconst := constant_of_has_deriv_right_zero
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
  intro s hs
  have hEs := hconst s hs
  have hRs := hR s hs
  unfold eqA
  rw [← hEs]
  unfold energy
  field_simp
  ring

/-- The converse where `R' ≠ 0`: differentiating the integral gives back the (D″) equation. -/
theorem eqR_of_eqA {R R' : ℝ → ℝ} {R'' c lam A t : ℝ} (hc : c ≠ 0) (hR' : R' t ≠ 0)
    (h1 : HasDerivAt R (R' t) t) (h2 : HasDerivAt R' R'' t)
    (hA : ∀ᶠ s in 𝓝 t, R s ≠ 0 ∧ eqA c lam A (R s) (R' s)) :
    eqR c lam (R t) (R' t) R'' := by
  have hRt : R t ≠ 0 := hA.self_of_nhds.1
  have hev : (fun s ↦ c ^ 2 * A + c ^ 2 * R s + lam / 3 * R s ^ 3) =ᶠ[𝓝 t]
      fun s ↦ R s * R' s ^ 2 := by
    filter_upwards [hA] with s ⟨hs, h⟩
    unfold eqA at h
    field_simp at h
    linear_combination (-1 / 3 : ℝ) * h
  have hL := h1.mul (h2.pow 2)
  have hRhs := (((hasDerivAt_const t (c ^ 2 * A)).add (h1.const_mul (c ^ 2))).add
    ((h1.pow 3).const_mul (lam / 3))).congr_of_eventuallyEq hev.symm
  have huniq := hL.unique hRhs
  simp only [Pi.pow_apply] at huniq
  push_cast at huniq
  unfold eqR
  have hfac : R' t * (R' t ^ 2 + 2 * R t * R'' - c ^ 2 - lam * R t ^ 2) = 0 := by
    linear_combination huniq
  have h0 : R' t ^ 2 + 2 * R t * R'' - c ^ 2 - lam * R t ^ 2 = 0 :=
    (mul_eq_zero.1 hfac).resolve_left hR'
  field_simp
  linear_combination h0

/-! ### The density (10) -/

/-- (10): with the integral and the `(4,4)` equation, `ρ = 3A/(κR³)`. -/
theorem density_eq {κ c lam ρ A R R' : ℝ} (hκ : κ ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0)
    (h44 : eq44 κ c lam ρ R R') (hA : eqA c lam A R R') : ρ = 3 * A / (κ * R ^ 3) := by
  unfold eq44 at h44
  unfold eqA at hA
  field_simp at h44 hA
  have : R' ^ 2 = c ^ 2 * (A + R) / R + lam * R ^ 2 / 3 := by
    field_simp; linear_combination hA
  rw [this] at h44
  field_simp at h44
  have h7 : c ^ 2 * (κ * R ^ 3 * ρ - 3 * A) = 0 := by linear_combination (-1 : ℝ) * h44
  have h8 : κ * R ^ 3 * ρ - 3 * A = 0 := (mul_eq_zero.1 h7).resolve_left (by positivity)
  field_simp
  linear_combination h8

/-- "Die Formel (10) zeigt, daß für ein positives `A` die Dichte der Materie ebenfalls positiv
ist" (for `κ > 0`, `R > 0`; and conversely). -/
theorem density_pos_iff {κ A R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    0 < 3 * A / (κ * R ^ 3) ↔ 0 < A := by
  have h : 0 < κ * R ^ 3 := by positivity
  rw [div_pos_iff_of_pos_right h]
  constructor <;> intro h' <;> linarith

/-! ### The stationary world in the form (D″) -/

/-- A constant radius solves the (D″) equation iff `λ = -c²/R²`, as in (D″₃). -/
theorem static_iff {c lam R : ℝ} : eqR c lam R 0 0 ↔ lam = -c ^ 2 / R ^ 2 := by
  unfold eqR
  constructor <;> intro h
  · simp at h; rw [neg_div]; linarith
  · simp [h, neg_div]

/-- (D″₃): the density of the static world is `ρ = -2/(κR²)`. -/
theorem static_density {κ c lam ρ R : ℝ} (hκ : κ ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0)
    (hlam : lam = -c ^ 2 / R ^ 2) (h44 : eq44 κ c lam ρ R 0) : ρ = -2 / (κ * R ^ 2) := by
  unfold eq44 at h44
  subst hlam
  field_simp at h44
  have h7 : c ^ 2 * (κ * R ^ 2 * ρ + 2) = 0 := by linear_combination (-1 : ℝ) * h44
  have h8 : κ * R ^ 2 * ρ + 2 = 0 := (mul_eq_zero.1 h7).resolve_left (by positivity)
  field_simp
  linear_combination h8

/-- "Dieser Fall ergibt also für `ρ` einen negativen Wert": every static solution of the (D″)
equations has negative density (for `κ > 0`). -/
theorem static_density_neg {κ c lam ρ R : ℝ} (hκ : 0 < κ) (hc : c ≠ 0) (hR : R ≠ 0)
    (hE : eqR c lam R 0 0) (h44 : eq44 κ c lam ρ R 0) : ρ < 0 := by
  rw [static_density hκ.ne' hc hR (static_iff.1 hE) h44]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-! ### The non-stationary worlds by the sign of `λ` -/

/-- The radicand of the integral: `A + x + (λ/(3c²)) x³` (in 1922: `A - x + ...`). -/
noncomputable def radicand (c lam A x : ℝ) : ℝ := A + x + lam / (3 * c ^ 2) * x ^ 3

/-- For `λ ≥ 0` and `A ≥ 0` the radicand is positive for every `x > 0`. -/
theorem radicand_pos {c lam A x : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A) (hx : 0 < x) :
    0 < radicand c lam A x := by
  unfold radicand
  have : 0 ≤ lam / (3 * c ^ 2) * x ^ 3 := by positivity
  linarith

/-- For `λ ≥ 0` and `A ≥ 0` (non-negative density), a positive solution of the integral on a
time interval is strictly monotone there: the world is monotonic. -/
theorem monotonic_world {R R' : ℝ → ℝ} {c lam A a b : ℝ} (hlam : 0 ≤ lam)
    (hA : 0 ≤ A)
    (hR : ∀ s ∈ Icc a b, 0 < R s)
    (h1 : ∀ s ∈ Icc a b, HasDerivAt R (R' s) s)
    (hE : ∀ s ∈ Icc a b, eqA c lam A (R s) (R' s)) :
    StrictMonoOn R (Icc a b) ∨ StrictAntiOn R (Icc a b) := by
  have hne : ∀ s ∈ Icc a b, R' s ≠ 0 := by
    intro s hs h0
    have h := hE s hs
    unfold eqA at h
    rw [h0] at h
    have hp := radicand_pos (c := c) hlam hA (hR s hs)
    unfold radicand at hp
    have : 0 < (A + R s + lam / (3 * c ^ 2) * R s ^ 3) / R s := div_pos hp (hR s hs)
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

/-- The key estimate for `λ < 0`: with `m = -λ/(3c²) > 0`, the radicand is negative for every
`x > 1 + (A + 2)/m`. -/
theorem radicand_neg_of_large {c lam A x : ℝ} (hc : c ≠ 0) (hlam : lam < 0) (hA : 0 ≤ A)
    (hx : 1 + (A + 2) / (-lam / (3 * c ^ 2)) < x) : radicand c lam A x < 0 := by
  unfold radicand
  set m := -lam / (3 * c ^ 2) with hm
  have hm0 : 0 < m := div_pos (by linarith) (by positivity)
  have hk : lam / (3 * c ^ 2) = -m := by rw [hm, neg_div, neg_neg]
  rw [hk]
  have hq : 0 < (A + 2) / m := by positivity
  have hx1 : 1 < x := by linarith
  have hmx : A + 2 < m * x := by
    have : (A + 2) / m < x := by linarith
    rwa [div_lt_iff₀ hm0, mul_comm] at this
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have h3 : (A + 2) * x ^ 2 < m * x ^ 3 := by
    have : (A + 2) * x ^ 2 < m * x * x ^ 2 := mul_lt_mul_of_pos_right hmx (by positivity)
    linarith [show m * x * x ^ 2 = m * x ^ 3 by ring]
  nlinarith

/-- For `λ < 0` and `A > 0` the radicand has a root `x₀ > 0`. -/
theorem exists_root_of_neg {c lam A : ℝ} (hc : c ≠ 0) (hlam : lam < 0) (hA : 0 < A) :
    ∃ x₀, 0 < x₀ ∧ radicand c lam A x₀ = 0 := by
  set X := 1 + (A + 2) / (-lam / (3 * c ^ 2)) + 1 with hX
  have hm0 : 0 < -lam / (3 * c ^ 2) := div_pos (by linarith) (by positivity)
  have hX0 : 0 < X := by have : 0 < (A + 2) / (-lam / (3 * c ^ 2)) := by positivity
                         linarith
  have hneg : radicand c lam A X < 0 := radicand_neg_of_large hc hlam hA.le (by linarith)
  have hcont : ContinuousOn (radicand c lam A) (Icc 0 X) := by
    unfold radicand; fun_prop
  have h0 : radicand c lam A 0 = A := by simp [radicand]
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hX0.le hcont ⟨hneg, by rw [h0]; exact hA⟩
  exact ⟨x, hx.1, hx0⟩

/-- For `λ < 0` and `A ≥ 0`, every positive solution of the integral is bounded:
`R ≤ 1 + (A + 2)/m` with `m = -λ/(3c²)`. -/
theorem bounded_of_neg {c lam A R R' : ℝ} (hc : c ≠ 0) (hlam : lam < 0) (hA : 0 ≤ A)
    (hR : 0 < R) (hE : eqA c lam A R R') : R ≤ 1 + (A + 2) / (-lam / (3 * c ^ 2)) := by
  by_contra h
  push Not at h
  have hneg := radicand_neg_of_large hc hlam hA h
  unfold eqA at hE
  unfold radicand at hneg
  have hl : 0 ≤ R' ^ 2 / c ^ 2 := by positivity
  have : (A + R + lam / (3 * c ^ 2) * R ^ 3) / R < 0 := div_neg_of_neg_of_pos hneg hR
  linarith

/-! ### The open world for `λ = 0`: the hyperbolic cycloid -/

/-- `φ(η) = sinh η - η`; the solution has `t = (A/(2c)) φ(η)`. -/
noncomputable def phi (η : ℝ) : ℝ := sinh η - η

theorem phi_strictMono : StrictMono phi := Real.sinh_sub_id_strictMono

theorem phi_continuous : Continuous phi := by unfold phi; fun_prop

theorem phi_neg (η : ℝ) : phi (-η) = -phi η := by unfold phi; rw [sinh_neg]; ring

/-- `sinh η - η ≥ η - 3` for `η ≥ 0`. -/
theorem phi_ge {η : ℝ} (hη : 0 ≤ η) : η - 3 ≤ phi η := by
  unfold phi
  rw [sinh_eq]
  have h1 := quadratic_le_exp_of_nonneg hη
  have h2 : exp (-η) ≤ 1 := exp_le_one_iff.2 (by linarith)
  nlinarith [sq_nonneg (η - 3)]

theorem phi_tendsto_atTop : Tendsto phi atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ (-3) tendsto_id)
  filter_upwards [eventually_ge_atTop 0] with η hη
  simpa [sub_eq_add_neg] using phi_ge hη

theorem phi_tendsto_atBot : Tendsto phi atBot atBot := by
  have h : phi = fun η ↦ -phi (-η) := by ext η; rw [phi_neg, neg_neg]
  rw [h]
  exact tendsto_neg_atTop_atBot.comp (phi_tendsto_atTop.comp tendsto_neg_atBot_atTop)

theorem phi_surjective : Function.Surjective phi :=
  phi_continuous.surjective phi_tendsto_atTop phi_tendsto_atBot

/-- `η ↦ sinh η - η` as an order isomorphism of `ℝ`. -/
noncomputable def phiIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective phi phi_strictMono phi_surjective

/-- The inverse `ψ = φ⁻¹`. -/
noncomputable def psi (u : ℝ) : ℝ := phiIso.symm u

theorem phi_psi (u : ℝ) : phi (psi u) = u := phiIso.apply_symm_apply u

theorem psi_phi (η : ℝ) : psi (phi η) = η := phiIso.symm_apply_apply η

theorem psi_continuous : Continuous psi := phiIso.symm.continuous

theorem psi_strictMono : StrictMono psi := phiIso.symm.strictMono

theorem psi_zero : psi 0 = 0 := by simpa [phi] using psi_phi 0

theorem psi_eq_zero_iff {u : ℝ} : psi u = 0 ↔ u = 0 := by
  constructor
  · intro h; rw [← phi_psi u, h]; simp [phi]
  · rintro rfl; exact psi_zero

/-- The world radius of the open world with `λ = 0`, as a function of time:
`R(t) = (A/2)(cosh η - 1)` where `t = (A/(2c))(sinh η - η)`. -/
noncomputable def openWorld (A c t : ℝ) : ℝ := A / 2 * (cosh (psi (2 * c * t / A)) - 1)

/-- The parametric form: at `t = (A/(2c))(sinh η - η)`, `R = (A/2)(cosh η - 1)`. -/
theorem openWorld_param {A c : ℝ} (hA : A ≠ 0) (hc : c ≠ 0) (η : ℝ) :
    openWorld A c (A / (2 * c) * (sinh η - η)) = A / 2 * (cosh η - 1) := by
  have h : 2 * c * (A / (2 * c) * (sinh η - η)) / A = phi η := by
    unfold phi; field_simp
  rw [openWorld, h, psi_phi]

theorem openWorld_zero (A c : ℝ) : openWorld A c 0 = 0 := by
  simp [openWorld, psi_zero]

/-- `R(t) ≠ 0` for `t ≠ 0`. -/
theorem openWorld_ne_zero {A c t : ℝ} (hA : A ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0) :
    openWorld A c t ≠ 0 := by
  unfold openWorld
  have hu : 2 * c * t / A ≠ 0 := by positivity
  have hη : psi (2 * c * t / A) ≠ 0 := fun h ↦ hu (psi_eq_zero_iff.1 h)
  have := one_lt_cosh.2 hη
  have : cosh (psi (2 * c * t / A)) - 1 ≠ 0 := by linarith
  exact mul_ne_zero (div_ne_zero hA two_ne_zero) this

/-- For `λ = 0`, `R(t)` solves the first integral `R'²/c² = (A + R)/R` at every `t ≠ 0`. -/
theorem openWorld_eqA {A c t : ℝ} (hA : A ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0) :
    ∃ R', HasDerivAt (openWorld A c) R' t ∧ eqA c 0 A (openWorld A c t) R' := by
  have hR := openWorld_ne_zero hA hc ht
  set u := 2 * c * t / A with hu
  set η := psi u with hη
  have hcosh : cosh η - 1 ≠ 0 := by
    intro h; apply hR; unfold openWorld; rw [← hu, ← hη, h, mul_zero]
  have hphi : HasDerivAt phi (cosh η - 1) η := by
    unfold phi; exact (hasDerivAt_sinh η).sub (hasDerivAt_id' η)
  have hpsi : HasDerivAt psi (cosh η - 1)⁻¹ u :=
    HasDerivAt.of_local_left_inverse psi_continuous.continuousAt hphi hcosh
      (Eventually.of_forall phi_psi)
  have hu' : HasDerivAt (fun t ↦ 2 * c * t / A) (2 * c / A) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * c)).div_const A
  have hcomp := hpsi.comp t hu'
  have hR' := ((hcomp.cosh).sub_const 1).const_mul (A / 2)
  refine ⟨_, hR', ?_⟩
  unfold eqA openWorld
  simp only [Function.comp_apply, ← hu, ← hη]
  have hs : sinh η ^ 2 = (cosh η - 1) * (cosh η + 1) := by rw [sinh_sq]; ring
  have hc1 : cosh η + 1 ≠ 0 := by linarith [one_le_cosh η]
  field_simp
  rw [hs]
  ring

/-- For `A > 0`, `c > 0` the radius grows strictly for `t ≥ 0`. -/
theorem openWorld_strictMonoOn {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    StrictMonoOn (openWorld A c) (Ici 0) := by
  intro s hs t ht hst
  simp only [mem_Ici] at hs ht
  unfold openWorld
  have hu : 2 * c * s / A < 2 * c * t / A := by
    apply div_lt_div_of_pos_right _ hA
    exact mul_lt_mul_of_pos_left hst (by positivity)
  have hη := psi_strictMono hu
  have hs0 : 0 ≤ psi (2 * c * s / A) := by
    rw [← psi_zero]; exact psi_strictMono.monotone (by positivity)
  have hcosh := cosh_strictMonoOn (mem_Ici.2 hs0) (mem_Ici.2 (hs0.trans hη.le)) hη
  have : 0 < A / 2 := by positivity
  nlinarith

/-- For `A > 0`, `c > 0` the radius tends to infinity: the world expands without bound. -/
theorem openWorld_tendsto {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    Tendsto (openWorld A c) atTop atTop := by
  have hu : Tendsto (fun t ↦ 2 * c * t / A) atTop atTop := by
    have : (fun t ↦ 2 * c * t / A) = fun t ↦ (2 * c / A) * t := by ext t; ring
    rw [this]
    exact tendsto_id.const_mul_atTop (by positivity)
  have hpsi : Tendsto (fun t ↦ psi (2 * c * t / A)) atTop atTop :=
    (phiIso.symm.tendsto_atTop).comp hu
  have hcosh : Tendsto cosh atTop atTop := by
    refine tendsto_atTop_mono (fun x ↦ ?_)
      (tendsto_exp_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2))
    rw [cosh_eq]
    have := (exp_pos (-x)).le
    linarith
  have h := (tendsto_atTop_add_const_right _ (-1) (hcosh.comp hpsi)).const_mul_atTop
    (by positivity : (0:ℝ) < A / 2)
  refine h.congr (fun t ↦ ?_)
  simp [openWorld, sub_eq_add_neg]

/-! ### Stationary worlds of §2, nos. 1–2: Eqs. (1)–(5), (D′₁), (D′₂), and vanishing density -/

/-- The off-diagonal stationary equations of §2, no. 1 on the half-space `x₃ > 0`
(for fixed time `x₄`):
`∂²M/(∂x₁∂x₂) = 0`, `∂²M/(∂x₂∂x₃) + (1/x₃) ∂M/∂x₂ = 0`,
`∂²M/(∂x₁∂x₃) + (1/x₃) ∂M/∂x₁ = 0`. -/
def StationaryOffDiag (M M₁ M₂ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x₁ x₂ : ℝ, ∀ x₃ ∈ Ioi (0 : ℝ),
    HasDerivAt (fun t ↦ M t x₂ x₃) (M₁ x₁ x₂ x₃) x₁ ∧
    HasDerivAt (fun t ↦ M x₁ t x₃) (M₂ x₁ x₂ x₃) x₂ ∧
    HasDerivAt (fun t ↦ M₁ x₁ t x₃) 0 x₂ ∧
    HasDerivAt (fun t ↦ M₁ x₁ x₂ t) (-(M₁ x₁ x₂ x₃) / x₃) x₃ ∧
    HasDerivAt (fun t ↦ M₂ x₁ x₂ t) (-(M₂ x₁ x₂ x₃) / x₃) x₃

/-- Eq. (1): integrating the off-diagonal stationary equations on the half-space `x₃ > 0` gives
`M(x₁, x₂, x₃) = (P(x₁) + Q(x₂)) / x₃ + L(x₃)` (for fixed `x₄`). -/
theorem eq1_of_stationaryOffDiag {M M₁ M₂ : ℝ → ℝ → ℝ → ℝ}
    (h : StationaryOffDiag M M₁ M₂) :
    ∃ P Q L : ℝ → ℝ, ∀ x₁ x₂ : ℝ, ∀ x₃ ∈ Ioi (0 : ℝ),
      M x₁ x₂ x₃ = (P x₁ + Q x₂) / x₃ + L x₃ := by
  have hM₁_x₃ : ∀ x₁ x₂ : ℝ, ∀ x₃ ∈ Ioi (0 : ℝ), x₃ * M₁ x₁ x₂ x₃ = M₁ x₁ x₂ 1 := by
    intro x₁ x₂
    have hg : ∀ x₃ ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ t * M₁ x₁ x₂ t) 0 x₃ := by
      intro x₃ hx₃
      have hd := (hasDerivAt_id' x₃).mul (h x₁ x₂ x₃ hx₃).2.2.2.1
      convert hd using 1
      have hx₃0 : x₃ ≠ 0 := ne_of_gt hx₃
      field_simp
      ring
    obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x₃ hx₃ ↦ (hg x₃ hx₃).differentiableAt.differentiableWithinAt)
      (fun x₃ hx₃ ↦ (hg x₃ hx₃).deriv)
    intro x₃ hx₃
    have h1 := hc 1 (by norm_num : (1 : ℝ) ∈ Ioi 0)
    have h2 := hc x₃ hx₃
    linarith
  have hM₁_x₂ : ∀ x₁ x₂ : ℝ, M₁ x₁ x₂ 1 = M₁ x₁ 0 1 := by
    intro x₁ x₂
    have h1 : (1 : ℝ) ∈ Ioi 0 := by norm_num
    exact is_const_of_deriv_eq_zero
      (fun t ↦ (h x₁ t 1 h1).2.2.1.differentiableAt)
      (fun t ↦ (h x₁ t 1 h1).2.2.1.deriv) x₂ 0
  have hM₁_form : ∀ x₁ x₂ : ℝ, ∀ x₃ ∈ Ioi (0 : ℝ), M₁ x₁ x₂ x₃ = M₁ x₁ 0 1 / x₃ := by
    intro x₁ x₂ x₃ hx₃
    have hx₃0 : x₃ ≠ 0 := ne_of_gt hx₃
    have h1 := hM₁_x₃ x₁ x₂ x₃ hx₃
    rw [hM₁_x₂ x₁ x₂] at h1
    field_simp
    linarith
  have hM₂_x₃ : ∀ x₂ : ℝ, ∀ x₃ ∈ Ioi (0 : ℝ), M₂ 0 x₂ x₃ = M₂ 0 x₂ 1 / x₃ := by
    intro x₂
    have hg : ∀ x₃ ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ t * M₂ 0 x₂ t) 0 x₃ := by
      intro x₃ hx₃
      have hd := (hasDerivAt_id' x₃).mul (h 0 x₂ x₃ hx₃).2.2.2.2
      convert hd using 1
      have hx₃0 : x₃ ≠ 0 := ne_of_gt hx₃
      field_simp
      ring
    obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x₃ hx₃ ↦ (hg x₃ hx₃).differentiableAt.differentiableWithinAt)
      (fun x₃ hx₃ ↦ (hg x₃ hx₃).deriv)
    intro x₃ hx₃
    have hx₃0 : x₃ ≠ 0 := ne_of_gt hx₃
    have h1 := hc 1 (by norm_num : (1 : ℝ) ∈ Ioi 0)
    have h2 := hc x₃ hx₃
    field_simp
    linarith
  refine ⟨fun x₁ ↦ M x₁ 0 1 - M 0 0 1, fun x₂ ↦ M 0 x₂ 1 - M 0 0 1, fun x₃ ↦ M 0 0 x₃, ?_⟩
  intro x₁ x₂ x₃ hx₃
  have h1 : (1 : ℝ) ∈ Ioi 0 := by norm_num
  have hstep1 : M x₁ x₂ x₃ - M x₁ 0 1 / x₃ = M 0 x₂ x₃ - M 0 0 1 / x₃ := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ M s x₂ x₃ - M s 0 1 / x₃) 0 t := by
      intro t
      have ha := (h t x₂ x₃ hx₃).1
      have hb := ((h t 0 1 h1).1).div_const x₃
      convert ha.sub hb using 1
      rw [hM₁_form t x₂ x₃ hx₃]
      ring
    exact is_const_of_deriv_eq_zero
      (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) x₁ 0
  have hstep2 : M 0 x₂ x₃ - M 0 x₂ 1 / x₃ = M 0 0 x₃ - M 0 0 1 / x₃ := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ M 0 s x₃ - M 0 s 1 / x₃) 0 t := by
      intro t
      have ha := (h 0 t x₃ hx₃).2.1
      have hb := ((h 0 t 1 h1).2.1).div_const x₃
      convert ha.sub hb using 1
      rw [hM₂_x₃ t x₃ hx₃]
      ring
    exact is_const_of_deriv_eq_zero
      (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) x₂ 0
  have hx₃0 : x₃ ≠ 0 := ne_of_gt hx₃
  field_simp at hstep1 hstep2 ⊢
  linarith

/-- Converse of Eq. (1): every function of the form `(P(x₁) + Q(x₂)) / x₃ + L(x₃)` with
differentiable `P, Q` satisfies the off-diagonal stationary equations on `x₃ > 0`. -/
theorem stationaryOffDiag_of_eq1 {P P' Q Q' L : ℝ → ℝ}
    (hP : ∀ x₁, HasDerivAt P (P' x₁) x₁)
    (hQ : ∀ x₂, HasDerivAt Q (Q' x₂) x₂) :
    StationaryOffDiag
      (fun x₁ x₂ x₃ ↦ (P x₁ + Q x₂) / x₃ + L x₃)
      (fun x₁ _ x₃ ↦ P' x₁ / x₃)
      (fun _ x₂ x₃ ↦ Q' x₂ / x₃) := by
  intro x₁ x₂ x₃ hx₃
  have hx₃0 : x₃ ≠ 0 := ne_of_gt hx₃
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := (((hP x₁).add_const (Q x₂)).div_const x₃).add_const (L x₃)
    simpa using this
  · have := (((hQ x₂).const_add (P x₁)).div_const x₃).add_const (L x₃)
    simpa using this
  · exact hasDerivAt_const x₂ (P' x₁ / x₃)
  · have hd := (hasDerivAt_inv hx₃0).const_mul (P' x₁)
    convert hd using 1
    · ext t; simp [div_eq_mul_inv]
    · field_simp
  · have hd := (hasDerivAt_inv hx₃0).const_mul (Q' x₂)
    convert hd using 1
    · ext t; simp [div_eq_mul_inv]
    · field_simp

/-- Eq. (2): the three diagonal equations of §2, no. 1 at a point `(x₁, x₂, x₃)`, where
`M₃ = ∂M/∂x₃`, `M₁₁ = ∂²M/∂x₁²`, `M₂₂ = ∂²M/∂x₂²`, `M₃₃ = ∂²M/∂x₃²`. -/
def eq2 (lam R x₃ M M₃ M₁₁ M₂₂ M₃₃ : ℝ) : Prop :=
  -(1 / M) * (M₂₂ + M₃₃) = (1 - lam * R ^ 2) / x₃ ^ 2 ∧
  -(1 / M) * (M₁₁ + M₃₃) = (1 - lam * R ^ 2) / x₃ ^ 2 ∧
  -(1 / M) * (M₁₁ + M₂₂) + 2 / x₃ * (1 / M) * M₃ = (1 - lam * R ^ 2) / x₃ ^ 2

private theorem quadratic_of_second_deriv_const {f f' : ℝ → ℝ} {n : ℝ}
    (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (2 * n) x) :
    ∃ a b : ℝ, ∀ x, f x = n * x ^ 2 + a * x + b := by
  have hf' : ∀ x, f' x - 2 * n * x = f' 0 := by
    intro x
    have hd : ∀ t, HasDerivAt (fun s ↦ f' s - 2 * n * s) 0 t := by
      intro t
      have := (h2 t).sub ((hasDerivAt_id' t).const_mul (2 * n))
      convert this using 1
      ring
    have := is_const_of_deriv_eq_zero
      (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) x 0
    simpa using this
  refine ⟨f' 0, f 0, fun x ↦ ?_⟩
  have hd : ∀ t, HasDerivAt (fun s ↦ f s - (n * s ^ 2 + f' 0 * s)) 0 t := by
    intro t
    have hq : HasDerivAt (fun s ↦ n * s ^ 2 + f' 0 * s) (2 * n * t + f' 0) t := by
      have := ((hasDerivAt_pow 2 t).const_mul n).add ((hasDerivAt_id' t).const_mul (f' 0))
      convert this using 1
      ring
    have := (h1 t).sub hq
    convert this using 1
    linarith [hf' t]
  have := is_const_of_deriv_eq_zero
    (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) x 0
  simp at this
  linarith

/-- Eq. (2) ⇒ Eq. (3): subtracting the first two equations of (2) for `M = (P + Q)/x₃ + L` gives
`∂²P/∂x₁² = ∂²Q/∂x₂²`, hence `P(x₁) = n x₁² + a₁ x₁ + b₁` and `Q(x₂) = n x₂² + a₂ x₂ + b₂`
(restoring the factors `x₁, x₂` omitted in print in Eq. (3)). -/
theorem eq3_of_eq2 {lam R : ℝ} {P P' P'' Q Q' Q'' L L' L'' : ℝ → ℝ}
    (hP1 : ∀ x₁, HasDerivAt P (P' x₁) x₁)
    (hP2 : ∀ x₁, HasDerivAt P' (P'' x₁) x₁)
    (hQ1 : ∀ x₂, HasDerivAt Q (Q' x₂) x₂)
    (hQ2 : ∀ x₂, HasDerivAt Q' (Q'' x₂) x₂)
    (hMne : ∀ x₁ x₂ : ℝ, ∀ x₃ ∈ Ioi (0 : ℝ), (P x₁ + Q x₂) / x₃ + L x₃ ≠ 0)
    (h2 : ∀ x₁ x₂ : ℝ, ∀ x₃ ∈ Ioi (0 : ℝ),
      eq2 lam R x₃ ((P x₁ + Q x₂) / x₃ + L x₃)
        (-(P x₁ + Q x₂) / x₃ ^ 2 + L' x₃)
        (P'' x₁ / x₃) (Q'' x₂ / x₃)
        (2 * (P x₁ + Q x₂) / x₃ ^ 3 + L'' x₃)) :
    ∃ n a₁ b₁ a₂ b₂ : ℝ,
      (∀ x₁, P x₁ = n * x₁ ^ 2 + a₁ * x₁ + b₁) ∧
      (∀ x₂, Q x₂ = n * x₂ ^ 2 + a₂ * x₂ + b₂) := by
  have heq : ∀ x₁ x₂ : ℝ, P'' x₁ = Q'' x₂ := by
    intro x₁ x₂
    have h1 : (1 : ℝ) ∈ Ioi 0 := by norm_num
    obtain ⟨h2a, h2b, _⟩ := h2 x₁ x₂ 1 h1
    have hM := hMne x₁ x₂ 1 h1
    simp only [div_one, one_pow] at h2a h2b hM
    have hsub : -(1 / (P x₁ + Q x₂ + L 1)) * (P'' x₁ - Q'' x₂) = 0 := by
      linear_combination h2b - h2a
    have hne : -(1 / (P x₁ + Q x₂ + L 1)) ≠ 0 := by
      simp [hM]
    have h0 := (mul_eq_zero.1 hsub).resolve_left hne
    linarith
  have hPconst : ∀ x₁, P'' x₁ = 2 * (P'' 0 / 2) := fun x₁ ↦ by
    have := (heq x₁ 0).trans (heq 0 0).symm
    linarith
  have hQconst : ∀ x₂, Q'' x₂ = 2 * (P'' 0 / 2) := fun x₂ ↦ by
    have := (heq 0 x₂).symm
    linarith
  obtain ⟨a₁, b₁, hP⟩ :=
    quadratic_of_second_deriv_const hP1 (fun x₁ ↦ by rw [← hPconst x₁]; exact hP2 x₁)
  obtain ⟨a₂, b₂, hQ⟩ :=
    quadratic_of_second_deriv_const hQ1 (fun x₂ ↦ by rw [← hQconst x₂]; exact hQ2 x₂)
  exact ⟨P'' 0 / 2, a₁, b₁, a₂, b₂, hP, hQ⟩

/-- Eq. (4) (with the factor `L` omitted in print on the middle right-hand term restored):
`-(3 - λR²)/x₃³ · (P + Q) = 4n/x₃ + (1 - λR²)/x₃² · L - (2/x₃) L'`. -/
def eq4 (lam R n x₃ PQ L L' : ℝ) : Prop :=
  -(3 - lam * R ^ 2) / x₃ ^ 3 * PQ =
    4 * n / x₃ + (1 - lam * R ^ 2) / x₃ ^ 2 * L - 2 / x₃ * L'

/-- Substituting (1) and (3) into the third equation of (2) yields Eq. (4). -/
theorem eq4_of_eq2 {lam R n x₃ PQ L L' M₃₃ : ℝ} (hx₃ : x₃ ≠ 0) (hM : PQ / x₃ + L ≠ 0)
    (h2 : eq2 lam R x₃ (PQ / x₃ + L) (-PQ / x₃ ^ 2 + L') (2 * n / x₃) (2 * n / x₃) M₃₃) :
    eq4 lam R n x₃ PQ L L' := by
  have h2c := h2.2.2
  have hM' : PQ + x₃ * L ≠ 0 := by
    intro h0
    apply hM
    field_simp
    linarith
  unfold eq4
  field_simp at h2c ⊢
  linear_combination h2c

/-- Eq. (4) ⇒ Eq. (5) (corrected from the misprint `λR³ = 3` in the original to `λR² = 3`):
if `P + Q` actually depends on `x₁` or `x₂` (i.e. not all of `n, a₁, a₂` vanish), then
Eq. (4) holding for all `x₁, x₂` forces `λR² = 3`. -/
theorem eq5_of_eq4 {lam R n a₁ b₁ a₂ b₂ x₃ L L' : ℝ} (hx₃ : x₃ ≠ 0)
    (hdep : ¬ (n = 0 ∧ a₁ = 0 ∧ a₂ = 0))
    (h4 : ∀ x₁ x₂ : ℝ, eq4 lam R n x₃
      ((n * x₁ ^ 2 + a₁ * x₁ + b₁) + (n * x₂ ^ 2 + a₂ * x₂ + b₂)) L L') :
    lam * R ^ 2 = 3 := by
  have hdiff : ∀ x₁ x₂ y₁ y₂ : ℝ,
      -(3 - lam * R ^ 2) / x₃ ^ 3 *
        (((n * x₁ ^ 2 + a₁ * x₁ + b₁) + (n * x₂ ^ 2 + a₂ * x₂ + b₂)) -
         ((n * y₁ ^ 2 + a₁ * y₁ + b₁) + (n * y₂ ^ 2 + a₂ * y₂ + b₂))) = 0 := by
    intro x₁ x₂ y₁ y₂
    have ha := h4 x₁ x₂
    have hb := h4 y₁ y₂
    unfold eq4 at ha hb
    linear_combination ha - hb
  have hfac_zero : -(3 - lam * R ^ 2) / x₃ ^ 3 = 0 := by
    by_cases hn : n ≠ 0
    · have h1 := hdiff 1 0 0 0
      have h2 := hdiff (-1) 0 0 0
      have hsum : -(3 - lam * R ^ 2) / x₃ ^ 3 * (2 * n) = 0 := by
        linear_combination h1 + h2
      exact (mul_eq_zero.1 hsum).resolve_right (mul_ne_zero two_ne_zero hn)
    · push Not at hn
      by_cases ha₁ : a₁ ≠ 0
      · have h1 := hdiff 1 0 0 0
        rw [hn] at h1
        have h1' : -(3 - lam * R ^ 2) / x₃ ^ 3 * a₁ = 0 := by linear_combination h1
        exact (mul_eq_zero.1 h1').resolve_right ha₁
      · push Not at ha₁
        have ha₂ : a₂ ≠ 0 := fun ha₂ ↦ hdep ⟨hn, ha₁, ha₂⟩
        have h1 := hdiff 0 1 0 0
        rw [hn, ha₁] at h1
        have h1' : -(3 - lam * R ^ 2) / x₃ ^ 3 * a₂ = 0 := by linear_combination h1
        exact (mul_eq_zero.1 h1').resolve_right ha₂
  have hx₃3 : x₃ ^ 3 ≠ 0 := pow_ne_zero 3 hx₃
  rw [div_eq_zero_iff] at hfac_zero
  have h0 := hfac_zero.resolve_right hx₃3
  linarith

/-- With Eq. (5) (`λR² = 3`), Eq. (4) is equivalent to Eq. (6) (`∂L/∂x₃ + L/x₃ = 2n`). -/
theorem eq6_of_eq4_eq5 {lam R n x₃ PQ L L' : ℝ} (hx₃ : x₃ ≠ 0) (h5 : lam * R ^ 2 = 3) :
    eq4 lam R n x₃ PQ L L' ↔ eq6 n x₃ L L' := by
  unfold eq4 eq6
  rw [h5]
  constructor <;> intro h
  · field_simp at h ⊢
    have h1 : x₃ * (L' * x₃ + L - 2 * n * x₃) = 0 := by linear_combination (1 / 2 : ℝ) * h
    have h2 := (mul_eq_zero.1 h1).resolve_left hx₃
    linarith
  · field_simp at h ⊢
    linear_combination (2 * x₃) * h

/-- The stationary lapse function `M` of (D′₁) (for `n = 1`) and (D′₂) (for `n = 0`):
`M(x₁, x₂, x₃) = (n(x₁² + x₂² + x₃²) + a₁ x₁ + a₂ x₂ + a₃) / x₃`. -/
noncomputable def stationaryM (n a₁ a₂ a₃ x₁ x₂ x₃ : ℝ) : ℝ :=
  (n * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) + a₁ * x₁ + a₂ * x₂ + a₃) / x₃

/-- First `x₃`-partial derivative of `stationaryM`. -/
noncomputable def stationaryM₃ (n a₁ a₂ a₃ x₁ x₂ x₃ : ℝ) : ℝ :=
  -(n * (x₁ ^ 2 + x₂ ^ 2) + a₁ * x₁ + a₂ * x₂ + a₃) / x₃ ^ 2 + n

/-- Second `x₃`-partial derivative of `stationaryM`. -/
noncomputable def stationaryM₃₃ (n a₁ a₂ a₃ x₁ x₂ x₃ : ℝ) : ℝ :=
  2 * (n * (x₁ ^ 2 + x₂ ^ 2) + a₁ * x₁ + a₂ * x₂ + a₃) / x₃ ^ 3

/-- Both (D′₁) (`n = 1`) and (D′₂) (`n = 0`) solve Eq. (2) with `λR² = 3` wherever `x₃ > 0`
and `M ≠ 0`. -/
theorem stationaryM_solves_eq2 {lam R n a₁ a₂ a₃ x₁ x₂ x₃ : ℝ}
    (hx₃ : 0 < x₃) (h5 : lam * R ^ 2 = 3) (hM : stationaryM n a₁ a₂ a₃ x₁ x₂ x₃ ≠ 0) :
    HasDerivAt (fun t ↦ stationaryM n a₁ a₂ a₃ x₁ x₂ t) (stationaryM₃ n a₁ a₂ a₃ x₁ x₂ x₃) x₃ ∧
    HasDerivAt (fun t ↦ stationaryM₃ n a₁ a₂ a₃ x₁ x₂ t) (stationaryM₃₃ n a₁ a₂ a₃ x₁ x₂ x₃) x₃ ∧
    eq2 lam R x₃ (stationaryM n a₁ a₂ a₃ x₁ x₂ x₃) (stationaryM₃ n a₁ a₂ a₃ x₁ x₂ x₃)
      (2 * n / x₃) (2 * n / x₃) (stationaryM₃₃ n a₁ a₂ a₃ x₁ x₂ x₃) := by
  have hx₃0 : x₃ ≠ 0 := ne_of_gt hx₃
  set C := n * (x₁ ^ 2 + x₂ ^ 2) + a₁ * x₁ + a₂ * x₂ + a₃ with hC
  have hMform : ∀ t ∈ Ioi (0 : ℝ), stationaryM n a₁ a₂ a₃ x₁ x₂ t = C / t + n * t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    unfold stationaryM
    rw [hC]
    field_simp
    ring
  have hd1 : HasDerivAt (fun t ↦ stationaryM n a₁ a₂ a₃ x₁ x₂ t) (-C / x₃ ^ 2 + n) x₃ := by
    have h6 := (eq6_solution n C hx₃0).1
    refine h6.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx₃] with t ht
    exact hMform t ht
  have hd2 : HasDerivAt (fun t ↦ -C / t ^ 2 + n) (2 * C / x₃ ^ 3) x₃ := by
    have hpow : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * x₃) / (x₃ ^ 2) ^ 2) x₃ := by
      have := (hasDerivAt_pow 2 x₃).inv (pow_ne_zero 2 hx₃0)
      convert this using 1
      ring
    have hm := (hpow.const_mul (-C)).add_const n
    convert hm using 1
    · ext t; simp [div_eq_mul_inv]
    · field_simp
  have hM0 : C / x₃ + n * x₃ ≠ 0 := by
    rw [← hMform x₃ hx₃]
    exact hM
  have hsum1 : 2 * n / x₃ + 2 * C / x₃ ^ 3 = 2 / x₃ ^ 2 * (C / x₃ + n * x₃) := by
    field_simp
    ring
  have hsum2 : -(1 / (C / x₃ + n * x₃)) * (2 * n / x₃ + 2 * n / x₃) +
      2 / x₃ * (1 / (C / x₃ + n * x₃)) * (-C / x₃ ^ 2 + n) =
      -(1 / (C / x₃ + n * x₃)) * (2 / x₃ ^ 2 * (C / x₃ + n * x₃)) := by
    field_simp
    ring
  have hcancel : -(1 / (C / x₃ + n * x₃)) * (2 / x₃ ^ 2 * (C / x₃ + n * x₃)) =
      (1 - 3) / x₃ ^ 2 := by
    have : -(1 / (C / x₃ + n * x₃)) * (2 / x₃ ^ 2 * (C / x₃ + n * x₃)) =
        -(2 / x₃ ^ 2) * ((C / x₃ + n * x₃) * (C / x₃ + n * x₃)⁻¹) := by ring
    rw [this, mul_inv_cancel₀ hM0]
    ring
  refine ⟨hd1, hd2, ?_, ?_, ?_⟩
  · rw [hMform x₃ hx₃, h5]
    unfold stationaryM₃₃
    rw [← hC, hsum1]
    exact hcancel
  · rw [hMform x₃ hx₃, h5]
    unfold stationaryM₃₃
    rw [← hC, hsum1]
    exact hcancel
  · rw [hMform x₃ hx₃, h5]
    unfold stationaryM₃
    rw [← hC, hsum2]
    exact hcancel

/-- §2, no. 2 (p. 329–330), the case `n = a₁ = a₂ = 0` where `M` depends only on `x₃` (and `x₄`):
integrating Eq. (2) on `x₃ > 0` yields exactly two cases:
1. `λR² = 3` and `M = M₀ / x₃` (a special case of (D′₂)), or
2. `λR² = 1` and `M = M₀` constant in `x₃` (Fock's case, leading to (D″₃)). -/
theorem stationary_indep_cases {lam R : ℝ} {M M' M'' : ℝ → ℝ}
    (h1 : ∀ x₃ ∈ Ioi (0 : ℝ), HasDerivAt M (M' x₃) x₃)
    (h2 : ∀ x₃ ∈ Ioi (0 : ℝ), HasDerivAt M' (M'' x₃) x₃)
    (hMne : ∀ x₃ ∈ Ioi (0 : ℝ), M x₃ ≠ 0)
    (heq : ∀ x₃ ∈ Ioi (0 : ℝ), eq2 lam R x₃ (M x₃) (M' x₃) 0 0 (M'' x₃)) :
    (lam * R ^ 2 = 3 ∧ ∃ M₀, ∀ x₃ ∈ Ioi (0 : ℝ), M x₃ = M₀ / x₃) ∨
    (lam * R ^ 2 = 1 ∧ ∃ M₀, ∀ x₃ ∈ Ioi (0 : ℝ), M x₃ = M₀) := by
  have hrel : ∀ x₃ ∈ Ioi (0 : ℝ), 2 * x₃ * M' x₃ - (1 - lam * R ^ 2) * M x₃ = 0 := by
    intro x₃ hx₃
    have hx₃0 : x₃ ≠ 0 := ne_of_gt hx₃
    have hM := hMne x₃ hx₃
    have hc := (heq x₃ hx₃).2.2
    field_simp at hc
    linear_combination hc
  have h1mem : (1 : ℝ) ∈ Ioi 0 := by norm_num
  have hd1 : HasDerivAt (fun x₃ ↦ 2 * x₃ * M' x₃ - (1 - lam * R ^ 2) * M x₃)
      (2 * M' 1 + 2 * 1 * M'' 1 - (1 - lam * R ^ 2) * M' 1) 1 := by
    have ha := ((hasDerivAt_id' (1 : ℝ)).const_mul 2).mul (h2 1 h1mem)
    have hb := (h1 1 h1mem).const_mul (1 - lam * R ^ 2)
    convert ha.sub hb using 1
    ring
  have hd0 : HasDerivAt (fun x₃ ↦ 2 * x₃ * M' x₃ - (1 - lam * R ^ 2) * M x₃) 0 1 := by
    refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds h1mem] with x₃ hx₃
    exact hrel x₃ hx₃
  have hderiv0 : 2 * M' 1 + 2 * 1 * M'' 1 - (1 - lam * R ^ 2) * M' 1 = 0 := hd1.unique hd0
  have ha1 := (heq 1 h1mem).1
  have hr1 := hrel 1 h1mem
  have hM1 := hMne 1 h1mem
  simp only [zero_add, one_pow, div_one] at ha1
  field_simp at ha1
  have hfac : (1 - lam * R ^ 2) * (3 - lam * R ^ 2) * M 1 = 0 := by
    linear_combination (-2 : ℝ) * hderiv0 + (1 + lam * R ^ 2) * hr1 - 4 * ha1
  have hprod : (1 - lam * R ^ 2) * (3 - lam * R ^ 2) = 0 :=
    (mul_eq_zero.1 hfac).resolve_right hM1
  rcases mul_eq_zero.1 hprod with hlam1 | hlam3
  · right
    have hlam : lam * R ^ 2 = 1 := by linarith
    refine ⟨hlam, ?_⟩
    have hM'0 : ∀ x₃ ∈ Ioi (0 : ℝ), M' x₃ = 0 := by
      intro x₃ hx₃
      have hr := hrel x₃ hx₃
      rw [hlam] at hr
      have h2x : 2 * x₃ ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hx₃)
      have : 2 * x₃ * M' x₃ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left h2x
    exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x₃ hx₃ ↦ (h1 x₃ hx₃).differentiableAt.differentiableWithinAt)
      (fun x₃ hx₃ ↦ by simp [(h1 x₃ hx₃).deriv, hM'0 x₃ hx₃])
  · left
    have hlam : lam * R ^ 2 = 3 := by linarith
    refine ⟨hlam, ?_⟩
    apply eq8_of_eq6 h1
    intro x₃ hx₃
    have hx₃0 : x₃ ≠ 0 := ne_of_gt hx₃
    have hr := hrel x₃ hx₃
    rw [hlam] at hr
    unfold eq6
    field_simp
    linear_combination (1 / 2 : ℝ) * hr

/-- The `(4,4)` Einstein equation for a stationary metric in the definite form (D′):
`3/R² - λ = κc²ρ` (independent of `M`; replacing `R²` by `-R²/c²` yields `eq44` with `R' = 0`). -/
def eq44Stationary (κ c lam ρ R : ℝ) : Prop :=
  3 / R ^ 2 - lam = κ * c ^ 2 * ρ

/-- Whenever `λR² = 3` (Eq. (5)), the stationary `(4,4)` equation forces `ρ = 0`. -/
theorem stationary_density_zero_of_eq5 {κ c lam ρ R : ℝ} (hκ : κ ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0)
    (h5 : lam * R ^ 2 = 3) (h44 : eq44Stationary κ c lam ρ R) : ρ = 0 := by
  unfold eq44Stationary at h44
  have hlam : lam = 3 / R ^ 2 := by field_simp; linarith
  rw [hlam, sub_self] at h44
  have hkc : κ * c ^ 2 ≠ 0 := mul_ne_zero hκ (pow_ne_zero 2 hc)
  exact (mul_eq_zero.1 h44.symm).resolve_left hkc

/-- Vanishing of the density (`ρ = 0`) for the stationary world (D′₁) (`n ≠ 0`, normalized to
`n = 1` in the paper): Eq. (4) and the `(4,4)` equation force `λR² = 3` and `ρ = 0`. -/
theorem stationaryD1_density_zero {κ c lam ρ R a₁ a₂ a₃ x₃ L L' : ℝ}
    (hκ : κ ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0) (hx₃ : x₃ ≠ 0)
    (h4 : ∀ x₁ x₂ : ℝ, eq4 lam R 1 x₃
      ((1 * x₁ ^ 2 + a₁ * x₁ + a₃) + (1 * x₂ ^ 2 + a₂ * x₂ + 0)) L L')
    (h44 : eq44Stationary κ c lam ρ R) :
    lam * R ^ 2 = 3 ∧ ρ = 0 := by
  have h5 : lam * R ^ 2 = 3 :=
    eq5_of_eq4 hx₃ (by norm_num) h4
  exact ⟨h5, stationary_density_zero_of_eq5 hκ hc hR h5 h44⟩

/-- Vanishing of the density (`ρ = 0`) for the stationary world (D′₂) (`n = 0`, with `a₁ ≠ 0` or
`a₂ ≠ 0`): Eq. (4) and the `(4,4)` equation force `λR² = 3` and `ρ = 0`. -/
theorem stationaryD2_density_zero {κ c lam ρ R a₁ a₂ a₃ x₃ L L' : ℝ}
    (hκ : κ ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0) (hx₃ : x₃ ≠ 0)
    (hdep : a₁ ≠ 0 ∨ a₂ ≠ 0)
    (h4 : ∀ x₁ x₂ : ℝ, eq4 lam R 0 x₃
      ((0 * x₁ ^ 2 + a₁ * x₁ + a₃) + (0 * x₂ ^ 2 + a₂ * x₂ + 0)) L L')
    (h44 : eq44Stationary κ c lam ρ R) :
    lam * R ^ 2 = 3 ∧ ρ = 0 := by
  have hdep' : ¬ ((0 : ℝ) = 0 ∧ a₁ = 0 ∧ a₂ = 0) := by
    rintro ⟨_, h1, h2⟩
    exact hdep.elim (fun h ↦ h h1) (fun h ↦ h h2)
  have h5 : lam * R ^ 2 = 3 := eq5_of_eq4 hx₃ hdep' h4
  exact ⟨h5, stationary_density_zero_of_eq5 hκ hc hR h5 h44⟩

/-- In the indefinite form (D″) (obtained via `R² ↦ -R²/c²`), the analogue `λ = -3c²/R²` of
Eq. (5) likewise gives vanishing density `ρ = 0` from `eq44`. -/
theorem stationary_density_zero_indefinite {κ c lam ρ R : ℝ} (hκ : κ ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0)
    (hlam : lam = -3 * c ^ 2 / R ^ 2) (h44 : eq44 κ c lam ρ R 0) : ρ = 0 := by
  unfold eq44 at h44
  subst hlam
  have h0 : R ^ 2 * (κ * c ^ 2 * ρ) = 0 := by
    field_simp at h44
    linear_combination (-1 : ℝ) * h44
  have h1 := (mul_eq_zero.1 h0).resolve_left (pow_ne_zero 2 hR)
  exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hκ (pow_ne_zero 2 hc))

/-! ### Periodicity for `λ < 0`: turning point, half-period integral, and periodic world -/

/-- For `λ < 0` and `A ≥ 0`, the radicand `A + x + (λ/(3c²)) x³` has a unique positive root
`x₁ > 0` (the maximum radius / turning point of the negative-curvature periodic world). -/
theorem existsUnique_root_of_neg {c lam A : ℝ} (hc : c ≠ 0) (hlam : lam < 0) (hA : 0 ≤ A) :
    ∃! x₁, 0 < x₁ ∧ radicand c lam A x₁ = 0 := by
  have huniq : ∀ x y : ℝ, 0 < x → 0 < y →
      radicand c lam A x = 0 → radicand c lam A y = 0 → x = y := by
    intro x y hx hy hrx hry
    set m := -lam / (3 * c ^ 2) with hm
    have hm0 : 0 < m := div_pos (by linarith) (by positivity)
    have hkx : A / x + 1 = m * x ^ 2 := by
      unfold radicand at hrx
      rw [hm]
      field_simp at hrx ⊢
      linarith
    have hky : A / y + 1 = m * y ^ 2 := by
      unfold radicand at hry
      rw [hm]
      field_simp at hry ⊢
      linarith
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have h1 : A / y ≤ A / x := by
        rcases eq_or_lt_of_le hA with rfl | hAp
        · simp
        · exact le_of_lt (div_lt_div_of_pos_left hAp hx hxy)
      have h2 : m * x ^ 2 < m * y ^ 2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.le (by norm_num)) hm0
      linarith
    · rfl
    · have h1 : A / x ≤ A / y := by
        rcases eq_or_lt_of_le hA with rfl | hAp
        · simp
        · exact le_of_lt (div_lt_div_of_pos_left hAp hy hyx)
      have h2 : m * y ^ 2 < m * x ^ 2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hyx hy.le (by norm_num)) hm0
      linarith
  rcases eq_or_lt_of_le hA with rfl | hAp
  · refine ⟨Real.sqrt (-3 * c ^ 2 / lam), ⟨?_, ?_⟩, fun y hy ↦ ?_⟩
    · apply Real.sqrt_pos.2
      exact div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hc]) hlam
    · have hpos : 0 ≤ -3 * c ^ 2 / lam :=
        le_of_lt (div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hc]) hlam)
      set x₁ := Real.sqrt (-3 * c ^ 2 / lam)
      have hsq : x₁ ^ 2 = -3 * c ^ 2 / lam := Real.sq_sqrt hpos
      unfold radicand
      have h3 : x₁ ^ 3 = x₁ * x₁ ^ 2 := by ring
      rw [zero_add, h3, hsq]
      have hlam0 : lam ≠ 0 := ne_of_lt hlam
      field_simp
      ring
    · have hpos : 0 < Real.sqrt (-3 * c ^ 2 / lam) := Real.sqrt_pos.2
        (div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hc]) hlam)
      have hroot : radicand c lam 0 (Real.sqrt (-3 * c ^ 2 / lam)) = 0 := by
        have hsq : Real.sqrt (-3 * c ^ 2 / lam) ^ 2 = -3 * c ^ 2 / lam :=
          Real.sq_sqrt (le_of_lt (div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hc]) hlam))
        unfold radicand
        have h3 : Real.sqrt (-3 * c ^ 2 / lam) ^ 3 =
            Real.sqrt (-3 * c ^ 2 / lam) * Real.sqrt (-3 * c ^ 2 / lam) ^ 2 := by ring
        rw [zero_add, h3, hsq]
        have hlam0 : lam ≠ 0 := ne_of_lt hlam
        field_simp
        ring
      exact huniq y _ hy.1 hpos hy.2 hroot
  · obtain ⟨x₁, hx₁, hr₁⟩ := exists_root_of_neg hc hlam hAp
    exact ⟨x₁, ⟨hx₁, hr₁⟩, fun y hy ↦ huniq y x₁ hy.1 hx₁ hy.2 hr₁⟩

/-- The unique positive turning point `x₁ > 0` where `radicand c lam A x₁ = 0`
(for `c ≠ 0`, `λ < 0`, `A ≥ 0`). -/
noncomputable def turningPoint (c lam A : ℝ) : ℝ :=
  if h : c ≠ 0 ∧ lam < 0 ∧ 0 ≤ A then
    (existsUnique_root_of_neg h.1 h.2.1 h.2.2).choose
  else 0

theorem turningPoint_pos {c lam A : ℝ} (hc : c ≠ 0) (hlam : lam < 0) (hA : 0 ≤ A) :
    0 < turningPoint c lam A := by
  unfold turningPoint
  rw [dite_eq_left_of_eq_true (eq_true ⟨hc, hlam, hA⟩)]
  exact (existsUnique_root_of_neg hc hlam hA).choose_spec.1.1

theorem radicand_turningPoint {c lam A : ℝ} (hc : c ≠ 0) (hlam : lam < 0) (hA : 0 ≤ A) :
    radicand c lam A (turningPoint c lam A) = 0 := by
  unfold turningPoint
  rw [dite_eq_left_of_eq_true (eq_true ⟨hc, hlam, hA⟩)]
  exact (existsUnique_root_of_neg hc hlam hA).choose_spec.1.2

theorem turningPoint_unique {c lam A x : ℝ} (hc : c ≠ 0) (hlam : lam < 0) (hA : 0 ≤ A)
    (hx : 0 < x) (hr : radicand c lam A x = 0) : x = turningPoint c lam A := by
  unfold turningPoint
  rw [dite_eq_left_of_eq_true (eq_true ⟨hc, hlam, hA⟩)]
  exact (existsUnique_root_of_neg hc hlam hA).choose_spec.2 x ⟨hx, hr⟩

/-- For `A = 0` and `λ < 0`, the turning point is `x₁ = √(-3c²/λ)`. -/
theorem turningPoint_zero {c lam : ℝ} (hc : c ≠ 0) (hlam : lam < 0) :
    turningPoint c lam 0 = Real.sqrt (-3 * c ^ 2 / lam) := by
  symm
  apply turningPoint_unique hc hlam le_rfl
  · exact Real.sqrt_pos.2 (div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hc]) hlam)
  · have hsq : Real.sqrt (-3 * c ^ 2 / lam) ^ 2 = -3 * c ^ 2 / lam :=
      Real.sq_sqrt (le_of_lt (div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hc]) hlam))
    unfold radicand
    have h3 : Real.sqrt (-3 * c ^ 2 / lam) ^ 3 =
        Real.sqrt (-3 * c ^ 2 / lam) * Real.sqrt (-3 * c ^ 2 / lam) ^ 2 := by ring
    rw [zero_add, h3, hsq]
    have hlam0 : lam ≠ 0 := ne_of_lt hlam
    field_simp
    ring

/-- Exact factorization of `radicand c lam A` around the turning point `x₁`:
`A + x + (λ/(3c²)) x³ = (x₁ - x) (A/x₁ + (-λ/(3c²)) x (x + x₁))`. -/
theorem radicand_factor {c lam A : ℝ} (hc : c ≠ 0) (hlam : lam < 0) (hA : 0 ≤ A) (x : ℝ) :
    radicand c lam A x =
      (turningPoint c lam A - x) *
        (A / turningPoint c lam A + (-lam / (3 * c ^ 2)) * x * (x + turningPoint c lam A)) := by
  set x₁ := turningPoint c lam A
  have hx₁ : x₁ ≠ 0 := ne_of_gt (turningPoint_pos hc hlam hA)
  have hroot : radicand c lam A x₁ = 0 := radicand_turningPoint hc hlam hA
  unfold radicand at hroot ⊢
  field_simp at hroot ⊢
  linear_combination x * hroot

/-- On `(0, x₁)`, the radicand is strictly positive. -/
theorem radicand_pos_of_lt_turningPoint {c lam A x : ℝ} (hc : c ≠ 0) (hlam : lam < 0) (hA : 0 ≤ A)
    (hx0 : 0 < x) (hx1 : x < turningPoint c lam A) : 0 < radicand c lam A x := by
  rw [radicand_factor hc hlam hA x]
  have hx₁ : 0 < turningPoint c lam A := turningPoint_pos hc hlam hA
  have h1 : 0 < turningPoint c lam A - x := sub_pos.2 hx1
  have hm : 0 < -lam / (3 * c ^ 2) := div_pos (by linarith) (by positivity)
  have h2 : 0 < A / turningPoint c lam A + (-lam / (3 * c ^ 2)) * x * (x + turningPoint c lam A) :=
    add_pos_of_nonneg_of_pos (div_nonneg hA hx₁.le) (by positivity)
  exact mul_pos h1 h2

/-- The integrand `(1/c) √(x / (A + x + (λ/(3c²)) x³))` of the Friedmann time integral. -/
noncomputable def timeIntegrand (c lam A x : ℝ) : ℝ :=
  (1 / c) * Real.sqrt (x / radicand c lam A x)

/-- The time to reach radius `x` from `R = 0`:
`T(x) = (1/c) ∫₀ˣ √(u / (A + u + (λ/(3c²)) u³)) du`. -/
noncomputable def timeOfRadius (c lam A x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, timeIntegrand c lam A u

/-- The half-period `t_half = T(x₁)` for `λ < 0`, `A ≥ 0`, `c > 0`. -/
noncomputable def halfPeriod (c lam A : ℝ) : ℝ :=
  timeOfRadius c lam A (turningPoint c lam A)

/-- The full period `t_π = 2 t_half` for `λ < 0`, `A ≥ 0`, `c > 0`. -/
noncomputable def negLamPeriod (c lam A : ℝ) : ℝ :=
  2 * halfPeriod c lam A

private theorem timeIntegrand_nonneg {c lam A x : ℝ} (hc : 0 < c) :
    0 ≤ timeIntegrand c lam A x := by
  unfold timeIntegrand
  exact mul_nonneg (div_nonneg zero_le_one hc.le) (Real.sqrt_nonneg _)

private theorem timeIntegrand_pos {c lam A x : ℝ} (hc : 0 < c) (hlam : lam < 0) (hA : 0 ≤ A)
    (hx : x ∈ Ioo 0 (turningPoint c lam A)) :
    0 < timeIntegrand c lam A x := by
  unfold timeIntegrand
  have hr := radicand_pos_of_lt_turningPoint hc.ne' hlam hA hx.1 hx.2
  exact mul_pos (div_pos one_pos hc) (Real.sqrt_pos.2 (div_pos hx.1 hr))

private theorem timeIntegrand_continuousAt {c lam A x : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hA : 0 ≤ A) (hx : x ∈ Ioo 0 (turningPoint c lam A)) :
    ContinuousAt (timeIntegrand c lam A) x := by
  have hr : radicand c lam A x ≠ 0 :=
    ne_of_gt (radicand_pos_of_lt_turningPoint hc.ne' hlam hA hx.1 hx.2)
  have hrc : ContinuousAt (radicand c lam A) x := by unfold radicand; fun_prop
  unfold timeIntegrand
  exact continuousAt_const.mul ((continuousAt_id.div hrc hr).sqrt)

private theorem timeIntegrand_continuousOn {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hA : 0 ≤ A) : ContinuousOn (timeIntegrand c lam A) (Ioo 0 (turningPoint c lam A)) :=
  fun _ hx ↦ (timeIntegrand_continuousAt hc hlam hA hx).continuousWithinAt

/-- Finiteness of the improper half-period integral: for `c > 0`, `λ < 0`, `A ≥ 0`, the time
integrand is interval-integrable on `[0, x₁]`. -/
theorem timeIntegrand_intervalIntegrable {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hA : 0 ≤ A) :
    IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume 0 (turningPoint c lam A) := by
  set x₁ := turningPoint c lam A with hx₁_def
  have hx₁ : 0 < x₁ := turningPoint_pos hc.ne' hlam hA
  set m := -lam / (3 * c ^ 2) with hm_def
  have hm : 0 < m := div_pos (by linarith) (by positivity)
  set C := 1 / (c * Real.sqrt (m * x₁))
  have hg_int : IntervalIntegrable (fun u : ℝ ↦ C * (x₁ - u) ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume 0 x₁ := by
    have hpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)))
        MeasureTheory.volume 0 x₁ :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hcomp := (hpow.comp_sub_left x₁).const_mul C
    simpa using hcomp.symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx₁.le] at hg_int ⊢
  refine hg_int.mono' ?_ ?_
  · have hmeas : MeasureTheory.AEStronglyMeasurable (timeIntegrand c lam A)
        (MeasureTheory.volume.restrict (Ioo 0 x₁)) :=
      (timeIntegrand_continuousOn hc hlam hA).aestronglyMeasurable isOpen_Ioo.measurableSet
    rwa [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc] at hmeas
  · rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine (MeasureTheory.ae_restrict_iff' isOpen_Ioo.measurableSet).2 (Eventually.of_forall ?_)
    intro u hu
    rw [Real.norm_of_nonneg (timeIntegrand_nonneg hc)]
    have hsub : 0 < x₁ - u := sub_pos.2 hu.2
    have hfac := radicand_factor hc.ne' hlam hA u
    rw [← hx₁_def, ← hm_def] at hfac
    have hu_pos : 0 < u := hu.1
    have hrad_ge : (x₁ - u) * (m * u * x₁) ≤ radicand c lam A u := by
      rw [hfac]
      apply mul_le_mul_of_nonneg_left _ hsub.le
      have h1 : 0 ≤ A / x₁ := div_nonneg hA hx₁.le
      have h2 : 0 ≤ m * u * u := by positivity
      nlinarith
    have hdiv : u / radicand c lam A u ≤ 1 / ((m * x₁) * (x₁ - u)) := by
      have hpos : 0 < (x₁ - u) * (m * u * x₁) := by positivity
      have hstep : u / radicand c lam A u ≤ u / ((x₁ - u) * (m * u * x₁)) :=
        div_le_div_of_nonneg_left hu.1.le hpos hrad_ge
      refine hstep.trans_eq ?_
      have hu0 : u ≠ 0 := ne_of_gt hu.1
      field_simp
    have hsqrt : Real.sqrt (u / radicand c lam A u) ≤
        (1 / Real.sqrt (m * x₁)) * (x₁ - u) ^ (-(1 / 2 : ℝ)) := by
      calc Real.sqrt (u / radicand c lam A u)
          ≤ Real.sqrt (1 / ((m * x₁) * (x₁ - u))) := Real.sqrt_le_sqrt hdiv
        _ = 1 / (Real.sqrt (m * x₁) * Real.sqrt (x₁ - u)) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by positivity)]
        _ = (1 / Real.sqrt (m * x₁)) * (x₁ - u) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg hsub.le, ← Real.sqrt_eq_rpow]
            ring
    unfold timeIntegrand
    have hmul := mul_le_mul_of_nonneg_left hsqrt (div_nonneg zero_le_one hc.le)
    refine hmul.trans_eq ?_
    ring

/-- The time-to-radius map `T(x)` is continuous on `[0, x₁]`. -/
theorem timeOfRadius_continuousOn {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0) (hA : 0 ≤ A) :
    ContinuousOn (timeOfRadius c lam A) (Icc 0 (turningPoint c lam A)) := by
  have hx₁ : 0 ≤ turningPoint c lam A := (turningPoint_pos hc.ne' hlam hA).le
  have hint := timeIntegrand_intervalIntegrable hc hlam hA
  have h := intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc)
  rwa [uIcc_of_le hx₁] at h

/-- The time-to-radius map `T(x)` is strictly increasing on `[0, x₁]`. -/
theorem timeOfRadius_strictMonoOn {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0) (hA : 0 ≤ A) :
    StrictMonoOn (timeOfRadius c lam A) (Icc 0 (turningPoint c lam A)) := by
  intro a ha b hb hab
  set x₁ := turningPoint c lam A
  have hx₁ := turningPoint_pos hc.ne' hlam hA
  have hint := timeIntegrand_intervalIntegrable hc hlam hA
  have hsub : ∀ p q, p ∈ Icc (0 : ℝ) x₁ → q ∈ Icc (0 : ℝ) x₁ →
      IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume p q := by
    intro p q hp hq
    refine hint.mono_set (uIcc_subset_uIcc ?_ ?_)
    · rw [uIcc_of_le hx₁.le]; exact hp
    · rw [uIcc_of_le hx₁.le]; exact hq
  let a' := a + (b - a) / 3
  let b' := a + 2 * (b - a) / 3
  have ha' : a < a' := by dsimp [a']; linarith
  have hab' : a' < b' := by dsimp [a', b']; linarith
  have hb' : b' < b := by dsimp [b']; linarith
  have ha'_mem : a' ∈ Icc (0 : ℝ) x₁ := ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have hb'_mem : b' ∈ Icc (0 : ℝ) x₁ := ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have hmid_pos : 0 < ∫ u in a'..b', timeIntegrand c lam A u := by
    apply intervalIntegral.integral_pos hab'
    · exact (timeIntegrand_continuousOn hc hlam hA).mono (fun u hu ↦
        ⟨lt_of_le_of_lt ha.1 (lt_of_lt_of_le ha' hu.1),
         lt_of_le_of_lt hu.2 (lt_of_lt_of_le hb' hb.2)⟩)
    · exact fun u _ ↦ timeIntegrand_nonneg hc
    · refine ⟨a', left_mem_Icc.2 hab'.le, timeIntegrand_pos hc hlam hA ?_⟩
      exact ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have h1 : 0 ≤ ∫ u in a..a', timeIntegrand c lam A u :=
    intervalIntegral.integral_nonneg ha'.le (fun _ _ ↦ timeIntegrand_nonneg hc)
  have h2 : 0 ≤ ∫ u in b'..b, timeIntegrand c lam A u :=
    intervalIntegral.integral_nonneg hb'.le (fun _ _ ↦ timeIntegrand_nonneg hc)
  have hdiff : timeOfRadius c lam A b - timeOfRadius c lam A a =
      (∫ u in a..a', timeIntegrand c lam A u) +
      (∫ u in a'..b', timeIntegrand c lam A u) +
      (∫ u in b'..b, timeIntegrand c lam A u) := by
    unfold timeOfRadius
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hsub 0 a (left_mem_Icc.2 hx₁.le) ha) (hsub a b ha hb)
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hsub a a' ha ha'_mem) (hsub a' b' ha'_mem hb'_mem)
    have hs3 := intervalIntegral.integral_add_adjacent_intervals
      (hsub a b' ha hb'_mem) (hsub b' b hb'_mem hb)
    linarith
  linarith

/-- Positivity of the half-period: for `c > 0`, `λ < 0`, `A ≥ 0`, `t_half > 0`. -/
theorem halfPeriod_pos {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0) (hA : 0 ≤ A) :
    0 < halfPeriod c lam A := by
  have hx₁ := turningPoint_pos hc.ne' hlam hA
  have h0 : timeOfRadius c lam A 0 = 0 := by simp [timeOfRadius]
  rw [halfPeriod, ← h0]
  exact timeOfRadius_strictMonoOn hc hlam hA (left_mem_Icc.2 hx₁.le) (right_mem_Icc.2 hx₁.le) hx₁

/-- Positivity of the full period `t_π = 2 t_half`. -/
theorem negLamPeriod_pos {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0) (hA : 0 ≤ A) :
    0 < negLamPeriod c lam A := by
  unfold negLamPeriod
  linarith [halfPeriod_pos hc hlam hA]

private theorem timeOfRadius_hasDerivAt {c lam A x : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hA : 0 ≤ A) (hx : x ∈ Ioo 0 (turningPoint c lam A)) :
    HasDerivAt (timeOfRadius c lam A) (timeIntegrand c lam A x) x := by
  have hx₁ := turningPoint_pos hc.ne' hlam hA
  have hx_mem : x ∈ uIcc 0 (turningPoint c lam A) := by
    rw [uIcc_of_le hx₁.le]
    exact ⟨hx.1.le, hx.2.le⟩
  have hint := (timeIntegrand_intervalIntegrable hc hlam hA).mono_set
    (uIcc_subset_uIcc left_mem_uIcc hx_mem)
  have hcont := timeIntegrand_continuousAt hc hlam hA hx
  exact intervalIntegral.integral_hasDerivAt_right hint
    ((timeIntegrand_continuousOn hc hlam hA).stronglyMeasurableAtFilter isOpen_Ioo x hx) hcont

/-- Order isomorphism `Icc 0 x₁ ≃o Icc 0 t_half` induced by the time-to-radius integral. -/
noncomputable def timeOfRadiusOrderIso {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hA : 0 ≤ A) :
    Icc 0 (turningPoint c lam A) ≃o Icc 0 (halfPeriod c lam A) := by
  have hx₁ := turningPoint_pos hc.ne' hlam hA
  have hmono := timeOfRadius_strictMonoOn hc hlam hA
  have hcont := timeOfRadius_continuousOn hc hlam hA
  have h0 : timeOfRadius c lam A 0 = 0 := by simp [timeOfRadius]
  have hmem : ∀ x ∈ Icc 0 (turningPoint c lam A),
      timeOfRadius c lam A x ∈ Icc 0 (halfPeriod c lam A) := fun x hx ↦
    ⟨by rw [← h0]; exact hmono.monotoneOn (left_mem_Icc.2 hx₁.le) hx hx.1,
     hmono.monotoneOn hx (right_mem_Icc.2 hx₁.le) hx.2⟩
  refine StrictMono.orderIsoOfSurjective
    (fun x : Icc 0 (turningPoint c lam A) ↦ ⟨timeOfRadius c lam A x, hmem x x.2⟩)
    (fun x y hxy ↦ hmono x.2 y.2 hxy) ?_
  intro y
  have hy : y.1 ∈ Icc (timeOfRadius c lam A 0) (timeOfRadius c lam A (turningPoint c lam A)) := by
    rw [h0]; exact y.2
  obtain ⟨x, hx, hTx⟩ := intermediate_value_Icc hx₁.le hcont hy
  exact ⟨⟨x, hx⟩, Subtype.ext hTx⟩

/-- The rising half-cycle scale factor on `[0, t_half]` obtained by inverting `timeOfRadius`. -/
noncomputable def negLamHalfWorld (c lam A t : ℝ) : ℝ :=
  if h : 0 < c ∧ lam < 0 ∧ 0 ≤ A then
    if ht : t ∈ Icc 0 (halfPeriod c lam A) then
      ((timeOfRadiusOrderIso h.1 h.2.1 h.2.2).symm ⟨t, ht⟩ : ℝ)
    else 0
  else 0

private theorem negLamHalfWorld_mem_Icc {c lam A t : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hA : 0 ≤ A) (ht : t ∈ Icc 0 (halfPeriod c lam A)) :
    negLamHalfWorld c lam A t ∈ Icc 0 (turningPoint c lam A) := by
  unfold negLamHalfWorld
  rw [dite_eq_left_of_eq_true (eq_true ⟨hc, hlam, hA⟩), dite_eq_left_of_eq_true (eq_true ht)]
  exact ((timeOfRadiusOrderIso hc hlam hA).symm ⟨t, ht⟩).2

private theorem timeOfRadius_negLamHalfWorld {c lam A t : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hA : 0 ≤ A) (ht : t ∈ Icc 0 (halfPeriod c lam A)) :
    timeOfRadius c lam A (negLamHalfWorld c lam A t) = t := by
  unfold negLamHalfWorld
  rw [dite_eq_left_of_eq_true (eq_true ⟨hc, hlam, hA⟩), dite_eq_left_of_eq_true (eq_true ht)]
  exact congrArg Subtype.val ((timeOfRadiusOrderIso hc hlam hA).apply_symm_apply ⟨t, ht⟩)

private theorem negLamHalfWorld_timeOfRadius {c lam A x : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hA : 0 ≤ A) (hx : x ∈ Icc 0 (turningPoint c lam A)) :
    negLamHalfWorld c lam A (timeOfRadius c lam A x) = x := by
  have hx₁ := turningPoint_pos hc.ne' hlam hA
  have hmono := timeOfRadius_strictMonoOn hc hlam hA
  have h0 : timeOfRadius c lam A 0 = 0 := by simp [timeOfRadius]
  have ht : timeOfRadius c lam A x ∈ Icc 0 (halfPeriod c lam A) :=
    ⟨by rw [← h0]; exact hmono.monotoneOn (left_mem_Icc.2 hx₁.le) hx hx.1,
     hmono.monotoneOn hx (right_mem_Icc.2 hx₁.le) hx.2⟩
  unfold negLamHalfWorld
  rw [dite_eq_left_of_eq_true (eq_true ⟨hc, hlam, hA⟩), dite_eq_left_of_eq_true (eq_true ht)]
  exact congrArg Subtype.val ((timeOfRadiusOrderIso hc hlam hA).symm_apply_apply ⟨x, hx⟩)

private theorem negLamHalfWorld_zero {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0) (hA : 0 ≤ A) :
    negLamHalfWorld c lam A 0 = 0 := by
  have hx₁ := turningPoint_pos hc.ne' hlam hA
  have h0 : timeOfRadius c lam A 0 = 0 := by simp [timeOfRadius]
  simpa [h0] using negLamHalfWorld_timeOfRadius hc hlam hA (left_mem_Icc.2 hx₁.le)

private theorem negLamHalfWorld_halfPeriod {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hA : 0 ≤ A) : negLamHalfWorld c lam A (halfPeriod c lam A) = turningPoint c lam A := by
  have hx₁ := turningPoint_pos hc.ne' hlam hA
  exact negLamHalfWorld_timeOfRadius hc hlam hA (right_mem_Icc.2 hx₁.le)

private theorem negLamHalfWorld_continuousOn {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hA : 0 ≤ A) : ContinuousOn (negLamHalfWorld c lam A) (Icc 0 (halfPeriod c lam A)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : Set.domRestrict (Icc 0 (halfPeriod c lam A)) (negLamHalfWorld c lam A) =
      fun t ↦ ((timeOfRadiusOrderIso hc hlam hA).symm t : ℝ) := by
    ext t
    simp only [Set.domRestrict_apply, negLamHalfWorld]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hc, hlam, hA⟩), dite_eq_left_of_eq_true (eq_true t.2)]
  rw [heq]
  exact continuous_subtype_val.comp (timeOfRadiusOrderIso hc hlam hA).symm.continuous

private theorem negLamHalfWorld_mem_Ioo {c lam A t : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hA : 0 ≤ A) (ht : t ∈ Ioo 0 (halfPeriod c lam A)) :
    negLamHalfWorld c lam A t ∈ Ioo 0 (turningPoint c lam A) := by
  have hmem := negLamHalfWorld_mem_Icc hc hlam hA ⟨ht.1.le, ht.2.le⟩
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · intro h0
    have := timeOfRadius_negLamHalfWorld hc hlam hA ⟨ht.1.le, ht.2.le⟩
    rw [← h0] at this
    simp [timeOfRadius] at this
    linarith [ht.1]
  · intro h1
    have := timeOfRadius_negLamHalfWorld hc hlam hA ⟨ht.1.le, ht.2.le⟩
    rw [h1] at this
    exact (ne_of_lt ht.2) this.symm

private theorem negLamHalfWorld_hasDerivAt {c lam A t : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hA : 0 ≤ A) (ht : t ∈ Ioo 0 (halfPeriod c lam A)) :
    HasDerivAt (negLamHalfWorld c lam A)
      (timeIntegrand c lam A (negLamHalfWorld c lam A t))⁻¹ t := by
  have hx := negLamHalfWorld_mem_Ioo hc hlam hA ht
  have hT := timeOfRadius_hasDerivAt hc hlam hA hx
  have hne : timeIntegrand c lam A (negLamHalfWorld c lam A t) ≠ 0 :=
    ne_of_gt (timeIntegrand_pos hc hlam hA hx)
  have hcont : ContinuousAt (negLamHalfWorld c lam A) t :=
    (negLamHalfWorld_continuousOn hc hlam hA).continuousAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
  refine HasDerivAt.of_local_left_inverse hcont hT hne ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact timeOfRadius_negLamHalfWorld hc hlam hA ⟨hs.1.le, hs.2.le⟩

/-- Symmetric triangle fold of period `2T` mapping `ℝ` onto `[0, T]`:
`periodicFold T t = T - |Int.fract (t / (2T)) · 2T - T|`. -/
noncomputable def periodicFold (T t : ℝ) : ℝ :=
  T - |Int.fract (t / (2 * T)) * (2 * T) - T|

private theorem periodicFold_mem_Icc {T : ℝ} (hT : 0 < T) (t : ℝ) :
    periodicFold T t ∈ Icc 0 T := by
  unfold periodicFold
  have hf0 : 0 ≤ Int.fract (t / (2 * T)) := Int.fract_nonneg _
  have hf1 : Int.fract (t / (2 * T)) < 1 := Int.fract_lt_one _
  have hu0 : 0 ≤ Int.fract (t / (2 * T)) * (2 * T) := mul_nonneg hf0 (by positivity)
  have hu1 : Int.fract (t / (2 * T)) * (2 * T) < 2 * T := by nlinarith
  have habs : |Int.fract (t / (2 * T)) * (2 * T) - T| ≤ T := abs_le.2 ⟨by linarith, by linarith⟩
  exact ⟨by linarith, by linarith [abs_nonneg (Int.fract (t / (2 * T)) * (2 * T) - T)]⟩

private theorem periodicFold_add_int_mul {T : ℝ} (hT : 0 < T) (t : ℝ) (k : ℤ) :
    periodicFold T (t + k * (2 * T)) = periodicFold T t := by
  unfold periodicFold
  have h2T : 2 * T ≠ 0 := by positivity
  have hdiv : (t + (k : ℝ) * (2 * T)) / (2 * T) = t / (2 * T) + (k : ℝ) := by field_simp
  rw [hdiv, Int.fract_add_intCast]

private theorem periodicFold_periodic {T : ℝ} (hT : 0 < T) (t : ℝ) :
    periodicFold T (t + 2 * T) = periodicFold T t := by
  simpa using periodicFold_add_int_mul hT t 1

private theorem periodicFold_eq_sub_abs {T t : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t) (ht1 : t < 2 * T) :
    periodicFold T t = T - |t - T| := by
  unfold periodicFold
  have h2T : 0 < 2 * T := by positivity
  have hdiv0 : 0 ≤ t / (2 * T) := div_nonneg ht0 h2T.le
  have hdiv1 : t / (2 * T) < 1 := (div_lt_one h2T).2 ht1
  rw [Int.fract_eq_self.2 ⟨hdiv0, hdiv1⟩, div_mul_cancel₀ t h2T.ne']

private theorem periodicFold_eq_self {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    periodicFold T t = t := by
  rw [periodicFold_eq_sub_abs hT ht.1 (by linarith [ht.2])]
  rw [abs_of_nonpos (by linarith [ht.2])]
  ring

private theorem periodicFold_eq_sub {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ico T (2 * T)) :
    periodicFold T t = 2 * T - t := by
  rw [periodicFold_eq_sub_abs hT (by linarith [ht.1]) ht.2]
  rw [abs_of_nonneg (by linarith [ht.1])]
  ring

/-- The periodic cosmological scale factor `R(t)` for `λ < 0` and `A ≥ 0`, obtained by symmetric
periodic extension of the inverse of the Friedmann time integral with period `t_π = 2 t_half`. -/
noncomputable def negLamPeriodicWorld (c lam A t : ℝ) : ℝ :=
  negLamHalfWorld c lam A (periodicFold (halfPeriod c lam A) t)

/-- At `t = 0`, the negative-curvature periodic world starts at `R(0) = 0`. -/
theorem negLamPeriodicWorld_zero {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0) (hA : 0 ≤ A) :
    negLamPeriodicWorld c lam A 0 = 0 := by
  have hT := halfPeriod_pos hc hlam hA
  rw [negLamPeriodicWorld, periodicFold_eq_self hT (left_mem_Icc.2 hT.le),
    negLamHalfWorld_zero hc hlam hA]

/-- At half the period `t = t_half`, the radius attains its maximum `x₁`. -/
theorem negLamPeriodicWorld_half {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0) (hA : 0 ≤ A) :
    negLamPeriodicWorld c lam A (halfPeriod c lam A) = turningPoint c lam A := by
  have hT := halfPeriod_pos hc hlam hA
  rw [negLamPeriodicWorld, periodicFold_eq_self hT (right_mem_Icc.2 hT.le),
    negLamHalfWorld_halfPeriod hc hlam hA]

/-- At the full period `t = t_π = 2 t_half`, the radius returns to `0`. -/
theorem negLamPeriodicWorld_period {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0) (hA : 0 ≤ A) :
    negLamPeriodicWorld c lam A (negLamPeriod c lam A) = 0 := by
  have hT := halfPeriod_pos hc hlam hA
  rw [negLamPeriodicWorld, negLamPeriod, ← zero_add (2 * halfPeriod c lam A),
    periodicFold_periodic hT, periodicFold_eq_self hT (left_mem_Icc.2 hT.le),
    negLamHalfWorld_zero hc hlam hA]

/-- For `λ < 0` and `A ≥ 0`, the scale factor `R(t)` is periodic with finite period
`t_π = 2 t_half`. -/
theorem negLamPeriodicWorld_periodic {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0) (hA : 0 ≤ A)
    (t : ℝ) :
    negLamPeriodicWorld c lam A (t + negLamPeriod c lam A) = negLamPeriodicWorld c lam A t := by
  have hT := halfPeriod_pos hc hlam hA
  rw [negLamPeriodicWorld, negLamPeriodicWorld, negLamPeriod, periodicFold_periodic hT]

/-- For all `t ∈ ℝ`, `0 ≤ R(t) ≤ x₁`. -/
theorem negLamPeriodicWorld_bounds {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0) (hA : 0 ≤ A)
    (t : ℝ) :
    0 ≤ negLamPeriodicWorld c lam A t ∧ negLamPeriodicWorld c lam A t ≤ turningPoint c lam A := by
  have hT := halfPeriod_pos hc hlam hA
  exact negLamHalfWorld_mem_Icc hc hlam hA (periodicFold_mem_Icc hT t)

private theorem timeOfRadius_sub_ge_sqrt {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0) (hA : 0 ≤ A) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x ∈ Ioo (turningPoint c lam A / 2) (turningPoint c lam A),
      C₀ * Real.sqrt (turningPoint c lam A - x) ≤
        halfPeriod c lam A - timeOfRadius c lam A x := by
  set x₁ := turningPoint c lam A with hx₁_def
  have hx₁ : 0 < x₁ := turningPoint_pos hc.ne' hlam hA
  set m := -lam / (3 * c ^ 2) with hm_def
  have hm : 0 < m := div_pos (by linarith) (by positivity)
  set Mmax := A / x₁ + 2 * m * x₁ ^ 2 with hMmax_def
  have hMmax : 0 < Mmax := add_pos_of_nonneg_of_pos (div_nonneg hA hx₁.le) (by positivity)
  set K := (1 / c) * Real.sqrt ((x₁ / 2) / Mmax)
  have hK : 0 < K := mul_pos (div_pos one_pos hc) (Real.sqrt_pos.2 (div_pos (by linarith) hMmax))
  refine ⟨2 * K, by positivity, fun x hx ↦ ?_⟩
  have hint := timeIntegrand_intervalIntegrable hc hlam hA
  have hx_mem : x ∈ Icc (0 : ℝ) x₁ := ⟨by linarith [hx.1], hx.2.le⟩
  have hsub_int : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume x x₁ :=
    hint.mono_set (uIcc_subset_uIcc (uIcc_of_le hx₁.le ▸ hx_mem) right_mem_uIcc)
  have hdiff : halfPeriod c lam A - timeOfRadius c lam A x =
      ∫ u in x..x₁, timeIntegrand c lam A u := by
    unfold halfPeriod timeOfRadius
    have h0x : IntervalIntegrable (timeIntegrand c lam A) MeasureTheory.volume 0 x :=
      hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hx₁.le ▸ hx_mem))
    linarith [intervalIntegral.integral_add_adjacent_intervals h0x hsub_int]
  have hpow_int : IntervalIntegrable (fun u : ℝ ↦ K * (x₁ - u) ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume x x₁ := by
    have hp : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)))
        MeasureTheory.volume 0 (x₁ - x) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hcomp := (hp.comp_sub_left x₁).const_mul K
    simpa [sub_sub_cancel] using hcomp.symm
  have hpow_eval : ∫ u in x..x₁, K * (x₁ - u) ^ (-(1 / 2 : ℝ)) = 2 * K * Real.sqrt (x₁ - x) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))), sub_self]
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
    have h1 : (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) := by norm_num
    rw [h1, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
    ring
  rw [hdiff, ← hpow_eval]
  apply intervalIntegral.integral_mono_ae_restrict hx.2.le hpow_int hsub_int
  change ∀ᵐ u ∂MeasureTheory.volume.restrict (Icc x x₁),
    K * (x₁ - u) ^ (-(1 / 2 : ℝ)) ≤ timeIntegrand c lam A u
  rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc]
  refine (MeasureTheory.ae_restrict_iff' isOpen_Ioo.measurableSet).2 (Eventually.of_forall ?_)
  intro u hu
  have hu0 : 0 < u := by linarith [hx.1, hu.1]
  have hsub : 0 < x₁ - u := sub_pos.2 hu.2
  have hfac := radicand_factor hc.ne' hlam hA u
  rw [← hx₁_def, ← hm_def] at hfac
  have hrad_le : radicand c lam A u ≤ (x₁ - u) * Mmax := by
    rw [hfac, hMmax_def]
    apply mul_le_mul_of_nonneg_left _ hsub.le
    have hu_le : u ≤ x₁ := hu.2.le
    have h1 : u * (u + x₁) ≤ 2 * x₁ ^ 2 := by nlinarith
    have h2 : m * (u * (u + x₁)) ≤ m * (2 * x₁ ^ 2) := mul_le_mul_of_nonneg_left h1 hm.le
    linarith
  have hrad_pos : 0 < radicand c lam A u :=
    radicand_pos_of_lt_turningPoint hc.ne' hlam hA hu0 hu.2
  have hdiv : ((x₁ / 2) / Mmax) / (x₁ - u) ≤ u / radicand c lam A u := by
    have h1 : (x₁ / 2) / ((x₁ - u) * Mmax) ≤ (x₁ / 2) / radicand c lam A u :=
      div_le_div_of_nonneg_left (by linarith) hrad_pos hrad_le
    have h2 : (x₁ / 2) / radicand c lam A u ≤ u / radicand c lam A u :=
      div_le_div_of_nonneg_right (by linarith [hx.1, hu.1]) hrad_pos.le
    refine le_trans ?_ (h1.trans h2)
    rw [div_div, mul_comm Mmax (x₁ - u)]
  have hsqrt : Real.sqrt ((x₁ / 2) / Mmax) * (x₁ - u) ^ (-(1 / 2 : ℝ)) ≤
      Real.sqrt (u / radicand c lam A u) := by
    calc Real.sqrt ((x₁ / 2) / Mmax) * (x₁ - u) ^ (-(1 / 2 : ℝ))
        = Real.sqrt (((x₁ / 2) / Mmax) / (x₁ - u)) := by
          rw [Real.rpow_neg hsub.le, ← Real.sqrt_eq_rpow,
            Real.sqrt_div (div_nonneg (by linarith) hMmax.le), ← div_eq_mul_inv]
      _ ≤ Real.sqrt (u / radicand c lam A u) := Real.sqrt_le_sqrt hdiv
  unfold timeIntegrand
  have hmul := mul_le_mul_of_nonneg_left hsqrt (div_nonneg zero_le_one hc.le)
  linarith

private theorem negLamPeriodicWorld_hasDerivAt_half {c lam A : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hA : 0 ≤ A) :
    HasDerivAt (negLamPeriodicWorld c lam A) 0 (halfPeriod c lam A) := by
  set T := halfPeriod c lam A with hT_def
  set x₁ := turningPoint c lam A with hx₁_def
  have hT : 0 < T := halfPeriod_pos hc hlam hA
  have hx₁ : 0 < x₁ := turningPoint_pos hc.ne' hlam hA
  obtain ⟨C₀, hC₀, hbound⟩ := timeOfRadius_sub_ge_sqrt hc hlam hA
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hval : negLamPeriodicWorld c lam A T = x₁ := negLamPeriodicWorld_half hc hlam hA
  have hfold_tendsto : Tendsto (fun t ↦ T - |t - T|) (𝓝 T) (𝓝[Icc 0 T] T) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc0 : Continuous (fun t ↦ T - |t - T|) := by fun_prop
      have ht := (hc0.continuousAt (x := T)).tendsto
      simpa using ht
    · filter_upwards [isOpen_Ioo.mem_nhds (show T ∈ Ioo 0 (2 * T) by constructor <;> linarith)]
        with t ht
      have habs : |t - T| ≤ T := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨by linarith, by linarith [abs_nonneg (t - T)]⟩
  have hR_tendsto : Tendsto (fun t ↦ negLamHalfWorld c lam A (T - |t - T|)) (𝓝 T) (𝓝 x₁) := by
    have hc1 := (negLamHalfWorld_continuousOn hc hlam hA T (right_mem_Icc.2 hT.le)).tendsto
    rw [negLamHalfWorld_halfPeriod hc hlam hA] at hc1
    exact hc1.comp hfold_tendsto
  have hR_tendsto_shift :
      Tendsto (fun h ↦ negLamHalfWorld c lam A (T - |h|)) (𝓝[≠] 0) (𝓝 x₁) := by
    have hshift0 : Tendsto (fun h : ℝ ↦ T + h) (𝓝 0) (𝓝 T) := by
      simpa using ((continuous_const_add T).continuousAt (x := (0 : ℝ))).tendsto
    have hshift : Tendsto (fun h : ℝ ↦ T + h) (𝓝[≠] 0) (𝓝 T) :=
      hshift0.mono_left nhdsWithin_le_nhds
    exact (hR_tendsto.comp hshift).congr (fun h ↦ by simp)
  have hupper_tendsto :
      Tendsto (fun h ↦ Real.sqrt (x₁ - negLamHalfWorld c lam A (T - |h|)) / C₀)
        (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h ↦ x₁ - negLamHalfWorld c lam A (T - |h|)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := x₁)).sub hR_tendsto_shift
    have h2 := (Real.continuous_sqrt.continuousAt.tendsto.comp h1).div_const C₀
    simpa using h2
  refine squeeze_zero_norm' ?_ hupper_tendsto
  have hev1 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), T + h ∈ Ioo 0 (2 * T) ∧ h ≠ 0 := by
    have hmem : Ioo (-T) T ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨by linarith, hT⟩
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with h hh hne
    exact ⟨⟨by linarith [hh.1], by linarith [hh.2]⟩, hne⟩
  have hev2 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), x₁ / 2 < negLamHalfWorld c lam A (T - |h|) :=
    hR_tendsto_shift.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hev1, hev2] with h ⟨hTh, hne⟩ hgt
  have habs_pos : 0 < |h| := abs_pos.2 hne
  have habs_lt : |h| < T := abs_lt.2 ⟨by linarith [hTh.1], by linarith [hTh.2]⟩
  have hfold : periodicFold T (T + h) = T - |h| := by
    rw [periodicFold_eq_sub_abs hT hTh.1.le hTh.2, add_sub_cancel_left]
  set x := negLamHalfWorld c lam A (T - |h|) with hx_def
  have hx_lt : x < x₁ := (negLamHalfWorld_mem_Ioo hc hlam hA ⟨by linarith, by linarith⟩).2
  have hTx : timeOfRadius c lam A x = T - |h| :=
    timeOfRadius_negLamHalfWorld hc hlam hA ⟨by linarith, by linarith⟩
  have hsub_ge : C₀ * Real.sqrt (x₁ - x) ≤ |h| := by
    have hb := hbound x ⟨hgt, hx_lt⟩
    linarith
  have hRval : negLamPeriodicWorld c lam A (T + h) = x := by
    unfold negLamPeriodicWorld
    rw [← hT_def, hfold]
  rw [hRval, hval, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv,
    abs_of_nonpos (show x - x₁ ≤ 0 by linarith)]
  have hsq : x₁ - x = Real.sqrt (x₁ - x) * Real.sqrt (x₁ - x) :=
    (Real.mul_self_sqrt (sub_nonneg.2 hx_lt.le)).symm
  rw [neg_sub, inv_mul_eq_div, div_le_div_iff₀ habs_pos hC₀]
  calc (x₁ - x) * C₀ = Real.sqrt (x₁ - x) * (C₀ * Real.sqrt (x₁ - x)) := by
        conv_lhs => rw [hsq]
        ring
    _ ≤ Real.sqrt (x₁ - x) * |h| :=
        mul_le_mul_of_nonneg_left hsub_ge (Real.sqrt_nonneg _)

/-- For `λ < 0`, `A ≥ 0`, `c > 0`, the periodic scale factor `R(t)` solves Friedmann's first
integral `R'²/c² = (A + R + (λ/(3c²)) R³) / R` at every time `t ∈ ℝ` where `R(t) ≠ 0`
(including at every turning point `t = (2k + 1) t_half`). -/
theorem negLamPeriodicWorld_eqA {c lam A t : ℝ} (hc : 0 < c) (hlam : lam < 0) (hA : 0 ≤ A)
    (hR : negLamPeriodicWorld c lam A t ≠ 0) :
    ∃ R', HasDerivAt (negLamPeriodicWorld c lam A) R' t ∧
      eqA c lam A (negLamPeriodicWorld c lam A t) R' := by
  set T := halfPeriod c lam A with hT_def
  set x₁ := turningPoint c lam A with hx₁_def
  have hT : 0 < T := halfPeriod_pos hc hlam hA
  have h2T : 0 < 2 * T := by positivity
  set k : ℤ := ⌊t / (2 * T)⌋
  set u : ℝ := t - (k : ℝ) * (2 * T) with hu_def
  have hshift_eq : ∀ s : ℝ, negLamPeriodicWorld c lam A s =
      negLamPeriodicWorld c lam A (s - (k : ℝ) * (2 * T)) := by
    intro s
    unfold negLamPeriodicWorld
    rw [← hT_def]
    have hs : s = (s - (k : ℝ) * (2 * T)) + (k : ℝ) * (2 * T) := by ring
    conv_lhs => rw [hs]
    rw [periodicFold_add_int_mul hT]
  have hu0 : 0 ≤ u := by
    have hfl : (k : ℝ) ≤ t / (2 * T) := Int.floor_le _
    rw [le_div_iff₀ h2T] at hfl
    linarith
  have hu1 : u < 2 * T := by
    have hfl : t / (2 * T) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [div_lt_iff₀ h2T] at hfl
    linarith
  have hRu : negLamPeriodicWorld c lam A u ≠ 0 := by
    rw [← hshift_eq t]; exact hR
  have hu_pos : 0 < u := by
    refine lt_of_le_of_ne hu0 ?_
    intro h0
    apply hRu
    rw [← h0]
    exact negLamPeriodicWorld_zero hc hlam hA
  suffices hbase : ∃ R', HasDerivAt (negLamPeriodicWorld c lam A) R' u ∧
      eqA c lam A (negLamPeriodicWorld c lam A u) R' by
    obtain ⟨R', hd, heq⟩ := hbase
    refine ⟨R', ?_, ?_⟩
    · have hcomp0 := hd.comp t ((hasDerivAt_id t).sub_const ((k : ℝ) * (2 * T)))
      have hcomp : HasDerivAt
          (fun s ↦ negLamPeriodicWorld c lam A (s - (k : ℝ) * (2 * T))) R' t := by
        simpa [Function.comp_def] using hcomp0
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall ?_)
      intro s; exact hshift_eq s
    · rw [hshift_eq t]; exact heq
  rcases lt_trichotomy u T with hu_lt | hu_eq | hu_gt
  · -- Rising branch: `u ∈ (0, T)`
    have hd_half := negLamHalfWorld_hasDerivAt hc hlam hA ⟨hu_pos, hu_lt⟩
    have hloc : negLamPeriodicWorld c lam A =ᶠ[𝓝 u] negLamHalfWorld c lam A := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hu_pos, hu_lt⟩] with s hs
      unfold negLamPeriodicWorld
      rw [← hT_def, periodicFold_eq_self hT ⟨hs.1.le, hs.2.le⟩]
    have hd : HasDerivAt (negLamPeriodicWorld c lam A)
        (timeIntegrand c lam A (negLamHalfWorld c lam A u))⁻¹ u :=
      hd_half.congr_of_eventuallyEq hloc
    refine ⟨_, hd, ?_⟩
    have hval : negLamPeriodicWorld c lam A u = negLamHalfWorld c lam A u := hloc.self_of_nhds
    rw [hval]
    set x := negLamHalfWorld c lam A u
    have hx : x ∈ Ioo 0 x₁ := negLamHalfWorld_mem_Ioo hc hlam hA ⟨hu_pos, hu_lt⟩
    have hr_pos : 0 < radicand c lam A x :=
      radicand_pos_of_lt_turningPoint hc.ne' hlam hA hx.1 hx.2
    unfold eqA timeIntegrand
    have hsq : Real.sqrt (x / radicand c lam A x) ^ 2 = x / radicand c lam A x :=
      Real.sq_sqrt (div_nonneg hx.1.le hr_pos.le)
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have hr0 : radicand c lam A x ≠ 0 := ne_of_gt hr_pos
    rw [inv_pow, mul_pow, one_div, inv_pow, hsq]
    unfold radicand at hr0 ⊢
    field_simp
  · -- Turning point: `u = T`, `R(T) = x₁`, `R'(T) = 0`
    rw [hu_eq]
    refine ⟨0, negLamPeriodicWorld_hasDerivAt_half hc hlam hA, ?_⟩
    rw [negLamPeriodicWorld_half hc hlam hA]
    unfold eqA
    have hroot : radicand c lam A x₁ = 0 := radicand_turningPoint hc.ne' hlam hA
    unfold radicand at hroot
    rw [hroot]
    simp
  · -- Falling branch: `u ∈ (T, 2T)`
    have hv : 2 * T - u ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
    have hd_half := negLamHalfWorld_hasDerivAt hc hlam hA hv
    have hd_comp : HasDerivAt (fun s ↦ negLamHalfWorld c lam A (2 * T - s))
        (-(timeIntegrand c lam A (negLamHalfWorld c lam A (2 * T - u)))⁻¹) u := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 2 * T - s) (-1) u := by
        have := (hasDerivAt_id u).const_sub (2 * T)
        simpa using this
      have h0 := HasDerivAt.comp u hd_half hsub
      simpa [Function.comp_def] using h0
    have hloc : negLamPeriodicWorld c lam A =ᶠ[𝓝 u]
        fun s ↦ negLamHalfWorld c lam A (2 * T - s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hu_gt, hu1⟩] with s hs
      unfold negLamPeriodicWorld
      rw [← hT_def, periodicFold_eq_sub hT ⟨hs.1.le, hs.2⟩]
    have hd : HasDerivAt (negLamPeriodicWorld c lam A)
        (-(timeIntegrand c lam A (negLamHalfWorld c lam A (2 * T - u)))⁻¹) u :=
      hd_comp.congr_of_eventuallyEq hloc
    refine ⟨_, hd, ?_⟩
    have hval : negLamPeriodicWorld c lam A u = negLamHalfWorld c lam A (2 * T - u) :=
      hloc.self_of_nhds
    rw [hval]
    set x := negLamHalfWorld c lam A (2 * T - u)
    have hx : x ∈ Ioo 0 x₁ := negLamHalfWorld_mem_Ioo hc hlam hA hv
    have hr_pos : 0 < radicand c lam A x :=
      radicand_pos_of_lt_turningPoint hc.ne' hlam hA hx.1 hx.2
    unfold eqA timeIntegrand
    have hsq : Real.sqrt (x / radicand c lam A x) ^ 2 = x / radicand c lam A x :=
      Real.sq_sqrt (div_nonneg hx.1.le hr_pos.le)
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have hr0 : radicand c lam A x ≠ 0 := ne_of_gt hr_pos
    rw [neg_sq, inv_pow, mul_pow, one_div, inv_pow, hsq]
    unfold radicand at hr0 ⊢
    field_simp

/-! ### The exact `A = 0`, `λ < 0` trigonometric solution -/

/-- The exact trigonometric solution for `λ < 0`, `A = 0` (empty negative-curvature world):
`R(t) = √(-3c²/λ) sin(√(-λ/3) t)`. -/
noncomputable def emptyNegLamWorld (c lam t : ℝ) : ℝ :=
  Real.sqrt (-3 * c ^ 2 / lam) * Real.sin (Real.sqrt (-lam / 3) * t)

/-- For `c > 0` and `λ < 0`, `R(t) = √(-3c²/λ) sin(√(-λ/3) t)` solves the first integral `eqA`
with `A = 0` at every `t` where `R(t) ≠ 0`. -/
theorem emptyNegLamWorld_eqA {c lam t : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hR : emptyNegLamWorld c lam t ≠ 0) :
    HasDerivAt (emptyNegLamWorld c lam) (c * Real.cos (Real.sqrt (-lam / 3) * t)) t ∧
      eqA c lam 0 (emptyNegLamWorld c lam t) (c * Real.cos (Real.sqrt (-lam / 3) * t)) := by
  set ω := Real.sqrt (-lam / 3) with hω_def
  set Rmax := Real.sqrt (-3 * c ^ 2 / lam) with hRmax_def
  have hω_sq : ω ^ 2 = -lam / 3 := Real.sq_sqrt (by linarith)
  have hRmax_sq : Rmax ^ 2 = -3 * c ^ 2 / lam :=
    Real.sq_sqrt (le_of_lt (div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hc.ne']) hlam))
  have hprod : Rmax * ω = c := by
    rw [hRmax_def, hω_def, ← Real.sqrt_mul (le_of_lt
      (div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hc.ne']) hlam))]
    have hsimp : -3 * c ^ 2 / lam * (-lam / 3) = c ^ 2 := by
      have hlam0 : lam ≠ 0 := ne_of_lt hlam
      field_simp
    rw [hsimp, Real.sqrt_sq hc.le]
  have hd : HasDerivAt (emptyNegLamWorld c lam) (c * Real.cos (ω * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h2 : HasDerivAt (fun s ↦ Rmax * Real.sin (ω * s)) (Rmax * (Real.cos (ω * t) * ω)) t :=
      (h1.sin).const_mul Rmax
    have hfun : emptyNegLamWorld c lam = fun s ↦ Rmax * Real.sin (ω * s) := rfl
    rw [hfun]
    convert h2 using 1
    rw [← hprod]
    ring
  refine ⟨hd, ?_⟩
  unfold eqA
  unfold emptyNegLamWorld at hR ⊢
  rw [← hRmax_def, ← hω_def] at hR ⊢
  have hRmax_ne : Rmax ≠ 0 := left_ne_zero_of_mul hR
  have hsin_ne : Real.sin (ω * t) ≠ 0 := right_ne_zero_of_mul hR
  have hlam0 : lam ≠ 0 := ne_of_lt hlam
  have htrig : Real.cos (ω * t) ^ 2 = 1 - Real.sin (ω * t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (ω * t)]
  have h3 : (Rmax * Real.sin (ω * t)) ^ 3 =
      (Rmax * Real.sin (ω * t)) * Rmax ^ 2 * Real.sin (ω * t) ^ 2 := by ring
  rw [zero_add, h3, hRmax_sq, mul_pow, htrig]
  field_simp
  ring

/-- For `c > 0` and `λ < 0`, `R(t) = √(-3c²/λ) sin(√(-λ/3) t)` also solves the second-order
Friedmann equation `eqR` at every `t` where `R(t) ≠ 0`. -/
theorem emptyNegLamWorld_eqR {c lam t : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hR : emptyNegLamWorld c lam t ≠ 0) :
    HasDerivAt (fun s ↦ c * Real.cos (Real.sqrt (-lam / 3) * s))
      ((lam / 3) * emptyNegLamWorld c lam t) t ∧
      eqR c lam (emptyNegLamWorld c lam t) (c * Real.cos (Real.sqrt (-lam / 3) * t))
        ((lam / 3) * emptyNegLamWorld c lam t) := by
  set ω := Real.sqrt (-lam / 3) with hω_def
  set Rmax := Real.sqrt (-3 * c ^ 2 / lam) with hRmax_def
  have hω_sq : ω ^ 2 = -lam / 3 := Real.sq_sqrt (by linarith)
  have hRmax_sq : Rmax ^ 2 = -3 * c ^ 2 / lam :=
    Real.sq_sqrt (le_of_lt (div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hc.ne']) hlam))
  have hprod : Rmax * ω = c := by
    rw [hRmax_def, hω_def, ← Real.sqrt_mul (le_of_lt
      (div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hc.ne']) hlam))]
    have hsimp : -3 * c ^ 2 / lam * (-lam / 3) = c ^ 2 := by
      have hlam0 : lam ≠ 0 := ne_of_lt hlam
      field_simp
    rw [hsimp, Real.sqrt_sq hc.le]
  have hd2 : HasDerivAt (fun s ↦ c * Real.cos (ω * s))
      ((lam / 3) * emptyNegLamWorld c lam t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h2 : HasDerivAt (fun s ↦ c * Real.cos (ω * s)) (c * (-Real.sin (ω * t) * ω)) t :=
      (h1.cos).const_mul c
    convert h2 using 1
    unfold emptyNegLamWorld
    rw [← hRmax_def, ← hω_def, ← hprod]
    have : Rmax * ω * (-Real.sin (ω * t) * ω) = -ω ^ 2 * (Rmax * Real.sin (ω * t)) := by ring
    rw [this, hω_sq]
    ring
  refine ⟨hd2, ?_⟩
  unfold eqR
  unfold emptyNegLamWorld at hR ⊢
  rw [← hRmax_def, ← hω_def] at hR ⊢
  have hRmax_ne : Rmax ≠ 0 := left_ne_zero_of_mul hR
  have hsin_ne : Real.sin (ω * t) ≠ 0 := right_ne_zero_of_mul hR
  have hlam0 : lam ≠ 0 := ne_of_lt hlam
  have htrig : Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq (ω * t)]
  field_simp
  rw [hRmax_sq]
  field_simp
  linear_combination lam * htrig

private theorem timeOfRadius_zero_eq_arcsin {c lam x : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (hx : x ∈ Icc 0 (turningPoint c lam 0)) :
    timeOfRadius c lam 0 x = Real.sqrt (-3 / lam) * Real.arcsin (x / turningPoint c lam 0) := by
  set x₁ := turningPoint c lam 0 with hx₁_def
  have hx₁_pos : 0 < x₁ := turningPoint_pos hc.ne' hlam le_rfl
  have hx₁_eq : x₁ = Real.sqrt (-3 * c ^ 2 / lam) := turningPoint_zero hc.ne' hlam
  have hx₁_sq : x₁ ^ 2 = -3 * c ^ 2 / lam := by
    rw [hx₁_eq]
    exact Real.sq_sqrt (le_of_lt (div_pos_of_neg_of_neg
      (by nlinarith [sq_pos_of_ne_zero hc.ne']) hlam))
  have hratio : Real.sqrt (-3 / lam) / x₁ = 1 / c := by
    have hlam_pos : 0 < -3 / lam := div_pos_of_neg_of_neg (by norm_num) hlam
    rw [hx₁_eq]
    have hmul : -3 * c ^ 2 / lam = (-3 / lam) * c ^ 2 := by ring
    rw [hmul, Real.sqrt_mul hlam_pos.le, Real.sqrt_sq hc.le]
    have hsq_ne : Real.sqrt (-3 / lam) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hlam_pos)
    rw [div_mul_eq_div_div, div_self hsq_ne]
  set F : ℝ → ℝ := fun u ↦ Real.sqrt (-3 / lam) * Real.arcsin (u / x₁)
  have hF_deriv : ∀ u ∈ Ioo 0 x₁, HasDerivAt F (timeIntegrand c lam 0 u) u := by
    intro u hu
    have hu1 : u / x₁ < 1 := (div_lt_one hx₁_pos).2 hu.2
    have hu0 : 0 < u / x₁ := div_pos hu.1 hx₁_pos
    have hdiv : HasDerivAt (fun s : ℝ ↦ s / x₁) (1 / x₁) u := by
      simpa using (hasDerivAt_id u).div_const x₁
    have harc0 := (Real.hasDerivAt_arcsin (by linarith : u / x₁ ≠ -1)
      (by linarith : u / x₁ ≠ 1)).comp u hdiv
    have harc : HasDerivAt (fun s ↦ Real.arcsin (s / x₁))
        (1 / Real.sqrt (1 - (u / x₁) ^ 2) * (1 / x₁)) u := by
      simpa [Function.comp_def] using harc0
    have hF : HasDerivAt F
        (Real.sqrt (-3 / lam) * (1 / Real.sqrt (1 - (u / x₁) ^ 2) * (1 / x₁))) u :=
      harc.const_mul (Real.sqrt (-3 / lam))
    convert hF using 1
    unfold timeIntegrand radicand
    have hsub_eq : 1 - (u / x₁) ^ 2 = (0 + u + lam / (3 * c ^ 2) * u ^ 3) / u := by
      have hu_ne : u ≠ 0 := ne_of_gt hu.1
      have hlam0 : lam ≠ 0 := ne_of_lt hlam
      have hx₁_ne : x₁ ≠ 0 := ne_of_gt hx₁_pos
      rw [div_pow, hx₁_sq]
      field_simp
      ring
    rw [hsub_eq]
    have hinv_sqrt : Real.sqrt (u / (0 + u + lam / (3 * c ^ 2) * u ^ 3)) =
        1 / Real.sqrt ((0 + u + lam / (3 * c ^ 2) * u ^ 3) / u) := by
      rw [one_div, ← Real.sqrt_inv, inv_div]
    rw [hinv_sqrt]
    have : Real.sqrt (-3 / lam) * (1 / Real.sqrt ((0 + u + lam / (3 * c ^ 2) * u ^ 3) / u) *
        (1 / x₁)) = (Real.sqrt (-3 / lam) / x₁) *
        (1 / Real.sqrt ((0 + u + lam / (3 * c ^ 2) * u ^ 3) / u)) := by ring
    rw [this, hratio]
  have hg_deriv : ∀ u ∈ Ioo 0 x₁, HasDerivAt (fun s ↦ timeOfRadius c lam 0 s - F s) 0 u := by
    intro u hu
    have hsub : HasDerivAt (fun s ↦ timeOfRadius c lam 0 s - F s)
        (timeIntegrand c lam 0 u - timeIntegrand c lam 0 u) u :=
      (timeOfRadius_hasDerivAt hc hlam le_rfl hu).sub (hF_deriv u hu)
    rwa [sub_self] at hsub
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hg_deriv u hu).deriv)
  have hg_cont : ContinuousOn (fun s ↦ timeOfRadius c lam 0 s - F s) (Icc 0 x₁) :=
    (timeOfRadius_continuousOn hc hlam le_rfl).sub (by unfold F; fun_prop)
  have hC0 : C = 0 := by
    have hseq_mem : ∀ n : ℕ, x₁ / ((n : ℝ) + 2) ∈ Ioo 0 x₁ := fun n ↦
      ⟨div_pos hx₁_pos (by positivity),
       (div_lt_iff₀ (by positivity)).2 (by nlinarith)⟩
    have hseq_tendsto : Tendsto (fun n : ℕ ↦ x₁ / ((n : ℝ) + 2)) atTop (𝓝[Icc 0 x₁] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hseq_mem n))
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht1 : Tendsto (fun n : ℕ ↦ timeOfRadius c lam 0 (x₁ / ((n : ℝ) + 2)) -
        F (x₁ / ((n : ℝ) + 2))) atTop (𝓝 (timeOfRadius c lam 0 0 - F 0)) :=
      (hg_cont 0 (left_mem_Icc.2 hx₁_pos.le)).tendsto.comp hseq_tendsto
    have ht2 : Tendsto (fun n : ℕ ↦ timeOfRadius c lam 0 (x₁ / ((n : ℝ) + 2)) -
        F (x₁ / ((n : ℝ) + 2))) atTop (𝓝 C) :=
      tendsto_const_nhds.congr (fun n ↦ (hC _ (hseq_mem n)).symm)
    have hEq := tendsto_nhds_unique ht2 ht1
    have hT0 : timeOfRadius c lam 0 0 = 0 := by simp [timeOfRadius]
    have hF0 : F 0 = 0 := by simp [F]
    linarith
  have hEq_x₁ : timeOfRadius c lam 0 x₁ - F x₁ = 0 := by
    have hseq_mem : ∀ n : ℕ, x₁ - x₁ / ((n : ℝ) + 2) ∈ Ioo 0 x₁ := fun n ↦ by
      have hpos : 0 < x₁ / ((n : ℝ) + 2) := div_pos hx₁_pos (by positivity)
      have hlt : x₁ / ((n : ℝ) + 2) < x₁ := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
      exact ⟨by linarith, by linarith⟩
    have hseq_tendsto : Tendsto (fun n : ℕ ↦ x₁ - x₁ / ((n : ℝ) + 2)) atTop (𝓝[Icc 0 x₁] x₁) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hseq_mem n))
      have hdiv : Tendsto (fun n : ℕ ↦ x₁ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hdiv
    have ht1 : Tendsto (fun n : ℕ ↦ timeOfRadius c lam 0 (x₁ - x₁ / ((n : ℝ) + 2)) -
        F (x₁ - x₁ / ((n : ℝ) + 2))) atTop (𝓝 (timeOfRadius c lam 0 x₁ - F x₁)) :=
      (hg_cont x₁ (right_mem_Icc.2 hx₁_pos.le)).tendsto.comp hseq_tendsto
    have ht2 : Tendsto (fun n : ℕ ↦ timeOfRadius c lam 0 (x₁ - x₁ / ((n : ℝ) + 2)) -
        F (x₁ - x₁ / ((n : ℝ) + 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr (fun n ↦ by rw [hC _ (hseq_mem n), hC0])
    exact tendsto_nhds_unique ht1 ht2
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp [timeOfRadius]
  · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · linarith
    · have := hC x ⟨hx_pos, hx_lt⟩
      linarith

/-- For `A = 0` and `λ < 0`, the half-period evaluates in closed form to
`t_half = (π / 2) √(-3 / λ)`. -/
theorem halfPeriod_zero_eq {c lam : ℝ} (hc : 0 < c) (hlam : lam < 0) :
    halfPeriod c lam 0 = (π / 2) * Real.sqrt (-3 / lam) := by
  have hx₁ := turningPoint_pos hc.ne' hlam le_rfl
  unfold halfPeriod
  rw [timeOfRadius_zero_eq_arcsin hc hlam (right_mem_Icc.2 hx₁.le),
    div_self hx₁.ne', Real.arcsin_one]
  ring

/-- For `A = 0` and `λ < 0`, the full period evaluates in closed form to
`t_π = π √(-3 / λ)`. -/
theorem negLamPeriod_zero_eq {c lam : ℝ} (hc : 0 < c) (hlam : lam < 0) :
    negLamPeriod c lam 0 = π * Real.sqrt (-3 / lam) := by
  unfold negLamPeriod
  rw [halfPeriod_zero_eq hc hlam]
  ring

/-- On `[0, π √(-3/λ)]`, the general periodic world with `A = 0` coincides with the exact
trigonometric solution `R(t) = √(-3c²/λ) sin(√(-λ/3) t)`. -/
theorem negLamPeriodicWorld_zero_eq_sin {c lam t : ℝ} (hc : 0 < c) (hlam : lam < 0)
    (ht : t ∈ Icc 0 (π * Real.sqrt (-3 / lam))) :
    negLamPeriodicWorld c lam 0 t = emptyNegLamWorld c lam t := by
  have hT := halfPeriod_pos hc hlam le_rfl
  have hT_eq : halfPeriod c lam 0 = (π / 2) * Real.sqrt (-3 / lam) :=
    halfPeriod_zero_eq hc hlam
  have hx₁_pos := turningPoint_pos hc.ne' hlam le_rfl
  have hx₁_eq : turningPoint c lam 0 = Real.sqrt (-3 * c ^ 2 / lam) :=
    turningPoint_zero hc.ne' hlam
  have hω_prod : Real.sqrt (-3 / lam) * Real.sqrt (-lam / 3) = 1 := by
    rw [← Real.sqrt_mul (le_of_lt (div_pos_of_neg_of_neg (by norm_num) hlam))]
    have hlam0 : lam ≠ 0 := ne_of_lt hlam
    have h1 : -3 / lam * (-lam / 3) = 1 := by field_simp
    rw [h1, Real.sqrt_one]
  have hhalf : ∀ s ∈ Icc 0 (halfPeriod c lam 0),
      negLamHalfWorld c lam 0 s = emptyNegLamWorld c lam s := by
    intro s hs
    have harg0 : 0 ≤ Real.sqrt (-lam / 3) * s :=
      mul_nonneg (Real.sqrt_nonneg _) hs.1
    have harg1 : Real.sqrt (-lam / 3) * s ≤ π / 2 := by
      have hs' : s ≤ (π / 2) * Real.sqrt (-3 / lam) := hT_eq ▸ hs.2
      calc Real.sqrt (-lam / 3) * s
          ≤ Real.sqrt (-lam / 3) * ((π / 2) * Real.sqrt (-3 / lam)) :=
            mul_le_mul_of_nonneg_left hs' (Real.sqrt_nonneg _)
        _ = (π / 2) * (Real.sqrt (-3 / lam) * Real.sqrt (-lam / 3)) := by ring
        _ = π / 2 := by rw [hω_prod, mul_one]
    have hmem : emptyNegLamWorld c lam s ∈ Icc 0 (turningPoint c lam 0) := by
      unfold emptyNegLamWorld
      rw [hx₁_eq]
      have hsin0 : 0 ≤ Real.sin (Real.sqrt (-lam / 3) * s) :=
        Real.sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith [Real.pi_pos])
      have hsin1 : Real.sin (Real.sqrt (-lam / 3) * s) ≤ 1 := Real.sin_le_one _
      exact ⟨mul_nonneg (Real.sqrt_nonneg _) hsin0,
        mul_le_of_le_one_right (Real.sqrt_nonneg _) hsin1⟩
    have hT_eval : timeOfRadius c lam 0 (emptyNegLamWorld c lam s) = s := by
      rw [timeOfRadius_zero_eq_arcsin hc hlam hmem]
      unfold emptyNegLamWorld
      rw [hx₁_eq, mul_div_cancel_left₀ _ (hx₁_eq ▸ hx₁_pos.ne')]
      rw [Real.arcsin_sin (by linarith [Real.pi_pos]) harg1]
      calc Real.sqrt (-3 / lam) * (Real.sqrt (-lam / 3) * s)
          = (Real.sqrt (-3 / lam) * Real.sqrt (-lam / 3)) * s := by ring
        _ = s := by rw [hω_prod, one_mul]
    conv_lhs => rw [← hT_eval]
    exact negLamHalfWorld_timeOfRadius hc hlam le_rfl hmem
  rcases le_or_gt t (halfPeriod c lam 0) with hle | hgt
  · rw [negLamPeriodicWorld, periodicFold_eq_self hT ⟨ht.1, hle⟩]
    exact hhalf t ⟨ht.1, hle⟩
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hper : π * Real.sqrt (-3 / lam) = negLamPeriod c lam 0 :=
        (negLamPeriod_zero_eq hc hlam).symm
      rw [hper, negLamPeriodicWorld_period hc hlam le_rfl]
      unfold emptyNegLamWorld
      have harg : Real.sqrt (-lam / 3) * negLamPeriod c lam 0 = π := by
        rw [negLamPeriod_zero_eq hc hlam]
        calc Real.sqrt (-lam / 3) * (π * Real.sqrt (-3 / lam))
            = π * (Real.sqrt (-3 / lam) * Real.sqrt (-lam / 3)) := by ring
          _ = π := by rw [hω_prod, mul_one]
      rw [harg, Real.sin_pi, mul_zero]
    · have hlt' : t < 2 * halfPeriod c lam 0 := by linarith
      rw [negLamPeriodicWorld, periodicFold_eq_sub hT ⟨hgt.le, hlt'⟩]
      rw [hhalf (2 * halfPeriod c lam 0 - t) ⟨by linarith, by linarith⟩]
      unfold emptyNegLamWorld
      have harg : Real.sqrt (-lam / 3) * (2 * halfPeriod c lam 0 - t) =
          π - Real.sqrt (-lam / 3) * t := by
        rw [hT_eq]
        calc Real.sqrt (-lam / 3) * (2 * ((π / 2) * Real.sqrt (-3 / lam)) - t)
            = π * (Real.sqrt (-3 / lam) * Real.sqrt (-lam / 3)) -
                Real.sqrt (-lam / 3) * t := by ring
          _ = π - Real.sqrt (-lam / 3) * t := by rw [hω_prod, mul_one]
      rw [harg, Real.sin_pi_sub]

private theorem abs_sin_add_int_mul_pi (x : ℝ) (k : ℤ) :
    |Real.sin (x + (k : ℝ) * π)| = |Real.sin x| := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h : x + ((n : ℤ) + 1 : ℤ) * π = (x + (n : ℝ) * π) + π := by push_cast; ring
    rw [h, Real.sin_add_pi, abs_neg]
    exact ih
  | pred n ih =>
    have h : x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * π = (x + ((-(n : ℤ) : ℤ) : ℝ) * π) - π := by
      push_cast; ring
    rw [h, Real.sin_sub_pi, abs_neg]
    exact ih

/-- For all `t ∈ ℝ`, the `A = 0`, `λ < 0` periodic world equals
`R(t) = √(-3c²/λ) |sin(√(-λ/3) t)|` with period `π √(-3/λ)`. -/
theorem negLamPeriodicWorld_zero_eq_abs_sin {c lam : ℝ} (hc : 0 < c) (hlam : lam < 0) (t : ℝ) :
    negLamPeriodicWorld c lam 0 t = |emptyNegLamWorld c lam t| := by
  have hT := halfPeriod_pos hc hlam le_rfl
  have hP_eq : negLamPeriod c lam 0 = π * Real.sqrt (-3 / lam) := negLamPeriod_zero_eq hc hlam
  have hP_pos : 0 < negLamPeriod c lam 0 := negLamPeriod_pos hc hlam le_rfl
  have hω_prod : Real.sqrt (-3 / lam) * Real.sqrt (-lam / 3) = 1 := by
    rw [← Real.sqrt_mul (le_of_lt (div_pos_of_neg_of_neg (by norm_num) hlam))]
    have hlam0 : lam ≠ 0 := ne_of_lt hlam
    have h1 : -3 / lam * (-lam / 3) = 1 := by field_simp
    rw [h1, Real.sqrt_one]
  set k : ℤ := ⌊t / negLamPeriod c lam 0⌋
  set u : ℝ := t - (k : ℝ) * negLamPeriod c lam 0 with hu_def
  have hu0 : 0 ≤ u := by
    have hfl : (k : ℝ) ≤ t / negLamPeriod c lam 0 := Int.floor_le _
    rw [le_div_iff₀ hP_pos] at hfl
    linarith
  have hu1 : u ≤ π * Real.sqrt (-3 / lam) := by
    have hfl : t / negLamPeriod c lam 0 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [div_lt_iff₀ hP_pos] at hfl
    linarith
  have hL : negLamPeriodicWorld c lam 0 t = negLamPeriodicWorld c lam 0 u := by
    unfold negLamPeriodicWorld
    have ht : t = u + (k : ℝ) * (2 * halfPeriod c lam 0) := by
      rw [hu_def]; unfold negLamPeriod; ring
    conv_lhs => rw [ht]
    rw [periodicFold_add_int_mul hT]
  have hR : |emptyNegLamWorld c lam t| = |emptyNegLamWorld c lam u| := by
    unfold emptyNegLamWorld
    have harg : Real.sqrt (-lam / 3) * t = Real.sqrt (-lam / 3) * u + (k : ℝ) * π := by
      have ht : t = u + (k : ℝ) * (π * Real.sqrt (-3 / lam)) := by
        rw [hu_def, ← hP_eq]; ring
      rw [ht]
      calc Real.sqrt (-lam / 3) * (u + (k : ℝ) * (π * Real.sqrt (-3 / lam)))
          = Real.sqrt (-lam / 3) * u +
              (k : ℝ) * π * (Real.sqrt (-3 / lam) * Real.sqrt (-lam / 3)) := by ring
        _ = Real.sqrt (-lam / 3) * u + (k : ℝ) * π := by rw [hω_prod, mul_one]
    rw [harg, abs_mul, abs_mul, abs_sin_add_int_mul_pi]
  rw [hL, hR, negLamPeriodicWorld_zero_eq_sin hc hlam ⟨hu0, hu1⟩]
  symm
  apply abs_of_nonneg
  rw [← negLamPeriodicWorld_zero_eq_sin hc hlam ⟨hu0, hu1⟩]
  exact (negLamPeriodicWorld_bounds hc hlam le_rfl u).1

end SovietLean.Friedmann1924
