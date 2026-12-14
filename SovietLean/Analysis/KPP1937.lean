module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Kolmogorov, Petrovsky, Piskunov (1937), *Étude de l'équation de la diffusion avec croissance
de la quantité de matière et son application à un problème biologique*

Entry: `entries/analysis/1937-kolmogorov-petrovsky-piskunov/`.

**The question.** A density `u(x, t) ∈ [0, 1]` (the concentration of an advantageous gene, in
the paper's biological application) diffuses and grows according to

  `∂u/∂t = D ∂²u/∂x² + F(u)`,  `F(0) = F(1) = 0`,  `F'(0) = α > 0`,

with `F(u) > 0` on `(0, 1)` and `F(u) ≤ α u` on `[0, 1]`. Started from a step (`u = 1` on one
side, `0` on the other), the solution develops into a front that moves with an asymptotic speed.
The paper's answer is that this speed is `2√(αD)`, the smallest speed for which a travelling front
exists.

**What is formalized.** Both the linearized dispersion analysis and the full nonlinear phase-plane
characterization of travelling fronts (KPP 1937, §§2–3). Everything is proved; nothing uses `sorry`.

*Linearized analysis (ahead of the front):*
* `linear_exp_solves_iff`: an exponential profile `e^{-μ(x - ct)}`, `μ > 0`, solves the
  linearization `u_t = D u_xx + α u` iff `c = Dμ + α/μ`.
* `two_sqrt_le_speed`, `speed_at_optimum`, `minSpeed_isLeast`, `no_slow_exponential`: for
  `α, D > 0` the dispersion relation `c(μ) = Dμ + α/μ` has least value `2√(αD)` on `μ > 0`,
  attained at `μ = √(α/D)`.
* `travelling_wave_iff`: a travelling wave `u(x, t) = U(x - ct)` solves the nonlinear PDE iff
  `D U'' + c U' + F(U) = 0`.
* `exp_profile_iff`, `exists_real_rate_iff`, `sq_ge_iff_ge_two_sqrt`: the characteristic
  equation `Dμ² - cμ + α = 0` has a real root iff `c² ≥ 4αD` (equivalently `c ≥ 2√(αD)` for
  `c ≥ 0`).

*Nonlinear travelling fronts (phase-plane analysis, §§2–3):*
* `exists_monotone_front`: for `D, α > 0`, every speed `c ≥ 2√(αD)`, and any KPP reaction term
  `F` (`IsKPPNonlinearity F α`: `F(0) = F(1) = 0`, `F > 0` on `(0, 1)`, `F(u) ≤ α u` on `[0, 1]`,
  `F` Lipschitz on `[0, 1]`), there exists a strictly decreasing `C²` travelling front
  `U : ℝ → ℝ` (`IsTravellingFront D c F U`) with `U(0) = 1/2`, `0 < U(ξ) < 1`, `U'(ξ) < 0`,
  `U(-∞) = 1`, `U(+∞) = 0`, and `D U'' + c U' + F(U) = 0` on all of `ℝ`. The proof uses a
  clamped globally Lipschitz phase-plane ODE `(U', p') = (p, -(c/D)p - (1/D)F(U))`, Mathlib's
  Picard–Lindelöf (`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`, Yury Kudryashov
  and Winston Yin) and Grönwall (`dist_le_of_trajectories_ODE`, `ODE_solution_unique_univ`),
  forward invariance of the trapping triangle `T_λ = {(u, p) | 0 ≤ u ≤ 1, -λu ≤ p ≤ 0}` via
  explicit integrating factors, shooting from `(1 - 1/(n+3), 0)`, time-shifting to `U = 1/2`,
  and Bolzano–Weierstrass compactness on `[-λ/2, 0]`.
* `exists_monotone_front_of_contDiff`: specialization to classical `C¹` KPP nonlinearities with
  `F'(u) ≤ α` on `[0, 1]`.
* `travellingFront_solvesAt`: every travelling front `U` yields a global solution
  `u(x, t) = U(x - ct)` of the nonlinear PDE `u_t = D u_xx + F(u)`.
* `no_positive_front_of_subcritical`: for `c² < 4αD` (in particular `0 ≤ c < 2√(αD)`), if
  `F(0) = 0` and `F'(0⁺) = α > 0`, no positive twice-differentiable solution `U` of
  `D U'' + c U' + F(U) = 0` can satisfy `U(ξ) → 0` as `ξ → +∞` (proved by Sturm comparison on
  `e^{(c/(2D))ξ} U(ξ)`).
* `exists_monotone_front_iff`, `minFrontSpeed_isLeast`: for `c ≥ 0`, a nonlinear monotone
  travelling front of speed `c` exists iff `c ≥ 2√(αD)`, so `2√(αD)` is the exact minimal front
  speed of the nonlinear reaction-diffusion equation.

**How the formal statements match the source.** Partial derivatives are written as `deriv`
along coordinate lines: `∂u/∂t` at `(x, t)` is `deriv (fun s ↦ u x s) t`, and `∂²u/∂x²` is
`deriv (deriv (fun y ↦ u y t)) x`. We keep the paper's general constants `D` (diffusion) and
`α = F'(0)` rather than normalizing them to `1`. The PDE convergence theorem from step initial
data to the minimal-speed front (§5) remains open; see the entry's notes.
-/

@[expose] public section

open Real

namespace SovietLean.KPP1937

/-- The linearized equation `u_t = D u_xx + α u` holds for `u` at the point `(x, t)`. -/
def LinearizedAt (D α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  deriv (fun s ↦ u x s) t = D * deriv (deriv (fun y ↦ u y t)) x + α * u x t

/-- The nonlinear equation `u_t = D u_xx + F(u)` holds for `u` at the point `(x, t)`. -/
def SolvesAt (D : ℝ) (F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  deriv (fun s ↦ u x s) t = D * deriv (deriv (fun y ↦ u y t)) x + F (u x t)

/-- The exponential profile `e^{-μ(x - ct)}` moving to the right at speed `c`. -/
noncomputable def expWave (μ c : ℝ) (x t : ℝ) : ℝ := exp (-μ * (x - c * t))

/-- The dispersion relation: the speed of the exponential with decay rate `μ`. -/
noncomputable def speed (D α μ : ℝ) : ℝ := D * μ + α / μ

lemma expWave_deriv_t (μ c x t : ℝ) :
    deriv (fun s ↦ expWave μ c x s) t = μ * c * expWave μ c x t := by
  have h : HasDerivAt (fun s ↦ -μ * (x - c * s)) (μ * c) t := by
    have := ((hasDerivAt_id t).const_mul c).const_sub x |>.const_mul (-μ)
    simpa using this
  rw [show (fun s ↦ expWave μ c x s) = fun s ↦ exp (-μ * (x - c * s)) from rfl,
    h.exp.deriv, expWave]
  ring

lemma expWave_deriv_x (μ c t : ℝ) :
    deriv (fun y ↦ expWave μ c y t) = fun y ↦ -μ * expWave μ c y t := by
  funext y
  have h : HasDerivAt (fun y ↦ -μ * (y - c * t)) (-μ) y := by
    simpa using ((hasDerivAt_id y).sub_const (c * t)).const_mul (-μ)
  rw [show (fun y ↦ expWave μ c y t) = fun y ↦ exp (-μ * (y - c * t)) from rfl,
    h.exp.deriv, expWave]
  ring

lemma expWave_deriv_xx (μ c x t : ℝ) :
    deriv (deriv (fun y ↦ expWave μ c y t)) x = μ ^ 2 * expWave μ c x t := by
  rw [expWave_deriv_x, deriv_const_mul_field', expWave_deriv_x]
  ring

/-- **Linear analysis.** For `μ > 0`, the exponential `e^{-μ(x - ct)}` satisfies the
linearized equation `u_t = D u_xx + α u` at a point `(x, t)` iff `c = Dμ + α/μ`. -/
theorem linear_exp_solves_iff (D α : ℝ) {μ : ℝ} (hμ : 0 < μ) (c x t : ℝ) :
    LinearizedAt D α (expWave μ c) x t ↔ c = speed D α μ := by
  unfold LinearizedAt speed
  rw [expWave_deriv_t, expWave_deriv_xx]
  have hE : 0 < expWave μ c x t := exp_pos _
  constructor
  · intro h
    have h2 : μ * c = D * μ ^ 2 + α := by
      have := mul_right_cancel₀ hE.ne' (by linarith [h] : μ * c * expWave μ c x t =
        (D * μ ^ 2 + α) * expWave μ c x t)
      exact this
    have h3 : α / μ = c - D * μ := by
      rw [div_eq_iff hμ.ne']
      nlinarith [h2]
    linarith
  · intro h
    rw [h]
    field_simp

/-- **Lower bound on the speed.** For `α, D > 0` and every decay rate `μ > 0`,
`Dμ + α/μ ≥ 2√(αD)`. -/
theorem two_sqrt_le_speed {D α : ℝ} (hD : 0 < D) (hα : 0 < α) {μ : ℝ} (hμ : 0 < μ) :
    2 * √(α * D) ≤ speed D α μ := by
  unfold speed
  have hs : √(α * D) ^ 2 = α * D := sq_sqrt (by positivity)
  have hkey : 2 * √(α * D) * μ ≤ D * μ * μ + α := by
    have h0 : 0 ≤ (D * μ - √(α * D)) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ D * (D * μ * μ + α - 2 * √(α * D) * μ) := by nlinarith [h0, hs]
    nlinarith [(mul_nonneg_iff_of_pos_left hD).1 h1]
  rw [show D * μ + α / μ = (D * μ * μ + α) / μ by field_simp, le_div_iff₀ hμ]
  exact hkey

/-- **The bound is attained** at `μ = √(α/D)`: `c(√(α/D)) = 2√(αD)`. -/
theorem speed_at_optimum {D α : ℝ} (hD : 0 < D) (hα : 0 < α) :
    speed D α (√(α / D)) = 2 * √(α * D) := by
  unfold speed
  have h1 : D * √(α / D) = √(α * D) := by
    rw [show α * D = D ^ 2 * (α / D) by field_simp, sqrt_mul (by positivity),
      sqrt_sq hD.le]
  have h2 : α / √(α / D) = √(α * D) := by
    have hpos : 0 < √(α / D) := sqrt_pos.2 (by positivity)
    rw [div_eq_iff hpos.ne', ← sqrt_mul (by positivity),
      show α * D * (α / D) = α ^ 2 by field_simp, sqrt_sq hα.le]
  rw [h1, h2]
  ring

/-- **Minimal speed of the linearized problem.** Among exponentials `e^{-μ(x - ct)}` with
`μ > 0` solving `u_t = D u_xx + α u`, the least possible speed is `2√(αD)`. -/
theorem minSpeed_isLeast {D α : ℝ} (hD : 0 < D) (hα : 0 < α) :
    IsLeast {c : ℝ | ∃ μ > 0, ∀ x t, LinearizedAt D α (expWave μ c) x t} (2 * √(α * D)) := by
  constructor
  · refine ⟨√(α / D), sqrt_pos.2 (by positivity), fun x t ↦ ?_⟩
    rw [linear_exp_solves_iff D α (sqrt_pos.2 (by positivity)), speed_at_optimum hD hα]
  · rintro c ⟨μ, hμ, h⟩
    rw [(linear_exp_solves_iff D α hμ c 0 0).1 (h 0 0)]
    exact two_sqrt_le_speed hD hα hμ

/-- **No slow exponential fronts.** If `c < 2√(αD)`, no exponentially decaying profile
`e^{-μ(x - ct)}` (`μ > 0`) solves the linearized equation, even at a single point. -/
theorem no_slow_exponential {D α : ℝ} (hD : 0 < D) (hα : 0 < α) {c : ℝ}
    (hc : c < 2 * √(α * D)) {μ : ℝ} (hμ : 0 < μ) (x t : ℝ) :
    ¬ LinearizedAt D α (expWave μ c) x t := by
  intro h
  have := (linear_exp_solves_iff D α hμ c x t).1 h
  have := two_sqrt_le_speed hD hα hμ
  linarith

/-- **Travelling-wave reduction.** If `U` is differentiable and `u(x, t) = U(x - ct)`,
then `u_t = D u_xx + F(u)` holds at `(x, t)` iff `D U''(ξ) + c U'(ξ) + F(U(ξ)) = 0` at
`ξ = x - ct`. (Here `U'' = deriv (deriv U)`; the identity needs no hypothesis on `U'`, but it
is the classical second derivative only when `U'` is differentiable, as for a front.) -/
theorem travelling_wave_iff (D c : ℝ) (F U : ℝ → ℝ) (hU : Differentiable ℝ U)
    (x t : ℝ) :
    SolvesAt D F (fun y s ↦ U (y - c * s)) x t ↔
      D * deriv (deriv U) (x - c * t) + c * deriv U (x - c * t) + F (U (x - c * t)) = 0 := by
  unfold SolvesAt
  have ht : deriv (fun s ↦ U (x - c * s)) t = -c * deriv U (x - c * t) := by
    have hin : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_sub x
    rw [show (fun s ↦ U (x - c * s)) = U ∘ (fun s ↦ x - c * s) from rfl,
      ((hU (x - c * t)).hasDerivAt.comp t hin).deriv]
    ring
  have hx1 : deriv (fun y ↦ U (y - c * t)) = fun y ↦ deriv U (y - c * t) := by
    funext y
    exact deriv_comp_sub_const _ (c * t) _
  have hx2 : deriv (deriv (fun y ↦ U (y - c * t))) x = deriv (deriv U) (x - c * t) := by
    rw [hx1]
    exact deriv_comp_sub_const _ (c * t) _
  rw [ht, hx2]
  constructor <;> intro h <;> linarith

/-- **Exponential tails of a front.** Near `U = 0` the profile equation linearizes to
`D U'' + c U' + α U = 0`; the exponential `U(ξ) = e^{-μξ}` solves it (at any one `ξ`, hence
everywhere) iff `Dμ² - cμ + α = 0`. -/
theorem exp_profile_iff (D c α μ ξ : ℝ) :
    D * deriv (deriv fun z ↦ exp (-μ * z)) ξ + c * deriv (fun z ↦ exp (-μ * z)) ξ
        + α * exp (-μ * ξ) = 0 ↔ D * μ ^ 2 - c * μ + α = 0 := by
  have h1 : deriv (fun z ↦ exp (-μ * z)) = fun z ↦ -μ * exp (-μ * z) := by
    funext z
    have : HasDerivAt (fun z ↦ -μ * z) (-μ) z := by
      simpa using (hasDerivAt_id z).const_mul (-μ)
    rw [this.exp.deriv]
    ring
  have h2 : deriv (deriv fun z ↦ exp (-μ * z)) ξ = μ ^ 2 * exp (-μ * ξ) := by
    rw [h1, deriv_const_mul_field', h1]
    ring
  rw [h2, h1]
  have hE : 0 < exp (-μ * ξ) := exp_pos _
  constructor
  · intro h
    have : (D * μ ^ 2 - c * μ + α) * exp (-μ * ξ) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hE.ne'
  · intro h
    have : (D * μ ^ 2 - c * μ + α) * exp (-μ * ξ) = 0 := by rw [h, zero_mul]
    linarith

/-- **Real decay rates exist exactly above the critical speed.** For `D > 0`, the
characteristic equation `Dμ² - cμ + α = 0` has a real root `μ` iff `c² ≥ 4αD`. For `c > 0`
and `α > 0` this is `c ≥ 2√(αD)`, see `sq_ge_iff_ge_two_sqrt`. -/
theorem exists_real_rate_iff {D : ℝ} (hD : 0 < D) (c α : ℝ) :
    (∃ μ : ℝ, D * μ ^ 2 - c * μ + α = 0) ↔ 4 * α * D ≤ c ^ 2 := by
  constructor
  · rintro ⟨μ, hμ⟩
    nlinarith [sq_nonneg (2 * D * μ - c)]
  · intro h
    refine ⟨(c + √(c ^ 2 - 4 * α * D)) / (2 * D), ?_⟩
    set s := √(c ^ 2 - 4 * α * D)
    have hs : s ^ 2 = c ^ 2 - 4 * α * D := sq_sqrt (by linarith)
    have key : D * ((c + s) / (2 * D)) ^ 2 - c * ((c + s) / (2 * D)) + α
        = (s ^ 2 - (c ^ 2 - 4 * α * D)) / (4 * D) := by
      field_simp
      ring
    rw [key, hs, sub_self, zero_div]

/-- For `c ≥ 0` and `α, D ≥ 0`, the condition `c² ≥ 4αD` of `exists_real_rate_iff` is the
speed bound `c ≥ 2√(αD)`. -/
theorem sq_ge_iff_ge_two_sqrt {D α c : ℝ} (hD : 0 ≤ D) (hα : 0 ≤ α) (hc : 0 ≤ c) :
    4 * α * D ≤ c ^ 2 ↔ 2 * √(α * D) ≤ c := by
  have hs : √(α * D) ^ 2 = α * D := sq_sqrt (by positivity)
  have h0 : 0 ≤ √(α * D) := sqrt_nonneg _
  constructor
  · intro h
    nlinarith [sq_nonneg (c - 2 * √(α * D)), sq_nonneg (c + 2 * √(α * D))]
  · intro h
    nlinarith

/-! ## Nonlinear travelling fronts (KPP 1937, §§2–3) -/

/-- A KPP reaction term `F : ℝ → ℝ` with linear growth bound `α`:
`F(0) = F(1) = 0`, `F > 0` on `(0, 1)`, `F(u) ≤ α u` on `[0, 1]`,
and `F` is Lipschitz continuous on `[0, 1]`. -/
structure IsKPPNonlinearity (F : ℝ → ℝ) (α : ℝ) : Prop where
  map_zero : F 0 = 0
  map_one : F 1 = 0
  pos_on_Ioo : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < F u
  le_linear : ∀ u ∈ Set.Icc (0 : ℝ) 1, F u ≤ α * u
  lipschitzOn : ∃ K : NNReal, LipschitzOnWith K F (Set.Icc (0 : ℝ) 1)

/-- A strictly decreasing classical travelling front `U : ℝ → ℝ` connecting `1` at `-∞`
to `0` at `+∞` and solving the KPP profile ODE `D U'' + c U' + F(U) = 0` on all of `ℝ`. -/
structure IsTravellingFront (D c : ℝ) (F : ℝ → ℝ) (U : ℝ → ℝ) : Prop where
  differentiable : Differentiable ℝ U
  differentiable_deriv : Differentiable ℝ (deriv U)
  ode : ∀ ξ : ℝ, D * deriv (deriv U) ξ + c * deriv U ξ + F (U ξ) = 0
  mem_Ioo : ∀ ξ : ℝ, 0 < U ξ ∧ U ξ < 1
  strictAnti : StrictAnti U
  deriv_neg : ∀ ξ : ℝ, deriv U ξ < 0
  tendsto_atBot : Filter.Tendsto U Filter.atBot (nhds 1)
  tendsto_atTop : Filter.Tendsto U Filter.atTop (nhds 0)

/-- **Fronts solve the nonlinear reaction-diffusion PDE.** Any travelling front `U` of speed `c`
yields a global solution `u(x, t) = U(x - ct)` of `u_t = D u_xx + F(u)`. -/
theorem travellingFront_solvesAt {D c : ℝ} {F U : ℝ → ℝ}
    (hU : IsTravellingFront D c F U) (x t : ℝ) :
    SolvesAt D F (fun y s ↦ U (y - c * s)) x t :=
  (travelling_wave_iff D c F U hU.differentiable x t).2 (hU.ode (x - c * t))

section PhasePlane

open Filter Set Metric
open scoped Topology NNReal

private def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)

private def clampB (M p : ℝ) : ℝ := max (-M) (min M p)

private lemma clamp01_mem (u : ℝ) : clamp01 u ∈ Icc (0 : ℝ) 1 := by
  unfold clamp01
  constructor
  · exact le_max_left 0 _
  · exact max_le (by norm_num) (min_le_left 1 u)

private lemma clamp01_eq_self {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : clamp01 u = u := by
  unfold clamp01
  rw [min_eq_right hu.2, max_eq_right hu.1]

private lemma clampB_mem {M : ℝ} (hM : 0 ≤ M) (p : ℝ) : clampB M p ∈ Icc (-M) M := by
  unfold clampB
  constructor
  · exact le_max_left (-M) _
  · exact max_le (by linarith) (min_le_left M p)

private lemma abs_clampB_le {M : ℝ} (hM : 0 ≤ M) (p : ℝ) : |clampB M p| ≤ M :=
  abs_le.2 (clampB_mem hM p)

private lemma clampB_eq_self {M p : ℝ} (hp : p ∈ Icc (-M) M) : clampB M p = p := by
  unfold clampB
  rw [min_eq_right hp.2, max_eq_right hp.1]

private lemma abs_max_sub_max_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  rcases le_total a x with h1 | h1 <;> rcases le_total a y with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]
  · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_min_sub_min_le (a x y : ℝ) : |min a x - min a y| ≤ |x - y| := by
  rcases le_total a x with h1 | h1 <;> rcases le_total a y with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right h1, min_eq_right h2]

private lemma dist_clamp01_le (u v : ℝ) : dist (clamp01 u) (clamp01 v) ≤ dist u v := by
  rw [Real.dist_eq, Real.dist_eq]
  exact le_trans (abs_max_sub_max_le 0 _ _) (abs_min_sub_min_le 1 u v)

private lemma dist_clampB_le (M p q : ℝ) : dist (clampB M p) (clampB M q) ≤ dist p q := by
  rw [Real.dist_eq, Real.dist_eq]
  exact le_trans (abs_max_sub_max_le (-M) _ _) (abs_min_sub_min_le M p q)

private noncomputable def kppVF (D c M : ℝ) (F : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (clampB M x.2, -(c / D) * clampB M x.2 - (1 / D) * F (clamp01 x.1))

private lemma kppVF_lipschitz {D c α M : ℝ} (hD : 0 < D) (hc : 0 ≤ c)
    {F : ℝ → ℝ} (hF : IsKPPNonlinearity F α) :
    ∃ K : ℝ≥0, 0 < (K : ℝ) ∧ LipschitzWith K (kppVF D c M F) := by
  obtain ⟨KF, hKF⟩ := hF.lipschitzOn
  let K : ℝ≥0 := ⟨max 1 (c / D + (1 / D) * (KF : ℝ)), by positivity⟩
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Prod.dist_eq]
  have h1 : dist (clampB M x.2) (clampB M y.2) ≤ (K : ℝ) * dist x y := by
    calc dist (clampB M x.2) (clampB M y.2)
      _ ≤ dist x.2 y.2 := dist_clampB_le M x.2 y.2
      _ ≤ dist x y := le_max_right _ _
      _ = 1 * dist x y := (one_mul _).symm
      _ ≤ (K : ℝ) * dist x y := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  have h2 : dist (-(c / D) * clampB M x.2 - (1 / D) * F (clamp01 x.1))
      (-(c / D) * clampB M y.2 - (1 / D) * F (clamp01 y.1)) ≤ (K : ℝ) * dist x y := by
    have hFxy : dist (F (clamp01 x.1)) (F (clamp01 y.1)) ≤ (KF : ℝ) * dist x.1 y.1 := by
      calc dist (F (clamp01 x.1)) (F (clamp01 y.1))
        _ ≤ (KF : ℝ) * dist (clamp01 x.1) (clamp01 y.1) :=
          hKF.dist_le_mul _ (clamp01_mem x.1) _ (clamp01_mem y.1)
        _ ≤ (KF : ℝ) * dist x.1 y.1 :=
          mul_le_mul_of_nonneg_left (dist_clamp01_le x.1 y.1) KF.2
    rw [Real.dist_eq] at hFxy ⊢
    have hBxy : |clampB M x.2 - clampB M y.2| ≤ dist x.2 y.2 := by
      simpa [Real.dist_eq] using dist_clampB_le M x.2 y.2
    have hrew : -(c / D) * clampB M x.2 - (1 / D) * F (clamp01 x.1) -
        (-(c / D) * clampB M y.2 - (1 / D) * F (clamp01 y.1)) =
        -(c / D) * (clampB M x.2 - clampB M y.2) -
          (1 / D) * (F (clamp01 x.1) - F (clamp01 y.1)) := by
      ring
    rw [hrew]
    calc |-(c / D) * (clampB M x.2 - clampB M y.2) -
            (1 / D) * (F (clamp01 x.1) - F (clamp01 y.1))|
      _ ≤ |-(c / D) * (clampB M x.2 - clampB M y.2)| +
          |(1 / D) * (F (clamp01 x.1) - F (clamp01 y.1))| := abs_sub _ _
      _ = (c / D) * |clampB M x.2 - clampB M y.2| +
          (1 / D) * |F (clamp01 x.1) - F (clamp01 y.1)| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hc hD.le),
            abs_of_nonneg (div_nonneg zero_le_one hD.le)]
      _ ≤ (c / D) * dist x.2 y.2 + (1 / D) * ((KF : ℝ) * dist x.1 y.1) := by
          gcongr
      _ ≤ (c / D) * dist x y + (1 / D) * ((KF : ℝ) * dist x y) := by
          have hx1 : dist x.1 y.1 ≤ dist x y := le_max_left _ _
          have hx2 : dist x.2 y.2 ≤ dist x y := le_max_right _ _
          gcongr
      _ = (c / D + (1 / D) * (KF : ℝ)) * dist x y := by ring
      _ ≤ (K : ℝ) * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  exact max_le h1 h2

private lemma isKPPNonlinearity_nonneg {F : ℝ → ℝ} {α : ℝ} (hF : IsKPPNonlinearity F α)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ F u := by
  rcases eq_or_lt_of_le hu.1 with rfl | h0
  · rw [hF.map_zero]
  · rcases eq_or_lt_of_le hu.2 with rfl | h1
    · rw [hF.map_one]
    · exact (hF.pos_on_Ioo u ⟨h0, h1⟩).le

private lemma kppVF_norm_le {D c α M : ℝ} (hD : 0 < D) (hα : 0 < α) (hc : 0 ≤ c) (hM : 0 ≤ M)
    {F : ℝ → ℝ} (hF : IsKPPNonlinearity F α) :
    ∃ B : ℝ≥0, ∀ x : ℝ × ℝ, ‖kppVF D c M F x‖ ≤ B := by
  let B : ℝ≥0 := ⟨max M ((c / D) * M + α / D), by positivity⟩
  refine ⟨B, fun x ↦ ?_⟩
  rw [Prod.norm_def]
  dsimp [kppVF]
  refine max_le ?_ ?_
  · exact le_trans (by simpa [Real.norm_eq_abs] using abs_clampB_le hM x.2) (le_max_left _ _)
  · have hFu0 : 0 ≤ F (clamp01 x.1) := isKPPNonlinearity_nonneg hF (clamp01_mem x.1)
    have hFu1 : F (clamp01 x.1) ≤ α := by
      calc F (clamp01 x.1) ≤ α * clamp01 x.1 := hF.le_linear _ (clamp01_mem x.1)
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left (clamp01_mem x.1).2 hα.le
        _ = α := mul_one α
    have hB2 : |clampB M x.2| ≤ M := abs_clampB_le hM x.2
    calc |-(c / D) * clampB M x.2 - (1 / D) * F (clamp01 x.1)|
      _ ≤ |-(c / D) * clampB M x.2| + |(1 / D) * F (clamp01 x.1)| := abs_sub _ _
      _ = (c / D) * |clampB M x.2| + (1 / D) * F (clamp01 x.1) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hc hD.le),
            abs_of_nonneg (div_nonneg zero_le_one hD.le), abs_of_nonneg hFu0]
      _ ≤ (c / D) * M + (1 / D) * α := by gcongr
      _ = (c / D) * M + α / D := by ring
      _ ≤ (B : ℝ) := le_max_right _ _

private lemma hasDerivAt_fst_comp {φ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt φ v t) : HasDerivAt (fun s ↦ (φ s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_snd_comp {φ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt φ v t) : HasDerivAt (fun s ↦ (φ s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- Global existence of solutions for a globally Lipschitz and globally bounded autonomous ODE
on a Banach space, obtained by patching Picard–Lindelöf solutions on `[-n-1, n+1]`. -/
private lemma exists_global_ode_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} {K B : ℝ≥0}
    (hLip : LipschitzWith K V) (hB : ∀ x, ‖V x‖ ≤ B) (x₀ : E) :
    ∃ φ : ℝ → E, φ 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt φ (V (φ t)) t := by
  have hloc : ∀ n : ℕ, ∃ φ : ℝ → E, φ 0 = x₀ ∧
      ∀ t ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1),
        HasDerivWithinAt φ (V (φ t)) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) t := by
    intro n
    let T : ℝ := (n : ℝ) + 1
    have hT : 0 < T := by positivity
    let t₀ : Icc (-T) T := ⟨0, by linarith, by linarith⟩
    let a : ℝ≥0 := B * ⟨T, hT.le⟩
    have hpl : IsPicardLindelof (fun (_ : ℝ) ↦ V) t₀ x₀ a 0 B K :=
      { lipschitzOnWith := fun _ _ ↦ hLip.lipschitzOnWith
        continuousOn := fun _ _ ↦ continuousOn_const
        norm_le := fun _ _ x _ ↦ hB x
        mul_max_le := by
          change (B : ℝ) * max (T - 0) (0 - -T) ≤ (a : ℝ) - (0 : ℝ≥0)
          have ha : (a : ℝ) = (B : ℝ) * T := rfl
          rw [ha]
          simp [T] }
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose φn hφn0 hφn' using hloc
  have hagree : ∀ n m : ℕ, n ≤ m →
      EqOn (φn n) (φn m) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
    intro n m hnm
    have hsub : Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ⊆ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := by
      intro t ht
      have hnm' : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hnm
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub_oo : Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) ⊆ Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1) := by
      intro t ht
      have hnm' : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hnm
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ODE_solution_unique_of_mem_Icc (v := fun _ ↦ V) (s := fun _ ↦ univ) (K := K)
      (t₀ := 0) (fun _ _ ↦ hLip.lipschitzOnWith)
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by positivity⟩
      (HasDerivWithinAt.continuousOn (hφn' n))
      (fun t ht ↦ (hφn' n t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ ↦ trivial)
      ((HasDerivWithinAt.continuousOn (hφn' m)).mono hsub)
      (fun t ht ↦ (hφn' m t (Ioo_subset_Icc_self (hsub_oo ht))).hasDerivAt
        (Icc_mem_nhds (hsub_oo ht).1 (hsub_oo ht).2))
      (fun _ _ ↦ trivial)
      (by rw [hφn0 n, hφn0 m])
  let φ : ℝ → E := fun t ↦ φn (Nat.ceil |t|) t
  refine ⟨φ, ?_, ?_⟩
  · simp [φ, hφn0]
  · intro t
    let N : ℕ := Nat.ceil |t| + 1
    have hN : t ∈ Ioo (-(N : ℝ)) (N : ℝ) := by
      have hlt : |t| < (N : ℝ) := by
        have h1 : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
        have h2 : (N : ℝ) = (Nat.ceil |t| : ℝ) + 1 := by simp [N]
        linarith
      exact abs_lt.1 hlt
    have hev : φ =ᶠ[𝓝 t] φn N := by
      filter_upwards [Ioo_mem_nhds hN.1 hN.2] with s hs
      have hsc : Nat.ceil |s| ≤ N := by
        exact Nat.ceil_le.2 (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
      have hsmem : s ∈ Icc (-((Nat.ceil |s| : ℝ) + 1)) ((Nat.ceil |s| : ℝ) + 1) := by
        have h1 : |s| ≤ (Nat.ceil |s| : ℝ) := Nat.le_ceil |s|
        have h2 := abs_le.1 h1
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      exact hagree (Nat.ceil |s|) N hsc hsmem
    have hN_oo : t ∈ Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1) :=
      ⟨by linarith [hN.1], by linarith [hN.2]⟩
    have hdN : HasDerivAt (φn N) (V (φn N t)) t :=
      (hφn' N t (Ioo_subset_Icc_self hN_oo)).hasDerivAt (Icc_mem_nhds hN_oo.1 hN_oo.2)
    have hφt : φ t = φn N t := hev.eq_of_nhds
    rw [hφt]
    exact hdN.congr_of_eventuallyEq hev

/-- Two-sided Grönwall bound for global solutions of a globally Lipschitz autonomous ODE. -/
private lemma global_ode_dist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {K : ℝ≥0} (hLip : LipschitzWith K V)
    {φ ψ : ℝ → E}
    (hφ : ∀ t, HasDerivAt φ (V (φ t)) t)
    (hψ : ∀ t, HasDerivAt ψ (V (ψ t)) t)
    (t₀ t : ℝ) :
    dist (φ t) (ψ t) ≤ dist (φ t₀) (ψ t₀) * exp ((K : ℝ) * |t - t₀|) := by
  rcases le_or_gt t₀ t with hle | hlt
  · rw [abs_of_nonneg (sub_nonneg.2 hle)]
    exact dist_le_of_trajectories_ODE (v := fun _ ↦ V) (fun _ ↦ hLip)
      (fun s _ ↦ (hφ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hφ s).hasDerivWithinAt)
      (fun s _ ↦ (hψ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ s).hasDerivWithinAt)
      le_rfl t ⟨hle, le_rfl⟩
  · have hLip_neg : LipschitzWith K (fun x : E ↦ -(V x)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [dist_neg_neg] using hLip.dist_le_mul x y
    have hφ' : ∀ s, HasDerivAt (fun s ↦ φ (-s)) (-(V (φ (-s)))) s := fun s ↦ by
      have h := (hφ (-s)).scomp s (hasDerivAt_neg s)
      rw [neg_one_smul] at h
      exact h
    have hψ' : ∀ s, HasDerivAt (fun s ↦ ψ (-s)) (-(V (ψ (-s)))) s := fun s ↦ by
      have h := (hψ (-s)).scomp s (hasDerivAt_neg s)
      rw [neg_one_smul] at h
      exact h
    have h := dist_le_of_trajectories_ODE (v := fun _ x ↦ -(V x)) (fun _ ↦ hLip_neg)
      (f := fun s ↦ φ (-s)) (g := fun s ↦ ψ (-s)) (δ := dist (φ t₀) (ψ t₀))
      (fun s _ ↦ (hφ' s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hφ' s).hasDerivWithinAt)
      (fun s _ ↦ (hψ' s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ' s).hasDerivWithinAt)
      (by simp) (-t) ⟨neg_le_neg hlt.le, le_rfl⟩
    rw [abs_of_neg (sub_neg.2 hlt)]
    simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using h

private def kppTriangle (lam : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ -lam * x.1 ≤ x.2 ∧ x.2 ≤ 0}

private lemma isClosed_kppTriangle (lam : ℝ) : IsClosed (kppTriangle lam) := by
  have h1 : IsClosed {x : ℝ × ℝ | 0 ≤ x.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {x : ℝ × ℝ | x.1 ≤ 1} := isClosed_le continuous_fst continuous_const
  have h3 : IsClosed {x : ℝ × ℝ | -lam * x.1 ≤ x.2} :=
    isClosed_le (continuous_const.mul continuous_fst) continuous_snd
  have h4 : IsClosed {x : ℝ × ℝ | x.2 ≤ 0} := isClosed_le continuous_snd continuous_const
  convert (h1.inter h2).inter (h3.inter h4)
  ext x
  simp [kppTriangle, and_assoc]

private lemma kppTriangle_forward_invariant {D c α lam : ℝ}
    (hD : 0 < D) (hlam_pos : 0 < lam) (hlam : D * lam ^ 2 - c * lam + α = 0)
    {F : ℝ → ℝ} (hF : IsKPPNonlinearity F α)
    {φ : ℝ → ℝ × ℝ} (hφ : ∀ t, HasDerivAt φ (kppVF D c (lam + 1) F (φ t)) t)
    (h0_mem : φ 0 ∈ kppTriangle lam) (h0_pos : 0 < (φ 0).1) :
    ∀ t ≥ 0, φ t ∈ kppTriangle lam := by
  let M : ℝ := lam + 1
  have hM : 0 ≤ M := by linarith
  let u : ℝ → ℝ := fun t ↦ (φ t).1
  let p : ℝ → ℝ := fun t ↦ (φ t).2
  have hu' : ∀ t, HasDerivAt u (clampB M (p t)) t := fun t ↦
    hasDerivAt_fst_comp (hφ t)
  have hp' : ∀ t, HasDerivAt p (-(c / D) * clampB M (p t) - (1 / D) * F (clamp01 (u t))) t :=
    fun t ↦ hasDerivAt_snd_comp (hφ t)
  have hcont_u : Continuous u := continuous_iff_continuousAt.2 fun t ↦ (hu' t).continuousAt
  have hcont_p : Continuous p := continuous_iff_continuousAt.2 fun t ↦ (hp' t).continuousAt
  have hcont_φ : Continuous φ := hcont_u.prodMk hcont_p
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ φ t ∉ kppTriangle lam}
  have hS_ne : S.Nonempty := hnot
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1⟩
  let tstar : ℝ := sInf S
  have htstar_nonneg : 0 ≤ tstar := le_csInf hS_ne fun t ht ↦ ht.1
  have hmem_Ico : ∀ t ∈ Ico 0 tstar, φ t ∈ kppTriangle lam := by
    intro t ht
    by_contra hnt
    have hle : tstar ≤ t := csInf_le hS_bdd ⟨ht.1, hnt⟩
    linarith [ht.2]
  have hmem_tstar : φ tstar ∈ kppTriangle lam := by
    rcases eq_or_lt_of_le htstar_nonneg with h0 | hpos
    · simpa [← h0] using h0_mem
    · have hcl : tstar ∈ closure (Ico 0 tstar) := by
        rw [closure_Ico hpos.ne]
        exact right_mem_Icc.2 htstar_nonneg
      have : (𝓝[Ico 0 tstar] tstar).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      exact (isClosed_kppTriangle lam).mem_of_tendsto
        (hcont_φ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hmem_Ico s hs)
  have hmem_Icc : ∀ t ∈ Icc 0 tstar, φ t ∈ kppTriangle lam := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hmem_tstar
    · exact hmem_Ico t ⟨ht.1, hlt⟩
  -- Step 1: u(tstar) > 0 via integrating factor exp(lam * t) * u(t) on [0, tstar]
  have hu_tstar_pos : 0 < u tstar := by
    let g : ℝ → ℝ := fun t ↦ exp (lam * t) * u t
    have hg_deriv : ∀ t ∈ Icc 0 tstar, HasDerivAt g (exp (lam * t) * (p t + lam * u t)) t := by
      intro t ht
      have hmt := hmem_Icc t ht
      have hp_clamp : clampB M (p t) = p t :=
        clampB_eq_self ⟨by nlinarith [hmt.2.1, hmt.2.2.1], by linarith [hmt.2.2.2]⟩
      have hexp : HasDerivAt (fun s ↦ exp (lam * s)) (lam * exp (lam * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam).exp
      have hprod := hexp.mul (hu' t)
      rw [hp_clamp] at hprod
      convert hprod using 1
      ring
    have hg_mono : MonotoneOn g (Icc 0 tstar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 tstar) ?_ ?_ ?_
      · exact Continuous.continuousOn (by fun_prop)
      · intro t ht
        exact (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hmt := hmem_Icc t (interior_subset ht)
        rw [(hg_deriv t (interior_subset ht)).deriv]
        have h1 : 0 ≤ p t + lam * u t := by linarith [hmt.2.2.1]
        exact mul_nonneg (exp_pos _).le h1
    have hle : g 0 ≤ g tstar :=
      hg_mono (left_mem_Icc.2 htstar_nonneg) (right_mem_Icc.2 htstar_nonneg) htstar_nonneg
    have hg0 : 0 < g 0 := by simpa [g, u] using h0_pos
    have hgt : 0 < exp (lam * tstar) * u tstar := lt_of_lt_of_le hg0 hle
    exact (mul_pos_iff_of_pos_left (exp_pos _)).1 hgt
  -- Step 2: -M < p(tstar) < M
  have hp_tstar_Ioo : p tstar ∈ Ioo (-M) M := by
    have h1 : -lam ≤ p tstar := by nlinarith [hmem_tstar.2.1, hmem_tstar.2.2.1]
    exact ⟨by linarith [h1], by linarith [hmem_tstar.2.2.2]⟩
  -- Step 3: Choose δ > 0 so u > 0 and p ∈ (-M, M) on [tstar, tstar + δ]
  have hnhds : ∀ᶠ t in 𝓝 tstar, 0 < u t ∧ p t ∈ Ioo (-M) M :=
    (hcont_u.continuousAt.eventually (Ioi_mem_nhds hu_tstar_pos)).and
      (hcont_p.continuousAt.eventually (Ioo_mem_nhds hp_tstar_Ioo.1 hp_tstar_Ioo.2))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hnhds
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hu_pos_ext : ∀ t ∈ Icc 0 (tstar + δ'), 0 < u t := by
    intro t ht
    rcases le_or_gt t tstar with hle | hgt
    · let g : ℝ → ℝ := fun s ↦ exp (lam * s) * u s
      have hg_deriv : ∀ s ∈ Icc 0 t, HasDerivAt g (exp (lam * s) * (p s + lam * u s)) s := by
        intro s hs
        have hms := hmem_Icc s ⟨hs.1, le_trans hs.2 hle⟩
        have hp_clamp : clampB M (p s) = p s :=
          clampB_eq_self ⟨by nlinarith [hms.2.1, hms.2.2.1], by linarith [hms.2.2.2]⟩
        have hexp : HasDerivAt (fun r ↦ exp (lam * r)) (lam * exp (lam * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul lam).exp
        have hprod := hexp.mul (hu' s)
        rw [hp_clamp] at hprod
        convert hprod using 1
        ring
      have hg_mono : MonotoneOn g (Icc 0 t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (Continuous.continuousOn (by fun_prop))
          (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
        intro s hs
        have hms := hmem_Icc s ⟨(interior_subset hs).1, le_trans (interior_subset hs).2 hle⟩
        rw [(hg_deriv s (interior_subset hs)).deriv]
        exact mul_nonneg (exp_pos _).le (by linarith [hms.2.2.1])
      have h0t := hg_mono (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1) ht.1
      have hgt0 : 0 < exp (lam * t) * u t := lt_of_lt_of_le (by simpa [g, u] using h0_pos) h0t
      exact (mul_pos_iff_of_pos_left (exp_pos _)).1 hgt0
    · have hdist : dist t tstar < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt)]
        dsimp [δ'] at ht
        linarith [ht.2]
      exact (hδ hdist).1
  have hp_clamp_ext : ∀ t ∈ Icc 0 (tstar + δ'), clampB M (p t) = p t := by
    intro t ht
    rcases le_or_gt t tstar with hle | hgt
    · have hmt := hmem_Icc t ⟨ht.1, hle⟩
      exact clampB_eq_self ⟨by nlinarith [hmt.2.1, hmt.2.2.1], by linarith [hmt.2.2.2]⟩
    · have hdist : dist t tstar < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt)]
        dsimp [δ'] at ht
        linarith [ht.2]
      exact clampB_eq_self (Ioo_subset_Icc_self (hδ hdist).2)
  -- Step 4: p ≤ 0 on [0, tstar + δ'] via integrating factor exp((c/D) * t) * p(t)
  have hp_nonpos_ext : ∀ t ∈ Icc 0 (tstar + δ'), p t ≤ 0 := by
    let g1 : ℝ → ℝ := fun t ↦ exp ((c / D) * t) * p t
    have hg1_deriv : ∀ t ∈ Icc 0 (tstar + δ'),
        HasDerivAt g1 (exp ((c / D) * t) * (-(1 / D) * F (clamp01 (u t)))) t := by
      intro t ht
      have hexp : HasDerivAt (fun s ↦ exp ((c / D) * s)) ((c / D) * exp ((c / D) * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (c / D)).exp
      have hprod := hexp.mul (hp' t)
      rw [hp_clamp_ext t ht] at hprod
      convert hprod using 1
      ring
    have hg1_anti : AntitoneOn g1 (Icc 0 (tstar + δ')) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (tstar + δ'))
        (Continuous.continuousOn (by fun_prop))
        (fun t ht ↦ (hg1_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hg1_deriv t (interior_subset ht)).deriv]
      have hFnn : 0 ≤ F (clamp01 (u t)) := isKPPNonlinearity_nonneg hF (clamp01_mem (u t))
      have hneg : -(1 / D) * F (clamp01 (u t)) ≤ 0 := by
        have : 0 ≤ (1 / D) * F (clamp01 (u t)) := mul_nonneg (div_nonneg zero_le_one hD.le) hFnn
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hneg
    intro t ht
    have hle := hg1_anti (left_mem_Icc.2 (by linarith)) ht ht.1
    have h0 : g1 0 ≤ 0 := by simpa [g1, p] using h0_mem.2.2.2
    have hgt : exp ((c / D) * t) * p t ≤ 0 := le_trans hle h0
    exact (mul_nonpos_iff.1 hgt).elim (fun h ↦ h.2) (fun h ↦ by linarith [exp_pos ((c / D) * t)])
  -- Step 5: u ≤ 1 on [0, tstar + δ'] because u' = p ≤ 0
  have hu_le_one_ext : ∀ t ∈ Icc 0 (tstar + δ'), u t ≤ 1 := by
    have hu_anti : AntitoneOn u (Icc 0 (tstar + δ')) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (tstar + δ'))
        hcont_u.continuousOn
        (fun t _ ↦ (hu' t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hu' t).deriv, hp_clamp_ext t (interior_subset ht)]
      exact hp_nonpos_ext t (interior_subset ht)
    intro t ht
    exact le_trans (hu_anti (left_mem_Icc.2 (by linarith)) ht ht.1) h0_mem.2.1
  -- Step 6: -lam * u ≤ p on [0, tstar + δ'] via exp((c/D - lam) * t) * (p + lam * u)
  have hw_nonneg_ext : ∀ t ∈ Icc 0 (tstar + δ'), -lam * u t ≤ p t := by
    let g2 : ℝ → ℝ := fun t ↦ exp ((c / D - lam) * t) * (p t + lam * u t)
    have hg2_deriv : ∀ t ∈ Icc 0 (tstar + δ'),
        HasDerivAt g2 (exp ((c / D - lam) * t) * ((α * u t - F (u t)) / D)) t := by
      intro t ht
      have hu_mem : u t ∈ Icc (0 : ℝ) 1 := ⟨(hu_pos_ext t ht).le, hu_le_one_ext t ht⟩
      have hexp : HasDerivAt (fun s ↦ exp ((c / D - lam) * s))
          ((c / D - lam) * exp ((c / D - lam) * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (c / D - lam)).exp
      have hw' : HasDerivAt (fun s ↦ p s + lam * u s)
          (-(c / D) * p t - (1 / D) * F (u t) + lam * p t) t := by
        have h1 := (hp' t).add ((hu' t).const_mul lam)
        rw [hp_clamp_ext t ht, clamp01_eq_self hu_mem] at h1
        exact h1
      have hprod := hexp.mul hw'
      convert hprod using 1
      have hα_eq : c * lam - D * lam ^ 2 = α := by linarith
      field_simp [hD.ne']
      rw [← hα_eq]
      ring
    have hg2_mono : MonotoneOn g2 (Icc 0 (tstar + δ')) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (tstar + δ'))
        (Continuous.continuousOn (by fun_prop))
        (fun t ht ↦ (hg2_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hg2_deriv t (interior_subset ht)).deriv]
      have hu_mem : u t ∈ Icc (0 : ℝ) 1 :=
        ⟨(hu_pos_ext t (interior_subset ht)).le, hu_le_one_ext t (interior_subset ht)⟩
      have hsub : 0 ≤ α * u t - F (u t) := sub_nonneg.2 (hF.le_linear (u t) hu_mem)
      exact mul_nonneg (exp_pos _).le (div_nonneg hsub hD.le)
    intro t ht
    have hle := hg2_mono (left_mem_Icc.2 (by linarith)) ht ht.1
    have h0 : 0 ≤ g2 0 := by
      simp only [g2, mul_zero, exp_zero, one_mul, p, u]
      linarith [h0_mem.2.2.1]
    have hgt : 0 ≤ exp ((c / D - lam) * t) * (p t + lam * u t) := le_trans h0 hle
    have hw : 0 ≤ p t + lam * u t :=
      (mul_nonneg_iff_of_pos_left (exp_pos _)).1 hgt
    linarith
  -- Step 7: φ t ∈ kppTriangle lam for all t ∈ [0, tstar + δ'], contradicting tstar = sInf S
  have hmem_ext : ∀ t ∈ Icc 0 (tstar + δ'), φ t ∈ kppTriangle lam := fun t ht ↦
    ⟨(hu_pos_ext t ht).le, hu_le_one_ext t ht, hw_nonneg_ext t ht, hp_nonpos_ext t ht⟩
  have hlb : tstar + δ' ≤ tstar := by
    refine le_csInf hS_ne fun s hs ↦ ?_
    by_contra hlt
    push Not at hlt
    exact hs.2 (hmem_ext s ⟨hs.1, hlt.le⟩)
  linarith

private lemma kppTriangle_tendsto_zero {D c α lam : ℝ}
    (hD : 0 < D) (hc : 0 ≤ c) (hlam_pos : 0 < lam)
    {F : ℝ → ℝ} (hF : IsKPPNonlinearity F α)
    {φ : ℝ → ℝ × ℝ} (hφ : ∀ t, HasDerivAt φ (kppVF D c (lam + 1) F (φ t)) t)
    (hmem : ∀ t ≥ 0, φ t ∈ kppTriangle lam) (h0_lt : (φ 0).1 < 1) :
    Tendsto (fun t ↦ (φ t).1) atTop (𝓝 0) := by
  let M : ℝ := lam + 1
  let u : ℝ → ℝ := fun t ↦ (φ t).1
  let p : ℝ → ℝ := fun t ↦ (φ t).2
  have hu' : ∀ t, HasDerivAt u (clampB M (p t)) t := fun t ↦
    hasDerivAt_fst_comp (hφ t)
  have hp' : ∀ t, HasDerivAt p (-(c / D) * clampB M (p t) - (1 / D) * F (clamp01 (u t))) t :=
    fun t ↦ hasDerivAt_snd_comp (hφ t)
  have hclamp_p : ∀ t ≥ 0, clampB M (p t) = p t := fun t ht ↦ by
    have hmt := hmem t ht
    exact clampB_eq_self ⟨by nlinarith [hmt.2.1, hmt.2.2.1], by linarith [hmt.2.2.2]⟩
  have hclamp_u : ∀ t ≥ 0, clamp01 (u t) = u t := fun t ht ↦
    clamp01_eq_self ⟨(hmem t ht).1, (hmem t ht).2.1⟩
  have hu_anti : AntitoneOn u (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (Continuous.continuousOn (continuous_iff_continuousAt.2 fun t ↦ (hu' t).continuousAt))
      (fun t _ ↦ (hu' t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(hu' t).deriv, hclamp_p t ht0]
    exact (hmem t ht0).2.2.2
  let L : ℝ := ⨅ s : Ici (0 : ℝ), u s
  have hbdd : BddBelow (range fun s : Ici (0 : ℝ) ↦ u s) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact (hmem s.1 s.2).1⟩
  have hu_tendsto_L : Tendsto u atTop (𝓝 L) := by
    have hsub : Tendsto (fun s : Ici (0 : ℝ) ↦ u s) atTop (𝓝 L) :=
      tendsto_atTop_ciInf (fun s₁ s₂ hle ↦ hu_anti s₁.2 s₂.2 hle) hbdd
    rw [Metric.tendsto_atTop] at hsub ⊢
    intro ε hε
    obtain ⟨⟨N, hN⟩, hsubN⟩ := hsub ε hε
    refine ⟨N, fun t ht ↦ hsubN ⟨t, le_trans hN ht⟩ ht⟩
  have hL_nonneg : 0 ≤ L := le_ciInf fun s ↦ (hmem s.1 s.2).1
  have hL_le : L ≤ u 0 := ciInf_le hbdd ⟨0, le_rfl⟩
  suffices hL0 : L = 0 by rwa [hL0] at hu_tendsto_L
  by_contra hLne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hLne)
  have hL_lt : L < 1 := lt_of_le_of_lt hL_le h0_lt
  have hFL_pos : 0 < F L := hF.pos_on_Ioo L ⟨hL_pos, hL_lt⟩
  obtain ⟨KF, hKF⟩ := hF.lipschitzOn
  have hF_tendsto : Tendsto (fun t ↦ F (u t)) atTop (𝓝 (F L)) := by
    have hca : ContinuousWithinAt F (Icc 0 1) L := hKF.continuousOn L ⟨hL_pos.le, hL_lt.le⟩
    refine hca.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto_L ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ⟨(hmem t ht).1, (hmem t ht).2.1⟩
  have hev : ∀ᶠ t in atTop, F L / 2 ≤ F (u t) :=
    hF_tendsto.eventually (Ici_mem_nhds (half_lt_self hFL_pos))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  let T : ℝ := max 0 T₀
  have hT_nonneg : 0 ≤ T := le_max_left 0 T₀
  let g : ℝ → ℝ := fun t ↦ D * p t + c * u t + (F L / 2) * t
  have hg_deriv : ∀ t ≥ T, HasDerivAt g (F L / 2 - F (u t)) t := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hT_nonneg ht
    have h1 : HasDerivAt (fun s ↦ D * p s + c * u s + (F L / 2) * s)
        (D * (-(c / D) * clampB M (p t) - (1 / D) * F (clamp01 (u t))) +
          c * clampB M (p t) + (F L / 2) * 1) t :=
      (((hp' t).const_mul D).add ((hu' t).const_mul c)).add
        ((hasDerivAt_id t).const_mul (F L / 2))
    rw [hclamp_p t ht0, hclamp_u t ht0] at h1
    have hval : D * (-(c / D) * p t - (1 / D) * F (u t)) + c * p t + (F L / 2) * 1 =
        F L / 2 - F (u t) := by
      field_simp [hD.ne']
      ring
    rwa [hval] at h1
  have hg_anti : AntitoneOn g (Ici T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici T)
      (Continuous.continuousOn (by
        have hcu : Continuous u := continuous_iff_continuousAt.2 fun t ↦ (hu' t).continuousAt
        have hcp : Continuous p := continuous_iff_continuousAt.2 fun t ↦ (hp' t).continuousAt
        fun_prop))
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htT : T ≤ t := interior_subset ht
    rw [(hg_deriv t htT).deriv]
    linarith [hT₀ t (le_trans (le_max_right 0 T₀) htT)]
  let t1 : ℝ := T + (D * p T + c * u T + D * lam + 1) / (F L / 2) + 1
  have ht1_ge : T ≤ t1 := by
    have hmT := hmem T hT_nonneg
    have hpT : -lam ≤ p T := by nlinarith [hmT.2.1, hmT.2.2.1]
    have h1 : 0 ≤ D * p T + c * u T + D * lam := by
      have hcu : 0 ≤ c * u T := mul_nonneg hc hmT.1
      nlinarith
    have h2 : 0 < (D * p T + c * u T + D * lam + 1) / (F L / 2) := by positivity
    dsimp [t1]
    linarith
  have hgle : g t1 ≤ g T := hg_anti self_mem_Ici ht1_ge ht1_ge
  have hmt1 := hmem t1 (le_trans hT_nonneg ht1_ge)
  have hpt1 : -lam ≤ p t1 := by nlinarith [hmt1.2.1, hmt1.2.2.1]
  have hFL2 : F L / 2 ≠ 0 := (half_pos hFL_pos).ne'
  have hdiff : (F L / 2) * (t1 - T) = D * p T + c * u T + D * lam + 1 + F L / 2 := by
    dsimp [t1]
    field_simp [hFL2]
    ring
  have hcu1 : 0 ≤ c * u t1 := mul_nonneg hc hmt1.1
  dsimp [g] at hgle
  nlinarith [hdiff, hpt1, hcu1, hFL_pos]

private lemma kppTriangle_tendsto_one {D c α lam : ℝ}
    (hD : 0 < D) (hc : 0 ≤ c) (hlam_pos : 0 < lam)
    {F : ℝ → ℝ} (hF : IsKPPNonlinearity F α)
    {φ : ℝ → ℝ × ℝ} (hφ : ∀ t, HasDerivAt φ (kppVF D c (lam + 1) F (φ t)) t)
    (hmem : ∀ t : ℝ, φ t ∈ kppTriangle lam) (h0_pos : 0 < (φ 0).1) :
    Tendsto (fun t ↦ (φ t).1) atBot (𝓝 1) := by
  let M : ℝ := lam + 1
  let u : ℝ → ℝ := fun t ↦ (φ t).1
  let p : ℝ → ℝ := fun t ↦ (φ t).2
  have hu' : ∀ t, HasDerivAt u (clampB M (p t)) t := fun t ↦
    hasDerivAt_fst_comp (hφ t)
  have hp' : ∀ t, HasDerivAt p (-(c / D) * clampB M (p t) - (1 / D) * F (clamp01 (u t))) t :=
    fun t ↦ hasDerivAt_snd_comp (hφ t)
  have hclamp_p : ∀ t : ℝ, clampB M (p t) = p t := fun t ↦ by
    have hmt := hmem t
    exact clampB_eq_self ⟨by nlinarith [hmt.2.1, hmt.2.2.1], by linarith [hmt.2.2.2]⟩
  have hclamp_u : ∀ t : ℝ, clamp01 (u t) = u t := fun t ↦
    clamp01_eq_self ⟨(hmem t).1, (hmem t).2.1⟩
  have hu_anti : Antitone u := by
    refine antitone_of_deriv_nonpos (fun t ↦ (hu' t).differentiableAt) ?_
    intro t
    rw [(hu' t).deriv, hclamp_p t]
    exact (hmem t).2.2.2
  let L : ℝ := ⨆ s : ℝ, u (-s)
  have hbdd : BddAbove (range fun s : ℝ ↦ u (-s)) :=
    ⟨1, by rintro _ ⟨s, rfl⟩; exact (hmem (-s)).2.1⟩
  have hmono_neg : Monotone (fun s : ℝ ↦ u (-s)) := fun s₁ s₂ hle ↦ hu_anti (neg_le_neg hle)
  have hu_tendsto_L : Tendsto u atBot (𝓝 L) := by
    have h1 : Tendsto (fun s : ℝ ↦ u (-s)) atTop (𝓝 L) := tendsto_atTop_ciSup hmono_neg hbdd
    have h2 : Tendsto (fun t : ℝ ↦ u (-(-t))) atBot (𝓝 L) := h1.comp tendsto_neg_atBot_atTop
    simpa only [neg_neg] using h2
  have hL_le_one : L ≤ 1 := ciSup_le fun s ↦ (hmem (-s)).2.1
  have hL_ge : u 0 ≤ L := by
    have := le_ciSup hbdd (0 : ℝ)
    simpa using this
  suffices hL1 : L = 1 by rwa [hL1] at hu_tendsto_L
  by_contra hLne
  have hL_lt : L < 1 := lt_of_le_of_ne hL_le_one hLne
  have hL_pos : 0 < L := lt_of_lt_of_le h0_pos hL_ge
  have hFL_pos : 0 < F L := hF.pos_on_Ioo L ⟨hL_pos, hL_lt⟩
  obtain ⟨KF, hKF⟩ := hF.lipschitzOn
  have hF_tendsto : Tendsto (fun t ↦ F (u t)) atBot (𝓝 (F L)) := by
    have hca : ContinuousWithinAt F (Icc 0 1) L := hKF.continuousOn L ⟨hL_pos.le, hL_lt.le⟩
    refine hca.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto_L ?_)
    exact Eventually.of_forall fun t ↦ ⟨(hmem t).1, (hmem t).2.1⟩
  have hev : ∀ᶠ t in atBot, F L / 2 ≤ F (u t) :=
    hF_tendsto.eventually (Ici_mem_nhds (half_lt_self hFL_pos))
  obtain ⟨T, hT⟩ := eventually_atBot.1 hev
  let g : ℝ → ℝ := fun t ↦ D * p t + c * u t + (F L / 2) * t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (F L / 2 - F (u t)) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ D * p s + c * u s + (F L / 2) * s)
        (D * (-(c / D) * clampB M (p t) - (1 / D) * F (clamp01 (u t))) +
          c * clampB M (p t) + (F L / 2) * 1) t :=
      (((hp' t).const_mul D).add ((hu' t).const_mul c)).add
        ((hasDerivAt_id t).const_mul (F L / 2))
    rw [hclamp_p t, hclamp_u t] at h1
    have hval : D * (-(c / D) * p t - (1 / D) * F (u t)) + c * p t + (F L / 2) * 1 =
        F L / 2 - F (u t) := by
      field_simp [hD.ne']
      ring
    rwa [hval] at h1
  have hg_anti : AntitoneOn g (Iic T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic T)
      (Continuous.continuousOn (by
        have hcu : Continuous u := continuous_iff_continuousAt.2 fun t ↦ (hu' t).continuousAt
        have hcp : Continuous p := continuous_iff_continuousAt.2 fun t ↦ (hp' t).continuousAt
        fun_prop))
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htT : t ∈ Iic T := interior_subset ht
    rw [(hg_deriv t).deriv]
    linarith [hT t htT]
  let t1 : ℝ := T - (c - (D * p T + c * u T) + 1) / (F L / 2) - 1
  have ht1_le : t1 ≤ T := by
    have hmT := hmem T
    have h1 : 0 ≤ c - (D * p T + c * u T) := by
      have hcu : c * u T ≤ c := by nlinarith [hmT.2.1, hc]
      have hDp : D * p T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD.le hmT.2.2.2
      linarith
    have h2 : 0 < (c - (D * p T + c * u T) + 1) / (F L / 2) := by positivity
    dsimp [t1]
    linarith
  have hgle : g T ≤ g t1 := hg_anti ht1_le self_mem_Iic ht1_le
  have hmt1 := hmem t1
  have hFL2 : F L / 2 ≠ 0 := (half_pos hFL_pos).ne'
  have hdiff : (F L / 2) * (T - t1) = c - (D * p T + c * u T) + 1 + F L / 2 := by
    dsimp [t1]
    field_simp [hFL2]
    ring
  have hcu1 : c * u t1 ≤ c := by nlinarith [hmt1.2.1, hc]
  have hDp1 : D * p t1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD.le hmt1.2.2.2
  dsimp [g] at hgle
  linarith [hdiff, hcu1, hDp1, hFL_pos]

/-- **Existence of a monotone travelling front (KPP 1937, §§2–3).**
For `D, α > 0`, every speed `c ≥ 2√(αD)`, and any KPP nonlinearity `F`, there exists a strictly
decreasing `C²` travelling front `U : ℝ → ℝ` with `U(0) = 1/2`, `0 < U < 1`, `U' < 0`,
`U(-∞) = 1`, `U(+∞) = 0`, and `D U'' + c U' + F(U) = 0` on all of `ℝ`. -/
theorem exists_monotone_front {D α c : ℝ} (hD : 0 < D) (hα : 0 < α)
    (hc : 2 * √(α * D) ≤ c) {F : ℝ → ℝ} (hF : IsKPPNonlinearity F α) :
    ∃ U : ℝ → ℝ, IsTravellingFront D c F U ∧ U 0 = 1 / 2 := by
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hc_sq : 4 * α * D ≤ c ^ 2 := (sq_ge_iff_ge_two_sqrt hD.le hα.le hc_pos.le).2 hc
  let lam : ℝ := (c + √(c ^ 2 - 4 * α * D)) / (2 * D)
  have hlam_pos : 0 < lam := by
    dsimp [lam]
    positivity
  have hlam_eq : D * lam ^ 2 - c * lam + α = 0 := by
    dsimp [lam]
    set s := √(c ^ 2 - 4 * α * D)
    have hs : s ^ 2 = c ^ 2 - 4 * α * D := sq_sqrt (by linarith)
    have key : D * ((c + s) / (2 * D)) ^ 2 - c * ((c + s) / (2 * D)) + α
        = (s ^ 2 - (c ^ 2 - 4 * α * D)) / (4 * D) := by
      field_simp [hD.ne']
      ring
    rw [key, hs, sub_self, zero_div]
  let M : ℝ := lam + 1
  have hM : 0 ≤ M := by linarith
  obtain ⟨KV, hKV_pos, hKV_lip⟩ := kppVF_lipschitz hD hc_pos.le (M := M) hF
  obtain ⟨BV, hBV⟩ := kppVF_norm_le hD hα hc_pos.le hM hF
  -- Step 1: Shoot from (1 - 1/(n+3), 0) for every n : ℕ
  have hshoot : ∀ n : ℕ, ∃ φ : ℝ → ℝ × ℝ,
      φ 0 = (1 - 1 / ((n : ℝ) + 3), 0) ∧
      ∀ t, HasDerivAt φ (kppVF D c M F (φ t)) t := fun n ↦
    exists_global_ode_solution hKV_lip hBV (1 - 1 / ((n : ℝ) + 3), 0)
  choose φn hφn0 hφn' using hshoot
  have hφn_tri : ∀ n : ℕ, ∀ t ≥ 0, φn n t ∈ kppTriangle lam := by
    intro n
    have hn3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv_pos : 0 < 1 / ((n : ℝ) + 3) := by positivity
    have hinv_le : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := by
      exact one_div_le_one_div_of_le (by norm_num) hn3
    refine kppTriangle_forward_invariant hD hlam_pos hlam_eq hF (hφn' n) ?_ ?_
    · rw [hφn0 n]
      exact ⟨by linarith, by linarith, by nlinarith, le_rfl⟩
    · rw [hφn0 n]
      dsimp
      linarith
  -- Step 2: Find τ n ≥ 0 with (φn n (τ n)).1 = 1/2 via IVT
  have htau_ex : ∀ n : ℕ, ∃ τ : ℝ, 0 ≤ τ ∧ (φn n τ).1 = 1 / 2 := by
    intro n
    have hn3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv_pos : 0 < 1 / ((n : ℝ) + 3) := by positivity
    have hinv_le : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn3
    have h0_lt : (φn n 0).1 < 1 := by rw [hφn0 n]; dsimp; linarith
    have h0_gt : (1 : ℝ) / 2 < (φn n 0).1 := by rw [hφn0 n]; dsimp; linarith
    have htend : Tendsto (fun t ↦ (φn n t).1) atTop (𝓝 0) :=
      kppTriangle_tendsto_zero hD hc_pos.le hlam_pos hF (hφn' n) (hφn_tri n) h0_lt
    have hev : ∀ᶠ t in atTop, (φn n t).1 < 1 / 2 :=
      htend.eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hev
    let R : ℝ := max 0 R₀
    have hR0 : 0 ≤ R := le_max_left 0 R₀
    have hR_lt : (φn n R).1 < 1 / 2 := hR₀ R (le_max_right 0 R₀)
    have hcont : ContinuousOn (fun t ↦ (φn n t).1) (Icc 0 R) :=
      (continuous_fst.comp
        (continuous_iff_continuousAt.2 fun t ↦ (hφn' n t).continuousAt)).continuousOn
    have hmem : (1 : ℝ) / 2 ∈ Icc (φn n R).1 (φn n 0).1 := ⟨hR_lt.le, h0_gt.le⟩
    obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc' hR0 hcont hmem
    exact ⟨τ, hτ_mem.1, hτ_eq⟩
  choose τ hτ_nonneg hτ_eq using htau_ex
  -- Step 3: Prove τ n → +∞ via Grönwall against the equilibrium (1, 0)
  have hτ_tendsto : Tendsto τ atTop atTop := by
    have heq_sol : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ ((1 : ℝ), (0 : ℝ)))
        (kppVF D c M F (1, 0)) t := fun t ↦ by
      have hvf : kppVF D c M F (1, 0) = 0 := by
        ext
        · simp [kppVF, clampB_eq_self (show (0 : ℝ) ∈ Icc (-M) M by exact ⟨by linarith, hM⟩)]
        · simp [kppVF, clampB_eq_self (show (0 : ℝ) ∈ Icc (-M) M by exact ⟨by linarith, hM⟩),
            clamp01_eq_self (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by exact ⟨by norm_num, le_rfl⟩),
            hF.map_one]
      rw [hvf]
      exact hasDerivAt_const t (1, 0)
    rw [tendsto_atTop_atTop]
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * exp ((KV : ℝ) * R))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hgron := global_ode_dist_le hKV_lip (hφn' n) heq_sol 0 (τ n)
    have hd0 : dist (φn n 0) (1, 0) = 1 / ((n : ℝ) + 3) := by
      rw [hφn0 n, Prod.dist_eq]
      have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      simp only [one_div, dist_self_sub_left, norm_inv, Real.norm_eq_abs, dist_self,
        abs_of_pos hpos]
      exact max_eq_left (inv_nonneg.2 hpos.le)
    have hdt : (1 : ℝ) / 2 ≤ dist (φn n (τ n)) (1, 0) := by
      calc (1 : ℝ) / 2 = |(φn n (τ n)).1 - 1| := by rw [hτ_eq n]; norm_num
        _ = dist (φn n (τ n)).1 1 := (Real.dist_eq _ _).symm
        _ ≤ dist (φn n (τ n)) (1, 0) := le_max_left _ _
    rw [hd0, sub_zero, abs_of_nonneg (hτ_nonneg n)] at hgron
    have hbound : 1 / 2 ≤ (1 / ((n : ℝ) + 3)) * exp ((KV : ℝ) * τ n) := le_trans hdt hgron
    have hn3_pos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hexp_le : ((n : ℝ) + 3) / 2 ≤ exp ((KV : ℝ) * τ n) := by
      have := mul_le_mul_of_nonneg_left hbound hn3_pos.le
      field_simp [hn3_pos.ne'] at this
      linarith
    have hNle : 2 * exp ((KV : ℝ) * R) < (n : ℝ) + 3 := by
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      linarith
    have hexp_lt : exp ((KV : ℝ) * R) < exp ((KV : ℝ) * τ n) := by linarith
    have hmul_lt : (KV : ℝ) * R < (KV : ℝ) * τ n := exp_lt_exp.1 hexp_lt
    exact le_of_lt (lt_of_mul_lt_mul_left hmul_lt hKV_pos.le)
  -- Step 4: Extract convergent subsequence of p_n = (φn n (τ n)).2 ∈ [-lam/2, 0]
  have hp_mem : ∀ n : ℕ, (φn n (τ n)).2 ∈ Icc (-lam / 2) 0 := by
    intro n
    have hm := hφn_tri n (τ n) (hτ_nonneg n)
    have hm1 : -lam * (φn n (τ n)).1 ≤ (φn n (τ n)).2 := hm.2.2.1
    rw [hτ_eq n] at hm1
    exact ⟨by linarith [hm1], hm.2.2.2⟩
  obtain ⟨pstar, hpstar_mem, σ, hσ_mono, hσ_tendsto⟩ :=
    isCompact_Icc.tendsto_subseq hp_mem
  -- Step 5: Construct global solution Φ with Φ 0 = (1/2, pstar)
  obtain ⟨Φ, hΦ0, hΦ'⟩ := exists_global_ode_solution hKV_lip hBV ((1 : ℝ) / 2, pstar)
  -- Step 6: Show Φ t ∈ kppTriangle lam for all t : ℝ via Grönwall continuous dependence
  have hΦ_tri : ∀ t : ℝ, Φ t ∈ kppTriangle lam := by
    intro t
    have hshift_tendsto : Tendsto (fun k ↦ φn (σ k) (t + τ (σ k))) atTop (𝓝 (Φ t)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h0_tendsto : Tendsto (fun k ↦ φn (σ k) (τ (σ k))) atTop (𝓝 ((1 : ℝ) / 2, pstar)) := by
        have h1 : Tendsto (fun k ↦ (φn (σ k) (τ (σ k))).1) atTop (𝓝 ((1 : ℝ) / 2)) := by
          simp_rw [hτ_eq]
          exact tendsto_const_nhds
        exact h1.prodMk_nhds hσ_tendsto
      rw [Metric.tendsto_nhds] at h0_tendsto
      have hexp_pos : 0 < exp ((KV : ℝ) * |t|) := exp_pos _
      filter_upwards [h0_tendsto (ε / exp ((KV : ℝ) * |t|)) (div_pos hε hexp_pos)] with k hk
      let ψk : ℝ → ℝ × ℝ := fun s ↦ φn (σ k) (s + τ (σ k))
      have hψk' : ∀ s, HasDerivAt ψk (kppVF D c M F (ψk s)) s := fun s ↦ by
        have h := (hφn' (σ k) (s + τ (σ k))).scomp s ((hasDerivAt_id s).add_const (τ (σ k)))
        rw [one_smul] at h
        exact h
      have hgron := global_ode_dist_le hKV_lip hψk' hΦ' 0 t
      have hψ0 : ψk 0 = φn (σ k) (τ (σ k)) := by simp [ψk]
      rw [hψ0, hΦ0, sub_zero] at hgron
      calc dist (φn (σ k) (t + τ (σ k))) (Φ t)
        _ ≤ dist (φn (σ k) (τ (σ k))) (1 / 2, pstar) * exp ((KV : ℝ) * |t|) := hgron
        _ < (ε / exp ((KV : ℝ) * |t|)) * exp ((KV : ℝ) * |t|) :=
          mul_lt_mul_of_pos_right hk hexp_pos
        _ = ε := div_mul_cancel₀ ε hexp_pos.ne'
    have hev_nonneg : ∀ᶠ k in atTop, 0 ≤ t + τ (σ k) := by
      have hτσ : Tendsto (fun k ↦ τ (σ k)) atTop atTop :=
        hτ_tendsto.comp hσ_mono.tendsto_atTop
      filter_upwards [hτσ.eventually (eventually_ge_atTop (-t))] with k hk
      linarith
    exact (isClosed_kppTriangle lam).mem_of_tendsto hshift_tendsto
      (hev_nonneg.mono fun k hk ↦ hφn_tri (σ k) (t + τ (σ k)) hk)
  -- Step 7: Extract U(ξ) = (Φ ξ).1 and verify all IsTravellingFront fields!
  let U : ℝ → ℝ := fun ξ ↦ (Φ ξ).1
  let P : ℝ → ℝ := fun ξ ↦ (Φ ξ).2
  have hclamp_P : ∀ ξ, clampB M (P ξ) = P ξ := fun ξ ↦ by
    have hm := hΦ_tri ξ
    exact clampB_eq_self ⟨by nlinarith [hm.2.1, hm.2.2.1], by linarith [hm.2.2.2]⟩
  have hclamp_U : ∀ ξ, clamp01 (U ξ) = U ξ := fun ξ ↦
    clamp01_eq_self ⟨(hΦ_tri ξ).1, (hΦ_tri ξ).2.1⟩
  have hU_deriv : ∀ ξ, HasDerivAt U (P ξ) ξ := fun ξ ↦ by
    have h := hasDerivAt_fst_comp (hΦ' ξ)
    dsimp [kppVF] at h
    rwa [hclamp_P ξ] at h
  have hP_deriv : ∀ ξ, HasDerivAt P (-(c / D) * P ξ - (1 / D) * F (U ξ)) ξ := fun ξ ↦ by
    have h := hasDerivAt_snd_comp (hΦ' ξ)
    dsimp [kppVF] at h
    rwa [hclamp_P ξ, hclamp_U ξ] at h
  have hderivU_eq : deriv U = P := funext fun ξ ↦ (hU_deriv ξ).deriv
  have hU0 : U 0 = 1 / 2 := by simp [U, hΦ0]
  have hU_Ioo : ∀ ξ, 0 < U ξ ∧ U ξ < 1 := by
    intro ξ
    have hm := hΦ_tri ξ
    constructor
    · by_contra hle
      have hU0' : U ξ = 0 := le_antisymm (not_lt.1 hle) hm.1
      have hP0' : P ξ = 0 := le_antisymm hm.2.2.2 (by nlinarith [hm.2.2.1, hU0'])
      have hzero_sol : ∀ t, HasDerivAt (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ)))
          (kppVF D c M F (0, 0)) t := fun t ↦ by
        have hvf : kppVF D c M F (0, 0) = 0 := by
          ext
          · simp [kppVF, clampB_eq_self (show (0 : ℝ) ∈ Icc (-M) M by exact ⟨by linarith, hM⟩)]
          · simp [kppVF, clampB_eq_self (show (0 : ℝ) ∈ Icc (-M) M by exact ⟨by linarith, hM⟩),
              clamp01_eq_self (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by exact ⟨le_rfl, by norm_num⟩),
              hF.map_zero]
        rw [hvf]
        exact hasDerivAt_const t (0, 0)
      have heq := ODE_solution_unique_univ (v := fun _ ↦ kppVF D c M F) (s := fun _ ↦ univ)
        (K := KV) (fun _ ↦ hKV_lip.lipschitzOnWith)
        (fun t ↦ ⟨hΦ' t, trivial⟩) (fun t ↦ ⟨hzero_sol t, trivial⟩)
        (show Φ ξ = (0, 0) from Prod.ext hU0' hP0')
      have h0eq : U 0 = 0 := congrArg Prod.fst (congrFun heq 0)
      linarith [hU0, h0eq]
    · by_contra hle
      have hU1' : U ξ = 1 := le_antisymm hm.2.1 (not_lt.1 hle)
      have hmax : IsLocalMax U ξ :=
        Eventually.of_forall fun t ↦ by linarith [(hΦ_tri t).2.1, hU1']
      have hP0' : P ξ = 0 := by rw [← (hU_deriv ξ).deriv]; exact hmax.deriv_eq_zero
      have hone_sol : ∀ t, HasDerivAt (fun _ : ℝ ↦ ((1 : ℝ), (0 : ℝ)))
          (kppVF D c M F (1, 0)) t := fun t ↦ by
        have hvf : kppVF D c M F (1, 0) = 0 := by
          ext
          · simp [kppVF, clampB_eq_self (show (0 : ℝ) ∈ Icc (-M) M by exact ⟨by linarith, hM⟩)]
          · simp [kppVF, clampB_eq_self (show (0 : ℝ) ∈ Icc (-M) M by exact ⟨by linarith, hM⟩),
              clamp01_eq_self (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by exact ⟨by norm_num, le_rfl⟩),
              hF.map_one]
        rw [hvf]
        exact hasDerivAt_const t (1, 0)
      have heq := ODE_solution_unique_univ (v := fun _ ↦ kppVF D c M F) (s := fun _ ↦ univ)
        (K := KV) (fun _ ↦ hKV_lip.lipschitzOnWith)
        (fun t ↦ ⟨hΦ' t, trivial⟩) (fun t ↦ ⟨hone_sol t, trivial⟩)
        (show Φ ξ = (1, 0) from Prod.ext hU1' hP0')
      have h0eq : U 0 = 1 := congrArg Prod.fst (congrFun heq 0)
      linarith [hU0, h0eq]
  have hP_neg : ∀ ξ, P ξ < 0 := by
    intro ξ
    have hm := hΦ_tri ξ
    rcases lt_or_eq_of_le (show P ξ ≤ 0 from hm.2.2.2) with hlt | heq0
    · exact hlt
    · exfalso
      have hFpos : 0 < F (U ξ) := hF.pos_on_Ioo (U ξ) (hU_Ioo ξ)
      have hP'_neg : -(c / D) * P ξ - (1 / D) * F (U ξ) < 0 := by
        rw [heq0, mul_zero, zero_sub]
        have : 0 < (1 / D) * F (U ξ) := mul_pos (div_pos one_pos hD) hFpos
        linarith
      have hsl := (hasDerivAt_iff_tendsto_slope.1 (hP_deriv ξ)).eventually (Iio_mem_nhds hP'_neg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsl
      obtain ⟨δ, hδ_pos, hδ⟩ := hsl
      let t := ξ - δ / 2
      have hdist : dist t ξ < δ := by
        rw [Real.dist_eq]
        have : t - ξ = -(δ / 2) := by dsimp [t]; ring
        rw [this, abs_neg, abs_of_pos (half_pos hδ_pos)]
        linarith
      have hne : t ≠ ξ := by dsimp [t]; linarith
      have hslope := hδ hdist hne
      rw [slope_def_field, heq0, sub_zero] at hslope
      have hdenom : t - ξ < 0 := by dsimp [t]; linarith
      have hPt_pos : 0 < P t := by
        have := (div_neg_iff.1 hslope).resolve_right (fun h ↦ by linarith [h.2])
        exact this.1
      linarith [(hΦ_tri t).2.2.2]
  have hderivU_neg : ∀ ξ, deriv U ξ < 0 := fun ξ ↦ by rw [hderivU_eq]; exact hP_neg ξ
  refine ⟨U, ?_, hU0⟩
  exact
    { differentiable := fun ξ ↦ (hU_deriv ξ).differentiableAt
      differentiable_deriv := by rw [hderivU_eq]; exact fun ξ ↦ (hP_deriv ξ).differentiableAt
      ode := fun ξ ↦ by
        rw [hderivU_eq, (hP_deriv ξ).deriv]
        field_simp [hD.ne']
        ring
      mem_Ioo := hU_Ioo
      strictAnti := strictAnti_of_deriv_neg hderivU_neg
      deriv_neg := hderivU_neg
      tendsto_atBot :=
        kppTriangle_tendsto_one hD hc_pos.le hlam_pos hF hΦ' hΦ_tri (by linarith [hU0])
      tendsto_atTop := kppTriangle_tendsto_zero hD hc_pos.le hlam_pos hF hΦ'
        (fun t _ ↦ hΦ_tri t) (by linarith [hU0]) }

/-- A `C¹` function `F` with `F(0) = F(1) = 0`, `F > 0` on `(0, 1)`, and `F'(u) ≤ α` on `[0, 1]`
satisfies `IsKPPNonlinearity F α`. -/
lemma isKPPNonlinearity_of_contDiff {F : ℝ → ℝ} {α : ℝ}
    (hF_cd : ContDiff ℝ 1 F) (h0 : F 0 = 0) (h1 : F 1 = 0)
    (hpos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < F u)
    (hderiv : ∀ u ∈ Icc (0 : ℝ) 1, deriv F u ≤ α) :
    IsKPPNonlinearity F α := by
  have hdiff : Differentiable ℝ F := hF_cd.differentiable one_ne_zero
  have hcont_deriv : Continuous (deriv F) := hF_cd.continuous_deriv le_rfl
  refine ⟨h0, h1, hpos, ?_, ?_⟩
  · intro u hu
    let g : ℝ → ℝ := fun s ↦ α * s - F s
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (α - deriv F s) s := fun s ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ α * y) α s := by
        simpa using (hasDerivAt_id s).const_mul α
      exact h1.sub (hdiff s).hasDerivAt
    have hg_mono : MonotoneOn g (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (Continuous.continuousOn (by fun_prop))
        (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [(hg_deriv s).deriv]
      linarith [hderiv s (interior_subset hs)]
    have hle := hg_mono (left_mem_Icc.2 zero_le_one) hu hu.1
    dsimp [g] at hle
    rw [mul_zero, h0, sub_zero] at hle
    linarith
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcont_deriv.continuousOn : ContinuousOn (deriv F) (Icc (0 : ℝ) 1))
    let K : ℝ≥0 := ⟨max 0 C, le_max_left 0 C⟩
    refine ⟨K, Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun s _ ↦ hdiff s) ?_ (convex_Icc 0 1)⟩
    intro s hs
    have hns : ‖deriv F s‖ ≤ (K : ℝ) := le_trans (hC s hs) (le_max_right 0 C)
    exact_mod_cast hns

/-- **Existence of a monotone travelling front for classical `C¹` KPP nonlinearities.**
Specialization of `exists_monotone_front` to `F ∈ C¹(ℝ)` with `F(0) = F(1) = 0`, `F > 0` on
`(0, 1)`, and `F'(u) ≤ α` on `[0, 1]`. -/
theorem exists_monotone_front_of_contDiff {D α c : ℝ} (hD : 0 < D) (hα : 0 < α)
    (hc : 2 * √(α * D) ≤ c) {F : ℝ → ℝ}
    (hF_cd : ContDiff ℝ 1 F) (h0 : F 0 = 0) (h1 : F 1 = 0)
    (hpos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < F u)
    (hderiv : ∀ u ∈ Icc (0 : ℝ) 1, deriv F u ≤ α) :
    ∃ U : ℝ → ℝ, IsTravellingFront D c F U ∧ U 0 = 1 / 2 :=
  exists_monotone_front hD hα hc (isKPPNonlinearity_of_contDiff hF_cd h0 h1 hpos hderiv)

/-- **Non-existence of positive fronts below the critical speed (KPP 1937, §2).**
If `D, α > 0`, `c² < 4αD` (in particular `0 ≤ c < 2√(αD)`), `F(0) = 0`, and `F'(0⁺) = α`,
then no positive twice-differentiable solution `U` of `D U'' + c U' + F(U) = 0` can satisfy
`U(ξ) → 0` as `ξ → +∞`. Proved by Sturm comparison on `v(ξ) = e^{(c/(2D))ξ} U(ξ)`. -/
theorem no_positive_front_of_subcritical {D α c : ℝ} (hD : 0 < D) (hα : 0 < α)
    (hc : c ^ 2 < 4 * α * D) {F : ℝ → ℝ} (hF0 : F 0 = 0)
    (hF' : HasDerivWithinAt F α (Ici 0) 0)
    {U : ℝ → ℝ} (hU : Differentiable ℝ U) (hU' : Differentiable ℝ (deriv U))
    (hode : ∀ ξ : ℝ, D * deriv (deriv U) ξ + c * deriv U ξ + F (U ξ) = 0)
    (hU_pos : ∀ ξ : ℝ, 0 < U ξ) (hU_top : Tendsto U atTop (𝓝 0)) :
    False := by
  have _ := hα
  let β : ℝ := (α + c ^ 2 / (4 * D)) / 2
  have hβ_lt : β < α := by
    dsimp [β]
    have h1 : c ^ 2 / (4 * D) < α := (div_lt_iff₀ (by positivity)).2 (by linarith)
    linarith
  have hβ_gt : c ^ 2 / (4 * D) < β := by
    dsimp [β]
    have h1 : c ^ 2 / (4 * D) < α := (div_lt_iff₀ (by positivity)).2 (by linarith)
    linarith
  -- From HasDerivWithinAt F α (Ici 0) 0 and F 0 = 0, F(u) / u → α as u → 0⁺
  have hsl : Tendsto (slope F 0) (𝓝[>] 0) (𝓝 α) :=
    (hasDerivWithinAt_iff_tendsto_slope.1 hF').mono_left
      (nhdsWithin_mono 0 fun x hx ↦ ⟨hx.le, hx.ne'⟩)
  have hev_F : ∀ᶠ u in 𝓝[>] (0 : ℝ), β < F u / u := by
    filter_upwards [hsl.eventually (Ioi_mem_nhds hβ_lt), self_mem_nhdsWithin] with u hu hupos
    simpa [slope_def_field, hF0, sub_zero] using hu
  have hU_nhds : Tendsto U atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within U hU_top
      (Eventually.of_forall fun ξ ↦ hU_pos ξ)
  obtain ⟨ξ₀, hξ₀⟩ := eventually_atTop.1 (hU_nhds.eventually hev_F)
  have hF_ge : ∀ ξ ≥ ξ₀, β * U ξ ≤ F (U ξ) := fun ξ hξ ↦
    le_of_lt ((lt_div_iff₀ (hU_pos ξ)).1 (hξ₀ ξ hξ))
  -- Define v(ξ) = exp((c / (2D)) * ξ) * U(ξ) and ω = √((4 β D - c²) / (4 D²)) > 0
  let μ : ℝ := c / (2 * D)
  let ωsq : ℝ := (4 * β * D - c ^ 2) / (4 * D ^ 2)
  have hωsq_pos : 0 < ωsq := by
    dsimp [ωsq]
    have hnum : 0 < 4 * β * D - c ^ 2 := by
      have := (div_lt_iff₀ (show (0 : ℝ) < 4 * D by positivity)).1 hβ_gt
      linarith
    positivity
  let ω : ℝ := √ωsq
  have hω_pos : 0 < ω := sqrt_pos.2 hωsq_pos
  have hω_sq : ω ^ 2 = ωsq := sq_sqrt hωsq_pos.le
  let v : ℝ → ℝ := fun ξ ↦ exp (μ * ξ) * U ξ
  let v' : ℝ → ℝ := fun ξ ↦ exp (μ * ξ) * (deriv U ξ + μ * U ξ)
  have hv_pos : ∀ ξ, 0 < v ξ := fun ξ ↦ mul_pos (exp_pos _) (hU_pos ξ)
  have hv_deriv : ∀ ξ, HasDerivAt v (v' ξ) ξ := fun ξ ↦ by
    have hexp : HasDerivAt (fun s ↦ exp (μ * s)) (μ * exp (μ * ξ)) ξ := by
      simpa [mul_comm] using ((hasDerivAt_id ξ).const_mul μ).exp
    convert hexp.mul (hU ξ).hasDerivAt using 1
    dsimp [v']
    ring
  have hv'_deriv : ∀ ξ,
      HasDerivAt v' (exp (μ * ξ) * (deriv (deriv U) ξ + 2 * μ * deriv U ξ + μ ^ 2 * U ξ)) ξ :=
    fun ξ ↦ by
      have hexp : HasDerivAt (fun s ↦ exp (μ * s)) (μ * exp (μ * ξ)) ξ := by
        simpa [mul_comm] using ((hasDerivAt_id ξ).const_mul μ).exp
      have hin : HasDerivAt (fun s ↦ deriv U s + μ * U s)
          (deriv (deriv U) ξ + μ * deriv U ξ) ξ :=
        (hU' ξ).hasDerivAt.add ((hU ξ).hasDerivAt.const_mul μ)
      convert hexp.mul hin using 1
      ring
  -- Key differential inequality: v''(ξ) + ω² v(ξ) ≤ 0 for all ξ ≥ ξ₀
  have hv_ineq : ∀ ξ ≥ ξ₀,
      exp (μ * ξ) * (deriv (deriv U) ξ + 2 * μ * deriv U ξ + μ ^ 2 * U ξ) + ω ^ 2 * v ξ ≤ 0 := by
    intro ξ hξ
    have hcalc : exp (μ * ξ) * (deriv (deriv U) ξ + 2 * μ * deriv U ξ + μ ^ 2 * U ξ) + ω ^ 2 * v ξ =
        (exp (μ * ξ) / D) * (D * deriv (deriv U) ξ + c * deriv U ξ + β * U ξ) := by
      rw [hω_sq]
      dsimp [v, μ, ωsq]
      field_simp [hD.ne']
      ring
    rw [hcalc]
    have hnonpos : D * deriv (deriv U) ξ + c * deriv U ξ + β * U ξ ≤ 0 := by
      linarith [hode ξ, hF_ge ξ hξ]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (exp_pos _).le hD.le) hnonpos
  -- Sturm comparison Wronskian W(ξ) = v'(ξ) sin(ω(ξ - ξ₀)) - v(ξ) ω cos(ω(ξ - ξ₀))
  let W : ℝ → ℝ := fun ξ ↦ v' ξ * sin (ω * (ξ - ξ₀)) - v ξ * (ω * cos (ω * (ξ - ξ₀)))
  have hW_deriv : ∀ ξ, HasDerivAt W
      ((exp (μ * ξ) * (deriv (deriv U) ξ + 2 * μ * deriv U ξ + μ ^ 2 * U ξ) + ω ^ 2 * v ξ) *
        sin (ω * (ξ - ξ₀))) ξ := fun ξ ↦ by
    have hlin : HasDerivAt (fun s ↦ ω * (s - ξ₀)) ω ξ := by
      simpa using ((hasDerivAt_id ξ).sub_const ξ₀).const_mul ω
    have hsin : HasDerivAt (fun s ↦ sin (ω * (s - ξ₀))) (cos (ω * (ξ - ξ₀)) * ω) ξ :=
      (hasDerivAt_sin _).comp ξ hlin
    have hcos : HasDerivAt (fun s ↦ ω * cos (ω * (s - ξ₀)))
        (ω * (-sin (ω * (ξ - ξ₀)) * ω)) ξ :=
      ((hasDerivAt_cos _).comp ξ hlin).const_mul ω
    convert ((hv'_deriv ξ).mul hsin).sub ((hv_deriv ξ).mul hcos) using 1
    ring
  let ξ₁ : ℝ := ξ₀ + π / ω
  have hξ₀_le : ξ₀ ≤ ξ₁ := by
    have : 0 < π / ω := div_pos pi_pos hω_pos
    linarith
  have hW_anti : AntitoneOn W (Icc ξ₀ ξ₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ξ₀ ξ₁)
      (Continuous.continuousOn (continuous_iff_continuousAt.2 fun ξ ↦ (hW_deriv ξ).continuousAt))
      (fun ξ _ ↦ (hW_deriv ξ).differentiableAt.differentiableWithinAt) ?_
    intro ξ hξ
    have hξIcc := interior_subset hξ
    rw [(hW_deriv ξ).deriv]
    have hsin_nn : 0 ≤ sin (ω * (ξ - ξ₀)) := by
      refine sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hω_pos.le (sub_nonneg.2 hξIcc.1)) ?_
      have h1 : ξ - ξ₀ ≤ π / ω := by dsimp [ξ₁] at hξIcc; linarith [hξIcc.2]
      calc ω * (ξ - ξ₀) ≤ ω * (π / ω) := mul_le_mul_of_nonneg_left h1 hω_pos.le
        _ = π := mul_div_cancel₀ π hω_pos.ne'
    exact mul_nonpos_of_nonpos_of_nonneg (hv_ineq ξ hξIcc.1) hsin_nn
  have hW_le : W ξ₁ ≤ W ξ₀ := hW_anti (left_mem_Icc.2 hξ₀_le) (right_mem_Icc.2 hξ₀_le) hξ₀_le
  have hW0 : W ξ₀ = -(ω * v ξ₀) := by
    dsimp [W]
    simp [sub_self, sin_zero, cos_zero]
    ring
  have hW1 : W ξ₁ = ω * v ξ₁ := by
    dsimp [W, ξ₁]
    rw [add_sub_cancel_left, mul_div_cancel₀ π hω_pos.ne', sin_pi, cos_pi]
    ring
  have hpos0 : 0 < ω * v ξ₀ := mul_pos hω_pos (hv_pos ξ₀)
  have hpos1 : 0 < ω * v ξ₁ := mul_pos hω_pos (hv_pos ξ₁)
  linarith

/-- **Sharp speed characterization for nonlinear KPP travelling fronts (KPP 1937, §§2–3).**
For `D, α > 0`, `c ≥ 0`, and a KPP nonlinearity `F` with `F'(0⁺) = α`, a strictly decreasing
travelling front of speed `c` exists if and only if `c ≥ 2√(αD)`. -/
theorem exists_monotone_front_iff {D α c : ℝ} (hD : 0 < D) (hα : 0 < α) (hc : 0 ≤ c)
    {F : ℝ → ℝ} (hF : IsKPPNonlinearity F α) (hF' : HasDerivWithinAt F α (Ici 0) 0) :
    (∃ U : ℝ → ℝ, IsTravellingFront D c F U) ↔ 2 * √(α * D) ≤ c := by
  constructor
  · rintro ⟨U, hU⟩
    by_contra hlt
    push Not at hlt
    have hc_sq : c ^ 2 < 4 * α * D := by
      by_contra hge
      push Not at hge
      have := (sq_ge_iff_ge_two_sqrt hD.le hα.le hc).1 hge
      linarith
    exact no_positive_front_of_subcritical hD hα hc_sq hF.map_zero hF'
      hU.differentiable hU.differentiable_deriv hU.ode
      (fun ξ ↦ (hU.mem_Ioo ξ).1) hU.tendsto_atTop
  · intro hge
    obtain ⟨U, hU, _⟩ := exists_monotone_front hD hα hge hF
    exact ⟨U, hU⟩

/-- **Minimal speed of nonlinear travelling fronts (KPP 1937, §§2–3).**
For `D, α > 0` and a KPP nonlinearity `F` with `F'(0⁺) = α`, the least nonnegative speed at which
a monotone travelling front of `u_t = D u_xx + F(u)` exists is `2√(αD)`. -/
theorem minFrontSpeed_isLeast {D α : ℝ} (hD : 0 < D) (hα : 0 < α)
    {F : ℝ → ℝ} (hF : IsKPPNonlinearity F α) (hF' : HasDerivWithinAt F α (Ici 0) 0) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∃ U : ℝ → ℝ, IsTravellingFront D c F U} (2 * √(α * D)) := by
  constructor
  · refine ⟨by positivity, ?_⟩
    exact (exists_monotone_front_iff hD hα (by positivity) hF hF').2 le_rfl
  · rintro c ⟨hc, hU⟩
    exact (exists_monotone_front_iff hD hα hc hF hF').1 hU

end PhasePlane

end SovietLean.KPP1937
