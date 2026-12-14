module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Steklov (1901), *Problème de refroidissement d'une barre hétérogène*

Entry: `entries/analysis/1901-steklov-cooling-heterogeneous-bar/`.

V. A. Steklov's memoir in the *Annales de la Faculté des Sciences de Toulouse* (2e série, t. 3,
n° 3, 1901, pp. 281–313) treats the classical problem of cooling of a heterogeneous bar of length
`X` and establishes the general eigenfunction expansion theorem for Sturm–Liouville problems with
Robin boundary conditions.

## Mathematical summary of the paper

1. **Physical PDE and separation of variables (§1, Eqs. (1)–(5)):**
   The temperature `U(ξ, t)` of a heterogeneous bar on `[0, X]` satisfies
   `g(ξ) ∂U/∂t = ∂/∂ξ (n(ξ) ∂U/∂ξ) - l(ξ) U`,
   with Robin boundary conditions `n(0) U_ξ(0, t) - h U(0, t) = 0` and
   `n(X) U_ξ(X, t) + H U(X, t) = 0`, and initial condition `U(ξ, 0) = f(ξ)`.
   Setting `U(ξ, t) = A e^{-kt} V(ξ)` reduces the PDE to the Sturm–Liouville eigenvalue problem
   `(n V')' + (g k - l) V = 0` with the same Robin boundary conditions.
2. **Liouville–Steklov reduction (§2, Eqs. (6)–(7)):**
   Changing the independent variable via `dx = dξ / n(ξ)` and setting `p = n g`, `q = n l`
   transforms (4)–(5) into `V'' + (k p - q) V = 0` on `[a, b]` with `V'(a) - h V(a) = 0` and
   `V'(b) + H V(b) = 0`.
3. **Schwarz constants and monotonicity (§§4–5, Eqs. (14)–(20)):**
   Expanding the resolvent `V = ∑ k^n v_n` yields the Schwarz integrals
   `W_{m,n} = ∫_a^b p v_m v_n dx`, which depend only on `m + n`, are positive, and satisfy the
   monotonicity `W_{2s}² ≤ W_{2s+2} W_{2s-2}`.
4. **Sharp Poincaré–Wirtinger inequalities and eigenvalue growth (§§10–12, §14, Eqs. (30)–(38)):**
   Using Picard's identity (30), Steklov proves the sharp Dirichlet Poincaré inequality
   `∫_a^b u'² ≥ (π / (b - a))² ∫_a^b u²` for `u(a) = u(b) = 0`, deduces the sharp mean-zero
   Poincaré–Wirtinger inequality for `∫_a^b u = 0`, extends it to `n` subintervals, and applies it
   to linear combinations of the first `n` eigenfunctions to obtain
   `k_n ≥ π² (n - 1)² / (B (b - a)²)`.
5. **Bessel identities, closure, and boundary reduction (§§16–25, Eqs. (40)–(51)):**
   For orthonormal eigenfunctions `{V_s}` and Fourier–Steklov coefficients `A_s = ∫ p f V_s`,
   Steklov establishes both the weighted `L²` remainder identity `S_n = ∫ p f² - ∑ A_s²` and the
   energy (`H¹`) remainder identity `T_n = E(f, f) - ∑ k_s A_s²`, proves closure (`S_n → 0`, i.e.,
   Parseval's identity `∫ p f² = ∑ A_s²`), shows that any uniformly convergent eigenfunction
   expansion represents `f` (§21), and removes Robin boundary conditions on `f` by an explicit
   linear correction `f₁ = f + A x + B` (§25, Eq. (51)).

## Formalization notes

* All listed results are proved without `sorry`, using only Lean's standard axioms.
* Steklov's Robin boundary conditions (2) and (5) place the conductivity `n` inside the boundary
  flux: `n(a) V'(a) - h V(a) = 0` and `n(b) V'(b) + H V(b) = 0`, matching Newton's law of cooling
  and explaining why the change of variable `dx = dξ / n` preserves `h` and `H` verbatim.
* In §§10–12 and §14, Steklov occasionally writes strict inequalities (`<`, `>`) where equality can
  occur for the zero function or the extremal sinusoid; the formalized statements use the exact
  non-strict bounds (`≤`, `≥`) and separately prove sharpness by exhibiting the extremal functions
  `sin(π(x - a)/(b - a))` and `cos(π(x - a)/(b - a))`.
* Partial derivatives in the heat equation are written as `deriv` along coordinate lines, and
  differentiation under the integral sign is justified via Mathlib's
  `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
-/

@[expose] public section

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology BigOperators

namespace SovietLean.Steklov1901

/-! ### Helper lemmas: weighted Cauchy–Schwarz, Gronwall, and vanishing integrals -/

/-- Weighted Cauchy–Schwarz inequality on `[a, b]` for nonnegative weight `w`. -/
lemma integral_weighted_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {w u v : ℝ → ℝ}
    (hw : ∀ x ∈ Icc a b, 0 ≤ w x)
    (huu : IntervalIntegrable (fun x ↦ w x * u x ^ 2) volume a b)
    (hvv : IntervalIntegrable (fun x ↦ w x * v x ^ 2) volume a b)
    (huv : IntervalIntegrable (fun x ↦ w x * u x * v x) volume a b) :
    (∫ x in a..b, w x * u x * v x) ^ 2 ≤
      (∫ x in a..b, w x * u x ^ 2) * (∫ x in a..b, w x * v x ^ 2) := by
  set A := ∫ x in a..b, w x * u x ^ 2
  set B := ∫ x in a..b, w x * u x * v x
  set C := ∫ x in a..b, w x * v x ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have h1 : IntervalIntegrable (fun x ↦ t ^ 2 * (w x * u x ^ 2)) volume a b :=
      huu.const_mul (t ^ 2)
    have h2 : IntervalIntegrable (fun x ↦ 2 * t * (w x * u x * v x)) volume a b :=
      huv.const_mul (2 * t)
    have hsum : ∫ x in a..b, w x * (t * u x + v x) ^ 2 = A * t ^ 2 + 2 * B * t + C := by
      have hcongr : (fun x ↦ w x * (t * u x + v x) ^ 2) =
          fun x ↦ (t ^ 2 * (w x * u x ^ 2) + 2 * t * (w x * u x * v x)) + w x * v x ^ 2 := by
        funext x; ring
      rw [hcongr, integral_add (h1.add h2) hvv, integral_add h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [← hsum]
    exact integral_nonneg hab fun x hx ↦ mul_nonneg (hw x hx) (sq_nonneg _)
  have hA : 0 ≤ A := integral_nonneg hab fun x hx ↦ mul_nonneg (hw x hx) (sq_nonneg _)
  by_cases hA0 : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * B * t + C := fun t ↦ by simpa [hA0] using hquad t
    have hB0 : B = 0 := by
      by_contra hB
      have hspec := hlin (-(C + 1) / (2 * B))
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
      have : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by field_simp [h2B]; ring
      linarith
    simp [hA0, hB0]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmin := hquad (-B / A)
    have hident : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA0]; ring
    rw [hident, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Elementary Gronwall-type lemma on `[a, b]`: if `E ≥ 0`, `E(a) = 0`, and `E'(x) ≤ C E(x)` on
`[a, b]`, then `E(x) = 0` for all `x ∈ [a, b]`. -/
lemma eq_zero_of_deriv_le_mul {a b C : ℝ} {E : ℝ → ℝ}
    (hE_nonneg : ∀ x ∈ Icc a b, 0 ≤ E x)
    (hE_deriv : ∀ x ∈ Icc a b, DifferentiableAt ℝ E x)
    (hE_bound : ∀ x ∈ Icc a b, deriv E x ≤ C * E x)
    (hEa : E a = 0) :
    ∀ x ∈ Icc a b, E x = 0 := by
  intro x hx
  have hF_deriv : ∀ y ∈ Icc a b,
      HasDerivAt (fun t ↦ exp (-C * t) * E t)
        (exp (-C * y) * (deriv E y - C * E y)) y := by
    intro y hy
    have hexp : HasDerivAt (fun t ↦ exp (-C * t)) (-C * exp (-C * y)) y := by
      have h1 : HasDerivAt (fun t ↦ -C * t) (-C) y := by
        simpa using (hasDerivAt_id y).const_mul (-C)
      simpa [mul_comm] using h1.exp
    have hmul := hexp.mul (hE_deriv y hy).hasDerivAt
    convert hmul using 1
    ring
  have hmono : AntitoneOn (fun t ↦ exp (-C * t) * E t) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · intro y hy
      exact (hF_deriv y hy).continuousAt.continuousWithinAt
    · intro y hy
      exact (hF_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hF_deriv y (interior_subset hy)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        (sub_nonpos.mpr (hE_bound y (interior_subset hy)))
  have hle : exp (-C * x) * E x ≤ exp (-C * a) * E a :=
    hmono ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
  rw [hEa, mul_zero] at hle
  have hge : 0 ≤ exp (-C * x) * E x := mul_nonneg (exp_pos _).le (hE_nonneg x hx)
  have hzero : exp (-C * x) * E x = 0 := le_antisymm hle hge
  exact (mul_eq_zero.mp hzero).resolve_left (exp_pos _).ne'

/-- If `a < b` and a continuous nonnegative function on `[a, b]` has zero integral, then it
vanishes identically on `[a, b]`. -/
lemma eq_zero_on_Icc_of_integral_eq_zero_of_lt {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_nonneg : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hint : ∫ x in a..b, f x = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  rw [intervalIntegral.integral_of_le hab.le] at hint
  have hset : ∫ x in Icc a b, f x = 0 := by
    rwa [MeasureTheory.integral_Icc_eq_integral_Ioc]
  have h := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Icc hf_nonneg)
    (hf_cont.integrableOn_Icc)).mp hset
  intro x hx
  by_contra hfx
  have hpos : 0 < f x := lt_of_le_of_ne (hf_nonneg x hx) (Ne.symm hfx)
  have hopen : {y ∈ Icc a b | 0 < f y} ∈ 𝓝[Icc a b] x :=
    Filter.inter_mem self_mem_nhdsWithin (hf_cont x hx (Ioi_mem_nhds hpos))
  rw [Metric.mem_nhdsWithin_iff] at hopen
  obtain ⟨ε, hε, hball⟩ := hopen
  have hsub : Icc (max a (x - ε / 2)) (min b (x + ε / 2)) ⊆ {y ∈ Icc a b | 0 < f y} := by
    intro y hy
    have hyab : y ∈ Icc a b := ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩
    have hdist : dist y x < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [le_max_right a (x - ε / 2), hy.1]
      · linarith [min_le_right b (x + ε / 2), hy.2]
    exact hball ⟨hdist, hyab⟩
  have hlt_sub : max a (x - ε / 2) < min b (x + ε / 2) := by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hvol_pos : 0 < volume (Icc (max a (x - ε / 2)) (min b (x + ε / 2))) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt_sub)
  have hnull : volume {y ∈ Icc a b | 0 < f y} = 0 := by
    have h1 : ∀ᵐ y ∂(volume.restrict (Icc a b)), f y = 0 := h
    rw [ae_restrict_iff' measurableSet_Icc] at h1
    have h2 : {y ∈ Icc a b | 0 < f y} ⊆ {y | ¬(y ∈ Icc a b → f y = 0)} := by
      intro y hy hcontra
      exact hy.2.ne' (hcontra hy.1)
    exact measure_mono_null h2 (ae_iff.mp h1)
  exact hvol_pos.not_ge (le_trans (measure_mono hsub) hnull.le)

/-- A function differentiable on `[a, b]` with zero derivative on `[a, b]` is constant
on `[a, b]`. -/
lemma isConstOn_Icc_of_deriv_eq_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf_diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hf'_zero : ∀ x ∈ Icc a b, deriv f x = 0) :
    ∀ x ∈ Icc a b, f x = f a := by
  have hcont : ContinuousOn f (Icc a b) := fun x hx ↦
    (hf_diff x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := fun x hx ↦
    (hf_diff x (interior_subset hx)).differentiableWithinAt
  have hmono : MonotoneOn f (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff fun x hx ↦
      (hf'_zero x (interior_subset hx)).ge
  have hanti : AntitoneOn f (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff fun x hx ↦
      (hf'_zero x (interior_subset hx)).le
  intro x hx
  have ha : a ∈ Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  exact le_antisymm (hanti ha hx hx.1) (hmono ha hx hx.1)

/-! ### Part I: Heterogeneous bar heat equation and change of variable (§§1–2) -/

/-- A classical eigenfunction `V` of Steklov's Sturm–Liouville problem (4)–(5) on `[a, b]`:
`(n V')' + (g k - l) V = 0`, `n(a) V'(a) - h V(a) = 0`, `n(b) V'(b) + H V(b) = 0`. -/
structure IsSturmLiouvilleEigenfunction (a b h H : ℝ) (g n l : ℝ → ℝ) (k : ℝ) (V : ℝ → ℝ) :
    Prop where
  diff_V : ∀ x ∈ Icc a b, DifferentiableAt ℝ V x
  diff_flux : ∀ x ∈ Icc a b, DifferentiableAt ℝ (fun y ↦ n y * deriv V y) x
  cont_V' : ContinuousOn (deriv V) (Icc a b)
  cont_flux' : ContinuousOn (deriv (fun y ↦ n y * deriv V y)) (Icc a b)
  ode : ∀ x ∈ Icc a b,
    deriv (fun y ↦ n y * deriv V y) x + (g x * k - l x) * V x = 0
  bc_left : n a * deriv V a - h * V a = 0
  bc_right : n b * deriv V b + H * V b = 0

/-- Steklov's canonical Sturm–Liouville eigenfunction for Eqs. (6)–(7) and (23)–(24):
`V'' + (k p - q) V = 0`, `V'(a) - h V(a) = 0`, `V'(b) + H V(b) = 0`. -/
abbrev IsCanonicalEigenfunction (a b h H : ℝ) (p q : ℝ → ℝ) (k : ℝ) (V : ℝ → ℝ) : Prop :=
  IsSturmLiouvilleEigenfunction a b h H p (fun _ ↦ 1) q k V

/-- Steklov's heterogeneous heat equation (1) holds at `(ξ, t)`:
`g(ξ) ∂U/∂t = ∂/∂ξ (n(ξ) ∂U/∂ξ) - l(ξ) U`. -/
def HeatEqAt (g n l : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (ξ t : ℝ) : Prop :=
  g ξ * deriv (fun s ↦ U ξ s) t =
    deriv (fun y ↦ n y * deriv (fun z ↦ U z t) y) ξ - l ξ * U ξ t

/-- Steklov's Robin boundary conditions (2) for the heat equation at time `t` on `[a, b]`:
`n(a) U_ξ(a, t) - h U(a, t) = 0` and `n(b) U_ξ(b, t) + H U(b, t) = 0`. -/
def HeatRobinBC (a b h H : ℝ) (n : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  n a * deriv (fun y ↦ U y t) a - h * U a t = 0 ∧
  n b * deriv (fun y ↦ U y t) b + H * U b t = 0

/-- **§1, Eqs. (1)–(5) — Separation of variables.**
Setting `U(ξ, t) = A e^{-kt} V(ξ)` turns any eigenfunction `V` of the Sturm–Liouville problem
(4)–(5) into an exact solution of the heterogeneous heat equation (1) satisfying the Robin
boundary conditions (2) for all `t`, with initial value `U(ξ, 0) = A V(ξ)`. -/
theorem separation_of_variables {a b h H k A : ℝ} {g n l V : ℝ → ℝ}
    (hV : IsSturmLiouvilleEigenfunction a b h H g n l k V) :
    (∀ ξ ∈ Icc a b, ∀ t : ℝ,
      HeatEqAt g n l (fun y s ↦ A * exp (-k * s) * V y) ξ t) ∧
    (∀ t : ℝ,
      HeatRobinBC a b h H n (fun y s ↦ A * exp (-k * s) * V y) t) ∧
    (∀ ξ : ℝ, A * exp (-k * 0) * V ξ = A * V ξ) := by
  have hderiv_t : ∀ ξ t : ℝ,
      deriv (fun s ↦ A * exp (-k * s) * V ξ) t = -k * (A * exp (-k * t) * V ξ) := by
    intro ξ t
    have h1 : HasDerivAt (fun s ↦ -k * s) (-k) t := by
      simpa using (hasDerivAt_id t).const_mul (-k)
    have h2 : HasDerivAt (fun s ↦ A * exp (-k * s) * V ξ)
        (A * (exp (-k * t) * (-k)) * V ξ) t :=
      ((h1.exp.const_mul A).mul_const (V ξ))
    rw [h2.deriv]
    ring
  have hconst : ∀ t y : ℝ, deriv (fun z ↦ A * exp (-k * t) * V z) y =
      A * exp (-k * t) * deriv V y := fun t y ↦ deriv_const_mul_field (A * exp (-k * t))
  refine ⟨?_, ?_, ?_⟩
  · intro ξ hξ t
    unfold HeatEqAt
    rw [hderiv_t ξ t]
    have hflux_deriv : deriv (fun y ↦ n y * deriv (fun z ↦ A * exp (-k * t) * V z) y) ξ =
        A * exp (-k * t) * deriv (fun y ↦ n y * deriv V y) ξ := by
      have hfun : (fun y ↦ n y * deriv (fun z ↦ A * exp (-k * t) * V z) y) =
          fun y ↦ (A * exp (-k * t)) * (n y * deriv V y) := by
        funext y; rw [hconst t y]; ring
      rw [hfun, deriv_const_mul_field]
    rw [hflux_deriv]
    have hode := hV.ode ξ hξ
    linear_combination -(A * exp (-k * t) * hode)
  · intro t
    constructor
    · rw [hconst t a]
      linear_combination A * exp (-k * t) * hV.bc_left
    · rw [hconst t b]
      linear_combination A * exp (-k * t) * hV.bc_right
  · intro ξ; simp

/-- **§2, Eqs. (4)–(7) — Steklov's Liouville change of variable `dx = dξ / n`.**
If `φ` maps `ξ ↦ x` with `φ'(ξ) = 1 / n(ξ)` (`n > 0`), and `V(ξ) = W(φ(ξ))`, `p(φ(ξ)) = n(ξ) g(ξ)`,
`q(φ(ξ)) = n(ξ) l(ξ)`, then the Sturm–Liouville ODE (4) for `V` in `ξ` is equivalent to the
canonical ODE (6) `W'' + (k p - q) W = 0` in `x`, and the Robin boundary conditions (5) become
(7). -/
theorem change_of_variable_ode {ξ x k h H : ℝ} {g n l p q φ V W : ℝ → ℝ}
    (hn : n ξ ≠ 0) (hφx : φ ξ = x)
    (hφ : HasDerivAt φ (1 / n ξ) ξ)
    (hW2 : HasDerivAt (deriv W) (deriv (deriv W) x) x)
    (hV_eq : ∀ y, V y = W (φ y))
    (hφ_deriv_all : ∀ y, HasDerivAt φ (1 / n y) y)
    (hW1_all : ∀ y, HasDerivAt W (deriv W (φ y)) (φ y))
    (hn_all : ∀ y, n y ≠ 0)
    (hp : p x = n ξ * g ξ) (hq : q x = n ξ * l ξ) :
    (deriv (fun y ↦ n y * deriv V y) ξ + (g ξ * k - l ξ) * V ξ = 0 ↔
      deriv (deriv W) x + (k * p x - q x) * W x = 0) ∧
    (n ξ * deriv V ξ - h * V ξ = deriv W x - h * W x) ∧
    (n ξ * deriv V ξ + H * V ξ = deriv W x + H * W x) := by
  have hflux_eq : ∀ y, n y * deriv V y = deriv W (φ y) := by
    intro y
    have hV_fun : V = fun z ↦ W (φ z) := funext hV_eq
    have hcomp : HasDerivAt V (deriv W (φ y) * (1 / n y)) y := by
      rw [hV_fun]
      exact (hW1_all y).comp y (hφ_deriv_all y)
    rw [hcomp.deriv]
    field_simp [hn_all y]
  have hflux_deriv : deriv (fun y ↦ n y * deriv V y) ξ = deriv (deriv W) x / n ξ := by
    have hfun : (fun y ↦ n y * deriv V y) = fun y ↦ deriv W (φ y) := funext hflux_eq
    rw [hfun]
    have hcomp : HasDerivAt (fun y ↦ deriv W (φ y)) (deriv (deriv W) x * (1 / n ξ)) ξ := by
      have hW2' : HasDerivAt (deriv W) (deriv (deriv W) x) (φ ξ) := hφx ▸ hW2
      exact hW2'.comp ξ hφ
    rw [hcomp.deriv]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hflux_deriv, hV_eq ξ, hφx, hp, hq]
    constructor
    · intro h1
      have h2 := congr_arg (fun z ↦ n ξ * z) h1
      field_simp [hn] at h2
      linarith
    · intro h1
      have h2 : deriv (deriv W) x + n ξ * ((g ξ * k - l ξ) * W x) = 0 := by linarith
      have h3 : deriv (deriv W) x / n ξ + (g ξ * k - l ξ) * W x =
          (deriv (deriv W) x + n ξ * ((g ξ * k - l ξ) * W x)) / n ξ := by
        field_simp [hn]
      rw [h3, h2, zero_div]
  · rw [hflux_eq ξ, hV_eq ξ, hφx]
  · rw [hflux_eq ξ, hV_eq ξ, hφx]

/-! ### Part II: Lagrange–Green identity, orthogonality, Rayleigh quotient, positivity -/

/-- **Lagrange–Green identity** for the Sturm–Liouville operator `L u = (n u')'` on `[a, b]`:
`∫_a^b (u (n v')' - v (n u')') dx = [n (u v' - v u')]_a^b`. -/
theorem lagrange_green_identity {a b : ℝ} {n u v : ℝ → ℝ}
    (hu : ∀ x ∈ uIcc a b, DifferentiableAt ℝ u x)
    (hv : ∀ x ∈ uIcc a b, DifferentiableAt ℝ v x)
    (hnu : ∀ x ∈ uIcc a b, DifferentiableAt ℝ (fun y ↦ n y * deriv u y) x)
    (hnv : ∀ x ∈ uIcc a b, DifferentiableAt ℝ (fun y ↦ n y * deriv v y) x)
    (hint : IntervalIntegrable
      (fun x ↦ u x * deriv (fun y ↦ n y * deriv v y) x -
               v x * deriv (fun y ↦ n y * deriv u y) x) volume a b) :
    ∫ x in a..b, (u x * deriv (fun y ↦ n y * deriv v y) x -
                  v x * deriv (fun y ↦ n y * deriv u y) x) =
      n b * (u b * deriv v b - v b * deriv u b) -
      n a * (u a * deriv v a - v a * deriv u a) := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y ↦ u y * (n y * deriv v y) - v y * (n y * deriv u y))
        (u x * deriv (fun y ↦ n y * deriv v y) x -
         v x * deriv (fun y ↦ n y * deriv u y) x) x := by
    intro x hx
    have h1 := (hu x hx).hasDerivAt.mul (hnv x hx).hasDerivAt
    have h2 := (hv x hx).hasDerivAt.mul (hnu x hx).hasDerivAt
    convert h1.sub h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- **Self-adjointness under Robin boundary conditions:**
if both `u` and `v` satisfy the Robin boundary conditions (5), the Lagrange–Green boundary term
vanishes identically. -/
theorem lagrange_green_robin_eq_zero {a b h H : ℝ} {n u v : ℝ → ℝ}
    (hu : ∀ x ∈ uIcc a b, DifferentiableAt ℝ u x)
    (hv : ∀ x ∈ uIcc a b, DifferentiableAt ℝ v x)
    (hnu : ∀ x ∈ uIcc a b, DifferentiableAt ℝ (fun y ↦ n y * deriv u y) x)
    (hnv : ∀ x ∈ uIcc a b, DifferentiableAt ℝ (fun y ↦ n y * deriv v y) x)
    (hint : IntervalIntegrable
      (fun x ↦ u x * deriv (fun y ↦ n y * deriv v y) x -
               v x * deriv (fun y ↦ n y * deriv u y) x) volume a b)
    (hua : n a * deriv u a - h * u a = 0) (hub : n b * deriv u b + H * u b = 0)
    (hva : n a * deriv v a - h * v a = 0) (hvb : n b * deriv v b + H * v b = 0) :
    ∫ x in a..b, (u x * deriv (fun y ↦ n y * deriv v y) x -
                  v x * deriv (fun y ↦ n y * deriv u y) x) = 0 := by
  rw [lagrange_green_identity hu hv hnu hnv hint]
  linear_combination u b * hvb - v b * hub - u a * hva + v a * hua

/-- **§8, Eq. (26) — Weighted `L²(g)` orthogonality of eigenfunctions.**
Any two Sturm–Liouville eigenfunctions `V₁, V₂` of (4)–(5) corresponding to distinct eigenvalues
`k₁ ≠ k₂` satisfy `∫_a^b g V₁ V₂ dx = 0`. -/
theorem eigenfunction_orthogonal {a b h H k₁ k₂ : ℝ} {g n l V₁ V₂ : ℝ → ℝ}
    (hab : a ≤ b) (hk : k₁ ≠ k₂)
    (hV₁ : IsSturmLiouvilleEigenfunction a b h H g n l k₁ V₁)
    (hV₂ : IsSturmLiouvilleEigenfunction a b h H g n l k₂ V₂) :
    ∫ x in a..b, g x * V₁ x * V₂ x = 0 := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hV₁_cont : ContinuousOn V₁ (Icc a b) :=
    fun x hx ↦ (hV₁.diff_V x hx).continuousAt.continuousWithinAt
  have hV₂_cont : ContinuousOn V₂ (Icc a b) :=
    fun x hx ↦ (hV₂.diff_V x hx).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable
      (fun x ↦ V₁ x * deriv (fun y ↦ n y * deriv V₂ y) x -
               V₂ x * deriv (fun y ↦ n y * deriv V₁ y) x) volume a b :=
    ((hV₁_cont.mul hV₂.cont_flux').sub (hV₂_cont.mul hV₁.cont_flux')).intervalIntegrable_of_Icc hab
  have hlag := lagrange_green_robin_eq_zero
    (huIcc ▸ hV₁.diff_V) (huIcc ▸ hV₂.diff_V)
    (huIcc ▸ hV₁.diff_flux) (huIcc ▸ hV₂.diff_flux)
    hint hV₁.bc_left hV₁.bc_right hV₂.bc_left hV₂.bc_right
  have hcongr : EqOn
      (fun x ↦ V₁ x * deriv (fun y ↦ n y * deriv V₂ y) x -
               V₂ x * deriv (fun y ↦ n y * deriv V₁ y) x)
      (fun x ↦ (k₁ - k₂) * (g x * V₁ x * V₂ x)) (uIcc a b) := by
    intro x hx
    rw [huIcc] at hx
    have h1 := hV₁.ode x hx
    have h2 := hV₂.ode x hx
    linear_combination V₁ x * h2 - V₂ x * h1
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul] at hlag
  exact (mul_eq_zero.mp hlag).resolve_left (sub_ne_zero.mpr hk)

/-- **Energy / Rayleigh quotient identity** for Steklov's Sturm–Liouville problem (4)–(5):
`k ∫_a^b g V² dx = ∫_a^b (n V'² + l V²) dx + H V(b)² + h V(a)²`. -/
theorem rayleigh_energy_identity {a b h H k : ℝ} {g n l V : ℝ → ℝ}
    (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b))
    (hn : ContinuousOn n (Icc a b))
    (hl : ContinuousOn l (Icc a b))
    (hV : IsSturmLiouvilleEigenfunction a b h H g n l k V) :
    k * ∫ x in a..b, g x * V x ^ 2 =
      (∫ x in a..b, (n x * deriv V x ^ 2 + l x * V x ^ 2)) +
        H * V b ^ 2 + h * V a ^ 2 := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hV_cont : ContinuousOn V (Icc a b) :=
    fun x hx ↦ (hV.diff_V x hx).continuousAt.continuousWithinAt
  have hprod_deriv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y ↦ V y * (n y * deriv V y))
        (n x * deriv V x ^ 2 + V x * deriv (fun y ↦ n y * deriv V y) x) x := by
    intro x hx
    rw [huIcc] at hx
    convert (hV.diff_V x hx).hasDerivAt.mul (hV.diff_flux x hx).hasDerivAt using 1
    ring
  have hint_prod : IntervalIntegrable
      (fun x ↦ n x * deriv V x ^ 2 + V x * deriv (fun y ↦ n y * deriv V y) x) volume a b :=
    ((hn.mul (hV.cont_V'.pow 2)).add (hV_cont.mul hV.cont_flux')).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv hint_prod
  have hcongr : EqOn
      (fun x ↦ n x * deriv V x ^ 2 + V x * deriv (fun y ↦ n y * deriv V y) x)
      (fun x ↦ (n x * deriv V x ^ 2 + l x * V x ^ 2) - k * (g x * V x ^ 2)) (uIcc a b) := by
    intro x hx
    rw [huIcc] at hx
    have hode := hV.ode x hx
    linear_combination V x * hode
  rw [intervalIntegral.integral_congr hcongr] at hftc
  have hint1 : IntervalIntegrable (fun x ↦ n x * deriv V x ^ 2 + l x * V x ^ 2) volume a b :=
    ((hn.mul (hV.cont_V'.pow 2)).add (hl.mul (hV_cont.pow 2))).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun x ↦ k * (g x * V x ^ 2)) volume a b :=
    ((hg.mul (hV_cont.pow 2)).intervalIntegrable_of_Icc hab).const_mul k
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  linear_combination -hftc - V b * hV.bc_right + V a * hV.bc_left

/-- **Nonnegativity of eigenvalues** of Steklov's Sturm–Liouville problem (4)–(5) when
`g > 0`, `n ≥ 0`, `l ≥ 0`, `h ≥ 0`, `H ≥ 0`. -/
theorem eigenvalue_nonneg {a b h H k : ℝ} {g n l V : ℝ → ℝ}
    (hab : a < b)
    (hh : 0 ≤ h) (hH : 0 ≤ H)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_pos : ∀ x ∈ Icc a b, 0 < g x)
    (hn_cont : ContinuousOn n (Icc a b)) (hn_nonneg : ∀ x ∈ Icc a b, 0 ≤ n x)
    (hl_cont : ContinuousOn l (Icc a b)) (hl_nonneg : ∀ x ∈ Icc a b, 0 ≤ l x)
    (hV : IsSturmLiouvilleEigenfunction a b h H g n l k V)
    (hV_nontriv : ∃ x ∈ Icc a b, V x ≠ 0) :
    0 ≤ k := by
  have hray := rayleigh_energy_identity hab.le hg_cont hn_cont hl_cont hV
  have hV_cont : ContinuousOn V (Icc a b) :=
    fun x hx ↦ (hV.diff_V x hx).continuousAt.continuousWithinAt
  have hdenom_nonneg : 0 ≤ ∫ x in a..b, g x * V x ^ 2 :=
    integral_nonneg hab.le fun x hx ↦ mul_nonneg (hg_pos x hx).le (sq_nonneg _)
  have hdenom_pos : 0 < ∫ x in a..b, g x * V x ^ 2 := by
    refine lt_of_le_of_ne hdenom_nonneg fun hzero ↦ ?_
    obtain ⟨x₀, hx₀, hVx₀⟩ := hV_nontriv
    have hvan := eq_zero_on_Icc_of_integral_eq_zero_of_lt hab (hg_cont.mul (hV_cont.pow 2))
      (fun x hx ↦ mul_nonneg (hg_pos x hx).le (sq_nonneg _)) hzero.symm x₀ hx₀
    have : V x₀ ^ 2 = 0 := (mul_eq_zero.mp hvan).resolve_left (hg_pos x₀ hx₀).ne'
    exact hVx₀ (sq_eq_zero_iff.mp this)
  have hrhs_nonneg : 0 ≤ (∫ x in a..b, (n x * deriv V x ^ 2 + l x * V x ^ 2)) +
      H * V b ^ 2 + h * V a ^ 2 := by
    have h1 : 0 ≤ ∫ x in a..b, (n x * deriv V x ^ 2 + l x * V x ^ 2) :=
      integral_nonneg hab.le fun x hx ↦
        add_nonneg (mul_nonneg (hn_nonneg x hx) (sq_nonneg _))
                   (mul_nonneg (hl_nonneg x hx) (sq_nonneg _))
    linarith [mul_nonneg hH (sq_nonneg (V b)), mul_nonneg hh (sq_nonneg (V a))]
  nlinarith

/-- **Strict positivity of eigenvalues (§1, §8):**
when `g > 0`, `n > 0`, `l ≥ 0`, `h ≥ 0`, `H ≥ 0`, and at least one of `h > 0` or `H > 0` holds
(as in Steklov's physical cooling bar), every eigenvalue `k` is strictly positive. -/
theorem eigenvalue_pos {a b h H k : ℝ} {g n l V : ℝ → ℝ}
    (hab : a < b)
    (hh : 0 ≤ h) (hH : 0 ≤ H) (hRobin : 0 < h ∨ 0 < H)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_pos : ∀ x ∈ Icc a b, 0 < g x)
    (hn_cont : ContinuousOn n (Icc a b)) (hn_pos : ∀ x ∈ Icc a b, 0 < n x)
    (hl_cont : ContinuousOn l (Icc a b)) (hl_nonneg : ∀ x ∈ Icc a b, 0 ≤ l x)
    (hV : IsSturmLiouvilleEigenfunction a b h H g n l k V)
    (hV_nontriv : ∃ x ∈ Icc a b, V x ≠ 0) :
    0 < k := by
  have hk_nonneg := eigenvalue_nonneg hab hh hH hg_cont hg_pos hn_cont
    (fun x hx ↦ (hn_pos x hx).le) hl_cont hl_nonneg hV hV_nontriv
  refine lt_of_le_of_ne hk_nonneg fun hk0 ↦ ?_
  have hray := rayleigh_energy_identity hab.le hg_cont hn_cont hl_cont hV
  rw [← hk0, zero_mul] at hray
  have hV_cont : ContinuousOn V (Icc a b) :=
    fun x hx ↦ (hV.diff_V x hx).continuousAt.continuousWithinAt
  have hint_nonneg : 0 ≤ ∫ x in a..b, (n x * deriv V x ^ 2 + l x * V x ^ 2) :=
    integral_nonneg hab.le fun x hx ↦
      add_nonneg (mul_nonneg (hn_pos x hx).le (sq_nonneg _))
                 (mul_nonneg (hl_nonneg x hx) (sq_nonneg _))
  have hHb : 0 ≤ H * V b ^ 2 := mul_nonneg hH (sq_nonneg _)
  have hha : 0 ≤ h * V a ^ 2 := mul_nonneg hh (sq_nonneg _)
  have hint_zero : ∫ x in a..b, (n x * deriv V x ^ 2 + l x * V x ^ 2) = 0 := by linarith
  have hHb_zero : H * V b ^ 2 = 0 := by linarith
  have hha_zero : h * V a ^ 2 = 0 := by linarith
  have hvan := eq_zero_on_Icc_of_integral_eq_zero_of_lt hab
    ((hn_cont.mul (hV.cont_V'.pow 2)).add (hl_cont.mul (hV_cont.pow 2)))
    (fun x hx ↦ add_nonneg (mul_nonneg (hn_pos x hx).le (sq_nonneg _))
      (mul_nonneg (hl_nonneg x hx) (sq_nonneg _))) hint_zero
  have hV'_zero : ∀ x ∈ Icc a b, deriv V x = 0 := by
    intro x hx
    have h1 := hvan x hx
    dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at h1
    have h2 : 0 ≤ n x * deriv V x ^ 2 := mul_nonneg (hn_pos x hx).le (sq_nonneg _)
    have h3 : 0 ≤ l x * V x ^ 2 := mul_nonneg (hl_nonneg x hx) (sq_nonneg _)
    have h4 : n x * deriv V x ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h4).resolve_left (hn_pos x hx).ne')
  have hV_const : ∀ x ∈ Icc a b, V x = V a :=
    isConstOn_Icc_of_deriv_eq_zero hV.diff_V hV'_zero
  obtain ⟨x₀, hx₀, hVx₀⟩ := hV_nontriv
  rcases hRobin with hhpos | hHpos
  · have hVa0 : V a = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hha_zero).resolve_left hhpos.ne')
    exact hVx₀ ((hV_const x₀ hx₀).trans hVa0)
  · have hVb0 : V b = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hHb_zero).resolve_left hHpos.ne')
    have hVa0 : V a = 0 := by rw [← hV_const b ⟨hab.le, le_rfl⟩, hVb0]
    exact hVx₀ ((hV_const x₀ hx₀).trans hVa0)

/-- **Vanishing of the weighted Wronskian** for two eigenfunctions with the same eigenvalue `k`:
`n(x)(V₁(x) V₂'(x) - V₂(x) V₁'(x)) = 0` identically on `[a, b]`. -/
theorem wronskian_eq_zero_of_same_eigenvalue {a b h H k : ℝ} {g n l V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsSturmLiouvilleEigenfunction a b h H g n l k V₁)
    (hV₂ : IsSturmLiouvilleEigenfunction a b h H g n l k V₂) :
    ∀ x ∈ Icc a b, n x * (V₁ x * deriv V₂ x - V₂ x * deriv V₁ x) = 0 := by
  let W : ℝ → ℝ := fun y ↦ V₁ y * (n y * deriv V₂ y) - V₂ y * (n y * deriv V₁ y)
  have hW_deriv : ∀ x ∈ Icc a b, HasDerivAt W 0 x := by
    intro x hx
    have h1 := (hV₁.diff_V x hx).hasDerivAt.mul (hV₂.diff_flux x hx).hasDerivAt
    have h2 := (hV₂.diff_V x hx).hasDerivAt.mul (hV₁.diff_flux x hx).hasDerivAt
    convert h1.sub h2 using 1
    have hode₁ := hV₁.ode x hx
    have hode₂ := hV₂.ode x hx
    linear_combination -(V₁ x * hode₂ - V₂ x * hode₁)
  have hW_const : ∀ x ∈ Icc a b, W x = W a :=
    isConstOn_Icc_of_deriv_eq_zero
      (fun y hy ↦ (hW_deriv y hy).differentiableAt)
      (fun y hy ↦ (hW_deriv y hy).deriv)
  have hWa : W a = 0 := by
    dsimp only [W]
    linear_combination V₁ a * hV₂.bc_left - V₂ a * hV₁.bc_left
  intro x hx
  have hWx := (hW_const x hx).trans hWa
  dsimp only [W] at hWx
  linarith

/-- **Simplicity of every Sturm–Liouville eigenvalue (§7, §8):**
any two eigenfunctions `V₁, V₂` of (4)–(5) with the same eigenvalue `k` (with `V₁` nontrivial on
`[a, b]`, `n > 0`, and `g, n, l` continuous) are linearly dependent: `V₂ = c · V₁` on `[a, b]`. -/
theorem eigenvalue_simple {a b h H k : ℝ} {g n l V₁ V₂ : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b))
    (hn : ContinuousOn n (Icc a b)) (hn_pos : ∀ x ∈ Icc a b, 0 < n x)
    (hl : ContinuousOn l (Icc a b))
    (hV₁ : IsSturmLiouvilleEigenfunction a b h H g n l k V₁)
    (hV₂ : IsSturmLiouvilleEigenfunction a b h H g n l k V₂)
    (hV₁_nontriv : ∃ x ∈ Icc a b, V₁ x ≠ 0) :
    ∃ c : ℝ, ∀ x ∈ Icc a b, V₂ x = c * V₁ x := by
  have hcoeff_cont : ContinuousOn (fun y ↦ |1 / n y + l y - g y * k|) (Icc a b) :=
    (((continuousOn_const.div hn fun y hy ↦ (hn_pos y hy).ne').add hl).sub
      (hg.mul continuousOn_const)).abs
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcoeff_cont
  -- Any linear combination `u = α V₁ + β V₂` vanishing at `a` vanishes identically on `[a, b]`.
  have hcomb_zero : ∀ α β : ℝ, α * V₁ a + β * V₂ a = 0 →
      ∀ x ∈ Icc a b, α * V₁ x + β * V₂ x = 0 := by
    intro α β hua
    let u : ℝ → ℝ := fun y ↦ α * V₁ y + β * V₂ y
    let F : ℝ → ℝ := fun y ↦ α * (n y * deriv V₁ y) + β * (n y * deriv V₂ y)
    let E : ℝ → ℝ := fun y ↦ u y ^ 2 + F y ^ 2
    have hu_deriv : ∀ y ∈ Icc a b, HasDerivAt u (F y / n y) y := by
      intro y hy
      have hd := ((hV₁.diff_V y hy).hasDerivAt.const_mul α).add
        ((hV₂.diff_V y hy).hasDerivAt.const_mul β)
      convert hd using 1
      dsimp only [F]
      have hny : n y ≠ 0 := (hn_pos y hy).ne'
      field_simp [hny]
    have hF_deriv : ∀ y ∈ Icc a b, HasDerivAt F ((l y - g y * k) * u y) y := by
      intro y hy
      have hd := ((hV₁.diff_flux y hy).hasDerivAt.const_mul α).add
        ((hV₂.diff_flux y hy).hasDerivAt.const_mul β)
      convert hd using 1
      dsimp only [u]
      linear_combination -(α * hV₁.ode y hy + β * hV₂.ode y hy)
    have hE_deriv : ∀ y ∈ Icc a b,
        HasDerivAt E (2 * (1 / n y + l y - g y * k) * u y * F y) y := by
      intro y hy
      have h1 : HasDerivAt (fun t ↦ u t ^ 2) (2 * u y * (F y / n y)) y := by
        simpa [pow_one] using (hu_deriv y hy).fun_pow 2
      have h2 : HasDerivAt (fun t ↦ F t ^ 2) (2 * F y * ((l y - g y * k) * u y)) y := by
        simpa [pow_one] using (hF_deriv y hy).fun_pow 2
      convert h1.add h2 using 1
      ring
    have hE_bound : ∀ y ∈ Icc a b, deriv E y ≤ C * E y := by
      intro y hy
      rw [(hE_deriv y hy).deriv]
      set γ := 1 / n y + l y - g y * k
      have hγ : |γ| ≤ C := by
        have h := hC y hy
        simpa [γ, Real.norm_eq_abs, abs_abs] using h
      have h2ab : 2 * |u y| * |F y| ≤ u y ^ 2 + F y ^ 2 := by
        nlinarith [sq_nonneg (|u y| - |F y|), sq_abs (u y), sq_abs (F y)]
      have habs : 2 * γ * u y * F y ≤ |γ| * (2 * |u y| * |F y|) := by
        calc 2 * γ * u y * F y ≤ |2 * γ * u y * F y| := le_abs_self _
          _ = |γ| * (2 * |u y| * |F y|) := by simp only [abs_mul, abs_two]; ring
      exact (habs.trans (mul_le_mul_of_nonneg_left h2ab (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_right hγ (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hEa : E a = 0 := by
      have hFa : F a = 0 := by
        dsimp only [F]
        linear_combination α * hV₁.bc_left + β * hV₂.bc_left + h * hua
      dsimp only [E, u]
      rw [hua, hFa]; ring
    have hE0 := eq_zero_of_deriv_le_mul
      (fun y _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun y hy ↦ (hE_deriv y hy).differentiableAt)
      hE_bound hEa
    intro x hx
    have hEx := hE0 x hx
    dsimp only [E, u] at hEx
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (α * V₁ x + β * V₂ x), sq_nonneg (F x)])
  have hV₁a : V₁ a ≠ 0 := by
    intro h0
    obtain ⟨x₀, hx₀, hne⟩ := hV₁_nontriv
    have hzero : V₁ x₀ = 0 := by
      simpa only [one_mul, zero_mul, add_zero] using hcomb_zero 1 0 (by simp [h0]) x₀ hx₀
    exact hne hzero
  refine ⟨V₂ a / V₁ a, fun x hx ↦ ?_⟩
  have hzero := hcomb_zero (-(V₂ a / V₁ a)) 1 (by field_simp [hV₁a]; ring) x hx
  linarith

/-! ### Part III: Schwarz constants and monotonicity of Schwarz quotients (§§4–5) -/

/-- A sequence of Steklov iterates `v : ℕ → ℝ → ℝ` satisfying Eqs. (14)–(15) on `[a, b]`:
`v_{m+1}'' - q v_{m+1} + p v_m = 0`, `v_m'(a) - h v_m(a) = 0`, `v_m'(b) + H v_m(b) = 0`. -/
structure IsSteklovIterateSeq (a b h H : ℝ) (p q : ℝ → ℝ) (v : ℕ → ℝ → ℝ) : Prop where
  diff_v : ∀ m, ∀ x ∈ Icc a b, DifferentiableAt ℝ (v m) x
  diff_v' : ∀ m, ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv (v m)) x
  cont_v' : ∀ m, ContinuousOn (deriv (v m)) (Icc a b)
  cont_v'' : ∀ m, ContinuousOn (deriv (deriv (v m))) (Icc a b)
  bc_left : ∀ m, deriv (v m) a - h * v m a = 0
  bc_right : ∀ m, deriv (v m) b + H * v m b = 0
  recurrence : ∀ m, ∀ x ∈ Icc a b,
    deriv (deriv (v (m + 1))) x - q x * v (m + 1) x + p x * v m x = 0

/-- Steklov's Schwarz integral `W_{m,n} = ∫_a^b p v_m v_n dx` (§4, p. 286). -/
noncomputable def schwarzConst (a b : ℝ) (p : ℝ → ℝ) (v : ℕ → ℝ → ℝ) (m n : ℕ) : ℝ :=
  ∫ x in a..b, p x * v m x * v n x

/-- **§4, Eq. (16) (single step):** `W_{m, n+1} = W_{m+1, n}`. -/
lemma schwarz_constant_step {a b h H : ℝ} {p q : ℝ → ℝ} {v : ℕ → ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b))
    (hv : IsSteklovIterateSeq a b h H p q v) (m n : ℕ) :
    schwarzConst a b p v m (n + 1) = schwarzConst a b p v (m + 1) n := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hcont : ∀ j, ContinuousOn (v j) (Icc a b) := fun j x hx ↦
    (hv.diff_v j x hx).continuousAt.continuousWithinAt
  have h1mul : ∀ j, (fun y ↦ (1 : ℝ) * deriv (v j) y) = deriv (v j) := fun j ↦ by
    funext y; exact one_mul _
  have hint : IntervalIntegrable
      (fun x ↦ v (m + 1) x * deriv (fun y ↦ (1 : ℝ) * deriv (v (n + 1)) y) x -
               v (n + 1) x * deriv (fun y ↦ (1 : ℝ) * deriv (v (m + 1)) y) x) volume a b := by
    simp_rw [h1mul]
    exact (((hcont (m + 1)).mul (hv.cont_v'' (n + 1))).sub
      ((hcont (n + 1)).mul (hv.cont_v'' (m + 1)))).intervalIntegrable_of_Icc hab
  have hlag := lagrange_green_robin_eq_zero (n := fun _ ↦ (1 : ℝ))
    (huIcc ▸ hv.diff_v (m + 1)) (huIcc ▸ hv.diff_v (n + 1))
    (by simp_rw [h1mul]; exact huIcc ▸ hv.diff_v' (m + 1))
    (by simp_rw [h1mul]; exact huIcc ▸ hv.diff_v' (n + 1))
    hint
    (by simpa using hv.bc_left (m + 1)) (by simpa using hv.bc_right (m + 1))
    (by simpa using hv.bc_left (n + 1)) (by simpa using hv.bc_right (n + 1))
  have hcongr : EqOn
      (fun x ↦ v (m + 1) x * deriv (fun y ↦ (1 : ℝ) * deriv (v (n + 1)) y) x -
               v (n + 1) x * deriv (fun y ↦ (1 : ℝ) * deriv (v (m + 1)) y) x)
      (fun x ↦ p x * v m x * v (n + 1) x - p x * v (m + 1) x * v n x) (uIcc a b) := by
    intro x hx
    rw [huIcc] at hx
    simp_rw [h1mul]
    have hm := hv.recurrence m x hx
    have hn := hv.recurrence n x hx
    linear_combination v (m + 1) x * hn - v (n + 1) x * hm
  rw [intervalIntegral.integral_congr hcongr] at hlag
  have hint1 : IntervalIntegrable (fun x ↦ p x * v m x * v (n + 1) x) volume a b :=
    ((hp.mul (hcont m)).mul (hcont (n + 1))).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun x ↦ p x * v (m + 1) x * v n x) volume a b :=
    ((hp.mul (hcont (m + 1))).mul (hcont n)).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_sub hint1 hint2] at hlag
  exact sub_eq_zero.mp hlag

/-- **§4, Eq. (16) — Shift invariance of Steklov's Schwarz constants:**
`W_{m, n} = W_{m + s, n - s}` for all `s ≤ n`. -/
theorem schwarz_constant_shift {a b h H : ℝ} {p q : ℝ → ℝ} {v : ℕ → ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b))
    (hv : IsSteklovIterateSeq a b h H p q v) (m n s : ℕ) (hs : s ≤ n) :
    schwarzConst a b p v m n = schwarzConst a b p v (m + s) (n - s) := by
  induction s generalizing m n with
  | zero => simp
  | succ s ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hs
    have hstep := schwarz_constant_step hab hp hv m (s + n')
    have hsub : s + 1 + n' - (s + 1) = n' := by omega
    have hsub2 : s + n' - s = n' := by omega
    have hih := ih (m + 1) (s + n') (Nat.le_add_right s n')
    rw [hsub]
    rw [show s + 1 + n' = (s + n') + 1 by omega, hstep, hih, hsub2,
      show m + 1 + s = m + (s + 1) by omega]

/-- **§4, Eq. (18') — Positivity identity for odd-index Schwarz constants:**
`W_{s, s+1} = ∫_a^b ((v_{s+1}')² + q v_{s+1}²) dx + H v_{s+1}(b)² + h v_{s+1}(a)²`. -/
theorem schwarz_constant_odd_identity {a b h H : ℝ} {p q : ℝ → ℝ} {v : ℕ → ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hv : IsSteklovIterateSeq a b h H p q v) (s : ℕ) :
    schwarzConst a b p v s (s + 1) =
      (∫ x in a..b, (deriv (v (s + 1)) x ^ 2 + q x * v (s + 1) x ^ 2)) +
        H * v (s + 1) b ^ 2 + h * v (s + 1) a ^ 2 := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hcont : ∀ j, ContinuousOn (v j) (Icc a b) := fun j x hx ↦
    (hv.diff_v j x hx).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y ↦ v (s + 1) y * deriv (v (s + 1)) y)
        (deriv (v (s + 1)) x ^ 2 + v (s + 1) x * deriv (deriv (v (s + 1))) x) x := by
    intro x hx
    rw [huIcc] at hx
    convert (hv.diff_v (s + 1) x hx).hasDerivAt.mul (hv.diff_v' (s + 1) x hx).hasDerivAt using 1
    ring
  have hint : IntervalIntegrable
      (fun x ↦ deriv (v (s + 1)) x ^ 2 + v (s + 1) x * deriv (deriv (v (s + 1))) x) volume a b :=
    (((hv.cont_v' (s + 1)).pow 2).add
      ((hcont (s + 1)).mul (hv.cont_v'' (s + 1)))).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hcongr : EqOn
      (fun x ↦ deriv (v (s + 1)) x ^ 2 + v (s + 1) x * deriv (deriv (v (s + 1))) x)
      (fun x ↦ (deriv (v (s + 1)) x ^ 2 + q x * v (s + 1) x ^ 2) -
               p x * v s x * v (s + 1) x) (uIcc a b) := by
    intro x hx
    rw [huIcc] at hx
    linear_combination v (s + 1) x * hv.recurrence s x hx
  rw [intervalIntegral.integral_congr hcongr] at hftc
  have hint1 : IntervalIntegrable
      (fun x ↦ deriv (v (s + 1)) x ^ 2 + q x * v (s + 1) x ^ 2) volume a b :=
    (((hv.cont_v' (s + 1)).pow 2).add
      (hq.mul ((hcont (s + 1)).pow 2))).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun x ↦ p x * v s x * v (s + 1) x) volume a b :=
    ((hp.mul (hcont s)).mul (hcont (s + 1))).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  unfold schwarzConst
  linear_combination -hftc - v (s + 1) b * hv.bc_right (s + 1) + v (s + 1) a * hv.bc_left (s + 1)

/-- **§5, Eq. (20) — Steklov's Schwarz-quotient inequality:**
`W_{s+1, s+1}² ≤ W_{s, s} · W_{s+2, s+2}` (i.e., `W_{2s+2}² ≤ W_{2s} W_{2s+4}`), so the ratios
`√W_{2s+2} / √W_{2s}` are nondecreasing in `s`. -/
theorem schwarz_quotient_mono {a b h H : ℝ} {p q : ℝ → ℝ} {v : ℕ → ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hp_nonneg : ∀ x ∈ Icc a b, 0 ≤ p x)
    (hv : IsSteklovIterateSeq a b h H p q v) (s : ℕ) :
    schwarzConst a b p v (s + 1) (s + 1) ^ 2 ≤
      schwarzConst a b p v s s * schwarzConst a b p v (s + 2) (s + 2) := by
  have hshift : schwarzConst a b p v (s + 1) (s + 1) = schwarzConst a b p v s (s + 2) :=
    (schwarz_constant_step hab hp hv s (s + 1)).symm
  rw [hshift]
  have hcont : ∀ j, ContinuousOn (v j) (Icc a b) := fun j x hx ↦
    (hv.diff_v j x hx).continuousAt.continuousWithinAt
  have hsq : ∀ j, schwarzConst a b p v j j = ∫ x in a..b, p x * v j x ^ 2 := fun j ↦ by
    unfold schwarzConst; congr 1; funext x; ring
  rw [hsq s, hsq (s + 2)]
  exact integral_weighted_cauchy_schwarz hab hp_nonneg
    ((hp.mul ((hcont s).pow 2)).intervalIntegrable_of_Icc hab)
    ((hp.mul ((hcont (s + 2)).pow 2)).intervalIntegrable_of_Icc hab)
    (((hp.mul (hcont s)).mul (hcont (s + 2))).intervalIntegrable_of_Icc hab)

/-! ### Part IV: Sharp Poincaré–Wirtinger inequalities and eigenvalue growth (§§10–12, §14) -/

/-- **§10, Eq. (30) — Picard's identity:**
`(V u' - V' u)² / V² + (u² V' / V)' - (u² / V)(V'' + k² V) = u'² - k² u²`. -/
theorem picard_identity {x k u' V' V'' : ℝ} {u V V_deriv : ℝ → ℝ}
    (hVx : V x ≠ 0) (hV'_eq : V_deriv x = V')
    (hu : HasDerivAt u u' x) (hV : HasDerivAt V V' x) (hV' : HasDerivAt V_deriv V'' x) :
    (V x * u' - V' * u x) ^ 2 / V x ^ 2 +
      deriv (fun y ↦ u y ^ 2 * V_deriv y / V y) x -
      u x ^ 2 / V x * (V'' + k ^ 2 * V x) =
      u' ^ 2 - k ^ 2 * u x ^ 2 := by
  have hu2 : HasDerivAt (fun y ↦ u y ^ 2) (2 * u x * u') x := by
    simpa [pow_one] using hu.fun_pow 2
  have hnum : HasDerivAt (fun y ↦ u y ^ 2 * V_deriv y)
      ((2 * u x * u') * V_deriv x + u x ^ 2 * V'') x := hu2.mul hV'
  have hquot : HasDerivAt (fun y ↦ u y ^ 2 * V_deriv y / V y)
      ((((2 * u x * u') * V_deriv x + u x ^ 2 * V'') * V x -
        (u x ^ 2 * V_deriv x) * V') / V x ^ 2) x := hnum.div hV hVx
  rw [hquot.deriv, hV'_eq]
  field_simp [hVx]
  ring

/-- **§10, Théorème — Sharp Dirichlet Poincaré inequality (Steklov's Picard-identity proof):**
for any `C¹` function `u` on `[a, b]` (`a < b`) vanishing at `a` and `b`,
`(π / (b - a))² ∫_a^b u² dx ≤ ∫_a^b u'² dx`. -/
theorem poincare_dirichlet {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu_diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ u x)
    (hu'_cont : ContinuousOn (deriv u) (Icc a b))
    (hua : u a = 0) (hub : u b = 0) :
    (π / (b - a)) ^ 2 * ∫ x in a..b, u x ^ 2 ≤ ∫ x in a..b, deriv u x ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hu_cont : ContinuousOn u (Icc a b) := fun x hx ↦
    (hu_diff x hx).continuousAt.continuousWithinAt
  have hbound : ∀ k : ℝ, 0 < k → k < π / (b - a) →
      k ^ 2 * ∫ x in a..b, u x ^ 2 ≤ ∫ x in a..b, deriv u x ^ 2 := by
    intro k hk_pos hk_lt
    have hkba_pos : 0 < k * (b - a) := mul_pos hk_pos hba
    have hkba_lt : k * (b - a) < π := (lt_div_iff₀ hba).mp hk_lt
    have hsin_pos : 0 < sin (k * (b - a)) := sin_pos_of_pos_of_lt_pi hkba_pos hkba_lt
    let V : ℝ → ℝ := fun x ↦ (sin (k * (b - x)) - sin (k * (a - x))) / sin (k * (b - a))
    let V' : ℝ → ℝ := fun x ↦ (-k * cos (k * (b - x)) + k * cos (k * (a - x))) / sin (k * (b - a))
    have hV_pos : ∀ x ∈ Icc a b, 0 < V x := by
      intro x hx
      dsimp only [V]
      refine div_pos ?_ hsin_pos
      have hrewrite : sin (k * (b - x)) - sin (k * (a - x)) =
          sin (k * (b - x)) + sin (k * (x - a)) := by
        have hneg : k * (a - x) = -(k * (x - a)) := by ring
        rw [hneg, sin_neg]; ring
      rw [hrewrite]
      have h1_nn : 0 ≤ k * (b - x) := mul_nonneg hk_pos.le (sub_nonneg.mpr hx.2)
      have h1_lt : k * (b - x) < π :=
        (mul_le_mul_of_nonneg_left (by linarith [hx.1]) hk_pos.le).trans_lt hkba_lt
      have h2_nn : 0 ≤ k * (x - a) := mul_nonneg hk_pos.le (sub_nonneg.mpr hx.1)
      have h2_lt : k * (x - a) < π :=
        (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hk_pos.le).trans_lt hkba_lt
      have hs1 : 0 ≤ sin (k * (b - x)) := sin_nonneg_of_nonneg_of_le_pi h1_nn h1_lt.le
      have hs2 : 0 ≤ sin (k * (x - a)) := sin_nonneg_of_nonneg_of_le_pi h2_nn h2_lt.le
      by_cases hxa : a < x
      · exact add_pos_of_nonneg_of_pos hs1
          (sin_pos_of_pos_of_lt_pi (mul_pos hk_pos (sub_pos.mpr hxa)) h2_lt)
      · have hxb : x < b := lt_of_le_of_lt (not_lt.mp hxa) hab
        exact add_pos_of_pos_of_nonneg
          (sin_pos_of_pos_of_lt_pi (mul_pos hk_pos (sub_pos.mpr hxb)) h1_lt) hs2
    have hV_deriv : ∀ x : ℝ, HasDerivAt V (V' x) x := by
      intro x
      have h1 : HasDerivAt (fun y ↦ k * (b - y)) (-k) x := by
        simpa using ((hasDerivAt_id x).const_sub b).const_mul k
      have h2 : HasDerivAt (fun y ↦ k * (a - y)) (-k) x := by
        simpa using ((hasDerivAt_id x).const_sub a).const_mul k
      have hsub := (h1.sin.sub h2.sin).div_const (sin (k * (b - a)))
      convert hsub using 1
      dsimp only [V']; ring
    have hV'_deriv : ∀ x : ℝ, HasDerivAt V' (-k ^ 2 * V x) x := by
      intro x
      have h1 : HasDerivAt (fun y ↦ k * (b - y)) (-k) x := by
        simpa using ((hasDerivAt_id x).const_sub b).const_mul k
      have h2 : HasDerivAt (fun y ↦ k * (a - y)) (-k) x := by
        simpa using ((hasDerivAt_id x).const_sub a).const_mul k
      have hcomb := ((h1.cos.const_mul (-k)).add (h2.cos.const_mul k)).div_const (sin (k * (b - a)))
      convert hcomb using 1
      dsimp only [V]; ring
    have hV_cont : Continuous V := by
      dsimp only [V]; fun_prop
    have hV'_cont : Continuous V' := by
      dsimp only [V']; fun_prop
    have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
    have hpic : ∀ x ∈ uIcc a b,
        HasDerivAt (fun y ↦ u y ^ 2 * V' y / V y)
          (deriv u x ^ 2 - k ^ 2 * u x ^ 2 - (V x * deriv u x - V' x * u x) ^ 2 / V x ^ 2) x := by
      intro x hx
      rw [huIcc] at hx
      have hVx : V x ≠ 0 := (hV_pos x hx).ne'
      have hq : HasDerivAt (fun y ↦ u y ^ 2 * V' y / V y)
          ((((2 * u x * deriv u x) * V' x + u x ^ 2 * (-k ^ 2 * V x)) * V x -
            (u x ^ 2 * V' x) * V' x) / V x ^ 2) x :=
        (((by simpa [pow_one] using (hu_diff x hx).hasDerivAt.fun_pow 2 :
            HasDerivAt (fun y ↦ u y ^ 2) (2 * u x * deriv u x) x).mul (hV'_deriv x)).div
          (hV_deriv x) hVx)
      convert hq using 1
      field_simp [hVx]
      ring
    have hint_sq : IntervalIntegrable
        (fun x ↦ (V x * deriv u x - V' x * u x) ^ 2 / V x ^ 2) volume a b := by
      have hc : ContinuousOn (fun x ↦ (V x * deriv u x - V' x * u x) ^ 2 / V x ^ 2) (Icc a b) :=
        (((hV_cont.continuousOn.mul hu'_cont).sub (hV'_cont.continuousOn.mul hu_cont)).pow 2).div
          (hV_cont.continuousOn.pow 2) (fun x hx ↦ pow_ne_zero 2 (hV_pos x hx).ne')
      exact hc.intervalIntegrable_of_Icc hab.le
    have hint_u2 : IntervalIntegrable (fun x ↦ k ^ 2 * u x ^ 2) volume a b :=
      ((hu_cont.pow 2).intervalIntegrable_of_Icc hab.le).const_mul (k ^ 2)
    have hint_du2 : IntervalIntegrable (fun x ↦ deriv u x ^ 2) volume a b :=
      (hu'_cont.pow 2).intervalIntegrable_of_Icc hab.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hpic
      ((hint_du2.sub hint_u2).sub hint_sq)
    simp only [hua, hub, zero_pow two_ne_zero, zero_mul, zero_div, sub_self] at hftc
    rw [intervalIntegral.integral_sub (hint_du2.sub hint_u2) hint_sq,
      intervalIntegral.integral_sub hint_du2 hint_u2,
      intervalIntegral.integral_const_mul] at hftc
    have hnonneg : 0 ≤ ∫ x in a..b, (V x * deriv u x - V' x * u x) ^ 2 / V x ^ 2 :=
      integral_nonneg hab.le fun x _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  -- Pass to the limit `k ↑ π / (b - a)`.
  by_contra hlt
  push Not at hlt
  set I0 := ∫ x in a..b, u x ^ 2
  set I1 := ∫ x in a..b, deriv u x ^ 2
  have hI0_nonneg : 0 ≤ I0 := integral_nonneg hab.le fun x _ ↦ sq_nonneg _
  have hI1_nonneg : 0 ≤ I1 := integral_nonneg hab.le fun x _ ↦ sq_nonneg _
  have hI0_pos : 0 < I0 := by
    refine lt_of_le_of_ne hI0_nonneg fun h0 ↦ ?_
    rw [← h0, mul_zero] at hlt
    linarith
  have hratio_lt : I1 / I0 < (π / (b - a)) ^ 2 := (div_lt_iff₀ hI0_pos).mpr hlt
  set K := π / (b - a)
  have hK_pos : 0 < K := div_pos pi_pos hba
  have hsqrt_lt : Real.sqrt (I1 / I0) < K := by
    rw [Real.sqrt_lt' hK_pos]
    exact hratio_lt
  set k := (max 0 (Real.sqrt (I1 / I0)) + K) / 2 with hk_def
  have hk_pos : 0 < k := by
    have : 0 ≤ max 0 (Real.sqrt (I1 / I0)) := le_max_left _ _
    linarith
  have hk_lt : k < K := by
    have : max 0 (Real.sqrt (I1 / I0)) < K := max_lt hK_pos hsqrt_lt
    linarith
  have hk_gt : Real.sqrt (I1 / I0) < k := by
    have h1 : Real.sqrt (I1 / I0) ≤ max 0 (Real.sqrt (I1 / I0)) := le_max_right _ _
    linarith
  have hk2_gt : I1 / I0 < k ^ 2 := by
    have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hk_gt
    rw [Real.mul_self_sqrt (div_nonneg hI1_nonneg hI0_pos.le)] at hsq
    linarith
  have hcontra := hbound k hk_pos hk_lt
  have h1 : k ^ 2 ≤ I1 / I0 := (le_div_iff₀ hI0_pos).mpr hcontra
  linarith

/-- **§10, Sharpness of the Dirichlet Poincaré constant:**
the lower bound `π² / (b - a)²` is attained by `u(x) = sin(π(x - a)/(b - a))`. -/
theorem poincare_dirichlet_sharp {a b : ℝ} (hab : a < b) :
    sin (π * (a - a) / (b - a)) = 0 ∧
    sin (π * (b - a) / (b - a)) = 0 ∧
    (0 < ∫ x in a..b, sin (π * (x - a) / (b - a)) ^ 2) ∧
    ∫ x in a..b, deriv (fun y ↦ sin (π * (y - a) / (b - a))) x ^ 2 =
      (π / (b - a)) ^ 2 * ∫ x in a..b, sin (π * (x - a) / (b - a)) ^ 2 := by
  set u : ℝ → ℝ := fun x ↦ sin (π * (x - a) / (b - a))
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  set ω := π / (b - a)
  have hu_eq : ∀ x, u x = sin (ω * (x - a)) := fun x ↦ by dsimp only [u, ω]; ring_nf
  have hua : u a = 0 := by simp [hu_eq]
  have hub : u b = 0 := by
    rw [hu_eq]
    have : ω * (b - a) = π := by dsimp only [ω]; field_simp [hba]
    rw [this, sin_pi]
  have hu_deriv : ∀ x, HasDerivAt u (ω * cos (ω * (x - a))) x := by
    intro x
    have h1 : HasDerivAt (fun y ↦ ω * (y - a)) ω x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul ω
    have h2 : HasDerivAt (fun y ↦ sin (ω * (y - a))) (cos (ω * (x - a)) * ω) x := h1.sin
    have heq : u = fun y ↦ sin (ω * (y - a)) := funext hu_eq
    rw [heq]; convert h2 using 1; ring
  have hu'_eq : ∀ x, deriv u x = ω * cos (ω * (x - a)) := fun x ↦ (hu_deriv x).deriv
  have hu'_deriv : ∀ x, HasDerivAt (deriv u) (-ω ^ 2 * u x) x := by
    intro x
    have h1 : HasDerivAt (fun y ↦ ω * (y - a)) ω x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul ω
    have h2 : HasDerivAt (fun y ↦ ω * cos (ω * (y - a))) (ω * (-sin (ω * (x - a)) * ω)) x :=
      h1.cos.const_mul ω
    rw [show deriv u = fun y ↦ ω * cos (ω * (y - a)) from funext hu'_eq]
    convert h2 using 1
    rw [hu_eq x]; ring
  have hpos : 0 < ∫ x in a..b, u x ^ 2 := by
    have hnn : 0 ≤ ∫ x in a..b, u x ^ 2 := integral_nonneg hab.le fun x _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hc : Continuous u := by rw [show u = fun y ↦ sin (ω * (y - a)) from funext hu_eq]; fun_prop
    have hmid_mem : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hvan := eq_zero_on_Icc_of_integral_eq_zero_of_lt hab (hc.continuousOn.pow 2)
      (fun x _ ↦ sq_nonneg _) h0.symm ((a + b) / 2) hmid_mem
    have hmid_val : u ((a + b) / 2) = 1 := by
      rw [hu_eq]
      have : ω * ((a + b) / 2 - a) = π / 2 := by dsimp only [ω]; field_simp [hba]; ring
      rw [this, sin_pi_div_two]
    dsimp only [Pi.pow_apply] at hvan
    rw [hmid_val] at hvan
    norm_num at hvan
  refine ⟨hua, hub, hpos, ?_⟩
  have hprod : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y ↦ u y * deriv u y) (deriv u x ^ 2 - ω ^ 2 * u x ^ 2) x := by
    intro x _
    convert (hu_deriv x).mul (hu'_deriv x) using 1
    rw [hu'_eq x]; ring
  have hc_u : Continuous u := by rw [show u = fun y ↦ sin (ω * (y - a)) from funext hu_eq]; fun_prop
  have hc_u' : Continuous (deriv u) := by
    rw [show deriv u = fun y ↦ ω * cos (ω * (y - a)) from funext hu'_eq]; fun_prop
  have hint1 : IntervalIntegrable (fun x ↦ deriv u x ^ 2) volume a b :=
    (hc_u'.pow 2).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun x ↦ ω ^ 2 * u x ^ 2) volume a b :=
    ((hc_u.pow 2).intervalIntegrable a b).const_mul (ω ^ 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.sub hint2)
  simp only [hua, hub, zero_mul, sub_self] at hftc
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  linarith

/-- **§11, Théorème — Steklov's sharp mean-zero Poincaré–Wirtinger inequality:**
for any `C¹` function `u` on `[a, b]` (`a < b`) with `∫_a^b u(x) dx = 0`,
`(π / (b - a))² ∫_a^b u² dx ≤ ∫_a^b u'² dx`. -/
theorem poincare_mean_zero {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu_diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ u x)
    (hu'_cont : ContinuousOn (deriv u) (Icc a b))
    (hmean : ∫ x in a..b, u x = 0) :
    (π / (b - a)) ^ 2 * ∫ x in a..b, u x ^ 2 ≤ ∫ x in a..b, deriv u x ^ 2 := by
  have hu_cont : ContinuousOn u (Icc a b) := fun x hx ↦
    (hu_diff x hx).continuousAt.continuousWithinAt
  -- Clamp `u` outside `[a, b]` so the antiderivative `w(x) = ∫_a^x u_ext` is `C¹` on all of `ℝ`.
  let clamp : ℝ → ℝ := fun x ↦ max a (min b x)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Icc a b := fun x ↦
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ x ∈ Icc a b, clamp x = x := fun x hx ↦ by
    dsimp only [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
  let u_ext : ℝ → ℝ := fun x ↦ u (clamp x)
  have hu_ext_cont : Continuous u_ext :=
    hu_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  let w : ℝ → ℝ := fun x ↦ ∫ t in a..x, u_ext t
  have hw_deriv : ∀ x : ℝ, HasDerivAt w (u_ext x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right
      (hu_ext_cont.intervalIntegrable a x)
      (hu_ext_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hu_ext_cont.continuousAt
  have hw'_eq : ∀ x ∈ Icc a b, deriv w x = u x := fun x hx ↦ by
    rw [(hw_deriv x).deriv]; exact congr_arg u (hclamp_eq x hx)
  have hwa : w a = 0 := intervalIntegral.integral_same
  have hwb : w b = 0 := by
    dsimp only [w]
    have hcongr : EqOn u_ext u (uIcc a b) := by
      intro x hx; rw [uIcc_of_le hab.le] at hx; exact congr_arg u (hclamp_eq x hx)
    rw [intervalIntegral.integral_congr hcongr, hmean]
  have hw_dirichlet : (π / (b - a)) ^ 2 * ∫ x in a..b, w x ^ 2 ≤ ∫ x in a..b, deriv w x ^ 2 :=
    poincare_dirichlet hab
      (fun x _ ↦ (hw_deriv x).differentiableAt)
      (hu_cont.congr fun x hx ↦ hw'_eq x hx)
      hwa hwb
  have hdw_sq : ∫ x in a..b, deriv w x ^ 2 = ∫ x in a..b, u x ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hab.le] at hx; rw [hw'_eq x hx]
  rw [hdw_sq] at hw_dirichlet
  -- Integration by parts: `∫_a^b u² = - ∫_a^b w u'`.
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hwu_deriv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y ↦ w y * u y) (u x ^ 2 + w x * deriv u x) x := by
    intro x hx
    rw [huIcc] at hx
    have h1 := (hw_deriv x).mul (hu_diff x hx).hasDerivAt
    convert h1 using 1
    rw [show u_ext x = u x from congr_arg u (hclamp_eq x hx)]
    ring
  have hw_cont : Continuous w := fun_prop_aux_w hw_deriv
  have hint_u2 : IntervalIntegrable (fun x ↦ u x ^ 2) volume a b :=
    (hu_cont.pow 2).intervalIntegrable_of_Icc hab.le
  have hint_wu' : IntervalIntegrable (fun x ↦ w x * deriv u x) volume a b :=
    (hw_cont.continuousOn.mul hu'_cont).intervalIntegrable_of_Icc hab.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hwu_deriv (hint_u2.add hint_wu')
  rw [hwa, hwb, zero_mul, zero_mul, sub_self,
    intervalIntegral.integral_add hint_u2 hint_wu'] at hftc
  have hibp : ∫ x in a..b, u x ^ 2 = -(∫ x in a..b, w x * deriv u x) := by linarith
  -- Cauchy–Schwarz: `(∫ u²)² = (∫ w u')² ≤ (∫ w²)(∫ u'²)`.
  have hcs : (∫ x in a..b, (1 : ℝ) * w x * deriv u x) ^ 2 ≤
      (∫ x in a..b, (1 : ℝ) * w x ^ 2) * (∫ x in a..b, (1 : ℝ) * deriv u x ^ 2) :=
    integral_weighted_cauchy_schwarz hab.le (fun _ _ ↦ zero_le_one)
      (by
        simpa [one_mul] using
          ((hw_cont.continuousOn.fun_pow 2).intervalIntegrable_of_Icc hab.le))
      (by
        simpa [one_mul] using
          ((hu'_cont.fun_pow 2).intervalIntegrable_of_Icc hab.le))
      (by simpa using hint_wu')
  simp only [one_mul] at hcs
  have hcs' : (∫ x in a..b, u x ^ 2) ^ 2 ≤
      (∫ x in a..b, w x ^ 2) * (∫ x in a..b, deriv u x ^ 2) := by
    rw [hibp, neg_sq]; exact hcs
  have hI0_nn : 0 ≤ ∫ x in a..b, u x ^ 2 := integral_nonneg hab.le fun x _ ↦ sq_nonneg _
  have hI1_nn : 0 ≤ ∫ x in a..b, deriv u x ^ 2 := integral_nonneg hab.le fun x _ ↦ sq_nonneg _
  by_cases hI0 : ∫ x in a..b, u x ^ 2 = 0
  · rw [hI0, mul_zero]; exact hI1_nn
  · have hI0_pos : 0 < ∫ x in a..b, u x ^ 2 := lt_of_le_of_ne hI0_nn (Ne.symm hI0)
    have hmul : (π / (b - a)) ^ 2 * (∫ x in a..b, u x ^ 2) ^ 2 ≤
        (∫ x in a..b, u x ^ 2) * (∫ x in a..b, deriv u x ^ 2) := by
      calc (π / (b - a)) ^ 2 * (∫ x in a..b, u x ^ 2) ^ 2
          ≤ (π / (b - a)) ^ 2 * ((∫ x in a..b, w x ^ 2) * (∫ x in a..b, deriv u x ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs' (sq_nonneg _)
        _ = ((π / (b - a)) ^ 2 * ∫ x in a..b, w x ^ 2) * (∫ x in a..b, deriv u x ^ 2) := by ring
        _ ≤ (∫ x in a..b, u x ^ 2) * (∫ x in a..b, deriv u x ^ 2) :=
            mul_le_mul_of_nonneg_right hw_dirichlet hI1_nn
    nlinarith
where
  fun_prop_aux_w {w u_ext : ℝ → ℝ} (hw : ∀ x, HasDerivAt w (u_ext x) x) : Continuous w :=
    continuous_iff_continuousAt.mpr fun x ↦ (hw x).continuousAt

/-- **§11, Sharpness of Steklov's mean-zero Poincaré–Wirtinger constant:**
the lower bound `π² / (b - a)²` is attained by `u(x) = cos(π(x - a)/(b - a))`. -/
theorem poincare_mean_zero_sharp {a b : ℝ} (hab : a < b) :
    (∫ x in a..b, cos (π * (x - a) / (b - a)) = 0) ∧
    (0 < ∫ x in a..b, cos (π * (x - a) / (b - a)) ^ 2) ∧
    ∫ x in a..b, deriv (fun y ↦ cos (π * (y - a) / (b - a))) x ^ 2 =
      (π / (b - a)) ^ 2 * ∫ x in a..b, cos (π * (x - a) / (b - a)) ^ 2 := by
  set u : ℝ → ℝ := fun x ↦ cos (π * (x - a) / (b - a))
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  set ω := π / (b - a)
  have hω : ω ≠ 0 := div_ne_zero pi_ne_zero hba
  have hu_eq : ∀ x, u x = cos (ω * (x - a)) := fun x ↦ by dsimp only [u, ω]; ring_nf
  have hmean : ∫ x in a..b, u x = 0 := by
    have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun y ↦ sin (ω * (y - a)) / ω) (u x) x := by
      intro x _
      have h1 : HasDerivAt (fun y ↦ ω * (y - a)) ω x := by
        simpa using ((hasDerivAt_id x).sub_const a).const_mul ω
      have h2 := h1.sin.div_const ω
      convert h2 using 1
      rw [hu_eq x]; field_simp [hω]
    have hc : Continuous u := by rw [show u = fun y ↦ cos (ω * (y - a)) from funext hu_eq]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)]
    have hωba : ω * (b - a) = π := by dsimp only [ω]; field_simp [hba]
    simp [hωba]
  have hu_deriv : ∀ x, HasDerivAt u (-ω * sin (ω * (x - a))) x := by
    intro x
    have h1 : HasDerivAt (fun y ↦ ω * (y - a)) ω x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul ω
    have h2 : HasDerivAt (fun y ↦ cos (ω * (y - a))) (-sin (ω * (x - a)) * ω) x := h1.cos
    rw [show u = fun y ↦ cos (ω * (y - a)) from funext hu_eq]
    convert h2 using 1; ring
  have hu'_eq : ∀ x, deriv u x = -ω * sin (ω * (x - a)) := fun x ↦ (hu_deriv x).deriv
  have hu'_a : deriv u a = 0 := by simp [hu'_eq]
  have hu'_b : deriv u b = 0 := by
    rw [hu'_eq]
    have : ω * (b - a) = π := by dsimp only [ω]; field_simp [hba]
    rw [this, sin_pi, mul_zero]
  have hu'_deriv : ∀ x, HasDerivAt (deriv u) (-ω ^ 2 * u x) x := by
    intro x
    have h1 : HasDerivAt (fun y ↦ ω * (y - a)) ω x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul ω
    have h2 : HasDerivAt (fun y ↦ -ω * sin (ω * (y - a))) (-ω * (cos (ω * (x - a)) * ω)) x :=
      h1.sin.const_mul (-ω)
    rw [show deriv u = fun y ↦ -ω * sin (ω * (y - a)) from funext hu'_eq]
    convert h2 using 1; rw [hu_eq x]; ring
  have hpos : 0 < ∫ x in a..b, u x ^ 2 := by
    have hnn : 0 ≤ ∫ x in a..b, u x ^ 2 := integral_nonneg hab.le fun x _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hc : Continuous u := by rw [show u = fun y ↦ cos (ω * (y - a)) from funext hu_eq]; fun_prop
    have hvan := eq_zero_on_Icc_of_integral_eq_zero_of_lt hab (hc.continuousOn.pow 2)
      (fun x _ ↦ sq_nonneg _) h0.symm a ⟨le_rfl, hab.le⟩
    have hua : u a = 1 := by simp [hu_eq]
    dsimp only [Pi.pow_apply] at hvan
    rw [hua] at hvan
    norm_num at hvan
  refine ⟨hmean, hpos, ?_⟩
  have hprod : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y ↦ u y * deriv u y) (deriv u x ^ 2 - ω ^ 2 * u x ^ 2) x := by
    intro x _
    convert (hu_deriv x).mul (hu'_deriv x) using 1
    rw [hu'_eq x]; ring
  have hc_u : Continuous u := by rw [show u = fun y ↦ cos (ω * (y - a)) from funext hu_eq]; fun_prop
  have hc_u' : Continuous (deriv u) := by
    rw [show deriv u = fun y ↦ -ω * sin (ω * (y - a)) from funext hu'_eq]; fun_prop
  have hint1 : IntervalIntegrable (fun x ↦ deriv u x ^ 2) volume a b :=
    (hc_u'.pow 2).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun x ↦ ω ^ 2 * u x ^ 2) volume a b :=
    ((hc_u.pow 2).intervalIntegrable a b).const_mul (ω ^ 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.sub hint2)
  simp only [hu'_a, hu'_b, mul_zero, sub_self] at hftc
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  linarith

/-- **§12, Théorème & Eq. (34) — Subdivided Poincaré–Wirtinger inequality:**
if `[a, b]` is subdivided into `n` subintervals `[a_s, a_{s+1}]` of lengths `≤ L` on each of which
`∫_{a_s}^{a_{s+1}} u dx = 0`, then `(π / L)² ∫_a^b u² dx ≤ ∫_a^b u'² dx`. -/
theorem poincare_subdivided {a b L : ℝ} {n : ℕ} (hL : 0 < L)
    (pts : Fin (n + 1) → ℝ) (h0 : pts 0 = a) (hlast : pts (Fin.last n) = b)
    (hmono : ∀ i : Fin n, pts i.castSucc < pts i.succ)
    (hlen : ∀ i : Fin n, pts i.succ - pts i.castSucc ≤ L)
    {u : ℝ → ℝ}
    (hu_diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ u x)
    (hu'_cont : ContinuousOn (deriv u) (Icc a b))
    (hmean : ∀ i : Fin n, ∫ x in pts i.castSucc..pts i.succ, u x = 0) :
    (π / L) ^ 2 * ∫ x in a..b, u x ^ 2 ≤ ∫ x in a..b, deriv u x ^ 2 := by
  have hpts_mono : Monotone pts := by
    intro i j hij
    have hlt : ∀ k : ℕ, (hk : k < n) → pts ⟨k, by omega⟩ ≤ pts ⟨k + 1, by omega⟩ :=
      fun k hk ↦ (hmono ⟨k, hk⟩).le
    have hnat : ∀ d : ℕ, ∀ (k : ℕ) (hk : k + d ≤ n),
        pts ⟨k, by omega⟩ ≤ pts ⟨k + d, by omega⟩ := by
      intro d
      induction d with
      | zero => intro k hk; exact le_rfl
      | succ d ih =>
        intro k hk
        exact (ih k (by omega)).trans (hlt (k + d) (by omega))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
    have h := hnat d i.val (by omega)
    convert h using 2
    ext; simp [hd]
  have hpts_mem : ∀ k : Fin (n + 1), pts k ∈ Icc a b := fun k ↦
    ⟨h0 ▸ hpts_mono (Fin.zero_le k), hlast ▸ hpts_mono (Fin.le_last k)⟩
  have hsub_Icc : ∀ i : Fin n, Icc (pts i.castSucc) (pts i.succ) ⊆ Icc a b := fun i x hx ↦
    ⟨(hpts_mem i.castSucc).1.trans hx.1, hx.2.trans (hpts_mem i.succ).2⟩
  have hu_cont : ContinuousOn u (Icc a b) := fun x hx ↦
    (hu_diff x hx).continuousAt.continuousWithinAt
  have hpiece : ∀ i : Fin n,
      (π / L) ^ 2 * ∫ x in pts i.castSucc..pts i.succ, u x ^ 2 ≤
        ∫ x in pts i.castSucc..pts i.succ, deriv u x ^ 2 := by
    intro i
    have hpi := poincare_mean_zero (hmono i)
      (fun x hx ↦ hu_diff x (hsub_Icc i hx))
      (hu'_cont.mono (hsub_Icc i))
      (hmean i)
    have hcoeff : (π / L) ^ 2 ≤ (π / (pts i.succ - pts i.castSucc)) ^ 2 := by
      have hsub_pos : 0 < pts i.succ - pts i.castSucc := sub_pos.mpr (hmono i)
      have hdiv : π / L ≤ π / (pts i.succ - pts i.castSucc) :=
        div_le_div_of_nonneg_left pi_pos.le hsub_pos (hlen i)
      exact pow_le_pow_left₀ (div_nonneg pi_pos.le hL.le) hdiv 2
    have hint_nn : 0 ≤ ∫ x in pts i.castSucc..pts i.succ, u x ^ 2 :=
      integral_nonneg (hmono i).le fun x _ ↦ sq_nonneg _
    exact (mul_le_mul_of_nonneg_right hcoeff hint_nn).trans hpi
  have hsum_le : ∑ i : Fin n, (π / L) ^ 2 * ∫ x in pts i.castSucc..pts i.succ, u x ^ 2 ≤
      ∑ i : Fin n, ∫ x in pts i.castSucc..pts i.succ, deriv u x ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ hpiece i
  rw [← Finset.mul_sum] at hsum_le
  have hpts_fun : ∀ k : ℕ, k ≤ n → ℝ := fun k _ ↦ 0
  have hsum_u2 : ∑ i : Fin n, ∫ x in pts i.castSucc..pts i.succ, u x ^ 2 =
      ∫ x in a..b, u x ^ 2 := by
    let p_nat : ℕ → ℝ := fun k ↦ if hk : k ≤ n then pts ⟨k, Nat.lt_succ_of_le hk⟩ else b
    have hconv : ∑ i : Fin n, ∫ x in pts i.castSucc..pts i.succ, u x ^ 2 =
        ∑ k ∈ Finset.range n, ∫ x in p_nat k..p_nat (k + 1), u x ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : i.val ≤ n := Nat.le_of_lt i.isLt
      have hi2 : i.val + 1 ≤ n := i.isLt
      simp only [p_nat, hi1, hi2, dite_true]; rfl
    rw [hconv, intervalIntegral.sum_integral_adjacent_intervals]
    · simp only [p_nat, Nat.zero_le, le_refl, dite_true]
      exact congr_arg₂ (fun x y ↦ ∫ t in x..y, u t ^ 2) h0 hlast
    · intro k hk
      have hk1 : k ≤ n := Nat.le_of_lt hk
      have hk2 : k + 1 ≤ n := hk
      simp only [p_nat, hk1, hk2, dite_true]
      exact ((hu_cont.pow 2).mono (hsub_Icc ⟨k, hk⟩)).intervalIntegrable_of_Icc (hmono ⟨k, hk⟩).le
  have hsum_du2 : ∑ i : Fin n, ∫ x in pts i.castSucc..pts i.succ, deriv u x ^ 2 =
      ∫ x in a..b, deriv u x ^ 2 := by
    let p_nat : ℕ → ℝ := fun k ↦ if hk : k ≤ n then pts ⟨k, Nat.lt_succ_of_le hk⟩ else b
    have hconv : ∑ i : Fin n, ∫ x in pts i.castSucc..pts i.succ, deriv u x ^ 2 =
        ∑ k ∈ Finset.range n, ∫ x in p_nat k..p_nat (k + 1), deriv u x ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : i.val ≤ n := Nat.le_of_lt i.isLt
      have hi2 : i.val + 1 ≤ n := i.isLt
      simp only [p_nat, hi1, hi2, dite_true]; rfl
    rw [hconv, intervalIntegral.sum_integral_adjacent_intervals]
    · simp only [p_nat, Nat.zero_le, le_refl, dite_true]
      exact congr_arg₂ (fun x y ↦ ∫ t in x..y, deriv u t ^ 2) h0 hlast
    · intro k hk
      have hk1 : k ≤ n := Nat.le_of_lt hk
      have hk2 : k + 1 ≤ n := hk
      simp only [p_nat, hk1, hk2, dite_true]
      exact ((hu'_cont.pow 2).mono (hsub_Icc ⟨k, hk⟩)).intervalIntegrable_of_Icc (hmono ⟨k, hk⟩).le
  rw [hsum_u2, hsum_du2] at hsum_le
  exact hsum_le

/-- **§14, Théorème & Eq. (38) — Steklov's quadratic growth lower bound on eigenvalues:**
if `V₁, …, Vₙ` (`n ≥ 2`) are `p`-orthonormal canonical eigenfunctions of (23)–(26) with
eigenvalues `k_i ≤ k_max` and `0 ≤ p(x) ≤ B` (`B > 0`), `q ≥ 0`, `h, H ≥ 0`, then
`π² (n - 1)² / (B (b - a)²) ≤ k_max`. -/
theorem eigenvalue_quadratic_lower_bound {a b h H B k_max : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) (hh : 0 ≤ h) (hH : 0 ≤ H) (hB : 0 < B)
    {p q : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc a b))
    (hp_le : ∀ x ∈ Icc a b, p x ≤ B)
    (hq_cont : ContinuousOn q (Icc a b)) (hq_nonneg : ∀ x ∈ Icc a b, 0 ≤ q x)
    {k : Fin n → ℝ} {V : Fin n → ℝ → ℝ}
    (hk_le : ∀ i : Fin n, k i ≤ k_max)
    (hV : ∀ i : Fin n, IsCanonicalEigenfunction a b h H p q (k i) (V i))
    (horth : ∀ i j : Fin n,
      ∫ x in a..b, p x * V i x * V j x = if i = j then 1 else 0) :
    π ^ 2 * ((n : ℝ) - 1) ^ 2 / (B * (b - a) ^ 2) ≤ k_max := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set m := n - 1
  have hm_pos : 0 < m := by omega
  have hm_lt : m < n := by omega
  have hm_real : (m : ℝ) = (n : ℝ) - 1 := by
    have : 1 ≤ n := by omega
    rw [Nat.cast_sub this, Nat.cast_one]
  -- Equal subdivision of `[a, b]` into `m = n - 1` subintervals.
  let pts : Fin (m + 1) → ℝ := fun j ↦ a + (j.val : ℝ) * (b - a) / (m : ℝ)
  have hpts0 : pts 0 = a := by simp [pts]
  have hptslast : pts (Fin.last m) = b := by
    simp only [pts, Fin.val_last]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp [hm_ne]; ring
  have hpts_step : ∀ j : Fin m, pts j.succ - pts j.castSucc = (b - a) / (m : ℝ) := by
    intro j
    simp only [pts, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp [hm_ne]; ring
  have hpts_mono : ∀ j : Fin m, pts j.castSucc < pts j.succ := by
    intro j
    have hstep := hpts_step j
    have hpos : 0 < (b - a) / (m : ℝ) := div_pos hba (Nat.cast_pos.mpr hm_pos)
    linarith
  -- Find a nonzero vector `α : Fin n → ℝ` whose combination `U = ∑ α_i V_i` has zero integral on
  -- every subinterval `[pts j, pts (j+1)]`.
  let T : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun α j ↦ ∑ i : Fin n, α i * ∫ x in pts j.castSucc..pts j.succ, V i x
      map_add' := fun α β ↦ by
        ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  obtain ⟨α, hα_ker, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hTα : ∀ j : Fin m, ∑ i : Fin n, α i * ∫ x in pts j.castSucc..pts j.succ, V i x = 0 :=
    fun j ↦ congr_fun (LinearMap.mem_ker.mp hα_ker) j
  -- Define `U = ∑ α_i V_i`.
  let U : ℝ → ℝ := fun x ↦ ∑ i : Fin n, α i * V i x
  have hV_cont : ∀ i : Fin n, ContinuousOn (V i) (Icc a b) := fun i x hx ↦
    ((hV i).diff_V x hx).continuousAt.continuousWithinAt
  have hU_deriv : ∀ x ∈ Icc a b, HasDerivAt U (∑ i : Fin n, α i * deriv (V i) x) x := by
    intro x hx
    exact HasDerivAt.fun_sum fun (i : Fin n) (_ : i ∈ Finset.univ) ↦
      ((hV i).diff_V x hx).hasDerivAt.const_mul (α i)
  have hU'_eq : ∀ x ∈ Icc a b, deriv U x = ∑ i : Fin n, α i * deriv (V i) x := fun x hx ↦
    (hU_deriv x hx).deriv
  have hU'_cont : ContinuousOn (deriv U) (Icc a b) := by
    refine (continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_const.mul (hV i).cont_V').congr fun x hx ↦ hU'_eq x hx
  have hU_cont : ContinuousOn U (Icc a b) := fun x hx ↦
    (hU_deriv x hx).continuousAt.continuousWithinAt
  -- Zero mean on each subinterval.
  have hU_mean : ∀ j : Fin m, ∫ x in pts j.castSucc..pts j.succ, U x = 0 := by
    intro j
    have hsub : Icc (pts j.castSucc) (pts j.succ) ⊆ Icc a b := by
      intro x hx
      have hj0 : a ≤ pts j.castSucc := by
        dsimp only [pts]
        have : 0 ≤ (j.castSucc.val : ℝ) * (b - a) / (m : ℝ) :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) hba.le) (Nat.cast_nonneg _)
        linarith
      have hjb : pts j.succ ≤ b := by
        dsimp only [pts]
        have hjle : (j.succ.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast j.isLt
        have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        have hfrac : (j.succ.val : ℝ) * (b - a) / (m : ℝ) ≤ b - a := by
          rw [div_le_iff₀ hm_pos', mul_comm (b - a)]
          exact mul_le_mul_of_nonneg_right hjle hba.le
        linarith
      exact ⟨hj0.trans hx.1, hx.2.trans hjb⟩
    have hsum_int : ∫ x in pts j.castSucc..pts j.succ, U x =
        ∑ i : Fin n, α i * ∫ x in pts j.castSucc..pts j.succ, V i x := by
      dsimp only [U]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
      · intro i _
        exact (continuousOn_const.mul ((hV_cont i).mono hsub)).intervalIntegrable_of_Icc
          (hpts_mono j).le
    rw [hsum_int, hTα j]
  -- Apply §12 subdivided Poincaré inequality to `U`.
  have hL_pos : 0 < (b - a) / (m : ℝ) := div_pos hba (Nat.cast_pos.mpr hm_pos)
  have hpoinc := poincare_subdivided hL_pos pts hpts0 hptslast hpts_mono
    (fun j ↦ (hpts_step j).le)
    (fun x hx ↦ (hU_deriv x hx).differentiableAt) hU'_cont hU_mean
  -- Compute `K = ∫_a^b p U² = ∑ α_i²`.
  have hK_eq : ∫ x in a..b, p x * U x ^ 2 = ∑ i : Fin n, α i ^ 2 := by
    have hexp : ∀ x : ℝ, p x * U x ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (α i * α j) * (p x * V i x * V j x) := by
      intro x
      dsimp only [U]
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · trans ∑ i : Fin n, ∑ j : Fin n, (α i * α j) * ∫ x in a..b, p x * V i x * V j x
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
        · intro j _
          exact (continuousOn_const.mul ((hp_cont.mul (hV_cont i)).mul
            (hV_cont j))).intervalIntegrable_of_Icc hab.le
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [horth i]
        simp [sq]
    · intro i _
      exact (continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_const.mul ((hp_cont.mul (hV_cont i)).mul
          (hV_cont j))).intervalIntegrable_of_Icc hab.le
  -- Compute `W = ∫ U'² ≤ ∑ k_i α_i²` via integration by parts on `U · (∑ α_i V_i')`.
  have hW_le : ∫ x in a..b, deriv U x ^ 2 ≤ ∑ i : Fin n, k i * α i ^ 2 := by
    let U' : ℝ → ℝ := fun x ↦ ∑ i : Fin n, α i * deriv (V i) x
    have h1mul : ∀ i : Fin n, (fun y ↦ (1 : ℝ) * deriv (V i) y) = deriv (V i) := fun i ↦ by
      funext y; exact one_mul _
    have hU'_deriv : ∀ x ∈ Icc a b,
        HasDerivAt U' (∑ i : Fin n, α i * (q x - p x * k i) * V i x) x := by
      intro x hx
      have hd := HasDerivAt.fun_sum fun (i : Fin n) (_ : i ∈ Finset.univ) ↦ by
        have hflux := (hV i).diff_flux x hx
        rw [h1mul i] at hflux
        exact hflux.hasDerivAt.const_mul (α i)
      convert hd using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hode := (hV i).ode x hx
      rw [h1mul i] at hode
      linear_combination -(α i * hode)
    have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
    have hprod_deriv : ∀ x ∈ uIcc a b,
        HasDerivAt (fun y ↦ U y * U' y)
          (U' x ^ 2 + q x * U x ^ 2 - ∑ i : Fin n, (k i * α i) * (p x * U x * V i x)) x := by
      intro x hx
      rw [huIcc] at hx
      have h1 := (hU_deriv x hx).mul (hU'_deriv x hx)
      convert h1 using 1
      have hU'x : (∑ i : Fin n, α i * deriv (V i) x) * U' x = U' x ^ 2 := by
        dsimp only [U']; ring
      have hsec : U x * ∑ i : Fin n, α i * (q x - p x * k i) * V i x =
          q x * U x ^ 2 - ∑ i : Fin n, (k i * α i) * (p x * U x * V i x) := by
        rw [Finset.mul_sum]
        have hq_exp : q x * U x ^ 2 = ∑ i : Fin n, q x * U x * (α i * V i x) := by
          rw [sq, show q x * (U x * U x) = q x * U x * U x by ring]
          conv_lhs => rhs; dsimp only [U]
          rw [Finset.mul_sum]
        rw [hq_exp, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hU'_c : ContinuousOn U' (Icc a b) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul (hV i).cont_V'
    have hint1 : IntervalIntegrable (fun x ↦ U' x ^ 2 + q x * U x ^ 2) volume a b :=
      ((hU'_c.pow 2).add (hq_cont.mul (hU_cont.pow 2))).intervalIntegrable_of_Icc hab.le
    have hint2 : IntervalIntegrable
        (fun x ↦ ∑ i : Fin n, (k i * α i) * (p x * U x * V i x)) volume a b :=
      (continuousOn_finsetSum Finset.univ fun i _ ↦
        continuousOn_const.mul ((hp_cont.mul hU_cont).mul
          (hV_cont i))).intervalIntegrable_of_Icc hab.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint1.sub hint2)
    rw [intervalIntegral.integral_sub hint1 hint2] at hftc
    have hbc_b : U' b + H * U b = 0 := by
      dsimp only [U', U]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hbr := (hV i).bc_right; simp only [one_mul] at hbr
      linear_combination α i * hbr
    have hbc_a : U' a - h * U a = 0 := by
      dsimp only [U', U]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hbl := (hV i).bc_left; simp only [one_mul] at hbl
      linear_combination α i * hbl
    have hcross : ∫ x in a..b, ∑ i : Fin n, (k i * α i) * (p x * U x * V i x) =
        ∑ i : Fin n, k i * α i ^ 2 := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
        have hinner : ∫ x in a..b, p x * U x * V i x = α i := by
          have hex : ∀ x : ℝ, p x * U x * V i x =
              ∑ j : Fin n, α j * (p x * V j x * V i x) := fun x ↦ by
            dsimp only [U]; rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          simp_rw [hex]
          rw [intervalIntegral.integral_finsetSum]
          · trans ∑ j : Fin n, α j * ∫ x in a..b, p x * V j x * V i x
            · exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
            · simp_rw [horth]
              simp
          · intro j _
            exact (continuousOn_const.mul ((hp_cont.mul (hV_cont j)).mul
              (hV_cont i))).intervalIntegrable_of_Icc hab.le
        rw [hinner]; ring
      · intro i _
        exact (continuousOn_const.mul ((hp_cont.mul hU_cont).mul
          (hV_cont i))).intervalIntegrable_of_Icc hab.le
    rw [hcross] at hftc
    have hU'_sq_eq : ∫ x in a..b, deriv U x ^ 2 = ∫ x in a..b, U' x ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [huIcc] at hx; rw [hU'_eq x hx]
    have hint_U'2 : IntervalIntegrable (fun x ↦ U' x ^ 2) volume a b :=
      (hU'_c.pow 2).intervalIntegrable_of_Icc hab.le
    have hint_qU2 : IntervalIntegrable (fun x ↦ q x * U x ^ 2) volume a b :=
      (hq_cont.mul (hU_cont.pow 2)).intervalIntegrable_of_Icc hab.le
    rw [intervalIntegral.integral_add hint_U'2 hint_qU2] at hftc
    have hq_nn : 0 ≤ ∫ x in a..b, q x * U x ^ 2 :=
      integral_nonneg hab.le fun x hx ↦ mul_nonneg (hq_nonneg x hx) (sq_nonneg _)
    have hHb_nn : 0 ≤ H * U b ^ 2 := mul_nonneg hH (sq_nonneg _)
    have hha_nn : 0 ≤ h * U a ^ 2 := mul_nonneg hh (sq_nonneg _)
    rw [hU'_sq_eq]
    have hbd : U b * U' b - U a * U' a = -(H * U b ^ 2 + h * U a ^ 2) := by
      linear_combination U b * hbc_b - U a * hbc_a
    linarith
  -- Combine: `π²(n-1)²/(b-a)² ∫ U² ≤ ∫ U'² ≤ k_max ∑ α_i² = k_max ∫ p U² ≤ k_max B ∫ U²`.
  have hsum_pos : 0 < ∑ i : Fin n, α i ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin n, α i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnn fun h0 ↦ hα_ne ?_
    ext i
    have hi : α i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (α j)).mp h0.symm i
        (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hk_sum : ∑ i : Fin n, k i * α i ^ 2 ≤ k_max * ∑ i : Fin n, α i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hk_le i) (sq_nonneg _)
  have hp_le_B : ∫ x in a..b, p x * U x ^ 2 ≤ B * ∫ x in a..b, U x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab.le
      ((hp_cont.mul (hU_cont.pow 2)).intervalIntegrable_of_Icc hab.le)
      (((hU_cont.pow 2).intervalIntegrable_of_Icc hab.le).const_mul B)
      fun x hx ↦ mul_le_mul_of_nonneg_right (hp_le x hx) (sq_nonneg _)
  have hU2_pos : 0 < ∫ x in a..b, U x ^ 2 := by
    have : 0 < B * ∫ x in a..b, U x ^ 2 := by linarith
    exact pos_of_mul_pos_right this hB.le
  have hk_max_nonneg : 0 ≤ k_max := by
    have hW_nn : 0 ≤ ∫ x in a..b, deriv U x ^ 2 := integral_nonneg hab.le fun x _ ↦ sq_nonneg _
    nlinarith
  have hchain : (π / ((b - a) / (m : ℝ))) ^ 2 * ∫ x in a..b, U x ^ 2 ≤
      k_max * (B * ∫ x in a..b, U x ^ 2) := by
    calc (π / ((b - a) / (m : ℝ))) ^ 2 * ∫ x in a..b, U x ^ 2
        ≤ ∫ x in a..b, deriv U x ^ 2 := hpoinc
      _ ≤ ∑ i : Fin n, k i * α i ^ 2 := hW_le
      _ ≤ k_max * ∑ i : Fin n, α i ^ 2 := hk_sum
      _ = k_max * ∫ x in a..b, p x * U x ^ 2 := by rw [hK_eq]
      _ ≤ k_max * (B * ∫ x in a..b, U x ^ 2) := mul_le_mul_of_nonneg_left hp_le_B hk_max_nonneg
  have hcancel : (π / ((b - a) / (m : ℝ))) ^ 2 ≤ k_max * B := by nlinarith
  rw [div_le_iff₀ (mul_pos hB (sq_pos_of_pos hba))]
  have hident : (π / ((b - a) / (m : ℝ))) ^ 2 * (b - a) ^ 2 = π ^ 2 * ((n : ℝ) - 1) ^ 2 := by
    rw [← hm_real]
    have hba_ne : b - a ≠ 0 := hba.ne'
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp [hba_ne, hm_ne]
  nlinarith

/-! ### Part V: Bessel identities ($L^2$ and $H^1$), closure, boundary reduction (§§16–25) -/

/-- Weighted Fourier–Steklov coefficient `A_s = ∫_a^b p f V_s dx` (§16, Eq. (40)). -/
noncomputable def fourierCoeff (a b : ℝ) (p f V : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, p x * f x * V x

/-- Steklov's remainder `R_N(x) = f(x) - ∑_{s < N} A_s V_s(x)` (§16, Eq. (40)). -/
noncomputable def fourierRemainder (a b : ℝ) (p f : ℝ → ℝ) (V : ℕ → ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  f x - ∑ s ∈ Finset.range N, fourierCoeff a b p f (V s) * V s x

/-- Steklov's energy quadratic form `E(u, u) = ∫ u'² + H u(b)² + h u(a)² + ∫ q u²` (§16, p. 303). -/
noncomputable def energyFunctional (a b h H : ℝ) (q u : ℝ → ℝ) : ℝ :=
  (∫ x in a..b, deriv u x ^ 2) + H * u b ^ 2 + h * u a ^ 2 + ∫ x in a..b, q x * u x ^ 2

/-- **§16, Best weighted `L²(p)` mean-square approximation:**
for any `p`-orthonormal system `{V_s}` and arbitrary coefficients `c_s`,
`∫_a^b p (f - ∑ c_s V_s)² = ∫_a^b p f² - ∑ A_s² + ∑ (c_s - A_s)²`. -/
theorem best_mean_square_approximation {a b : ℝ} (hab : a ≤ b) {p f : ℝ → ℝ} {V : ℕ → ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hV_cont : ∀ s, ContinuousOn (V s) (Icc a b))
    (horth : ∀ s m, ∫ x in a..b, p x * V s x * V m x = if s = m then 1 else 0)
    (N : ℕ) (c : ℕ → ℝ) :
    ∫ x in a..b, p x * (f x - ∑ s ∈ Finset.range N, c s * V s x) ^ 2 =
      (∫ x in a..b, p x * f x ^ 2) - ∑ s ∈ Finset.range N, fourierCoeff a b p f (V s) ^ 2 +
        ∑ s ∈ Finset.range N, (c s - fourierCoeff a b p f (V s)) ^ 2 := by
  let S : ℝ → ℝ := fun x ↦ ∑ s ∈ Finset.range N, c s * V s x
  have hS_cont : ContinuousOn S (Icc a b) :=
    continuousOn_finsetSum (Finset.range N) fun s _ ↦ continuousOn_const.mul (hV_cont s)
  have hexp : (fun x ↦ p x * (f x - S x) ^ 2) =
      fun x ↦ (p x * f x ^ 2 - 2 * (p x * f x * S x)) + p x * S x ^ 2 := by
    funext x; ring
  have hint1 : IntervalIntegrable (fun x ↦ p x * f x ^ 2) volume a b :=
    (hp.mul (hf.pow 2)).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun x ↦ 2 * (p x * f x * S x)) volume a b :=
    (((hp.mul hf).mul hS_cont).intervalIntegrable_of_Icc hab).const_mul 2
  have hint3 : IntervalIntegrable (fun x ↦ p x * S x ^ 2) volume a b :=
    (hp.mul (hS_cont.pow 2)).intervalIntegrable_of_Icc hab
  have hcross : ∫ x in a..b, p x * f x * S x =
      ∑ s ∈ Finset.range N, c s * fourierCoeff a b p f (V s) := by
    have hfun : (fun x ↦ p x * f x * S x) =
        fun x ↦ ∑ s ∈ Finset.range N, c s * (p x * f x * V s x) := by
      funext x; dsimp only [S]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun s _ ↦ by
        rw [intervalIntegral.integral_const_mul]; rfl
    · intro s _
      exact (continuousOn_const.mul ((hp.mul hf).mul (hV_cont s))).intervalIntegrable_of_Icc hab
  have hsq : ∫ x in a..b, p x * S x ^ 2 = ∑ s ∈ Finset.range N, c s ^ 2 := by
    have hfun : (fun x ↦ p x * S x ^ 2) =
        fun x ↦ ∑ s ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (c s * c m) * (p x * V s x * V m x) := by
      funext x; dsimp only [S]
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · trans ∑ s ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (c s * c m) * ∫ x in a..b, p x * V s x * V m x
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum]
        · exact Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
        · intro m _
          exact (continuousOn_const.mul ((hp.mul (hV_cont s)).mul
            (hV_cont m))).intervalIntegrable_of_Icc hab
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp_rw [horth s]
        simp [hs, sq]
    · intro s _
      exact (continuousOn_finsetSum (Finset.range N) fun m _ ↦
        continuousOn_const.mul ((hp.mul (hV_cont s)).mul
          (hV_cont m))).intervalIntegrable_of_Icc hab
  change ∫ x in a..b, p x * (f x - S x) ^ 2 = _
  rw [hexp, intervalIntegral.integral_add (hint1.sub hint2) hint3,
    intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    hcross, hsq]
  have halg : ∑ s ∈ Finset.range N, (c s - fourierCoeff a b p f (V s)) ^ 2 =
      ∑ s ∈ Finset.range N, c s ^ 2 - 2 * ∑ s ∈ Finset.range N, c s * fourierCoeff a b p f (V s) +
        ∑ s ∈ Finset.range N, fourierCoeff a b p f (V s) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  linarith

/-- **§16, Eq. (40)–(41) — Weighted `L²(p)` remainder identity and Bessel's inequality:**
`S_N = ∫_a^b p R_N² dx = ∫_a^b p f² dx - ∑_{s < N} A_s²` and `∑_{s < N} A_s² ≤ ∫_a^b p f² dx`. -/
theorem bessel_identity_and_ineq {a b : ℝ} (hab : a ≤ b) {p f : ℝ → ℝ} {V : ℕ → ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hp_nonneg : ∀ x ∈ Icc a b, 0 ≤ p x)
    (hf : ContinuousOn f (Icc a b)) (hV_cont : ∀ s, ContinuousOn (V s) (Icc a b))
    (horth : ∀ s m, ∫ x in a..b, p x * V s x * V m x = if s = m then 1 else 0) (N : ℕ) :
    (∫ x in a..b, p x * fourierRemainder a b p f V N x ^ 2 =
      (∫ x in a..b, p x * f x ^ 2) - ∑ s ∈ Finset.range N, fourierCoeff a b p f (V s) ^ 2) ∧
    (∑ s ∈ Finset.range N, fourierCoeff a b p f (V s) ^ 2 ≤ ∫ x in a..b, p x * f x ^ 2) := by
  have hbest := best_mean_square_approximation hab hp hf hV_cont horth N
    (fun s ↦ fourierCoeff a b p f (V s))
  simp only [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero] at hbest
  have hS_nn : 0 ≤ ∫ x in a..b, p x * fourierRemainder a b p f V N x ^ 2 :=
    integral_nonneg hab fun x hx ↦ mul_nonneg (hp_nonneg x hx) (sq_nonneg _)
  exact ⟨hbest, by dsimp only [fourierRemainder] at hS_nn; linarith⟩

/-- **§16, pp. 303–304 — Steklov's energy (`H¹`) Bessel identity and inequality:**
for `f ∈ C¹[a, b]` and `p`-orthonormal canonical eigenfunctions `{V_s}` with eigenvalues `k_s`,
`T_N = E(R_N, R_N) = E(f, f) - ∑_{s < N} k_s A_s²`, hence `∑_{s < N} k_s A_s² ≤ E(f, f)`. -/
theorem energy_bessel_identity_and_ineq {a b h H : ℝ} (hab : a ≤ b)
    (hh : 0 ≤ h) (hH : 0 ≤ H)
    {p q f : ℝ → ℝ} {k : ℕ → ℝ} {V : ℕ → ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hq_nonneg : ∀ x ∈ Icc a b, 0 ≤ q x)
    (hf_diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hf'_cont : ContinuousOn (deriv f) (Icc a b))
    (hV : ∀ s, IsCanonicalEigenfunction a b h H p q (k s) (V s))
    (horth : ∀ s m, ∫ x in a..b, p x * V s x * V m x = if s = m then 1 else 0) (N : ℕ) :
    (energyFunctional a b h H q (fourierRemainder a b p f V N) =
      energyFunctional a b h H q f -
        ∑ s ∈ Finset.range N, k s * fourierCoeff a b p f (V s) ^ 2) ∧
    (∑ s ∈ Finset.range N, k s * fourierCoeff a b p f (V s) ^ 2 ≤
      energyFunctional a b h H q f) := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hf_cont : ContinuousOn f (Icc a b) := fun x hx ↦
    (hf_diff x hx).continuousAt.continuousWithinAt
  have hV_cont : ∀ s, ContinuousOn (V s) (Icc a b) := fun s x hx ↦
    ((hV s).diff_V x hx).continuousAt.continuousWithinAt
  have h1mul : ∀ s, (fun y ↦ (1 : ℝ) * deriv (V s) y) = deriv (V s) := fun s ↦ by
    funext y; exact one_mul _
  -- Key integration-by-parts identity for any `C¹` function `u` against an eigenfunction `V_s`:
  -- `(∫ u' V_s') + H u(b) V_s(b) + h u(a) V_s(a) + ∫ q u V_s = k_s ∫ p u V_s`.
  have hbilin : ∀ (u : ℝ → ℝ),
      (∀ x ∈ Icc a b, DifferentiableAt ℝ u x) →
      ContinuousOn (deriv u) (Icc a b) →
      ∀ s : ℕ,
        (∫ x in a..b, deriv u x * deriv (V s) x) + H * u b * V s b + h * u a * V s a +
          ∫ x in a..b, q x * u x * V s x =
          k s * ∫ x in a..b, p x * u x * V s x := by
    intro u hu_diff hu'_cont s
    have hu_cont : ContinuousOn u (Icc a b) := fun x hx ↦
      (hu_diff x hx).continuousAt.continuousWithinAt
    have hprod : ∀ x ∈ uIcc a b,
        HasDerivAt (fun y ↦ u y * deriv (V s) y)
          (deriv u x * deriv (V s) x + u x * deriv (deriv (V s)) x) x := by
      intro x hx
      rw [huIcc] at hx
      have hvs := (hV s).diff_flux x hx
      rw [h1mul s] at hvs
      exact (hu_diff x hx).hasDerivAt.mul hvs.hasDerivAt
    have hvs'' : ContinuousOn (deriv (deriv (V s))) (Icc a b) := by
      simpa [h1mul s] using (hV s).cont_flux'
    have hint_prod : IntervalIntegrable
        (fun x ↦ deriv u x * deriv (V s) x + u x * deriv (deriv (V s)) x) volume a b :=
      ((hu'_cont.mul (hV s).cont_V').add (hu_cont.mul hvs'')).intervalIntegrable_of_Icc hab
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod hint_prod
    have hcongr : EqOn
        (fun x ↦ deriv u x * deriv (V s) x + u x * deriv (deriv (V s)) x)
        (fun x ↦ (deriv u x * deriv (V s) x + q x * u x * V s x) -
                 k s * (p x * u x * V s x)) (uIcc a b) := by
      intro x hx
      rw [huIcc] at hx
      have hode := (hV s).ode x hx
      rw [h1mul s] at hode
      linear_combination u x * hode
    rw [intervalIntegral.integral_congr hcongr] at hftc
    have hint1 : IntervalIntegrable (fun x ↦ deriv u x * deriv (V s) x) volume a b :=
      (hu'_cont.mul (hV s).cont_V').intervalIntegrable_of_Icc hab
    have hint2 : IntervalIntegrable (fun x ↦ q x * u x * V s x) volume a b :=
      ((hq.mul hu_cont).mul (hV_cont s)).intervalIntegrable_of_Icc hab
    have hint3 : IntervalIntegrable (fun x ↦ k s * (p x * u x * V s x)) volume a b :=
      (((hp.mul hu_cont).mul (hV_cont s)).intervalIntegrable_of_Icc hab).const_mul (k s)
    rw [intervalIntegral.integral_sub (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
    have hbl := (hV s).bc_left; have hbr := (hV s).bc_right
    simp only [one_mul] at hbl hbr
    linear_combination hftc + u b * hbr - u a * hbl
  -- Let `S = ∑_{s < N} A_s V_s`, `R = f - S`.
  let A : ℕ → ℝ := fun s ↦ fourierCoeff a b p f (V s)
  let S : ℝ → ℝ := fun x ↦ ∑ s ∈ Finset.range N, A s * V s x
  let R : ℝ → ℝ := fourierRemainder a b p f V N
  have hS_deriv : ∀ x ∈ Icc a b, HasDerivAt S (∑ s ∈ Finset.range N, A s * deriv (V s) x) x := by
    intro x hx
    exact HasDerivAt.fun_sum fun s (_ : s ∈ Finset.range N) ↦
      ((hV s).diff_V x hx).hasDerivAt.const_mul (A s)
  have hS'_eq : ∀ x ∈ Icc a b, deriv S x = ∑ s ∈ Finset.range N, A s * deriv (V s) x :=
    fun x hx ↦ (hS_deriv x hx).deriv
  have hS'_cont : ContinuousOn (deriv S) (Icc a b) :=
    (continuousOn_finsetSum (Finset.range N) fun s _ ↦
      continuousOn_const.mul (hV s).cont_V').congr fun x hx ↦ hS'_eq x hx
  have hS_cont : ContinuousOn S (Icc a b) := fun x hx ↦
    (hS_deriv x hx).continuousAt.continuousWithinAt
  have hR_deriv : ∀ x ∈ Icc a b, HasDerivAt R (deriv f x - deriv S x) x := fun x hx ↦ by
    have := (hf_diff x hx).hasDerivAt.sub (hS_deriv x hx)
    rw [← hS'_eq x hx] at this; exact this
  have hR'_eq : ∀ x ∈ Icc a b, deriv R x = deriv f x - deriv S x := fun x hx ↦ (hR_deriv x hx).deriv
  have hR'_cont : ContinuousOn (deriv R) (Icc a b) :=
    (hf'_cont.sub hS'_cont).congr fun x hx ↦ hR'_eq x hx
  have hR_cont : ContinuousOn R (Icc a b) := hf_cont.sub hS_cont
  -- Orthogonality: `∫ p R V_s = 0` for `s < N`.
  have hR_orth : ∀ s ∈ Finset.range N, ∫ x in a..b, p x * R x * V s x = 0 := by
    intro s hs
    have hfun : (fun x ↦ p x * R x * V s x) =
        fun x ↦ p x * f x * V s x - ∑ m ∈ Finset.range N, A m * (p x * V m x * V s x) := by
      funext x; dsimp only [R, fourierRemainder, A]
      rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hint_fVs : IntervalIntegrable (fun x ↦ p x * f x * V s x) volume a b :=
      ((hp.mul hf_cont).mul (hV_cont s)).intervalIntegrable_of_Icc hab
    have hint_sumVs : IntervalIntegrable
        (fun x ↦ ∑ m ∈ Finset.range N, A m * (p x * V m x * V s x)) volume a b :=
      (continuousOn_finsetSum (Finset.range N) fun m _ ↦
        continuousOn_const.mul ((hp.mul (hV_cont m)).mul
          (hV_cont s))).intervalIntegrable_of_Icc hab
    rw [hfun, intervalIntegral.integral_sub hint_fVs hint_sumVs,
      intervalIntegral.integral_finsetSum]
    · trans A s - ∑ m ∈ Finset.range N, A m * ∫ x in a..b, p x * V m x * V s x
      · congr 1; refine Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
      · simp_rw [horth]
        simp [hs]
    · intro m _
      exact (continuousOn_const.mul ((hp.mul (hV_cont m)).mul
        (hV_cont s))).intervalIntegrable_of_Icc hab
  -- `E(R, S) = ∑_{s < N} A_s E(R, V_s) = 0`.
  have hRS_zero :
      (∫ x in a..b, deriv R x * deriv S x) + H * R b * S b + h * R a * S a +
        ∫ x in a..b, q x * R x * S x = 0 := by
    have h1 : ∫ x in a..b, deriv R x * deriv S x =
        ∑ s ∈ Finset.range N, A s * ∫ x in a..b, deriv R x * deriv (V s) x := by
      have hcongr : EqOn (fun x ↦ deriv R x * deriv S x)
          (fun x ↦ ∑ s ∈ Finset.range N, A s * (deriv R x * deriv (V s) x)) (uIcc a b) := by
        intro x hx; rw [huIcc] at hx; dsimp only; rw [hS'_eq x hx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun s _ ↦ intervalIntegral.integral_const_mul _ _
      · intro s _
        exact (continuousOn_const.mul (hR'_cont.mul (hV s).cont_V')).intervalIntegrable_of_Icc hab
    have h2 : ∫ x in a..b, q x * R x * S x =
        ∑ s ∈ Finset.range N, A s * ∫ x in a..b, q x * R x * V s x := by
      have hfun : (fun x ↦ q x * R x * S x) =
          fun x ↦ ∑ s ∈ Finset.range N, A s * (q x * R x * V s x) := by
        funext x; dsimp only [S]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hfun, intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun s _ ↦ intervalIntegral.integral_const_mul _ _
      · intro s _
        exact (continuousOn_const.mul ((hq.mul hR_cont).mul
          (hV_cont s))).intervalIntegrable_of_Icc hab
    rw [h1, h2]
    have hbd1 : H * R b * S b = ∑ s ∈ Finset.range N, A s * (H * R b * V s b) := by
      dsimp only [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hbd2 : h * R a * S a = ∑ s ∈ Finset.range N, A s * (h * R a * V s a) := by
      dsimp only [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hbd1, hbd2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hterm := hbilin R (fun x hx ↦ (hR_deriv x hx).differentiableAt) hR'_cont s
    rw [hR_orth s hs, mul_zero] at hterm
    linear_combination A s * hterm
  -- `E(S, S) = ∑_{s < N} k_s A_s²`.
  have hSS_eq : energyFunctional a b h H q S = ∑ s ∈ Finset.range N, k s * A s ^ 2 := by
    unfold energyFunctional
    have h1 : ∫ x in a..b, deriv S x ^ 2 =
        ∑ s ∈ Finset.range N, A s * ∫ x in a..b, deriv S x * deriv (V s) x := by
      have hcongr : EqOn (fun x ↦ deriv S x ^ 2)
          (fun x ↦ ∑ s ∈ Finset.range N, A s * (deriv S x * deriv (V s) x)) (uIcc a b) := by
        intro x hx; rw [huIcc] at hx; dsimp only; rw [sq, hS'_eq x hx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by rw [← hS'_eq x hx]; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun s _ ↦ intervalIntegral.integral_const_mul _ _
      · intro s _
        exact (continuousOn_const.mul (hS'_cont.mul (hV s).cont_V')).intervalIntegrable_of_Icc hab
    have h2 : ∫ x in a..b, q x * S x ^ 2 =
        ∑ s ∈ Finset.range N, A s * ∫ x in a..b, q x * S x * V s x := by
      have hfun : (fun x ↦ q x * S x ^ 2) =
          fun x ↦ ∑ s ∈ Finset.range N, A s * (q x * S x * V s x) := by
        funext x; rw [sq, show q x * (S x * S x) = q x * S x * S x by ring]
        conv_lhs => rhs; dsimp only [S]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hfun, intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun s _ ↦ intervalIntegral.integral_const_mul _ _
      · intro s _
        exact (continuousOn_const.mul ((hq.mul hS_cont).mul
          (hV_cont s))).intervalIntegrable_of_Icc hab
    have hbd1 : H * S b ^ 2 = ∑ s ∈ Finset.range N, A s * (H * S b * V s b) := by
      rw [sq, show H * (S b * S b) = H * S b * S b by ring]
      conv_lhs => rhs; dsimp only [S]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hbd2 : h * S a ^ 2 = ∑ s ∈ Finset.range N, A s * (h * S a * V s a) := by
      rw [sq, show h * (S a * S a) = h * S a * S a by ring]
      conv_lhs => rhs; dsimp only [S]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [h1, h2, hbd1, hbd2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hterm := hbilin S (fun x hx ↦ (hS_deriv x hx).differentiableAt) hS'_cont s
    have hinner : ∫ x in a..b, p x * S x * V s x = A s := by
      have hfun : (fun x ↦ p x * S x * V s x) =
          fun x ↦ ∑ m ∈ Finset.range N, A m * (p x * V m x * V s x) := by
        funext x; dsimp only [S]; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hfun, intervalIntegral.integral_finsetSum]
      · trans ∑ m ∈ Finset.range N, A m * ∫ x in a..b, p x * V m x * V s x
        · exact Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
        · simp_rw [horth]; simp [hs]
      · intro m _
        exact (continuousOn_const.mul ((hp.mul (hV_cont m)).mul
          (hV_cont s))).intervalIntegrable_of_Icc hab
    rw [hinner] at hterm
    linear_combination A s * hterm
  -- Expand `E(f, f) = E(R + S, R + S) = E(R, R) + 2 E(R, S) + E(S, S)`.
  have hpyth : energyFunctional a b h H q f =
      energyFunctional a b h H q R + energyFunctional a b h H q S := by
    unfold energyFunctional
    have hf_split : ∀ x, f x = R x + S x := fun x ↦ by dsimp only [R, S, fourierRemainder, A]; ring
    have hdf_split : EqOn (fun x ↦ deriv f x ^ 2)
        (fun x ↦ (deriv R x ^ 2 + 2 * (deriv R x * deriv S x)) + deriv S x ^ 2) (uIcc a b) := by
      intro x hx; rw [huIcc] at hx; dsimp only; have h := hR'_eq x hx
      linear_combination (deriv f x + deriv R x + deriv S x) * (-h)
    have hqf_split : (fun x ↦ q x * f x ^ 2) =
        fun x ↦ (q x * R x ^ 2 + 2 * (q x * R x * S x)) + q x * S x ^ 2 := by
      funext x; rw [hf_split x]; ring
    have hd1 : IntervalIntegrable (fun x ↦ deriv R x ^ 2) volume a b :=
      (hR'_cont.pow 2).intervalIntegrable_of_Icc hab
    have hd2 : IntervalIntegrable (fun x ↦ 2 * (deriv R x * deriv S x)) volume a b :=
      ((hR'_cont.mul hS'_cont).intervalIntegrable_of_Icc hab).const_mul 2
    have hd3 : IntervalIntegrable (fun x ↦ deriv S x ^ 2) volume a b :=
      (hS'_cont.pow 2).intervalIntegrable_of_Icc hab
    have hq1 : IntervalIntegrable (fun x ↦ q x * R x ^ 2) volume a b :=
      (hq.mul (hR_cont.pow 2)).intervalIntegrable_of_Icc hab
    have hq2 : IntervalIntegrable (fun x ↦ 2 * (q x * R x * S x)) volume a b :=
      (((hq.mul hR_cont).mul hS_cont).intervalIntegrable_of_Icc hab).const_mul 2
    have hq3 : IntervalIntegrable (fun x ↦ q x * S x ^ 2) volume a b :=
      (hq.mul (hS_cont.pow 2)).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_congr hdf_split,
      intervalIntegral.integral_add (hd1.add hd2) hd3,
      intervalIntegral.integral_add hd1 hd2, intervalIntegral.integral_const_mul,
      hqf_split, intervalIntegral.integral_add (hq1.add hq2) hq3,
      intervalIntegral.integral_add hq1 hq2, intervalIntegral.integral_const_mul,
      hf_split a, hf_split b]
    linear_combination 2 * hRS_zero
  have hT_eq : energyFunctional a b h H q R =
      energyFunctional a b h H q f - ∑ s ∈ Finset.range N, k s * A s ^ 2 := by
    linarith
  have hT_nn : 0 ≤ energyFunctional a b h H q R := by
    unfold energyFunctional
    have h1 : 0 ≤ ∫ x in a..b, deriv R x ^ 2 := integral_nonneg hab fun x _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x in a..b, q x * R x ^ 2 :=
      integral_nonneg hab fun x hx ↦ mul_nonneg (hq_nonneg x hx) (sq_nonneg _)
    linarith [mul_nonneg hH (sq_nonneg (R b)), mul_nonneg hh (sq_nonneg (R a))]
  exact ⟨hT_eq, by linarith⟩

/-- **§§17–18, Eq. (43) — Closure / Parseval equivalence:**
for a `p`-orthonormal system `{V_s}`, the weighted `L²(p)` remainder `S_N = ∫ p R_N² dx` tends
to `0` if and only if Steklov's Parseval closure equation `∑_{s=0}^∞ A_s² = ∫_a^b p f² dx` holds. -/
theorem parseval_iff_mean_square_closure {a b : ℝ} (hab : a ≤ b) {p f : ℝ → ℝ} {V : ℕ → ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hp_nonneg : ∀ x ∈ Icc a b, 0 ≤ p x)
    (hf : ContinuousOn f (Icc a b)) (hV_cont : ∀ s, ContinuousOn (V s) (Icc a b))
    (horth : ∀ s m, ∫ x in a..b, p x * V s x * V m x = if s = m then 1 else 0) :
    Tendsto (fun N ↦ ∫ x in a..b, p x * fourierRemainder a b p f V N x ^ 2) atTop (𝓝 0) ↔
      HasSum (fun s ↦ fourierCoeff a b p f (V s) ^ 2) (∫ x in a..b, p x * f x ^ 2) := by
  have hid : ∀ N, ∫ x in a..b, p x * fourierRemainder a b p f V N x ^ 2 =
      (∫ x in a..b, p x * f x ^ 2) - ∑ s ∈ Finset.range N, fourierCoeff a b p f (V s) ^ 2 :=
    fun N ↦ (bessel_identity_and_ineq hab hp hp_nonneg hf hV_cont horth N).1
  simp_rw [hid]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun s ↦ sq_nonneg _)]
  constructor
  · intro h
    have h1 := tendsto_const_nhds (x := ∫ x in a..b, p x * f x ^ 2) |>.sub h
    simpa using h1
  · intro h
    have h1 := tendsto_const_nhds (x := ∫ x in a..b, p x * f x ^ 2) |>.sub h
    simpa using h1

/-- **§21, Théorème — Uniformly convergent eigenfunction series represents `f`:**
if `p > 0` on `[a, b]` (`a < b`), `f` and each `V_s` are continuous, closure holds (`S_N → 0`),
and the partial sums `∑_{s < N} A_s V_s` converge uniformly on `[a, b]` to a continuous function
`F`, then `F(x) = f(x)` for all `x ∈ [a, b]`. -/
theorem uniform_convergence_eq_f {a b : ℝ} (hab : a < b) {p f F : ℝ → ℝ} {V : ℕ → ℝ → ℝ}
    (hp_cont : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hf_cont : ContinuousOn f (Icc a b)) (hF_cont : ContinuousOn F (Icc a b))
    (hV_cont : ∀ s, ContinuousOn (V s) (Icc a b))
    (hclosure : Tendsto (fun N ↦ ∫ x in a..b, p x * fourierRemainder a b p f V N x ^ 2)
      atTop (𝓝 0))
    (hunif : TendstoUniformlyOn
      (fun N x ↦ ∑ s ∈ Finset.range N, fourierCoeff a b p f (V s) * V s x) F atTop (Icc a b)) :
    ∀ x ∈ Icc a b, F x = f x := by
  have hR_unif : TendstoUniformlyOn (fourierRemainder a b p f V) (fun x ↦ f x - F x)
      atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε] with N hN x hx
    have := hN x hx
    rw [Real.dist_eq] at this ⊢
    dsimp only [fourierRemainder]
    simpa [abs_sub_comm, sub_sub_sub_cancel_left] using this
  -- Pass to the limit inside `∫_a^b p R_N² dx → ∫_a^b p (f - F)² dx`.
  have hint_lim : Tendsto (fun N ↦ ∫ x in a..b, p x * fourierRemainder a b p f V N x ^ 2)
      atTop (𝓝 (∫ x in a..b, p x * (f x - F x) ^ 2)) := by
    obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
    obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf_cont.sub hF_cont)
    have hprod_unif : TendstoUniformlyOn
        (fun N x ↦ p x * fourierRemainder a b p f V N x ^ 2)
        (fun x ↦ p x * (f x - F x) ^ 2) atTop (Icc a b) := by
      rw [Metric.tendstoUniformlyOn_iff] at hR_unif ⊢
      intro ε hε
      set C := (max Mp 0 + 1) * (2 * max MR 0 + 2)
      have hC_pos : 0 < C := by positivity
      set δ := min 1 (ε / C) with hδ_def
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hC_pos)
      filter_upwards [hR_unif δ hδ_pos] with N hN x hx
      have hd : |f x - F x - fourierRemainder a b p f V N x| < δ := by
        have h1 := hN x hx
        rw [Real.dist_eq] at h1
        exact h1
      have hp_bd : |p x| ≤ max Mp 0 + 1 := by
        have h1 : |p x| ≤ Mp := by simpa [Real.norm_eq_abs] using hMp x hx
        linarith [le_max_left Mp 0]
      have hR_bd : |f x - F x| ≤ max MR 0 := by
        have h1 : |f x - F x| ≤ MR := by simpa [Real.norm_eq_abs] using hMR x hx
        exact h1.trans (le_max_left MR 0)
      have hRN_bd : |fourierRemainder a b p f V N x| ≤ max MR 0 + 1 := by
        have htri := abs_add_le (fourierRemainder a b p f V N x - (f x - F x)) (f x - F x)
        have hsimp : (fourierRemainder a b p f V N x - (f x - F x)) + (f x - F x) =
            fourierRemainder a b p f V N x := by ring
        rw [hsimp, abs_sub_comm] at htri
        have hδ1 : δ ≤ 1 := min_le_left _ _
        linarith
      have hsum_bd : |f x - F x + fourierRemainder a b p f V N x| ≤ 2 * max MR 0 + 2 := by
        calc |f x - F x + fourierRemainder a b p f V N x|
            ≤ |f x - F x| + |fourierRemainder a b p f V N x| := abs_add_le _ _
          _ ≤ max MR 0 + (max MR 0 + 1) := add_le_add hR_bd hRN_bd
          _ ≤ 2 * max MR 0 + 2 := by linarith
      rw [Real.dist_eq]
      have hfact : p x * (f x - F x) ^ 2 - p x * fourierRemainder a b p f V N x ^ 2 =
          p x * (f x - F x + fourierRemainder a b p f V N x) *
            (f x - F x - fourierRemainder a b p f V N x) := by ring
      rw [hfact, abs_mul, abs_mul]
      calc |p x| * |f x - F x + fourierRemainder a b p f V N x| *
            |f x - F x - fourierRemainder a b p f V N x|
          ≤ (max Mp 0 + 1) * (2 * max MR 0 + 2) *
            |f x - F x - fourierRemainder a b p f V N x| := by
            gcongr
        _ < C * δ := by
            dsimp only [C]
            exact mul_lt_mul_of_pos_left hd hC_pos
        _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    rw [Metric.tendstoUniformlyOn_iff] at hprod_unif
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hprod_unif (ε / (2 * (b - a))) (by positivity))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hRN_cont : ContinuousOn (fourierRemainder a b p f V N) (Icc a b) :=
      hf_cont.sub (continuousOn_finsetSum (Finset.range N) fun s _ ↦
        continuousOn_const.mul (hV_cont s))
    have hint1 : IntervalIntegrable
        (fun x ↦ p x * fourierRemainder a b p f V N x ^ 2) volume a b :=
      (hp_cont.mul (hRN_cont.pow 2)).intervalIntegrable_of_Icc hab.le
    have hint2 : IntervalIntegrable (fun x ↦ p x * (f x - F x) ^ 2) volume a b :=
      (hp_cont.mul ((hf_cont.sub hF_cont).pow 2)).intervalIntegrable_of_Icc hab.le
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hint1 hint2]
    have habs : |∫ x in a..b, (p x * fourierRemainder a b p f V N x ^ 2 - p x * (f x - F x) ^ 2)| ≤
        (ε / (2 * (b - a))) * |b - a| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le hab.le] at hx
      have h1 := hN₀ N hN x (Ioc_subset_Icc_self hx)
      rw [Real.dist_eq, abs_sub_comm] at h1
      simpa [Real.norm_eq_abs] using h1.le
    rw [abs_of_pos hba_pos] at habs
    have hhalf : ε / (2 * (b - a)) * (b - a) = ε / 2 := by field_simp [hba_pos.ne']
    linarith
  have hzero : ∫ x in a..b, p x * (f x - F x) ^ 2 = 0 := tendsto_nhds_unique hint_lim hclosure
  intro x hx
  have hvan := eq_zero_on_Icc_of_integral_eq_zero_of_lt hab
    (hp_cont.mul ((hf_cont.sub hF_cont).pow 2))
    (fun y hy ↦ mul_nonneg (hp_pos y hy).le (sq_nonneg _)) hzero x hx
  have hsq0 : (f x - F x) ^ 2 = 0 := (mul_eq_zero.mp hvan).resolve_left (hp_pos x hx).ne'
  linarith [sq_eq_zero_iff.mp hsq0]

/-- Explicit slope `A` of Steklov's linear boundary-reduction function (§25, Eq. (51)). -/
noncomputable def boundaryCorrectionSlope (a b h H : ℝ) (f : ℝ → ℝ) : ℝ :=
  (H * (h * f a - deriv f a) - h * (H * f b + deriv f b)) /
    (H + h + H * h * (b - a))

/-- Explicit intercept `B` of Steklov's linear boundary-reduction function (§25, Eq. (51)). -/
noncomputable def boundaryCorrectionIntercept (a b h H : ℝ) (f : ℝ → ℝ) : ℝ :=
  ((h * a - 1) * (H * f b + deriv f b) - (1 + H * b) * (h * f a - deriv f a)) /
    (H + h + H * h * (b - a))

/-- **§25, Eq. (51) — Steklov's linear boundary reduction:**
for any `f` differentiable at `a` and `b` and Robin constants `h, H` with
`H + h + H h (b - a) ≠ 0`, setting `f₁(x) = f(x) + A x + B` with the explicit constants `A, B` of
Eq. (51) enforces `f₁'(a) - h f₁(a) = 0` and `f₁'(b) + H f₁(b) = 0`. -/
theorem boundary_reduction_linear {a b h H : ℝ} {f : ℝ → ℝ}
    (hden : H + h + H * h * (b - a) ≠ 0)
    (hfa : DifferentiableAt ℝ f a) (hfb : DifferentiableAt ℝ f b) :
    deriv (fun x ↦ f x + boundaryCorrectionSlope a b h H f * x +
        boundaryCorrectionIntercept a b h H f) a -
      h * (f a + boundaryCorrectionSlope a b h H f * a +
        boundaryCorrectionIntercept a b h H f) = 0 ∧
    deriv (fun x ↦ f x + boundaryCorrectionSlope a b h H f * x +
        boundaryCorrectionIntercept a b h H f) b +
      H * (f b + boundaryCorrectionSlope a b h H f * b +
        boundaryCorrectionIntercept a b h H f) = 0 := by
  set A := boundaryCorrectionSlope a b h H f
  set B := boundaryCorrectionIntercept a b h H f
  set f₁ : ℝ → ℝ := fun x ↦ f x + A * x + B
  have hdf₁a : deriv f₁ a = deriv f a + A := by
    have hd : HasDerivAt f₁ (deriv f a + A) a := by
      have h1 := (hfa.hasDerivAt.add (by simpa using (hasDerivAt_id a).const_mul A)).add_const B
      simpa [f₁] using h1
    exact hd.deriv
  have hdf₁b : deriv f₁ b = deriv f b + A := by
    have hd : HasDerivAt f₁ (deriv f b + A) b := by
      have h1 := (hfb.hasDerivAt.add (by simpa using (hasDerivAt_id b).const_mul A)).add_const B
      simpa [f₁] using h1
    exact hd.deriv
  change deriv f₁ a - h * f₁ a = 0 ∧ deriv f₁ b + H * f₁ b = 0
  rw [hdf₁a, hdf₁b]
  dsimp only [f₁, A, B, boundaryCorrectionSlope, boundaryCorrectionIntercept]
  constructor
  · field_simp [hden]; ring
  · field_simp [hden]; ring

/-! ### Part VI: Heterogeneous heat-equation cooling energy decay and uniqueness (§1) -/

/-- A classical solution `U(ξ, t)` of Steklov's heterogeneous heat equation (1)–(2) on
`[a, b] × [0, T]` with continuous space-time regularity allowing differentiation under the
weighted energy integral. -/
structure IsClassicalHeatSolution (a b T h H : ℝ) (g n l : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop where
  cont_U : ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (Icc a b ×ˢ Icc 0 T)
  diff_t : ∀ ξ ∈ Icc a b, ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (fun s ↦ U ξ s) t
  cont_Ut : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ U p.1 s) p.2) (Icc a b ×ˢ Icc 0 T)
  diff_x : ∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc a b, DifferentiableAt ℝ (fun y ↦ U y t) ξ
  diff_flux : ∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc a b,
    DifferentiableAt ℝ (fun y ↦ n y * deriv (fun z ↦ U z t) y) ξ
  cont_Ux : ∀ t ∈ Icc 0 T, ContinuousOn (fun ξ ↦ deriv (fun y ↦ U y t) ξ) (Icc a b)
  cont_flux' : ∀ t ∈ Icc 0 T,
    ContinuousOn (fun ξ ↦ deriv (fun y ↦ n y * deriv (fun z ↦ U z t) y) ξ) (Icc a b)
  pde : ∀ ξ ∈ Icc a b, ∀ t ∈ Icc 0 T, HeatEqAt g n l U ξ t
  bc : ∀ t ∈ Icc 0 T, HeatRobinBC a b h H n U t

/-- **§1, Eqs. (1)–(2) — Exact cooling-energy dissipation identity:**
for any classical solution `U` of the heterogeneous bar heat equation (1) with Robin boundary
conditions (2), the weighted thermal energy `E(t) = ∫_a^b g(ξ) U(ξ, t)² dξ` satisfies
`dE/dt = -2 (∫_a^b (n U_ξ² + l U²) dξ + H U(b, t)² + h U(a, t)²)`. -/
theorem heat_energy_deriv {a b T h H t : ℝ} (hab : a ≤ b) (ht : t ∈ Ioo 0 T)
    {g n l : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hn : ContinuousOn n (Icc a b))
    (hl : ContinuousOn l (Icc a b))
    (hU : IsClassicalHeatSolution a b T h H g n l U) :
    HasDerivAt (fun s ↦ ∫ ξ in a..b, g ξ * U ξ s ^ 2)
      (-2 * ((∫ ξ in a..b, (n ξ * deriv (fun y ↦ U y t) ξ ^ 2 + l ξ * U ξ t ^ 2)) +
        H * U b t ^ 2 + h * U a t ^ 2)) t := by
  have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  -- Step 1: Differentiate under the integral sign using compact domination on `[a, b] × [0, T]`.
  have hprod_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ 2 * g p.1 * U p.1 p.2 * deriv (fun s ↦ U p.1 s) p.2)
      (Icc a b ×ˢ Icc 0 T) :=
    (((continuousOn_const.mul (hg.comp continuousOn_fst fun p hp ↦ hp.1)).mul hU.cont_U).mul
      hU.cont_Ut)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hprod_cont
  have hF_diff : ∀ ξ ∈ Icc a b, ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun r ↦ g ξ * U ξ r ^ 2)
        (2 * g ξ * U ξ s * deriv (fun r ↦ U ξ r) s) s := by
    intro ξ hξ s hs
    have hsq : HasDerivAt (fun r ↦ U ξ r ^ 2) (2 * U ξ s * deriv (fun r ↦ U ξ r) s) s := by
      simpa [pow_one] using (hU.diff_t ξ hξ s (Ioo_subset_Icc_self hs)).hasDerivAt.fun_pow 2
    convert hsq.const_mul (g ξ) using 1; ring
  have hU_cont_x : ∀ s ∈ Icc 0 T, ContinuousOn (fun ξ ↦ U ξ s) (Icc a b) := fun s hs ↦
    hU.cont_U.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦ ⟨hξ, hs⟩
  have hUt_cont_x : ∀ s ∈ Icc 0 T, ContinuousOn (fun ξ ↦ deriv (fun r ↦ U ξ r) s) (Icc a b) :=
    fun s hs ↦ hU.cont_Ut.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦ ⟨hξ, hs⟩
  have hleibniz := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (x₀ := t) (s := Ioo 0 T)
    (F := fun s ξ ↦ g ξ * U ξ s ^ 2)
    (F' := fun s ξ ↦ 2 * g ξ * U ξ s * deriv (fun r ↦ U ξ r) s)
    (bound := fun _ ↦ M)
    (Ioo_mem_nhds ht.1 ht.2)
    (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hc : ContinuousOn (fun ξ ↦ g ξ * U ξ s ^ 2) (Icc a b) :=
        hg.mul ((hU_cont_x s (Ioo_subset_Icc_self hs)).pow 2)
      exact (hc.mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    ((hg.mul ((hU_cont_x t ht_cc).pow 2)).intervalIntegrable_of_Icc hab)
    (by
      have hc : ContinuousOn (fun ξ ↦ 2 * g ξ * U ξ t * deriv (fun r ↦ U ξ r) t) (Icc a b) :=
        ((continuousOn_const.mul hg).mul (hU_cont_x t ht_cc)).mul (hUt_cont_x t ht_cc)
      exact (hc.mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    (ae_of_all _ fun ξ hξ s hs ↦ by
      rw [uIoc_of_le hab] at hξ
      exact hM (ξ, s) ⟨Ioc_subset_Icc_self hξ, Ioo_subset_Icc_self hs⟩)
    intervalIntegrable_const
    (ae_of_all _ fun ξ hξ s hs ↦ by
      rw [uIoc_of_le hab] at hξ
      exact hF_diff ξ (Ioc_subset_Icc_self hξ) s hs)
  -- Step 2: Substitute the heat PDE (1) and integrate by parts using the Robin BCs (2).
  have hspatial : ∫ ξ in a..b, 2 * g ξ * U ξ t * deriv (fun r ↦ U ξ r) t =
      -2 * ((∫ ξ in a..b, (n ξ * deriv (fun y ↦ U y t) ξ ^ 2 + l ξ * U ξ t ^ 2)) +
        H * U b t ^ 2 + h * U a t ^ 2) := by
    have hprod_deriv : ∀ ξ ∈ uIcc a b,
        HasDerivAt (fun y ↦ U y t * (n y * deriv (fun z ↦ U z t) y))
          (n ξ * deriv (fun y ↦ U y t) ξ ^ 2 +
           U ξ t * deriv (fun y ↦ n y * deriv (fun z ↦ U z t) y) ξ) ξ := by
      intro ξ hξ
      rw [huIcc] at hξ
      convert (hU.diff_x t ht_cc ξ hξ).hasDerivAt.mul (hU.diff_flux t ht_cc ξ hξ).hasDerivAt using 1
      ring
    have hint_p : IntervalIntegrable
        (fun ξ ↦ n ξ * deriv (fun y ↦ U y t) ξ ^ 2 +
                 U ξ t * deriv (fun y ↦ n y * deriv (fun z ↦ U z t) y) ξ) volume a b :=
      ((hn.mul ((hU.cont_Ux t ht_cc).pow 2)).add
        ((hU_cont_x t ht_cc).mul (hU.cont_flux' t ht_cc))).intervalIntegrable_of_Icc hab
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv hint_p
    have hcongr : EqOn
        (fun ξ ↦ n ξ * deriv (fun y ↦ U y t) ξ ^ 2 +
                 U ξ t * deriv (fun y ↦ n y * deriv (fun z ↦ U z t) y) ξ)
        (fun ξ ↦ (n ξ * deriv (fun y ↦ U y t) ξ ^ 2 + l ξ * U ξ t ^ 2) +
                 g ξ * U ξ t * deriv (fun r ↦ U ξ r) t) (uIcc a b) := by
      intro ξ hξ
      rw [huIcc] at hξ
      have hpde := hU.pde ξ hξ t ht_cc
      unfold HeatEqAt at hpde
      linear_combination -U ξ t * hpde
    rw [intervalIntegral.integral_congr hcongr] at hftc
    have hint1 : IntervalIntegrable
        (fun ξ ↦ n ξ * deriv (fun y ↦ U y t) ξ ^ 2 + l ξ * U ξ t ^ 2) volume a b :=
      ((hn.mul ((hU.cont_Ux t ht_cc).pow 2)).add
        (hl.mul ((hU_cont_x t ht_cc).pow 2))).intervalIntegrable_of_Icc hab
    have hint2 : IntervalIntegrable
        (fun ξ ↦ g ξ * U ξ t * deriv (fun r ↦ U ξ r) t) volume a b :=
      ((hg.mul (hU_cont_x t ht_cc)).mul (hUt_cont_x t ht_cc)).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    have hbc := hU.bc t ht_cc
    unfold HeatRobinBC at hbc
    have h2eq : ∫ ξ in a..b, 2 * g ξ * U ξ t * deriv (fun r ↦ U ξ r) t =
        2 * ∫ ξ in a..b, g ξ * U ξ t * deriv (fun r ↦ U ξ r) t := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext ξ; ring
    rw [h2eq]
    linear_combination 2 * (hftc + U b t * hbc.2 - U a t * hbc.1)
  rw [← hspatial]
  exact hleibniz.2

/-- **§1, Exponential cooling decay of weighted thermal energy:**
if `l(ξ) ≥ c g(ξ)` (`c ≥ 0`), `n ≥ 0`, `h, H ≥ 0`, then any classical solution `U` of (1)–(2)
satisfies `∫_a^b g(ξ) U(ξ, t)² dξ ≤ e^{-2 c t} ∫_a^b g(ξ) U(ξ, 0)² dξ` for all `t ∈ [0, T]`. -/
theorem heat_energy_exponential_decay {a b T h H c : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hh : 0 ≤ h) (hH : 0 ≤ H)
    {g n l : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b))
    (hn : ContinuousOn n (Icc a b)) (hn_nonneg : ∀ ξ ∈ Icc a b, 0 ≤ n ξ)
    (hl : ContinuousOn l (Icc a b)) (hl_ge : ∀ ξ ∈ Icc a b, c * g ξ ≤ l ξ)
    (hU : IsClassicalHeatSolution a b T h H g n l U) :
    ∀ t ∈ Icc 0 T,
      ∫ ξ in a..b, g ξ * U ξ t ^ 2 ≤ exp (-2 * c * t) * ∫ ξ in a..b, g ξ * U ξ 0 ^ 2 := by
  let E : ℝ → ℝ := fun s ↦ ∫ ξ in a..b, g ξ * U ξ s ^ 2
  have hE_cont : ContinuousOn E (Icc 0 T) := by
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 * U p.1 p.2 ^ 2) (Icc a b ×ˢ Icc 0 T) :=
      (hg.comp continuousOn_fst fun p hp ↦ hp.1).mul (hU.cont_U.pow 2)
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_cases hab_eq : a = b
    · refine ⟨1, zero_lt_one, fun t _ _ ↦ ?_⟩
      simp [E, hab_eq, hε]
    · have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab hab_eq)
      have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont2
      rw [Metric.uniformContinuousOn_iff] at hunif
      obtain ⟨δ, hδ, hdist⟩ := hunif (ε / (2 * (b - a))) (by positivity)
      refine ⟨δ, hδ, fun t ht hdt ↦ ?_⟩
      have hU_cont_x : ∀ s ∈ Icc 0 T, ContinuousOn (fun ξ ↦ U ξ s) (Icc a b) := fun s hs ↦
        hU.cont_U.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦ ⟨hξ, hs⟩
      have hint1 : IntervalIntegrable (fun ξ ↦ g ξ * U ξ t ^ 2) volume a b :=
        (hg.mul ((hU_cont_x t ht).pow 2)).intervalIntegrable_of_Icc hab
      have hint2 : IntervalIntegrable (fun ξ ↦ g ξ * U ξ t₀ ^ 2) volume a b :=
        (hg.mul ((hU_cont_x t₀ ht₀).pow 2)).intervalIntegrable_of_Icc hab
      rw [Real.dist_eq]
      dsimp only [E]
      rw [← intervalIntegral.integral_sub hint1 hint2]
      have habs : |∫ ξ in a..b, (g ξ * U ξ t ^ 2 - g ξ * U ξ t₀ ^ 2)| ≤
          (ε / (2 * (b - a))) * |b - a| := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ ?_
        rw [uIoc_of_le hab] at hξ
        have hξcc : ξ ∈ Icc a b := Ioc_subset_Icc_self hξ
        have hpair : dist (ξ, t) (ξ, t₀) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdt
        have h1 := hdist (ξ, t) ⟨hξcc, ht⟩ (ξ, t₀) ⟨hξcc, ht₀⟩ hpair
        rw [Real.dist_eq] at h1
        simpa [Real.norm_eq_abs] using h1.le
      rw [abs_of_pos hba] at habs
      have hhalf : ε / (2 * (b - a)) * (b - a) = ε / 2 := by field_simp [hba.ne']
      linarith
  let F : ℝ → ℝ := fun s ↦ exp (2 * c * s) * E s
  have hF_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt F (exp (2 * c * s) *
        (2 * c * E s - 2 * ((∫ ξ in a..b, (n ξ * deriv (fun y ↦ U y s) ξ ^ 2 + l ξ * U ξ s ^ 2)) +
          H * U b s ^ 2 + h * U a s ^ 2))) s := by
    intro s hs
    have hexp : HasDerivAt (fun r ↦ exp (2 * c * r)) (2 * c * exp (2 * c * s)) s := by
      have h1 : HasDerivAt (fun r ↦ 2 * c * r) (2 * c) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * c)
      simpa [mul_comm] using h1.exp
    have hEd := heat_energy_deriv hab hs hg hn hl hU
    convert hexp.mul hEd using 1
    ring
  have hF_anti : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hE_cont
    · intro s hs
      rw [interior_Icc] at hs
      exact (hF_deriv s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hF_deriv s hs).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
      have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
      have hU_cont_x : ContinuousOn (fun ξ ↦ U ξ s) (Icc a b) :=
        hU.cont_U.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦ ⟨hξ, hs_cc⟩
      have hle_int : c * E s ≤
          ∫ ξ in a..b, (n ξ * deriv (fun y ↦ U y s) ξ ^ 2 + l ξ * U ξ s ^ 2) := by
        dsimp only [E]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hab
          (((hg.mul (hU_cont_x.pow 2)).intervalIntegrable_of_Icc hab).const_mul c)
          (((hn.mul ((hU.cont_Ux s hs_cc).pow 2)).add
            (hl.mul (hU_cont_x.pow 2))).intervalIntegrable_of_Icc hab)
          fun ξ hξ ↦ ?_
        have h1 : 0 ≤ n ξ * deriv (fun y ↦ U y s) ξ ^ 2 :=
          mul_nonneg (hn_nonneg ξ hξ) (sq_nonneg _)
        have h2 : c * (g ξ * U ξ s ^ 2) ≤ l ξ * U ξ s ^ 2 := by
          have := mul_le_mul_of_nonneg_right (hl_ge ξ hξ) (sq_nonneg (U ξ s))
          linarith
        linarith
      linarith [mul_nonneg hH (sq_nonneg (U b s)), mul_nonneg hh (sq_nonneg (U a s))]
  intro t ht
  have hle : F t ≤ F 0 := hF_anti ⟨le_rfl, hT⟩ ht ht.1
  dsimp only [F] at hle
  simp only [mul_zero, exp_zero, one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (exp_pos (-2 * c * t)).le
  have hexp_cancel : exp (-2 * c * t) * (exp (2 * c * t) * E t) = E t := by
    rw [← mul_assoc, ← exp_add]
    have : -2 * c * t + 2 * c * t = 0 := by ring
    rw [this, exp_zero, one_mul]
  rw [hexp_cancel] at hmul
  exact hmul

/-- **§1, Eqs. (1)–(3) — Uniqueness of classical solutions of the heterogeneous heat equation:**
if `U₁` and `U₂` both solve (1)–(2) on `[a, b] × [0, T]` (`a < b`, `g > 0`, `n ≥ 0`, `l ≥ 0`,
`h, H ≥ 0`) with the same initial temperature `U₁(ξ, 0) = U₂(ξ, 0)`, then `U₁ = U₂` everywhere on
`[a, b] × [0, T]`. -/
theorem heat_solution_unique {a b T h H : ℝ} (hab : a < b) (hT : 0 ≤ T)
    (hh : 0 ≤ h) (hH : 0 ≤ H)
    {g n l : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hg_pos : ∀ ξ ∈ Icc a b, 0 < g ξ)
    (hn : ContinuousOn n (Icc a b)) (hn_nonneg : ∀ ξ ∈ Icc a b, 0 ≤ n ξ)
    (hl : ContinuousOn l (Icc a b)) (hl_nonneg : ∀ ξ ∈ Icc a b, 0 ≤ l ξ)
    (hU₁ : IsClassicalHeatSolution a b T h H g n l U₁)
    (hU₂ : IsClassicalHeatSolution a b T h H g n l U₂)
    (hinit : ∀ ξ ∈ Icc a b, U₁ ξ 0 = U₂ ξ 0) :
    ∀ ξ ∈ Icc a b, ∀ t ∈ Icc 0 T, U₁ ξ t = U₂ ξ t := by
  let W : ℝ → ℝ → ℝ := fun ξ t ↦ U₁ ξ t - U₂ ξ t
  let Wt : ℝ → ℝ → ℝ := fun ξ t ↦ deriv (fun s ↦ U₁ ξ s) t - deriv (fun s ↦ U₂ ξ s) t
  let Wx : ℝ → ℝ → ℝ := fun ξ t ↦ deriv (fun y ↦ U₁ y t) ξ - deriv (fun y ↦ U₂ y t) ξ
  let Flux : ℝ → ℝ → ℝ := fun ξ t ↦
    n ξ * deriv (fun y ↦ U₁ y t) ξ - n ξ * deriv (fun y ↦ U₂ y t) ξ
  let Flux' : ℝ → ℝ → ℝ := fun ξ t ↦
    deriv (fun y ↦ n y * deriv (fun z ↦ U₁ z t) y) ξ -
    deriv (fun y ↦ n y * deriv (fun z ↦ U₂ z t) y) ξ
  have hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Icc a b ×ˢ Icc 0 T) :=
    hU₁.cont_U.sub hU₂.cont_U
  have hWt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Wt p.1 p.2) (Icc a b ×ˢ Icc 0 T) :=
    hU₁.cont_Ut.sub hU₂.cont_Ut
  have hW_cont_x : ∀ s ∈ Icc 0 T, ContinuousOn (fun ξ ↦ W ξ s) (Icc a b) := fun s hs ↦
    hW_cont.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦ ⟨hξ, hs⟩
  have hWt_cont_x : ∀ s ∈ Icc 0 T, ContinuousOn (fun ξ ↦ Wt ξ s) (Icc a b) := fun s hs ↦
    hWt_cont.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦ ⟨hξ, hs⟩
  let E : ℝ → ℝ := fun s ↦ ∫ ξ in a..b, g ξ * W ξ s ^ 2
  have hE_cont : ContinuousOn E (Icc 0 T) := by
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 * W p.1 p.2 ^ 2) (Icc a b ×ˢ Icc 0 T) :=
      (hg.comp continuousOn_fst fun p hp ↦ hp.1).mul (hW_cont.pow 2)
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hba : 0 < b - a := sub_pos.mpr hab
    have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont2
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ, hdist⟩ := hunif (ε / (2 * (b - a))) (by positivity)
    refine ⟨δ, hδ, fun t ht hdt ↦ ?_⟩
    have hint1 : IntervalIntegrable (fun ξ ↦ g ξ * W ξ t ^ 2) volume a b :=
      (hg.mul ((hW_cont_x t ht).pow 2)).intervalIntegrable_of_Icc hab.le
    have hint2 : IntervalIntegrable (fun ξ ↦ g ξ * W ξ t₀ ^ 2) volume a b :=
      (hg.mul ((hW_cont_x t₀ ht₀).pow 2)).intervalIntegrable_of_Icc hab.le
    rw [Real.dist_eq]
    dsimp only [E]
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have habs : |∫ ξ in a..b, (g ξ * W ξ t ^ 2 - g ξ * W ξ t₀ ^ 2)| ≤
        (ε / (2 * (b - a))) * |b - a| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ ?_
      rw [uIoc_of_le hab.le] at hξ
      have hξcc : ξ ∈ Icc a b := Ioc_subset_Icc_self hξ
      have hpair : dist (ξ, t) (ξ, t₀) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdt
      have h1 := hdist (ξ, t) ⟨hξcc, ht⟩ (ξ, t₀) ⟨hξcc, ht₀⟩ hpair
      rw [Real.dist_eq] at h1
      simpa [Real.norm_eq_abs] using h1.le
    rw [abs_of_pos hba] at habs
    have hhalf : ε / (2 * (b - a)) * (b - a) = ε / 2 := by field_simp [hba.ne']
    linarith
  have hE_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt E (-2 * ((∫ ξ in a..b, (n ξ * Wx ξ t ^ 2 + l ξ * W ξ t ^ 2)) +
        H * W b t ^ 2 + h * W a t ^ 2)) t := by
    intro t ht
    have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
    have hprod_cont : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * g p.1 * W p.1 p.2 * Wt p.1 p.2)
        (Icc a b ×ˢ Icc 0 T) :=
      (((continuousOn_const.mul (hg.comp continuousOn_fst fun p hp ↦ hp.1)).mul hW_cont).mul
        hWt_cont)
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hprod_cont
    have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := a) (b := b) (x₀ := t) (s := Ioo 0 T)
      (F := fun s ξ ↦ g ξ * W ξ s ^ 2)
      (F' := fun s ξ ↦ 2 * g ξ * W ξ s * Wt ξ s)
      (bound := fun _ ↦ M)
      (Ioo_mem_nhds ht.1 ht.2)
      (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        have hc : ContinuousOn (fun ξ ↦ g ξ * W ξ s ^ 2) (Icc a b) :=
          hg.mul ((hW_cont_x s (Ioo_subset_Icc_self hs)).pow 2)
        exact (hc.mono (by rw [uIoc_of_le hab.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc)
      ((hg.mul ((hW_cont_x t ht_cc).pow 2)).intervalIntegrable_of_Icc hab.le)
      (by
        have hc : ContinuousOn (fun ξ ↦ 2 * g ξ * W ξ t * Wt ξ t) (Icc a b) :=
          ((continuousOn_const.mul hg).mul (hW_cont_x t ht_cc)).mul (hWt_cont_x t ht_cc)
        exact (hc.mono (by rw [uIoc_of_le hab.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc)
      (ae_of_all _ fun ξ hξ s hs ↦ by
        rw [uIoc_of_le hab.le] at hξ
        exact hM (ξ, s) ⟨Ioc_subset_Icc_self hξ, Ioo_subset_Icc_self hs⟩)
      intervalIntegrable_const
      (ae_of_all _ fun ξ hξ s hs ↦ by
        rw [uIoc_of_le hab.le] at hξ
        have hξcc := Ioc_subset_Icc_self hξ
        have hscc := Ioo_subset_Icc_self hs
        have hWt' : HasDerivAt (fun r ↦ W ξ r) (Wt ξ s) s :=
          (hU₁.diff_t ξ hξcc s hscc).hasDerivAt.sub (hU₂.diff_t ξ hξcc s hscc).hasDerivAt
        have hsq : HasDerivAt (fun r ↦ W ξ r ^ 2) (2 * W ξ s * Wt ξ s) s := by
          simpa [pow_one] using hWt'.fun_pow 2
        convert hsq.const_mul (g ξ) using 1; ring)
    have hspatial : ∫ ξ in a..b, 2 * g ξ * W ξ t * Wt ξ t =
        -2 * ((∫ ξ in a..b, (n ξ * Wx ξ t ^ 2 + l ξ * W ξ t ^ 2)) +
          H * W b t ^ 2 + h * W a t ^ 2) := by
      have hprod_deriv : ∀ ξ ∈ uIcc a b,
          HasDerivAt (fun y ↦ W y t * Flux y t) (n ξ * Wx ξ t ^ 2 + W ξ t * Flux' ξ t) ξ := by
        intro ξ hξ
        rw [huIcc] at hξ
        have h1 : HasDerivAt (fun y ↦ W y t) (Wx ξ t) ξ :=
          (hU₁.diff_x t ht_cc ξ hξ).hasDerivAt.sub (hU₂.diff_x t ht_cc ξ hξ).hasDerivAt
        have h2 : HasDerivAt (fun y ↦ Flux y t) (Flux' ξ t) ξ :=
          (hU₁.diff_flux t ht_cc ξ hξ).hasDerivAt.sub (hU₂.diff_flux t ht_cc ξ hξ).hasDerivAt
        convert h1.mul h2 using 1
        dsimp only [Wx, Flux]; ring
      have hWx_cont : ContinuousOn (fun ξ ↦ Wx ξ t) (Icc a b) :=
        (hU₁.cont_Ux t ht_cc).sub (hU₂.cont_Ux t ht_cc)
      have hFlux'_cont : ContinuousOn (fun ξ ↦ Flux' ξ t) (Icc a b) :=
        (hU₁.cont_flux' t ht_cc).sub (hU₂.cont_flux' t ht_cc)
      have hint_p : IntervalIntegrable
          (fun ξ ↦ n ξ * Wx ξ t ^ 2 + W ξ t * Flux' ξ t) volume a b :=
        ((hn.mul (hWx_cont.pow 2)).add
          ((hW_cont_x t ht_cc).mul hFlux'_cont)).intervalIntegrable_of_Icc hab.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv hint_p
      have hcongr : EqOn (fun ξ ↦ n ξ * Wx ξ t ^ 2 + W ξ t * Flux' ξ t)
          (fun ξ ↦ (n ξ * Wx ξ t ^ 2 + l ξ * W ξ t ^ 2) + g ξ * W ξ t * Wt ξ t) (uIcc a b) := by
        intro ξ hξ
        rw [huIcc] at hξ
        have h1 := hU₁.pde ξ hξ t ht_cc
        have h2 := hU₂.pde ξ hξ t ht_cc
        unfold HeatEqAt at h1 h2
        dsimp only [W, Wt, Flux']
        linear_combination -(U₁ ξ t - U₂ ξ t) * (h1 - h2)
      rw [intervalIntegral.integral_congr hcongr] at hftc
      have hint1 : IntervalIntegrable (fun ξ ↦ n ξ * Wx ξ t ^ 2 + l ξ * W ξ t ^ 2) volume a b :=
        ((hn.mul (hWx_cont.pow 2)).add
          (hl.mul ((hW_cont_x t ht_cc).pow 2))).intervalIntegrable_of_Icc hab.le
      have hint2 : IntervalIntegrable (fun ξ ↦ g ξ * W ξ t * Wt ξ t) volume a b :=
        ((hg.mul (hW_cont_x t ht_cc)).mul (hWt_cont_x t ht_cc)).intervalIntegrable_of_Icc hab.le
      rw [intervalIntegral.integral_add hint1 hint2] at hftc
      have hbc1 := hU₁.bc t ht_cc; have hbc2 := hU₂.bc t ht_cc
      unfold HeatRobinBC at hbc1 hbc2
      have h2eq : ∫ ξ in a..b, 2 * g ξ * W ξ t * Wt ξ t =
          2 * ∫ ξ in a..b, g ξ * W ξ t * Wt ξ t := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; funext ξ; ring
      rw [h2eq]
      dsimp only [W, Flux] at hftc ⊢
      linear_combination 2 * (hftc + (U₁ b t - U₂ b t) * (hbc1.2 - hbc2.2) -
        (U₁ a t - U₂ a t) * (hbc1.1 - hbc2.1))
    rw [← hspatial]
    exact hleib.2
  have hE_anti : AntitoneOn E (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hE_cont
    · intro t ht; rw [interior_Icc] at ht
      exact (hE_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hE_deriv t ht).deriv]
      have hint_nn : 0 ≤ ∫ ξ in a..b, (n ξ * Wx ξ t ^ 2 + l ξ * W ξ t ^ 2) :=
        integral_nonneg hab.le fun ξ hξ ↦
          add_nonneg (mul_nonneg (hn_nonneg ξ hξ) (sq_nonneg _))
                     (mul_nonneg (hl_nonneg ξ hξ) (sq_nonneg _))
      linarith [mul_nonneg hH (sq_nonneg (W b t)), mul_nonneg hh (sq_nonneg (W a t))]
  have hE0 : E 0 = 0 := by
    dsimp only [E, W]
    have hcongr : EqOn (fun ξ ↦ g ξ * (U₁ ξ 0 - U₂ ξ 0) ^ 2) (fun _ ↦ (0 : ℝ)) (uIcc a b) := by
      intro ξ hξ; rw [uIcc_of_le hab.le] at hξ; dsimp only; rw [hinit ξ hξ]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  intro ξ hξ t ht
  have hEt_le : E t ≤ 0 := (hE_anti ⟨le_rfl, hT⟩ ht ht.1).trans hE0.le
  have hEt_ge : 0 ≤ E t :=
    integral_nonneg hab.le fun y hy ↦ mul_nonneg (hg_pos y hy).le (sq_nonneg _)
  have hEt_zero : E t = 0 := le_antisymm hEt_le hEt_ge
  have hvan := eq_zero_on_Icc_of_integral_eq_zero_of_lt hab
    (hg.mul ((hW_cont_x t ht).pow 2))
    (fun y hy ↦ mul_nonneg (hg_pos y hy).le (sq_nonneg _)) hEt_zero ξ hξ
  have hsq0 : W ξ t ^ 2 = 0 := (mul_eq_zero.mp hvan).resolve_left (hg_pos ξ hξ).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

end SovietLean.Steklov1901

