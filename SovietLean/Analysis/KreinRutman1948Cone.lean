module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Krein and Rutman (1948), *Linear operators leaving invariant a cone in a Banach space*

Entry: `entries/analysis/1948-krein-rutman-cone-operators/`.

M. G. Krein and M. A. Rutman's monumental 1948 memoir in *Uspekhi Matematicheskikh Nauk*
**3** (1948), no. 1(23), 3–95 (*Линейные операторы, оставляющие инвариантным конус в пространстве
Банаха*; English translation in *Amer. Math. Soc. Transl.*, Ser. 1, No. 26 (1950), reprinted in
Vol. 10 (1962), 199–325) founded the geometric theory of cones in Banach spaces and generalized
the classical Perron–Frobenius theorems for positive matrices to linear operators preserving a
cone.

This file formalizes the core cone-geometric and spectral theory of Krein–Rutman (1948) with zero
`sorry`s and zero custom axioms:
1. **Proper, Closed, Solid Cones & Partial Order (§1):**
   - `ProperSolidCone E`: a closed convex pointed cone `K ⊆ E` with nonempty interior in a real
     normed space `E`, together with the induced cone order `K.le x y ↔ y - x ∈ K` and strict
     interior order `K.lt x y ↔ y - x ∈ interior K`.
   - Partial-order axioms (`cone_le_refl`, `cone_le_trans`, `cone_le_antisymm`), interior stability
     (`add_interior_mem_interior`, `smul_mem_interior`), and the order-unit property
     (`exists_le_smul_of_mem_interior`, `exists_abs_le_smul_of_mem_interior`).
2. **Dual Cone, Bipolar Separation, Strictly Positive Functionals, & Krein's Extension Theorem
   (§1–§2):**
   - `dualCone K`: the dual cone `{f : StrongDual ℝ E | ∀ x ∈ K, 0 ≤ f x}`, proved closed, convex,
     pointed, and strictly positive on `interior K` (`dualCone_pos_of_mem_interior`).
   - `mem_cone_iff_dualCone` and `exists_dualCone_pos`: Hahn–Banach bipolar characterization of `K`
     and separation of nonzero cone elements.
   - `continuous_of_nonneg_on_cone`: automatic continuity of every cone-positive linear functional
     on a normed space with a solid cone.
   - `krein_extension_theorem` (Theorem 1.1 of Krein–Rutman 1948): any cone-positive linear
     functional on a subspace containing an interior point of `K` extends to a continuous
     cone-positive functional in `K*`.
   - `krein_exists_strictly_positive_functional_separable` and
     `krein_exists_strictly_positive_functional`: existence of a strictly positive functional in
     `K*` for every separable (in particular finite-dimensional) real normed space.
   - `mem_interior_dualCone_iff` and `dualProperSolidCone`: in finite dimensions, `interior K*`
     consists precisely of the strictly positive functionals on `K \ {0}`, so `K*` is itself a
     `ProperSolidCone (StrongDual ℝ E)`.
3. **Strong Krein–Rutman Theorem (Brouwer-free Collatz–Wielandt Proof):**
   - `strong_krein_rutman_exists`: for a strongly positive operator `T` (`T (K \ {0}) ⊆ interior K`)
     on a nontrivial finite-dimensional real normed space, the Collatz–Wielandt supremum
     `r = sup {t ≥ 0 | ∃ x ∈ K \ {0}, t • x ≤_K T x} > 0` is attained by an interior eigenvector
     `v ∈ interior K` with `T v = r • v`.
   - `strong_krein_rutman_unique_positive_eigenvector`, `strong_krein_rutman_simple_and_real_spectral_gap`,
     `strong_krein_rutman_eigenspace_simple`, `strong_krein_rutman_real_eigenvalue_strict`,
     `strong_krein_rutman_complex_spectral_gap`: simplicity of the `r`-eigenspace, uniqueness of the
     positive eigenvector, and strict spectral-radius dominance `|μ| < r` (for every real
     eigenvalue `μ ≠ r`) and `√(a² + b²) < r` (for every non-real eigenvalue `a + i b`).
   - `strong_krein_rutman_dual`: existence and uniqueness of a strictly positive dual eigenvector
     `f ∈ interior K*` with `T* f = r • f`.
   - `collatz_wielandt_cone_minimax` and `collatz_wielandt_dual_minimax`: both the cone-order and
     dual-functional-ratio Collatz–Wielandt minimax characterizations of `r`.
4. **Weak Krein–Rutman Theorem (Theorem 6.1 of Krein–Rutman 1948):**
   - `weak_krein_rutman`, `weak_krein_rutman_primal`, `weak_krein_rutman_dual`,
     `weak_krein_rutman_spectral_radius_inf`: by rank-one interior perturbation
     `T_ε x = T x + ε (φ x) • u` and passage to the limit `ε → 0⁺`, every cone-preserving operator
     `T` (`T(K) ⊆ K`) possesses a spectral-radius eigenvalue `r ≥ 0` with both a primal eigenvector
     `v ∈ K \ {0}` and a dual eigenvector `f ∈ K* \ {0}` dominating every real and complex
     eigenvalue of `T`.
5. **Perron–Frobenius Specialization (`ℝ^n` with the Non-Negative Orthant `ℝ_+^n`):**
   - `nonnegOrthant`, `mem_interior_nonnegOrthant_iff`: the positive orthant as a
     `ProperSolidCone (Fin n → ℝ)`.
   - `perron_positive_matrix`: Perron's theorem (1907) for entrywise strictly positive matrices,
     including right and left strictly positive eigenvectors, simplicity, strict real and complex
     spectral gaps, and Collatz–Wielandt minimax.
   - `frobenius_nonneg_matrix`: Frobenius's spectral-radius theorem for entrywise non-negative
     matrices, including non-negative right and left eigenvectors and spectral-radius dominance.
-/

@[expose] public section

open Filter Topology Set TopologicalSpace
open scoped BigOperators Pointwise Matrix

namespace SovietLean.KreinRutman1948

/-! ### Section 1: Proper, Closed, Solid Cones & Partial Order (§1) -/

/-- A proper (pointed), closed, solid convex cone in a real normed space `E`, following
Krein–Rutman (1948, §1). -/
structure ProperSolidCone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  carrier : Set E
  add_mem' : ∀ {x y : E}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  smul_mem' : ∀ {t : ℝ} {x : E}, 0 ≤ t → x ∈ carrier → t • x ∈ carrier
  isClosed' : IsClosed carrier
  pointed' : ∀ {x : E}, x ∈ carrier → -x ∈ carrier → x = 0
  solid' : (interior carrier).Nonempty

instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SetLike (ProperSolidCone E) E where
  coe K := K.carrier
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr

namespace ProperSolidCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem add_mem (K : ProperSolidCone E) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    x + y ∈ K := K.add_mem' hx hy

theorem smul_mem (K : ProperSolidCone E) {t : ℝ} {x : E} (ht : 0 ≤ t) (hx : x ∈ K) :
    t • x ∈ K := K.smul_mem' ht hx

theorem isClosed (K : ProperSolidCone E) : IsClosed (K : Set E) := K.isClosed'

theorem pointed (K : ProperSolidCone E) {x : E} (hx : x ∈ K) (hnx : -x ∈ K) :
    x = 0 := K.pointed' hx hnx

theorem solid (K : ProperSolidCone E) : (interior (K : Set E)).Nonempty := K.solid'

theorem zero_mem (K : ProperSolidCone E) : (0 : E) ∈ K := by
  rcases K.solid with ⟨u, hu⟩
  have huK : u ∈ K := interior_subset hu
  simpa using K.smul_mem (le_refl (0 : ℝ)) huK

theorem convex (K : ProperSolidCone E) : Convex ℝ (K : Set E) := by
  intro x hx y hy a b ha hb _
  exact K.add_mem (K.smul_mem ha hx) (K.smul_mem hb hy)

/-- Forget topological/pointed/solid structure to obtain a Mathlib `ConvexCone ℝ E`. -/
def toConvexCone (K : ProperSolidCone E) : ConvexCone ℝ E where
  carrier := (K : Set E)
  smul_mem' _ hc _ hx := K.smul_mem hc.le hx
  add_mem' _ hx _ hy := K.add_mem hx hy

theorem not_zero_mem_interior [Nontrivial E] (K : ProperSolidCone E) :
    (0 : E) ∉ interior (K : Set E) := by
  intro h0
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0) with ⟨ε, hε, hball⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set z : E := (ε / (2 * ‖y‖)) • y
  have hz_norm : ‖z‖ = ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hz_mem : z ∈ K := hball (by rw [Metric.mem_ball, dist_zero_right, hz_norm]; linarith)
  have hnz_mem : -z ∈ K := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, hz_norm]; linarith)
  have hz0 : z = 0 := K.pointed hz_mem hnz_mem
  have : ‖z‖ = 0 := by rw [hz0, norm_zero]
  linarith

theorem ne_zero_of_mem_interior [Nontrivial E] (K : ProperSolidCone E) {u : E}
    (hu : u ∈ interior (K : Set E)) : u ≠ 0 := by
  intro h0
  exact K.not_zero_mem_interior (h0 ▸ hu)

theorem exists_nonzero_mem [Nontrivial E] (K : ProperSolidCone E) :
    ∃ x ∈ K, x ≠ 0 := by
  rcases K.solid with ⟨u, hu⟩
  exact ⟨u, interior_subset hu, K.ne_zero_of_mem_interior hu⟩

/-- The partial order induced by the cone `K`: `x ≤_K y ↔ y - x ∈ K`. -/
def le (K : ProperSolidCone E) (x y : E) : Prop := y - x ∈ K

/-- The strict interior order induced by `K`: `x <_K y ↔ y - x ∈ interior K`. -/
def lt (K : ProperSolidCone E) (x y : E) : Prop := y - x ∈ interior (K : Set E)

end ProperSolidCone

section ConeOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cone_le_refl (K : ProperSolidCone E) (x : E) : K.le x x := by
  simpa [ProperSolidCone.le] using K.zero_mem

theorem cone_le_trans (K : ProperSolidCone E) {x y z : E}
    (hxy : K.le x y) (hyz : K.le y z) : K.le x z := by
  have h : z - x = (z - y) + (y - x) := by abel
  rw [ProperSolidCone.le, h]
  exact K.add_mem hyz hxy

theorem cone_le_antisymm (K : ProperSolidCone E) {x y : E}
    (hxy : K.le x y) (hyx : K.le y x) : x = y := by
  have h1 : y - x ∈ K := hxy
  have h2 : -(y - x) ∈ K := by rw [neg_sub]; exact hyx
  exact (sub_eq_zero.mp (K.pointed h1 h2)).symm

theorem cone_le_add (K : ProperSolidCone E) {x₁ y₁ x₂ y₂ : E}
    (h1 : K.le x₁ y₁) (h2 : K.le x₂ y₂) : K.le (x₁ + x₂) (y₁ + y₂) := by
  have h : (y₁ + y₂) - (x₁ + x₂) = (y₁ - x₁) + (y₂ - x₂) := by abel
  rw [ProperSolidCone.le, h]
  exact K.add_mem h1 h2

theorem cone_le_smul (K : ProperSolidCone E) {t : ℝ} {x y : E}
    (ht : 0 ≤ t) (hxy : K.le x y) : K.le (t • x) (t • y) := by
  rw [ProperSolidCone.le, ← smul_sub]
  exact K.smul_mem ht hxy

theorem cone_le_of_lt (K : ProperSolidCone E) {x y : E} (h : K.lt x y) : K.le x y :=
  interior_subset h

/-- Adding any cone element to an interior point stays in the interior:
`K + interior K ⊆ interior K`. -/
theorem add_interior_mem_interior (K : ProperSolidCone E) {x u : E}
    (hx : x ∈ K) (hu : u ∈ interior (K : Set E)) :
    x + u ∈ interior (K : Set E) := by
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu) with ⟨ε, hε, hball⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ε, hε, fun y hy => ?_⟩
  have hsub : y - x ∈ Metric.ball u ε := by
    rw [Metric.mem_ball] at hy ⊢
    simpa [dist_eq_norm, sub_sub_eq_add_sub, add_comm, sub_add_eq_sub_sub] using hy
  have hmem : y - x ∈ K := hball hsub
  have heq : y = x + (y - x) := by abel
  rw [heq]
  exact K.add_mem hx hmem

theorem interior_add_mem_interior (K : ProperSolidCone E) {u x : E}
    (hu : u ∈ interior (K : Set E)) (hx : x ∈ K) :
    u + x ∈ interior (K : Set E) := by
  rw [add_comm]
  exact add_interior_mem_interior K hx hu

/-- Positive scaling preserves `interior K`. -/
theorem smul_mem_interior (K : ProperSolidCone E) {t : ℝ} {u : E}
    (ht : 0 < t) (hu : u ∈ interior (K : Set E)) :
    t • u ∈ interior (K : Set E) := by
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu) with ⟨ε, hε, hball⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨t * ε, mul_pos ht hε, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hsub : t⁻¹ • y ∈ Metric.ball u ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : t⁻¹ • y - u = t⁻¹ • (y - t • u) := by
      rw [smul_sub, inv_smul_smul₀ ht.ne']
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    calc t⁻¹ * ‖y - t • u‖ < t⁻¹ * (t * ε) := by
            exact mul_lt_mul_of_pos_left hy (inv_pos.mpr ht)
      _ = ε := by field_simp
  have hmem : t⁻¹ • y ∈ K := hball hsub
  have hy_eq : y = t • (t⁻¹ • y) := by rw [smul_inv_smul₀ ht.ne']
  rw [hy_eq]
  exact K.smul_mem ht.le hmem

theorem cone_lt_of_le_of_lt (K : ProperSolidCone E) {x y z : E}
    (hxy : K.le x y) (hyz : K.lt y z) : K.lt x z := by
  have h : z - x = (y - x) + (z - y) := by abel
  rw [ProperSolidCone.lt, h]
  exact add_interior_mem_interior K hxy hyz

theorem cone_lt_of_lt_of_le (K : ProperSolidCone E) {x y z : E}
    (hxy : K.lt x y) (hyz : K.le y z) : K.lt x z := by
  have h : z - x = (z - y) + (y - x) := by abel
  rw [ProperSolidCone.lt, h]
  exact add_interior_mem_interior K hyz hxy

theorem cone_lt_trans (K : ProperSolidCone E) {x y z : E}
    (hxy : K.lt x y) (hyz : K.lt y z) : K.lt x z :=
  cone_lt_of_le_of_lt K (cone_le_of_lt K hxy) hyz

/-- Order-unit property of interior points of `K` (Krein–Rutman 1948, §1):
for every `u ∈ interior K` and every `x ∈ E`, there exists `t > 0` with `x ≤_K t • u`. -/
theorem exists_le_smul_of_mem_interior (K : ProperSolidCone E) {u : E}
    (hu : u ∈ interior (K : Set E)) (x : E) :
    ∃ t : ℝ, 0 < t ∧ K.le x (t • u) := by
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu) with ⟨ε, hε, hball⟩
  set t : ℝ := (‖x‖ + 1) / ε
  have ht : 0 < t := by positivity
  refine ⟨t, ht, ?_⟩
  have hmem : u - t⁻¹ • x ∈ Metric.ball u ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    have hnorm : ‖x‖ < ‖x‖ + 1 := by linarith
    calc t⁻¹ * ‖x‖ = ε * (‖x‖ / (‖x‖ + 1)) := by
            simp only [t]; field_simp
      _ < ε * 1 := by
            apply mul_lt_mul_of_pos_left _ hε
            rw [div_lt_one (by positivity)]
            exact hnorm
      _ = ε := mul_one ε
  have hK : u - t⁻¹ • x ∈ K := hball hmem
  rw [ProperSolidCone.le]
  have heq : t • u - x = t • (u - t⁻¹ • x) := by
    rw [smul_sub, smul_inv_smul₀ ht.ne']
  rw [heq]
  exact K.smul_mem ht.le hK

/-- Symmetric order-unit property: for every `u ∈ interior K` and `x ∈ E`, there exists
`t > 0` with `-t • u ≤_K x ≤_K t • u`. -/
theorem exists_abs_le_smul_of_mem_interior (K : ProperSolidCone E) {u : E}
    (hu : u ∈ interior (K : Set E)) (x : E) :
    ∃ t : ℝ, 0 < t ∧ K.le (-(t • u)) x ∧ K.le x (t • u) := by
  obtain ⟨t₁, ht₁, h1⟩ := exists_le_smul_of_mem_interior K hu x
  obtain ⟨t₂, ht₂, h2⟩ := exists_le_smul_of_mem_interior K hu (-x)
  set t := max t₁ t₂
  have ht : 0 < t := lt_of_lt_of_le ht₁ (le_max_left _ _)
  refine ⟨t, ht, ?_, ?_⟩
  · have h2' : K.le (-(t₂ • u)) x := by
      rw [ProperSolidCone.le, sub_neg_eq_add]
      simpa [ProperSolidCone.le, sub_neg_eq_add, add_comm] using h2
    have hdiff : K.le (-(t • u)) (-(t₂ • u)) := by
      rw [ProperSolidCone.le, sub_neg_eq_add, neg_add_eq_sub, ← sub_smul]
      exact K.smul_mem (sub_nonneg.mpr (le_max_right _ _)) (interior_subset hu)
    exact cone_le_trans K hdiff h2'
  · have hdiff : K.le (t₁ • u) (t • u) := by
      rw [ProperSolidCone.le, ← sub_smul]
      exact K.smul_mem (sub_nonneg.mpr (le_max_left _ _)) (interior_subset hu)
    exact cone_le_trans K h1 hdiff

end ConeOrder

/-! ### Section 2: Dual Cone, Separation, Strictly Positive Functionals, & Krein's Extension (§1–§2) -/

section DualCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dual cone `K* = {f ∈ E* | ∀ x ∈ K, 0 ≤ f x}` of a proper solid cone `K`. -/
def dualCone (K : ProperSolidCone E) : Set (StrongDual ℝ E) :=
  {f : StrongDual ℝ E | ∀ x ∈ K, 0 ≤ f x}

theorem zero_mem_dualCone (K : ProperSolidCone E) : (0 : StrongDual ℝ E) ∈ dualCone K :=
  fun _ _ => le_refl 0

theorem add_mem_dualCone (K : ProperSolidCone E) {f g : StrongDual ℝ E}
    (hf : f ∈ dualCone K) (hg : g ∈ dualCone K) : f + g ∈ dualCone K :=
  fun x hx => add_nonneg (hf x hx) (hg x hx)

theorem smul_mem_dualCone (K : ProperSolidCone E) {t : ℝ} {f : StrongDual ℝ E}
    (ht : 0 ≤ t) (hf : f ∈ dualCone K) : t • f ∈ dualCone K :=
  fun x hx => mul_nonneg ht (hf x hx)

theorem convex_dualCone (K : ProperSolidCone E) : Convex ℝ (dualCone K) := by
  intro f hf g hg a b ha hb _
  exact add_mem_dualCone K (smul_mem_dualCone K ha hf) (smul_mem_dualCone K hb hg)

theorem isClosed_dualCone (K : ProperSolidCone E) : IsClosed (dualCone K) := by
  have heq : dualCone K = ⋂ x ∈ (K : Set E), {f : StrongDual ℝ E | 0 ≤ f x} := by
    ext f; simp [dualCone]
  rw [heq]
  exact isClosed_biInter fun x _ =>
    isClosed_le continuous_const (ContinuousLinearMap.apply ℝ ℝ x).continuous

/-- Any nonzero functional in `K*` is strictly positive on `interior K`. -/
theorem dualCone_pos_of_mem_interior (K : ProperSolidCone E) {f : StrongDual ℝ E}
    (hf : f ∈ dualCone K) (hf0 : f ≠ 0) {u : E} (hu : u ∈ interior (K : Set E)) :
    0 < f u := by
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu) with ⟨ε, hε, hball⟩
  have hex : ∃ y : E, f y ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (ContinuousLinearMap.ext h)
  rcases hex with ⟨y, hy⟩
  set y' : E := if 0 < f y then y else -y
  have hy'_pos : 0 < f y' := by
    dsimp only [y']
    split_ifs with h
    · exact h
    · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hy)
  have hy'_ne : y' ≠ 0 := by
    intro h0; rw [h0, map_zero] at hy'_pos; exact lt_irrefl 0 hy'_pos
  have hy'_norm : 0 < ‖y'‖ := norm_pos_iff.mpr hy'_ne
  set z : E := (ε / (2 * ‖y'‖)) • y'
  have hz_norm : ‖z‖ = ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hmem : u - z ∈ K := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hz_norm]; linarith)
  have hnonneg : 0 ≤ f (u - z) := hf (u - z) hmem
  have hfz : 0 < f z := by
    rw [map_smul, smul_eq_mul]
    exact mul_pos (by positivity) hy'_pos
  rw [map_sub] at hnonneg
  linarith

/-- Because `K` is solid, its dual cone `K*` is pointed (`K* ∩ (-K*) = {0}`). -/
theorem pointed_dualCone (K : ProperSolidCone E) {f : StrongDual ℝ E}
    (hf : f ∈ dualCone K) (hnf : -f ∈ dualCone K) : f = 0 := by
  by_contra hf0
  rcases K.solid with ⟨u, hu⟩
  have hpos : 0 < f u := dualCone_pos_of_mem_interior K hf hf0 hu
  have hneg : 0 ≤ (-f) u := hnf u (interior_subset hu)
  change 0 ≤ -(f u) at hneg
  linarith

/-- Bipolar / Hahn–Banach separation characterization of a closed convex cone (Krein–Rutman 1948, §1):
`x ∈ K` if and only if `f x ≥ 0` for every `f ∈ K*`. -/
theorem mem_cone_iff_dualCone (K : ProperSolidCone E) (x : E) :
    x ∈ K ↔ ∀ f ∈ dualCone K, 0 ≤ f x := by
  constructor
  · intro hx f hf
    exact hf x hx
  · intro h
    by_contra hx
    obtain ⟨f, u, hfx, hK⟩ :=
      geometric_hahn_banach_point_closed K.convex K.isClosed hx
    have hu_neg : u < 0 := by
      have := hK 0 K.zero_mem
      simpa using this
    have hf_dual : f ∈ dualCone K := by
      intro y hy
      by_contra hfy
      push Not at hfy
      set t : ℝ := (u - 1) / f y
      have ht : 0 < t := div_pos_of_neg_of_neg (by linarith) hfy
      have hty : u < f (t • y) := hK (t • y) (K.smul_mem ht.le hy)
      rw [map_smul, smul_eq_mul] at hty
      have hcalc : t * f y = u - 1 := by
        dsimp only [t]
        exact div_mul_cancel₀ (u - 1) hfy.ne
      linarith
    have h0 : 0 ≤ f x := h f hf_dual
    linarith

/-- For every nonzero `x ∈ K`, there exists `f ∈ K*` with `f x > 0`. -/
theorem exists_dualCone_pos (K : ProperSolidCone E) {x : E} (hx : x ∈ K) (hx0 : x ≠ 0) :
    ∃ f ∈ dualCone K, 0 < f x := by
  have hnx : -x ∉ K := fun h => hx0 (K.pointed hx h)
  rw [mem_cone_iff_dualCone] at hnx
  push Not at hnx
  rcases hnx with ⟨f, hf, hneg⟩
  rw [map_neg] at hneg
  exact ⟨f, hf, by linarith⟩

/-- Automatic continuity of positive linear functionals (Krein–Rutman 1948, §1):
every linear functional `g : E →ₗ[ℝ] ℝ` that is non-negative on a solid cone `K` is
automatically continuous (bounded). -/
theorem continuous_of_nonneg_on_cone (K : ProperSolidCone E) (g : E →ₗ[ℝ] ℝ)
    (hg : ∀ x ∈ K, 0 ≤ g x) : Continuous g := by
  rcases K.solid with ⟨u, hu⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu) with ⟨ε, hε, hball⟩
  have hgu : 0 ≤ g u := hg u (interior_subset hu)
  have hbound : ∀ x : E, ‖g x‖ ≤ (2 * g u / ε) * ‖x‖ := by
    intro x
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      set t : ℝ := ε / (2 * ‖x‖)
      have ht : 0 < t := by positivity
      have htx_norm : ‖t • x‖ = ε / 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        dsimp only [t]
        field_simp
      have hplus : u + t • x ∈ K := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, htx_norm]; linarith)
      have hminus : u - t • x ∈ K := hball (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, htx_norm]; linarith)
      have h1 : 0 ≤ g u + t * g x := by
        simpa [map_add, map_smul, smul_eq_mul] using hg _ hplus
      have h2 : 0 ≤ g u - t * g x := by
        simpa [map_sub, map_smul, smul_eq_mul] using hg _ hminus
      have habs : t * |g x| ≤ g u := by
        have h3 : |t * g x| ≤ g u := abs_le.mpr ⟨by linarith, by linarith⟩
        rwa [abs_mul, abs_of_pos ht] at h3
      rw [Real.norm_eq_abs]
      have hmul : |g x| ≤ (g u / t) := (le_div_iff₀' ht).mpr habs
      have hcalc : g u / t = (2 * g u / ε) * ‖x‖ := by
        dsimp only [t]
        field_simp
      linarith
  exact (g.mkContinuous (2 * g u / ε) hbound).continuous

/-- **Krein's Extension Theorem** (Krein–Rutman 1948, Theorem 1.1, generalizing Riesz–Kantorovich):
if a linear subspace `M ⊆ E` contains an interior point `u ∈ interior K`, then every `K`-positive
linear functional `f₀ : M →ₗ[ℝ] ℝ` extends to a continuous `K`-positive functional `f ∈ K*` on `E`. -/
theorem krein_extension_theorem (K : ProperSolidCone E) (M : Submodule ℝ E)
    (hM : ∃ u : M, (u : E) ∈ interior (K : Set E)) (f₀ : M →ₗ[ℝ] ℝ)
    (hf₀ : ∀ x : M, (x : E) ∈ K → 0 ≤ f₀ x) :
    ∃ f : StrongDual ℝ E, f ∈ dualCone K ∧ ∀ x : M, f x = f₀ x := by
  rcases hM with ⟨u, hu⟩
  let S : E → Set ℝ := fun x => {r : ℝ | ∃ y : M, K.le x y ∧ r = f₀ y}
  have hS_ne : ∀ x : E, (S x).Nonempty := by
    intro x
    obtain ⟨t, _, ht⟩ := exists_le_smul_of_mem_interior K hu x
    exact ⟨f₀ (t • u), t • u, ht, rfl⟩
  have hS_bdd : ∀ x : E, BddBelow (S x) := by
    intro x
    obtain ⟨s, _, hs⟩ := exists_le_smul_of_mem_interior K hu (-x)
    refine ⟨-(s * f₀ u), ?_⟩
    rintro r ⟨y, hxy, rfl⟩
    have hsum : (y : E) + s • (u : E) ∈ K := by
      have heq : (y : E) + s • (u : E) = ((y : E) - x) + (s • (u : E) - (-x)) := by abel
      rw [heq]
      exact K.add_mem hxy hs
    have hpos : 0 ≤ f₀ (y + s • u) := hf₀ (y + s • u) hsum
    rw [map_add, map_smul, smul_eq_mul] at hpos
    linarith
  let N : E → ℝ := fun x => sInf (S x)
  have hN_smul : ∀ (c : ℝ), 0 < c → ∀ x : E, N (c • x) = c * N x := by
    intro c hc x
    apply le_antisymm
    · rw [← div_le_iff₀' hc]
      refine le_csInf (hS_ne x) ?_
      rintro r ⟨y, hxy, rfl⟩
      rw [div_le_iff₀' hc]
      have hcy : f₀ (c • y) ∈ S (c • x) :=
        ⟨c • y, cone_le_smul K hc.le hxy, rfl⟩
      have hle : N (c • x) ≤ f₀ (c • y) := csInf_le (hS_bdd (c • x)) hcy
      simpa [map_smul, smul_eq_mul] using hle
    · refine le_csInf (hS_ne (c • x)) ?_
      rintro r ⟨y, hcy, rfl⟩
      have hx : K.le x (c⁻¹ • (y : E)) := by
        have h := cone_le_smul K (inv_nonneg.mpr hc.le) hcy
        simpa [inv_smul_smul₀ hc.ne'] using h
      have hle : N x ≤ f₀ (c⁻¹ • y) := csInf_le (hS_bdd x) ⟨c⁻¹ • y, hx, rfl⟩
      rw [map_smul, smul_eq_mul] at hle
      have := mul_le_mul_of_nonneg_left hle hc.le
      have hcalc : c * (c⁻¹ * f₀ y) = f₀ y := by field_simp
      linarith
  have hN_add : ∀ x y : E, N (x + y) ≤ N x + N y := by
    intro x y
    have h1 : ∀ r₁ ∈ S x, ∀ r₂ ∈ S y, N (x + y) ≤ r₁ + r₂ := by
      rintro r₁ ⟨m₁, hm₁, rfl⟩ r₂ ⟨m₂, hm₂, rfl⟩
      have hmem : f₀ (m₁ + m₂) ∈ S (x + y) :=
        ⟨m₁ + m₂, cone_le_add K hm₁ hm₂, rfl⟩
      have hle := csInf_le (hS_bdd (x + y)) hmem
      simpa [map_add] using hle
    have h2 : ∀ r₁ ∈ S x, N (x + y) - r₁ ≤ N y := by
      intro r₁ hr₁
      refine le_csInf (hS_ne y) fun r₂ hr₂ => ?_
      linarith [h1 r₁ hr₁ r₂ hr₂]
    have h3 : N (x + y) - N y ≤ N x := by
      refine le_csInf (hS_ne x) fun r₁ hr₁ => ?_
      linarith [h2 r₁ hr₁]
    linarith
  let fp : E →ₗ.[ℝ] ℝ := ⟨M, f₀⟩
  have hfp_le : ∀ x : fp.domain, fp x ≤ N x := by
    intro x
    refine le_csInf (hS_ne x) ?_
    rintro r ⟨y, hxy, rfl⟩
    have hdiff : 0 ≤ f₀ (y - x) := hf₀ (y - x) hxy
    rw [map_sub] at hdiff
    change f₀ x ≤ f₀ y
    linarith
  obtain ⟨g, hge, hgN⟩ := exists_extension_of_le_sublinear fp N hN_smul hN_add hfp_le
  have hg_pos : ∀ x ∈ K, 0 ≤ g x := by
    intro x hx
    have h0mem : (0 : ℝ) ∈ S (-x) := by
      refine ⟨0, ?_, by simp⟩
      simpa [ProperSolidCone.le] using hx
    have hNneg : N (-x) ≤ 0 := csInf_le (hS_bdd (-x)) h0mem
    have hgneg : g (-x) ≤ 0 := (hgN (-x)).trans hNneg
    rw [map_neg] at hgneg
    linarith
  have hg_cont : Continuous g := continuous_of_nonneg_on_cone K g hg_pos
  refine ⟨⟨g, hg_cont⟩, hg_pos, fun x => ?_⟩
  exact hge x

/-- **Krein's Strictly Positive Functional Theorem** (separable Banach/normed space version,
Krein–Rutman 1948, §2): on any separable real normed space with a proper closed solid cone `K`,
there exists `f ∈ K*` strictly positive on `K \ {0}`. -/
theorem krein_exists_strictly_positive_functional_separable [SeparableSpace E]
    (K : ProperSolidCone E) :
    ∃ f ∈ dualCone K, ∀ x ∈ K, x ≠ 0 → 0 < f x := by
  by_cases hnt : Nontrivial E
  · have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
    let ι := {x : E // x ∈ K ∧ x ≠ 0}
    have hchoose : ∀ i : ι, ∃ g : StrongDual ℝ E, g ∈ dualCone K ∧ ‖g‖ ≤ 1 ∧ 0 < g i.1 := by
      intro i
      obtain ⟨g, hg, hgpos⟩ := exists_dualCone_pos K i.2.1 i.2.2
      have hg0 : g ≠ 0 := by
        intro h0; rw [h0] at hgpos; exact lt_irrefl 0 hgpos
      have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
      refine ⟨‖g‖⁻¹ • g, smul_mem_dualCone K (inv_nonneg.mpr hgn.le) hg, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgn.le), inv_mul_cancel₀ hgn.ne']
      · change 0 < ‖g‖⁻¹ * g i.1
        exact mul_pos (inv_pos.mpr hgn) hgpos
    choose g hg_dual hg_norm hg_pos using hchoose
    let U : ι → Set E := fun i => {x : E | 0 < g i x}
    have hU_open : ∀ i : ι, IsOpen (U i) := fun i =>
      isOpen_lt continuous_const (g i).continuous
    obtain ⟨T, hT_cnt, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
    by_cases hT_ne : T.Nonempty
    · obtain ⟨e, he⟩ := hT_cnt.exists_eq_range hT_ne
      let term : ℕ → StrongDual ℝ E := fun n => ((2 : ℝ)⁻¹ ^ n) • g (e n)
      have hnorm_le : ∀ n : ℕ, ‖term n‖ ≤ (2 : ℝ)⁻¹ ^ n := by
        intro n
        dsimp only [term]
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc (2 : ℝ)⁻¹ ^ n * ‖g (e n)‖ ≤ (2 : ℝ)⁻¹ ^ n * 1 :=
              mul_le_mul_of_nonneg_left (hg_norm (e n)) (by positivity)
          _ = (2 : ℝ)⁻¹ ^ n := mul_one _
      have hgeom : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hsum : Summable term := Summable.of_norm_bounded hgeom hnorm_le
      set φ : StrongDual ℝ E := ∑' n : ℕ, term n
      have hφ_apply : ∀ x : E, φ x = ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * g (e n) x := by
        intro x
        have heval := (ContinuousLinearMap.apply ℝ ℝ x).map_tsum hsum
        simpa [φ, term, smul_eq_mul] using heval
      have hterm_eval_sum : ∀ x : E, Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ n * g (e n) x) := by
        intro x
        refine Summable.of_norm_bounded (hgeom.mul_right ‖x‖) fun n => ?_
        calc ‖(2 : ℝ)⁻¹ ^ n * g (e n) x‖
            = (2 : ℝ)⁻¹ ^ n * ‖g (e n) x‖ := by
              rw [norm_mul, Real.norm_of_nonneg (by positivity)]
          _ ≤ (2 : ℝ)⁻¹ ^ n * (‖g (e n)‖ * ‖x‖) := by gcongr; exact (g (e n)).le_opNorm x
          _ ≤ (2 : ℝ)⁻¹ ^ n * (1 * ‖x‖) := by gcongr; exact hg_norm (e n)
          _ = (2 : ℝ)⁻¹ ^ n * ‖x‖ := by rw [one_mul]
      have hφ_dual : φ ∈ dualCone K := by
        intro x hx
        rw [hφ_apply x]
        exact tsum_nonneg fun n => mul_nonneg (by positivity) (hg_dual (e n) x hx)
      refine ⟨φ, hφ_dual, ?_⟩
      intro x hx hx0
      have hx_in : x ∈ ⋃ i : ι, U i := by
        refine mem_iUnion.mpr ⟨⟨x, hx, hx0⟩, hg_pos ⟨x, hx, hx0⟩⟩
      rw [← hT_cov] at hx_in
      rcases mem_iUnion₂.mp hx_in with ⟨i, hiT, hxi⟩
      rw [he] at hiT
      rcases hiT with ⟨n₀, rfl⟩
      rw [hφ_apply x]
      have hle : (2 : ℝ)⁻¹ ^ n₀ * g (e n₀) x ≤ ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * g (e n) x :=
        (hterm_eval_sum x).le_tsum n₀ (fun m _ => mul_nonneg (by positivity) (hg_dual (e m) x hx))
      have hpos0 : 0 < (2 : ℝ)⁻¹ ^ n₀ * g (e n₀) x := mul_pos (by positivity) hxi
      linarith
    · exfalso
      obtain ⟨x, hx, hx0⟩ := K.exists_nonzero_mem
      have hx_in : x ∈ ⋃ i : ι, U i :=
        mem_iUnion.mpr ⟨⟨x, hx, hx0⟩, hg_pos ⟨x, hx, hx0⟩⟩
      rw [← hT_cov] at hx_in
      rcases mem_iUnion₂.mp hx_in with ⟨i, hiT, _⟩
      exact hT_ne ⟨i, hiT⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨0, zero_mem_dualCone K, fun x _ hx0 => absurd (Subsingleton.elim x 0) hx0⟩

/-- **Krein's Strictly Positive Functional Theorem** (finite-dimensional version):
on any finite-dimensional real normed space with a proper closed solid cone `K`, there exists
`f ∈ K*` strictly positive on `K \ {0}`. -/
theorem krein_exists_strictly_positive_functional [FiniteDimensional ℝ E]
    (K : ProperSolidCone E) :
    ∃ f ∈ dualCone K, ∀ x ∈ K, x ≠ 0 → 0 < f x :=
  krein_exists_strictly_positive_functional_separable K

/-- The unit-sphere slice `S_K = {x ∈ K | ‖x‖ = 1}` of a cone `K`. -/
def coneSphere (K : ProperSolidCone E) : Set E :=
  (K : Set E) ∩ Metric.sphere (0 : E) 1

theorem isCompact_coneSphere [FiniteDimensional ℝ E] (K : ProperSolidCone E) :
    IsCompact (coneSphere K) :=
  (isCompact_sphere (0 : E) 1).inter_left K.isClosed

theorem coneSphere_nonempty [Nontrivial E] (K : ProperSolidCone E) :
    (coneSphere K).Nonempty := by
  obtain ⟨x, hx, hx0⟩ := K.exists_nonzero_mem
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine ⟨‖x‖⁻¹ • x, K.smul_mem (inv_nonneg.mpr hxn.le) hx, ?_⟩
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
    inv_mul_cancel₀ hxn.ne']

/-- Characterization of `interior (dualCone K)` in finite dimensions:
`f ∈ interior K*` if and only if `f` is strictly positive on `K \ {0}`. -/
theorem mem_interior_dualCone_iff [FiniteDimensional ℝ E] (K : ProperSolidCone E)
    (f : StrongDual ℝ E) :
    f ∈ interior (dualCone K) ↔ ∀ x ∈ K, x ≠ 0 → 0 < f x := by
  constructor
  · intro hf x hx hx0
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hf) with ⟨δ, hδ, hball⟩
    obtain ⟨g, hgnorm, hgx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx0)
    set h : StrongDual ℝ E := f - (δ / 2) • g
    have hh_mem : h ∈ dualCone K := hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      have heq : h - f = -((δ / 2) • g) := by dsimp only [h]; abel
      rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hgnorm, mul_one]
      linarith)
    have h0 : 0 ≤ h x := hh_mem x hx
    change 0 ≤ f x - (δ / 2) * g x at h0
    rw [hgx, RCLike.ofReal_real_eq_id, id_eq] at h0
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    nlinarith
  · intro hf
    by_cases hnt : Nontrivial E
    · have hne : (coneSphere K).Nonempty := coneSphere_nonempty K
      have hcomp : IsCompact (coneSphere K) := isCompact_coneSphere K
      obtain ⟨x₀, hx₀S, hmin⟩ := hcomp.exists_isMinOn hne f.continuous.continuousOn
      have hδ : 0 < f x₀ := by
        refine hf x₀ hx₀S.1 ?_
        intro h0
        have : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere] using hx₀S.2
        rw [h0, norm_zero] at this
        norm_num at this
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨f x₀, hδ, fun g hg => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hg
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        set y : E := ‖x‖⁻¹ • x
        have hyS : y ∈ coneSphere K := by
          refine ⟨K.smul_mem (inv_nonneg.mpr hxn.le) hx, ?_⟩
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
        have hfy : f x₀ ≤ f y := hmin hyS
        have hdiff : |(g - f) y| ≤ ‖g - f‖ * ‖y‖ := by
          simpa [Real.norm_eq_abs] using (g - f).le_opNorm y
        have hyn : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hyS.2
        rw [hyn, mul_one] at hdiff
        change |g y - f y| ≤ ‖g - f‖ at hdiff
        have hgy : 0 ≤ g y := by
          have := (abs_le.mp hdiff).1
          linarith
        have hx_eq : x = ‖x‖ • y := by simp [y, smul_inv_smul₀ hxn.ne']
        rw [hx_eq, map_smul, smul_eq_mul]
        exact mul_nonneg hxn.le hgy
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have huniv : dualCone K = Set.univ := by
        ext g
        simp only [dualCone, mem_ofPred_eq, mem_univ, iff_true]
        intro x _
        rw [Subsingleton.elim x 0, map_zero]
      rw [huniv, interior_univ]
      exact mem_univ f

/-- In finite dimensions, the dual cone `K*` is itself a `ProperSolidCone (StrongDual ℝ E)`. -/
noncomputable def dualProperSolidCone [FiniteDimensional ℝ E] (K : ProperSolidCone E) :
    ProperSolidCone (StrongDual ℝ E) where
  carrier := dualCone K
  add_mem' hf hg := add_mem_dualCone K hf hg
  smul_mem' ht hf := smul_mem_dualCone K ht hf
  isClosed' := isClosed_dualCone K
  pointed' hf hnf := pointed_dualCone K hf hnf
  solid' := by
    obtain ⟨f, _, hf_pos⟩ := krein_exists_strictly_positive_functional K
    exact ⟨f, (mem_interior_dualCone_iff K f).mpr hf_pos⟩

theorem nontrivial_strongDual_of_nontrivial [Nontrivial E] : Nontrivial (StrongDual ℝ E) := by
  obtain ⟨x, hx0⟩ := exists_ne (0 : E)
  obtain ⟨g, hgn, _⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx0)
  refine ⟨⟨g, 0, ?_⟩⟩
  intro h0
  rw [h0, norm_zero] at hgn
  norm_num at hgn

end DualCone

/-! ### Section 3: Strong Krein–Rutman Theorem, Spectral Gap, Dual Theorem, & Collatz–Wielandt -/

section StrongKreinRutman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear operator `T` is *cone-preserving* (positive) on `K` if `T(K) ⊆ K`. -/
def IsConePreserving (K : ProperSolidCone E) (T : E →L[ℝ] E) : Prop :=
  ∀ x ∈ K, T x ∈ K

/-- A continuous linear operator `T` is *strongly positive* on `K` if `T(K \ {0}) ⊆ interior K`. -/
def IsStronglyPositive (K : ProperSolidCone E) (T : E →L[ℝ] E) : Prop :=
  ∀ x ∈ K, x ≠ 0 → T x ∈ interior (K : Set E)

theorem IsStronglyPositive.isConePreserving {K : ProperSolidCone E} {T : E →L[ℝ] E}
    (hT : IsStronglyPositive K T) : IsConePreserving K T := by
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]; exact K.zero_mem
  · exact interior_subset (hT x hx hx0)

/-- The Banach-space adjoint `T* : E* →L[ℝ] E*` defined by `(T* f) x = f (T x)`. -/
noncomputable def dualOp (T : E →L[ℝ] E) : StrongDual ℝ E →L[ℝ] StrongDual ℝ E :=
  T.precomp ℝ

@[simp]
theorem dualOp_apply (T : E →L[ℝ] E) (f : StrongDual ℝ E) (x : E) :
    dualOp T f x = f (T x) := rfl

theorem dualOp_isConePreserving {K : ProperSolidCone E} {T : E →L[ℝ] E}
    (hT : IsConePreserving K T) :
    ∀ f ∈ dualCone K, dualOp T f ∈ dualCone K :=
  fun _ hf x hx => hf (T x) (hT x hx)

/-- The Collatz–Wielandt lower spectral set `{t ≥ 0 | ∃ x ∈ K \ {0}, t • x ≤_K T x}`. -/
def cwLowerSet (K : ProperSolidCone E) (T : E →L[ℝ] E) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ ∃ x ∈ K, x ≠ 0 ∧ K.le (t • x) (T x)}

/-- The Collatz–Wielandt upper spectral set `{t ≥ 0 | ∃ x ∈ interior K, T x ≤_K t • x}`. -/
def cwUpperSet (K : ProperSolidCone E) (T : E →L[ℝ] E) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ ∃ x ∈ interior (K : Set E), K.le (T x) (t • x)}

/-- Master real spectral bound: if `T` preserves `K`, `v ∈ interior K`, and `T v ≤_K r • v`
with `r ≥ 0`, then every real eigenvalue `μ` of `T` satisfies `|μ| ≤ r`. -/
theorem real_eigenvalue_abs_le_of_le_smul (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsConePreserving K T) {v : E} (hv : v ∈ interior (K : Set E)) {r : ℝ}
    (hr : 0 ≤ r) (hTv : K.le (T v) (r • v)) {μ : ℝ} {w : E} (hw0 : w ≠ 0)
    (heig : T w = μ • w) : |μ| ≤ r := by
  by_cases hμ0 : μ = 0
  · simp [hμ0, hr]
  · let J : Set ℝ := {t : ℝ | 0 ≤ t ∧ K.le (-(t • v)) w ∧ K.le w (t • v)}
    have hJ_ne : J.Nonempty := by
      obtain ⟨t, ht, h1, h2⟩ := exists_abs_le_smul_of_mem_interior K hv w
      exact ⟨t, ht.le, h1, h2⟩
    have hJ_bdd : BddBelow J := ⟨0, fun _ ht => ht.1⟩
    set t₀ : ℝ := sInf J
    have ht₀_nonneg : 0 ≤ t₀ := le_csInf hJ_ne fun _ ht => ht.1
    have ht₀_mem : t₀ ∈ J := by
      have hclosed : IsClosed J := by
        have h1 : IsClosed {t : ℝ | 0 ≤ t} := isClosed_le continuous_const continuous_id
        have h2 : IsClosed {t : ℝ | w - -(t • v) ∈ (K : Set E)} :=
          K.isClosed.preimage (continuous_const.sub (continuous_id.smul continuous_const).neg)
        have h3 : IsClosed {t : ℝ | t • v - w ∈ (K : Set E)} :=
          K.isClosed.preimage ((continuous_id.smul continuous_const).sub continuous_const)
        have heq : J = {t : ℝ | 0 ≤ t} ∩ {t : ℝ | w - -(t • v) ∈ (K : Set E)} ∩
            {t : ℝ | t • v - w ∈ (K : Set E)} := by
          ext t; simp [J, ProperSolidCone.le, and_assoc]
        rw [heq]
        exact (h1.inter h2).inter h3
      exact hclosed.csInf_mem hJ_ne hJ_bdd
    have ht₀_pos : 0 < t₀ := by
      rcases lt_or_eq_of_le ht₀_nonneg with h | h
      · exact h
      · exfalso
        have h1 : w ∈ K := by simpa [ProperSolidCone.le, ← h] using ht₀_mem.2.1
        have h2 : -w ∈ K := by simpa [ProperSolidCone.le, ← h] using ht₀_mem.2.2
        exact hw0 (K.pointed h1 h2)
    have hminus : t₀ • v - w ∈ K := ht₀_mem.2.2
    have hplus : t₀ • v + w ∈ K := by
      simpa [ProperSolidCone.le, sub_neg_eq_add, add_comm] using ht₀_mem.2.1
    have hTm : (t₀ * r) • v - μ • w ∈ K := by
      have h1 : T (t₀ • v - w) ∈ K := hT _ hminus
      have h2 : t₀ • (r • v - T v) ∈ K := K.smul_mem ht₀_nonneg hTv
      have heq : (t₀ * r) • v - μ • w = T (t₀ • v - w) + t₀ • (r • v - T v) := by
        rw [map_sub, map_smul, heig, smul_sub, mul_smul]; abel
      rw [heq]
      exact K.add_mem h1 h2
    have hTp : (t₀ * r) • v + μ • w ∈ K := by
      have h1 : T (t₀ • v + w) ∈ K := hT _ hplus
      have h2 : t₀ • (r • v - T v) ∈ K := K.smul_mem ht₀_nonneg hTv
      have heq : (t₀ * r) • v + μ • w = T (t₀ • v + w) + t₀ • (r • v - T v) := by
        rw [map_add, map_smul, heig, smul_sub, mul_smul]; abel
      rw [heq]
      exact K.add_mem h1 h2
    have habs_pos : 0 < |μ| := abs_pos.mpr hμ0
    have hscaled : t₀ * r / |μ| ∈ J := by
      refine ⟨by positivity, ?_, ?_⟩
      · rw [ProperSolidCone.le, sub_neg_eq_add, add_comm]
        rcases lt_or_gt_of_ne hμ0 with hlt | hgt
        · rw [abs_of_neg hlt]
          have h := K.smul_mem (inv_nonneg.mpr (neg_pos.mpr hlt).le) hTm
          have heq : (t₀ * r / -μ) • v + w = (-μ)⁻¹ • ((t₀ * r) • v - μ • w) := by
            rw [smul_sub, smul_smul, smul_smul, div_eq_inv_mul]
            have : (-μ)⁻¹ * μ = -1 := by field_simp
            rw [this, neg_one_smul, sub_neg_eq_add]
          rwa [heq]
        · rw [abs_of_pos hgt]
          have h := K.smul_mem (inv_nonneg.mpr hgt.le) hTp
          have heq : (t₀ * r / μ) • v + w = μ⁻¹ • ((t₀ * r) • v + μ • w) := by
            rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, inv_mul_cancel₀ hgt.ne', one_smul]
          rwa [heq]
      · rw [ProperSolidCone.le]
        rcases lt_or_gt_of_ne hμ0 with hlt | hgt
        · rw [abs_of_neg hlt]
          have h := K.smul_mem (inv_nonneg.mpr (neg_pos.mpr hlt).le) hTp
          have heq : (t₀ * r / -μ) • v - w = (-μ)⁻¹ • ((t₀ * r) • v + μ • w) := by
            rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul]
            have : (-μ)⁻¹ * μ = -1 := by field_simp
            rw [this, neg_one_smul, ← sub_eq_add_neg]
          rwa [heq]
        · rw [abs_of_pos hgt]
          have h := K.smul_mem (inv_nonneg.mpr hgt.le) hTm
          have heq : (t₀ * r / μ) • v - w = μ⁻¹ • ((t₀ * r) • v - μ • w) := by
            rw [smul_sub, smul_smul, smul_smul, div_eq_inv_mul, inv_mul_cancel₀ hgt.ne', one_smul]
          rwa [heq]
    have hle : t₀ ≤ t₀ * r / |μ| := csInf_le hJ_bdd hscaled
    rw [le_div_iff₀ habs_pos] at hle
    nlinarith

/-- Helper rotation identity for a 2D real invariant plane `T x = a x - b y`, `T y = b x + a y`. -/
private lemma complex_plane_rotation (T : E →L[ℝ] E) {a b : ℝ} {x y : E}
    (hx : T x = a • x - b • y) (hy : T y = b • x + a • y) (hρ : 0 < Real.sqrt (a ^ 2 + b ^ 2)) :
    ∃ α : ℝ, Real.cos α = a / Real.sqrt (a ^ 2 + b ^ 2) ∧
      Real.sin α = b / Real.sqrt (a ^ 2 + b ^ 2) ∧
      ∀ θ : ℝ, T (Real.cos θ • x + Real.sin θ • y) =
        Real.sqrt (a ^ 2 + b ^ 2) • (Real.cos (θ - α) • x + Real.sin (θ - α) • y) := by
  set ρ := Real.sqrt (a ^ 2 + b ^ 2)
  have hρsq : ρ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  let z : ℂ := ⟨a / ρ, b / ρ⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hcalc : a / ρ * (a / ρ) + b / ρ * (b / ρ) = 1 := by
      have : a / ρ * (a / ρ) + b / ρ * (b / ρ) = (a ^ 2 + b ^ 2) / ρ ^ 2 := by ring
      rw [this, ← hρsq, div_self (pow_ne_zero 2 hρ.ne')]
    simp [z, hcalc]
  refine ⟨Complex.arg z, ?_, ?_, ?_⟩
  · have h := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm)
    simpa [z, hz_norm] using h
  · have h := Complex.sin_arg z
    simpa [z, hz_norm] using h
  · intro θ
    have hcos : Real.cos (Complex.arg z) = a / ρ := by
      have h := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm)
      simpa [z, hz_norm] using h
    have hsin : Real.sin (Complex.arg z) = b / ρ := by
      have h := Complex.sin_arg z
      simpa [z, hz_norm] using h
    rw [map_add, map_smul, map_smul, hx, hy, Real.cos_sub, Real.sin_sub, hcos, hsin]
    rw [smul_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      smul_smul, smul_smul]
    have c1 : ρ * (Real.cos θ * (a / ρ) + Real.sin θ * (b / ρ)) =
        Real.cos θ * a + Real.sin θ * b := by field_simp
    have c2 : ρ * (Real.sin θ * (a / ρ) - Real.cos θ * (b / ρ)) =
        Real.sin θ * a - Real.cos θ * b := by field_simp
    rw [c1, c2, add_smul, sub_smul]
    abel

/-- Master complex spectral bound: if `T` preserves `K`, `v ∈ interior K`, and `T v ≤_K r • v`
with `r ≥ 0`, then every complex eigenvalue `a + i b` (realized as a 2D real invariant plane
`T x = a x - b y`, `T y = b x + a y`) satisfies `√(a² + b²) ≤ r`. -/
theorem complex_eigenvalue_norm_le_of_le_smul (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsConePreserving K T) {v : E} (hv : v ∈ interior (K : Set E)) {r : ℝ}
    (hr : 0 ≤ r) (hTv : K.le (T v) (r • v)) {a b : ℝ} {x y : E} (hxy : x ≠ 0 ∨ y ≠ 0)
    (hx : T x = a • x - b • y) (hy : T y = b • x + a • y) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ r := by
  set ρ := Real.sqrt (a ^ 2 + b ^ 2)
  by_cases hρ0 : ρ = 0
  · linarith
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hρ0)
    obtain ⟨α, _, _, hrot⟩ := complex_plane_rotation T hx hy hρ_pos
    let w : ℝ → E := fun θ => Real.cos θ • x + Real.sin θ • y
    let J : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∀ θ : ℝ, K.le (w θ) (t • v)}
    have hJ_ne : J.Nonempty := by
      obtain ⟨t₁, ht₁, hx1, hx2⟩ := exists_abs_le_smul_of_mem_interior K hv x
      obtain ⟨t₂, ht₂, hy1, hy2⟩ := exists_abs_le_smul_of_mem_interior K hv y
      set M := max t₁ t₂
      have hM : 0 < M := lt_of_lt_of_le ht₁ (le_max_left _ _)
      refine ⟨2 * M, by positivity, fun θ => ?_⟩
      have hcos_le : K.le (Real.cos θ • x) (M • v) := by
        by_cases hc : 0 ≤ Real.cos θ
        · have h1 := cone_le_smul K hc hx2
          have h2 : K.le (Real.cos θ • (t₁ • v)) (M • v) := by
            rw [ProperSolidCone.le, smul_smul, ← sub_smul]
            have hcoef : 0 ≤ M - Real.cos θ * t₁ := by
              have hle1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
              have hle2 : t₁ ≤ M := le_max_left _ _
              nlinarith
            exact K.smul_mem hcoef (interior_subset hv)
          exact cone_le_trans K h1 h2
        · push Not at hc
          have hx1' : K.le (-x) (t₁ • v) := by
            rw [ProperSolidCone.le, sub_neg_eq_add]
            simpa [ProperSolidCone.le, sub_neg_eq_add, add_comm] using hx1
          have h1 : K.le (Real.cos θ • x) ((-Real.cos θ) • (t₁ • v)) := by
            have := cone_le_smul K (neg_nonneg.mpr hc.le) hx1'
            simpa [neg_smul, smul_neg] using this
          have h2 : K.le ((-Real.cos θ) • (t₁ • v)) (M • v) := by
            rw [ProperSolidCone.le, smul_smul, ← sub_smul]
            have hcoef : 0 ≤ M - (-Real.cos θ) * t₁ := by
              have hle1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
              have hle2 : t₁ ≤ M := le_max_left _ _
              nlinarith
            exact K.smul_mem hcoef (interior_subset hv)
          exact cone_le_trans K h1 h2
      have hsin_le : K.le (Real.sin θ • y) (M • v) := by
        by_cases hs : 0 ≤ Real.sin θ
        · have h1 := cone_le_smul K hs hy2
          have h2 : K.le (Real.sin θ • (t₂ • v)) (M • v) := by
            rw [ProperSolidCone.le, smul_smul, ← sub_smul]
            have hcoef : 0 ≤ M - Real.sin θ * t₂ := by
              have hle1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
              have hle2 : t₂ ≤ M := le_max_right _ _
              nlinarith
            exact K.smul_mem hcoef (interior_subset hv)
          exact cone_le_trans K h1 h2
        · push Not at hs
          have hy1' : K.le (-y) (t₂ • v) := by
            rw [ProperSolidCone.le, sub_neg_eq_add]
            simpa [ProperSolidCone.le, sub_neg_eq_add, add_comm] using hy1
          have h1 : K.le (Real.sin θ • y) ((-Real.sin θ) • (t₂ • v)) := by
            have := cone_le_smul K (neg_nonneg.mpr hs.le) hy1'
            simpa [neg_smul, smul_neg] using this
          have h2 : K.le ((-Real.sin θ) • (t₂ • v)) (M • v) := by
            rw [ProperSolidCone.le, smul_smul, ← sub_smul]
            have hcoef : 0 ≤ M - (-Real.sin θ) * t₂ := by
              have hle1 : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
              have hle2 : t₂ ≤ M := le_max_right _ _
              nlinarith
            exact K.smul_mem hcoef (interior_subset hv)
          exact cone_le_trans K h1 h2
      have hsum := cone_le_add K hcos_le hsin_le
      have heq : M • v + M • v = (2 * M) • v := by rw [← add_smul, two_mul]
      simpa [w, heq] using hsum
    have hJ_bdd : BddBelow J := ⟨0, fun _ ht => ht.1⟩
    set t₀ : ℝ := sInf J
    have ht₀_nonneg : 0 ≤ t₀ := le_csInf hJ_ne fun _ ht => ht.1
    have ht₀_mem : t₀ ∈ J := by
      have hclosed : IsClosed J := by
        have h1 : IsClosed {t : ℝ | 0 ≤ t} := isClosed_le continuous_const continuous_id
        have h2 : IsClosed (⋂ θ : ℝ, {t : ℝ | t • v - w θ ∈ (K : Set E)}) :=
          isClosed_iInter fun θ =>
            K.isClosed.preimage ((continuous_id.smul continuous_const).sub continuous_const)
        have heq : J = {t : ℝ | 0 ≤ t} ∩ ⋂ θ : ℝ, {t : ℝ | t • v - w θ ∈ (K : Set E)} := by
          ext t; simp [J, ProperSolidCone.le]
        rw [heq]
        exact h1.inter h2
      exact hclosed.csInf_mem hJ_ne hJ_bdd
    have ht₀_pos : 0 < t₀ := by
      rcases lt_or_eq_of_le ht₀_nonneg with h | h
      · exact h
      · exfalso
        have h0 : ∀ θ, -w θ ∈ K := fun θ => by
          simpa [ProperSolidCone.le, ← h] using ht₀_mem.2 θ
        have hx_neg : -x ∈ K := by simpa [w] using h0 0
        have hx_pos : x ∈ K := by simpa [w] using h0 Real.pi
        have hy_neg : -y ∈ K := by simpa [w] using h0 (Real.pi / 2)
        have hy_pos : y ∈ K := by simpa [w] using h0 (-(Real.pi / 2))
        rcases hxy with hx0 | hy0
        · exact hx0 (K.pointed hx_pos hx_neg)
        · exact hy0 (K.pointed hy_pos hy_neg)
    have hscaled : t₀ * r / ρ ∈ J := by
      refine ⟨by positivity, fun θ => ?_⟩
      have hmem : t₀ • v - w (θ + α) ∈ K := ht₀_mem.2 (θ + α)
      have h1 : T (t₀ • v - w (θ + α)) ∈ K := hT _ hmem
      have h2 : t₀ • (r • v - T v) ∈ K := K.smul_mem ht₀_nonneg hTv
      have hsum : (t₀ * r) • v - ρ • w θ ∈ K := by
        have hrot' : T (w (θ + α)) = ρ • w θ := by
          have := hrot (θ + α)
          simpa [w, add_sub_cancel_right] using this
        have heq : (t₀ * r) • v - ρ • w θ = T (t₀ • v - w (θ + α)) + t₀ • (r • v - T v) := by
          rw [map_sub, map_smul, hrot', smul_sub, mul_smul]; abel
        rw [heq]
        exact K.add_mem h1 h2
      have hdiv := K.smul_mem (inv_nonneg.mpr hρ_pos.le) hsum
      have heq : (t₀ * r / ρ) • v - w θ = ρ⁻¹ • ((t₀ * r) • v - ρ • w θ) := by
        rw [smul_sub, smul_smul, smul_smul, div_eq_inv_mul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
      rw [ProperSolidCone.le, heq]
      exact hdiv
    have hle : t₀ ≤ t₀ * r / ρ := csInf_le hJ_bdd hscaled
    rw [le_div_iff₀ hρ_pos] at hle
    nlinarith

section FiniteDimStrong

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- Boundedness and positivity of the Collatz–Wielandt lower set `cwLowerSet K T` for a strongly
positive operator `T`. -/
private lemma cwLowerSet_properties (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsStronglyPositive K T) :
    (cwLowerSet K T).Nonempty ∧ BddAbove (cwLowerSet K T) ∧ 0 < sSup (cwLowerSet K T) := by
  obtain ⟨x₀, hx₀, hx₀0⟩ := K.exists_nonzero_mem
  have hTx₀ : T x₀ ∈ interior (K : Set E) := hT x₀ hx₀ hx₀0
  obtain ⟨s, hs, hle⟩ := exists_le_smul_of_mem_interior K hTx₀ x₀
  have hs_inv_mem : s⁻¹ ∈ cwLowerSet K T := by
    refine ⟨inv_nonneg.mpr hs.le, x₀, hx₀, hx₀0, ?_⟩
    have := cone_le_smul K (inv_nonneg.mpr hs.le) hle
    simpa [inv_smul_smul₀ hs.ne'] using this
  have hne : (cwLowerSet K T).Nonempty := ⟨s⁻¹, hs_inv_mem⟩
  -- Upper bound via a strictly positive functional `φ ∈ K*` on the compact cone sphere `S_K`.
  obtain ⟨φ, hφ_dual, hφ_pos⟩ := krein_exists_strictly_positive_functional K
  obtain ⟨y₀, hy₀S, hmin⟩ :=
    (isCompact_coneSphere K).exists_isMinOn (coneSphere_nonempty K) φ.continuous.continuousOn
  have hδ : 0 < φ y₀ := by
    refine hφ_pos y₀ hy₀S.1 ?_
    intro h0
    have : ‖y₀‖ = 1 := by simpa [Metric.mem_sphere] using hy₀S.2
    rw [h0, norm_zero] at this
    norm_num at this
  have hbdd : BddAbove (cwLowerSet K T) := by
    refine ⟨‖φ‖ * ‖T‖ / φ y₀, ?_⟩
    rintro t ⟨ht, x, hx, hx0, htx⟩
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set y : E := ‖x‖⁻¹ • x
    have hyS : y ∈ coneSphere K := by
      refine ⟨K.smul_mem (inv_nonneg.mpr hxn.le) hx, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
    have hyn : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hyS.2
    have hty : K.le (t • y) (T y) := by
      have h1 := cone_le_smul K (inv_nonneg.mpr hxn.le) htx
      have hL : ‖x‖⁻¹ • (t • x) = t • y := by simp only [y]; rw [smul_comm]
      have hR : ‖x‖⁻¹ • T x = T y := by simp only [y, map_smul]
      rwa [hL, hR] at h1
    have hφ_le : t * φ y ≤ φ (T y) := by
      have h0 : 0 ≤ φ (T y - t • y) := hφ_dual _ hty
      rw [φ.map_sub, φ.map_smul, smul_eq_mul] at h0
      linarith
    have hφ_ub : φ (T y) ≤ ‖φ‖ * ‖T‖ := by
      calc φ (T y) ≤ |φ (T y)| := le_abs_self _
        _ = ‖φ (T y)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖φ‖ * ‖T y‖ := φ.le_opNorm (T y)
        _ ≤ ‖φ‖ * (‖T‖ * ‖y‖) := mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg φ)
        _ = ‖φ‖ * ‖T‖ := by rw [hyn, mul_one]
    have hφ_lb : φ y₀ ≤ φ y := hmin hyS
    rw [le_div_iff₀ hδ]
    calc t * φ y₀ ≤ t * φ y := mul_le_mul_of_nonneg_left hφ_lb ht
      _ ≤ ‖φ‖ * ‖T‖ := hφ_le.trans hφ_ub
  have hpos : 0 < sSup (cwLowerSet K T) :=
    lt_of_lt_of_le (inv_pos.mpr hs) (le_csSup hbdd hs_inv_mem)
  exact ⟨hne, hbdd, hpos⟩

/-- **Strong Krein–Rutman Theorem (Existence, Brouwer-free Collatz–Wielandt proof):**
Every strongly positive continuous linear operator `T` on a nontrivial finite-dimensional real
normed space with proper closed solid cone `K` possesses a positive eigenvalue
`r = sup {t ≥ 0 | ∃ x ∈ K \ {0}, t • x ≤_K T x} > 0` with an interior eigenvector
`v ∈ interior K`, `T v = r • v`. -/
theorem strong_krein_rutman_exists (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsStronglyPositive K T) :
    ∃ (r : ℝ) (v : E), 0 < r ∧ v ∈ interior (K : Set E) ∧ T v = r • v ∧
      r = sSup (cwLowerSet K T) := by
  obtain ⟨hne, hbdd, hr_pos⟩ := cwLowerSet_properties K hT
  set r : ℝ := sSup (cwLowerSet K T)
  have hseq : ∀ n : ℕ, ∃ (t : ℝ) (x : E),
      r - 1 / ((n : ℝ) + 1) < t ∧ t ≤ r ∧ x ∈ coneSphere K ∧ K.le (t • x) (T x) := by
    intro n
    have hlt : r - 1 / ((n : ℝ) + 1) < r := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨t, ht_mem, ht_gt⟩ := exists_lt_of_lt_csSup hne hlt
    rcases ht_mem with ⟨ht0, x, hx, hx0, htx⟩
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set y : E := ‖x‖⁻¹ • x
    have hyS : y ∈ coneSphere K := by
      refine ⟨K.smul_mem (inv_nonneg.mpr hxn.le) hx, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
    have hty : K.le (t • y) (T y) := by
      have h1 := cone_le_smul K (inv_nonneg.mpr hxn.le) htx
      have hL : ‖x‖⁻¹ • (t • x) = t • y := by simp only [y]; rw [smul_comm]
      have hR : ‖x‖⁻¹ • T x = T y := by simp only [y, map_smul]
      rwa [hL, hR] at h1
    exact ⟨t, y, ht_gt, le_csSup hbdd ⟨ht0, x, hx, hx0, htx⟩, hyS, hty⟩
  choose t x ht_gt ht_le hxS htx using hseq
  obtain ⟨v, hvS, φ, hφ_mono, hv_tend⟩ := (isCompact_coneSphere K).tendsto_subseq hxS
  have ht_tend : Tendsto (fun n => t (φ n)) atTop (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n => r - 1 / ((φ n : ℝ) + 1)) (h := fun _ => r) ?_ tendsto_const_nhds
      (fun n => (ht_gt (φ n)).le) (fun n => ht_le (φ n))
    have hinv : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (φ n : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
    simpa using tendsto_const_nhds.sub hinv
  have hdiff_tend : Tendsto (fun n => T (x (φ n)) - t (φ n) • x (φ n)) atTop (𝓝 (T v - r • v)) :=
    (T.continuous.tendsto v |>.comp hv_tend).sub (ht_tend.smul hv_tend)
  have hrv : K.le (r • v) (T v) :=
    K.isClosed.mem_of_tendsto hdiff_tend (Eventually.of_forall fun n => htx (φ n))
  have hv0 : v ≠ 0 := by
    intro h0
    have : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hvS.2
    rw [h0, norm_zero] at this
    norm_num at this
  have hTv_eq : T v = r • v := by
    by_contra hne_eq
    have hdiff_ne : T v - r • v ≠ 0 := sub_ne_zero.mpr hne_eq
    have hTdiff_int : T (T v - r • v) ∈ interior (K : Set E) := hT _ hrv hdiff_ne
    obtain ⟨s, hs, hle_s⟩ := exists_le_smul_of_mem_interior K hTdiff_int (T v)
    have hTv_int : T v ∈ interior (K : Set E) := hT v hvS.1 hv0
    have hTv_ne : T v ≠ 0 := K.ne_zero_of_mem_interior hTv_int
    have hmem_bigger : r + s⁻¹ ∈ cwLowerSet K T := by
      refine ⟨by positivity, T v, interior_subset hTv_int, hTv_ne, ?_⟩
      have h1 : K.le (s⁻¹ • T v) (T (T v - r • v)) := by
        have := cone_le_smul K (inv_nonneg.mpr hs.le) hle_s
        simpa [inv_smul_smul₀ hs.ne'] using this
      rw [ProperSolidCone.le] at h1 ⊢
      have heq : T (T v) - (r + s⁻¹) • T v = T (T v - r • v) - s⁻¹ • T v := by
        rw [map_sub, map_smul, add_smul]; abel
      rwa [heq]
    have hle_r : r + s⁻¹ ≤ r := le_csSup hbdd hmem_bigger
    have : 0 < s⁻¹ := inv_pos.mpr hs
    linarith
  have hv_int : v ∈ interior (K : Set E) := by
    have hTv_int : T v ∈ interior (K : Set E) := hT v hvS.1 hv0
    rw [hTv_eq] at hTv_int
    have := smul_mem_interior K (inv_pos.mpr hr_pos) hTv_int
    simpa [inv_smul_smul₀ hr_pos.ne'] using this
  exact ⟨r, v, hr_pos, hv_int, hTv_eq, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- **Uniqueness of the positive eigenvector (Strong Krein–Rutman):**
any nonzero cone eigenvector `w ∈ K \ {0}` of a strongly positive operator `T` has eigenvalue `r`
and is a positive scalar multiple of `v`. -/
theorem strong_krein_rutman_unique_positive_eigenvector (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsStronglyPositive K T) {r : ℝ} {v : E} (hr : 0 < r) (hv : v ∈ interior (K : Set E))
    (hTv : T v = r • v) {μ : ℝ} {w : E} (hw : w ∈ K) (hw0 : w ≠ 0) (hTw : T w = μ • w) :
    μ = r ∧ ∃ c : ℝ, 0 < c ∧ w = c • v := by
  have hTw_int : T w ∈ interior (K : Set E) := hT w hw hw0
  have hμ_pos : 0 < μ := by
    by_contra h
    push Not at h
    have hneg : -(μ • w) ∈ K := by
      rw [← neg_smul]
      exact K.smul_mem (neg_nonneg.mpr h) hw
    have hpos : μ • w ∈ K := hTw ▸ interior_subset hTw_int
    have h0 : μ • w = 0 := K.pointed hpos hneg
    exact K.ne_zero_of_mem_interior hTw_int (hTw.trans h0)
  have hw_int : w ∈ interior (K : Set E) := by
    rw [hTw] at hTw_int
    simpa [inv_smul_smul₀ hμ_pos.ne'] using smul_mem_interior K (inv_pos.mpr hμ_pos) hTw_int
  have hμ_le_r : μ ≤ r := by
    have := real_eigenvalue_abs_le_of_le_smul K hT.isConePreserving hv hr.le
      (hTv ▸ cone_le_refl K (r • v)) hw0 hTw
    exact (le_abs_self μ).trans this
  have hr_le_μ : r ≤ μ := by
    have hv0 : v ≠ 0 := K.ne_zero_of_mem_interior hv
    have := real_eigenvalue_abs_le_of_le_smul K hT.isConePreserving hw_int hμ_pos.le
      (hTw ▸ cone_le_refl K (μ • w)) hv0 hTv
    exact (le_abs_self r).trans this
  have hμr : μ = r := le_antisymm hμ_le_r hr_le_μ
  -- Now prove `w = t₀ • v` for `t₀ = sInf {t | w ≤_K t • v}`.
  let I : Set ℝ := {t : ℝ | K.le w (t • v)}
  have hI_ne : I.Nonempty := by
    obtain ⟨t, _, ht⟩ := exists_le_smul_of_mem_interior K hv w
    exact ⟨t, ht⟩
  have hI_bdd : BddBelow I := by
    refine ⟨0, fun t ht => ?_⟩
    by_contra htneg
    push Not at htneg
    have h1 : w + (-t) • v ∈ K := K.add_mem hw (K.smul_mem (neg_nonneg.mpr htneg.le) (interior_subset hv))
    have h2 : -(w + (-t) • v) ∈ K := by
      have heq : -(w + (-t) • v) = t • v - w := by rw [neg_smul]; abel
      rw [heq]; exact ht
    have h0 : w + (-t) • v = 0 := K.pointed h1 h2
    have hwn : -w ∈ K := by
      have : -w = (-t) • v := (eq_neg_of_add_eq_zero_right h0).symm
      rw [this]
      exact K.smul_mem (neg_nonneg.mpr htneg.le) (interior_subset hv)
    exact hw0 (K.pointed hw hwn)
  set t₀ : ℝ := sInf I
  have ht₀_mem : t₀ ∈ I := by
    have hcl : IsClosed I :=
      K.isClosed.preimage ((continuous_id.smul continuous_const).sub continuous_const)
    exact hcl.csInf_mem hI_ne hI_bdd
  have hdiff0 : t₀ • v - w = 0 := by
    by_contra hne
    have hTint : T (t₀ • v - w) ∈ interior (K : Set E) := hT _ ht₀_mem hne
    have hTint' : r • (t₀ • v - w) ∈ interior (K : Set E) := by
      rwa [map_sub, map_smul, hTv, hTw, hμr, smul_comm, ← smul_sub] at hTint
    have hint : t₀ • v - w ∈ interior (K : Set E) := by
      simpa [inv_smul_smul₀ hr.ne'] using smul_mem_interior K (inv_pos.mpr hr) hTint'
    obtain ⟨s, hs, hle_s⟩ := exists_le_smul_of_mem_interior K hint v
    have hmem_smaller : t₀ - s⁻¹ ∈ I := by
      have h1 : K.le (s⁻¹ • v) (t₀ • v - w) := by
        have := cone_le_smul K (inv_nonneg.mpr hs.le) hle_s
        simpa [inv_smul_smul₀ hs.ne'] using this
      change (t₀ - s⁻¹) • v - w ∈ K
      have heq : (t₀ - s⁻¹) • v - w = (t₀ • v - w) - s⁻¹ • v := by rw [sub_smul]; abel
      rw [heq]
      exact h1
    have hle : t₀ ≤ t₀ - s⁻¹ := csInf_le hI_bdd hmem_smaller
    have : 0 < s⁻¹ := inv_pos.mpr hs
    linarith
  have hw_eq : w = t₀ • v := (sub_eq_zero.mp hdiff0).symm
  have ht₀_pos : 0 < t₀ := by
    have hnonneg : 0 ≤ t₀ := le_csInf hI_ne fun t ht => by
      by_contra htneg
      push Not at htneg
      have h1 : w + (-t) • v ∈ K := K.add_mem hw (K.smul_mem (neg_nonneg.mpr htneg.le) (interior_subset hv))
      have h2 : -(w + (-t) • v) ∈ K := by
        have heq : -(w + (-t) • v) = t • v - w := by rw [neg_smul]; abel
        rw [heq]; exact ht
      have h0 : w + (-t) • v = 0 := K.pointed h1 h2
      have hwn : -w ∈ K := by
        have : -w = (-t) • v := (eq_neg_of_add_eq_zero_right h0).symm
        rw [this]; exact K.smul_mem (neg_nonneg.mpr htneg.le) (interior_subset hv)
      exact hw0 (K.pointed hw hwn)
    rcases lt_or_eq_of_le hnonneg with h | h
    · exact h
    · exfalso; rw [← h, zero_smul] at hw_eq; exact hw0 hw_eq
  exact ⟨hμr, t₀, ht₀_pos, hw_eq⟩

omit [FiniteDimensional ℝ E] in
/-- **Simplicity and Strict Real Spectral Gap (Strong Krein–Rutman):**
for any real eigenvector `w ≠ 0` with `T w = μ • w`, either `μ = r` and `w` is a nonzero scalar
multiple of `v`, OR `|μ| < r`. -/
theorem strong_krein_rutman_simple_and_real_spectral_gap (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsStronglyPositive K T) {r : ℝ} {v : E} (hr : 0 < r) (hv : v ∈ interior (K : Set E))
    (hTv : T v = r • v) {μ : ℝ} {w : E} (hw0 : w ≠ 0) (hTw : T w = μ • w) :
    (μ = r ∧ ∃ c : ℝ, c ≠ 0 ∧ w = c • v) ∨ |μ| < r := by
  by_cases hμ0 : μ = 0
  · right; simp [hμ0, hr]
  · let J : Set ℝ := {t : ℝ | 0 ≤ t ∧ K.le (-(t • v)) w ∧ K.le w (t • v)}
    have hJ_ne : J.Nonempty := by
      obtain ⟨t, ht, h1, h2⟩ := exists_abs_le_smul_of_mem_interior K hv w
      exact ⟨t, ht.le, h1, h2⟩
    have hJ_bdd : BddBelow J := ⟨0, fun _ ht => ht.1⟩
    set t₀ : ℝ := sInf J
    have ht₀_nonneg : 0 ≤ t₀ := le_csInf hJ_ne fun _ ht => ht.1
    have ht₀_mem : t₀ ∈ J := by
      have hclosed : IsClosed J := by
        have h1 : IsClosed {t : ℝ | 0 ≤ t} := isClosed_le continuous_const continuous_id
        have h2 : IsClosed {t : ℝ | w - -(t • v) ∈ (K : Set E)} :=
          K.isClosed.preimage (continuous_const.sub (continuous_id.smul continuous_const).neg)
        have h3 : IsClosed {t : ℝ | t • v - w ∈ (K : Set E)} :=
          K.isClosed.preimage ((continuous_id.smul continuous_const).sub continuous_const)
        have heq : J = {t : ℝ | 0 ≤ t} ∩ {t : ℝ | w - -(t • v) ∈ (K : Set E)} ∩
            {t : ℝ | t • v - w ∈ (K : Set E)} := by
          ext t; simp [J, ProperSolidCone.le, and_assoc]
        rw [heq]
        exact (h1.inter h2).inter h3
      exact hclosed.csInf_mem hJ_ne hJ_bdd
    have ht₀_pos : 0 < t₀ := by
      rcases lt_or_eq_of_le ht₀_nonneg with h | h
      · exact h
      · exfalso
        have h1 : w ∈ K := by simpa [ProperSolidCone.le, ← h] using ht₀_mem.2.1
        have h2 : -w ∈ K := by simpa [ProperSolidCone.le, ← h] using ht₀_mem.2.2
        exact hw0 (K.pointed h1 h2)
    have hminus : t₀ • v - w ∈ K := ht₀_mem.2.2
    have hplus : t₀ • v + w ∈ K := by
      simpa [ProperSolidCone.le, sub_neg_eq_add, add_comm] using ht₀_mem.2.1
    by_cases hcase : t₀ • v - w = 0 ∨ t₀ • v + w = 0
    · left
      rcases hcase with h1 | h2
      · have hw_eq : w = t₀ • v := (sub_eq_zero.mp h1).symm
        have hμr : μ = r := by
          have : (μ * t₀) • v = (r * t₀) • v := by
            calc (μ * t₀) • v = μ • w := by rw [hw_eq, mul_smul]
              _ = T w := hTw.symm
              _ = t₀ • T v := by rw [hw_eq, map_smul]
              _ = (r * t₀) • v := by rw [hTv, smul_smul, mul_comm]
          have hv0 : v ≠ 0 := K.ne_zero_of_mem_interior hv
          have hsub : (μ * t₀ - r * t₀) • v = 0 := by rw [sub_smul, this, sub_self]
          have hcoef : μ * t₀ - r * t₀ = 0 := (smul_eq_zero.mp hsub).resolve_right hv0
          nlinarith
        exact ⟨hμr, t₀, ht₀_pos.ne', hw_eq⟩
      · have hw_eq : w = (-t₀) • v := by
          have := eq_neg_of_add_eq_zero_right h2
          simpa [neg_smul] using this
        have hμr : μ = r := by
          have : (μ * (-t₀)) • v = (r * (-t₀)) • v := by
            calc (μ * (-t₀)) • v = μ • w := by rw [hw_eq, mul_smul]
              _ = T w := hTw.symm
              _ = (-t₀) • T v := by rw [hw_eq, map_smul]
              _ = (r * (-t₀)) • v := by rw [hTv, smul_smul, mul_comm]
          have hv0 : v ≠ 0 := K.ne_zero_of_mem_interior hv
          have hsub : (μ * (-t₀) - r * (-t₀)) • v = 0 := by rw [sub_smul, this, sub_self]
          have hcoef : μ * (-t₀) - r * (-t₀) = 0 := (smul_eq_zero.mp hsub).resolve_right hv0
          nlinarith
        exact ⟨hμr, -t₀, (neg_lt_zero.mpr ht₀_pos).ne, hw_eq⟩
    · right
      push Not at hcase
      rcases hcase with ⟨hm_ne, hp_ne⟩
      have hTm_int : (t₀ * r) • v - μ • w ∈ interior (K : Set E) := by
        have h := hT _ hminus hm_ne
        rwa [map_sub, map_smul, hTv, hTw, smul_smul] at h
      have hTp_int : (t₀ * r) • v + μ • w ∈ interior (K : Set E) := by
        have h := hT _ hplus hp_ne
        rwa [map_add, map_smul, hTv, hTw, smul_smul] at h
      have habs_pos : 0 < |μ| := abs_pos.mpr hμ0
      have hint1 : (t₀ * r / |μ|) • v - w ∈ interior (K : Set E) := by
        rcases lt_or_gt_of_ne hμ0 with hlt | hgt
        · rw [abs_of_neg hlt]
          have h := smul_mem_interior K (inv_pos.mpr (neg_pos.mpr hlt)) hTp_int
          have heq : (t₀ * r / -μ) • v - w = (-μ)⁻¹ • ((t₀ * r) • v + μ • w) := by
            rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul]
            have : (-μ)⁻¹ * μ = -1 := by field_simp
            rw [this, neg_one_smul, ← sub_eq_add_neg]
          rwa [heq]
        · rw [abs_of_pos hgt]
          have h := smul_mem_interior K (inv_pos.mpr hgt) hTm_int
          have heq : (t₀ * r / μ) • v - w = μ⁻¹ • ((t₀ * r) • v - μ • w) := by
            rw [smul_sub, smul_smul, smul_smul, div_eq_inv_mul, inv_mul_cancel₀ hgt.ne', one_smul]
          rwa [heq]
      have hint2 : (t₀ * r / |μ|) • v + w ∈ interior (K : Set E) := by
        rcases lt_or_gt_of_ne hμ0 with hlt | hgt
        · rw [abs_of_neg hlt]
          have h := smul_mem_interior K (inv_pos.mpr (neg_pos.mpr hlt)) hTm_int
          have heq : (t₀ * r / -μ) • v + w = (-μ)⁻¹ • ((t₀ * r) • v - μ • w) := by
            rw [smul_sub, smul_smul, smul_smul, div_eq_inv_mul]
            have : (-μ)⁻¹ * μ = -1 := by field_simp
            rw [this, neg_one_smul, sub_neg_eq_add]
          rwa [heq]
        · rw [abs_of_pos hgt]
          have h := smul_mem_interior K (inv_pos.mpr hgt) hTp_int
          have heq : (t₀ * r / μ) • v + w = μ⁻¹ • ((t₀ * r) • v + μ • w) := by
            rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, inv_mul_cancel₀ hgt.ne', one_smul]
          rwa [heq]
      obtain ⟨s₁, hs₁, hle1⟩ := exists_le_smul_of_mem_interior K hint1 v
      obtain ⟨s₂, hs₂, hle2⟩ := exists_le_smul_of_mem_interior K hint2 v
      set ε : ℝ := min (min s₁⁻¹ s₂⁻¹) (t₀ * r / (2 * |μ|))
      have hε_pos : 0 < ε := by
        apply lt_min (lt_min (inv_pos.mpr hs₁) (inv_pos.mpr hs₂))
        positivity
      have hε_mem : t₀ * r / |μ| - ε ∈ J := by
        refine ⟨?_, ?_, ?_⟩
        · have : ε ≤ t₀ * r / (2 * |μ|) := min_le_right _ _
          have hpos : 0 < t₀ * r / |μ| := by positivity
          have : t₀ * r / (2 * |μ|) = (t₀ * r / |μ|) / 2 := by ring
          linarith
        · rw [ProperSolidCone.le, sub_neg_eq_add, add_comm]
          have hbase : K.le (s₂⁻¹ • v) ((t₀ * r / |μ|) • v + w) := by
            have := cone_le_smul K (inv_nonneg.mpr hs₂.le) hle2
            simpa [inv_smul_smul₀ hs₂.ne'] using this
          have hεs₂ : ε ≤ s₂⁻¹ := (min_le_left _ _).trans (min_le_right _ _)
          have hstep : K.le (ε • v) (s₂⁻¹ • v) := by
            rw [ProperSolidCone.le, ← sub_smul]
            exact K.smul_mem (sub_nonneg.mpr hεs₂) (interior_subset hv)
          have hcomb := cone_le_trans K hstep hbase
          rw [ProperSolidCone.le] at hcomb
          have heq : (t₀ * r / |μ| - ε) • v + w = ((t₀ * r / |μ|) • v + w) - ε • v := by
            rw [sub_smul]; abel
          rwa [heq]
        · rw [ProperSolidCone.le]
          have hbase : K.le (s₁⁻¹ • v) ((t₀ * r / |μ|) • v - w) := by
            have := cone_le_smul K (inv_nonneg.mpr hs₁.le) hle1
            simpa [inv_smul_smul₀ hs₁.ne'] using this
          have hεs₁ : ε ≤ s₁⁻¹ := (min_le_left _ _).trans (min_le_left _ _)
          have hstep : K.le (ε • v) (s₁⁻¹ • v) := by
            rw [ProperSolidCone.le, ← sub_smul]
            exact K.smul_mem (sub_nonneg.mpr hεs₁) (interior_subset hv)
          have hcomb := cone_le_trans K hstep hbase
          rw [ProperSolidCone.le] at hcomb
          have heq : (t₀ * r / |μ| - ε) • v - w = ((t₀ * r / |μ|) • v - w) - ε • v := by
            rw [sub_smul]; abel
          rwa [heq]
      have hle : t₀ ≤ t₀ * r / |μ| - ε := csInf_le hJ_bdd hε_mem
      have hlt : t₀ < t₀ * r / |μ| := by linarith
      rw [lt_div_iff₀ habs_pos] at hlt
      nlinarith

omit [FiniteDimensional ℝ E] in
/-- Simplicity of the Krein–Rutman eigenspace `ker (T - r I) = ℝ • v`. -/
theorem strong_krein_rutman_eigenspace_simple (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsStronglyPositive K T) {r : ℝ} {v : E} (hr : 0 < r) (hv : v ∈ interior (K : Set E))
    (hTv : T v = r • v) {w : E} (hTw : T w = r • w) :
    ∃ c : ℝ, w = c • v := by
  by_cases hw0 : w = 0
  · exact ⟨0, by simp [hw0]⟩
  · rcases strong_krein_rutman_simple_and_real_spectral_gap K hT hr hv hTv hw0 hTw with
      ⟨_, c, _, hc⟩ | hlt
    · exact ⟨c, hc⟩
    · rw [abs_of_pos hr] at hlt
      exact absurd hlt (lt_irrefl r)

omit [FiniteDimensional ℝ E] in
/-- Strict spectral-radius dominance for every real eigenvalue `μ ≠ r`. -/
theorem strong_krein_rutman_real_eigenvalue_strict (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsStronglyPositive K T) {r : ℝ} {v : E} (hr : 0 < r) (hv : v ∈ interior (K : Set E))
    (hTv : T v = r • v) {μ : ℝ} {w : E} (hw0 : w ≠ 0) (hTw : T w = μ • w) (hμr : μ ≠ r) :
    |μ| < r := by
  rcases strong_krein_rutman_simple_and_real_spectral_gap K hT hr hv hTv hw0 hTw with
    ⟨hEq, _⟩ | hlt
  · exact absurd hEq hμr
  · exact hlt

omit [FiniteDimensional ℝ E] in
/-- **Strict Complex Spectral-Radius Dominance (Strong Krein–Rutman):**
every non-real eigenvalue `a + i b` (`b ≠ 0`, realized as a 2D real invariant plane
`T x = a x - b y`, `T y = b x + a y`) satisfies `√(a² + b²) < r`. -/
theorem strong_krein_rutman_complex_spectral_gap (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsStronglyPositive K T) {r : ℝ} {v : E} (hr : 0 < r) (hv : v ∈ interior (K : Set E))
    (hTv : T v = r • v) {a b : ℝ} (hb : b ≠ 0) {x y : E} (hxy : x ≠ 0 ∨ y ≠ 0)
    (hx : T x = a • x - b • y) (hy : T y = b • x + a • y) :
    Real.sqrt (a ^ 2 + b ^ 2) < r := by
  set ρ := Real.sqrt (a ^ 2 + b ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨α, hcosα, hsinα, hrot⟩ := complex_plane_rotation T hx hy hρ_pos
  let w : ℝ → E := fun θ => Real.cos θ • x + Real.sin θ • y
  let J : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∀ θ : ℝ, K.le (w θ) (t • v)}
  have hJ_ne : J.Nonempty := by
    obtain ⟨t₁, ht₁, hx1, hx2⟩ := exists_abs_le_smul_of_mem_interior K hv x
    obtain ⟨t₂, ht₂, hy1, hy2⟩ := exists_abs_le_smul_of_mem_interior K hv y
    set M := max t₁ t₂
    have hM : 0 < M := lt_of_lt_of_le ht₁ (le_max_left _ _)
    refine ⟨2 * M, by positivity, fun θ => ?_⟩
    have hcos_le : K.le (Real.cos θ • x) (M • v) := by
      by_cases hc : 0 ≤ Real.cos θ
      · refine cone_le_trans K (cone_le_smul K hc hx2) ?_
        rw [ProperSolidCone.le, smul_smul, ← sub_smul]
        exact K.smul_mem (by nlinarith [Real.cos_le_one θ, le_max_left t₁ t₂]) (interior_subset hv)
      · push Not at hc
        have hx1' : K.le (-x) (t₁ • v) := by
          rw [ProperSolidCone.le, sub_neg_eq_add]
          simpa [ProperSolidCone.le, sub_neg_eq_add, add_comm] using hx1
        have h1 : K.le (Real.cos θ • x) ((-Real.cos θ) • (t₁ • v)) := by
          simpa [neg_smul, smul_neg] using cone_le_smul K (neg_nonneg.mpr hc.le) hx1'
        refine cone_le_trans K h1 ?_
        rw [ProperSolidCone.le, smul_smul, ← sub_smul]
        exact K.smul_mem (by nlinarith [Real.neg_one_le_cos θ, le_max_left t₁ t₂]) (interior_subset hv)
    have hsin_le : K.le (Real.sin θ • y) (M • v) := by
      by_cases hs : 0 ≤ Real.sin θ
      · refine cone_le_trans K (cone_le_smul K hs hy2) ?_
        rw [ProperSolidCone.le, smul_smul, ← sub_smul]
        exact K.smul_mem (by nlinarith [Real.sin_le_one θ, le_max_right t₁ t₂]) (interior_subset hv)
      · push Not at hs
        have hy1' : K.le (-y) (t₂ • v) := by
          rw [ProperSolidCone.le, sub_neg_eq_add]
          simpa [ProperSolidCone.le, sub_neg_eq_add, add_comm] using hy1
        have h1 : K.le (Real.sin θ • y) ((-Real.sin θ) • (t₂ • v)) := by
          simpa [neg_smul, smul_neg] using cone_le_smul K (neg_nonneg.mpr hs.le) hy1'
        refine cone_le_trans K h1 ?_
        rw [ProperSolidCone.le, smul_smul, ← sub_smul]
        exact K.smul_mem (by nlinarith [Real.neg_one_le_sin θ, le_max_right t₁ t₂]) (interior_subset hv)
    have hsum := cone_le_add K hcos_le hsin_le
    have heq : M • v + M • v = (2 * M) • v := by rw [← add_smul, two_mul]
    simpa [w, heq] using hsum
  have hJ_bdd : BddBelow J := ⟨0, fun _ ht => ht.1⟩
  set t₀ : ℝ := sInf J
  have ht₀_nonneg : 0 ≤ t₀ := le_csInf hJ_ne fun _ ht => ht.1
  have ht₀_mem : t₀ ∈ J := by
    have hclosed : IsClosed J := by
      have h1 : IsClosed {t : ℝ | 0 ≤ t} := isClosed_le continuous_const continuous_id
      have h2 : IsClosed (⋂ θ : ℝ, {t : ℝ | t • v - w θ ∈ (K : Set E)}) :=
        isClosed_iInter fun θ =>
          K.isClosed.preimage ((continuous_id.smul continuous_const).sub continuous_const)
      have heq : J = {t : ℝ | 0 ≤ t} ∩ ⋂ θ : ℝ, {t : ℝ | t • v - w θ ∈ (K : Set E)} := by
        ext t; simp [J, ProperSolidCone.le]
      rw [heq]
      exact h1.inter h2
    exact hclosed.csInf_mem hJ_ne hJ_bdd
  have ht₀_pos : 0 < t₀ := by
    rcases lt_or_eq_of_le ht₀_nonneg with h | h
    · exact h
    · exfalso
      have h0 : ∀ θ, -w θ ∈ K := fun θ => by
        simpa [ProperSolidCone.le, ← h] using ht₀_mem.2 θ
      have hx_neg : -x ∈ K := by simpa [w] using h0 0
      have hx_pos : x ∈ K := by simpa [w] using h0 Real.pi
      have hy_neg : -y ∈ K := by simpa [w] using h0 (Real.pi / 2)
      have hy_pos : y ∈ K := by simpa [w] using h0 (-(Real.pi / 2))
      rcases hxy with hx0 | hy0
      · exact hx0 (K.pointed hx_pos hx_neg)
      · exact hy0 (K.pointed hy_pos hy_neg)
  -- Key non-vanishing: `t₀ • v - w θ ≠ 0` for every `θ`, because `b ≠ 0` precludes `x, y ∈ ℝ • v`.
  have hdiff_ne : ∀ θ : ℝ, t₀ • v - w θ ≠ 0 := by
    intro θ h0
    have hw1 : w θ = t₀ • v := (sub_eq_zero.mp h0).symm
    have hw2 : w (θ - α) = (t₀ * r / ρ) • v := by
      have h1 : T (w θ) = (t₀ * r) • v := by rw [hw1, map_smul, hTv, smul_smul]
      have h2 : T (w θ) = ρ • w (θ - α) := hrot θ
      have h3 : ρ • w (θ - α) = (t₀ * r) • v := h2.symm.trans h1
      calc w (θ - α) = ρ⁻¹ • (ρ • w (θ - α)) := (inv_smul_smul₀ hρ_pos.ne' _).symm
        _ = ρ⁻¹ • ((t₀ * r) • v) := by rw [h3]
        _ = (t₀ * r / ρ) • v := by rw [smul_smul, div_eq_inv_mul]
    -- Invert the 2×2 rotation matrix with determinant `-sin α = -b / ρ ≠ 0`.
    have hdet : Real.cos θ * Real.sin (θ - α) - Real.sin θ * Real.cos (θ - α) = -Real.sin α := by
      rw [Real.sin_sub, Real.cos_sub]
      linear_combination -Real.sin α * Real.cos_sq_add_sin_sq θ
    have hsinα_ne : Real.sin α ≠ 0 := by rw [hsinα]; exact div_ne_zero hb hρ_pos.ne'
    have hx_colin : ∃ c : ℝ, x = c • v := by
      refine ⟨(Real.sin (θ - α) * t₀ - Real.sin θ * (t₀ * r / ρ)) / (-Real.sin α), ?_⟩
      have hcomb : (-Real.sin α) • x =
          (Real.sin (θ - α) * t₀ - Real.sin θ * (t₀ * r / ρ)) • v := by
        have h := congrArg (fun z => Real.sin (θ - α) • z) hw1
        have h' := congrArg (fun z => Real.sin θ • z) hw2
        have hsub := congrArg₂ (· - ·) h h'
        dsimp only [w] at hsub
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          smul_smul, smul_smul] at hsub
        have hleft :
            ((Real.sin (θ - α) * Real.cos θ) • x + (Real.sin (θ - α) * Real.sin θ) • y) -
            ((Real.sin θ * Real.cos (θ - α)) • x + (Real.sin θ * Real.sin (θ - α)) • y) =
            (-Real.sin α) • x := by
          have : Real.sin (θ - α) * Real.cos θ - Real.sin θ * Real.cos (θ - α) = -Real.sin α := by
            linarith [hdet]
          rw [← this, sub_smul]
          have hsym : Real.sin (θ - α) * Real.sin θ = Real.sin θ * Real.sin (θ - α) := mul_comm _ _
          rw [hsym]; abel
        rw [hleft, ← sub_smul] at hsub
        exact hsub
      calc x = (-Real.sin α)⁻¹ • ((-Real.sin α) • x) :=
            (inv_smul_smul₀ (neg_ne_zero.mpr hsinα_ne) x).symm
        _ = (-Real.sin α)⁻¹ • ((Real.sin (θ - α) * t₀ - Real.sin θ * (t₀ * r / ρ)) • v) := by
            rw [hcomb]
        _ = ((Real.sin (θ - α) * t₀ - Real.sin θ * (t₀ * r / ρ)) / (-Real.sin α)) • v := by
            rw [smul_smul]; congr 1; ring
    have hy_colin : ∃ d : ℝ, y = d • v := by
      refine ⟨(Real.cos θ * (t₀ * r / ρ) - Real.cos (θ - α) * t₀) / (-Real.sin α), ?_⟩
      have hcomb : (-Real.sin α) • y =
          (Real.cos θ * (t₀ * r / ρ) - Real.cos (θ - α) * t₀) • v := by
        have h := congrArg (fun z => Real.cos θ • z) hw2
        have h' := congrArg (fun z => Real.cos (θ - α) • z) hw1
        have hsub := congrArg₂ (· - ·) h h'
        dsimp only [w] at hsub
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          smul_smul, smul_smul] at hsub
        have hleft :
            ((Real.cos θ * Real.cos (θ - α)) • x + (Real.cos θ * Real.sin (θ - α)) • y) -
            ((Real.cos (θ - α) * Real.cos θ) • x + (Real.cos (θ - α) * Real.sin θ) • y) =
            (-Real.sin α) • y := by
          have : Real.cos θ * Real.sin (θ - α) - Real.cos (θ - α) * Real.sin θ = -Real.sin α := by
            linarith [hdet]
          rw [← this, sub_smul]
          have hsym : Real.cos θ * Real.cos (θ - α) = Real.cos (θ - α) * Real.cos θ := mul_comm _ _
          rw [hsym]; abel
        rw [hleft, ← sub_smul] at hsub
        exact hsub
      calc y = (-Real.sin α)⁻¹ • ((-Real.sin α) • y) :=
            (inv_smul_smul₀ (neg_ne_zero.mpr hsinα_ne) y).symm
        _ = (-Real.sin α)⁻¹ • ((Real.cos θ * (t₀ * r / ρ) - Real.cos (θ - α) * t₀) • v) := by
            rw [hcomb]
        _ = ((Real.cos θ * (t₀ * r / ρ) - Real.cos (θ - α) * t₀) / (-Real.sin α)) • v := by
            rw [smul_smul]; congr 1; ring
    rcases hx_colin with ⟨c, rfl⟩
    rcases hy_colin with ⟨d, rfl⟩
    have hv0 : v ≠ 0 := K.ne_zero_of_mem_interior hv
    have heq1 : (c * r - (a * c - b * d)) • v = 0 := by
      have h1 : T (c • v) = (c * r) • v := by rw [map_smul, hTv, smul_smul]
      have h2 : T (c • v) = (a * c - b * d) • v := by
        rw [hx, smul_smul, smul_smul, ← sub_smul]
      rw [sub_smul, ← h1, ← h2, sub_self]
    have heq2 : (d * r - (b * c + a * d)) • v = 0 := by
      have h1 : T (d • v) = (d * r) • v := by rw [map_smul, hTv, smul_smul]
      have h2 : T (d • v) = (b * c + a * d) • v := by
        rw [hy, smul_smul, smul_smul, ← add_smul]
      rw [sub_smul, ← h1, ← h2, sub_self]
    have hc1 : c * r - (a * c - b * d) = 0 := (smul_eq_zero.mp heq1).resolve_right hv0
    have hc2 : d * r - (b * c + a * d) = 0 := (smul_eq_zero.mp heq2).resolve_right hv0
    have hsumsq : ((r - a) ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = 0 := by
      nlinarith [hc1, hc2]
    have hpos1 : 0 < (r - a) ^ 2 + b ^ 2 := by positivity
    have hcd0 : c ^ 2 + d ^ 2 = 0 := by nlinarith
    have hc0 : c = 0 := by nlinarith
    have hd0 : d = 0 := by nlinarith
    rcases hxy with hx0 | hy0
    · exact hx0 (by simp [hc0])
    · exact hy0 (by simp [hd0])
  -- Applying `T` sends every `t₀ • v - w θ` strictly into `interior K`.
  have hall_int : ∀ θ : ℝ, (t₀ * r / ρ) • v - w θ ∈ interior (K : Set E) := by
    intro θ
    have h1 : T (t₀ • v - w (θ + α)) ∈ interior (K : Set E) :=
      hT _ (ht₀_mem.2 (θ + α)) (hdiff_ne (θ + α))
    have hrot' : T (w (θ + α)) = ρ • w θ := by
      have := hrot (θ + α)
      simpa [w, add_sub_cancel_right] using this
    rw [map_sub, map_smul, hTv, smul_smul, hrot'] at h1
    have h2 := smul_mem_interior K (inv_pos.mpr hρ_pos) h1
    have heq : ρ⁻¹ • ((t₀ * r) • v - ρ • w θ) = (t₀ * r / ρ) • v - w θ := by
      rw [smul_sub, smul_smul, smul_smul, div_eq_inv_mul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
    rwa [heq] at h2
  -- Use the tube lemma on `{t₀ * r / ρ} × [0, 2π]` to decrease `t₀ * r / ρ` uniformly in `θ`.
  let F : ℝ × ℝ → E := fun p => p.1 • v - w p.2
  have hF_cont : Continuous F :=
    (continuous_fst.smul continuous_const).sub
      (((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
        ((Real.continuous_sin.comp continuous_snd).smul continuous_const))
  have hU_open : IsOpen (F ⁻¹' interior (K : Set E)) := isOpen_interior.preimage hF_cont
  have hsub : ({t₀ * r / ρ} : Set ℝ) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) ⊆
      F ⁻¹' interior (K : Set E) := by
    rintro ⟨s, θ⟩ ⟨hs, _⟩
    rw [mem_singleton_iff] at hs
    change s = t₀ * r / ρ at hs
    change s • v - w θ ∈ interior (K : Set E)
    rw [hs]
    exact hall_int θ
  obtain ⟨U, V, hUop, _, hUsub, hVsub, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU_open hsub
  have hmemU : t₀ * r / ρ ∈ U := hUsub (mem_singleton _)
  rcases Metric.mem_nhds_iff.mp (hUop.mem_nhds hmemU) with ⟨δ, hδ, hδball⟩
  set s : ℝ := t₀ * r / ρ - min (δ / 2) (t₀ * r / (2 * ρ))
  have hs_lt : s < t₀ * r / ρ := by
    have : 0 < min (δ / 2) (t₀ * r / (2 * ρ)) := lt_min (by positivity) (by positivity)
    linarith
  have hs_nonneg : 0 ≤ s := by
    have : min (δ / 2) (t₀ * r / (2 * ρ)) ≤ t₀ * r / (2 * ρ) := min_le_right _ _
    have h2 : t₀ * r / (2 * ρ) = (t₀ * r / ρ) / 2 := by ring
    have hpos : 0 < t₀ * r / ρ := by positivity
    linarith
  have hs_in_U : s ∈ U := hδball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : 0 < min (δ / 2) (t₀ * r / (2 * ρ)) := lt_min (by positivity) (by positivity)
    have h2 : min (δ / 2) (t₀ * r / (2 * ρ)) ≤ δ / 2 := min_le_left _ _
    rw [abs_of_neg (by linarith)]
    linarith)
  have hs_mem_J : s ∈ J := by
    refine ⟨hs_nonneg, fun θ => ?_⟩
    set k : ℤ := ⌊θ / (2 * Real.pi)⌋
    set θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hfl : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have hlt : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      constructor
      · have := (le_div_iff₀ h2pi).mp hfl; linarith
      · have := (div_lt_iff₀ h2pi).mp hlt; linarith
    have hw_eq : w θ' = w θ := by
      dsimp only [w, θ']
      rw [Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    have hmem_int : F (s, θ') ∈ interior (K : Set E) :=
      hUV ⟨hs_in_U, hVsub hθ'_mem⟩
    rw [ProperSolidCone.le, ← hw_eq]
    exact interior_subset hmem_int
  have hle : t₀ ≤ s := csInf_le hJ_bdd hs_mem_J
  have hlt : t₀ < t₀ * r / ρ := lt_of_le_of_lt hle hs_lt
  rw [lt_div_iff₀ hρ_pos] at hlt
  nlinarith

omit [Nontrivial E] in
/-- If `T` is strongly positive on `K`, its Banach adjoint `T*` is strongly positive on the dual
cone `K*`. -/
theorem dualOp_isStronglyPositive (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsStronglyPositive K T) :
    IsStronglyPositive (dualProperSolidCone K) (dualOp T) := by
  intro f hf hf0
  change dualOp T f ∈ interior (dualCone K)
  rw [mem_interior_dualCone_iff]
  intro x hx hx0
  exact dualCone_pos_of_mem_interior K hf hf0 (hT x hx hx0)

/-- **Dual Strong Krein–Rutman Theorem:**
the Banach adjoint `T*` of a strongly positive operator `T` has a strictly positive eigenvector
`f ∈ K*` (`∀ x ∈ K \ {0}, 0 < f x`) for the same simple dominant eigenvalue `r`, unique up to
positive scaling. -/
theorem strong_krein_rutman_dual (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsStronglyPositive K T) {r : ℝ} {v : E} (hr : 0 < r) (hv : v ∈ interior (K : Set E))
    (hTv : T v = r • v) :
    ∃ f ∈ dualCone K, (∀ x ∈ K, x ≠ 0 → 0 < f x) ∧ dualOp T f = r • f ∧
      ∀ g ∈ dualCone K, g ≠ 0 → ∀ μ : ℝ, dualOp T g = μ • g →
        μ = r ∧ ∃ c : ℝ, 0 < c ∧ g = c • f := by
  have : Nontrivial (StrongDual ℝ E) := nontrivial_strongDual_of_nontrivial
  have hTstar : IsStronglyPositive (dualProperSolidCone K) (dualOp T) :=
    dualOp_isStronglyPositive K hT
  obtain ⟨r', f, hr', hf_int, hTf, _⟩ :=
    strong_krein_rutman_exists (dualProperSolidCone K) hTstar
  have hf_strict : ∀ x ∈ K, x ≠ 0 → 0 < f x :=
    (mem_interior_dualCone_iff K f).mp hf_int
  have hfv_pos : 0 < f v := hf_strict v (interior_subset hv) (K.ne_zero_of_mem_interior hv)
  have hr'_eq : r' = r := by
    have h1 : (dualOp T f) v = r' * f v := by rw [hTf]; rfl
    have h2 : (dualOp T f) v = r * f v := by
      rw [dualOp_apply, hTv, map_smul, smul_eq_mul]
    nlinarith
  rw [hr'_eq] at hTf
  refine ⟨f, interior_subset hf_int, hf_strict, hTf, ?_⟩
  intro g hg hg0 μ hTg
  exact strong_krein_rutman_unique_positive_eigenvector (dualProperSolidCone K) hTstar
    hr hf_int hTf hg hg0 hTg

/-- **Collatz–Wielandt Minimax Theorem (Cone-Order Form):**
`r = sup {t ≥ 0 | ∃ x ∈ K \ {0}, t • x ≤_K T x} = inf {t ≥ 0 | ∃ x ∈ interior K, T x ≤_K t • x}`. -/
theorem collatz_wielandt_cone_minimax (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsStronglyPositive K T) {r : ℝ} {v : E} (hr : 0 < r) (hv : v ∈ interior (K : Set E))
    (hTv : T v = r • v) :
    r = sSup (cwLowerSet K T) ∧ r = sInf (cwUpperSet K T) := by
  obtain ⟨r₀, v₀, hr₀, hv₀, hTv₀, hr₀_sup⟩ := strong_krein_rutman_exists K hT
  have hr_eq_r₀ : r = r₀ :=
    (strong_krein_rutman_unique_positive_eigenvector K hT hr₀ hv₀ hTv₀
      (interior_subset hv) (K.ne_zero_of_mem_interior hv) hTv).1
  obtain ⟨f, hf_dual, hf_strict, hTf, _⟩ := strong_krein_rutman_dual K hT hr hv hTv
  constructor
  · rw [hr_eq_r₀, hr₀_sup]
  · apply le_antisymm
    · refine le_csInf ⟨r, hr.le, v, hv, hTv ▸ cone_le_refl K (r • v)⟩ ?_
      rintro t ⟨_, x, hx_int, hTx⟩
      have hfx : 0 < f x := hf_strict x (interior_subset hx_int) (K.ne_zero_of_mem_interior hx_int)
      have h0 : 0 ≤ f (t • x - T x) := hf_dual _ hTx
      rw [map_sub, map_smul, smul_eq_mul] at h0
      have hfTx : f (T x) = r * f x := by
        have := congrArg (fun g : StrongDual ℝ E => g x) hTf
        simpa [dualOp_apply] using this
      nlinarith
    · refine csInf_le ⟨0, fun _ ht => ht.1⟩ ⟨hr.le, v, hv, hTv ▸ cone_le_refl K (r • v)⟩

/-- **Collatz–Wielandt Minimax Theorem (Dual-Functional Ratio Form):**
`r = sup_{x ∈ K \ {0}} inf_{f ∈ K*, f x > 0} (f (T x) / f x)` and
`r = inf_{x ∈ interior K} sup_{f ∈ K*, f x > 0} (f (T x) / f x)`. -/
theorem collatz_wielandt_dual_minimax (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsStronglyPositive K T) {r : ℝ} {v : E} (hr : 0 < r) (hv : v ∈ interior (K : Set E))
    (hTv : T v = r • v) :
    r = sSup {m : ℝ | ∃ x ∈ K, x ≠ 0 ∧
      m = sInf {q : ℝ | ∃ f ∈ dualCone K, 0 < f x ∧ q = f (T x) / f x}} ∧
    r = sInf {M : ℝ | ∃ x ∈ interior (K : Set E),
      M = sSup {q : ℝ | ∃ f ∈ dualCone K, 0 < f x ∧ q = f (T x) / f x}} := by
  obtain ⟨f₀, hf₀_dual, hf₀_strict, hTf₀, _⟩ := strong_krein_rutman_dual K hT hr hv hTv
  have hv0 : v ≠ 0 := K.ne_zero_of_mem_interior hv
  have hratio_f₀ : ∀ x ∈ K, x ≠ 0 → f₀ (T x) / f₀ x = r := by
    intro x hx hx0
    have hpos : 0 < f₀ x := hf₀_strict x hx hx0
    have h1 : f₀ (T x) = r * f₀ x := by
      have := congrArg (fun g : StrongDual ℝ E => g x) hTf₀
      simpa [dualOp_apply] using this
    rw [h1, mul_div_cancel_right₀ r hpos.ne']
  have hratio_v : ∀ f ∈ dualCone K, 0 < f v → f (T v) / f v = r := by
    intro f _ hfv
    rw [hTv, map_smul, smul_eq_mul, mul_div_cancel_right₀ r hfv.ne']
  constructor
  · let A : Set ℝ := {m : ℝ | ∃ x ∈ K, x ≠ 0 ∧
      m = sInf {q : ℝ | ∃ f ∈ dualCone K, 0 < f x ∧ q = f (T x) / f x}}
    have hr_mem : r ∈ A := by
      refine ⟨v, interior_subset hv, hv0, ?_⟩
      let Q := {q : ℝ | ∃ f ∈ dualCone K, 0 < f v ∧ q = f (T v) / f v}
      have hQ_ne : Q.Nonempty := ⟨r, f₀, hf₀_dual, hf₀_strict v (interior_subset hv) hv0,
        (hratio_f₀ v (interior_subset hv) hv0).symm⟩
      apply le_antisymm
      · refine le_csInf hQ_ne ?_
        rintro q ⟨f, hf, hfv, rfl⟩
        rw [hratio_v f hf hfv]
      · exact csInf_le ⟨r, by rintro q ⟨f, hf, hfv, rfl⟩; rw [hratio_v f hf hfv]⟩
          ⟨f₀, hf₀_dual, hf₀_strict v (interior_subset hv) hv0,
            (hratio_f₀ v (interior_subset hv) hv0).symm⟩
    have hA_ub : ∀ m ∈ A, m ≤ r := by
      rintro m ⟨x, hx, hx0, rfl⟩
      have hbdd : BddBelow {q : ℝ | ∃ f ∈ dualCone K, 0 < f x ∧ q = f (T x) / f x} := by
        refine ⟨0, ?_⟩
        rintro q ⟨f, hf, hfx, rfl⟩
        exact div_nonneg (hf (T x) (hT.isConePreserving x hx)) hfx.le
      exact csInf_le hbdd ⟨f₀, hf₀_dual, hf₀_strict x hx hx0, (hratio_f₀ x hx hx0).symm⟩
    exact le_antisymm (le_csSup ⟨r, hA_ub⟩ hr_mem) (csSup_le ⟨r, hr_mem⟩ hA_ub)
  · let B : Set ℝ := {M : ℝ | ∃ x ∈ interior (K : Set E),
      M = sSup {q : ℝ | ∃ f ∈ dualCone K, 0 < f x ∧ q = f (T x) / f x}}
    have hr_mem : r ∈ B := by
      refine ⟨v, hv, ?_⟩
      let Q := {q : ℝ | ∃ f ∈ dualCone K, 0 < f v ∧ q = f (T v) / f v}
      have hQ_ne : Q.Nonempty := ⟨r, f₀, hf₀_dual, hf₀_strict v (interior_subset hv) hv0,
        (hratio_f₀ v (interior_subset hv) hv0).symm⟩
      apply le_antisymm
      · exact le_csSup ⟨r, by rintro q ⟨f, hf, hfv, rfl⟩; rw [hratio_v f hf hfv]⟩
          ⟨f₀, hf₀_dual, hf₀_strict v (interior_subset hv) hv0,
            (hratio_f₀ v (interior_subset hv) hv0).symm⟩
      · refine csSup_le hQ_ne ?_
        rintro q ⟨f, hf, hfv, rfl⟩
        rw [hratio_v f hf hfv]
    have hB_lb : ∀ M ∈ B, r ≤ M := by
      rintro M ⟨x, hx_int, rfl⟩
      obtain ⟨t, _, htx⟩ := exists_le_smul_of_mem_interior K hx_int (T x)
      have hbdd : BddAbove {q : ℝ | ∃ f ∈ dualCone K, 0 < f x ∧ q = f (T x) / f x} := by
        refine ⟨t, ?_⟩
        rintro q ⟨f, hf, hfx, rfl⟩
        have h0 : 0 ≤ f (t • x - T x) := hf _ htx
        rw [map_sub, map_smul, smul_eq_mul] at h0
        exact (div_le_iff₀ hfx).mpr (by linarith)
      have hx0 : x ≠ 0 := K.ne_zero_of_mem_interior hx_int
      exact le_csSup hbdd ⟨f₀, hf₀_dual, hf₀_strict x (interior_subset hx_int) hx0,
        (hratio_f₀ x (interior_subset hx_int) hx0).symm⟩
    exact le_antisymm (le_csInf ⟨r, hr_mem⟩ hB_lb) (csInf_le ⟨r, hB_lb⟩ hr_mem)

end FiniteDimStrong

end StrongKreinRutman

/-! ### Section 4: Weak Krein–Rutman Theorem (Theorem 6.1 of Krein–Rutman 1948) -/

section WeakKreinRutman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- **Weak Krein–Rutman Theorem (Theorem 6.1 of Krein–Rutman 1948):**
for any cone-preserving continuous linear operator `T` (`T(K) ⊆ K`) on a nontrivial
finite-dimensional real normed space with a proper closed solid cone `K`, there exists a spectral
radius eigenvalue `r ≥ 0` admitting BOTH a primal cone eigenvector `v ∈ K \ {0}` (`T v = r • v`)
AND a dual cone eigenvector `f ∈ K* \ {0}` (`T* f = r • f`), such that `r` dominates every real
and complex eigenvalue of `T`. -/
theorem weak_krein_rutman (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsConePreserving K T) :
    ∃ (r : ℝ) (v : E) (f : StrongDual ℝ E),
      0 ≤ r ∧ v ∈ K ∧ v ≠ 0 ∧ T v = r • v ∧
      f ∈ dualCone K ∧ f ≠ 0 ∧ dualOp T f = r • f ∧
      (∀ (μ : ℝ) (w : E), w ≠ 0 → T w = μ • w → |μ| ≤ r) ∧
      (∀ (a b : ℝ) (x y : E), (x ≠ 0 ∨ y ≠ 0) →
        T x = a • x - b • y → T y = b • x + a • y → Real.sqrt (a ^ 2 + b ^ 2) ≤ r) := by
  rcases K.solid with ⟨u, hu⟩
  obtain ⟨φ, hφ_dual, hφ_strict⟩ := krein_exists_strictly_positive_functional K
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by dsimp only [ε]; positivity
  have hε_le1 : ∀ n : ℕ, ε n ≤ 1 := fun n => by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    linarith
  let Tpert : ℕ → (E →L[ℝ] E) := fun n => T + (ε n • φ).smulRight u
  have hTpert_apply : ∀ n x, Tpert n x = T x + (ε n * φ x) • u := by
    intro n x
    simp [Tpert, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have hTpert_strong : ∀ n, IsStronglyPositive K (Tpert n) := by
    intro n x hx hx0
    rw [hTpert_apply]
    exact add_interior_mem_interior K (hT x hx)
      (smul_mem_interior K (mul_pos (hε_pos n) (hφ_strict x hx hx0)) hu)
  have hstep : ∀ n : ℕ, ∃ (r : ℝ) (v : E) (f : StrongDual ℝ E),
      0 < r ∧ r ≤ ‖T‖ + ‖φ‖ * ‖u‖ ∧
      v ∈ coneSphere K ∧ v ∈ interior (K : Set E) ∧ Tpert n v = r • v ∧
      f ∈ coneSphere (dualProperSolidCone K) ∧ dualOp (Tpert n) f = r • f := by
    intro n
    obtain ⟨r, v₀, hr, hv₀_int, hTv₀, _⟩ := strong_krein_rutman_exists K (hTpert_strong n)
    obtain ⟨f₀, hf₀_dual, hf₀_strict, hTf₀, _⟩ :=
      strong_krein_rutman_dual K (hTpert_strong n) hr hv₀_int hTv₀
    have hv₀_ne : v₀ ≠ 0 := K.ne_zero_of_mem_interior hv₀_int
    have hv₀_norm : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    set v : E := ‖v₀‖⁻¹ • v₀
    have hv_int : v ∈ interior (K : Set E) := smul_mem_interior K (inv_pos.mpr hv₀_norm) hv₀_int
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_norm.le), inv_mul_cancel₀ hv₀_norm.ne']
    have hvS : v ∈ coneSphere K := ⟨interior_subset hv_int, by simpa [Metric.mem_sphere] using hv_norm⟩
    have hTv : Tpert n v = r • v := by
      dsimp only [v]
      rw [map_smul, hTv₀, smul_comm]
    have hf₀_ne : f₀ ≠ 0 := by
      intro h0
      have := hf₀_strict v (interior_subset hv_int) (K.ne_zero_of_mem_interior hv_int)
      rw [h0] at this
      exact lt_irrefl 0 this
    have hf₀_norm : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀_ne
    set f : StrongDual ℝ E := ‖f₀‖⁻¹ • f₀
    have hf_norm : ‖f‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf₀_norm.le), inv_mul_cancel₀ hf₀_norm.ne']
    have hfS : f ∈ coneSphere (dualProperSolidCone K) :=
      ⟨smul_mem_dualCone K (inv_nonneg.mpr hf₀_norm.le) hf₀_dual,
        by simpa [Metric.mem_sphere] using hf_norm⟩
    have hTf : dualOp (Tpert n) f = r • f := by
      dsimp only [f]
      rw [map_smul, hTf₀, smul_comm]
    have hr_ub : r ≤ ‖T‖ + ‖φ‖ * ‖u‖ := by
      have h1 : r = ‖Tpert n v‖ := by
        rw [hTv, norm_smul, Real.norm_of_nonneg hr.le, hv_norm, mul_one]
      rw [h1, hTpert_apply]
      calc ‖T v + (ε n * φ v) • u‖
          ≤ ‖T v‖ + ‖(ε n * φ v) • u‖ := norm_add_le _ _
        _ ≤ ‖T‖ * ‖v‖ + |ε n * φ v| * ‖u‖ := by
            gcongr
            · exact T.le_opNorm v
            · rw [norm_smul, Real.norm_eq_abs]
        _ = ‖T‖ + ε n * |φ v| * ‖u‖ := by
            rw [hv_norm, mul_one, abs_mul, abs_of_pos (hε_pos n)]
        _ ≤ ‖T‖ + 1 * (‖φ‖ * ‖v‖) * ‖u‖ := by
            gcongr
            · exact hε_le1 n
            · simpa [Real.norm_eq_abs] using φ.le_opNorm v
        _ = ‖T‖ + ‖φ‖ * ‖u‖ := by rw [hv_norm, mul_one, one_mul]
    exact ⟨r, v, f, hr, hr_ub, hvS, hv_int, hTv, hfS, hTf⟩
  choose rn vn fn hrn_pos hrn_ub hvnS hvn_int hTvn hfnS hTfn using hstep
  -- Compactness of `[0, M] × S_K × S_{K*}`.
  set M : ℝ := ‖T‖ + ‖φ‖ * ‖u‖
  let Kprod : Set (ℝ × E × StrongDual ℝ E) :=
    Set.Icc 0 M ×ˢ (coneSphere K ×ˢ coneSphere (dualProperSolidCone K))
  have hKprod_comp : IsCompact Kprod :=
    isCompact_Icc.prod ((isCompact_coneSphere K).prod (isCompact_coneSphere (dualProperSolidCone K)))
  have hmem_prod : ∀ n, (rn n, vn n, fn n) ∈ Kprod := fun n =>
    ⟨⟨(hrn_pos n).le, hrn_ub n⟩, ⟨hvnS n, hfnS n⟩⟩
  obtain ⟨⟨r, v, f⟩, ⟨hr_Icc, hvS, hfS⟩, ψ, hψ_mono, htend⟩ :=
    hKprod_comp.tendsto_subseq hmem_prod
  have hr_tend : Tendsto (fun n => rn (ψ n)) atTop (𝓝 r) :=
    continuous_fst.continuousAt.tendsto.comp htend
  have hv_tend : Tendsto (fun n => vn (ψ n)) atTop (𝓝 v) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp htend
  have hf_tend : Tendsto (fun n => fn (ψ n)) atTop (𝓝 f) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp htend
  have hε_tend : Tendsto (fun n => ε (ψ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (ψ n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    simpa [ε, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
  have hTv : T v = r • v := by
    have hL : Tendsto (fun n => Tpert (ψ n) (vn (ψ n))) atTop (𝓝 (T v)) := by
      have h1 : Tendsto (fun n => T (vn (ψ n))) atTop (𝓝 (T v)) :=
        (T.continuous.tendsto v).comp hv_tend
      have h2 : Tendsto (fun n => (ε (ψ n) * φ (vn (ψ n))) • u) atTop (𝓝 0) := by
        have hmul : Tendsto (fun n => ε (ψ n) * φ (vn (ψ n))) atTop (𝓝 (0 * φ v)) :=
          hε_tend.mul ((φ.continuous.tendsto v).comp hv_tend)
        simpa using hmul.smul (tendsto_const_nhds (x := u))
      have hsum := h1.add h2
      simpa [hTpert_apply] using hsum
    have hR : Tendsto (fun n => rn (ψ n) • vn (ψ n)) atTop (𝓝 (r • v)) :=
      hr_tend.smul hv_tend
    have hEq : (fun n => Tpert (ψ n) (vn (ψ n))) = (fun n => rn (ψ n) • vn (ψ n)) :=
      funext fun n => hTvn (ψ n)
    rw [hEq] at hL
    exact tendsto_nhds_unique hL hR
  have hTf : dualOp T f = r • f := by
    have hdual_pert : ∀ n (g : StrongDual ℝ E),
        dualOp (Tpert n) g = dualOp T g + (ε n * g u) • φ := by
      intro n g
      ext x
      change g (Tpert n x) = g (T x) + (ε n * g u) * φ x
      rw [hTpert_apply, map_add, map_smul, smul_eq_mul]
      ring
    have hL : Tendsto (fun n => dualOp (Tpert (ψ n)) (fn (ψ n))) atTop (𝓝 (dualOp T f)) := by
      have h1 : Tendsto (fun n => dualOp T (fn (ψ n))) atTop (𝓝 (dualOp T f)) :=
        ((dualOp T).continuous.tendsto f).comp hf_tend
      have h2 : Tendsto (fun n => (ε (ψ n) * fn (ψ n) u) • φ) atTop (𝓝 0) := by
        have hev : Tendsto (fun n => fn (ψ n) u) atTop (𝓝 (f u)) :=
          ((ContinuousLinearMap.apply ℝ ℝ u).continuous.tendsto f).comp hf_tend
        have hmul : Tendsto (fun n => ε (ψ n) * fn (ψ n) u) atTop (𝓝 (0 * f u)) :=
          hε_tend.mul hev
        simpa using hmul.smul (tendsto_const_nhds (x := φ))
      have hsum := h1.add h2
      simpa [hdual_pert] using hsum
    have hR : Tendsto (fun n => rn (ψ n) • fn (ψ n)) atTop (𝓝 (r • f)) :=
      hr_tend.smul hf_tend
    have hEq : (fun n => dualOp (Tpert (ψ n)) (fn (ψ n))) = (fun n => rn (ψ n) • fn (ψ n)) :=
      funext fun n => hTfn (ψ n)
    rw [hEq] at hL
    exact tendsto_nhds_unique hL hR
  have hv0 : v ≠ 0 := by
    intro h0
    have : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hvS.2
    rw [h0, norm_zero] at this; norm_num at this
  have hf0 : f ≠ 0 := by
    intro h0
    have : ‖f‖ = 1 := by simpa [Metric.mem_sphere] using hfS.2
    rw [h0, norm_zero] at this; norm_num at this
  have hTvn_le : ∀ n, K.le (T (vn n)) (rn n • vn n) := by
    intro n
    rw [ProperSolidCone.le, ← hTvn n, hTpert_apply]
    have heq : T (vn n) + (ε n * φ (vn n)) • u - T (vn n) = (ε n * φ (vn n)) • u := by abel
    rw [heq]
    exact K.smul_mem (mul_nonneg (hε_pos n).le (hφ_dual _ (hvnS n).1)) (interior_subset hu)
  refine ⟨r, v, f, hr_Icc.1, hvS.1, hv0, hTv, hfS.1, hf0, hTf, ?_, ?_⟩
  · intro μ w hw0 hTw
    have hle_n : ∀ n, |μ| ≤ rn (ψ n) := fun n =>
      real_eigenvalue_abs_le_of_le_smul K hT (hvn_int (ψ n)) (hrn_pos (ψ n)).le
        (hTvn_le (ψ n)) hw0 hTw
    exact ge_of_tendsto hr_tend (Eventually.of_forall hle_n)
  · intro a b x y hxy hx hy
    have hle_n : ∀ n, Real.sqrt (a ^ 2 + b ^ 2) ≤ rn (ψ n) := fun n =>
      complex_eigenvalue_norm_le_of_le_smul K hT (hvn_int (ψ n)) (hrn_pos (ψ n)).le
        (hTvn_le (ψ n)) hxy hx hy
    exact ge_of_tendsto hr_tend (Eventually.of_forall hle_n)

/-- Primal Weak Krein–Rutman Theorem (existence of a cone eigenvector at the spectral radius). -/
theorem weak_krein_rutman_primal (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsConePreserving K T) :
    ∃ (r : ℝ) (v : E), 0 ≤ r ∧ v ∈ K ∧ v ≠ 0 ∧ T v = r • v ∧
      (∀ (μ : ℝ) (w : E), w ≠ 0 → T w = μ • w → |μ| ≤ r) ∧
      (∀ (a b : ℝ) (x y : E), (x ≠ 0 ∨ y ≠ 0) →
        T x = a • x - b • y → T y = b • x + a • y → Real.sqrt (a ^ 2 + b ^ 2) ≤ r) := by
  obtain ⟨r, v, _, hr, hv, hv0, hTv, _, _, _, hreal, hcomp⟩ := weak_krein_rutman K hT
  exact ⟨r, v, hr, hv, hv0, hTv, hreal, hcomp⟩

/-- Dual Weak Krein–Rutman Theorem (existence of a dual-cone eigenvector at the spectral radius). -/
theorem weak_krein_rutman_dual (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsConePreserving K T) :
    ∃ (r : ℝ) (f : StrongDual ℝ E), 0 ≤ r ∧ f ∈ dualCone K ∧ f ≠ 0 ∧ dualOp T f = r • f ∧
      (∀ (μ : ℝ) (w : E), w ≠ 0 → T w = μ • w → |μ| ≤ r) := by
  obtain ⟨r, _, f, hr, _, _, _, hf, hf0, hTf, hreal, _⟩ := weak_krein_rutman K hT
  exact ⟨r, f, hr, hf, hf0, hTf, hreal⟩

/-- Upper Collatz–Wielandt infimum characterization of the spectral radius for any
cone-preserving operator `T`. -/
theorem weak_krein_rutman_spectral_radius_inf (K : ProperSolidCone E) {T : E →L[ℝ] E}
    (hT : IsConePreserving K T) {r : ℝ} {v : E} (hr : 0 ≤ r) (hv0 : v ≠ 0) (hTv : T v = r • v)
    (hdom : ∀ (μ : ℝ) (w : E), w ≠ 0 → T w = μ • w → |μ| ≤ r) :
    r = sInf (cwUpperSet K T) := by
  rcases K.solid with ⟨u, hu⟩
  obtain ⟨φ, hφ_dual, hφ_strict⟩ := krein_exists_strictly_positive_functional K
  -- First show `r` is a lower bound of `cwUpperSet K T`.
  have hlb : ∀ t ∈ cwUpperSet K T, r ≤ t := by
    rintro t ⟨ht, x, hx_int, hTx⟩
    have := real_eigenvalue_abs_le_of_le_smul K hT hx_int ht hTx hv0 hTv
    rwa [abs_of_nonneg hr] at this
  -- Next show `cwUpperSet K T` contains points arbitrarily close to `r` via perturbations.
  have hne : (cwUpperSet K T).Nonempty := by
    obtain ⟨t, ht, hle⟩ := exists_le_smul_of_mem_interior K hu (T u)
    exact ⟨t, ht.le, u, hu, hle⟩
  apply le_antisymm
  · exact le_csInf hne hlb
  · by_contra hgt
    push Not at hgt
    -- Construct a perturbed strongly positive operator `T_ε` with spectral radius `r_ε → r_0 ≤ r`.
    let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp only [ε]; positivity
    let Tpert : ℕ → (E →L[ℝ] E) := fun n => T + (ε n • φ).smulRight u
    have hTpert_apply : ∀ n x, Tpert n x = T x + (ε n * φ x) • u := by
      intro n x
      simp [Tpert, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    have hTpert_strong : ∀ n, IsStronglyPositive K (Tpert n) := by
      intro n x hx hx0
      rw [hTpert_apply]
      exact add_interior_mem_interior K (hT x hx)
        (smul_mem_interior K (mul_pos (hε_pos n) (hφ_strict x hx hx0)) hu)
    have hstep : ∀ n : ℕ, ∃ (rn : ℝ) (vn : E),
        0 < rn ∧ rn ≤ ‖T‖ + ‖φ‖ * ‖u‖ ∧ vn ∈ coneSphere K ∧ vn ∈ interior (K : Set E) ∧
        Tpert n vn = rn • vn := by
      intro n
      obtain ⟨rn, v₀, hrn, hv₀_int, hTv₀, _⟩ := strong_krein_rutman_exists K (hTpert_strong n)
      have hv₀_norm : 0 < ‖v₀‖ := norm_pos_iff.mpr (K.ne_zero_of_mem_interior hv₀_int)
      set vn : E := ‖v₀‖⁻¹ • v₀
      have hvn_int : vn ∈ interior (K : Set E) :=
        smul_mem_interior K (inv_pos.mpr hv₀_norm) hv₀_int
      have hvn_norm : ‖vn‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_norm.le), inv_mul_cancel₀ hv₀_norm.ne']
      have hTvn : Tpert n vn = rn • vn := by
        dsimp only [vn]; rw [map_smul, hTv₀, smul_comm]
      have hε_le1 : ε n ≤ 1 := by dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
      have hrn_ub : rn ≤ ‖T‖ + ‖φ‖ * ‖u‖ := by
        have h1 : rn = ‖Tpert n vn‖ := by
          rw [hTvn, norm_smul, Real.norm_of_nonneg hrn.le, hvn_norm, mul_one]
        rw [h1, hTpert_apply]
        calc ‖T vn + (ε n * φ vn) • u‖
            ≤ ‖T vn‖ + ‖(ε n * φ vn) • u‖ := norm_add_le _ _
          _ ≤ ‖T‖ * ‖vn‖ + |ε n * φ vn| * ‖u‖ := by
              gcongr
              · exact T.le_opNorm vn
              · rw [norm_smul, Real.norm_eq_abs]
          _ = ‖T‖ + ε n * |φ vn| * ‖u‖ := by
              rw [hvn_norm, mul_one, abs_mul, abs_of_pos (hε_pos n)]
          _ ≤ ‖T‖ + 1 * (‖φ‖ * ‖vn‖) * ‖u‖ := by
              gcongr
              · simpa [Real.norm_eq_abs] using φ.le_opNorm vn
          _ = ‖T‖ + ‖φ‖ * ‖u‖ := by rw [hvn_norm, mul_one, one_mul]
      exact ⟨rn, vn, hrn, hrn_ub, ⟨interior_subset hvn_int, by simpa [Metric.mem_sphere] using hvn_norm⟩,
        hvn_int, hTvn⟩
    choose rn vn hrn_pos hrn_ub hvnS hvn_int hTvn using hstep
    -- Each `rn n` belongs to `cwUpperSet K T`.
    have hrn_mem : ∀ n, rn n ∈ cwUpperSet K T := by
      intro n
      refine ⟨(hrn_pos n).le, vn n, hvn_int n, ?_⟩
      rw [ProperSolidCone.le, ← hTvn n, hTpert_apply]
      have heq : T (vn n) + (ε n * φ (vn n)) • u - T (vn n) = (ε n * φ (vn n)) • u := by abel
      rw [heq]
      exact K.smul_mem (mul_nonneg (hε_pos n).le (hφ_dual _ (hvnS n).1)) (interior_subset hu)
    -- Pass to a convergent subsequence `(rn (ψ n), vn (ψ n)) → (r₀, v₀)` with `T v₀ = r₀ • v₀`, `v₀ ≠ 0`.
    set M : ℝ := ‖T‖ + ‖φ‖ * ‖u‖
    obtain ⟨⟨r₀, v₀⟩, ⟨_, hv₀S⟩, ψ, hψ_mono, htend⟩ :=
      (isCompact_Icc.prod (isCompact_coneSphere K)).tendsto_subseq
        (x := fun n => (rn n, vn n))
        (fun n => ⟨⟨(hrn_pos n).le, hrn_ub n⟩, hvnS n⟩)
    have hr₀_tend : Tendsto (fun n => rn (ψ n)) atTop (𝓝 r₀) :=
      continuous_fst.continuousAt.tendsto.comp htend
    have hv₀_tend : Tendsto (fun n => vn (ψ n)) atTop (𝓝 v₀) :=
      continuous_snd.continuousAt.tendsto.comp htend
    have hε_tend : Tendsto (fun n => ε (ψ n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (ψ n : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      simpa [ε, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
    have hTv₀ : T v₀ = r₀ • v₀ := by
      have hL : Tendsto (fun n => Tpert (ψ n) (vn (ψ n))) atTop (𝓝 (T v₀)) := by
        have h1 : Tendsto (fun n => T (vn (ψ n))) atTop (𝓝 (T v₀)) :=
          (T.continuous.tendsto v₀).comp hv₀_tend
        have h2 : Tendsto (fun n => (ε (ψ n) * φ (vn (ψ n))) • u) atTop (𝓝 0) := by
          have hmul : Tendsto (fun n => ε (ψ n) * φ (vn (ψ n))) atTop (𝓝 (0 * φ v₀)) :=
            hε_tend.mul ((φ.continuous.tendsto v₀).comp hv₀_tend)
          simpa using hmul.smul (tendsto_const_nhds (x := u))
        simpa [hTpert_apply] using h1.add h2
      have hR : Tendsto (fun n => rn (ψ n) • vn (ψ n)) atTop (𝓝 (r₀ • v₀)) :=
        hr₀_tend.smul hv₀_tend
      have hEq : (fun n => Tpert (ψ n) (vn (ψ n))) = (fun n => rn (ψ n) • vn (ψ n)) :=
        funext fun n => hTvn (ψ n)
      rw [hEq] at hL
      exact tendsto_nhds_unique hL hR
    have hv₀0 : v₀ ≠ 0 := by
      intro h0
      have : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere] using hv₀S.2
      rw [h0, norm_zero] at this; norm_num at this
    have hr₀_le_r : r₀ ≤ r := (le_abs_self r₀).trans (hdom r₀ v₀ hv₀0 hTv₀)
    have hinf_le_r₀ : sInf (cwUpperSet K T) ≤ r₀ :=
      ge_of_tendsto hr₀_tend (Eventually.of_forall fun n => csInf_le ⟨r, hlb⟩ (hrn_mem (ψ n)))
    linarith

end WeakKreinRutman

/-! ### Section 5: Perron–Frobenius Specialization (`ℝ^n` with the Positive Orthant `ℝ_+^n`) -/

section PerronFrobenius

/-- The non-negative orthant `ℝ_+^n = {x : Fin n → ℝ | ∀ i, 0 ≤ x i}` as a
`ProperSolidCone (Fin n → ℝ)`. -/
def nonnegOrthant (n : ℕ) : ProperSolidCone (Fin n → ℝ) where
  carrier := {x : Fin n → ℝ | ∀ i, 0 ≤ x i}
  add_mem' hx hy i := add_nonneg (hx i) (hy i)
  smul_mem' ht hx i := mul_nonneg ht (hx i)
  isClosed' := by
    have heq : {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  pointed' := fun {x} hx hnx => by
    ext i
    have h1 : 0 ≤ x i := hx i
    have h2 : 0 ≤ -x i := hnx i
    change x i = 0
    linarith
  solid' := by
    refine ⟨fun _ => (1 : ℝ), ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1, zero_lt_one, fun y hy i => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hcoord : |y i - 1| < 1 := by
      have hdiff : (y - (fun _ : Fin n => (1 : ℝ))) i = y i - 1 := rfl
      calc |y i - 1| = ‖(y - (fun _ : Fin n => (1 : ℝ))) i‖ := by rw [hdiff, Real.norm_eq_abs]
        _ ≤ ‖y - (fun _ : Fin n => (1 : ℝ))‖ := norm_le_pi_norm _ i
        _ < 1 := hy
    linarith [(abs_lt.mp hcoord).1]

/-- The interior of the non-negative orthant consists precisely of entrywise strictly positive
vectors. -/
theorem mem_interior_nonnegOrthant_iff {n : ℕ} (x : Fin n → ℝ) :
    x ∈ interior (nonnegOrthant n : Set (Fin n → ℝ)) ↔ ∀ i : Fin n, 0 < x i := by
  constructor
  · intro hx i
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨ε, hε, hball⟩
    let y : Fin n → ℝ := Function.update x i (x i - ε / 2)
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hle : ‖y - x‖ ≤ ε / 2 := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [y, Pi.sub_apply, Function.update_self, sub_sub_cancel_left,
            norm_neg, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2), le_refl]
        · simp [y, hj, le_of_lt (half_pos hε)]
      linarith
    have h0 : 0 ≤ y i := hball hy_ball i
    simp only [y, Function.update_self] at h0
    linarith
  · intro hx
    by_cases hn : n = 0
    · subst hn
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      exact ⟨1, zero_lt_one, fun _ _ i => Fin.elim0 i⟩
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      set δ : ℝ := Finset.univ.inf' Finset.univ_nonempty x
      have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hx i
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨δ, hδ, fun y hy i => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hcoord : |y i - x i| < δ := by
        calc |y i - x i| = ‖(y - x) i‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖y - x‖ := norm_le_pi_norm _ i
          _ < δ := hy
      have hδ_le : δ ≤ x i := Finset.inf'_le x (Finset.mem_univ i)
      linarith [(abs_lt.mp hcoord).1]

/-- View an `n × n` real matrix `A` as a continuous linear operator on `Fin n → ℝ`. -/
noncomputable def matrixToCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (Matrix.mulVecLin A).toContinuousLinearMap

@[simp]
theorem matrixToCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    matrixToCLM A x = A.mulVec x := rfl

private lemma matrixToCLM_isConePreserving {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : IsConePreserving (nonnegOrthant n) (matrixToCLM A) := by
  intro x hx i
  change 0 ≤ ∑ j : Fin n, A i j * x j
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hx j)

private lemma matrixToCLM_isStronglyPositive {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) : IsStronglyPositive (nonnegOrthant n) (matrixToCLM A) := by
  intro x hx hx0
  rw [mem_interior_nonnegOrthant_iff]
  have hex : ∃ j₀ : Fin n, 0 < x j₀ := by
    by_contra h
    push Not at h
    apply hx0
    ext j
    exact le_antisymm (h j) (hx j)
  rcases hex with ⟨j₀, hj₀⟩
  intro i
  change 0 < ∑ j : Fin n, A i j * x j
  calc (0 : ℝ) < A i j₀ * x j₀ := mul_pos (hA i j₀) hj₀
    _ ≤ ∑ j : Fin n, A i j * x j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hA i j).le (hx j)) (Finset.mem_univ j₀)

/-- Extract the coordinate representation `w i = f (Pi.single i 1)` of a dual eigenvector of
`matrixToCLM A` as a left eigenvector `Aᵀ.mulVec w = r • w`. -/
private lemma dual_eigenvector_to_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : StrongDual ℝ (Fin n → ℝ)) (r : ℝ) (hf : dualOp (matrixToCLM A) f = r • f) :
    Aᵀ.mulVec (fun i => f (Pi.single i 1)) = r • (fun i => f (Pi.single i 1)) := by
  ext j
  have h1 := congrArg (fun g : StrongDual ℝ (Fin n → ℝ) => g (Pi.single j 1)) hf
  change f (A.mulVec (Pi.single j 1)) = r * f (Pi.single j 1) at h1
  have hcol : A.mulVec (Pi.single j 1) = ∑ i : Fin n, A i j • Pi.single i (1 : ℝ) := by
    ext k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol, map_sum] at h1
  simp only [map_smul, smul_eq_mul] at h1
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul] using h1

/-- **Perron's Theorem (1907), deduced directly from Strong Krein–Rutman:**
every entrywise strictly positive `n × n` real matrix (`n > 0`) possesses a simple positive
dominant eigenvalue `r > 0` with entrywise strictly positive right and left eigenvectors,
unique up to positive scaling, strictly dominating all other real and complex eigenvalues, and
satisfying the Collatz–Wielandt minimax formula. -/
theorem perron_positive_matrix {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) :
    ∃ (r : ℝ) (v w : Fin n → ℝ),
      0 < r ∧
      (∀ i, 0 < v i) ∧ A.mulVec v = r • v ∧
      (∀ i, 0 < w i) ∧ Aᵀ.mulVec w = r • w ∧
      (∀ (μ : ℝ) (x : Fin n → ℝ), (∀ i, 0 ≤ x i) → x ≠ 0 → A.mulVec x = μ • x →
        μ = r ∧ ∃ c : ℝ, 0 < c ∧ x = c • v) ∧
      (∀ x : Fin n → ℝ, A.mulVec x = r • x → ∃ c : ℝ, x = c • v) ∧
      (∀ (μ : ℝ) (x : Fin n → ℝ), x ≠ 0 → A.mulVec x = μ • x → μ ≠ r → |μ| < r) ∧
      (∀ (a b : ℝ) (x y : Fin n → ℝ), b ≠ 0 → (x ≠ 0 ∨ y ≠ 0) →
        A.mulVec x = a • x - b • y → A.mulVec y = b • x + a • y →
        Real.sqrt (a ^ 2 + b ^ 2) < r) ∧
      r = sSup {t : ℝ | 0 ≤ t ∧ ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧
        ∀ i, t * x i ≤ A.mulVec x i} ∧
      r = sInf {t : ℝ | 0 ≤ t ∧ ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧
        ∀ i, A.mulVec x i ≤ t * x i} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Fin n → ℝ) := inferInstance
  have hT := matrixToCLM_isStronglyPositive hA
  obtain ⟨r, v, hr, hv_int, hTv, _⟩ := strong_krein_rutman_exists (nonnegOrthant n) hT
  obtain ⟨f, _, hf_strict, hTf, _⟩ := strong_krein_rutman_dual (nonnegOrthant n) hT hr hv_int hTv
  obtain ⟨hsup, hinf⟩ := collatz_wielandt_cone_minimax (nonnegOrthant n) hT hr hv_int hTv
  let w : Fin n → ℝ := fun i => f (Pi.single i 1)
  have hw_pos : ∀ i, 0 < w i := by
    intro i
    refine hf_strict (Pi.single i 1) ?_ ?_
    · intro j; by_cases hj : j = i <;> simp [hj]
    · intro h0
      have := congrFun h0 i
      simp at this
  have hAw : Aᵀ.mulVec w = r • w := dual_eigenvector_to_transpose A f r hTf
  have hset_lo : cwLowerSet (nonnegOrthant n) (matrixToCLM A) =
      {t : ℝ | 0 ≤ t ∧ ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧
        ∀ i, t * x i ≤ A.mulVec x i} := by
    ext t
    simp only [cwLowerSet, mem_ofPred_eq, ProperSolidCone.le, matrixToCLM_apply]
    constructor
    · rintro ⟨ht, x, hx, hx0, hle⟩
      exact ⟨ht, x, hx, hx0, fun i => sub_nonneg.mp (hle i)⟩
    · rintro ⟨ht, x, hx, hx0, hle⟩
      exact ⟨ht, x, hx, hx0, fun i => sub_nonneg.mpr (hle i)⟩
  have hset_hi : cwUpperSet (nonnegOrthant n) (matrixToCLM A) =
      {t : ℝ | 0 ≤ t ∧ ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧
        ∀ i, A.mulVec x i ≤ t * x i} := by
    ext t
    simp only [cwUpperSet, mem_ofPred_eq, mem_interior_nonnegOrthant_iff, ProperSolidCone.le,
      matrixToCLM_apply]
    constructor
    · rintro ⟨ht, x, hx, hle⟩
      exact ⟨ht, x, hx, fun i => sub_nonneg.mp (hle i)⟩
    · rintro ⟨ht, x, hx, hle⟩
      exact ⟨ht, x, hx, fun i => sub_nonneg.mpr (hle i)⟩
  refine ⟨r, v, w, hr, (mem_interior_nonnegOrthant_iff v).mp hv_int, hTv, hw_pos, hAw,
    ?_, ?_, ?_, ?_, hset_lo ▸ hsup, hset_hi ▸ hinf⟩
  · intro μ x hx hx0 hAx
    exact strong_krein_rutman_unique_positive_eigenvector (nonnegOrthant n) hT hr hv_int hTv
      hx hx0 hAx
  · intro x hAx
    exact strong_krein_rutman_eigenspace_simple (nonnegOrthant n) hT hr hv_int hTv hAx
  · intro μ x hx0 hAx hμr
    exact strong_krein_rutman_real_eigenvalue_strict (nonnegOrthant n) hT hr hv_int hTv
      hx0 hAx hμr
  · intro a b x y hb hxy hAx hAy
    exact strong_krein_rutman_complex_spectral_gap (nonnegOrthant n) hT hr hv_int hTv
      hb hxy hAx hAy

/-- **Frobenius's Non-Negative Matrix Spectral Radius Theorem, deduced directly from Weak
Krein–Rutman:**
every entrywise non-negative `n × n` real matrix (`n > 0`) possesses a non-negative spectral-radius
eigenvalue `r ≥ 0` with nonzero non-negative right and left eigenvectors, dominating all real and
complex eigenvalues of `A`. -/
theorem frobenius_nonneg_matrix {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    ∃ (r : ℝ) (v w : Fin n → ℝ),
      0 ≤ r ∧
      (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ A.mulVec v = r • v ∧
      (∀ i, 0 ≤ w i) ∧ w ≠ 0 ∧ Aᵀ.mulVec w = r • w ∧
      (∀ (μ : ℝ) (x : Fin n → ℝ), x ≠ 0 → A.mulVec x = μ • x → |μ| ≤ r) ∧
      (∀ (a b : ℝ) (x y : Fin n → ℝ), (x ≠ 0 ∨ y ≠ 0) →
        A.mulVec x = a • x - b • y → A.mulVec y = b • x + a • y →
        Real.sqrt (a ^ 2 + b ^ 2) ≤ r) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Fin n → ℝ) := inferInstance
  have hT := matrixToCLM_isConePreserving hA
  obtain ⟨r, v, f, hr, hv, hv0, hTv, hf, hf0, hTf, hreal, hcomp⟩ :=
    weak_krein_rutman (nonnegOrthant n) hT
  let w : Fin n → ℝ := fun i => f (Pi.single i 1)
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i =>
    hf (Pi.single i 1) (fun j => by by_cases hj : j = i <;> simp [hj])
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hf0
    ext x
    have hx_sum : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hx_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
    change ∑ i : Fin n, x i * f (Pi.single i 1) = 0
    exact Finset.sum_eq_zero fun i _ => by
      have : w i = 0 := congrFun hw0 i
      simp [w] at this
      simp [this]
  have hAw : Aᵀ.mulVec w = r • w := dual_eigenvector_to_transpose A f r hTf
  exact ⟨r, v, w, hr, hv, hv0, hTv, hw_nonneg, hw_ne, hAw, hreal, hcomp⟩

end PerronFrobenius

end SovietLean.KreinRutman1948
