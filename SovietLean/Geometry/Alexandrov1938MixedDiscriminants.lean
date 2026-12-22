module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Topology.Connected.Basic

/-!
# A. D. Alexandrov (1938), *Mixed Discriminants and Mixed Volumes*

Entry: `entries/geometry/1938-alexandrov-mixed-discriminants/`.

Original Russian paper: A. D. Alexandrov,
*"К теории смешанных объёмов выпуклых тел. IV. Смешанные дискриминанты и смешанные объёмы"*
("On the theory of mixed volumes of convex bodies. IV. Mixed discriminants and mixed volumes"),
*Matematicheskii Sbornik* (N.S.) **3(45)** (1938), no. 2, 227–251.

In this landmark 1938 paper, Alexandrov proved the **Mixed Discriminant Inequality**, the
algebraic heart of the Alexandrov–Fenchel inequality in convex geometry, and developed the
signature-continuity method for Lorentzian bilinear forms that became the foundation for
modern Lorentzian polynomials and the resolution of van der Waerden's permanent conjecture.

## Main results formalized

1. **Alexandrov's Lorentzian Signature Lemma (§1):**
   * `IsLorentzian`, `IsStrictlyLorentzian`: symmetric bilinear forms with at most one (resp.
     exact) positive direction and negative (semi)definiteness on its orthogonal complement.
   * `alexandrov_lorentzian_ineq`: Reversed Cauchy–Schwarz inequality `B x x * B y y ≤ B x y ^ 2`
     whenever `B` is Lorentzian and `0 ≤ B y y`.
   * `alexandrov_lorentzian_eq_iff`: for strictly Lorentzian `B` and `0 < B y y`, equality holds
     if and only if `x` and `y` are linearly dependent (`∃ t : ℝ, x = t • y`).
   * `isLorentzian_of_eigenvalues`, `isStrictlyLorentzian_of_eigenvalues`: Lorentzian signature
     from matrix eigenvalues (1 positive eigenvalue, all others `≤ 0` or `< 0`).
   * `isStrictlyLorentzian_homotopy`: homotopy invariance of strict Lorentzian signature along
     any continuous path of symmetric nondegenerate bilinear forms on `[0, 1]`.
2. **Mixed Discriminants `D(A₁, …, Aₙ)` (§§1–2):**
   * `mixedDisc`: permutation-averaged column-determinant definition of `D(A₁, …, Aₙ)`.
   * `mixedDisc_const`, `mixedDisc_comp_perm`, `mixedDisc_update_add`, `mixedDisc_update_smul`,
     `mixedDisc_transpose`, `mixedDisc_mul_left`, `mixedDisc_mul_right`, `mixedDisc_conj`.
   * `det_sum_eq_sum_mixedDisc`, `det_smul_add_smul`: multinomial and two-matrix binomial
     expansions of `det(∑ t_k A_k)` and `det(t A + s B)`.
   * `mixedDisc_snoc_diagonal`, `mixedDisc_snoc_one`, `mixedDisc_snoc_single`: Laplace-type
     expansion along a diagonal last matrix in terms of `(n - 1) × (n - 1)` principal minors.
   * `mixedDisc_pos_of_posDef`, `mixedDisc_nonneg_of_posSemidef`: strict positivity for
     positive-definite matrices and nonnegativity for positive-semidefinite matrices.
   * `mixedDisc_diagonal_eq_permanent`: specialization to diagonal matrices recovers the matrix
     permanent `M.permanent / n!`.
3. **Alexandrov's Mixed Discriminant Inequality (1938, Theorem I):**
   * `mixedDisc_tuple2_ones`: exact trace identity
     `D(X, Y, I, …, I) = ((tr X)(tr Y) - tr(XY)) / (n(n - 1))`.
   * `mixedDiscBilin_isStrictlyLorentzian`: Alexandrov's inductive theorem that for any
     positive-definite `C₁, …, C_{n-2}`, the mixed discriminant bilinear form
     `(X, Y) ↦ D(X, Y, C₁, …, C_{n-2})` on real symmetric `n × n` matrices is strictly Lorentzian.
   * `alexandrov_mixed_discriminant_ineq`: `D(A, A, C) * D(B, B, C) ≤ D(A, B, C)²` for any
     symmetric `A`, positive-definite `B`, and positive-definite `C₁, …, C_{n-2}`.
   * `alexandrov_mixed_discriminant_eq_iff`: equality holds if and only if `A = t • B`.
   * `alexandrov_mixed_discriminant_ineq_posSemidef`: extension to positive-semidefinite matrices.
4. **Corollaries:**
   * `mixedDisc_log_concave`: log-concavity of the mixed discriminant sequence
     `d_k = D(A^k, B^{n-k})`.
   * `minkowski_det_ineq`, `minkowski_det_ineq_posSemidef`: Minkowski's determinant
     (Brunn–Minkowski for ellipsoids) inequality
     `(det A)^(1/n) + (det B)^(1/n) ≤ (det (A + B))^(1/n)`.
   * `mixedDisc_mono`, `mixedDisc_strictMono`: monotonicity in the Loewner partial order.
-/

@[expose] public section

namespace SovietLean.Alexandrov1938

open scoped Matrix BigOperators Matrix.Norms.Elementwise
open Matrix Filter Topology

/-! ### Section 1: Alexandrov's Lorentzian Signature Lemma (§1) -/

section Lorentzian

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A real bilinear form `B` is **Lorentzian** (signature with at most one positive square)
if it is symmetric and admits a vector `e` with `B e e > 0` such that `B` is negative
semidefinite on the `B`-orthogonal complement `e^⊥ = {v | B e v = 0}`. -/
def IsLorentzian (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  (∀ x y, B x y = B y x) ∧ ∃ e : V, 0 < B e e ∧ ∀ v : V, B e v = 0 → B v v ≤ 0

/-- A real bilinear form `B` is **strictly Lorentzian** (exact Lorentzian signature `(1, d - 1)`)
if it is symmetric and admits a vector `e` with `B e e > 0` such that `B` is strictly negative
definite on `e^⊥ \ {0}`. -/
def IsStrictlyLorentzian (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  (∀ x y, B x y = B y x) ∧ ∃ e : V, 0 < B e e ∧ ∀ v : V, v ≠ 0 → B e v = 0 → B v v < 0

lemma IsStrictlyLorentzian.isLorentzian {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB : IsStrictlyLorentzian B) : IsLorentzian B := by
  rcases hB with ⟨hSymm, e, he, hneg⟩
  refine ⟨hSymm, e, he, fun v hv => ?_⟩
  by_cases h0 : v = 0
  · subst h0; simp
  · exact le_of_lt (hneg v h0 hv)

/-- **Alexandrov's Reversed Cauchy–Schwarz Inequality (1938, §1):**
If a symmetric bilinear form `B` has Lorentzian signature (at most one positive square), then for
every `x, y` with `0 ≤ B y y`, we have `B x x * B y y ≤ (B x y) ^ 2`. -/
theorem alexandrov_lorentzian_ineq {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB : IsLorentzian B) {x y : V} (hy : 0 ≤ B y y) :
    B x x * B y y ≤ B x y ^ 2 := by
  rcases eq_or_lt_of_le hy with hy0 | hypos
  · rw [← hy0, mul_zero]; exact sq_nonneg _
  · rcases hB with ⟨hSymm, e, _, hneg⟩
    have hey : B e y ≠ 0 := by
      intro h0
      linarith [hneg y h0]
    let c : ℝ := B x y / B y y
    let w : V := x - c • y
    have hwy : B w y = 0 := by
      simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, c]
      field_simp [ne_of_gt hypos]
      ring
    have hyw : B y w = 0 := by rw [hSymm, hwy]
    have hww : B w w = B x x - B x y ^ 2 / B y y := by
      simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, c]
      rw [hSymm y x]
      field_simp [ne_of_gt hypos]
      ring
    let v : V := B e w • y - B e y • w
    have hev : B e v = 0 := by
      simp only [v, map_sub, map_smul, smul_eq_mul]
      ring
    have hvv_le : B v v ≤ 0 := hneg v hev
    have hvv_eq : B v v = B e w ^ 2 * B y y + B e y ^ 2 * B w w := by
      simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hwy, hyw]
      ring
    have hww_le : B w w ≤ 0 := by
      have h1 : B e y ^ 2 * B w w ≤ 0 := by
        have : 0 ≤ B e w ^ 2 * B y y := mul_nonneg (sq_nonneg _) (le_of_lt hypos)
        linarith
      have h2 : 0 < B e y ^ 2 := sq_pos_of_ne_zero hey
      nlinarith
    have hmul : B y y * B w w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hypos) hww_le
    rw [hww] at hmul
    have hmul' : B y y * (B x x - B x y ^ 2 / B y y) = B x x * B y y - B x y ^ 2 := by
      field_simp [ne_of_gt hypos]
    linarith

/-- **Equality Case of Alexandrov's Reversed Cauchy–Schwarz Inequality (1938, §1):**
If `B` is strictly Lorentzian and `0 < B y y`, then `B x y ^ 2 = B x x * B y y` holds if and
only if `x` and `y` are linearly dependent (`∃ t : ℝ, x = t • y`). -/
theorem alexandrov_lorentzian_eq_iff {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB : IsStrictlyLorentzian B) {x y : V} (hy : 0 < B y y) :
    B x y ^ 2 = B x x * B y y ↔ ∃ t : ℝ, x = t • y := by
  constructor
  · intro heq
    rcases hB with ⟨hSymm, e, _, hneg⟩
    have hey : B e y ≠ 0 := by
      intro h0
      have hy0 : y ≠ 0 := by
        intro hyz; subst hyz; simp at hy
      linarith [hneg y hy0 h0]
    let c : ℝ := B x y / B y y
    let w : V := x - c • y
    have hwy : B w y = 0 := by
      simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, c]
      field_simp [ne_of_gt hy]
      ring
    have hyw : B y w = 0 := by rw [hSymm, hwy]
    have hww : B w w = 0 := by
      have : B w w = B x x - B x y ^ 2 / B y y := by
        simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, c]
        rw [hSymm y x]
        field_simp [ne_of_gt hy]
        ring
      rw [this, heq]
      field_simp [ne_of_gt hy]
      ring
    let v : V := B e w • y - B e y • w
    have hev : B e v = 0 := by
      simp only [v, map_sub, map_smul, smul_eq_mul]
      ring
    have hvv_eq : B v v = B e w ^ 2 * B y y := by
      simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hwy, hyw, hww]
      ring
    have hv0 : v = 0 := by
      by_contra hne
      have hlt : B v v < 0 := hneg v hne hev
      have hnn : 0 ≤ B e w ^ 2 * B y y := mul_nonneg (sq_nonneg _) (le_of_lt hy)
      linarith
    have hbw0 : B e w = 0 := by
      have : B v y = 0 := by rw [hv0]; simp
      simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hwy, mul_zero, sub_zero] at this
      exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hy)
    have hw0 : w = 0 := by
      have : B e y • w = 0 := by
        have hv0' : B e w • y - B e y • w = 0 := hv0
        rw [hbw0, zero_smul, zero_sub, neg_eq_zero] at hv0'
        exact hv0'
      exact (smul_eq_zero.mp this).resolve_left hey
    refine ⟨c, ?_⟩
    exact sub_eq_zero.mp hw0
  · rintro ⟨t, rfl⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

/-- Bilinear form on `Fin m → ℝ` induced by an `m × m` real matrix `M`:
`B_M(x, y) = x ⬝ᵥ M *ᵥ y`. -/
def matrixBilin {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ :=
  Matrix.toBilin' M

lemma matrixBilin_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m → ℝ) :
    matrixBilin M x y = dotProduct x (M *ᵥ y) := by
  simp [matrixBilin, Matrix.toBilin'_apply']

lemma real_isHermitian_transpose {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM

lemma matrixBilin_symm {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (x y : Fin m → ℝ) : matrixBilin M x y = matrixBilin M y x := by
  rw [matrixBilin_apply, matrixBilin_apply, dotProduct_mulVec, dotProduct_comm,
    ← Matrix.mulVec_transpose, real_isHermitian_transpose hM]

/-- **Lorentzian Signature from Matrix Eigenvalues:**
A real symmetric matrix `M` with one strictly positive eigenvalue and all other eigenvalues `≤ 0`
induces a Lorentzian bilinear form on `ℝᵐ`. -/
theorem isLorentzian_of_eigenvalues {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (i₀ : Fin m) (hpos : 0 < hM.eigenvalues i₀)
    (hnonpos : ∀ i : Fin m, i ≠ i₀ → hM.eigenvalues i ≤ 0) :
    IsLorentzian (matrixBilin M) := by
  refine ⟨matrixBilin_symm hM, ⇑(hM.eigenvectorBasis i₀), ?_, ?_⟩
  · rw [matrixBilin_apply, hM.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
    have hnorm : dotProduct ⇑(hM.eigenvectorBasis i₀) ⇑(hM.eigenvectorBasis i₀) = 1 := by
      have h1 := hM.eigenvectorBasis.orthonormal.1 i₀
      rw [EuclideanSpace.norm_eq] at h1
      have h2 : ∑ j, (hM.eigenvectorBasis i₀ j) ^ 2 = 1 := by
        have hsq := congrArg (· ^ 2) h1
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      simpa [dotProduct, sq] using h2
    rw [hnorm, mul_one]
    exact hpos
  · intro v hv
    let vE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
    have hv_sum : v = ∑ i, (inner ℝ (hM.eigenvectorBasis i) vE) • ⇑(hM.eigenvectorBasis i) := by
      have hrep := hM.eigenvectorBasis.sum_repr' vE
      have hval := congrArg WithLp.ofLp hrep
      simpa [vE] using hval.symm
    have h_inner_dot : ∀ i, inner ℝ (hM.eigenvectorBasis i) vE =
        dotProduct ⇑(hM.eigenvectorBasis i) v := by
      intro i
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [vE, dotProduct_comm]
    have h_c0 : dotProduct ⇑(hM.eigenvectorBasis i₀) v = 0 := by
      rw [matrixBilin_apply, dotProduct_mulVec, ← Matrix.mulVec_transpose,
        real_isHermitian_transpose hM, hM.mulVec_eigenvectorBasis,
        smul_dotProduct, smul_eq_mul] at hv
      exact (mul_eq_zero.mp hv).resolve_left (ne_of_gt hpos)
    have hMv : M *ᵥ v = ∑ i, (hM.eigenvalues i * dotProduct ⇑(hM.eigenvectorBasis i) v) •
        ⇑(hM.eigenvectorBasis i) := by
      conv_lhs => rw [hv_sum]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis, h_inner_dot, smul_smul, mul_comm]
    have hquad : matrixBilin M v v =
        ∑ i, hM.eigenvalues i * (dotProduct ⇑(hM.eigenvectorBasis i) v) ^ 2 := by
      rw [matrixBilin_apply, hMv, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      ring
    rw [hquad]
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : i = i₀
    · subst hi; simp [h_c0]
    · exact mul_nonpos_of_nonpos_of_nonneg (hnonpos i hi) (sq_nonneg _)

/-- **Strict Lorentzian Signature from Matrix Eigenvalues:**
A real symmetric matrix `M` with one strictly positive eigenvalue and all other eigenvalues `< 0`
induces a strictly Lorentzian bilinear form on `ℝᵐ`. -/
theorem isStrictlyLorentzian_of_eigenvalues {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (i₀ : Fin m) (hpos : 0 < hM.eigenvalues i₀)
    (hneg : ∀ i : Fin m, i ≠ i₀ → hM.eigenvalues i < 0) :
    IsStrictlyLorentzian (matrixBilin M) := by
  refine ⟨matrixBilin_symm hM, ⇑(hM.eigenvectorBasis i₀), ?_, ?_⟩
  · rw [matrixBilin_apply, hM.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
    have hnorm : dotProduct ⇑(hM.eigenvectorBasis i₀) ⇑(hM.eigenvectorBasis i₀) = 1 := by
      have h1 := hM.eigenvectorBasis.orthonormal.1 i₀
      rw [EuclideanSpace.norm_eq] at h1
      have h2 : ∑ j, (hM.eigenvectorBasis i₀ j) ^ 2 = 1 := by
        have hsq := congrArg (· ^ 2) h1
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      simpa [dotProduct, sq] using h2
    rw [hnorm, mul_one]
    exact hpos
  · intro v hv_ne hv
    let vE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
    have hv_sum : v = ∑ i, (inner ℝ (hM.eigenvectorBasis i) vE) • ⇑(hM.eigenvectorBasis i) := by
      have hrep := hM.eigenvectorBasis.sum_repr' vE
      have hval := congrArg WithLp.ofLp hrep
      simpa [vE] using hval.symm
    have h_inner_dot : ∀ i, inner ℝ (hM.eigenvectorBasis i) vE =
        dotProduct ⇑(hM.eigenvectorBasis i) v := by
      intro i
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [vE, dotProduct_comm]
    have h_c0 : dotProduct ⇑(hM.eigenvectorBasis i₀) v = 0 := by
      rw [matrixBilin_apply, dotProduct_mulVec, ← Matrix.mulVec_transpose,
        real_isHermitian_transpose hM, hM.mulVec_eigenvectorBasis,
        smul_dotProduct, smul_eq_mul] at hv
      exact (mul_eq_zero.mp hv).resolve_left (ne_of_gt hpos)
    have hMv : M *ᵥ v = ∑ i, (hM.eigenvalues i * dotProduct ⇑(hM.eigenvectorBasis i) v) •
        ⇑(hM.eigenvectorBasis i) := by
      conv_lhs => rw [hv_sum]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis, h_inner_dot, smul_smul, mul_comm]
    have hquad : matrixBilin M v v =
        ∑ i, hM.eigenvalues i * (dotProduct ⇑(hM.eigenvectorBasis i) v) ^ 2 := by
      rw [matrixBilin_apply, hMv, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      ring
    rw [hquad]
    have hex : ∃ j : Fin m, j ≠ i₀ ∧ dotProduct ⇑(hM.eigenvectorBasis j) v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv_ne
      rw [hv_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [h_inner_dot]
      by_cases hi : i = i₀
      · subst hi; simp [h_c0]
      · simp [hall i hi]
    rcases hex with ⟨j, hj_ne, hj_dot⟩
    have hle : ∀ i ∈ Finset.univ,
        hM.eigenvalues i * (dotProduct ⇑(hM.eigenvectorBasis i) v) ^ 2 ≤ 0 := by
      intro i _
      by_cases hi : i = i₀
      · subst hi; simp [h_c0]
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hneg i hi)) (sq_nonneg _)
    have hlt : hM.eigenvalues j * (dotProduct ⇑(hM.eigenvectorBasis j) v) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (hneg j hj_ne) (sq_pos_of_ne_zero hj_dot)
    have hsum_lt : ∑ i ∈ Finset.univ,
        hM.eigenvalues i * (dotProduct ⇑(hM.eigenvectorBasis i) v) ^ 2 <
        ∑ _i ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) :=
      Finset.sum_lt_sum hle ⟨j, Finset.mem_univ j, hlt⟩
    simpa using hsum_lt

/-! #### Homotopy invariance of strict Lorentzian signature on `[0, 1]` -/

/-- If a symmetric nondegenerate bilinear form `B` is negative semidefinite on `e^⊥` (with `e ≠ 0`),
then any isotropic vector `v ∈ e^⊥` (`B v v = 0`) is a scalar multiple of `e`. -/
private lemma isotropic_in_perp_eq_smul {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hSymm : ∀ x y, B x y = B y x)
    (hNondeg : ∀ x, (∀ y, B x y = 0) → x = 0)
    {e : V} (he_ne : e ≠ 0) (hperp : ∀ u, B e u = 0 → B u u ≤ 0)
    {v : V} (hev : B e v = 0) (hvv : B v v = 0) :
    ∃ c : ℝ, v = c • e := by
  have hv_perp : ∀ u, B e u = 0 → B v u = 0 := by
    intro u heu
    by_contra hvu
    let r : ℝ := (1 - B u u) / (2 * B v u)
    have h1 : B e (u + r • v) = 0 := by simp [heu, hev]
    have h2 : B (u + r • v) (u + r • v) ≤ 0 := hperp _ h1
    have h3 : B (u + r • v) (u + r • v) = B u u + 2 * r * B v u := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvv]
      rw [hSymm u v]
      ring
    have h4 : B u u + 2 * r * B v u = 1 := by
      dsimp only [r]
      field_simp [hvu]
      ring
    linarith
  have hex_y : ∃ y : V, B e y ≠ 0 := by
    by_contra h
    push Not at h
    exact he_ne (hNondeg e h)
  rcases hex_y with ⟨y, hey⟩
  refine ⟨B v y / B e y, ?_⟩
  apply sub_eq_zero.mp
  apply hNondeg
  intro x
  let u : V := x - (B e x / B e y) • y
  have heu : B e u = 0 := by
    simp only [u, map_sub, map_smul, smul_eq_mul]
    field_simp [hey]
    ring
  have hvu : B v u = 0 := hv_perp u heu
  simp only [u, map_sub, map_smul, smul_eq_mul] at hvu
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  field_simp [hey] at hvu ⊢
  linarith

/-- Any symmetric nondegenerate bilinear form `B` admitting a nonzero vector `e` with `B e e ≥ 0`
and `B ≤ 0` on `e^⊥` is strictly Lorentzian. -/
private lemma isStrictlyLorentzian_of_weak_nondegenerate {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hSymm : ∀ x y, B x y = B y x)
    (hNondeg : ∀ x, (∀ y, B x y = 0) → x = 0)
    {e : V} (he_ne : e ≠ 0) (hee : 0 ≤ B e e) (hperp : ∀ u, B e u = 0 → B u u ≤ 0) :
    IsStrictlyLorentzian B := by
  rcases lt_or_eq_of_le hee with hpos | hzero
  · refine ⟨hSymm, e, hpos, fun v hv_ne hev => ?_⟩
    rcases lt_or_eq_of_le (hperp v hev) with hlt | heq
    · exact hlt
    · exfalso
      rcases isotropic_in_perp_eq_smul hSymm hNondeg he_ne hperp hev heq with ⟨c, rfl⟩
      simp only [map_smul, smul_eq_mul] at hev
      have hc : c = 0 := (mul_eq_zero.mp hev).resolve_right (ne_of_gt hpos)
      exact hv_ne (by simp [hc])
  · have hex_y : ∃ y : V, B e y ≠ 0 := by
      by_contra h; push Not at h; exact he_ne (hNondeg e h)
    rcases hex_y with ⟨y, hey⟩
    let y₁ : V := (B e y)⁻¹ • y
    have hey₁ : B e y₁ = 1 := by
      simp only [y₁, map_smul, smul_eq_mul]
      exact inv_mul_cancel₀ hey
    let y₀ : V := y₁ - (B y₁ y₁ / 2) • e
    have hey₀ : B e y₀ = 1 := by
      simp only [y₀, map_sub, map_smul, smul_eq_mul, hey₁, ← hzero]
      ring
    have hy₀e : B y₀ e = 1 := by rw [hSymm, hey₀]
    have hy₀y₀ : B y₀ y₀ = 0 := by
      simp only [y₀, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        ← hzero, hey₁]
      rw [hSymm y₁ e, hey₁]
      ring
    let e' : V := e + y₀
    have he'e' : B e' e' = 2 := by
      simp only [e', map_add, LinearMap.add_apply, ← hzero, hey₀, hy₀e, hy₀y₀]
      ring
    refine ⟨hSymm, e', by linarith, fun w hw_ne he'w => ?_⟩
    let α : ℝ := B e w
    let β : ℝ := B y₀ w
    have hαβ : α + β = 0 := by
      simpa only [e', α, β, map_add, LinearMap.add_apply] using he'w
    let u₀ : V := w - α • y₀ - β • e
    have heu₀ : B e u₀ = 0 := by
      simp only [u₀, α, β, map_sub, map_smul, smul_eq_mul, hey₀, ← hzero]
      ring
    have hy₀u₀ : B y₀ u₀ = 0 := by
      simp only [u₀, α, β, map_sub, map_smul, smul_eq_mul, hy₀y₀, hy₀e]
      ring
    have hu₀e : B u₀ e = 0 := by rw [hSymm, heu₀]
    have hu₀y₀ : B u₀ y₀ = 0 := by rw [hSymm, hy₀u₀]
    have hw_eq : w = u₀ + α • y₀ + β • e := by simp only [u₀]; abel
    have hww : B w w = B u₀ u₀ - 2 * α ^ 2 := by
      conv_lhs => rw [hw_eq]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        heu₀, hy₀u₀, hu₀e, hu₀y₀, hy₀y₀, ← hzero, hey₀, hy₀e]
      have hβ : β = -α := by linarith
      rw [hβ]
      ring
    have hu₀_le : B u₀ u₀ ≤ 0 := hperp u₀ heu₀
    have hww_le : B w w ≤ 0 := by nlinarith [sq_nonneg α]
    rcases lt_or_eq_of_le hww_le with hlt | heq
    · exact hlt
    · exfalso
      have hα0 : α = 0 := by nlinarith [sq_nonneg α]
      have hβ0 : β = 0 := by linarith
      have hu₀0 : B u₀ u₀ = 0 := by rw [hα0] at hww; linarith
      rcases isotropic_in_perp_eq_smul hSymm hNondeg he_ne hperp heu₀ hu₀0 with ⟨c, hc⟩
      have hc0 : c = 0 := by
        have := hy₀u₀
        rw [hc, map_smul, smul_eq_mul, hy₀e, mul_one] at this
        exact this
      have hu₀_zero : u₀ = 0 := by rw [hc, hc0, zero_smul]
      exact hw_ne (by rw [hw_eq, hu₀_zero, hα0, hβ0]; simp)

/-- **Homotopy Invariance of Strict Lorentzian Signature (Alexandrov 1938, §1):**
If `t ↦ B t` is a continuous path of symmetric nondegenerate bilinear forms on a finite-dimensional
real normed space `W` for `t ∈ [0, 1]`, and `B 0` is strictly Lorentzian, then `B t` is strictly
Lorentzian for every `t ∈ [0, 1]`. -/
theorem isStrictlyLorentzian_homotopy
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (B : ℝ → W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hCont : Continuous (fun p : ℝ × W × W => B p.1 p.2.1 p.2.2))
    (hSymm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y, B t x y = B t y x)
    (hNondeg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (∀ y, B t x y = 0) → x = 0)
    (h0 : IsStrictlyLorentzian (B 0)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, IsStrictlyLorentzian (B t) := by
  let S : Set (Set.Icc (0 : ℝ) 1) := { t | IsStrictlyLorentzian (B t.1) }
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    rcases ht₀ with ⟨_, e, hee, hneg⟩
    by_contra hno
    push Not at hno
    have hex : ∀ k : ℕ, ∃ t : Set.Icc (0 : ℝ) 1,
        dist t t₀ < 1 / ((k : ℝ) + 1) ∧ ¬ IsStrictlyLorentzian (B t.1) := fun k => by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rcases Set.not_subset.mp (hno (1 / ((k : ℝ) + 1)) hpos) with ⟨t, ht_ball, ht_not⟩
      exact ⟨t, Metric.mem_ball.mp ht_ball, ht_not⟩
    choose tseq ht_dist ht_not using hex
    have ht_tendsto : Tendsto (fun k => (tseq k).1) atTop (nhds t₀.1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun k hk => ?_⟩
      have hd : dist (tseq k).1 t₀.1 < 1 / ((k : ℝ) + 1) := ht_dist k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hN_lt : 1 / ε < (k : ℝ) + 1 := by
        have hk' : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have h2 : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hk_pos]
        have := (div_lt_iff₀ hε).mp hN_lt
        linarith
      exact lt_trans hd h2
    have hee_tendsto : Tendsto (fun k => B (tseq k).1 e e) atTop (nhds (B t₀.1 e e)) :=
      hCont.tendsto (t₀.1, e, e) |>.comp (ht_tendsto.prodMk_nhds tendsto_const_nhds)
    have hev_pos : ∀ᶠ k in atTop, 0 < B (tseq k).1 e e :=
      hee_tendsto.eventually (lt_mem_nhds hee)
    rw [Filter.eventually_atTop] at hev_pos
    rcases hev_pos with ⟨N₀, hN₀⟩
    have hex_u : ∀ k : ℕ, ∃ u : W, u ∈ Metric.sphere (0 : W) 1 ∧
        B (tseq (k + N₀)).1 e u = 0 ∧ 0 ≤ B (tseq (k + N₀)).1 u u := by
      intro k
      have hnot := ht_not (k + N₀)
      have hpos := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      have hsy := hSymm (tseq (k + N₀)).1 (tseq (k + N₀)).2
      have hfail : ¬ (∀ v : W, v ≠ 0 → B (tseq (k + N₀)).1 e v = 0 →
          B (tseq (k + N₀)).1 v v < 0) :=
        fun h => hnot ⟨hsy, e, hpos, h⟩
      push Not at hfail
      rcases hfail with ⟨v, hv_ne, hev, hvv⟩
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
      · simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hnv)]
      · simp [map_smul, hev]
      · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt hnv))
          (mul_nonneg (inv_nonneg.mpr (le_of_lt hnv)) hvv)
    choose useq hu_sph hu_perp hu_nn using hex_u
    have hcomp : IsCompact (Metric.sphere (0 : W) 1) := isCompact_sphere 0 1
    rcases hcomp.tendsto_subseq hu_sph with ⟨u, hu_mem, φ, hφ_mono, hu_tendsto⟩
    have ht_sub : Tendsto (fun k => (tseq (φ k + N₀)).1) atTop (nhds t₀.1) :=
      ht_tendsto.comp ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop)
    have hlim_perp : B t₀.1 e u = 0 := by
      have h1 : Tendsto (fun k => B (tseq (φ k + N₀)).1 e (useq (φ k))) atTop
          (nhds (B t₀.1 e u)) :=
        hCont.tendsto (t₀.1, e, u) |>.comp
          (ht_sub.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hu_tendsto))
      have h2 : (fun k => B (tseq (φ k + N₀)).1 e (useq (φ k))) = fun _ => 0 :=
        funext fun k => hu_perp (φ k)
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hlim_nn : 0 ≤ B t₀.1 u u := by
      have h1 : Tendsto (fun k => B (tseq (φ k + N₀)).1 (useq (φ k)) (useq (φ k))) atTop
          (nhds (B t₀.1 u u)) :=
        hCont.tendsto (t₀.1, u, u) |>.comp
          (ht_sub.prodMk_nhds (hu_tendsto.prodMk_nhds hu_tendsto))
      exact ge_of_tendsto h1 (Eventually.of_forall fun k => hu_nn (φ k))
    have hu_ne : u ≠ 0 := by
      intro h0; simp [h0] at hu_mem
    linarith [hneg u hu_ne hlim_perp]
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro tseq t₀ ht_mem ht_tendsto
    have ht_val : Tendsto (fun k => (tseq k).1) atTop (nhds t₀.1) :=
      continuous_subtype_val.tendsto t₀ |>.comp ht_tendsto
    have hex_u : ∀ k : ℕ, ∃ u : W, u ∈ Metric.sphere (0 : W) 1 ∧
        0 < B (tseq k).1 u u ∧ ∀ v : W, B (tseq k).1 u v = 0 → B (tseq k).1 v v ≤ 0 := by
      intro k
      rcases (ht_mem k).isLorentzian with ⟨_, e, hee, hperp⟩
      have he_ne : e ≠ 0 := by intro h0; subst h0; simp at hee
      have hne : 0 < ‖e‖ := norm_pos_iff.mpr he_ne
      refine ⟨‖e‖⁻¹ • e, ?_, ?_, ?_⟩
      · simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hne)]
      · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact mul_pos (inv_pos.mpr hne) (mul_pos (inv_pos.mpr hne) hee)
      · intro v hv
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hv
        exact hperp v ((mul_eq_zero.mp hv).resolve_left (ne_of_gt (inv_pos.mpr hne)))
    choose useq hu_sph hu_pos hu_perp using hex_u
    have hcomp : IsCompact (Metric.sphere (0 : W) 1) := isCompact_sphere 0 1
    rcases hcomp.tendsto_subseq hu_sph with ⟨e, he_mem, φ, hφ_mono, he_tendsto⟩
    have ht_sub : Tendsto (fun k => (tseq (φ k)).1) atTop (nhds t₀.1) :=
      ht_val.comp hφ_mono.tendsto_atTop
    have he_ne : e ≠ 0 := by
      intro h0; simp [h0] at he_mem
    have hee_nn : 0 ≤ B t₀.1 e e := by
      have h1 : Tendsto (fun k => B (tseq (φ k)).1 (useq (φ k)) (useq (φ k))) atTop
          (nhds (B t₀.1 e e)) :=
        hCont.tendsto (t₀.1, e, e) |>.comp
          (ht_sub.prodMk_nhds (he_tendsto.prodMk_nhds he_tendsto))
      exact ge_of_tendsto h1 (Eventually.of_forall fun k => le_of_lt (hu_pos (φ k)))
    have hex_y : ∃ y : W, B t₀.1 e y ≠ 0 := by
      by_contra h; push Not at h; exact he_ne (hNondeg t₀.1 t₀.2 e h)
    rcases hex_y with ⟨y, hey⟩
    have hperp : ∀ v : W, B t₀.1 e v = 0 → B t₀.1 v v ≤ 0 := by
      intro v hev
      let c : ℕ → ℝ := fun k =>
        B (tseq (φ k)).1 (useq (φ k)) v / B (tseq (φ k)).1 (useq (φ k)) y
      let vseq : ℕ → W := fun k => v - c k • y
      have hnum : Tendsto (fun k => B (tseq (φ k)).1 (useq (φ k)) v) atTop (nhds 0) := by
        have h1 : Tendsto (fun k => B (tseq (φ k)).1 (useq (φ k)) v) atTop
            (nhds (B t₀.1 e v)) :=
          hCont.tendsto (t₀.1, e, v) |>.comp
            (ht_sub.prodMk_nhds (he_tendsto.prodMk_nhds tendsto_const_nhds))
        rwa [hev] at h1
      have hden : Tendsto (fun k => B (tseq (φ k)).1 (useq (φ k)) y) atTop
          (nhds (B t₀.1 e y)) :=
        hCont.tendsto (t₀.1, e, y) |>.comp
          (ht_sub.prodMk_nhds (he_tendsto.prodMk_nhds tendsto_const_nhds))
      have hc_tendsto : Tendsto c atTop (nhds 0) := by
        have h := hnum.div hden hey
        rw [zero_div] at h
        exact h
      have hv_tendsto : Tendsto vseq atTop (nhds v) := by
        simpa [vseq] using
          (tendsto_const_nhds (x := v)).sub (hc_tendsto.smul (tendsto_const_nhds (x := y)))
      have hquad : Tendsto (fun k => B (tseq (φ k)).1 (vseq k) (vseq k)) atTop
          (nhds (B t₀.1 v v)) :=
        hCont.tendsto (t₀.1, v, v) |>.comp
          (ht_sub.prodMk_nhds (hv_tendsto.prodMk_nhds hv_tendsto))
      have hev_ne : ∀ᶠ k in atTop, B (tseq (φ k)).1 (useq (φ k)) y ≠ 0 :=
        hden.eventually_ne hey
      have hev_le : ∀ᶠ k in atTop, B (tseq (φ k)).1 (vseq k) (vseq k) ≤ 0 := by
        refine hev_ne.mono fun k hne => ?_
        apply hu_perp (φ k)
        simp only [vseq, c, map_sub, map_smul, smul_eq_mul]
        field_simp [hne]
        ring
      exact le_of_tendsto hquad hev_le
    exact isStrictlyLorentzian_of_weak_nondegenerate (hSymm t₀.1 t₀.2) (hNondeg t₀.1 t₀.2)
      he_ne hee_nn hperp
  have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1))
  have hS_univ : S = Set.univ :=
    hclopen.eq_univ ⟨⟨0, le_rfl, zero_le_one⟩, h0⟩
  intro t ht
  have : (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1) ∈ S := by rw [hS_univ]; trivial
  exact this

end Lorentzian

/-! ### Section 2: Mixed Discriminants `D(A₁, …, Aₙ)` and Fundamental Properties (§§1–2) -/

/-- The **mixed discriminant** `D(A₁, …, Aₙ)` of an `n`-tuple of `n × n` real matrices
(Alexandrov 1938, §1): the normalized average over all permutations `σ ∈ Sₙ` of the determinant
of the matrix whose `j`-th column is the `j`-th column of `A (σ j)`. -/
noncomputable def mixedDisc {n : ℕ} (A : Fin n → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / (n.factorial : ℝ)) *
    ∑ σ : Equiv.Perm (Fin n), (Matrix.of (fun i j => A (σ j) i j)).det

/-- Specialization to a constant tuple: `D(A, …, A) = det A`. -/
theorem mixedDisc_const {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    mixedDisc (fun _ => A) = A.det := by
  unfold mixedDisc
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (n.factorial : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hof : Matrix.of (fun i j => A i j) = A := rfl
  simp only [hof, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  field_simp [hfact]

/-- Symmetry of the mixed discriminant under arbitrary permutation of its arguments. -/
theorem mixedDisc_comp_perm {n : ℕ} (A : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (τ : Equiv.Perm (Fin n)) :
    mixedDisc (A ∘ τ) = mixedDisc A := by
  unfold mixedDisc
  congr 1
  simpa [Function.comp_apply, Equiv.Perm.mul_apply] using
    (Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ : Equiv.Perm (Fin n) => (Matrix.of (fun i j => A (σ j) i j)).det))

/-- Additivity of the mixed discriminant in each slot. -/
theorem mixedDisc_update_add {n : ℕ} (A : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    mixedDisc (Function.update A k (X + Y)) =
      mixedDisc (Function.update A k X) + mixedDisc (Function.update A k Y) := by
  unfold mixedDisc
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  let j₀ : Fin n := σ.symm k
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => A (σ j) i j)
  have hmat : ∀ Z : Matrix (Fin n) (Fin n) ℝ,
      Matrix.of (fun i j => Function.update A k Z (σ j) i j) =
      M.updateCol j₀ (fun i => Z i j₀) := by
    intro Z
    ext i j
    by_cases hj : j = j₀
    · subst hj
      simp [j₀, Matrix.updateCol_self]
    · have hne : σ j ≠ k := by
        intro h
        apply hj
        calc j = σ.symm (σ j) := (Equiv.symm_apply_apply σ j).symm
          _ = j₀ := by rw [h]
      simp [M, Matrix.updateCol_ne hj, Function.update_of_ne hne]
  rw [hmat (X + Y), hmat X, hmat Y]
  exact Matrix.det_updateCol_add M j₀ (fun i => X i j₀) (fun i => Y i j₀)

/-- Scalar homogeneity of the mixed discriminant in each slot. -/
theorem mixedDisc_update_smul {n : ℕ} (A : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    mixedDisc (Function.update A k (c • X)) = c * mixedDisc (Function.update A k X) := by
  unfold mixedDisc
  have hsum : ∑ σ : Equiv.Perm (Fin n),
      (Matrix.of (fun i j => Function.update A k (c • X) (σ j) i j)).det =
      c * ∑ σ : Equiv.Perm (Fin n),
        (Matrix.of (fun i j => Function.update A k X (σ j) i j)).det := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    let j₀ : Fin n := σ.symm k
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => A (σ j) i j)
    have hmat : ∀ Z : Matrix (Fin n) (Fin n) ℝ,
        Matrix.of (fun i j => Function.update A k Z (σ j) i j) =
        M.updateCol j₀ (fun i => Z i j₀) := by
      intro Z
      ext i j
      by_cases hj : j = j₀
      · subst hj
        simp [j₀, Matrix.updateCol_self]
      · have hne : σ j ≠ k := by
          intro h
          apply hj
          calc j = σ.symm (σ j) := (Equiv.symm_apply_apply σ j).symm
            _ = j₀ := by rw [h]
        simp [M, Matrix.updateCol_ne hj, Function.update_of_ne hne]
    rw [hmat (c • X), hmat X]
    exact Matrix.det_updateCol_smul M j₀ c (fun i => X i j₀)
  rw [hsum]
  ring

lemma mixedDisc_update_zero {n : ℕ} (A : Fin n → Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    mixedDisc (Function.update A k 0) = 0 := by
  have := mixedDisc_update_smul A k 0 0
  simpa using this

lemma mixedDisc_update_sub {n : ℕ} (A : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    mixedDisc (Function.update A k (X - Y)) =
      mixedDisc (Function.update A k X) - mixedDisc (Function.update A k Y) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Y, mixedDisc_update_add, mixedDisc_update_smul]
  ring

/-- **General Multinomial Expansion of `det(∑ t_k A_k)` in Mixed Discriminants:**
For any finite family of matrices `A : ι → Matrix (Fin n) (Fin n) ℝ` and scalars `t : ι → ℝ`,
`det (∑ k, t k • A k) = ∑ f : Fin n → ι, (∏ j, t (f j)) * mixedDisc (fun j => A (f j))`. -/
theorem det_sum_eq_sum_mixedDisc {n : ℕ} {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (A : ι → Matrix (Fin n) (Fin n) ℝ) :
    (∑ k : ι, t k • A k).det =
      ∑ f : Fin n → ι, (∏ j : Fin n, t (f j)) * mixedDisc (fun j => A (f j)) := by
  have h_raw : ∀ σ : Equiv.Perm (Fin n),
      (∑ k : ι, t k • A k).det =
        ∑ f : Fin n → ι, (∏ j : Fin n, t (f j)) *
          (Matrix.of (fun i j => A (f (σ j)) i j)).det := by
    intro σ
    have h_base : (∑ k : ι, t k • A k).det =
        ∑ f : Fin n → ι, (∏ j : Fin n, t (f j)) *
          (Matrix.of (fun i j => A (f j) i j)).det := by
      rw [Matrix.det_apply]
      have h1 : ∀ π : Equiv.Perm (Fin n),
          ∏ j : Fin n, (∑ k : ι, t k • A k) (π j) j =
          ∑ f : Fin n → ι, (∏ j : Fin n, t (f j)) * ∏ j : Fin n, A (f j) (π j) j := by
        intro π
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← Finset.prod_mul_distrib]
      simp_rw [h1, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Matrix.det_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      dsimp only [Matrix.of_apply]
      rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
      ring
    rw [h_base]
    let e : (Fin n → ι) ≃ (Fin n → ι) := Equiv.arrowCongr σ (Equiv.refl ι)
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hprod : ∏ j : Fin n, t (e.symm f j) = ∏ j : Fin n, t (f j) := by
      change ∏ j : Fin n, t (f (σ j)) = ∏ j : Fin n, t (f j)
      exact Equiv.prod_comp σ (fun j => t (f j))
    rw [hprod]
    rfl
  have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (n.factorial : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have havg : (∑ k : ι, t k • A k).det =
      (1 / (n.factorial : ℝ)) *
        ∑ σ : Equiv.Perm (Fin n),
          ∑ f : Fin n → ι, (∏ j : Fin n, t (f j)) *
            (Matrix.of (fun i j => A (f (σ j)) i j)).det := by
    simp_rw [← h_raw]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp [hfact]
  rw [havg, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold mixedDisc
  rw [← Finset.mul_sum]
  ring

/-- The `n`-tuple consisting of `k` copies of `A` followed by `n - k` copies of `B`. -/
def pairTuple {n : ℕ} (k : Fin (n + 1)) (A B : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → Matrix (Fin n) (Fin n) ℝ :=
  fun j => if j.val < k.val then A else B

/-- The `k`-th mixed discriminant coefficient `D(A, …, A, B, …, B)` (`k` copies of `A`,
`n - k` copies of `B`). -/
noncomputable def mixedDiscCoeff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin (n + 1)) : ℝ :=
  mixedDisc (pairTuple k A B)

lemma mixedDiscCoeff_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    mixedDiscCoeff A B 0 = B.det := by
  unfold mixedDiscCoeff pairTuple
  simp [mixedDisc_const]

lemma mixedDiscCoeff_last {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    mixedDiscCoeff A B (Fin.last n) = A.det := by
  unfold mixedDiscCoeff pairTuple
  have : (fun j : Fin n => if j.val < (Fin.last n).val then A else B) = fun _ => A := by
    ext j; simp [j.isLt]
  rw [this, mixedDisc_const]

/-- **Two-Matrix Binomial Expansion in Mixed Discriminants (Alexandrov 1938, §1):**
`det (t • A + s • B) = ∑ k : Fin (n + 1), C(n, k) * t^k * s^(n - k) * D(A^k, B^{n-k})`. -/
theorem det_smul_add_smul {n : ℕ} (t s : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    (t • A + s • B).det =
      ∑ k : Fin (n + 1), (n.choose k.val : ℝ) * t ^ k.val * s ^ (n - k.val) *
        mixedDiscCoeff A B k := by
  have hsum : t • A + s • B = ∑ b : Bool, (if b then t else s) • (if b then A else B) := by
    simp
  rw [hsum, det_sum_eq_sum_mixedDisc]
  let cnt : (Fin n → Bool) → Fin (n + 1) := fun f =>
    ⟨(Finset.univ.filter (fun j => f j = true)).card,
      Nat.lt_succ_of_le (Finset.card_le_univ _ |>.trans (by simp))⟩
  have hfiber : ∀ k : Fin (n + 1), ∀ f : Fin n → Bool, cnt f = k →
      (∏ j : Fin n, (if f j then t else s)) * mixedDisc (fun j => if f j then A else B) =
      t ^ k.val * s ^ (n - k.val) * mixedDiscCoeff A B k := by
    intro k f hf
    let S : Finset (Fin n) := Finset.univ.filter (fun j => f j = true)
    have hScard : S.card = k.val := congrArg Fin.val hf
    have hprod : ∏ j : Fin n, (if f j then t else s) = t ^ k.val * s ^ (n - k.val) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => f j = true)]
      have h1 : ∏ j ∈ S, (if f j then t else s) = t ^ k.val := by
        calc ∏ j ∈ S, (if f j then t else s)
            = ∏ _j ∈ S, t := Finset.prod_congr rfl fun j hj => by
                simp [(Finset.mem_filter.mp hj).2]
          _ = t ^ S.card := Finset.prod_const t
          _ = t ^ k.val := by rw [hScard]
      have h2 : ∏ j ∈ Finset.univ.filter (fun j => ¬ f j = true), (if f j then t else s) =
          s ^ (n - k.val) := by
        have hcomp_card : (Finset.univ.filter (fun j => ¬ f j = true)).card = n - k.val := by
          have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
            (p := fun j => f j = true)
          simp only [Finset.card_univ, Fintype.card_fin] at hadd
          change S.card + (Finset.univ.filter (fun j => ¬ f j = true)).card = n at hadd
          rw [hScard] at hadd
          omega
        calc ∏ j ∈ Finset.univ.filter (fun j => ¬ f j = true), (if f j then t else s)
            = ∏ _j ∈ Finset.univ.filter (fun j => ¬ f j = true), s :=
                Finset.prod_congr rfl fun j hj => by
                  have hne : f j ≠ true := (Finset.mem_filter.mp hj).2
                  simp [hne]
          _ = s ^ (Finset.univ.filter (fun j => ¬ f j = true)).card := Finset.prod_const s
          _ = s ^ (n - k.val) := by rw [hcomp_card]
      exact congrArg₂ (· * ·) h1 h2
    have hdisc : mixedDisc (fun j => if f j then A else B) = mixedDiscCoeff A B k := by
      let T : Finset (Fin n) := Finset.univ.filter (fun j => j.val < k.val)
      have hTcard : T.card = k.val := by
        have hT : T = Finset.univ.map
            ⟨fun i : Fin k.val => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ k.isLt)⟩,
              fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩ := by
          ext j
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun h => ⟨⟨j.val, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
        rw [hT, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have heq_card : Fintype.card { j : Fin n // j ∈ T } = Fintype.card { j : Fin n // j ∈ S } := by
        simp [Fintype.card_coe, hTcard, hScard]
      have heq_compl : Fintype.card { j : Fin n // j ∉ T } = Fintype.card { j : Fin n // j ∉ S } := by
        have h1 : Fintype.card { j : Fin n // j ∉ T } = (Finset.univ \ T).card := by
          rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
        have h2 : Fintype.card { j : Fin n // j ∉ S } = (Finset.univ \ S).card := by
          rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
        rw [h1, h2, Finset.card_sdiff, Finset.card_sdiff]
        simp [hTcard, hScard]
      let e₁ : { j : Fin n // j ∈ T } ≃ { j : Fin n // j ∈ S } := Fintype.equivOfCardEq heq_card
      let e₂ : { j : Fin n // j ∉ T } ≃ { j : Fin n // j ∉ S } := Fintype.equivOfCardEq heq_compl
      let τ : Equiv.Perm (Fin n) :=
        (Equiv.sumCompl (· ∈ T)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S)))
      have hcomp : (fun j => if f j then A else B) ∘ τ = pairTuple k A B := by
        ext j
        simp only [Function.comp_apply, pairTuple]
        by_cases hj : j ∈ T
        · have hj' : j.val < k.val := (Finset.mem_filter.mp hj).2
          have hτ : τ j ∈ S := by
            simp only [τ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hj,
              Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
            exact (e₁ ⟨j, hj⟩).2
          have hfτ : f (τ j) = true := (Finset.mem_filter.mp hτ).2
          simp [hj', hfτ]
        · have hj' : ¬ j.val < k.val := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          have hτ : τ j ∉ S := by
            simp only [τ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hj,
              Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
            exact (e₂ ⟨j, hj⟩).2
          have hfτ : f (τ j) ≠ true := fun h => hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hj', hfτ]
      rw [← mixedDisc_comp_perm _ τ, hcomp]
      rfl
    rw [hprod, hdisc]
  rw [← Finset.sum_fiberwise_of_maps_to (g := cnt) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc ∑ f ∈ Finset.univ.filter (fun f => cnt f = k),
        (∏ j : Fin n, (if f j then t else s)) * mixedDisc (fun j => if f j then A else B)
      = ∑ _f ∈ Finset.univ.filter (fun f => cnt f = k),
          (t ^ k.val * s ^ (n - k.val) * mixedDiscCoeff A B k) :=
        Finset.sum_congr rfl fun f hf => hfiber k f (Finset.mem_filter.mp hf).2
    _ = ((Finset.univ.filter (fun f : Fin n → Bool => cnt f = k)).card : ℝ) *
          (t ^ k.val * s ^ (n - k.val) * mixedDiscCoeff A B k) := by
        simp [nsmul_eq_mul]
    _ = (n.choose k.val : ℝ) * t ^ k.val * s ^ (n - k.val) * mixedDiscCoeff A B k := by
        have hcard : (Finset.univ.filter (fun f : Fin n → Bool => cnt f = k)).card =
            n.choose k.val := by
          let e : { f : Fin n → Bool // cnt f = k } ≃
              { S : Finset (Fin n) // S.card = k.val } :=
            { toFun := fun f => ⟨Finset.univ.filter (fun j => f.1 j = true),
                congrArg Fin.val f.2⟩
              invFun := fun S => ⟨fun j => decide (j ∈ S.1), by
                apply Fin.ext
                simp [cnt, S.2]⟩
              left_inv := fun f => by ext j; simp
              right_inv := fun S => by ext j; simp }
          calc (Finset.univ.filter (fun f : Fin n → Bool => cnt f = k)).card
              = Fintype.card { f : Fin n → Bool // cnt f = k } := by
                  rw [Fintype.card_subtype]
            _ = Fintype.card { S : Finset (Fin n) // S.card = k.val } := Fintype.card_congr e
            _ = (Finset.powersetCard k.val (Finset.univ : Finset (Fin n))).card := by
                  rw [← Fintype.card_coe]
                  exact Fintype.card_congr (Equiv.subtypeEquivRight fun S => by
                    simp [Finset.mem_powersetCard])
            _ = n.choose k.val := by simp [Finset.card_powersetCard]
        rw [hcard]; ring

/-- Transpose invariance of the mixed discriminant: `D(A₁ᵀ, …, Aₙᵀ) = D(A₁, …, Aₙ)`. -/
theorem mixedDisc_transpose {n : ℕ} (A : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    mixedDisc (fun k => (A k)ᵀ) = mixedDisc A := by
  unfold mixedDisc
  congr 1
  simp_rw [Matrix.det_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) _).symm.trans ?_
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [Equiv.inv_apply, map_inv, Matrix.of_apply, Matrix.transpose_apply]
  have hreidx : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, A (σ i) i (π⁻¹ i) = ∏ j : Fin n, A (σ (π j)) (π j) j := by
    intro σ
    simpa [Equiv.symm_apply_apply] using
      (Equiv.prod_comp π (fun i => A (σ i) i (π⁻¹ i))).symm
  simp_rw [hreidx]
  have hsum := Equiv.sum_comp (Equiv.mulRight π)
    (fun σ : Equiv.Perm (Fin n) =>
      (Equiv.Perm.sign π) • ∏ j : Fin n, A (σ j) (π j) j)
  simpa [Equiv.Perm.mul_apply] using hsum

/-- Left multiplication covariance: `D(P A₁, …, P Aₙ) = (det P) * D(A₁, …, Aₙ)`. -/
theorem mixedDisc_mul_left {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    mixedDisc (fun k => P * A k) = P.det * mixedDisc A := by
  unfold mixedDisc
  have hsum : ∑ σ : Equiv.Perm (Fin n),
      (Matrix.of (fun i j => (P * A (σ j)) i j)).det =
      P.det * ∑ σ : Equiv.Perm (Fin n), (Matrix.of (fun i j => A (σ j) i j)).det := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hmat : Matrix.of (fun i j => (P * A (σ j)) i j) =
        P * Matrix.of (fun i j => A (σ j) i j) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [hmat, Matrix.det_mul]
  rw [hsum]
  ring

/-- Right multiplication covariance: `D(A₁ Q, …, Aₙ Q) = (det Q) * D(A₁, …, Aₙ)`. -/
theorem mixedDisc_mul_right {n : ℕ} (A : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    mixedDisc (fun k => A k * Q) = Q.det * mixedDisc A := by
  rw [← mixedDisc_transpose (fun k => A k * Q)]
  have h : (fun k => (A k * Q)ᵀ) = fun k => Qᵀ * (A k)ᵀ :=
    funext fun k => Matrix.transpose_mul (A k) Q
  rw [h, mixedDisc_mul_left, Matrix.det_transpose, mixedDisc_transpose]

/-- Congruence covariance: `D(Pᵀ A₁ P, …, Pᵀ Aₙ P) = (det P)² * D(A₁, …, Aₙ)`. -/
theorem mixedDisc_conj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    mixedDisc (fun k => Pᵀ * A k * P) = P.det ^ 2 * mixedDisc A := by
  rw [mixedDisc_mul_right, mixedDisc_mul_left, Matrix.det_transpose]
  ring

/-- Determinant of a matrix whose `i`-th column is `d` at row `i` and `0` elsewhere. -/
private lemma det_of_col_eq_single {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) (d : ℝ) (hcol : ∀ r, M r i = if r = i then d else 0) :
    M.det = d * (M.submatrix i.succAbove i.succAbove).det := by
  rw [Matrix.det_succ_column M i]
  rw [Finset.sum_eq_single i]
  · simp [hcol i, ← two_mul, pow_mul]
  · intro r _ hr
    simp [hcol r, hr]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Equivalence `Fin n ≃ { x : Fin (n + 1) // x ≠ i }` given by `i.succAbove`. -/
private def succAboveEquiv {n : ℕ} (i : Fin (n + 1)) :
    Fin n ≃ { x : Fin (n + 1) // x ≠ i } where
  toFun c := ⟨i.succAbove c, Fin.succAbove_ne i c⟩
  invFun x :=
    if h : x.1.val < i.val then
      ⟨x.1.val, lt_of_lt_of_le h (Nat.le_of_lt_succ i.isLt)⟩
    else
      ⟨x.1.val - 1, by
        have hlt := x.1.isLt
        have hne : x.1.val ≠ i.val := fun heq => x.2 (Fin.ext heq)
        omega⟩
  left_inv c := by
    apply Fin.ext
    by_cases h : c.castSucc < i
    · have hval : (i.succAbove c).val = c.val := by
        rw [Fin.succAbove_of_castSucc_lt i c h]; rfl
      have hlt : c.val < i.val := h
      simp [hval, hlt]
    · have hle : i ≤ c.castSucc := le_of_not_gt h
      have hval : (i.succAbove c).val = c.val + 1 := by
        rw [Fin.succAbove_of_le_castSucc i c hle]; rfl
      have hnot : ¬ c.val + 1 < i.val := by
        have : i.val ≤ c.val := hle
        omega
      simp [hval, hnot]
  right_inv x := by
    apply Subtype.ext
    apply Fin.ext
    by_cases h : x.1.val < i.val
    · simp only [h, ↓reduceDIte]
      have hlt : (⟨x.1.val, lt_of_lt_of_le h (Nat.le_of_lt_succ i.isLt)⟩ : Fin n).castSucc < i := h
      rw [Fin.succAbove_of_castSucc_lt i _ hlt]
      rfl
    · simp only [h, ↓reduceDIte]
      have hne : x.1.val ≠ i.val := fun heq => x.2 (Fin.ext heq)
      have hle : i ≤ (⟨x.1.val - 1, by have := x.1.isLt; omega⟩ : Fin n).castSucc := by
        change i.val ≤ x.1.val - 1; omega
      rw [Fin.succAbove_of_le_castSucc i _ hle]
      change x.1.val - 1 + 1 = x.1.val
      omega

/-- Bijection between permutations of `Fin (n + 1)` sending `i` to `Fin.last n` and `Perm (Fin n)`. -/
private def permFixLastEquiv {n : ℕ} (i : Fin (n + 1)) :
    { σ : Equiv.Perm (Fin (n + 1)) // σ i = Fin.last n } ≃ Equiv.Perm (Fin n) where
  toFun σ :=
    let f : { x : Fin (n + 1) // x ≠ i } ≃ { y : Fin (n + 1) // y ≠ Fin.last n } :=
      { toFun := fun x => ⟨σ.1 x.1, fun h => x.2 (σ.1.injective (h.trans σ.2.symm))⟩
        invFun := fun y => ⟨σ.1.symm y.1, fun h => y.2 (by
          have := congrArg σ.1 h; rw [Equiv.apply_symm_apply, σ.2] at this; exact this)⟩
        left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply σ.1 x.1)
        right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply σ.1 y.1) }
    (succAboveEquiv i).trans (f.trans (succAboveEquiv (Fin.last n)).symm)
  invFun τ :=
    let g : { x : Fin (n + 1) // x ≠ i } ≃ { y : Fin (n + 1) // y ≠ Fin.last n } :=
      (succAboveEquiv i).symm.trans (τ.trans (succAboveEquiv (Fin.last n)))
    ⟨{ toFun := fun x => if hx : x = i then Fin.last n else (g ⟨x, hx⟩).1
       invFun := fun y => if hy : y = Fin.last n then i else (g.symm ⟨y, hy⟩).1
       left_inv := fun x => by
         by_cases hx : x = i
         · simp [hx]
         · simp only [hx, ↓reduceDIte, (g ⟨x, hx⟩).2]
           exact congrArg Subtype.val (g.symm_apply_apply ⟨x, hx⟩)
       right_inv := fun y => by
         by_cases hy : y = Fin.last n
         · simp [hy]
         · simp only [hy, ↓reduceDIte, (g.symm ⟨y, hy⟩).2]
           exact congrArg Subtype.val (g.apply_symm_apply ⟨y, hy⟩) },
     by simp⟩
  left_inv σ := by
    apply Subtype.ext
    ext x
    by_cases hx : x = i
    · subst hx; simp [σ.2]
    · simp [hx, Equiv.trans_apply]
  right_inv τ := by
    ext c
    have hgoal : (succAboveEquiv (Fin.last n)).symm
        ⟨if h : (succAboveEquiv i c).1 = i then Fin.last n
          else (succAboveEquiv (Fin.last n) (τ ((succAboveEquiv i).symm ⟨(succAboveEquiv i c).1, h⟩))).1,
          by
            have hne : (succAboveEquiv i c).1 ≠ i := (succAboveEquiv i c).2
            simp only [hne, ↓reduceDIte]
            exact (succAboveEquiv (Fin.last n) _).2⟩ = τ c := by
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      have hne : (succAboveEquiv i c).1 ≠ i := (succAboveEquiv i c).2
      simp only [hne, ↓reduceDIte]
      have h1 : (⟨(succAboveEquiv i c).1, hne⟩ : { x : Fin (n + 1) // x ≠ i }) =
          succAboveEquiv i c := Subtype.eta _ _
      rw [h1, Equiv.symm_apply_apply]
    exact congrArg Fin.val hgoal

private lemma permFixLastEquiv_symm_succAbove {n : ℕ} (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (c : Fin n) :
    ((permFixLastEquiv i).symm τ).1 (i.succAbove c) = (τ c).castSucc := by
  have hne : i.succAbove c ≠ i := Fin.succAbove_ne i c
  have h1 : (succAboveEquiv i).symm ⟨i.succAbove c, hne⟩ = c :=
    (succAboveEquiv i).symm_apply_apply c
  have h2 : (succAboveEquiv (Fin.last n) (τ c)).1 = (τ c).castSucc := by
    change (Fin.last n).succAbove (τ c) = (τ c).castSucc
    exact congrFun Fin.succAbove_last (τ c)
  simp [permFixLastEquiv, hne, h1, h2]

/-- **Laplace-Type Diagonal Expansion of Mixed Discriminants (Alexandrov 1938, §2):**
When the last matrix is `Matrix.diagonal d`, the mixed discriminant expands as the normalized
sum over `i` of `d i` times the `(n × n)` mixed discriminant of the `i`-th principal minors. -/
theorem mixedDisc_snoc_diagonal {n : ℕ}
    (A : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (d : Fin (n + 1) → ℝ) :
    mixedDisc (Fin.snoc (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      A (Matrix.diagonal d)) =
      (1 / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1),
        d i * mixedDisc (fun k => (A k).submatrix i.succAbove i.succAbove) := by
  let S : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Fin.snoc (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) A (Matrix.diagonal d)
  change mixedDisc S = _
  unfold mixedDisc
  let g : Equiv.Perm (Fin (n + 1)) → Fin (n + 1) := fun σ => σ.symm (Fin.last n)
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hfiber : ∀ i : Fin (n + 1),
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => g σ = i),
        (Matrix.of (fun r c => S (σ c) r c)).det =
      d i * ∑ τ : Equiv.Perm (Fin n),
        (Matrix.of (fun r c => ((A (τ c)).submatrix i.succAbove i.succAbove) r c)).det := by
    intro i
    rw [Finset.mul_sum]
    have hsum_sub :
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => g σ = i),
          (Matrix.of (fun r c => S (σ c) r c)).det =
        ∑ σ : { σ : Equiv.Perm (Fin (n + 1)) // σ i = Fin.last n },
          (Matrix.of (fun r c => S (σ.1 c) r c)).det := by
      exact Finset.sum_subtype (Finset.univ.filter (fun σ => g σ = i))
        (p := fun σ => σ i = Fin.last n)
        (fun σ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
          exact (Equiv.symm_apply_eq σ).trans eq_comm)
        (fun σ => (Matrix.of (fun r c => S (σ c) r c)).det)
    rw [hsum_sub]
    rw [← Equiv.sum_comp (permFixLastEquiv i).symm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    let σ := (permFixLastEquiv i).symm τ
    have hcol : ∀ r, (Matrix.of (fun r c => S (σ.1 c) r c)) r i =
        if r = i then d i else 0 := by
      intro r
      by_cases hr : r = i <;> simp [S, σ.2, Matrix.diagonal, hr]
    rw [det_of_col_eq_single _ i (d i) hcol]
    congr 2
    ext r c
    have hσc : σ.1 (i.succAbove c) = (τ c).castSucc := permFixLastEquiv_symm_succAbove i τ c
    simp [S, hσc]
  simp_rw [hfiber]
  have hfact : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hne2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hfact, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [hne1, hne2]

/-- Specialization of `mixedDisc_snoc_diagonal` to the identity matrix `1`. -/
theorem mixedDisc_snoc_one {n : ℕ}
    (A : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    mixedDisc (Fin.snoc (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      A (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) =
      (1 / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1),
        mixedDisc (fun k => (A k).submatrix i.succAbove i.succAbove) := by
  have h1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = Matrix.diagonal (fun _ => 1) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal]
  rw [h1, mixedDisc_snoc_diagonal]
  simp

/-- Specialization of `mixedDisc_snoc_diagonal` to a rank-one coordinate projector `E_{ii}`. -/
theorem mixedDisc_snoc_single {n : ℕ}
    (A : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    mixedDisc (Fin.snoc (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      A (Matrix.diagonal (Pi.single i (1 : ℝ)))) =
      (1 / ((n + 1 : ℕ) : ℝ)) *
        mixedDisc (fun k => (A k).submatrix i.succAbove i.succAbove) := by
  rw [mixedDisc_snoc_diagonal]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Every real symmetric positive-definite matrix `B` can be congruently reduced to `1`:
there exists an invertible `P` (`P.det ≠ 0`) with `Pᵀ * B * P = 1`. -/
lemma exists_conj_eq_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.det ≠ 0 ∧ Pᵀ * B * P = 1 := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hB.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i => (Real.sqrt (hB.1.eigenvalues i))⁻¹)
  let P : Matrix (Fin n) (Fin n) ℝ := U * D
  have hU_ortho : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hB.1.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hB_spec : B = U * Matrix.diagonal hB.1.eigenvalues * Uᵀ := by
    have h := hB.1.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using h
  have hP_conj : Pᵀ * B * P = 1 := by
    have hDt : Dᵀ = D := Matrix.diagonal_transpose _
    calc Pᵀ * B * P
        = Dᵀ * Uᵀ * (U * Matrix.diagonal hB.1.eigenvalues * Uᵀ) * (U * D) := by
            simp only [P, Matrix.transpose_mul, hB_spec]
      _ = D * (Uᵀ * U) * Matrix.diagonal hB.1.eigenvalues * (Uᵀ * U) * D := by
            rw [hDt]; simp only [Matrix.mul_assoc]
      _ = D * Matrix.diagonal hB.1.eigenvalues * D := by
            rw [hU_ortho, Matrix.mul_one, Matrix.mul_one]
      _ = Matrix.diagonal (fun i =>
            (Real.sqrt (hB.1.eigenvalues i))⁻¹ * hB.1.eigenvalues i *
              (Real.sqrt (hB.1.eigenvalues i))⁻¹) := by
            simp only [D, Matrix.diagonal_mul_diagonal]
      _ = Matrix.diagonal (fun _ => (1 : ℝ)) := by
            congr 1; ext i
            have hpos : 0 < hB.1.eigenvalues i := hB.eigenvalues_pos i
            have hsq : Real.sqrt (hB.1.eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
            field_simp [hsq]
            exact (Real.sq_sqrt (le_of_lt hpos)).symm
      _ = 1 := by ext i j; simp [Matrix.one_apply, Matrix.diagonal]
  have hP_det : P.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hP_conj
    simp [Matrix.det_mul, h0] at h1
  exact ⟨P, hP_det, hP_conj⟩

lemma posDef_conj {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hP : P.det ≠ 0) :
    (Pᵀ * A * P).PosDef := by
  have hinj : Function.Injective P.mulVec := by
    have hu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP)
    rcases hu with ⟨u, rfl⟩
    intro x y hxy
    have h := congrArg (fun v => (u⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) hxy
    simpa [Matrix.mulVec_mulVec] using h
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same hinj

lemma isHermitian_conj {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (Pᵀ * A * P).IsHermitian := by
  have hAt : Aᵀ = A := real_isHermitian_transpose hA
  change (Pᵀ * A * P)ᴴ = Pᵀ * A * P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.transpose_mul, Matrix.mul_assoc, hAt]

lemma posDef_one_real {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx => ?_
  have hex : ∃ i : Fin n, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  rcases hex with ⟨i, hi⟩
  have hdot : star x ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x = ∑ j : Fin n, (x j) ^ 2 := by
    simp [dotProduct, sq]
  rw [hdot]
  exact Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

lemma posDef_add_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) : (A + ε • 1).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · exact hA.1.add (Matrix.isHermitian_one.smul (by simp : star ε = ε))
  · intro x hx
    have h1 : 0 ≤ star x ⬝ᵥ (A *ᵥ x) := hA.dotProduct_mulVec_nonneg x
    have h2 : 0 < star x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) :=
      posDef_one_real.dotProduct_mulVec_pos hx
    have h3 : star x ⬝ᵥ ((A + ε • 1) *ᵥ x) =
        star x ⬝ᵥ (A *ᵥ x) + ε * (star x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)) := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    rw [h3]
    nlinarith

lemma posDef_convex_comb {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) • A + t • B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · exact (hA.1.smul (by simp : star (1 - t) = 1 - t)).add (hB.1.smul (by simp : star t = t))
  · intro x hx
    have h1 : 0 < star x ⬝ᵥ (A *ᵥ x) := hA.dotProduct_mulVec_pos hx
    have h2 : 0 < star x ⬝ᵥ (B *ᵥ x) := hB.dotProduct_mulVec_pos hx
    have h3 : star x ⬝ᵥ (((1 - t) • A + t • B) *ᵥ x) =
        (1 - t) * (star x ⬝ᵥ (A *ᵥ x)) + t * (star x ⬝ᵥ (B *ᵥ x)) := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    rw [h3]
    by_cases ht : t = 0
    · rw [ht]; linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have ha : 0 ≤ (1 - t) * (star x ⬝ᵥ (A *ᵥ x)) := mul_nonneg (by linarith) (le_of_lt h1)
      have hb : 0 < t * (star x ⬝ᵥ (B *ᵥ x)) := mul_pos ht_pos h2
      linarith

/-- **Positivity of Mixed Discriminants for Positive-Definite Matrices (Alexandrov 1938, §2):**
If every `A_k` is symmetric positive definite, then `D(A₁, …, Aₙ) > 0`. -/
theorem mixedDisc_pos_of_posDef : ∀ {n : ℕ} (A : Fin n → Matrix (Fin n) (Fin n) ℝ),
    (∀ k, (A k).PosDef) → 0 < mixedDisc A
  | 0, A, _ => by
      have : mixedDisc A = 1 := by unfold mixedDisc; simp
      linarith
  | n + 1, A, hA => by
      rcases exists_conj_eq_one (hA (Fin.last n)) with ⟨P, hP_det, hP_eq⟩
      let B : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        fun k => Pᵀ * A k.castSucc * P
      have hB_posDef : ∀ k, (B k).PosDef := fun k => posDef_conj (hA k.castSucc) hP_det
      have hsnoc : (fun k : Fin (n + 1) => Pᵀ * A k * P) =
          Fin.snoc (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) B 1 := by
        ext k i j
        refine Fin.lastCases ?_ ?_ k
        · simp [hP_eq]
        · intro m; simp [B]
      have hconj := mixedDisc_conj P A
      rw [hsnoc, mixedDisc_snoc_one] at hconj
      have hsum_pos : 0 < ∑ i : Fin (n + 1),
          mixedDisc (fun k => (B k).submatrix i.succAbove i.succAbove) := by
        refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
        exact mixedDisc_pos_of_posDef _
          (fun k => (hB_posDef k).submatrix Fin.succAbove_right_injective)
      have hprod_pos : 0 < P.det ^ 2 * mixedDisc A := by
        rw [← hconj]
        exact mul_pos (by positivity) hsum_pos
      exact pos_of_mul_pos_right hprod_pos (sq_nonneg P.det)

/-- Continuity of `mixedDisc` in the tuple of matrices. -/
lemma continuous_mixedDisc {n : ℕ} : Continuous (mixedDisc (n := n)) := by
  unfold mixedDisc
  refine continuous_const.mul (continuous_finsetSum _ fun σ _ => ?_)
  have hcont_mat : Continuous (fun A : Fin n → Matrix (Fin n) (Fin n) ℝ =>
      Matrix.of (fun i j => A (σ j) i j)) := by
    change Continuous (fun A : Fin n → Fin n → Fin n → ℝ => fun i j => A (σ j) i j)
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply (σ j)))
  exact hcont_mat.matrix_det

/-- **Nonnegativity of Mixed Discriminants for Positive-Semidefinite Matrices:**
If every `A_k` is symmetric positive semidefinite, then `0 ≤ D(A₁, …, Aₙ)`. -/
theorem mixedDisc_nonneg_of_posSemidef {n : ℕ} (A : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ k, (A k).PosSemidef) : 0 ≤ mixedDisc A := by
  let f : ℝ → Fin n → Matrix (Fin n) (Fin n) ℝ := fun ε k => A k + ε • 1
  have htend : Tendsto (fun m : ℕ => mixedDisc (f (1 / ((m : ℝ) + 1)))) atTop
      (nhds (mixedDisc A)) := by
    have hε : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hf_cont : Continuous f :=
      continuous_pi fun k => continuous_const.add (continuous_id.smul continuous_const)
    have h0 : f 0 = A := by ext k i j; simp [f]
    have hcomp := (continuous_mixedDisc.comp hf_cont).tendsto 0 |>.comp hε
    simpa [Function.comp_def, h0] using hcomp
  exact ge_of_tendsto htend (Eventually.of_forall fun m =>
    le_of_lt (mixedDisc_pos_of_posDef _ fun k => posDef_add_smul_one (hA k) (by positivity)))

/-- **Permanent Specialization (Alexandrov 1938, §1; connection to van der Waerden's conjecture):**
The mixed discriminant of `n` diagonal matrices `diag(col_k M)` equals `M.permanent / n!`. -/
theorem mixedDisc_diagonal_eq_permanent {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    mixedDisc (fun k => Matrix.diagonal (fun i => M i k)) =
      (1 / (n.factorial : ℝ)) * M.permanent := by
  unfold mixedDisc
  congr 1
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hdiag : Matrix.of (fun i j => Matrix.diagonal (fun r => M r (σ j)) i j) =
      Matrix.diagonal (fun j => M j (σ j)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, h]
  rw [hdiag, Matrix.det_diagonal]
  simp [Matrix.transpose_apply]

/-! ### Section 3: Alexandrov's Mixed Discriminant Inequality (1938, Theorem I) -/

/-- Prepend two `m × m` matrices `X, Y` to an `n`-tuple `C` of `m × m` matrices. -/
def cons2 {m n : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ)
    (C : Fin n → Matrix (Fin m) (Fin m) ℝ) :
    Fin (n + 2) → Matrix (Fin m) (Fin m) ℝ :=
  Fin.cons (α := fun _ => Matrix (Fin m) (Fin m) ℝ) X
    (Fin.cons (α := fun _ => Matrix (Fin m) (Fin m) ℝ) Y C)

/-- The `(n + 2)`-tuple `(X, Y, C₀, …, C_{n-1})` formed by prepending `X` and `Y` to `C`. -/
def tuple2 {n : ℕ} (X Y : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (C : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    Fin (n + 2) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  cons2 X Y C

private lemma tuple2_update_zero {n : ℕ} (X Y Z : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (C : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    Function.update (tuple2 X Y C) 0 Z = tuple2 Z Y C := by
  ext k i j
  refine Fin.cases ?_ ?_ k
  · simp [tuple2, cons2]
  · intro m; simp [tuple2, cons2, Fin.succ_ne_zero]

private lemma tuple2_update_one {n : ℕ} (X Y Z : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (C : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    Function.update (tuple2 X Y C) 1 Z = tuple2 X Z C := by
  ext k i j
  refine Fin.cases ?_ (fun m => Fin.cases ?_ ?_ m) k
  · simp [tuple2, cons2]
  · simp [tuple2, cons2]
  · intro r
    have hne : r.succ.succ ≠ (1 : Fin (n + 2)) := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [tuple2, cons2, Function.update_of_ne hne]

private lemma tuple2_swap {n : ℕ} (X Y : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (C : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    tuple2 X Y C ∘ Equiv.swap (0 : Fin (n + 2)) 1 = tuple2 Y X C := by
  ext k i j
  refine Fin.cases ?_ (fun m => Fin.cases ?_ ?_ m) k
  · simp [tuple2, cons2]
  · simp [tuple2, cons2]
  · intro r
    have hne0 : r.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    have hne1 : r.succ.succ ≠ (1 : Fin (n + 2)) := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [tuple2, cons2, Equiv.swap_apply_of_ne_of_ne hne0 hne1]

private lemma tuple2_snoc {n : ℕ} (X Y Z : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)
    (C : Fin n → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) :
    tuple2 X Y (Fin.snoc (α := fun _ => Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) C Z) =
      Fin.snoc (α := fun _ => Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) (cons2 X Y C) Z := by
  ext k i j
  refine Fin.cases ?_ (fun m => Fin.cases ?_ ?_ m) k
  · have h0 : (0 : Fin (n + 3)) = (0 : Fin (n + 2)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]
    simp [tuple2, cons2]
  · have h1 : (Fin.succ (0 : Fin (n + 2)) : Fin (n + 3)) = (1 : Fin (n + 2)).castSucc :=
      Fin.ext rfl
    rw [h1, Fin.snoc_castSucc]
    have h1' : (1 : Fin (n + 2)).castSucc = Fin.succ (0 : Fin (n + 2)) := Fin.ext rfl
    rw [h1']
    simp [tuple2, cons2]
  · intro r
    refine Fin.lastCases ?_ ?_ r
    · have hl : (Fin.last n).succ.succ = Fin.last (n + 2) := Fin.ext rfl
      rw [hl, Fin.snoc_last]
      have hl' : Fin.last (n + 2) = (Fin.last n).succ.succ := Fin.ext rfl
      rw [hl']
      simp [tuple2, cons2]
    · intro s
      have hs : s.castSucc.succ.succ = s.succ.succ.castSucc := Fin.ext rfl
      rw [hs, Fin.snoc_castSucc]
      have hs' : s.succ.succ.castSucc = s.castSucc.succ.succ := Fin.ext rfl
      rw [hs']
      simp [tuple2, cons2]

private lemma tuple2_swap_one_last {n : ℕ} (X Y Z : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)
    (C : Fin n → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) :
    tuple2 X Y (Fin.snoc (α := fun _ => Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) C Z) ∘
        Equiv.swap (1 : Fin (n + 3)) (Fin.last (n + 2)) =
      Fin.snoc (α := fun _ => Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) (cons2 X Z C) Y := by
  rw [tuple2_snoc]
  ext k i j
  simp only [Function.comp_apply]
  refine Fin.lastCases ?_ ?_ k
  · rw [Equiv.swap_apply_right, Fin.snoc_last]
    have h1 : (1 : Fin (n + 3)) = (1 : Fin (n + 2)).castSucc := Fin.ext rfl
    rw [h1, Fin.snoc_castSucc]
    simp [cons2]
  · intro m
    rw [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun r => Fin.cases ?_ ?_ r) m
    · have h0 : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := Fin.ext rfl
      have hne1 : (0 : Fin (n + 3)) ≠ (1 : Fin (n + 3)) := Fin.ne_of_val_ne (by simp)
      have hneL : (0 : Fin (n + 3)) ≠ Fin.last (n + 2) := Fin.ne_of_val_ne (by simp)
      rw [h0, Equiv.swap_apply_of_ne_of_ne hne1 hneL, ← h0, Fin.snoc_castSucc]
      simp [cons2]
    · have h1 : (Fin.succ (0 : Fin (n + 1))).castSucc = (1 : Fin (n + 3)) := Fin.ext rfl
      rw [h1, Equiv.swap_apply_left, Fin.snoc_last]
      simp [cons2]
    · intro s
      have hne1 : s.succ.succ.castSucc ≠ (1 : Fin (n + 3)) :=
        Fin.ne_of_val_ne (by simp)
      have hneL : s.succ.succ.castSucc ≠ Fin.last (n + 2) := Fin.castSucc_ne_last _
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hneL, Fin.snoc_castSucc]
      simp [cons2]

/-- The real vector space of symmetric `n × n` matrices as a submodule of `Matrix (Fin n) (Fin n) ℝ`. -/
def symSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := { X | X.IsHermitian }
  add_mem' hX hY := hX.add hY
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' c _ hX := hX.smul (by simp : star c = c)

/-- The **mixed discriminant bilinear form** on symmetric `(n + 2) × (n + 2)` matrices induced by
`n` background matrices `C`: `Φ_C(X, Y) = D(X, Y, C₀, …, C_{n-1})`. -/
noncomputable def mixedDiscBilin {n : ℕ}
    (C : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    symSubmodule (n + 2) →ₗ[ℝ] symSubmodule (n + 2) →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y => mixedDisc (tuple2 X.1 Y.1 C)
      map_add' := fun Y₁ Y₂ => by
        change mixedDisc (tuple2 X.1 (Y₁.1 + Y₂.1) C) = _
        rw [← tuple2_update_one X.1 Y₁.1 (Y₁.1 + Y₂.1) C, mixedDisc_update_add,
          tuple2_update_one, tuple2_update_one]
      map_smul' := fun c Y => by
        change mixedDisc (tuple2 X.1 (c • Y.1) C) = _
        rw [← tuple2_update_one X.1 Y.1 (c • Y.1) C, mixedDisc_update_smul, tuple2_update_one]
        rfl }
  map_add' X₁ X₂ := by
    ext Y
    change mixedDisc (tuple2 (X₁.1 + X₂.1) Y.1 C) =
      mixedDisc (tuple2 X₁.1 Y.1 C) + mixedDisc (tuple2 X₂.1 Y.1 C)
    rw [← tuple2_update_zero X₁.1 Y.1 (X₁.1 + X₂.1) C, mixedDisc_update_add,
      tuple2_update_zero, tuple2_update_zero]
  map_smul' c X := by
    ext Y
    change mixedDisc (tuple2 (c • X.1) Y.1 C) = c * mixedDisc (tuple2 X.1 Y.1 C)
    rw [← tuple2_update_zero X.1 Y.1 (c • X.1) C, mixedDisc_update_smul, tuple2_update_zero]

lemma mixedDiscBilin_apply {n : ℕ} (C : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (X Y : symSubmodule (n + 2)) :
    mixedDiscBilin C X Y = mixedDisc (tuple2 X.1 Y.1 C) := rfl

lemma mixedDiscBilin_symm {n : ℕ} (C : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (X Y : symSubmodule (n + 2)) :
    mixedDiscBilin C X Y = mixedDiscBilin C Y X := by
  simp only [mixedDiscBilin_apply]
  rw [← tuple2_swap, mixedDisc_comp_perm]

private lemma mixedDisc_tuple2_two (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    mixedDisc (tuple2 X Y (fun _ : Fin 0 => (1 : Matrix (Fin 2) (Fin 2) ℝ))) =
      (1 / (((0 + 2 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ))) * (X.trace * Y.trace - (X * Y).trace) := by
  unfold mixedDisc tuple2 cons2
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hperm, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Equiv.Perm.coe_one, id_eq]
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Fin.cons_zero, Fin.cons_one]
  norm_num
  ring

/-- **Exact Trace Formula for `D(X, Y, I, …, I)`:**
For any `X, Y : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ`,
`D(X, Y, I, …, I) = ((tr X)(tr Y) - tr(XY)) / ((n + 2)(n + 1))`. -/
theorem mixedDisc_tuple2_ones : ∀ {n : ℕ} (X Y : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ),
    mixedDisc (tuple2 X Y (fun _ : Fin n => (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ))) =
      (1 / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) * (X.trace * Y.trace - (X * Y).trace)
  | 0, X, Y => mixedDisc_tuple2_two X Y
  | n + 1, X, Y => by
      have hsnoc : tuple2 X Y (fun _ : Fin (n + 1) => (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)) =
          Fin.snoc (α := fun _ => Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)
            (cons2 X Y (fun _ : Fin n => 1)) 1 := by
        rw [← tuple2_snoc]
        congr 1
        ext k i j
        refine Fin.lastCases ?_ ?_ k <;> simp
      rw [hsnoc, mixedDisc_snoc_one]
      have hsub : ∀ i : Fin (n + 3),
          (fun k => (cons2 X Y (fun _ : Fin n =>
            (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)) k).submatrix
            i.succAbove i.succAbove) =
          tuple2 (X.submatrix i.succAbove i.succAbove) (Y.submatrix i.succAbove i.succAbove)
            (fun _ : Fin n => 1) := by
        intro i
        ext k r c
        refine Fin.cases ?_ (fun m => Fin.cases ?_ ?_ m) k
        · simp [tuple2, cons2]
        · simp [tuple2, cons2]
        · intro s
          simp [tuple2, cons2, Matrix.one_apply, (Fin.succAbove_right_injective (p := i)).eq_iff]
      simp_rw [hsub, mixedDisc_tuple2_ones]
      rw [← Finset.mul_sum]
      have htrace_sub : ∀ i : Fin (n + 3),
          (X.submatrix i.succAbove i.succAbove).trace * (Y.submatrix i.succAbove i.succAbove).trace -
            (X.submatrix i.succAbove i.succAbove * Y.submatrix i.succAbove i.succAbove).trace =
          ∑ r : Fin (n + 3), ∑ s : Fin (n + 3),
            if r ≠ i ∧ s ≠ i then (X r r * Y s s - X r s * Y s r) else 0 := by
        intro i
        have htrX : (X.submatrix i.succAbove i.succAbove).trace =
            ∑ r : Fin (n + 3), if r ≠ i then X r r else 0 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
          have := Fin.sum_univ_succAbove (fun r => if r ≠ i then X r r else 0) i
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Fin.succAbove_ne,
            not_false_eq_true] at this
          exact this.symm
        have htrY : (Y.submatrix i.succAbove i.succAbove).trace =
            ∑ s : Fin (n + 3), if s ≠ i then Y s s else 0 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
          have := Fin.sum_univ_succAbove (fun s => if s ≠ i then Y s s else 0) i
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Fin.succAbove_ne,
            not_false_eq_true] at this
          exact this.symm
        have htrXY : (X.submatrix i.succAbove i.succAbove * Y.submatrix i.succAbove i.succAbove).trace =
            ∑ r : Fin (n + 3), ∑ s : Fin (n + 3), if r ≠ i ∧ s ≠ i then X r s * Y s r else 0 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
          have hinner : ∀ r : Fin (n + 2),
              ∑ s : Fin (n + 2), X (i.succAbove r) (i.succAbove s) * Y (i.succAbove s) (i.succAbove r) =
              ∑ s : Fin (n + 3), if s ≠ i then X (i.succAbove r) s * Y s (i.succAbove r) else 0 := by
            intro r
            have := Fin.sum_univ_succAbove
              (fun s => if s ≠ i then X (i.succAbove r) s * Y s (i.succAbove r) else 0) i
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Fin.succAbove_ne,
              not_false_eq_true] at this
            exact this.symm
          simp_rw [hinner]
          have houter := Fin.sum_univ_succAbove
            (fun r => ∑ s : Fin (n + 3), if r ≠ i ∧ s ≠ i then X r s * Y s r else 0) i
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero,
            zero_add, Fin.succAbove_ne, not_false_eq_true, true_and] at houter
          exact houter.symm
        rw [htrX, htrY, htrXY, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hr : r = i <;> by_cases hs : s = i <;> simp [hr, hs]
      simp_rw [htrace_sub]
      rw [Finset.sum_comm]
      have hswap2 : ∑ r : Fin (n + 3), ∑ i : Fin (n + 3), ∑ s : Fin (n + 3),
          (if r ≠ i ∧ s ≠ i then X r r * Y s s - X r s * Y s r else 0) =
          ∑ r : Fin (n + 3), ∑ s : Fin (n + 3), ∑ i : Fin (n + 3),
          (if r ≠ i ∧ s ≠ i then X r r * Y s s - X r s * Y s r else 0) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
      rw [hswap2]
      have hcount : ∀ r s : Fin (n + 3),
          ∑ i : Fin (n + 3), (if r ≠ i ∧ s ≠ i then X r r * Y s s - X r s * Y s r else 0) =
          ((n + 1 : ℕ) : ℝ) * (X r r * Y s s - X r s * Y s r) := by
        intro r s
        by_cases hrs : r = s
        · subst hrs; simp
        · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hfilt : (Finset.univ.filter (fun i : Fin (n + 3) => r ≠ i ∧ s ≠ i)) =
              (Finset.univ.erase r).erase s := by
            ext i; simp [ne_comm, and_comm]
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hrs, Finset.mem_univ s⟩),
            Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
          norm_cast
      simp_rw [hcount, ← Finset.mul_sum]
      have htotal : ∑ r : Fin (n + 3), ∑ s : Fin (n + 3), (X r r * Y s s - X r s * Y s r) =
          X.trace * Y.trace - (X * Y).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_sub_distrib,
          Finset.sum_mul, Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
      rw [htotal]
      have hne1 : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne3 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]

/-- At the identity background `C = (I, …, I)`, `mixedDiscBilin` is strictly Lorentzian. -/
lemma mixedDiscBilin_ones_isStrictlyLorentzian (n : ℕ) :
    IsStrictlyLorentzian (mixedDiscBilin (fun _ : Fin n =>
      (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ))) := by
  let I : symSubmodule (n + 2) := ⟨1, Matrix.isHermitian_one⟩
  refine ⟨mixedDiscBilin_symm _, I, ?_, ?_⟩
  · simp only [mixedDiscBilin_apply, mixedDisc_tuple2_ones, I, Matrix.mul_one, Matrix.trace_one,
      Fintype.card_fin]
    have h1 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
    have hnum : ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ) =
        ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hnum]
    field_simp [ne_of_gt h1]
    norm_num
  · intro X hX_ne hIX
    simp only [mixedDiscBilin_apply, mixedDisc_tuple2_ones, I, Matrix.one_mul, Matrix.trace_one,
      Fintype.card_fin] at hIX ⊢
    have hden_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
    have htr0 : X.1.trace = 0 := by
      have hfac : ((n + 2 : ℕ) : ℝ) * X.1.trace - X.1.trace =
          ((n + 1 : ℕ) : ℝ) * X.1.trace := by push_cast; ring
      rw [hfac] at hIX
      have h0 : ((n + 1 : ℕ) : ℝ) * X.1.trace = 0 := by
        have := (mul_eq_zero.mp hIX).resolve_left (by positivity)
        exact this
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    rw [htr0, zero_mul, zero_sub]
    have hsq_pos : 0 < (X.1 * X.1).trace := by
      have hX_sym : ∀ i j, X.1 j i = X.1 i j := fun i j => by
        have h := congrFun (congrFun (real_isHermitian_transpose X.2) i) j
        simpa [Matrix.transpose_apply] using h
      have htr_eq : (X.1 * X.1).trace = ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (X.1 i j) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hX_sym i j]
      rw [htr_eq]
      have hex : ∃ i j : Fin (n + 2), X.1 i j ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hX_ne
        apply Subtype.ext
        ext i j
        exact hall i j
      rcases hex with ⟨i₀, j₀, hij⟩
      refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) ?_
      refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hij⟩
    have : 0 < 1 / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by positivity
    nlinarith

/-- **Alexandrov's Inductive Signature Theorem (1938, Theorem I, core induction):**
For every `n : ℕ` and every `n`-tuple `C` of positive-definite `(n + 2) × (n + 2)` real matrices,
the mixed discriminant bilinear form `mixedDiscBilin C` on symmetric `(n + 2) × (n + 2)` matrices
is strictly Lorentzian (exact signature `(1, dim - 1)`). -/
theorem mixedDiscBilin_isStrictlyLorentzian : ∀ (n : ℕ)
    (C : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ),
    (∀ k, (C k).PosDef) → IsStrictlyLorentzian (mixedDiscBilin C)
  | 0, C, _ => by
      have hC : C = fun _ : Fin 0 => (1 : Matrix (Fin 2) (Fin 2) ℝ) := funext fun k => Fin.elim0 k
      rw [hC]
      exact mixedDiscBilin_ones_isStrictlyLorentzian 0
  | n + 1, C, hC => by
      -- Step 1: Nondegeneracy of `mixedDiscBilin D` for ANY positive-definite `D` in dimension `n + 3`
      have hNondeg : ∀ (D : Fin (n + 1) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ),
          (∀ k, (D k).PosDef) →
          ∀ X : symSubmodule (n + 3), (∀ Y : symSubmodule (n + 3), mixedDiscBilin D X Y = 0) →
          X = 0 := by
        intro D hD X hX_orth
        rcases exists_conj_eq_one (hD (Fin.last n)) with ⟨P, hP_det, hP_eq⟩
        have hP_unit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP_det)
        rcases hP_unit with ⟨u, hu⟩
        let X' : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ := Pᵀ * X.1 * P
        have hX'_herm : X'.IsHermitian := isHermitian_conj X.2
        let D' : Fin n → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ := fun k => Pᵀ * D k.castSucc * P
        have hD'_posDef : ∀ k, (D' k).PosDef := fun k => posDef_conj (hD k.castSucc) hP_det
        have hX'_orth : ∀ Y' : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ, Y'.IsHermitian →
            mixedDisc (tuple2 X' Y'
              (Fin.snoc (α := fun _ => Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) D' 1)) = 0 := by
          intro Y' hY'_herm
          let Q : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ := (u⁻¹ : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)
          let Y : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ := Qᵀ * Y' * Q
          have hY_herm : Y.IsHermitian := isHermitian_conj hY'_herm
          have hPYP : Pᵀ * Y * P = Y' := by
            have hPQ : Q * P = 1 := by simp [Q, ← hu]
            have hPtQt : Pᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
            calc Pᵀ * (Qᵀ * Y' * Q) * P
                = (Pᵀ * Qᵀ) * Y' * (Q * P) := by simp only [Matrix.mul_assoc]
              _ = Y' := by rw [hPtQt, hPQ, Matrix.one_mul, Matrix.mul_one]
          have htuple : (fun k => Pᵀ * tuple2 X.1 Y D k * P) =
              tuple2 X' Y' (Fin.snoc (α := fun _ => Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) D' 1) := by
            ext k r c
            refine Fin.cases ?_ (fun m => Fin.cases ?_ ?_ m) k
            · simp [tuple2, cons2, X']
            · simp [tuple2, cons2, hPYP]
            · intro s
              refine Fin.lastCases ?_ ?_ s
              · simp [tuple2, cons2, hP_eq]
              · intro j; simp [tuple2, cons2, D']
          have h0 : mixedDisc (tuple2 X.1 Y D) = 0 := hX_orth ⟨Y, hY_herm⟩
          have hconj := mixedDisc_conj P (tuple2 X.1 Y D)
          rw [htuple, h0, mul_zero] at hconj
          exact hconj
        -- Using Y' = X' and Y' = E_{ii}
        have hXX_sum : ∑ i : Fin (n + 3),
            mixedDisc (tuple2 (X'.submatrix i.succAbove i.succAbove)
              (X'.submatrix i.succAbove i.succAbove)
              (fun k => (D' k).submatrix i.succAbove i.succAbove)) = 0 := by
          have h0 := hX'_orth X' hX'_herm
          rw [tuple2_snoc, mixedDisc_snoc_one] at h0
          have h1 : ∑ i : Fin (n + 3),
              mixedDisc (fun k => (cons2 X' X' D' k).submatrix
                i.succAbove i.succAbove) = 0 :=
            (mul_eq_zero.mp h0).resolve_left (by positivity)
          rw [← h1]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          ext k r c
          refine Fin.cases ?_ (fun m => Fin.cases ?_ ?_ m) k <;> simp [tuple2, cons2]
        have hX1_each : ∀ i : Fin (n + 3),
            mixedDisc (tuple2 (X'.submatrix i.succAbove i.succAbove) 1
              (fun k => (D' k).submatrix i.succAbove i.succAbove)) = 0 := by
          intro i
          let E : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ := Matrix.diagonal (Pi.single i (1 : ℝ))
          have hE_herm : E.IsHermitian := by
            change Eᴴ = E
            rw [Matrix.conjTranspose_eq_transpose_of_trivial]
            exact Matrix.diagonal_transpose _
          have h0 := hX'_orth E hE_herm
          rw [← mixedDisc_comp_perm _ (Equiv.swap (1 : Fin (n + 3)) (Fin.last (n + 2))),
            tuple2_swap_one_last, mixedDisc_snoc_single] at h0
          have h1 : mixedDisc (fun k => (cons2 X' 1 D' k).submatrix
              i.succAbove i.succAbove) = 0 :=
            (mul_eq_zero.mp h0).resolve_left (by positivity)
          rw [← h1]
          congr 1
          ext k r c
          refine Fin.cases ?_ (fun m => Fin.cases ?_ ?_ m) k
          · simp [tuple2, cons2]
          · simp [tuple2, cons2, Matrix.one_apply, (Fin.succAbove_right_injective (p := i)).eq_iff]
          · intro s; simp [tuple2, cons2]
        -- Apply IH to each principal minor
        have hle_each : ∀ i : Fin (n + 3),
            mixedDisc (tuple2 (X'.submatrix i.succAbove i.succAbove)
              (X'.submatrix i.succAbove i.succAbove)
              (fun k => (D' k).submatrix i.succAbove i.succAbove)) ≤ 0 := by
          intro i
          let D'_i : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
            fun k => (D' k).submatrix i.succAbove i.succAbove
          have hD'_i : ∀ k, (D'_i k).PosDef :=
            fun k => (hD'_posDef k).submatrix Fin.succAbove_right_injective
          have hLor := mixedDiscBilin_isStrictlyLorentzian n D'_i hD'_i
          let X'_i : symSubmodule (n + 2) :=
            ⟨X'.submatrix i.succAbove i.succAbove, hX'_herm.submatrix i.succAbove⟩
          let I_i : symSubmodule (n + 2) := ⟨1, Matrix.isHermitian_one⟩
          have h11_pos : 0 < mixedDiscBilin D'_i I_i I_i := by
            apply mixedDisc_pos_of_posDef
            intro k
            refine Fin.cases ?_ (fun m => Fin.cases ?_ ?_ m) k
            · exact posDef_one_real
            · exact posDef_one_real
            · intro s; exact hD'_i s
          have hineq := alexandrov_lorentzian_ineq hLor.isLorentzian (x := X'_i) (y := I_i)
            (le_of_lt h11_pos)
          have hX1 : mixedDiscBilin D'_i X'_i I_i = 0 := hX1_each i
          rw [hX1, zero_pow (by norm_num : 2 ≠ 0)] at hineq
          exact nonpos_of_mul_nonpos_left hineq h11_pos
        -- Every principal minor quadratic term must vanish, hence every principal minor X'^{(i)} = 0
        have hminor_zero : ∀ i : Fin (n + 3), X'.submatrix i.succAbove i.succAbove = 0 := by
          intro i
          have hXX_i : mixedDisc (tuple2 (X'.submatrix i.succAbove i.succAbove)
              (X'.submatrix i.succAbove i.succAbove)
              (fun k => (D' k).submatrix i.succAbove i.succAbove)) = 0 := by
            have hsum_neg : ∑ j : Fin (n + 3),
                (-mixedDisc (tuple2 (X'.submatrix j.succAbove j.succAbove)
                  (X'.submatrix j.succAbove j.succAbove)
                  (fun k => (D' k).submatrix j.succAbove j.succAbove))) = 0 := by
              rw [Finset.sum_neg_distrib, hXX_sum, neg_zero]
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => neg_nonneg.mpr (hle_each j))).mp
              hsum_neg i (Finset.mem_univ i)
            linarith
          let D'_i : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
            fun k => (D' k).submatrix i.succAbove i.succAbove
          have hD'_i : ∀ k, (D'_i k).PosDef :=
            fun k => (hD'_posDef k).submatrix Fin.succAbove_right_injective
          have hLor := mixedDiscBilin_isStrictlyLorentzian n D'_i hD'_i
          let X'_i : symSubmodule (n + 2) :=
            ⟨X'.submatrix i.succAbove i.succAbove, hX'_herm.submatrix i.succAbove⟩
          let I_i : symSubmodule (n + 2) := ⟨1, Matrix.isHermitian_one⟩
          have h11_pos : 0 < mixedDiscBilin D'_i I_i I_i := by
            apply mixedDisc_pos_of_posDef
            intro k
            refine Fin.cases ?_ (fun m => Fin.cases ?_ ?_ m) k
            · exact posDef_one_real
            · exact posDef_one_real
            · intro s; exact hD'_i s
          have heq : mixedDiscBilin D'_i X'_i I_i ^ 2 =
              mixedDiscBilin D'_i X'_i X'_i * mixedDiscBilin D'_i I_i I_i := by
            dsimp only [mixedDiscBilin_apply, X'_i, I_i, D'_i]
            rw [hX1_each i, hXX_i]
            ring
          rcases (alexandrov_lorentzian_eq_iff hLor h11_pos).mp heq with ⟨t, ht⟩
          have ht0 : t = 0 := by
            have hX1 := hX1_each i
            change mixedDiscBilin D'_i X'_i I_i = 0 at hX1
            rw [ht, map_smul, LinearMap.smul_apply, smul_eq_mul] at hX1
            exact (mul_eq_zero.mp hX1).resolve_right (ne_of_gt h11_pos)
          have hXi0 : X'_i = 0 := by rw [ht, ht0, zero_smul]
          exact congrArg Subtype.val hXi0
        -- Since n + 3 ≥ 3, every entry (r, c) lies in some principal minor, so X' = 0
        have hX'_zero : X' = 0 := by
          ext r c
          have hcard : ({r, c} : Finset (Fin (n + 3))).card < (Finset.univ : Finset (Fin (n + 3))).card := by
            calc ({r, c} : Finset (Fin (n + 3))).card
                ≤ 2 := Finset.card_le_two
              _ < n + 3 := by omega
              _ = (Finset.univ : Finset (Fin (n + 3))).card := by simp
          have hne_sdiff : (Finset.univ \ ({r, c} : Finset (Fin (n + 3)))).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hsub : (Finset.univ : Finset (Fin (n + 3))) ⊆ {r, c} :=
              Finset.sdiff_eq_empty_iff_subset.mp hemp
            exact not_lt_of_ge (Finset.card_le_card hsub) hcard
          rcases hne_sdiff with ⟨i, hi⟩
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or] at hi
          rcases Fin.exists_succAbove_eq (Ne.symm hi.1) with ⟨r', hr'⟩
          rcases Fin.exists_succAbove_eq (Ne.symm hi.2) with ⟨c', hc'⟩
          have h := congrFun (congrFun (hminor_zero i) r') c'
          simpa [Matrix.submatrix_apply, hr', hc'] using h
        -- Recover X = 0 from X' = Pᵀ * X.1 * P = 0
        apply Subtype.ext
        let Q : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ := (u⁻¹ : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)
        have hPQ : P * Q = 1 := by simp [Q, ← hu]
        have hQtPt : Qᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
        calc X.1 = (Qᵀ * Pᵀ) * X.1 * (P * Q) := by rw [hQtPt, hPQ, Matrix.one_mul, Matrix.mul_one]
          _ = Qᵀ * (Pᵀ * X.1 * P) * Q := by simp only [Matrix.mul_assoc]
          _ = Qᵀ * 0 * Q := by rw [show Pᵀ * X.1 * P = X' from rfl, hX'_zero]
          _ = 0 := by simp
      -- Step 2: Connect `(1, …, 1)` to `C` continuously on `[0, 1]`
      let pathC : ℝ → Fin (n + 1) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
        fun t k => (1 - t) • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) + t • C k
      let B : ℝ → symSubmodule (n + 3) →ₗ[ℝ] symSubmodule (n + 3) →ₗ[ℝ] ℝ :=
        fun t => mixedDiscBilin (pathC t)
      have hCont : Continuous (fun p : ℝ × symSubmodule (n + 3) × symSubmodule (n + 3) =>
          B p.1 p.2.1 p.2.2) := by
        have htuple_cont : Continuous (fun p : ℝ × symSubmodule (n + 3) × symSubmodule (n + 3) =>
            tuple2 p.2.1.1 p.2.2.1 (pathC p.1)) := by
          refine continuous_pi fun k => ?_
          refine Fin.cases ?_ (fun m => Fin.cases ?_ ?_ m) k
          · simp only [tuple2, cons2, Fin.cons_zero]
            exact continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
          · simp only [tuple2, cons2, Fin.cons_succ, Fin.cons_zero]
            exact continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
          · intro s
            simp only [tuple2, cons2, Fin.cons_succ, pathC]
            exact ((continuous_const.sub continuous_fst).smul continuous_const).add
              (continuous_fst.smul continuous_const)
        exact continuous_mixedDisc.comp htuple_cont
      have hSymm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, B t X Y = B t Y X :=
        fun t _ X Y => mixedDiscBilin_symm (pathC t) X Y
      have hPathPosDef : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, (pathC t k).PosDef :=
        fun t ht k => posDef_convex_comb posDef_one_real (hC k) ht.1 ht.2
      have hPathNondeg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ X, (∀ Y, B t X Y = 0) → X = 0 :=
        fun t ht => hNondeg (pathC t) (hPathPosDef t ht)
      have h0 : IsStrictlyLorentzian (B 0) := by
        have hpath0 : pathC 0 = fun _ => 1 := by ext k i j; simp [pathC]
        simpa [B, hpath0] using mixedDiscBilin_ones_isStrictlyLorentzian (n + 1)
      have h1 := isStrictlyLorentzian_homotopy B hCont hSymm hPathNondeg h0 1
        ⟨zero_le_one, le_rfl⟩
      have hpath1 : pathC 1 = C := by ext k i j; simp [pathC]
      simpa [B, hpath1] using h1

/-- **Alexandrov's Mixed Discriminant Inequality (1938, Theorem I — Main Theorem):**
For any `n : ℕ`, any real symmetric `(n + 2) × (n + 2)` matrix `A`, any symmetric
positive-definite matrix `B`, and any `n` symmetric positive-definite matrices `C₁, …, Cₙ`:
`D(A, A, C₁, …, Cₙ) * D(B, B, C₁, …, Cₙ) ≤ D(A, B, C₁, …, Cₙ)²`. -/
theorem alexandrov_mixed_discriminant_ineq {n : ℕ}
    {A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    {C : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (hA : A.IsHermitian) (hB : B.PosDef) (hC : ∀ k, (C k).PosDef) :
    mixedDisc (tuple2 A A C) * mixedDisc (tuple2 B B C) ≤ mixedDisc (tuple2 A B C) ^ 2 := by
  have hLor := mixedDiscBilin_isStrictlyLorentzian n C hC
  have hBB : 0 ≤ mixedDiscBilin C ⟨B, hB.1⟩ ⟨B, hB.1⟩ := by
    apply le_of_lt
    apply mixedDisc_pos_of_posDef
    intro k
    refine Fin.cases ?_ (fun m => Fin.cases ?_ ?_ m) k
    · exact hB
    · exact hB
    · intro s; exact hC s
  exact alexandrov_lorentzian_ineq hLor.isLorentzian (x := ⟨A, hA⟩) (y := ⟨B, hB.1⟩) hBB

/-- **Equality Case of Alexandrov's Mixed Discriminant Inequality (1938, Theorem I):**
Under the same hypotheses (`A` symmetric, `B` and `C₁, …, Cₙ` positive definite), equality
`D(A, B, C)² = D(A, A, C) * D(B, B, C)` holds if and only if `A = t • B` for some `t : ℝ`. -/
theorem alexandrov_mixed_discriminant_eq_iff {n : ℕ}
    {A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    {C : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (hA : A.IsHermitian) (hB : B.PosDef) (hC : ∀ k, (C k).PosDef) :
    mixedDisc (tuple2 A B C) ^ 2 = mixedDisc (tuple2 A A C) * mixedDisc (tuple2 B B C) ↔
      ∃ t : ℝ, A = t • B := by
  have hLor := mixedDiscBilin_isStrictlyLorentzian n C hC
  have hBB : 0 < mixedDiscBilin C ⟨B, hB.1⟩ ⟨B, hB.1⟩ := by
    apply mixedDisc_pos_of_posDef
    intro k
    refine Fin.cases ?_ (fun m => Fin.cases ?_ ?_ m) k
    · exact hB
    · exact hB
    · intro s; exact hC s
  rw [show mixedDisc (tuple2 A B C) = mixedDiscBilin C ⟨A, hA⟩ ⟨B, hB.1⟩ from rfl,
    show mixedDisc (tuple2 A A C) = mixedDiscBilin C ⟨A, hA⟩ ⟨A, hA⟩ from rfl,
    show mixedDisc (tuple2 B B C) = mixedDiscBilin C ⟨B, hB.1⟩ ⟨B, hB.1⟩ from rfl,
    alexandrov_lorentzian_eq_iff hLor hBB]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, Subtype.ext ht⟩

/-- **Positive-Semidefinite Extension of Alexandrov's Mixed Discriminant Inequality:**
`D(A, A, C) * D(B, B, C) ≤ D(A, B, C)²` whenever `A` is symmetric and `B, C₁, …, Cₙ` are
positive semidefinite. -/
theorem alexandrov_mixed_discriminant_ineq_posSemidef {n : ℕ}
    {A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    {C : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (hA : A.IsHermitian) (hB : B.PosSemidef) (hC : ∀ k, (C k).PosSemidef) :
    mixedDisc (tuple2 A A C) * mixedDisc (tuple2 B B C) ≤ mixedDisc (tuple2 A B C) ^ 2 := by
  let Bε : ℝ → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := fun ε => B + ε • 1
  let Cε : ℝ → Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := fun ε k => C k + ε • 1
  have hBε_cont : Continuous Bε := continuous_const.add (continuous_id.smul continuous_const)
  have hCε_cont : Continuous Cε :=
    continuous_pi fun k => continuous_const.add (continuous_id.smul continuous_const)
  have htuple_cont : ∀ (X Y : ℝ → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ),
      Continuous X → Continuous Y →
      Continuous (fun ε => mixedDisc (tuple2 (X ε) (Y ε) (Cε ε))) := by
    intro X Y hX hY
    refine continuous_mixedDisc.comp (continuous_pi fun k => ?_)
    refine Fin.cases ?_ (fun m => Fin.cases ?_ ?_ m) k
    · simpa [tuple2, cons2] using hX
    · simpa [tuple2, cons2] using hY
    · intro s
      change Continuous (fun ε => Cε ε s)
      exact (continuous_apply s).comp hCε_cont
  have hcont_lhs : Continuous (fun ε =>
      mixedDisc (tuple2 A A (Cε ε)) * mixedDisc (tuple2 (Bε ε) (Bε ε) (Cε ε))) :=
    (htuple_cont _ _ continuous_const continuous_const).mul (htuple_cont _ _ hBε_cont hBε_cont)
  have hcont_rhs : Continuous (fun ε => mixedDisc (tuple2 A (Bε ε) (Cε ε)) ^ 2) :=
    (htuple_cont _ _ continuous_const hBε_cont).pow 2
  have hε : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h0B : Bε 0 = B := by simp [Bε]
  have h0C : Cε 0 = C := by ext k i j; simp [Cε]
  have htend_lhs : Tendsto (fun m : ℕ =>
      mixedDisc (tuple2 A A (Cε (1 / ((m : ℝ) + 1)))) *
        mixedDisc (tuple2 (Bε (1 / ((m : ℝ) + 1))) (Bε (1 / ((m : ℝ) + 1))) (Cε (1 / ((m : ℝ) + 1)))))
      atTop (nhds (mixedDisc (tuple2 A A C) * mixedDisc (tuple2 B B C))) := by
    simpa [Function.comp_def, h0B, h0C] using (hcont_lhs.tendsto 0).comp hε
  have htend_rhs : Tendsto (fun m : ℕ =>
      mixedDisc (tuple2 A (Bε (1 / ((m : ℝ) + 1))) (Cε (1 / ((m : ℝ) + 1)))) ^ 2)
      atTop (nhds (mixedDisc (tuple2 A B C) ^ 2)) := by
    simpa [Function.comp_def, h0B, h0C] using (hcont_rhs.tendsto 0).comp hε
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall fun m =>
    alexandrov_mixed_discriminant_ineq hA (posDef_add_smul_one hB (by positivity))
      (fun k => posDef_add_smul_one (hC k) (by positivity)))

/-! ### Section 4: Corollaries — Log-Concavity, Minkowski Determinant Inequality, and Monotonicity -/

/-- **Log-Concavity of Mixed-Discriminant Coefficients (Alexandrov 1938):**
For positive-semidefinite `(n + 2) × (n + 2)` matrices `A, B`, the sequence
`d_k = D(A^k, B^{n + 2 - k})` is log-concave: `d_{k-1} * d_{k+1} ≤ d_k²`. -/
theorem mixedDisc_log_concave {n : ℕ}
    {A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n + 2) :
    mixedDiscCoeff A B ⟨k - 1, by omega⟩ * mixedDiscCoeff A B ⟨k + 1, by omega⟩ ≤
      mixedDiscCoeff A B ⟨k, by omega⟩ ^ 2 := by
  let C : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    fun j => if j.val < k - 1 then A else B
  have hC : ∀ j, (C j).PosSemidef := fun j => by
    dsimp only [C]; split_ifs <;> assumption
  -- Permutation sending `pairTuple` with `m` copies of `A` to `tuple2 X Y C`
  have hperm_eq : ∀ (m : Fin (n + 3)) (X Y : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ),
      (X = A ∧ Y = A ∧ m.val = k + 1) ∨
      (X = A ∧ Y = B ∧ m.val = k) ∨
      (X = B ∧ Y = B ∧ m.val = k - 1) →
      mixedDiscCoeff A B m = mixedDisc (tuple2 X Y C) := by
    intro m X Y hcase
    let τ : Equiv.Perm (Fin (n + 2)) :=
      { toFun := fun j =>
          if h0 : j.val < k - 1 then ⟨j.val + 2, by omega⟩
          else if h1 : j.val = k - 1 then ⟨0, by omega⟩
          else if h2 : j.val = k then ⟨1, by omega⟩
          else j
        invFun := fun j =>
          if h0 : j.val = 0 then ⟨k - 1, by omega⟩
          else if h1 : j.val = 1 then ⟨k, by omega⟩
          else if h2 : j.val < k + 1 then ⟨j.val - 2, by omega⟩
          else j
        left_inv := fun j => by
          apply Fin.ext
          by_cases h0 : j.val < k - 1
          · have : j.val + 2 ≠ 0 := by omega
            have : j.val + 2 ≠ 1 := by omega
            have : j.val + 2 < k + 1 := by omega
            simp [*]
          · by_cases h1 : j.val = k - 1
            · simp [h1]
            · by_cases h2 : j.val = k
              · have hlt : ¬ k < k - 1 := by omega
                have hne : k ≠ k - 1 := by omega
                simp [h2, hlt, hne]
              · have : j.val ≠ 0 := by omega
                have : j.val ≠ 1 := by omega
                have : ¬ j.val < k + 1 := by omega
                simp [*]
        right_inv := fun j => by
          apply Fin.ext
          by_cases h0 : j.val = 0
          · simp [h0]
          · by_cases h1 : j.val = 1
            · have : ¬ k < k - 1 := by omega
              have : k ≠ k - 1 := by omega
              simp [*]
            · by_cases h2 : j.val < k + 1
              · have : j.val - 2 < k - 1 := by omega
                simp only [h0, h1, h2, ↓reduceDIte, this]
                omega
              · have : ¬ j.val < k - 1 := by omega
                have : j.val ≠ k - 1 := by omega
                have : j.val ≠ k := by omega
                simp [*] }
    have hcomp : tuple2 X Y C ∘ τ = pairTuple m A B := by
      ext j r c
      simp only [Function.comp_apply, pairTuple]
      by_cases h0 : j.val < k - 1
      · have hτ : τ j = (⟨j.val, by omega⟩ : Fin n).succ.succ := by
          apply Fin.ext; simp [τ, h0]
        rw [hτ]
        rcases hcase with ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ <;>
        · have hj : j.val < m.val := by omega
          simp only [tuple2, cons2, Fin.cons_succ, C, h0, hj, ↓reduceIte]
      · by_cases h1 : j.val = k - 1
        · have hτ : τ j = 0 := by apply Fin.ext; simp [τ, h1]
          rw [hτ]
          rcases hcase with ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩
          · have hj : j.val < m.val := by omega
            simp [tuple2, cons2, hj]
          · have hj : j.val < m.val := by omega
            simp [tuple2, cons2, hj]
          · have hj : ¬ j.val < m.val := by omega
            simp [tuple2, cons2, hj]
        · by_cases h2 : j.val = k
          · have hτ : τ j = 1 := by
              apply Fin.ext
              have hlt : ¬ k < k - 1 := by omega
              have hne : k ≠ k - 1 := by omega
              simp [τ, h2, hlt, hne]
            rw [hτ]
            rcases hcase with ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩
            · have hj : j.val < m.val := by omega
              simp [tuple2, cons2, hj]
            · have hj : ¬ j.val < m.val := by omega
              simp [tuple2, cons2, hj]
            · have hj : ¬ j.val < m.val := by omega
              simp [tuple2, cons2, hj]
          · have hτ : τ j = (⟨j.val - 2, by omega⟩ : Fin n).succ.succ := by
              apply Fin.ext
              simp only [τ, h0, h1, h2, ↓reduceDIte, Equiv.coe_fn_mk, Fin.val_succ]
              omega
            rw [hτ]
            have hnot : ¬ j.val - 2 < k - 1 := by omega
            rcases hcase with ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ <;>
            · have hj : ¬ j.val < m.val := by omega
              simp only [tuple2, cons2, Fin.cons_succ, C, hnot, hj, ↓reduceIte]
    unfold mixedDiscCoeff
    rw [← hcomp, mixedDisc_comp_perm]
  rw [hperm_eq ⟨k - 1, by omega⟩ B B (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)),
    hperm_eq ⟨k + 1, by omega⟩ A A (Or.inl ⟨rfl, rfl, rfl⟩),
    hperm_eq ⟨k, by omega⟩ A B (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
    mul_comm]
  exact alexandrov_mixed_discriminant_ineq_posSemidef hA.1 hB hC

/-- From log-concavity of `d_k = D(A^k, B^{n-k})`, each coefficient satisfies
`d_n^k * d_0^(n - k) ≤ d_k^n`. -/
lemma mixedDiscCoeff_pow_ge {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef) (k : Fin (n + 1)) :
    A.det ^ k.val * B.det ^ (n - k.val) ≤ mixedDiscCoeff A B k ^ n := by
  cases n with
  | zero =>
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hk0; simp
  | succ m =>
    cases m with
    | zero =>
      fin_cases k
      · simp [mixedDiscCoeff_zero]
      · change A.det ^ 1 * B.det ^ (1 - 1) ≤ mixedDiscCoeff A B (Fin.last 1) ^ 1
        rw [mixedDiscCoeff_last]; simp
    | succ r =>
      let d : Fin (r + 3) → ℝ := mixedDiscCoeff A B
      have hd_pos : ∀ j : Fin (r + 3), 0 < d j := fun j =>
        mixedDisc_pos_of_posDef _ fun i => by
          dsimp only [pairTuple]; split_ifs <;> assumption
      have hlog : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj2 : j + 1 ≤ r + 2) →
          d ⟨j - 1, by omega⟩ * d ⟨j + 1, by omega⟩ ≤ d ⟨j, by omega⟩ ^ 2 := fun j hj1 hj2 =>
        mixedDisc_log_concave hA.posSemidef hB.posSemidef j hj1 hj2
      -- Ratios `ratio j = d (j + 1) / d j` are antitone
      let ratio : Fin (r + 2) → ℝ := fun j => d ⟨j.val + 1, by omega⟩ / d ⟨j.val, by omega⟩
      have hratio_pos : ∀ j : Fin (r + 2), 0 < ratio j := fun j =>
        div_pos (hd_pos _) (hd_pos _)
      have hratio_anti : ∀ i j : Fin (r + 2), i.val ≤ j.val → ratio j ≤ ratio i := by
        intro i j hij
        have hstep : ∀ t : ℕ, (ht : t + 1 < r + 2) →
            ratio ⟨t + 1, ht⟩ ≤ ratio ⟨t, by omega⟩ := by
          intro t ht
          dsimp only [ratio]
          rw [div_le_div_iff₀ (hd_pos _) (hd_pos _)]
          have h := hlog (t + 1) (by omega) (by omega)
          have h1 : d ⟨t, by omega⟩ * d ⟨t + 2, by omega⟩ ≤ d ⟨t + 1, by omega⟩ ^ 2 := by
            simpa using h
          nlinarith
        have hind : ∀ len : ℕ, ∀ s : ℕ, (hs : s + len < r + 2) →
            ratio ⟨s + len, hs⟩ ≤ ratio ⟨s, by omega⟩ := by
          intro len
          induction len with
          | zero => intro s hs; exact le_rfl
          | succ l ih =>
            intro s hs
            exact le_trans (hstep (s + l) hs) (ih s (by omega))
        have hlen := hind (j.val - i.val) i.val (by omega)
        have heq1 : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (r + 2)) = j :=
          Fin.ext (Nat.add_sub_of_le hij)
        have heq2 : (⟨i.val, by omega⟩ : Fin (r + 2)) = i := Fin.ext rfl
        rwa [heq1, heq2] at hlen
      -- Handle endpoints k = 0 and k = r + 2
      by_cases hk0 : k.val = 0
      · have hk : k = 0 := Fin.ext hk0
        rw [hk, mixedDiscCoeff_zero]; simp
      · by_cases hkn : k.val = r + 2
        · have hk : k = Fin.last (r + 2) := Fin.ext hkn
          rw [hk, mixedDiscCoeff_last]; simp
        · -- Interior case 1 ≤ k.val ≤ r + 1
          have htele_left : ∀ m : ℕ, (hm : m ≤ r + 2) →
              d ⟨m, by omega⟩ / d 0 =
                ∏ j ∈ Finset.range m, if h : j < r + 2 then ratio ⟨j, h⟩ else 1 := by
            intro m
            induction m with
            | zero =>
              intro _
              simp [div_self (ne_of_gt (hd_pos 0))]
            | succ t ih =>
              intro ht
              rw [Finset.prod_range_succ, ← ih (by omega)]
              simp only [show t < r + 2 by omega, ↓reduceDIte]
              dsimp only [ratio]
              have hd0 : d 0 ≠ 0 := ne_of_gt (hd_pos 0)
              have hdt : d ⟨t, by omega⟩ ≠ 0 := ne_of_gt (hd_pos _)
              field_simp [hd0, hdt]
          have htele_right : ∀ m : ℕ, (hm : m ≤ r + 2) →
              d (Fin.last (r + 2)) / d ⟨m, by omega⟩ =
                ∏ j ∈ Finset.Ico m (r + 2), (if h : j < r + 2 then ratio ⟨j, h⟩ else 1) := by
            intro m hm
            have hfull := htele_left (r + 2) le_rfl
            have hpart := htele_left m hm
            have hsplit : Finset.range (r + 2) = Finset.range m ∪ Finset.Ico m (r + 2) := by
              ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
            have hdisj : Disjoint (Finset.range m) (Finset.Ico m (r + 2)) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
            rw [hsplit, Finset.prod_union hdisj, ← hpart] at hfull
            have hd0 : d 0 ≠ 0 := ne_of_gt (hd_pos 0)
            have hdm : d ⟨m, by omega⟩ ≠ 0 := ne_of_gt (hd_pos _)
            have hlast : (⟨r + 2, by omega⟩ : Fin (r + 3)) = Fin.last (r + 2) := Fin.ext rfl
            rw [hlast] at hfull
            field_simp [hd0, hdm] at hfull ⊢
            linarith
          have hprod_le : ∀ {s : Finset ℕ} {f g : ℕ → ℝ},
              (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ g j) →
              ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
            intro s f g hf hfg
            induction s using Finset.induction_on with
            | empty => simp
            | insert a t ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
                (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
                    (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
                (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj))
                (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))
          let r_mid : ℝ := ratio ⟨k.val - 1, by omega⟩
          have hr_mid_pos : 0 < r_mid := hratio_pos _
          have hleft_ge : r_mid ^ k.val ≤ d k / d 0 := by
            have h := htele_left k.val (by omega)
            have hk_eq : (⟨k.val, by omega⟩ : Fin (r + 3)) = k := Fin.ext rfl
            rw [hk_eq] at h
            rw [h]
            calc r_mid ^ k.val
                = ∏ _j ∈ Finset.range k.val, r_mid := by simp
              _ ≤ ∏ j ∈ Finset.range k.val, (if h : j < r + 2 then ratio ⟨j, h⟩ else 1) := by
                  refine hprod_le (fun _ _ => le_of_lt hr_mid_pos) fun j hj => ?_
                  have hj_lt : j < k.val := Finset.mem_range.mp hj
                  simp only [show j < r + 2 by omega, ↓reduceDIte]
                  exact hratio_anti ⟨j, by omega⟩ ⟨k.val - 1, by omega⟩ (by dsimp; omega)
          have hright_le : d (Fin.last (r + 2)) / d k ≤ r_mid ^ (r + 2 - k.val) := by
            have h := htele_right k.val (by omega)
            have hk_eq : (⟨k.val, by omega⟩ : Fin (r + 3)) = k := Fin.ext rfl
            rw [hk_eq] at h
            rw [h]
            calc ∏ j ∈ Finset.Ico k.val (r + 2), (if h : j < r + 2 then ratio ⟨j, h⟩ else 1)
                ≤ ∏ _j ∈ Finset.Ico k.val (r + 2), r_mid := by
                  refine hprod_le ?_ fun j hj => ?_
                  · intro j hj
                    have hj_lt : j < r + 2 := (Finset.mem_Ico.mp hj).2
                    simp only [hj_lt, ↓reduceDIte]
                    exact le_of_lt (hratio_pos _)
                  · have hj1 : k.val ≤ j := (Finset.mem_Ico.mp hj).1
                    have hj2 : j < r + 2 := (Finset.mem_Ico.mp hj).2
                    simp only [hj2, ↓reduceDIte]
                    exact hratio_anti ⟨k.val - 1, by omega⟩ ⟨j, hj2⟩ (by dsimp; omega)
              _ = r_mid ^ (r + 2 - k.val) := by simp [Nat.card_Ico]
          have h1 : (r_mid ^ k.val) ^ (r + 2 - k.val) ≤ (d k / d 0) ^ (r + 2 - k.val) :=
            pow_le_pow_left₀ (by positivity) hleft_ge _
          have h2 : (d (Fin.last (r + 2)) / d k) ^ k.val ≤ (r_mid ^ (r + 2 - k.val)) ^ k.val :=
            pow_le_pow_left₀ (div_nonneg (le_of_lt (hd_pos _)) (le_of_lt (hd_pos _))) hright_le _
          have hpow_eq : (r_mid ^ (r + 2 - k.val)) ^ k.val = (r_mid ^ k.val) ^ (r + 2 - k.val) := by
            rw [← pow_mul, ← pow_mul, mul_comm]
          have hchain : (d (Fin.last (r + 2)) / d k) ^ k.val ≤ (d k / d 0) ^ (r + 2 - k.val) :=
            le_trans h2 (hpow_eq ▸ h1)
          rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos (hd_pos k) _) (pow_pos (hd_pos 0) _)] at hchain
          have hdk_pow : d k ^ (r + 2 - k.val) * d k ^ k.val = d k ^ (r + 2) := by
            rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)]
          have h0 : d 0 = B.det := mixedDiscCoeff_zero A B
          have hlast : d (Fin.last (r + 2)) = A.det := mixedDiscCoeff_last A B
          rw [h0, hlast, hdk_pow] at hchain
          exact hchain

/-- **Minkowski Determinant / Brunn–Minkowski Inequality for Positive-Definite Matrices:**
For any `n ≥ 1` and symmetric positive-definite `n × n` real matrices `A, B`:
`(det A)^(1/n) + (det B)^(1/n) ≤ (det (A + B))^(1/n)`. -/
theorem minkowski_det_ineq {n : ℕ} (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    A.det ^ (1 / (n : ℝ)) + B.det ^ (1 / (n : ℝ)) ≤ (A + B).det ^ (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA_det : 0 < A.det := hA.det_pos
  have hB_det : 0 < B.det := hB.det_pos
  let a : ℝ := A.det ^ (1 / (n : ℝ))
  let b : ℝ := B.det ^ (1 / (n : ℝ))
  have ha_nn : 0 ≤ a := Real.rpow_nonneg (le_of_lt hA_det) _
  have hb_nn : 0 ≤ b := Real.rpow_nonneg (le_of_lt hB_det) _
  have hterm : ∀ k : Fin (n + 1), a ^ k.val * b ^ (n - k.val) ≤ mixedDiscCoeff A B k := by
    intro k
    have hdk_nn : 0 ≤ mixedDiscCoeff A B k :=
      le_of_lt (mixedDisc_pos_of_posDef _ fun j => by dsimp only [pairTuple]; split_ifs <;> assumption)
    have hpow : (a ^ k.val * b ^ (n - k.val)) ^ n ≤ mixedDiscCoeff A B k ^ n := by
      have ha_pow : a ^ n = A.det := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hA_det),
          one_div_mul_cancel (ne_of_gt hn_pos), Real.rpow_one]
      have hb_pow : b ^ n = B.det := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hB_det),
          one_div_mul_cancel (ne_of_gt hn_pos), Real.rpow_one]
      calc (a ^ k.val * b ^ (n - k.val)) ^ n
          = (a ^ n) ^ k.val * (b ^ n) ^ (n - k.val) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k.val n, mul_comm (n - k.val) n,
                pow_mul, pow_mul]
        _ = A.det ^ k.val * B.det ^ (n - k.val) := by rw [ha_pow, hb_pow]
        _ ≤ mixedDiscCoeff A B k ^ n := mixedDiscCoeff_pow_ge hA hB k
    exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt hn) hdk_nn hpow
  have hexp : (A + B).det = ∑ k : Fin (n + 1), (n.choose k.val : ℝ) * mixedDiscCoeff A B k := by
    have h := det_smul_add_smul 1 1 A B
    simpa using h
  have hsum_ge : (a + b) ^ n ≤ (A + B).det := by
    rw [hexp, add_pow, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm (a ^ k.val * b ^ (n - k.val))]
    exact mul_le_mul_of_nonneg_left (hterm k) (Nat.cast_nonneg _)
  have hfinal := Real.rpow_le_rpow (pow_nonneg (add_nonneg ha_nn hb_nn) n) hsum_ge
    (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  have hlhs : ((a + b) ^ n) ^ (1 / (n : ℝ)) = a + b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg ha_nn hb_nn),
      mul_one_div_cancel (ne_of_gt hn_pos), Real.rpow_one]
  rwa [hlhs] at hfinal

/-- **Minkowski Determinant Inequality for Positive-Semidefinite Matrices:**
`(det A)^(1/n) + (det B)^(1/n) ≤ (det (A + B))^(1/n)` for any `n ≥ 1` and `A, B` positive
semidefinite. -/
theorem minkowski_det_ineq_posSemidef {n : ℕ} (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det ^ (1 / (n : ℝ)) + B.det ^ (1 / (n : ℝ)) ≤ (A + B).det ^ (1 / (n : ℝ)) := by
  have hpow_cont : Continuous (fun x : ℝ => x ^ (1 / (n : ℝ))) :=
    Real.continuous_rpow_const (by positivity)
  have hε : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hAε : Continuous (fun ε : ℝ => (A + ε • 1).det ^ (1 / (n : ℝ))) :=
    hpow_cont.comp ((continuous_const.add (continuous_id.smul continuous_const)).matrix_det)
  have hBε : Continuous (fun ε : ℝ => (B + ε • 1).det ^ (1 / (n : ℝ))) :=
    hpow_cont.comp ((continuous_const.add (continuous_id.smul continuous_const)).matrix_det)
  have hABε : Continuous (fun ε : ℝ => ((A + ε • 1) + (B + ε • 1)).det ^ (1 / (n : ℝ))) :=
    hpow_cont.comp (((continuous_const.add (continuous_id.smul continuous_const)).add
      (continuous_const.add (continuous_id.smul continuous_const))).matrix_det)
  have htend_lhs : Tendsto (fun m : ℕ =>
      (A + (1 / ((m : ℝ) + 1)) • 1).det ^ (1 / (n : ℝ)) +
        (B + (1 / ((m : ℝ) + 1)) • 1).det ^ (1 / (n : ℝ)))
      atTop (nhds (A.det ^ (1 / (n : ℝ)) + B.det ^ (1 / (n : ℝ)))) := by
    simpa [Function.comp_def] using ((hAε.add hBε).tendsto 0).comp hε
  have htend_rhs : Tendsto (fun m : ℕ =>
      ((A + (1 / ((m : ℝ) + 1)) • 1) + (B + (1 / ((m : ℝ) + 1)) • 1)).det ^ (1 / (n : ℝ)))
      atTop (nhds ((A + B).det ^ (1 / (n : ℝ)))) := by
    simpa [Function.comp_def] using (hABε.tendsto 0).comp hε
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall fun m =>
    minkowski_det_ineq hn (posDef_add_smul_one hA (by positivity))
      (posDef_add_smul_one hB (by positivity)))

/-- **Monotonicity of Mixed Discriminants in the Loewner Order:**
If `B - A` is positive semidefinite and `C₁, …, Cₙ` are positive semidefinite, then
`D(A, C₁, …, Cₙ) ≤ D(B, C₁, …, Cₙ)`. -/
theorem mixedDisc_mono {n : ℕ}
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {C : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hAB : (B - A).PosSemidef) (hC : ∀ k, (C k).PosSemidef) :
    mixedDisc (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) A C) ≤
      mixedDisc (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) B C) := by
  have hdiff : mixedDisc (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) B C) -
      mixedDisc (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) A C) =
      mixedDisc (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (B - A) C) := by
    have h1 : Function.update
        (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) A C) 0 (B - A) =
        Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (B - A) C := by
      ext k i j; refine Fin.cases ?_ ?_ k <;> simp [Fin.succ_ne_zero]
    have h2 : Function.update
        (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) A C) 0 B =
        Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) B C := by
      ext k i j; refine Fin.cases ?_ ?_ k <;> simp [Fin.succ_ne_zero]
    have h3 : Function.update
        (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) A C) 0 A =
        Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) A C := by
      ext k i j; refine Fin.cases ?_ ?_ k <;> simp [Fin.succ_ne_zero]
    rw [← h1, mixedDisc_update_sub, h2, h3]
  have hnn : 0 ≤ mixedDisc (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (B - A) C) := by
    apply mixedDisc_nonneg_of_posSemidef
    intro k
    refine Fin.cases hAB (fun m => hC m) k
  linarith

/-- **Strict Monotonicity of Mixed Discriminants in the Loewner Order:**
If `B - A` is positive definite and `C₁, …, Cₙ` are positive definite, then
`D(A, C₁, …, Cₙ) < D(B, C₁, …, Cₙ)`. -/
theorem mixedDisc_strictMono {n : ℕ}
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {C : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hAB : (B - A).PosDef) (hC : ∀ k, (C k).PosDef) :
    mixedDisc (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) A C) <
      mixedDisc (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) B C) := by
  have hdiff : mixedDisc (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) B C) -
      mixedDisc (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) A C) =
      mixedDisc (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (B - A) C) := by
    have h1 : Function.update
        (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) A C) 0 (B - A) =
        Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (B - A) C := by
      ext k i j; refine Fin.cases ?_ ?_ k <;> simp [Fin.succ_ne_zero]
    have h2 : Function.update
        (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) A C) 0 B =
        Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) B C := by
      ext k i j; refine Fin.cases ?_ ?_ k <;> simp [Fin.succ_ne_zero]
    have h3 : Function.update
        (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) A C) 0 A =
        Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) A C := by
      ext k i j; refine Fin.cases ?_ ?_ k <;> simp [Fin.succ_ne_zero]
    rw [← h1, mixedDisc_update_sub, h2, h3]
  have hpos : 0 < mixedDisc (Fin.cons (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (B - A) C) := by
    apply mixedDisc_pos_of_posDef
    intro k
    refine Fin.cases hAB (fun m => hC m) k
  linarith

end SovietLean.Alexandrov1938
