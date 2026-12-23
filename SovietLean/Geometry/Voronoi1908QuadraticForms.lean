module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Invertible
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Compactness.Compact

/-!
# G. F. Voronoi (1908), *New Applications of Continuous Parameters to the Theory of Quadratic Forms*

Entry: `entries/geometry/1908-voronoi-quadratic-forms/`.

Original French memoirs: G. F. Voronoi,
*"Nouvelles applications des paramètres continus à la théorie des formes quadratiques.
Premier mémoire. Sur quelques propriétés des formes quadratiques positives parfaites"*,
*Journal für die reine und angewandte Mathematik* (Crelle) **133** (1908), 97–178; and
*"Deuxième mémoire. Recherches sur les paralléloèdres primitifs"*,
*Journal für die reine und angewandte Mathematik* (Crelle) **134** (1908), 198–287.

In these two monumental 1908 memoirs, Georgy Feodosyevich Voronoi (1868–1908) introduced the
**Voronoi cell** (Dirichlet–Voronoi domain) in arbitrary dimension and proved **Voronoi's Theorem**,
the fundamental characterization of **extreme** (locally densest lattice sphere-packing)
positive-definite quadratic forms as precisely those forms that are both **perfect** and
**eutactic**.

## Main results formalized

1. **Voronoi Cells of Point Sets and Lattices (1908, Deuxième Mémoire):**
   * `voronoiCell`: the closed Voronoi cell `{ x | ∀ q ∈ S, ‖x - p‖ ≤ ‖x - q‖ }`.
   * `voronoiCell_eq_iInter_halfSpace`: exact bisector half-space intersection
     `⋂ q ∈ S, { x | ⟪x - (1 / 2) • (p + q), q - p⟫_ℝ ≤ 0 }`.
   * `voronoiCell_isClosed`, `voronoiCell_convex`, `mem_voronoiCell_self`.
   * `voronoiCell_disjoint_interior`: distinct sites in `S` have disjoint Voronoi interiors.
   * `voronoiCell_cover_of_finite`: the Voronoi cells of a nonempty finite set cover the whole space.
   * `voronoiCell_addSubgroup_translate`, `voronoiCell_addSubgroup_neg`: translation covariance and
     central symmetry of lattice Voronoi cells.
2. **Positive-Definite Quadratic Forms, Arithmetic Minimum, and Hermite's Invariant (Premier Mémoire):**
   * `quadForm`, `finite_quadForm_le`: finiteness of integer sublevel sets `{ v ∈ ℤⁿ | vᵀ A v ≤ R }`.
   * `arithmeticMin`, `exists_arithmeticMin`: existence and strict positivity of the arithmetic
     minimum `μ(A) = min_{v ∈ ℤⁿ \ {0}} vᵀ A v`.
   * `minimalVectors`, `minimalVectors_finite`, `minimalVectors_nonempty`: finiteness and
     nonemptiness of the set of minimal vectors `M(A)`.
   * `hermiteInvariant`, `hermiteInvariant_pos`, `hermiteInvariant_smul`: Hermite's invariant
     `γ(A) = μ(A) / (det A)^(1/n)` and its scale invariance.
   * `IsExtreme`, `IsStrictlyExtreme`: local maxima of `γ(A)` in the open cone of symmetric
     positive-definite matrices.
3. **Determinant Calculus and Strict Concavity of `log det`:**
   * `hasDerivAt_det_add_smul`: Jacobi's formula
     `d/dt|_{t=0} det(A + t H) = det(A) tr(A⁻¹ H)`.
   * `log_det_strictly_concave`: strict concavity
     `log det(A + t H) < log det(A) + t tr(A⁻¹ H)` for symmetric `H ≠ 0`, `t ≠ 0`.
4. **Voronoi Perfection, Eutaxy, and Voronoi's 1908 Theorem:**
   * `rankOne`, `IsPerfect`, `IsEutactic`, `isEutactic_iff_trace`.
   * `voronoi_perfect_eutactic_implies_strictly_extreme`,
     `voronoi_perfect_eutactic_implies_extreme`: sufficiency (perfect ∧ eutactic ⇒ strictly extreme).
   * `voronoi_extreme_implies_perfect`, `voronoi_extreme_implies_eutactic`,
     `voronoi_extreme_implies_perfect_and_eutactic`: necessity via Hahn–Banach / Stiemke separation
     and strict concavity of `log det`.
   * `voronoi_theorem`: full equivalence `IsExtreme A ↔ IsPerfect A ∧ IsEutactic A`.
5. **Explicit Verification of the Hexagonal Lattice Form `A₂ = !![2, 1; 1, 2]`:**
   * `hexagonalA2_posDef`, `hexagonalA2_arithmeticMin`, `hexagonalA2_minimalVectors`,
     `hexagonalA2_isPerfect`, `hexagonalA2_isEutactic`, `hexagonalA2_hermiteInvariant`,
     `hexagonalA2_isExtreme`.
-/

@[expose] public section

namespace SovietLean.Voronoi1908

open scoped Matrix BigOperators InnerProductSpace
open Matrix Filter Topology

/-! ### Section 1: Voronoi Cells of Point Sets and Lattices (1908, Deuxième Mémoire) -/

section VoronoiCellsNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- The **Voronoi cell** (Dirichlet–Voronoi domain) of a site `p` with respect to a point set `S`
in a normed space `E`: the set of points at least as close to `p` as to every `q ∈ S`. -/
def voronoiCell (S : Set E) (p : E) : Set E :=
  { x : E | ∀ q ∈ S, ‖x - p‖ ≤ ‖x - q‖ }

/-- Every Voronoi cell is a closed set. -/
theorem voronoiCell_isClosed (S : Set E) (p : E) : IsClosed (voronoiCell S p) := by
  have heq : voronoiCell S p = ⋂ q ∈ S, { x : E | ‖x - p‖ ≤ ‖x - q‖ } := by
    ext x; simp [voronoiCell]
  rw [heq]
  refine isClosed_biInter fun q _ => ?_
  exact isClosed_le (continuous_id.sub continuous_const).norm
    (continuous_id.sub continuous_const).norm

/-- Every site belongs to its own Voronoi cell. -/
theorem mem_voronoiCell_self (S : Set E) (p : E) : p ∈ voronoiCell S p := by
  intro q _
  simp

/-- **Finite Covering Property:**
For any nonempty finite set of sites `S : Finset E`, the union of their Voronoi cells covers the
entire space `E`. -/
theorem voronoiCell_cover_of_finite (S : Finset E) (hS : S.Nonempty) :
    ⋃ p ∈ (S : Set E), voronoiCell (S : Set E) p = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases S.exists_min_image (fun q : E => ‖x - q‖) hS with ⟨p, hpS, hpmin⟩
  exact ⟨p, hpS, fun q hq => hpmin q hq⟩

/-- **Lattice Translation Covariance:**
For an additive subgroup `Λ : AddSubgroup E` and any `v ∈ Λ`, the Voronoi cell at `v` is the
translate by `+ v` of the Voronoi cell at the origin `0`. -/
theorem voronoiCell_addSubgroup_translate (Λ : AddSubgroup E) {v : E} (hv : v ∈ Λ) :
    voronoiCell (Λ : Set E) v = (fun x => x + v) '' voronoiCell (Λ : Set E) 0 := by
  ext y
  constructor
  · intro hy
    refine ⟨y - v, ?_, sub_add_cancel y v⟩
    intro q hq
    have hqv : q + v ∈ (Λ : Set E) := Λ.add_mem hq hv
    have h := hy (q + v) hqv
    have h1 : y - v - 0 = y - v := sub_zero _
    have h2 : y - v - q = y - (q + v) := by abel
    rwa [h1, h2]
  · rintro ⟨x, hx, rfl⟩ q hq
    have hqv : q - v ∈ (Λ : Set E) := Λ.sub_mem hq hv
    have h := hx (q - v) hqv
    have h1 : x + v - v = x - 0 := by abel
    have h2 : x + v - q = x - (q - v) := by abel
    rwa [h1, h2]

/-- **Central Symmetry of Lattice Voronoi Cells:**
The Voronoi cell of the origin in an additive subgroup `Λ` is centrally symmetric
(`x ∈ V(0) ↔ -x ∈ V(0)`). -/
theorem voronoiCell_addSubgroup_neg (Λ : AddSubgroup E) (x : E) :
    x ∈ voronoiCell (Λ : Set E) 0 ↔ -x ∈ voronoiCell (Λ : Set E) 0 := by
  constructor
  · intro hx q hq
    have hnegq : -q ∈ (Λ : Set E) := Λ.neg_mem hq
    have h := hx (-q) hnegq
    have h1 : ‖-x - 0‖ = ‖x - 0‖ := by simp
    have h2 : ‖-x - q‖ = ‖x - (-q)‖ := by
      rw [show -x - q = -(x - (-q)) by abel, norm_neg]
    rwa [h1, h2]
  · intro hx q hq
    have hnegq : -q ∈ (Λ : Set E) := Λ.neg_mem hq
    have h := hx (-q) hnegq
    have h1 : ‖-x - 0‖ = ‖x - 0‖ := by simp
    have h2 : ‖-x - (-q)‖ = ‖x - q‖ := by
      rw [show -x - (-q) = -(x - q) by abel, norm_neg]
    rwa [h1, h2] at h

end VoronoiCellsNormed

section VoronoiCellsInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sub_le_iff_inner_nonpos (x p q : E) :
    ‖x - p‖ ≤ ‖x - q‖ ↔ ⟪x - (1 / 2 : ℝ) • (p + q), q - p⟫_ℝ ≤ 0 := by
  have hsq : ‖x - p‖ ≤ ‖x - q‖ ↔ ‖x - p‖ ^ 2 ≤ ‖x - q‖ ^ 2 := by
    constructor
    · intro h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    · intro h
      nlinarith [norm_nonneg (x - p), norm_nonneg (x - q)]
  rw [hsq, ← sub_nonpos]
  have hid :
      ‖x - p‖ ^ 2 - ‖x - q‖ ^ 2 = 2 * ⟪x - (1 / 2 : ℝ) • (p + q), q - p⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq (x - p), ← real_inner_self_eq_norm_sq (x - q)]
    have h1 : ⟪x - p, x - p⟫_ℝ - ⟪x - q, x - q⟫_ℝ =
        ⟪(x - p) + (x - q), (x - p) - (x - q)⟫_ℝ := by
      have hgen : ∀ u v : E, ⟪u, u⟫_ℝ - ⟪v, v⟫_ℝ = ⟪u + v, u - v⟫_ℝ := by
        intro u v
        rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm v u]
        ring
      exact hgen (x - p) (x - q)
    rw [h1]
    have hsum : (x - p) + (x - q) = (2 : ℝ) • (x - (1 / 2 : ℝ) • (p + q)) := by
      rw [smul_sub, smul_smul]
      norm_num
      module
    have hdiff : (x - p) - (x - q) = q - p := by abel
    rw [hsum, hdiff, real_inner_smul_left]
  rw [hid]
  constructor <;> intro h <;> linarith

/-- **Bisector Half-Space Characterization (Voronoi 1908, Deuxième Mémoire):**
The Voronoi cell `voronoiCell S p` is the intersection over all `q ∈ S` of the closed affine
half-spaces bounded by the perpendicular bisectors of `p` and `q`. -/
theorem voronoiCell_eq_iInter_halfSpace (S : Set E) (p : E) :
    voronoiCell S p =
      ⋂ q ∈ S, { x : E | ⟪x - (1 / 2 : ℝ) • (p + q), q - p⟫_ℝ ≤ 0 } := by
  ext x
  simp only [voronoiCell, Set.mem_ofPred_eq, Set.mem_iInter, norm_sub_le_iff_inner_nonpos]

/-- Every Voronoi cell is convex. -/
theorem voronoiCell_convex (S : Set E) (p : E) : Convex ℝ (voronoiCell S p) := by
  rw [voronoiCell_eq_iInter_halfSpace]
  refine convex_iInter fun q => convex_iInter fun _ => ?_
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hcomb :
      a • x + b • y - (1 / 2 : ℝ) • (p + q) =
        a • (x - (1 / 2 : ℝ) • (p + q)) + b • (y - (1 / 2 : ℝ) • (p + q)) := by
    have h1 : (1 : ℝ) • ((1 / 2 : ℝ) • (p + q)) =
        (a + b) • ((1 / 2 : ℝ) • (p + q)) := by rw [hab]
    rw [one_smul, add_smul] at h1
    rw [smul_sub, smul_sub]
    calc a • x + b • y - (1 / 2 : ℝ) • (p + q)
        = a • x + b • y - (a • ((1 / 2 : ℝ) • (p + q)) + b • ((1 / 2 : ℝ) • (p + q))) := by
            rw [← h1]
      _ = a • x - a • ((1 / 2 : ℝ) • (p + q)) + (b • y - b • ((1 / 2 : ℝ) • (p + q))) := by
            abel
  rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith

/-- **Disjointness of Voronoi Interiors:**
For any two distinct sites `p ≠ q` in `S`, the interiors of their Voronoi cells are disjoint. -/
theorem voronoiCell_disjoint_interior {S : Set E} {p q : E}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    Disjoint (interior (voronoiCell S p)) (interior (voronoiCell S q)) := by
  rw [Set.disjoint_left]
  intro x hxp hxq
  have hxp_mem : x ∈ voronoiCell S p := interior_subset hxp
  have hxq_mem : x ∈ voronoiCell S q := interior_subset hxq
  have hle1 : ‖x - p‖ ≤ ‖x - q‖ := hxp_mem q hq
  have hle2 : ‖x - q‖ ≤ ‖x - p‖ := hxq_mem p hp
  have hinner0 : ⟪x - (1 / 2 : ℝ) • (p + q), q - p⟫_ℝ = 0 := by
    have h1 := (norm_sub_le_iff_inner_nonpos x p q).mp hle1
    have h2 := (norm_sub_le_iff_inner_nonpos x q p).mp hle2
    have hsym : ⟪x - (1 / 2 : ℝ) • (q + p), p - q⟫_ℝ =
        -⟪x - (1 / 2 : ℝ) • (p + q), q - p⟫_ℝ := by
      rw [add_comm q p, show p - q = -(q - p) by abel, inner_neg_right]
    linarith
  have hopen : IsOpen (interior (voronoiCell S p)) := isOpen_interior
  rcases Metric.isOpen_iff.mp hopen x hxp with ⟨r, hr, hball⟩
  have hqp_ne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr hqp_ne
  let t : ℝ := r / (2 * ‖q - p‖)
  have ht_pos : 0 < t := by positivity
  let y : E := x + t • (q - p)
  have hy_ball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - x = t • (q - p) := by simp [y]
    rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
    have hcalc : t * ‖q - p‖ = r / 2 := by
      dsimp [t]
      field_simp [ne_of_gt hqp_pos]
    rw [hcalc]
    linarith
  have hy_mem : y ∈ voronoiCell S p := interior_subset (hball hy_ball)
  have hy_le : ⟪y - (1 / 2 : ℝ) • (p + q), q - p⟫_ℝ ≤ 0 :=
    (norm_sub_le_iff_inner_nonpos y p q).mp (hy_mem q hq)
  have hy_val : ⟪y - (1 / 2 : ℝ) • (p + q), q - p⟫_ℝ = t * ‖q - p‖ ^ 2 := by
    have hrew : y - (1 / 2 : ℝ) • (p + q) =
        (x - (1 / 2 : ℝ) • (p + q)) + t • (q - p) := by
      simp only [y]; abel
    rw [hrew, inner_add_left, real_inner_smul_left, hinner0, zero_add,
      real_inner_self_eq_norm_sq]
  have hpos : 0 < t * ‖q - p‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hqp_pos)
  linarith

end VoronoiCellsInner

/-! ### Section 2: Real Positive-Definite Matrices, Arithmetic Minimum, and Hermite's Invariant -/

section QuadraticForms

private lemma real_isHermitian_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : Aᵀ = A := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq

private lemma posDef_dotProduct_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (A *ᵥ x) := by
  simpa using hA.dotProduct_mulVec_pos hx

private lemma posDef_smul_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {c : ℝ} (hc : 0 < c) : (c • A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · change (c • A)ᴴ = c • A
    rw [Matrix.conjTranspose_smul, star_trivial, hA.1.eq]
  · simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hc (posDef_dotProduct_pos hA hx)

private lemma exists_conj_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.det ≠ 0 ∧ Pᵀ * A * P = 1 := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i))⁻¹)
  let P : Matrix (Fin n) (Fin n) ℝ := U * D
  have hU_ortho : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hA.1.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hA_spec : A = U * Matrix.diagonal hA.1.eigenvalues * Uᵀ := by
    have h := hA.1.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using h
  have hP_conj : Pᵀ * A * P = 1 := by
    have hDt : Dᵀ = D := Matrix.diagonal_transpose _
    calc Pᵀ * A * P
        = Dᵀ * Uᵀ * (U * Matrix.diagonal hA.1.eigenvalues * Uᵀ) * (U * D) := by
            simp only [P, Matrix.transpose_mul, hA_spec]
      _ = D * (Uᵀ * U) * Matrix.diagonal hA.1.eigenvalues * (Uᵀ * U) * D := by
            rw [hDt]; simp only [Matrix.mul_assoc]
      _ = D * Matrix.diagonal hA.1.eigenvalues * D := by
            rw [hU_ortho, Matrix.mul_one, Matrix.mul_one]
      _ = Matrix.diagonal (fun i =>
            (Real.sqrt (hA.1.eigenvalues i))⁻¹ * hA.1.eigenvalues i *
              (Real.sqrt (hA.1.eigenvalues i))⁻¹) := by
            simp only [D, Matrix.diagonal_mul_diagonal]
      _ = Matrix.diagonal (fun _ => (1 : ℝ)) := by
            congr 1; ext i
            have hpos : 0 < hA.1.eigenvalues i := hA.eigenvalues_pos i
            have hsq : Real.sqrt (hA.1.eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
            field_simp [hsq]
            exact (Real.sq_sqrt (le_of_lt hpos)).symm
      _ = 1 := by ext i j; simp [Matrix.one_apply, Matrix.diagonal]
  have hP_det : P.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hP_conj
    simp [Matrix.det_mul, h0] at h1
  exact ⟨P, hP_det, hP_conj⟩

private lemma posDef_conj {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hP : P.det ≠ 0) : (Pᵀ * A * P).PosDef := by
  have hinj : Function.Injective P.mulVec := by
    have hu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP)
    rcases hu with ⟨u, rfl⟩
    intro x y hxy
    have h := congrArg (fun v => (u⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) hxy
    simpa [Matrix.mulVec_mulVec] using h
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same hinj

private lemma isHermitian_conj {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (Pᵀ * A * P).IsHermitian := by
  have hAt : Aᵀ = A := real_isHermitian_transpose hA
  change (Pᵀ * A * P)ᴴ = Pᵀ * A * P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.transpose_mul, Matrix.mul_assoc, hAt]

private lemma posDef_det_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    0 < A.det := by
  rcases exists_conj_eq_one hA with ⟨P, hP_det, hP_conj⟩
  have h1 : (Pᵀ * A * P).det = 1 := by rw [hP_conj, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
  have hP2 : 0 < P.det ^ 2 := sq_pos_of_ne_zero hP_det
  have hmul : P.det ^ 2 * A.det = 1 := by linarith
  nlinarith

private lemma posDef_inv_eq_mul_transpose {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    (hP_det : P.det ≠ 0) (hP_conj : Pᵀ * A * P = 1) :
    A⁻¹ = P * Pᵀ := by
  have hPt_unit : IsUnit Pᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hP_det
  have hmul : A * (P * Pᵀ) = 1 := by
    rcases hPt_unit with ⟨u, hu⟩
    have h1 : (u : Matrix (Fin n) (Fin n) ℝ) * (A * (P * Pᵀ)) =
        (u : Matrix (Fin n) (Fin n) ℝ) * 1 := by
      rw [hu]
      calc Pᵀ * (A * (P * Pᵀ))
          = (Pᵀ * A * P) * Pᵀ := by simp only [Matrix.mul_assoc]
        _ = 1 * Pᵀ := by rw [hP_conj]
        _ = Pᵀ * 1 := by simp
    have h2 := congrArg (fun M => (u⁻¹ : Matrix (Fin n) (Fin n) ℝ) * M) h1
    simpa [Matrix.mul_assoc] using h2
  exact Matrix.inv_eq_right_inv hmul

private lemma posDef_inv_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A⁻¹.IsHermitian := by
  rcases exists_conj_eq_one hA with ⟨P, hP_det, hP_conj⟩
  rw [posDef_inv_eq_mul_transpose hP_det hP_conj]
  change (P * Pᵀ)ᴴ = P * Pᵀ
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma posDef_mul_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (ne_of_gt (posDef_det_pos hA)))

private lemma posDef_inv_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (ne_of_gt (posDef_det_pos hA)))

private lemma posDef_rayleigh_lower_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ c > 0, ∀ x : Fin n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  by_cases hne : Nonempty (Fin n)
  · have huniv : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
    let c : ℝ := Finset.univ.inf' huniv (fun i => hA.1.eigenvalues i)
    have hc_pos : 0 < c := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hA.eigenvalues_pos i
    refine ⟨c, hc_pos, fun x => ?_⟩
    let U : Matrix (Fin n) (Fin n) ℝ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let lam : Fin n → ℝ := hA.1.eigenvalues
    have hU_ortho : U * Uᵀ = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff).mp hA.1.eigenvectorUnitary.2
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hA_spec : A = U * Matrix.diagonal lam * Uᵀ := by
      have h := hA.1.spectral_theorem
      simpa [U, lam, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Unitary.conjStarAlgAut_apply] using h
    let y : Fin n → ℝ := Uᵀ *ᵥ x
    have hy_eq : y = x ᵥ* U := Matrix.mulVec_transpose U x
    have hy_norm : y ⬝ᵥ y = x ⬝ᵥ x := by
      calc y ⬝ᵥ y
          = (x ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ x) := by rw [← hy_eq]
        _ = x ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) := by rw [← Matrix.dotProduct_mulVec]
        _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ x := by rw [hU_ortho, Matrix.one_mulVec]
    have hquad : x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin n, lam i * (y i) ^ 2 := by
      calc x ⬝ᵥ (A *ᵥ x)
          = x ⬝ᵥ ((U * Matrix.diagonal lam * Uᵀ) *ᵥ x) := by rw [hA_spec]
        _ = x ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ y)) := by
            simp only [y, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = (x ᵥ* U) ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by rw [Matrix.dotProduct_mulVec]
        _ = y ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by rw [← Matrix.mulVec_transpose]
        _ = ∑ i : Fin n, lam i * (y i) ^ 2 := by
            simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
    rw [hquad, ← hy_norm]
    have hsum : c * (y ⬝ᵥ y) = ∑ i : Fin n, c * (y i) ^ 2 := by
      simp [dotProduct, Finset.mul_sum, sq]
    rw [hsum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
  · refine ⟨1, zero_lt_one, fun x => ?_⟩
    have : IsEmpty (Fin n) := not_nonempty_iff.mp hne
    simp [dotProduct]

private lemma sq_sum_le_card_mul_sum_sq_fin {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 =
      2 * ((n : ℝ) * ∑ i : Fin n, (f i) ^ 2 - (∑ i : Fin n, f i) ^ 2) := by
    have h1 : ∀ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 =
        (n : ℝ) * (f i) ^ 2 - (2 * f i) * (∑ j : Fin n, f j) + ∑ j : Fin n, (f j) ^ 2 := by
      intro i
      have hsq : ∀ j : Fin n, (f i - f j) ^ 2 = (f i) ^ 2 - (2 * f i) * f j + (f j) ^ 2 := by
        intro j; ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  linarith

private lemma abs_dotProduct_mulVec_le {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hH : ∀ i j, |H i j| ≤ δ) :
    |x ⬝ᵥ (H *ᵥ x)| ≤ δ * (n : ℝ) * (x ⬝ᵥ x) := by
  have h1 : |x ⬝ᵥ (H *ᵥ x)| ≤ ∑ i : Fin n, ∑ j : Fin n, δ * (|x i| * |x j|) := by
    calc |x ⬝ᵥ (H *ᵥ x)|
        = |∑ i : Fin n, ∑ j : Fin n, x i * (H i j * x j)| := by
            simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ ≤ ∑ i : Fin n, |∑ j : Fin n, x i * (H i j * x j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |x i * (H i j * x j)| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, δ * (|x i| * |x j|) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have := mul_le_mul_of_nonneg_right (hH i j)
              (mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j)))
            linarith
  have h2 : ∑ i : Fin n, ∑ j : Fin n, δ * (|x i| * |x j|) =
      δ * (∑ i : Fin n, |x i|) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hcs : (∑ i : Fin n, |x i|) ^ 2 ≤ (n : ℝ) * (x ⬝ᵥ x) := by
    have hsq := sq_sum_le_card_mul_sum_sq_fin (fun i => |x i|)
    simp only [sq_abs] at hsq
    have hdot : x ⬝ᵥ x = ∑ i : Fin n, (x i) ^ 2 := by simp [dotProduct, sq]
    rw [hdot]
    exact hsq
  calc |x ⬝ᵥ (H *ᵥ x)|
      ≤ δ * (∑ i : Fin n, |x i|) ^ 2 := by linarith
    _ ≤ δ * ((n : ℝ) * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hcs hδ
    _ = δ * (n : ℝ) * (x ⬝ᵥ x) := by ring

private lemma posDef_add_of_small {n : ℕ} {A H : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hH : H.IsHermitian) {c δ : ℝ} (hδ : 0 ≤ δ)
    (hray : ∀ x : Fin n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hbound : ∀ i j, |H i j| ≤ δ) (hsmall : δ * (n : ℝ) < c) :
    (A + H).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hA.1.add hH) fun x hx => ?_
  have hx_pos : 0 < x ⬝ᵥ x := by
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    rcases hex with ⟨i, hi⟩
    have hdot : x ⬝ᵥ x = ∑ j : Fin n, (x j) ^ 2 := by simp [dotProduct, sq]
    rw [hdot]
    exact Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have h1 : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := hray x
  have h2 : |x ⬝ᵥ (H *ᵥ x)| ≤ δ * (n : ℝ) * (x ⬝ᵥ x) := abs_dotProduct_mulVec_le H x hδ hbound
  have h3 : -(δ * (n : ℝ) * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (H *ᵥ x) := neg_le_of_abs_le h2
  have hstar : star x ⬝ᵥ ((A + H) *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (H *ᵥ x) := by
    simp [Matrix.add_mulVec, dotProduct_add]
  rw [hstar]
  nlinarith

/-- Evaluation of the quadratic form associated with a real `n × n` matrix `A` on an integer
lattice vector `v : Fin n → ℤ`: `Q_A(v) = vᵀ A v`. -/
def quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) : ℝ :=
  (fun i => (v i : ℝ)) ⬝ᵥ (A *ᵥ (fun i => (v i : ℝ)))

lemma quadForm_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) :
    quadForm (A + B) v = quadForm A v + quadForm B v := by
  simp [quadForm, Matrix.add_mulVec, dotProduct_add]

lemma quadForm_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) :
    quadForm (c • A) v = c * quadForm A v := by
  simp [quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma quadForm_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) :
    quadForm A (-v) = quadForm A v := by
  unfold quadForm
  have h : (fun i => ((-v) i : ℝ)) = -(fun i => (v i : ℝ)) := by ext i; simp
  rw [h, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

lemma quadForm_pos_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {v : Fin n → ℤ} (hv : v ≠ 0) : 0 < quadForm A v := by
  have hv' : (fun i => (v i : ℝ)) ≠ 0 := by
    intro h
    apply hv
    ext i
    have hi : (v i : ℝ) = 0 := congrFun h i
    exact Int.cast_eq_zero.mp hi
  exact posDef_dotProduct_pos hA hv'

/-- **Finiteness of Sublevel Lattice Points:**
For a positive-definite quadratic form `A` and any threshold `R : ℝ`, there are only finitely many
integer vectors `v ∈ ℤⁿ` with `vᵀ A v ≤ R`. -/
theorem finite_quadForm_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (R : ℝ) :
    { v : Fin n → ℤ | quadForm A v ≤ R }.Finite := by
  rcases posDef_rayleigh_lower_bound hA with ⟨c, hc_pos, hray⟩
  let B : ℤ := ⌈max 0 (R / c)⌉ + 1
  have hbox : (Set.univ.pi (fun _ : Fin n => Set.Icc (-B) B)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc (-B) B
  refine hbox.subset fun v hv => ?_
  intro i _
  have hq : c * ((fun j => (v j : ℝ)) ⬝ᵥ (fun j => (v j : ℝ))) ≤ R :=
    le_trans (hray (fun j => (v j : ℝ))) hv
  have hdot : (v i : ℝ) ^ 2 ≤ (fun j => (v j : ℝ)) ⬝ᵥ (fun j => (v j : ℝ)) := by
    have hsum : (fun j => (v j : ℝ)) ⬝ᵥ (fun j => (v j : ℝ)) = ∑ j : Fin n, (v j : ℝ) ^ 2 := by
      simp [dotProduct, sq]
    rw [hsum]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j : ℝ)) (Finset.mem_univ i)
  have hsq_le : (v i : ℝ) ^ 2 ≤ R / c := by
    rw [le_div_iff₀ hc_pos]
    nlinarith
  have habs_le : |(v i : ℝ)| ≤ (B : ℝ) := by
    have hB_ge : max 0 (R / c) + 1 ≤ (B : ℝ) := by
      simp only [B, Int.cast_add, Int.cast_one]
      linarith [Int.le_ceil (max 0 (R / c))]
    have h1 : |(v i : ℝ)| ≤ (v i : ℝ) ^ 2 + 1 := by
      nlinarith [abs_nonneg (v i : ℝ), sq_abs (v i : ℝ)]
    linarith [le_max_right (0 : ℝ) (R / c)]
  have hcast := abs_le.mp habs_le
  refine ⟨?_, ?_⟩
  · exact_mod_cast hcast.1
  · exact_mod_cast hcast.2

/-- The **arithmetic minimum** of a quadratic form `A`:
`μ(A) = inf { vᵀ A v | v ∈ ℤⁿ \ {0} }`. -/
noncomputable def arithmeticMin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf (quadForm A '' { v : Fin n → ℤ | v ≠ 0 })

/-- The set of **minimal vectors** of a quadratic form `A`:
nonzero integer vectors attaining `arithmeticMin A`. -/
def minimalVectors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℤ) :=
  { v : Fin n → ℤ | v ≠ 0 ∧ quadForm A v = arithmeticMin A }

/-- **Existence and Positivity of the Arithmetic Minimum (Voronoi 1908, Premier Mémoire):**
Every positive-definite quadratic form in `n ≥ 1` variables attains a strictly positive minimum on
`ℤⁿ \ {0}`. -/
theorem exists_arithmeticMin {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    0 < arithmeticMin A ∧
      (∃ v : Fin n → ℤ, v ≠ 0 ∧ quadForm A v = arithmeticMin A) ∧
      (∀ v : Fin n → ℤ, v ≠ 0 → arithmeticMin A ≤ quadForm A v) := by
  let e₀ : Fin n → ℤ := Pi.single (0 : Fin n) (1 : ℤ)
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congrFun h (0 : Fin n)
    simp [e₀] at h0
  let T : Set (Fin n → ℤ) := { v : Fin n → ℤ | v ≠ 0 ∧ quadForm A v ≤ quadForm A e₀ }
  have hT_fin : T.Finite := (finite_quadForm_le hA (quadForm A e₀)).subset fun v hv => hv.2
  have hT_ne : T.Nonempty := ⟨e₀, he₀, le_refl _⟩
  let S : Finset (Fin n → ℤ) := hT_fin.toFinset
  have hS_ne : S.Nonempty := by
    rcases hT_ne with ⟨v, hv⟩
    exact ⟨v, hT_fin.mem_toFinset.mpr hv⟩
  rcases S.exists_min_image (quadForm A) hS_ne with ⟨v₀, hv₀S, hv₀min⟩
  have hv₀T : v₀ ∈ T := hT_fin.mem_toFinset.mp hv₀S
  have hv₀_le : ∀ v : Fin n → ℤ, v ≠ 0 → quadForm A v₀ ≤ quadForm A v := by
    intro v hv
    by_cases hle : quadForm A v ≤ quadForm A e₀
    · exact hv₀min v (hT_fin.mem_toFinset.mpr ⟨hv, hle⟩)
    · linarith [hv₀T.2]
  have hEq : arithmeticMin A = quadForm A v₀ := by
    unfold arithmeticMin
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact le_of_lt (quadForm_pos_of_posDef hA hv)⟩
        ⟨v₀, hv₀T.1, rfl⟩
    · refine le_csInf ⟨quadForm A v₀, v₀, hv₀T.1, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hv₀_le v hv
  refine ⟨?_, ⟨v₀, hv₀T.1, hEq.symm⟩, fun v hv => ?_⟩
  · rw [hEq]
    exact quadForm_pos_of_posDef hA hv₀T.1
  · rw [hEq]
    exact hv₀_le v hv

lemma arithmeticMin_pos {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    0 < arithmeticMin A :=
  (exists_arithmeticMin hA).1

lemma arithmeticMin_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {v : Fin n → ℤ} (hv : v ≠ 0) : arithmeticMin A ≤ quadForm A v :=
  (exists_arithmeticMin hA).2.2 v hv

lemma arithmeticMin_smul {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {c : ℝ} (hc : 0 < c) : arithmeticMin (c • A) = c * arithmeticMin A := by
  have hcA : (c • A).PosDef := posDef_smul_real hA hc
  rcases exists_arithmeticMin hA with ⟨_, ⟨v₀, hv₀, hq₀⟩, hle⟩
  rcases exists_arithmeticMin hcA with ⟨_, ⟨v₁, hv₁, hq₁⟩, hle'⟩
  apply le_antisymm
  · have h1 := hle' v₀ hv₀
    rw [quadForm_smul, hq₀] at h1
    exact h1
  · have h2 := hle v₁ hv₁
    have h3 : c * arithmeticMin A ≤ c * quadForm A v₁ :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hc)
    rw [← quadForm_smul, hq₁] at h3
    exact h3

/-- The set of minimal vectors of a positive-definite quadratic form is finite. -/
theorem minimalVectors_finite {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (minimalVectors A).Finite :=
  (finite_quadForm_le hA (arithmeticMin A)).subset fun _ hv => le_of_eq hv.2

/-- The set of minimal vectors of a positive-definite quadratic form in `n ≥ 1` variables is
nonempty. -/
theorem minimalVectors_nonempty {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (minimalVectors A).Nonempty :=
  (exists_arithmeticMin hA).2.1

lemma minimalVectors_neg_mem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℤ}
    (hv : v ∈ minimalVectors A) : -v ∈ minimalVectors A := by
  refine ⟨neg_ne_zero.mpr hv.1, ?_⟩
  rw [quadForm_neg]
  exact hv.2

/-- **Hermite's Invariant:**
`γ(A) = μ(A) / (det A)^(1/n)`, measuring the sphere-packing density (up to a dimension-dependent
constant) of the lattice associated with `A`. -/
noncomputable def hermiteInvariant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  arithmeticMin A / (A.det) ^ ((1 : ℝ) / n)

/-- Hermite's invariant is strictly positive for every positive-definite form in `n ≥ 1` variables. -/
theorem hermiteInvariant_pos {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    0 < hermiteInvariant A := by
  unfold hermiteInvariant
  exact div_pos (arithmeticMin_pos hA) (Real.rpow_pos_of_pos (posDef_det_pos hA) _)

/-- **Scale Invariance of Hermite's Invariant:**
`γ(c A) = γ(A)` for every scalar `c > 0`. -/
theorem hermiteInvariant_smul {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {c : ℝ} (hc : 0 < c) : hermiteInvariant (c • A) = hermiteInvariant A := by
  unfold hermiteInvariant
  rw [arithmeticMin_smul hA hc, Matrix.det_smul, Fintype.card_fin]
  have hdet_pos : 0 < A.det := posDef_det_pos hA
  have hcn_pos : 0 < c ^ n := pow_pos hc n
  rw [Real.mul_rpow (le_of_lt hcn_pos) (le_of_lt hdet_pos)]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hpow : (c ^ n) ^ ((1 : ℝ) / n) = c := by
    rw [← Real.rpow_natCast c n, ← Real.rpow_mul (le_of_lt hc)]
    have hmul : (n : ℝ) * ((1 : ℝ) / n) = 1 := by field_simp [hn_ne]
    rw [hmul, Real.rpow_one]
  rw [hpow]
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hd_ne : (A.det) ^ ((1 : ℝ) / n) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hdet_pos _)
  field_simp [hc_ne, hd_ne]

/-- A positive-definite quadratic form `A` is **extreme** (Korkine–Zolotarev / Voronoi) if it is a
local maximum of Hermite's invariant `hermiteInvariant` in the open cone of symmetric
positive-definite matrices. -/
def IsExtreme {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ ε > 0, ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsHermitian →
    (∀ i j, |H i j| < ε) → (A + H).PosDef →
    hermiteInvariant (A + H) ≤ hermiteInvariant A

/-- A positive-definite quadratic form `A` is **strictly extreme** if `hermiteInvariant (A + H) <
hermiteInvariant A` for all sufficiently small symmetric perturbations `H` that are not scalar
multiples of `A`. -/
def IsStrictlyExtreme {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ ε > 0, ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsHermitian →
    (∀ i j, |H i j| < ε) → (A + H).PosDef → (∀ c : ℝ, H ≠ c • A) →
    hermiteInvariant (A + H) < hermiteInvariant A

/-- Every strictly extreme positive-definite form is extreme. -/
theorem IsStrictlyExtreme.isExtreme {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hS : IsStrictlyExtreme A) : IsExtreme A := by
  rcases hS with ⟨ε, hε, hstrict⟩
  refine ⟨ε, hε, fun H hH hsmall hAH => ?_⟩
  by_cases hprop : ∃ c : ℝ, H = c • A
  · rcases hprop with ⟨c, rfl⟩
    have hsum : A + c • A = (1 + c) • A := by
      rw [add_smul, one_smul]
    have h1c_pos : 0 < 1 + c := by
      let x : Fin n → ℝ := Pi.single (0 : Fin n) (1 : ℝ)
      have hx : x ≠ 0 := by
        intro h
        have h0 := congrFun h (0 : Fin n)
        simp [x] at h0
      have hpos1 : 0 < x ⬝ᵥ (A *ᵥ x) := posDef_dotProduct_pos hA hx
      have hpos2 : 0 < x ⬝ᵥ ((A + c • A) *ᵥ x) := posDef_dotProduct_pos hAH hx
      rw [hsum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hpos2
      nlinarith
    rw [hsum, hermiteInvariant_smul hA h1c_pos]
  · push Not at hprop
    exact le_of_lt (hstrict H hH hsmall hAH hprop)

end QuadraticForms

/-! ### Section 3: Determinant Calculus and Strict Concavity of `log det` -/

section DeterminantCalculus

private lemma abs_prod_one_add_sub_le {ι : Type*} (s : Finset ι) (d : ι → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hd : ∀ i ∈ s, |d i| ≤ b) :
    |(∏ i ∈ s, (1 + d i)) - (1 + ∑ i ∈ s, d i)| ≤ (1 + b) ^ s.card - 1 - s.card * b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hda : |d a| ≤ b := hd a (Finset.mem_insert_self a s)
    have hds : ∀ i ∈ s, |d i| ≤ b := fun i hi => hd i (Finset.mem_insert_of_mem hi)
    have ihs := ih hds
    have hsum_le : |∑ i ∈ s, d i| ≤ s.card * b := by
      calc |∑ i ∈ s, d i|
          ≤ ∑ i ∈ s, |d i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ s, b := Finset.sum_le_sum hds
        _ = s.card * b := by simp
    have h1da : |1 + d a| ≤ 1 + b := by
      calc |1 + d a| ≤ |1| + |d a| := abs_add_le _ _
        _ = 1 + |d a| := by simp
        _ ≤ 1 + b := by linarith
    have halg : (1 + d a) * (∏ i ∈ s, (1 + d i)) - (1 + (d a + ∑ i ∈ s, d i)) =
        (1 + d a) * ((∏ i ∈ s, (1 + d i)) - (1 + ∑ i ∈ s, d i)) + d a * (∑ i ∈ s, d i) := by
      ring
    rw [halg]
    calc |(1 + d a) * ((∏ i ∈ s, (1 + d i)) - (1 + ∑ i ∈ s, d i)) + d a * (∑ i ∈ s, d i)|
        ≤ |(1 + d a) * ((∏ i ∈ s, (1 + d i)) - (1 + ∑ i ∈ s, d i))| +
            |d a * (∑ i ∈ s, d i)| := abs_add_le _ _
      _ = |1 + d a| * |(∏ i ∈ s, (1 + d i)) - (1 + ∑ i ∈ s, d i)| +
            |d a| * |∑ i ∈ s, d i| := by rw [abs_mul, abs_mul]
      _ ≤ (1 + b) * ((1 + b) ^ s.card - 1 - s.card * b) + b * (s.card * b) := by
            have hnn1 : 0 ≤ |(∏ i ∈ s, (1 + d i)) - (1 + ∑ i ∈ s, d i)| := abs_nonneg _
            have hnn2 : 0 ≤ (1 + b) ^ s.card - 1 - s.card * b := le_trans hnn1 ihs
            have h1 := mul_le_mul h1da ihs hnn1 (by linarith)
            have h2 := mul_le_mul hda hsum_le (abs_nonneg _) hb
            linarith
      _ = (1 + b) ^ (s.card + 1) - 1 - (↑(s.card + 1) : ℝ) * b := by
            push_cast
            rw [pow_succ]
            ring

private lemma one_add_pow_sub_linear_le (k : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (1 + b) ^ k - 1 - (k : ℝ) * b ≤ (3 : ℝ) ^ k * b ^ 2 := by
  induction k with
  | zero =>
    simp [sq_nonneg b]
  | succ k ih =>
    have hnn : 0 ≤ (1 + b) ^ k - 1 - (k : ℝ) * b := by
      have h := abs_prod_one_add_sub_le (Finset.range k) (fun _ => (0 : ℝ)) hb0
        (fun _ _ => by simpa using hb0)
      simpa using h
    have hk_le : (k : ℝ) ≤ (3 : ℝ) ^ k := by
      clear ih hnn
      induction k with
      | zero => simp
      | succ m ihm =>
        push_cast
        have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        linarith
    have hstep : (1 + b) ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℝ) * b =
        (1 + b) * ((1 + b) ^ k - 1 - (k : ℝ) * b) + (k : ℝ) * b ^ 2 := by
      push_cast; rw [pow_succ]; ring
    rw [hstep, pow_succ (3 : ℝ) k]
    have h1 : (1 + b) * ((1 + b) ^ k - 1 - (k : ℝ) * b) ≤ 2 * ((3 : ℝ) ^ k * b ^ 2) := by
      have h2 := mul_le_mul (show 1 + b ≤ 2 by linarith) ih hnn (by norm_num)
      linarith
    have h3 : (k : ℝ) * b ^ 2 ≤ (3 : ℝ) ^ k * b ^ 2 :=
      mul_le_mul_of_nonneg_right hk_le (sq_nonneg b)
    linarith

private lemma abs_det_one_add_sub_one_add_trace_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hB : ∀ i j, |B i j| ≤ b) :
    |((1 : Matrix (Fin n) (Fin n) ℝ) + B).det - (1 + B.trace)| ≤
      ((Nat.factorial n : ℝ) * (3 : ℝ) ^ n) * b ^ 2 := by
  classical
  rw [Matrix.det_apply]
  have hsplit :
      (∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ • ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) + B) (σ i) i) =
      (∏ i : Fin n, (1 + B i i)) +
        ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
          Equiv.Perm.sign σ • ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) + B) (σ i) i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
    simp [Matrix.one_apply]
  rw [hsplit]
  have htrace : B.trace = ∑ i : Fin n, B i i := by simp [Matrix.trace, Matrix.diag]
  rw [htrace]
  have halg : (∏ i : Fin n, (1 + B i i)) +
      (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        Equiv.Perm.sign σ • ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) + B) (σ i) i) -
      (1 + ∑ i : Fin n, B i i) =
      ((∏ i : Fin n, (1 + B i i)) - (1 + ∑ i : Fin n, B i i)) +
      (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        Equiv.Perm.sign σ • ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) + B) (σ i) i) := by
    ring
  rw [halg]
  have hdiag : |(∏ i : Fin n, (1 + B i i)) - (1 + ∑ i : Fin n, B i i)| ≤
      (3 : ℝ) ^ n * b ^ 2 := by
    have h1 := abs_prod_one_add_sub_le (Finset.univ : Finset (Fin n)) (fun i => B i i) hb0
      (fun i _ => hB i i)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    exact le_trans h1 (one_add_pow_sub_linear_le n hb0 hb1)
  have hoff_term : ∀ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
      |Equiv.Perm.sign σ • ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) + B) (σ i) i| ≤
        (3 : ℝ) ^ n * b ^ 2 := by
    intro σ hσ
    have hσ_ne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    have hsign_abs : ∀ x : ℝ, |Equiv.Perm.sign σ • x| = |x| := by
      intro x
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hsign_abs, Finset.abs_prod]
    have hex1 : ∃ i₁ : Fin n, σ i₁ ≠ i₁ := by
      by_contra h; push Not at h
      exact hσ_ne (Equiv.ext h)
    rcases hex1 with ⟨i₁, hi₁⟩
    let i₂ : Fin n := σ i₁
    have hi₁₂ : i₁ ≠ i₂ := hi₁.symm
    have hi₂ : σ i₂ ≠ i₂ := fun h => hi₁ (σ.injective h)
    let f : Fin n → ℝ := fun i => |((1 : Matrix (Fin n) (Fin n) ℝ) + B) (σ i) i|
    have hf1 : f i₁ ≤ b := by
      have hz : (if σ i₁ = i₁ then (1 : ℝ) else 0) = 0 := by simp [hi₁]
      simp only [f, Matrix.add_apply, Matrix.one_apply, hz, zero_add]
      exact hB (σ i₁) i₁
    have hf2 : f i₂ ≤ b := by
      have hz : (if σ i₂ = i₂ then (1 : ℝ) else 0) = 0 := by simp [hi₂]
      simp only [f, Matrix.add_apply, Matrix.one_apply, hz, zero_add]
      exact hB (σ i₂) i₂
    have hf_all : ∀ i : Fin n, f i ≤ 3 := by
      intro i
      simp only [f, Matrix.add_apply, Matrix.one_apply]
      split_ifs
      · calc |1 + B (σ i) i| ≤ |1| + |B (σ i) i| := abs_add_le _ _
          _ = 1 + |B (σ i) i| := by simp
          _ ≤ 3 := by linarith [hB (σ i) i]
      · simp only [zero_add]
        linarith [hB (σ i) i]
    have hmem2 : i₂ ∈ (Finset.univ : Finset (Fin n)).erase i₁ :=
      Finset.mem_erase.mpr ⟨hi₁₂.symm, Finset.mem_univ i₂⟩
    have hprod_split : ∏ i : Fin n, f i =
        f i₁ * (f i₂ * ∏ i ∈ ((Finset.univ : Finset (Fin n)).erase i₁).erase i₂, f i) := by
      rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i₁)]
      rw [← Finset.mul_prod_erase _ f hmem2]
    change ∏ i : Fin n, f i ≤ (3 : ℝ) ^ n * b ^ 2
    rw [hprod_split]
    have hrem_le : ∏ i ∈ ((Finset.univ : Finset (Fin n)).erase i₁).erase i₂, f i ≤
        (3 : ℝ) ^ (((Finset.univ : Finset (Fin n)).erase i₁).erase i₂).card := by
      have hpow : ∀ s : Finset (Fin n), ∏ i ∈ s, f i ≤ (3 : ℝ) ^ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (hf_all a) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)
      exact hpow _
    have hcard_le : (((Finset.univ : Finset (Fin n)).erase i₁).erase i₂).card ≤ n := by
      calc (((Finset.univ : Finset (Fin n)).erase i₁).erase i₂).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Fintype.card_fin n
    have hpow_le : (3 : ℝ) ^ (((Finset.univ : Finset (Fin n)).erase i₁).erase i₂).card ≤
        (3 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hcard_le
    have hrem_le' : ∏ i ∈ ((Finset.univ : Finset (Fin n)).erase i₁).erase i₂, f i ≤ (3 : ℝ) ^ n :=
      le_trans hrem_le hpow_le
    have hrem_nn : 0 ≤ ∏ i ∈ ((Finset.univ : Finset (Fin n)).erase i₁).erase i₂, f i :=
      Finset.prod_nonneg fun _ _ => abs_nonneg _
    have hstep1 : f i₂ * ∏ i ∈ ((Finset.univ : Finset (Fin n)).erase i₁).erase i₂, f i ≤
        b * (3 : ℝ) ^ n := mul_le_mul hf2 hrem_le' hrem_nn hb0
    have hstep2 : f i₁ * (f i₂ * ∏ i ∈ ((Finset.univ : Finset (Fin n)).erase i₁).erase i₂, f i) ≤
        b * (b * (3 : ℝ) ^ n) :=
      mul_le_mul hf1 hstep1 (mul_nonneg (abs_nonneg _) hrem_nn) hb0
    linarith
  have hoff_sum : |∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
      Equiv.Perm.sign σ • ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) + B) (σ i) i| ≤
      ((Finset.univ.erase (1 : Equiv.Perm (Fin n))).card : ℝ) * ((3 : ℝ) ^ n * b ^ 2) := by
    calc |∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
            Equiv.Perm.sign σ • ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) + B) (σ i) i|
        ≤ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
            |Equiv.Perm.sign σ • ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) + B) (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), ((3 : ℝ) ^ n * b ^ 2) :=
          Finset.sum_le_sum hoff_term
      _ = ((Finset.univ.erase (1 : Equiv.Perm (Fin n))).card : ℝ) * ((3 : ℝ) ^ n * b ^ 2) := by
          simp
  have hcard_perm : (1 : ℝ) + ((Finset.univ.erase (1 : Equiv.Perm (Fin n))).card : ℝ) =
      (Nat.factorial n : ℝ) := by
    have h1 : 1 + (Finset.univ.erase (1 : Equiv.Perm (Fin n))).card =
        (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
      have := Finset.card_erase_add_one (Finset.mem_univ (1 : Equiv.Perm (Fin n)))
      omega
    have h2 : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = Nat.factorial n := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have h3 : 1 + (Finset.univ.erase (1 : Equiv.Perm (Fin n))).card = Nat.factorial n := by omega
    exact_mod_cast h3
  calc |((∏ i : Fin n, (1 + B i i)) - (1 + ∑ i : Fin n, B i i)) +
          ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
            Equiv.Perm.sign σ • ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) + B) (σ i) i|
      ≤ |(∏ i : Fin n, (1 + B i i)) - (1 + ∑ i : Fin n, B i i)| +
          |∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
            Equiv.Perm.sign σ • ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) + B) (σ i) i| :=
        abs_add_le _ _
    _ ≤ (3 : ℝ) ^ n * b ^ 2 +
          ((Finset.univ.erase (1 : Equiv.Perm (Fin n))).card : ℝ) * ((3 : ℝ) ^ n * b ^ 2) :=
        add_le_add hdiag hoff_sum
    _ = ((1 : ℝ) + ((Finset.univ.erase (1 : Equiv.Perm (Fin n))).card : ℝ)) *
          ((3 : ℝ) ^ n * b ^ 2) := by ring
    _ = ((Nat.factorial n : ℝ) * (3 : ℝ) ^ n) * b ^ 2 := by rw [hcard_perm]; ring

/-- **Jacobi's Determinant Derivative Formula:**
For any positive-definite matrix `A` and any direction `H`,
`d/dt|_{t=0} det(A + t H) = det(A) · tr(A⁻¹ H)`. -/
theorem hasDerivAt_det_add_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (A + t • H).det) (A.det * (A⁻¹ * H).trace) 0 := by
  let M : Matrix (Fin n) (Fin n) ℝ := A⁻¹ * H
  have hdet_eq : ∀ t : ℝ, (A + t • H).det = A.det * (1 + t • M).det := by
    intro t
    have hfac : A + t • H = A * (1 + t • M) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        posDef_mul_inv hA, Matrix.one_mul]
    rw [hfac, Matrix.det_mul]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let m : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, |M i j|
  have hm_pos : 0 < m := by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hM_le : ∀ i j : Fin n, |M i j| ≤ m := by
    intro i j
    have h1 : |M i j| ≤ ∑ j' : Fin n, |M i j'| :=
      Finset.single_le_sum (f := fun j' => |M i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin n, |M i j'| ≤ ∑ i' : Fin n, ∑ j' : Fin n, |M i' j'| :=
      Finset.single_le_sum (f := fun i' => ∑ j' : Fin n, |M i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  let C : ℝ := |A.det| * ((Nat.factorial n : ℝ) * (3 : ℝ) ^ n) * m ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := min (m⁻¹) (ε / C)
  have hδ_pos : 0 < δ := lt_min (inv_pos.mpr hm_pos) (div_pos hε hC_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun t ht_ball ht_ne => ?_⟩
  have ht_abs : |t| < δ := by simpa [Real.dist_eq] using ht_ball
  have ht_ne0 : t ≠ 0 := by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using ht_ne
  have htm_le : |t| * m ≤ 1 := by
    have h1 : |t| ≤ m⁻¹ := le_of_lt (lt_of_lt_of_le ht_abs (min_le_left _ _))
    calc |t| * m ≤ m⁻¹ * m := mul_le_mul_of_nonneg_right h1 (le_of_lt hm_pos)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hm_pos)
  have htM_bound : ∀ i j : Fin n, |(t • M) i j| ≤ |t| * m := by
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM_le i j) (abs_nonneg t)
  have hrem := abs_det_one_add_sub_one_add_trace_le (t • M)
    (mul_nonneg (abs_nonneg t) (le_of_lt hm_pos)) htm_le htM_bound
  rw [Matrix.trace_smul, smul_eq_mul] at hrem
  rw [Real.dist_eq, hdet_eq t]
  have hrew : t⁻¹ * (A.det * (1 + t • M).det - A.det) - A.det * M.trace =
      A.det * (t⁻¹ * ((1 + t • M).det - (1 + t * M.trace))) := by
    field_simp [ht_ne0]
    ring
  rw [hrew, abs_mul, abs_mul, abs_inv]
  have hbound : |A.det| * (|t|⁻¹ * |(1 + t • M).det - (1 + t * M.trace)|) ≤
      |A.det| * ((Nat.factorial n : ℝ) * (3 : ℝ) ^ n) * m ^ 2 * |t| := by
    have hstep1 : |t|⁻¹ * |(1 + t • M).det - (1 + t * M.trace)| ≤
        |t|⁻¹ * (((Nat.factorial n : ℝ) * (3 : ℝ) ^ n) * (|t| * m) ^ 2) :=
      mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr (abs_nonneg t))
    have hstep2 : |t|⁻¹ * (((Nat.factorial n : ℝ) * (3 : ℝ) ^ n) * (|t| * m) ^ 2) =
        ((Nat.factorial n : ℝ) * (3 : ℝ) ^ n) * m ^ 2 * |t| := by
      have ht_pos : |t| ≠ 0 := abs_ne_zero.mpr ht_ne0
      field_simp [ht_pos]
    calc |A.det| * (|t|⁻¹ * |(1 + t • M).det - (1 + t * M.trace)|)
        ≤ |A.det| * (((Nat.factorial n : ℝ) * (3 : ℝ) ^ n) * m ^ 2 * |t|) := by
          rw [← hstep2]
          exact mul_le_mul_of_nonneg_left hstep1 (abs_nonneg A.det)
      _ = |A.det| * ((Nat.factorial n : ℝ) * (3 : ℝ) ^ n) * m ^ 2 * |t| := by ring
  have hlt_eps : |t| < ε / C := lt_of_lt_of_le ht_abs (min_le_right _ _)
  have hC_mul : C * |t| < ε := by
    rwa [lt_div_iff₀ hC_pos, mul_comm] at hlt_eps
  have hle_C : |A.det| * ((Nat.factorial n : ℝ) * (3 : ℝ) ^ n) * m ^ 2 * |t| ≤ C * |t| := by
    have : |A.det| * ((Nat.factorial n : ℝ) * (3 : ℝ) ^ n) * m ^ 2 ≤ C := by dsimp [C]; linarith
    exact mul_le_mul_of_nonneg_right this (abs_nonneg t)
  linarith

private lemma log_det_add_lt {n : ℕ} {A H : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hH : H.IsHermitian) (hH0 : H ≠ 0) (hAH : (A + H).PosDef) :
    Real.log (A + H).det < Real.log A.det + (A⁻¹ * H).trace := by
  rcases exists_conj_eq_one hA with ⟨P, hP_det, hP_conj⟩
  let B : Matrix (Fin n) (Fin n) ℝ := Pᵀ * H * P
  have hB_herm : B.IsHermitian := isHermitian_conj hH
  have hP_unit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP_det)
  have hPt_unit : IsUnit Pᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hP_det
  have hB_ne : B ≠ 0 := by
    intro hB0
    rcases hP_unit with ⟨u, hu⟩
    rcases hPt_unit with ⟨v, hv⟩
    have h1 : (v : Matrix (Fin n) (Fin n) ℝ) * H * (u : Matrix (Fin n) (Fin n) ℝ) = 0 := by
      rw [hu, hv]; exact hB0
    have h2 := congrArg (fun M => (v⁻¹ : Matrix (Fin n) (Fin n) ℝ) * M *
      (u⁻¹ : Matrix (Fin n) (Fin n) ℝ)) h1
    simp [Matrix.mul_assoc] at h2
    exact hH0 h2
  have h1B_eq : 1 + B = Pᵀ * (A + H) * P := by
    rw [← hP_conj]
    simp [B, Matrix.mul_add, Matrix.add_mul]
  have h1B_pos : (1 + B).PosDef := by
    rw [h1B_eq]
    exact posDef_conj hAH hP_det
  have hdet_rel : (A + H).det = A.det * (1 + B).det := by
    have h1 : (1 + B).det = P.det ^ 2 * (A + H).det := by
      rw [h1B_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    have h2 : (1 : ℝ) = P.det ^ 2 * A.det := by
      have h := congrArg Matrix.det hP_conj
      rw [Matrix.det_one, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
      linarith
    have hP2_ne : P.det ^ 2 ≠ 0 := pow_ne_zero 2 hP_det
    have hA_det : A.det = (P.det ^ 2)⁻¹ := by
      field_simp [hP2_ne]; linarith
    rw [h1, hA_det]
    field_simp [hP2_ne]
  have htrace_rel : (A⁻¹ * H).trace = B.trace := by
    rw [posDef_inv_eq_mul_transpose hP_det hP_conj]
    calc (P * Pᵀ * H).trace
        = (P * (Pᵀ * H)).trace := by rw [Matrix.mul_assoc]
      _ = (Pᵀ * H * P).trace := Matrix.trace_mul_comm P (Pᵀ * H)
      _ = B.trace := rfl
  let U : Matrix (Fin n) (Fin n) ℝ := (hB_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let lam : Fin n → ℝ := hB_herm.eigenvalues
  have hU_mul : U * Uᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hB_herm.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUt_mul : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hB_herm.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hB_spec : B = U * Matrix.diagonal lam * Uᵀ := by
    have h := hB_herm.spectral_theorem
    simpa [U, lam, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using h
  have h1B_spec : 1 + B = U * Matrix.diagonal (fun i => 1 + lam i) * Uᵀ := by
    have hdiag_add : Matrix.diagonal (fun i => 1 + lam i) = 1 + Matrix.diagonal lam := by
      ext i j; simp [Matrix.diagonal, Matrix.one_apply]; split_ifs <;> ring
    rw [hdiag_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_mul, ← hB_spec]
  have hdet_1B : (1 + B).det = ∏ i : Fin n, (1 + lam i) := by
    rw [h1B_spec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hUdet : U.det * Uᵀ.det = 1 := by
      rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
    calc U.det * (∏ i : Fin n, (1 + lam i)) * Uᵀ.det
        = (U.det * Uᵀ.det) * ∏ i : Fin n, (1 + lam i) := by ring
      _ = ∏ i : Fin n, (1 + lam i) := by rw [hUdet, one_mul]
  have htrace_B : B.trace = ∑ i : Fin n, lam i := by
    calc B.trace
        = (U * (Matrix.diagonal lam * Uᵀ)).trace := by rw [hB_spec, Matrix.mul_assoc]
      _ = (Matrix.diagonal lam * Uᵀ * U).trace := Matrix.trace_mul_comm U _
      _ = (Matrix.diagonal lam * (Uᵀ * U)).trace := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal lam).trace := by rw [hUt_mul, Matrix.mul_one]
      _ = ∑ i : Fin n, lam i := by simp [Matrix.trace, Matrix.diag]
  have hlam_pos : ∀ i : Fin n, 0 < 1 + lam i := by
    intro i
    let e : Fin n → ℝ := Pi.single i (1 : ℝ)
    let x : Fin n → ℝ := U *ᵥ e
    have hx_ne : x ≠ 0 := by
      intro hx0
      have h1 : Uᵀ *ᵥ x = 0 := by rw [hx0, Matrix.mulVec_zero]
      rw [show Uᵀ *ᵥ x = e by simp [x, Matrix.mulVec_mulVec, hUt_mul]] at h1
      have h2 := congrFun h1 i
      simp [e] at h2
    have hpos := posDef_dotProduct_pos h1B_pos hx_ne
    have hval : x ⬝ᵥ ((1 + B) *ᵥ x) = 1 + lam i := by
      calc x ⬝ᵥ ((1 + B) *ᵥ x)
          = (U *ᵥ e) ⬝ᵥ ((U * Matrix.diagonal (fun j => 1 + lam j) * Uᵀ) *ᵥ (U *ᵥ e)) := by
              rw [h1B_spec]
        _ = (U *ᵥ e) ⬝ᵥ (U *ᵥ (Matrix.diagonal (fun j => 1 + lam j) *ᵥ ((Uᵀ * U) *ᵥ e))) := by
              simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = (U *ᵥ e) ⬝ᵥ (U *ᵥ (Matrix.diagonal (fun j => 1 + lam j) *ᵥ e)) := by
              rw [hUt_mul, Matrix.one_mulVec]
        _ = ((U *ᵥ e) ᵥ* U) ⬝ᵥ (Matrix.diagonal (fun j => 1 + lam j) *ᵥ e) := by
              rw [Matrix.dotProduct_mulVec]
        _ = (Uᵀ *ᵥ (U *ᵥ e)) ⬝ᵥ (Matrix.diagonal (fun j => 1 + lam j) *ᵥ e) := by
              rw [Matrix.mulVec_transpose]
        _ = e ⬝ᵥ (Matrix.diagonal (fun j => 1 + lam j) *ᵥ e) := by
              rw [Matrix.mulVec_mulVec, hUt_mul, Matrix.one_mulVec]
        _ = 1 + lam i := by
              simp [e, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    linarith
  have hex_ne : ∃ i₀ : Fin n, lam i₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hdiag0 : Matrix.diagonal lam = 0 := by
      ext i j; simp [Matrix.diagonal, h]
    rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul] at hB_spec
    exact hB_ne hB_spec
  rcases hex_ne with ⟨i₀, hi₀⟩
  have hlog_sum : ∑ i : Fin n, Real.log (1 + lam i) < ∑ i : Fin n, lam i := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have h := Real.log_le_sub_one_of_pos (hlam_pos i)
      linarith
    · have hne1 : 1 + lam i₀ ≠ 1 := by intro h; apply hi₀; linarith
      have h := Real.log_lt_sub_one_of_pos (hlam_pos i₀) hne1
      linarith
  have hlog_prod : Real.log (1 + B).det = ∑ i : Fin n, Real.log (1 + lam i) := by
    rw [hdet_1B]
    exact Real.log_prod fun i _ => ne_of_gt (hlam_pos i)
  rw [hdet_rel, Real.log_mul (ne_of_gt (posDef_det_pos hA)) (ne_of_gt (posDef_det_pos h1B_pos)),
    hlog_prod, htrace_rel, htrace_B]
  linarith

/-- **Strict Concavity of `log det` on the Positive-Definite Cone:**
For `A.PosDef`, symmetric `H ≠ 0`, and `t ≠ 0` with `(A + t • H).PosDef`,
`log det(A + t H) < log det(A) + t tr(A⁻¹ H)`. -/
theorem log_det_strictly_concave {n : ℕ} {A H : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hH : H.IsHermitian) (hH0 : H ≠ 0) {t : ℝ} (ht : t ≠ 0)
    (hAH : (A + t • H).PosDef) :
    Real.log (A + t • H).det < Real.log A.det + t * (A⁻¹ * H).trace := by
  have htH_herm : (t • H).IsHermitian := by
    change (t • H)ᴴ = t • H
    rw [Matrix.conjTranspose_smul, star_trivial, hH.eq]
  have htH_ne : t • H ≠ 0 := smul_ne_zero ht hH0
  have h := log_det_add_lt hA htH_herm htH_ne hAH
  rwa [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h

private lemma det_lt_of_trace_nonpos {n : ℕ} {A H : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hH : H.IsHermitian) (hH0 : H ≠ 0) (hAH : (A + H).PosDef)
    (htr : (A⁻¹ * H).trace ≤ 0) : (A + H).det < A.det := by
  have hlog := log_det_add_lt hA hH hH0 hAH
  have hlog_lt : Real.log (A + H).det < Real.log A.det := by linarith
  exact (Real.log_lt_log_iff (posDef_det_pos hAH) (posDef_det_pos hA)).mp hlog_lt

end DeterminantCalculus

/-! ### Section 4: Voronoi Perfection, Eutaxy, and Voronoi's 1908 Characterization Theorem -/

section VoronoiTheorem

/-- Rank-one symmetric matrix `v vᵀ` associated with an integer vector `v : Fin n → ℤ`. -/
def rankOne {n : ℕ} (v : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => (v i : ℝ) * (v j : ℝ))

lemma rankOne_isHermitian {n : ℕ} (v : Fin n → ℤ) : (rankOne v).IsHermitian := by
  change (rankOne v)ᴴ = rankOne v
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp [rankOne, mul_comm]

lemma trace_mul_rankOne {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) :
    (H * rankOne v).trace = quadForm H v := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOne, Matrix.of_apply,
    quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma trace_rankOne_mul {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) :
    (rankOne v * H).trace = quadForm H v := by
  rw [Matrix.trace_mul_comm, trace_mul_rankOne]

lemma trace_rankOne_ge_one {n : ℕ} {v : Fin n → ℤ} (hv : v ≠ 0) :
    (1 : ℝ) ≤ (rankOne v).trace := by
  have hex : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  rcases hex with ⟨i, hi⟩
  have hvi_sq : (1 : ℝ) ≤ (v i : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ (v i) ^ 2 := by
      have habs : (1 : ℤ) ≤ |v i| := Int.one_le_abs hi
      nlinarith [sq_abs (v i)]
    exact_mod_cast h1
  have htr : (rankOne v).trace = ∑ j : Fin n, (v j : ℝ) ^ 2 := by
    simp [Matrix.trace, Matrix.diag, rankOne, sq]
  rw [htr]
  exact le_trans hvi_sq (Finset.single_le_sum (fun j _ => sq_nonneg (v j : ℝ)) (Finset.mem_univ i))

/-- **Voronoi Perfection (1908, Premier Mémoire):**
A quadratic form `A` is **perfect** if it is uniquely determined by its arithmetic minimum and its
minimal vectors: equivalently, any symmetric matrix `H` vanishing on all minimal vectors of `A`
must be zero. -/
def IsPerfect {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsHermitian →
    (∀ v ∈ minimalVectors A, quadForm H v = 0) → H = 0

/-- **Voronoi Eutaxy (1908, Premier Mémoire):**
A quadratic form `A` is **eutactic** if its inverse `A⁻¹` lies in the strict positive cone
generated by the rank-one matrices `v vᵀ` of its minimal vectors:
`A⁻¹ = ∑_{v ∈ M(A)} c_v · (v vᵀ)` with strictly positive weights `c_v > 0`. -/
def IsEutactic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℝ),
    (S : Set (Fin n → ℤ)) = minimalVectors A ∧
    (∀ v ∈ S, 0 < c v) ∧
    A⁻¹ = ∑ v ∈ S, c v • rankOne v

/-- **Trace Characterization of Eutaxy:**
For a positive-definite form `A`, eutaxy is equivalent to the existence of strictly positive
weights `c_v > 0` on `M(A)` such that `tr(A⁻¹ H) = ∑_{v ∈ M(A)} c_v Q_H(v)` for all symmetric
matrices `H`. -/
theorem isEutactic_iff_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    IsEutactic A ↔
      ∃ (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℝ),
        (S : Set (Fin n → ℤ)) = minimalVectors A ∧
        (∀ v ∈ S, 0 < c v) ∧
        ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsHermitian →
          (A⁻¹ * H).trace = ∑ v ∈ S, c v * quadForm H v := by
  constructor
  · rintro ⟨S, c, hS, hc, hinv⟩
    refine ⟨S, c, hS, hc, fun H _ => ?_⟩
    rw [hinv, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_rankOne_mul]
  · rintro ⟨S, c, hS, hc, htr⟩
    refine ⟨S, c, hS, hc, ?_⟩
    let D : Matrix (Fin n) (Fin n) ℝ := A⁻¹ - ∑ v ∈ S, c v • rankOne v
    have hD_herm : D.IsHermitian := by
      have hsum_herm : (∑ v ∈ S, c v • rankOne v).IsHermitian := by
        change (∑ v ∈ S, c v • rankOne v)ᴴ = ∑ v ∈ S, c v • rankOne v
        rw [Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Matrix.conjTranspose_smul, star_trivial, (rankOne_isHermitian v).eq]
      exact (posDef_inv_isHermitian hA).sub hsum_herm
    have hD_tr : (D * D).trace = 0 := by
      calc (D * D).trace
          = (A⁻¹ * D - (∑ v ∈ S, c v • rankOne v) * D).trace := by
              simp [D, Matrix.sub_mul]
        _ = (A⁻¹ * D).trace - ((∑ v ∈ S, c v • rankOne v) * D).trace := by
              rw [Matrix.trace_sub]
        _ = (∑ v ∈ S, c v * quadForm D v) -
              ∑ v ∈ S, c v * (rankOne v * D).trace := by
              rw [htr D hD_herm, Finset.sum_mul, Matrix.trace_sum]
              congr 1
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        _ = 0 := by
              simp [trace_rankOne_mul]
    have hsum_sq : ∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 = 0 := by
      have hDt : Dᵀ = D := real_isHermitian_transpose hD_herm
      have h1 : (D * D).trace = ∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij : D j i = D i j := by
          have := congrFun (congrFun hDt i) j
          simpa using this
        rw [hij, sq]
      linarith
    have hD0 : D = 0 := by
      ext i j
      have hi : ∑ j' : Fin n, (D i j') ^ 2 = 0 := by
        have h := Finset.sum_eq_zero_iff_of_nonneg
          (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg (D i' j')) |>.mp hsum_sq
        exact h i (Finset.mem_univ i)
      have hij : (D i j) ^ 2 = 0 := by
        have h := Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg (D i j')) |>.mp hi
        exact h j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hij
    exact sub_eq_zero.mp hD0

/-! #### Euclidean embedding of `n × n` matrices for compactness and Hahn–Banach separation -/

private abbrev MatEuc (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

private def matToEuc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : MatEuc n :=
  WithLp.toLp 2 (fun p : Fin n × Fin n => M p.1 p.2)

private def eucToMat {n : ℕ} (x : MatEuc n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => x (i, j))

private lemma matToEuc_eucToMat {n : ℕ} (x : MatEuc n) : matToEuc (eucToMat x) = x := by
  ext p; rfl

private lemma eucToMat_matToEuc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    eucToMat (matToEuc M) = M := by
  ext i j; rfl

private lemma matToEuc_zero {n : ℕ} : matToEuc (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext p; rfl

private lemma matToEuc_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matToEuc (A + B) = matToEuc A + matToEuc B := by
  ext p; rfl

private lemma matToEuc_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    matToEuc (c • A) = c • matToEuc A := by
  ext p; rfl

private lemma matToEuc_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℝ) :
    matToEuc (∑ i ∈ s, f i) = ∑ i ∈ s, matToEuc (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matToEuc_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, matToEuc_add, ih]

private lemma inner_matToEuc_eq_trace {n : ℕ} (H X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.IsHermitian) :
    ⟪matToEuc H, matToEuc X⟫_ℝ = (H * X).trace := by
  have hXt : Xᵀ = X := real_isHermitian_transpose hX
  rw [PiLp.inner_apply]
  simp only [matToEuc, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hXji : X j i = X i j := by
    have := congrFun (congrFun hXt i) j
    simpa using this
  rw [hXji, mul_comm]

private lemma norm_matToEuc_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖matToEuc M‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type]
  simp [matToEuc, sq]

private lemma abs_entry_le_norm_matToEuc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ ‖matToEuc M‖ := by
  have hsq : (M i j) ^ 2 ≤ ‖matToEuc M‖ ^ 2 := by
    rw [norm_matToEuc_sq]
    have h1 : (M i j) ^ 2 ≤ ∑ j' : Fin n, (M i j') ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin n, (M i j') ^ 2 ≤ ∑ i' : Fin n, ∑ j' : Fin n, (M i' j') ^ 2 :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact le_trans h1 h2
  nlinarith [abs_nonneg (M i j), norm_nonneg (matToEuc M), sq_abs (M i j)]

private lemma norm_matToEuc_le_of_entry_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hM : ∀ i j, |M i j| ≤ δ) :
    ‖matToEuc M‖ ≤ (n : ℝ) * δ := by
  have hsq : ‖matToEuc M‖ ^ 2 ≤ ((n : ℝ) * δ) ^ 2 := by
    rw [norm_matToEuc_sq]
    calc ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, δ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
      _ = ((n : ℝ) * δ) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
  nlinarith [norm_nonneg (matToEuc M), mul_nonneg (Nat.cast_nonneg n) hδ]

private lemma continuous_eucToMat_entry {n : ℕ} (i j : Fin n) :
    Continuous (fun x : MatEuc n => eucToMat x i j) := by
  have : (fun x : MatEuc n => eucToMat x i j) = fun x : MatEuc n => x (i, j) := rfl
  rw [this]
  exact PiLp.continuous_apply 2 _ (i, j)

private lemma continuous_quadForm_euc {n : ℕ} (v : Fin n → ℤ) :
    Continuous (fun x : MatEuc n => quadForm (eucToMat x) v) := by
  have heq : (fun x : MatEuc n => quadForm (eucToMat x) v) =
      fun x : MatEuc n => ∑ i : Fin n, ∑ j : Fin n,
        ((v i : ℝ) * (v j : ℝ)) * eucToMat x i j := by
    ext x
    simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_eucToMat_entry i j)

/-! #### Minimal-vector stability and unified perturbation contradiction lemma -/

private lemma exists_minimalVectors_subset_of_near {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ δ > 0, ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsHermitian →
      (∀ i j, |H i j| < δ) →
      (A + H).PosDef ∧ minimalVectors (A + H) ⊆ minimalVectors A := by
  rcases posDef_rayleigh_lower_bound hA with ⟨c, hc_pos, hray⟩
  have hμ_pos : 0 < arithmeticMin A := arithmeticMin_pos hA
  let μ : ℝ := arithmeticMin A
  let T : Set (Fin n → ℤ) :=
    { v : Fin n → ℤ | v ≠ 0 ∧ quadForm A v ≤ 2 * μ ∧ v ∉ minimalVectors A }
  have hT_fin : T.Finite := (finite_quadForm_le hA (2 * μ)).subset fun _ hv => hv.2.1
  have hgap : ∃ η > 0, ∀ v : Fin n → ℤ, v ≠ 0 → v ∉ minimalVectors A →
      μ + η ≤ quadForm A v := by
    let S : Finset (Fin n → ℤ) := hT_fin.toFinset
    by_cases hSne : S.Nonempty
    · let mT : ℝ := S.inf' hSne (fun v => quadForm A v - μ)
      have hmT_pos : 0 < mT := by
        rw [Finset.lt_inf'_iff]
        intro v hv
        have hvT : v ∈ T := hT_fin.mem_toFinset.mp hv
        have hge : μ ≤ quadForm A v := arithmeticMin_le hA hvT.1
        have hne : quadForm A v ≠ μ := fun heq => hvT.2.2 ⟨hvT.1, heq⟩
        have hgt : μ < quadForm A v := lt_of_le_of_ne hge hne.symm
        linarith
      refine ⟨min μ mT, lt_min hμ_pos hmT_pos, fun v hv hvnot => ?_⟩
      by_cases hle2 : quadForm A v ≤ 2 * μ
      · have hvS : v ∈ S := hT_fin.mem_toFinset.mpr ⟨hv, hle2, hvnot⟩
        have h1 : mT ≤ quadForm A v - μ := Finset.inf'_le _ hvS
        linarith [min_le_right μ mT]
      · linarith [min_le_left μ mT]
    · refine ⟨μ, hμ_pos, fun v hv hvnot => ?_⟩
      by_cases hle2 : quadForm A v ≤ 2 * μ
      · exfalso
        exact hSne ⟨v, hT_fin.mem_toFinset.mpr ⟨hv, hle2, hvnot⟩⟩
      · linarith
  rcases hgap with ⟨η, hη_pos, hη⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let r₀ : ℝ := min (1 / 2) (η / (2 * (2 * μ + η)))
  have hr₀_pos : 0 < r₀ := by
    refine lt_min (by norm_num) ?_
    exact div_pos hη_pos (by linarith)
  let δ : ℝ := r₀ * c / (n : ℝ)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun H hH hHsmall => ?_⟩
  have hHle : ∀ i j, |H i j| ≤ δ := fun i j => le_of_lt (hHsmall i j)
  have hδn_eq : δ * (n : ℝ) = r₀ * c := by
    dsimp [δ]
    field_simp [ne_of_gt hn_pos]
  have hr₀_lt1 : r₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hAH_posDef : (A + H).PosDef := by
    refine posDef_add_of_small hA hH (le_of_lt hδ_pos) hray hHle ?_
    rw [hδn_eq]
    nlinarith
  refine ⟨hAH_posDef, fun v hv => ?_⟩
  by_contra hvnot
  rcases minimalVectors_nonempty hA with ⟨v₀, hv₀⟩
  have hrel : ∀ w : Fin n → ℤ, |quadForm H w| ≤ r₀ * quadForm A w := by
    intro w
    have h1 := abs_dotProduct_mulVec_le H (fun i => (w i : ℝ)) (le_of_lt hδ_pos) hHle
    have h2 := hray (fun i => (w i : ℝ))
    have h3 : δ * (n : ℝ) * ((fun i => (w i : ℝ)) ⬝ᵥ (fun i => (w i : ℝ))) =
        r₀ * (c * ((fun i => (w i : ℝ)) ⬝ᵥ (fun i => (w i : ℝ)))) := by
      rw [hδn_eq]; ring
    have h4 : r₀ * (c * ((fun i => (w i : ℝ)) ⬝ᵥ (fun i => (w i : ℝ)))) ≤
        r₀ * quadForm A w :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hr₀_pos)
    exact le_trans h1 (by linarith)
  have hv₀_upper : quadForm (A + H) v₀ ≤ (1 + r₀) * μ := by
    rw [quadForm_add]
    have h1 : quadForm H v₀ ≤ r₀ * quadForm A v₀ := le_of_abs_le (hrel v₀)
    rw [hv₀.2] at h1 ⊢
    linarith
  have hv_lower : (1 - r₀) * (μ + η) ≤ quadForm (A + H) v := by
    rw [quadForm_add]
    have h1 : -(r₀ * quadForm A v) ≤ quadForm H v := neg_le_of_abs_le (hrel v)
    have h2 : μ + η ≤ quadForm A v := hη v hv.1 hvnot
    have h3 : (1 - r₀) * (μ + η) ≤ (1 - r₀) * quadForm A v :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hstrict : (1 + r₀) * μ < (1 - r₀) * (μ + η) := by
    have h1 : r₀ ≤ η / (2 * (2 * μ + η)) := min_le_right _ _
    have h2 : r₀ * (2 * (2 * μ + η)) ≤ η := (le_div_iff₀ (by linarith)).mp h1
    linarith
  have hmin_le : arithmeticMin (A + H) ≤ quadForm (A + H) v₀ := arithmeticMin_le hAH_posDef hv₀.1
  rw [← hv.2] at hmin_le
  linarith

private lemma not_isExtreme_of_nonneg_minimal_trace_nonpos {n : ℕ} [NeZero n]
    {A H : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hH : H.IsHermitian) (hH0 : H ≠ 0)
    (hmin : ∀ v ∈ minimalVectors A, 0 ≤ quadForm H v)
    (htr : (A⁻¹ * H).trace ≤ 0) : ¬ IsExtreme A := by
  intro hExt
  rcases hExt with ⟨ε, hε, hExt⟩
  rcases exists_minimalVectors_subset_of_near hA with ⟨δ, hδ, hstab⟩
  let M : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, |H i j|
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |H i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hH_le : ∀ i j : Fin n, |H i j| ≤ M := by
    intro i j
    have h1 : |H i j| ≤ ∑ j' : Fin n, |H i j'| :=
      Finset.single_le_sum (f := fun j' => |H i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin n, |H i j'| ≤ ∑ i' : Fin n, ∑ j' : Fin n, |H i' j'| :=
      Finset.single_le_sum (f := fun i' => ∑ j' : Fin n, |H i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  let t : ℝ := min ε δ / (2 * M)
  have ht_pos : 0 < t := by positivity
  have htH_herm : (t • H).IsHermitian := by
    change (t • H)ᴴ = t • H
    rw [Matrix.conjTranspose_smul, star_trivial, hH.eq]
  have htH_small_ε : ∀ i j, |(t • H) i j| < ε := by
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht_pos]
    have h1 : t * |H i j| ≤ t * M := mul_le_mul_of_nonneg_left (hH_le i j) (le_of_lt ht_pos)
    have h2 : t * M = min ε δ / 2 := by dsimp [t]; field_simp [ne_of_gt hM_pos]
    linarith [min_le_left ε δ, lt_min hε hδ]
  have htH_small_δ : ∀ i j, |(t • H) i j| < δ := by
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht_pos]
    have h1 : t * |H i j| ≤ t * M := mul_le_mul_of_nonneg_left (hH_le i j) (le_of_lt ht_pos)
    have h2 : t * M = min ε δ / 2 := by dsimp [t]; field_simp [ne_of_gt hM_pos]
    linarith [min_le_right ε δ, lt_min hε hδ]
  rcases hstab (t • H) htH_herm htH_small_δ with ⟨hAtH_posDef, hsub⟩
  have hμ_ge : arithmeticMin A ≤ arithmeticMin (A + t • H) := by
    rcases minimalVectors_nonempty hAtH_posDef with ⟨v, hv⟩
    have hvA : v ∈ minimalVectors A := hsub hv
    have h1 : quadForm (A + t • H) v = arithmeticMin A + t * quadForm H v := by
      rw [quadForm_add, quadForm_smul, hvA.2]
    have h2 : 0 ≤ t * quadForm H v := mul_nonneg (le_of_lt ht_pos) (hmin v hvA)
    linarith [hv.2]
  have hdet_lt : (A + t • H).det < A.det := by
    refine det_lt_of_trace_nonpos hA htH_herm (smul_ne_zero (ne_of_gt ht_pos) hH0) hAtH_posDef ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) htr
  have hpow_lt : ((A + t • H).det) ^ ((1 : ℝ) / n) < (A.det) ^ ((1 : ℝ) / n) := by
    have hexp_pos : (0 : ℝ) < (1 : ℝ) / n := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      positivity
    exact Real.rpow_lt_rpow (le_of_lt (posDef_det_pos hAtH_posDef)) hdet_lt hexp_pos
  have hγ_gt : hermiteInvariant A < hermiteInvariant (A + t • H) := by
    unfold hermiteInvariant
    have h1 : arithmeticMin A / (A.det) ^ ((1 : ℝ) / n) <
        arithmeticMin A / ((A + t • H).det) ^ ((1 : ℝ) / n) :=
      div_lt_div_of_pos_left (arithmeticMin_pos hA)
        (Real.rpow_pos_of_pos (posDef_det_pos hAtH_posDef) _) hpow_lt
    have h2 : arithmeticMin A / ((A + t • H).det) ^ ((1 : ℝ) / n) ≤
        arithmeticMin (A + t • H) / ((A + t • H).det) ^ ((1 : ℝ) / n) :=
      div_le_div_of_nonneg_right hμ_ge
        (le_of_lt (Real.rpow_pos_of_pos (posDef_det_pos hAtH_posDef) _))
    linarith
  have hγ_le := hExt (t • H) htH_herm htH_small_ε hAtH_posDef
  linarith

/-! #### Voronoi's Theorem: Sufficiency (Perfect ∧ Eutactic ⇒ Strictly Extreme) -/

/-- **Voronoi's Theorem — Sufficiency (1908, Premier Mémoire):**
Every positive-definite quadratic form that is both **perfect** and **eutactic** is **strictly
extreme** (hence extreme). -/
theorem voronoi_perfect_eutactic_implies_strictly_extreme {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hPerf : IsPerfect A) (hEut : IsEutactic A) :
    IsStrictlyExtreme A := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμ_pos : 0 < arithmeticMin A := arithmeticMin_pos hA
  let μ : ℝ := arithmeticMin A
  rcases (isEutactic_iff_trace hA).mp hEut with ⟨S, c, hS_eq, hc_pos, htr_eut⟩
  have hS_ne : S.Nonempty := by
    rcases minimalVectors_nonempty hA with ⟨v, hv⟩
    exact ⟨v, by rw [← Finset.mem_coe, hS_eq]; exact hv⟩
  -- Define the compact sphere of unit-norm symmetric trace-zero directions in `MatEuc n`.
  let S₀ : Set (MatEuc n) :=
    Metric.sphere (0 : MatEuc n) 1 ∩
      ({ x : MatEuc n | ∀ i j : Fin n, eucToMat x i j = eucToMat x j i } ∩
       { x : MatEuc n | ⟪x, matToEuc A⁻¹⟫_ℝ = 0 })
  have hS₀_compact : IsCompact S₀ := by
    have hsym_closed : IsClosed { x : MatEuc n | ∀ i j : Fin n, eucToMat x i j = eucToMat x j i } := by
      have heq : { x : MatEuc n | ∀ i j : Fin n, eucToMat x i j = eucToMat x j i } =
          ⋂ i : Fin n, ⋂ j : Fin n, { x : MatEuc n | eucToMat x i j = eucToMat x j i } := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (continuous_eucToMat_entry i j) (continuous_eucToMat_entry j i)
    have htr_closed : IsClosed { x : MatEuc n | ⟪x, matToEuc A⁻¹⟫_ℝ = 0 } :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    exact (isCompact_sphere (0 : MatEuc n) 1).inter_right (hsym_closed.inter htr_closed)
  -- Helper: bound on entries of `A⁻¹ * K` in terms of `‖matToEuc K‖`.
  let CA : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, |A⁻¹ i j|
  have hCA_pos : 0 < CA := by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |A⁻¹ i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hAinv_le : ∀ i j : Fin n, |A⁻¹ i j| ≤ CA := by
    intro i j
    have h1 : |A⁻¹ i j| ≤ ∑ j' : Fin n, |A⁻¹ i j'| :=
      Finset.single_le_sum (f := fun j' => |A⁻¹ i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin n, |A⁻¹ i j'| ≤ ∑ i' : Fin n, ∑ j' : Fin n, |A⁻¹ i' j'| :=
      Finset.single_le_sum (f := fun i' => ∑ j' : Fin n, |A⁻¹ i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hA_max : ∃ MA > 0, ∀ i j : Fin n, |A i j| ≤ MA := by
    refine ⟨1 + ∑ i : Fin n, ∑ j : Fin n, |A i j|, ?_, fun i j => ?_⟩
    · have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    · have h1 : |A i j| ≤ ∑ j' : Fin n, |A i j'| :=
        Finset.single_le_sum (f := fun j' => |A i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ j' : Fin n, |A i j'| ≤ ∑ i' : Fin n, ∑ j' : Fin n, |A i' j'| :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin n, |A i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      linarith
  rcases hA_max with ⟨MA, hMA_pos, hA_le⟩
  -- For every `U ∈ S₀`, `min_{v ∈ S} quadForm (eucToMat U) v < 0`.
  have hgamma : ∃ γ > 0, ∀ x ∈ S₀, ∃ v ∈ S, quadForm (eucToMat x) v ≤ -γ := by
    by_cases hS₀ne : S₀.Nonempty
    · let φ : MatEuc n → ℝ := fun x => S.inf' hS_ne (fun v => quadForm (eucToMat x) v)
      have hφ_cont : Continuous φ := by
        have hinf_cont : ∀ (T : Finset (Fin n → ℤ)) (hT : T.Nonempty),
            Continuous (fun x : MatEuc n => T.inf' hT (fun v => quadForm (eucToMat x) v)) := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro hT; exact (Finset.not_nonempty_empty hT).elim
          | @insert a T ha ih =>
            intro _
            by_cases hTne : T.Nonempty
            · have heq : (fun x : MatEuc n =>
                  (insert a T).inf' (Finset.insert_nonempty a T) (fun v => quadForm (eucToMat x) v)) =
                  fun x => min (quadForm (eucToMat x) a)
                    (T.inf' hTne (fun v => quadForm (eucToMat x) v)) := by
                ext x; exact Finset.inf'_insert hTne _
              rw [heq]
              exact (continuous_quadForm_euc a).min (ih hTne)
            · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
              subst hTe
              simpa using continuous_quadForm_euc a
        exact hinf_cont S hS_ne
      rcases hS₀_compact.exists_isMaxOn hS₀ne hφ_cont.continuousOn with ⟨x₀, hx₀S₀, hx₀max⟩
      have hφx₀_neg : φ x₀ < 0 := by
        let U : Matrix (Fin n) (Fin n) ℝ := eucToMat x₀
        have hU_herm : U.IsHermitian := by
          change Uᴴ = U
          rw [Matrix.conjTranspose_eq_transpose_of_trivial]
          ext i j
          exact (hx₀S₀.2.1 j i)
        have hU_ne0 : U ≠ 0 := by
          intro hU0
          have hnorm1 : ‖x₀‖ = 1 := by simpa using hx₀S₀.1
          have hx₀0 : x₀ = 0 := by
            rw [← matToEuc_eucToMat x₀]
            change matToEuc U = 0
            rw [hU0, matToEuc_zero]
          rw [hx₀0, norm_zero] at hnorm1
          norm_num at hnorm1
        have hU_tr0 : (A⁻¹ * U).trace = 0 := by
          have h : ⟪x₀, matToEuc A⁻¹⟫_ℝ = 0 := hx₀S₀.2.2
          rw [← matToEuc_eucToMat x₀] at h
          change ⟪matToEuc U, matToEuc A⁻¹⟫_ℝ = 0 at h
          rw [inner_matToEuc_eq_trace U A⁻¹ (posDef_inv_isHermitian hA),
            Matrix.trace_mul_comm] at h
          exact h
        have hsum0 : ∑ v ∈ S, c v * quadForm U v = 0 := by
          rw [← htr_eut U hU_herm, hU_tr0]
        by_contra hnonneg
        push Not at hnonneg
        have hall_nonneg : ∀ v ∈ S, 0 ≤ quadForm U v := fun v hv =>
          le_trans hnonneg (Finset.inf'_le (fun w => quadForm U w) hv)
        have hall_zero : ∀ v ∈ S, quadForm U v = 0 := by
          have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg
            (fun v hv => mul_nonneg (le_of_lt (hc_pos v hv)) (hall_nonneg v hv))).mp hsum0
          intro v hv
          have := hterm0 v hv
          rcases mul_eq_zero.mp this with hc0 | hq0
          · exact absurd hc0 (ne_of_gt (hc_pos v hv))
          · exact hq0
        have hU0 : U = 0 := hPerf U hU_herm fun v hv =>
          hall_zero v (by rw [← Finset.mem_coe, hS_eq]; exact hv)
        exact hU_ne0 hU0
      refine ⟨-φ x₀, by linarith, fun x hxS₀ => ?_⟩
      rcases Finset.exists_mem_eq_inf' hS_ne (fun v => quadForm (eucToMat x) v) with ⟨v, hvS, hvEq⟩
      refine ⟨v, hvS, ?_⟩
      have hle : φ x ≤ φ x₀ := hx₀max hxS₀
      dsimp [φ] at hle
      linarith
    · refine ⟨1, zero_lt_one, fun x hx => (hS₀ne ⟨x, hx⟩).elim⟩
  rcases hgamma with ⟨γ, hγ_pos, hγ⟩
  -- Choose `ε > 0` small enough so that after normalizing `A + H = (1 + α)(A + K)` with
  -- `tr(A⁻¹ K) = 0`, `‖matToEuc K‖` is small enough for linear decrease of `μ` to beat
  -- quadratic decrease of `det`.
  let C_det : ℝ := ((Nat.factorial n : ℝ) * (3 : ℝ) ^ n) * ((n : ℝ) * CA) ^ 2 + 1
  have hC_det_pos : 0 < C_det := by positivity
  let kBound : ℝ := min (1 / (2 * (n : ℝ) * CA)) (min (μ / (2 * γ)) (γ / (2 * μ * C_det)))
  have hkBound_pos : 0 < kBound := by
    refine lt_min ?_ (lt_min ?_ ?_) <;> positivity
  let C_scale : ℝ := 2 * (n : ℝ) * (1 + (n : ℝ) * CA * MA) + 1
  have hC_scale_pos : 0 < C_scale := by positivity
  let ε : ℝ := min (1 / (2 * (n : ℝ) * CA)) (kBound / C_scale)
  have hε_pos : 0 < ε := lt_min (by positivity) (div_pos hkBound_pos hC_scale_pos)
  refine ⟨ε, hε_pos, fun H hH hHsmall hAH hnotprop => ?_⟩
  have hHle : ∀ i j, |H i j| ≤ ε := fun i j => le_of_lt (hHsmall i j)
  let α : ℝ := (A⁻¹ * H).trace / (n : ℝ)
  have hα_abs : |α| ≤ (n : ℝ) * CA * ε := by
    have htr_abs : |(A⁻¹ * H).trace| ≤ (n : ℝ) ^ 2 * CA * ε := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      calc |∑ i : Fin n, ∑ j : Fin n, A⁻¹ i j * H j i|
          ≤ ∑ i : Fin n, |∑ j : Fin n, A⁻¹ i j * H j i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A⁻¹ i j * H j i| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (CA * ε) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hAinv_le i j) (hHle j i) (abs_nonneg _) (le_of_lt hCA_pos)
        _ = (n : ℝ) ^ 2 * CA * ε := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            ring
    dsimp [α]
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    linarith
  have hα_le_half : |α| ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * (n : ℝ) * CA) := min_le_left _ _
    have h2 : (n : ℝ) * CA * ε ≤ (n : ℝ) * CA * (1 / (2 * (n : ℝ) * CA)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (n : ℝ) * CA * (1 / (2 * (n : ℝ) * CA)) = 1 / 2 := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hCA_pos]
    linarith
  have h1α_ge : (1 / 2 : ℝ) ≤ 1 + α := by linarith [(abs_le.mp hα_le_half).1]
  have h1α_pos : 0 < 1 + α := by linarith
  let K : Matrix (Fin n) (Fin n) ℝ := (1 + α)⁻¹ • (H - α • A)
  have hAK_eq : A + H = (1 + α) • (A + K) := by
    dsimp [K]
    rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt h1α_pos), one_smul, add_smul, one_smul]
    abel
  have hAK_posDef : (A + K).PosDef := by
    have heq : A + K = (1 + α)⁻¹ • (A + H) := by
      rw [hAK_eq, smul_smul, inv_mul_cancel₀ (ne_of_gt h1α_pos), one_smul]
    rw [heq]
    exact posDef_smul_real hAH (inv_pos.mpr h1α_pos)
  rw [hAK_eq, hermiteInvariant_smul hAK_posDef h1α_pos]
  have hK_herm : K.IsHermitian := by
    have h1 : (H - α • A).IsHermitian := by
      change (H - α • A)ᴴ = H - α • A
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial, hH.eq, hA.1.eq]
    change ((1 + α)⁻¹ • (H - α • A))ᴴ = (1 + α)⁻¹ • (H - α • A)
    rw [Matrix.conjTranspose_smul, star_trivial, h1.eq]
  have hK_ne0 : K ≠ 0 := by
    intro hK0
    have h1 : H - α • A = 0 := by
      have := congrArg (fun M => (1 + α) • M) hK0
      simpa [K, smul_smul, mul_inv_cancel₀ (ne_of_gt h1α_pos)] using this
    exact hnotprop α (sub_eq_zero.mp h1)
  have hK_tr0 : (A⁻¹ * K).trace = 0 := by
    dsimp [K]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, posDef_inv_mul hA, Matrix.trace_one,
      Fintype.card_fin]
    dsimp [α]
    field_simp [ne_of_gt hn_pos]
    ring
  -- Norm bound on `K`
  have hK_entry : ∀ i j, |K i j| ≤ 2 * (1 + (n : ℝ) * CA * MA) * ε := by
    intro i j
    dsimp [K]
    simp only [abs_mul, abs_of_pos (inv_pos.mpr h1α_pos)]
    have hinv_le : (1 + α)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h1α_pos (by norm_num)]
      linarith
    have hsub_le : |H i j - α * A i j| ≤ (1 + (n : ℝ) * CA * MA) * ε := by
      calc |H i j - α * A i j|
          ≤ |H i j| + |α * A i j| := abs_sub _ _
        _ = |H i j| + |α| * |A i j| := by rw [abs_mul]
        _ ≤ ε + ((n : ℝ) * CA * ε) * MA := by
            have := mul_le_mul hα_abs (hA_le i j) (abs_nonneg _) (by positivity)
            linarith [hHle i j]
        _ = (1 + (n : ℝ) * CA * MA) * ε := by ring
    calc (1 + α)⁻¹ * |H i j - α * A i j|
        ≤ 2 * ((1 + (n : ℝ) * CA * MA) * ε) :=
          mul_le_mul hinv_le hsub_le (abs_nonneg _) (by norm_num)
      _ = 2 * (1 + (n : ℝ) * CA * MA) * ε := by ring
  let t : ℝ := ‖matToEuc K‖
  have ht_pos : 0 < t := by
    dsimp [t]
    rw [norm_pos_iff]
    intro h0
    apply hK_ne0
    rw [← eucToMat_matToEuc K, h0]
    ext i j; rfl
  have ht_le_kBound : t < kBound := by
    have h1 : t ≤ (n : ℝ) * (2 * (1 + (n : ℝ) * CA * MA) * ε) :=
      norm_matToEuc_le_of_entry_bound K (by positivity) hK_entry
    have h2 : ε ≤ kBound / C_scale := min_le_right _ _
    have h3 : (n : ℝ) * (2 * (1 + (n : ℝ) * CA * MA)) < C_scale := by
      dsimp [C_scale]; linarith
    have h4 : (n : ℝ) * (2 * (1 + (n : ℝ) * CA * MA) * ε) =
        ((n : ℝ) * (2 * (1 + (n : ℝ) * CA * MA))) * ε := by ring
    have h5 : ((n : ℝ) * (2 * (1 + (n : ℝ) * CA * MA))) * ε < C_scale * ε :=
      mul_lt_mul_of_pos_right h3 hε_pos
    have h6 : C_scale * ε ≤ kBound := by
      rwa [le_div_iff₀ hC_scale_pos, mul_comm] at h2
    linarith
  -- Project `K` onto `S₀` to get `v ∈ S` with `quadForm K v ≤ -γ * t`
  let u : MatEuc n := t⁻¹ • matToEuc K
  have hu_mem : u ∈ S₀ := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (le_of_lt ht_pos))]
      exact inv_mul_cancel₀ (ne_of_gt ht_pos)
    · intro i j
      have hKt : Kᵀ = K := real_isHermitian_transpose hK_herm
      have hij : K i j = K j i := by
        have := congrFun (congrFun hKt j) i
        simpa using this
      change t⁻¹ * K i j = t⁻¹ * K j i
      rw [hij]
    · simp only [Set.mem_ofPred_eq, u, real_inner_smul_left,
        inner_matToEuc_eq_trace K A⁻¹ (posDef_inv_isHermitian hA),
        Matrix.trace_mul_comm K A⁻¹, hK_tr0, mul_zero]
  rcases hγ u hu_mem with ⟨v, hvS, hvle⟩
  have hv_min : v ∈ minimalVectors A := by rw [← hS_eq]; exact hvS
  have hKv_le : quadForm K v ≤ -γ * t := by
    have heq : eucToMat u = t⁻¹ • K := by
      ext i j; rfl
    rw [heq, quadForm_smul] at hvle
    have hmul := mul_le_mul_of_nonneg_left hvle (le_of_lt ht_pos)
    have h1 : t * (t⁻¹ * quadForm K v) = quadForm K v := by
      field_simp [ne_of_gt ht_pos]
    linarith
  have hμAK_le : arithmeticMin (A + K) ≤ μ - γ * t := by
    have h1 : arithmeticMin (A + K) ≤ quadForm (A + K) v := arithmeticMin_le hAK_posDef hv_min.1
    rw [quadForm_add, hv_min.2] at h1
    linarith
  -- Quadratic lower bound on `(A + K).det / A.det = (1 + A⁻¹ * K).det`
  let M : Matrix (Fin n) (Fin n) ℝ := A⁻¹ * K
  have hM_bound : ∀ i j, |M i j| ≤ (n : ℝ) * CA * t := by
    intro i j
    simp only [M, Matrix.mul_apply]
    calc |∑ k : Fin n, A⁻¹ i k * K k j|
        ≤ ∑ k : Fin n, |A⁻¹ i k * K k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, (CA * t) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hAinv_le i k) (abs_entry_le_norm_matToEuc K k j)
            (abs_nonneg _) (le_of_lt hCA_pos)
      _ = (n : ℝ) * CA * t := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hb_le1 : (n : ℝ) * CA * t ≤ 1 := by
    have h1 : t ≤ 1 / (2 * (n : ℝ) * CA) := le_of_lt (lt_of_lt_of_le ht_le_kBound (min_le_left _ _))
    have h2 : (n : ℝ) * CA * t ≤ (n : ℝ) * CA * (1 / (2 * (n : ℝ) * CA)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (n : ℝ) * CA * (1 / (2 * (n : ℝ) * CA)) = 1 / 2 := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hCA_pos]
    linarith
  have hdet_rem := abs_det_one_add_sub_one_add_trace_le M (by positivity) hb_le1 hM_bound
  rw [hK_tr0, add_zero] at hdet_rem
  have hdet_1M_ge : 1 - C_det * t ^ 2 ≤ (1 + M).det := by
    have h1 : -(((Nat.factorial n : ℝ) * (3 : ℝ) ^ n) * ((n : ℝ) * CA * t) ^ 2) ≤
        (1 + M).det - 1 := neg_le_of_abs_le hdet_rem
    have h2 : ((Nat.factorial n : ℝ) * (3 : ℝ) ^ n) * ((n : ℝ) * CA * t) ^ 2 ≤ C_det * t ^ 2 := by
      dsimp [C_det]; nlinarith [sq_nonneg t]
    linarith
  have hdet_AK_eq : (A + K).det = A.det * (1 + M).det := by
    have hfac : A + K = A * (1 + M) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, posDef_mul_inv hA, Matrix.one_mul]
    rw [hfac, Matrix.det_mul]
  -- Compare `(arithmeticMin (A + K) / μ)^n < (1 + M).det`
  have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
  have hratio_le : arithmeticMin (A + K) / μ ≤ 1 - (γ / μ) * t := by
    rw [div_le_iff₀ hμ_pos]
    have h1 : (1 - (γ / μ) * t) * μ = μ - γ * t := by field_simp [hμ_ne]
    linarith
  have hratio_pos : 0 < arithmeticMin (A + K) / μ :=
    div_pos (arithmeticMin_pos hAK_posDef) hμ_pos
  have h1_sub_le1 : 1 - (γ / μ) * t ≤ 1 := by
    have : 0 < (γ / μ) * t := by positivity
    linarith
  have h1_sub_nonneg : 0 ≤ 1 - (γ / μ) * t := by
    have ht1 : t ≤ μ / (2 * γ) :=
      le_of_lt (lt_of_lt_of_le ht_le_kBound (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h2 : (γ / μ) * t ≤ (γ / μ) * (μ / (2 * γ)) :=
      mul_le_mul_of_nonneg_left ht1 (by positivity)
    have h3 : (γ / μ) * (μ / (2 * γ)) = 1 / 2 := by
      field_simp [ne_of_gt hγ_pos, hμ_ne]
    linarith
  have hpow_le_lin : (arithmeticMin (A + K) / μ) ^ n ≤ 1 - (γ / μ) * t := by
    have h1 : (arithmeticMin (A + K) / μ) ^ n ≤ (1 - (γ / μ) * t) ^ n :=
      pow_le_pow_left₀ (le_of_lt hratio_pos) hratio_le n
    have h2 : (1 - (γ / μ) * t) ^ n ≤ (1 - (γ / μ) * t) ^ 1 :=
      pow_le_pow_of_le_one h1_sub_nonneg h1_sub_le1 (NeZero.one_le)
    simpa using le_trans h1 h2
  have hlin_lt_quad : 1 - (γ / μ) * t < 1 - C_det * t ^ 2 := by
    have ht2 : t < γ / (2 * μ * C_det) :=
      lt_of_lt_of_le ht_le_kBound (le_trans (min_le_right _ _) (min_le_right _ _))
    have h1 : C_det * t < γ / (2 * μ) := by
      have := (lt_div_iff₀ (show 0 < 2 * μ * C_det by positivity)).mp ht2
      rw [lt_div_iff₀ (show 0 < 2 * μ by positivity)]
      linarith
    have h2 : C_det * t < γ / μ := by
      have : 0 < γ / (2 * μ) := by positivity
      have : γ / μ = 2 * (γ / (2 * μ)) := by field_simp [ne_of_gt hμ_pos]
      linarith
    nlinarith
  have hpow_lt_det : (arithmeticMin (A + K) / μ) ^ n < (1 + M).det := by linarith
  -- Take `n`-th roots to conclude `hermiteInvariant (A + K) < hermiteInvariant A`!
  unfold hermiteInvariant
  have hdetA_pos : 0 < A.det := posDef_det_pos hA
  have hdetAK_pos : 0 < (A + K).det := posDef_det_pos hAK_posDef
  have h1M_pos : 0 < (1 + M).det := by
    have := hdet_AK_eq
    nlinarith
  have hroot_lt : arithmeticMin (A + K) / μ < ((1 + M).det) ^ ((1 : ℝ) / n) := by
    have hinv_pos : (0 : ℝ) < (1 : ℝ) / n := by positivity
    have h1 := Real.rpow_lt_rpow (le_of_lt (pow_pos hratio_pos n)) hpow_lt_det hinv_pos
    have h2 : ((arithmeticMin (A + K) / μ) ^ n) ^ ((1 : ℝ) / n) = arithmeticMin (A + K) / μ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hratio_pos)]
      have : (n : ℝ) * ((1 : ℝ) / n) = 1 := by field_simp [ne_of_gt hn_pos]
      rw [this, Real.rpow_one]
    rwa [h2] at h1
  rw [hdet_AK_eq, Real.mul_rpow (le_of_lt hdetA_pos) (le_of_lt h1M_pos)]
  have hdetA_rpow_pos : 0 < (A.det) ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos hdetA_pos _
  have h1M_rpow_pos : 0 < ((1 + M).det) ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos h1M_pos _
  rw [div_lt_div_iff₀ (mul_pos hdetA_rpow_pos h1M_rpow_pos) hdetA_rpow_pos]
  have hmul := (div_lt_iff₀ hμ_pos).mp hroot_lt
  have hstep : arithmeticMin (A + K) * (A.det) ^ ((1 : ℝ) / n) <
      (μ * ((1 + M).det) ^ ((1 : ℝ) / n)) * (A.det) ^ ((1 : ℝ) / n) :=
    mul_lt_mul_of_pos_right (by linarith) hdetA_rpow_pos
  linarith

/-- **Voronoi's Theorem — Sufficiency (weak form):**
Every perfect and eutactic positive-definite form is extreme. -/
theorem voronoi_perfect_eutactic_implies_extreme {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hPerf : IsPerfect A) (hEut : IsEutactic A) :
    IsExtreme A :=
  (voronoi_perfect_eutactic_implies_strictly_extreme hA hPerf hEut).isExtreme hA

/-! #### Voronoi's Theorem: Necessity (Extreme ⇒ Perfect ∧ Eutactic) -/

/-- **Voronoi's Theorem — Necessity (Perfection):**
Every extreme positive-definite quadratic form is perfect. -/
theorem voronoi_extreme_implies_perfect {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hExt : IsExtreme A) :
    IsPerfect A := by
  intro H hH hzero
  by_contra hH0
  by_cases htr : (A⁻¹ * H).trace ≤ 0
  · exact not_isExtreme_of_nonneg_minimal_trace_nonpos hA hH hH0
      (fun v hv => le_of_eq (hzero v hv).symm) htr hExt
  · have hnegH : (-H).IsHermitian := by
      change (-H)ᴴ = -H
      rw [Matrix.conjTranspose_neg, hH.eq]
    have hneg0 : -H ≠ 0 := neg_ne_zero.mpr hH0
    have hneg_min : ∀ v ∈ minimalVectors A, 0 ≤ quadForm (-H) v := by
      intro v hv
      have h1 : quadForm (-H) v = -quadForm H v := by
        rw [show -H = (-1 : ℝ) • H by simp, quadForm_smul]; ring
      rw [h1, hzero v hv, neg_zero]
    have hneg_tr : (A⁻¹ * (-H)).trace ≤ 0 := by
      rw [Matrix.mul_neg, Matrix.trace_neg]
      linarith
    exact not_isExtreme_of_nonneg_minimal_trace_nonpos hA hnegH hneg0 hneg_min hneg_tr hExt

private lemma hahn_banach_cone_sep {n : ℕ} {S : Finset (Fin n → ℤ)}
    (hSne : ∀ v ∈ S, v ≠ 0) {X₀ : Matrix (Fin n) (Fin n) ℝ} (hX₀ : X₀.IsHermitian)
    (hnot : matToEuc X₀ ∉
      { x : MatEuc n | ∃ d : (Fin n → ℤ) → ℝ,
        (∀ v ∈ S, 0 ≤ d v) ∧ x = ∑ v ∈ S, d v • matToEuc (rankOne v) }) :
    ∃ H : Matrix (Fin n) (Fin n) ℝ, H.IsHermitian ∧
      (∀ v ∈ S, 0 ≤ quadForm H v) ∧ (H * X₀).trace < 0 := by
  let C : Set (MatEuc n) :=
    { x : MatEuc n | ∃ d : (Fin n → ℤ) → ℝ,
      (∀ v ∈ S, 0 ≤ d v) ∧ x = ∑ v ∈ S, d v • matToEuc (rankOne v) }
  have hC_conv : Convex ℝ C := by
    rintro x ⟨dx, hdx, rfl⟩ y ⟨dy, hdy, rfl⟩ a b ha hb _
    refine ⟨fun v => a * dx v + b * dy v,
      fun v hv => add_nonneg (mul_nonneg ha (hdx v hv)) (mul_nonneg hb (hdy v hv)), ?_⟩
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [add_smul, smul_smul, smul_smul]
  have hC_closed : IsClosed C := by
    rw [← isSeqClosed_iff_isClosed]
    intro u x hu htend
    choose d hd_nonneg hd_eq using hu
    -- Bound `∑ v ∈ S, d k v` via inner product with `matToEuc 1`.
    have htr_tend : Tendsto (fun k => ⟪matToEuc (1 : Matrix (Fin n) (Fin n) ℝ), u k⟫_ℝ)
        atTop (𝓝 ⟪matToEuc (1 : Matrix (Fin n) (Fin n) ℝ), x⟫_ℝ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp htend
    have htr_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ⟪matToEuc (1 : Matrix (Fin n) (Fin n) ℝ), u k⟫_ℝ ≤ M := by
      rcases (htr_tend.isBoundedUnder_le) with ⟨M, hM⟩
      rw [Filter.eventually_map, Filter.eventually_atTop] at hM
      rcases hM with ⟨N, hN⟩
      let M' : ℝ := max (max 0 M) (∑ k ∈ Finset.range N,
        |⟪matToEuc (1 : Matrix (Fin n) (Fin n) ℝ), u k⟫_ℝ|)
      refine ⟨M', le_trans (le_max_left 0 M) (le_max_left _ _), fun k => ?_⟩
      by_cases hk : N ≤ k
      · exact le_trans (hN k hk) (le_trans (le_max_right 0 M) (le_max_left _ _))
      · push Not at hk
        have h1 : ⟪matToEuc (1 : Matrix (Fin n) (Fin n) ℝ), u k⟫_ℝ ≤
            |⟪matToEuc (1 : Matrix (Fin n) (Fin n) ℝ), u k⟫_ℝ| := le_abs_self _
        have h2 : |⟪matToEuc (1 : Matrix (Fin n) (Fin n) ℝ), u k⟫_ℝ| ≤
            ∑ j ∈ Finset.range N, |⟪matToEuc (1 : Matrix (Fin n) (Fin n) ℝ), u j⟫_ℝ| :=
          Finset.single_le_sum
            (f := fun j => |⟪matToEuc (1 : Matrix (Fin n) (Fin n) ℝ), u j⟫_ℝ|)
            (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hk)
        exact le_trans (le_trans h1 h2) (le_max_right _ _)
    rcases htr_bdd with ⟨M, hM_nn, hM_le⟩
    have hd_bdd : ∀ k : ℕ, ∀ v : S, d k v.1 ∈ Set.Icc (0 : ℝ) M := by
      intro k ⟨v, hv⟩
      refine ⟨hd_nonneg k v hv, ?_⟩
      have h1 : ∑ w ∈ S, d k w ≤ ⟪matToEuc (1 : Matrix (Fin n) (Fin n) ℝ), u k⟫_ℝ := by
        rw [hd_eq k, inner_sum]
        refine Finset.sum_le_sum fun w hw => ?_
        rw [real_inner_smul_right, inner_matToEuc_eq_trace 1 (rankOne w) (rankOne_isHermitian w),
          Matrix.one_mul]
        have hge1 : (1 : ℝ) ≤ (rankOne w).trace := trace_rankOne_ge_one (hSne w hw)
        nlinarith [hd_nonneg k w hw]
      have h2 : d k v ≤ ∑ w ∈ S, d k w :=
        Finset.single_le_sum (fun w hw => hd_nonneg k w hw) hv
      linarith [hM_le k]
    let Kbox : Set (S → ℝ) := Set.univ.pi (fun _ : S => Set.Icc (0 : ℝ) M)
    have hKbox_compact : IsCompact Kbox := isCompact_univ_pi fun _ => isCompact_Icc
    let seq : ℕ → S → ℝ := fun k v => d k v.1
    have hseq_mem : ∀ k, seq k ∈ Kbox := fun k v _ => hd_bdd k v
    rcases hKbox_compact.tendsto_subseq hseq_mem with ⟨dlim, hdlim_mem, φ, hφ_mono, hφ_tend⟩
    let d' : (Fin n → ℤ) → ℝ := fun v => if h : v ∈ S then dlim ⟨v, h⟩ else 0
    have hd'_nonneg : ∀ v ∈ S, 0 ≤ d' v := by
      intro v hv
      simp only [d', hv, ↓reduceDIte]
      exact (hdlim_mem ⟨v, hv⟩ (Set.mem_univ _)).1
    have hsum_tend : Tendsto (fun k => u (φ k)) atTop
        (𝓝 (∑ v ∈ S, d' v • matToEuc (rankOne v))) := by
      have heq : (fun k => u (φ k)) =
          fun k => ∑ v ∈ S.attach, seq (φ k) v • matToEuc (rankOne v.1) := by
        funext k
        rw [hd_eq (φ k)]
        exact (Finset.sum_attach S (fun v => d (φ k) v • matToEuc (rankOne v))).symm
      rw [heq]
      have htarget : ∑ v ∈ S, d' v • matToEuc (rankOne v) =
          ∑ v ∈ S.attach, dlim v • matToEuc (rankOne v.1) := by
        rw [← Finset.sum_attach S (fun v => d' v • matToEuc (rankOne v))]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [d', v.2]
      rw [htarget]
      refine tendsto_finsetSum _ fun v _ => ?_
      have hcoord : Tendsto (fun k => seq (φ k) v) atTop (𝓝 (dlim v)) :=
        (continuous_apply v).continuousAt.tendsto.comp hφ_tend
      exact hcoord.smul_const (matToEuc (rankOne v.1))
    have hsub_tend : Tendsto (fun k => u (φ k)) atTop (𝓝 x) :=
      htend.comp hφ_mono.tendsto_atTop
    have hx_eq : x = ∑ v ∈ S, d' v • matToEuc (rankOne v) :=
      tendsto_nhds_unique hsub_tend hsum_tend
    exact ⟨d', hd'_nonneg, hx_eq⟩
  rcases geometric_hahn_banach_point_closed hC_conv hC_closed hnot with ⟨f, u, hfx, hfC⟩
  have h0_mem : (0 : MatEuc n) ∈ C := ⟨fun _ => 0, fun _ _ => le_refl _, by simp⟩
  have hu_neg : u < 0 := by
    have := hfC 0 h0_mem
    rwa [map_zero] at this
  have hfx_neg : f (matToEuc X₀) < 0 := lt_trans hfx hu_neg
  have hfC_nonneg : ∀ z ∈ C, 0 ≤ f z := by
    intro z hz
    by_contra hneg
    push Not at hneg
    let t : ℝ := (|u| + 1) / (-f z)
    have ht_pos : 0 < t := div_pos (by linarith [abs_nonneg u]) (by linarith)
    have htz_mem : t • z ∈ C := by
      rcases hz with ⟨d, hd, rfl⟩
      refine ⟨fun v => t * d v, fun v hv => mul_nonneg (le_of_lt ht_pos) (hd v hv), ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [smul_smul]
    have h1 := hfC (t • z) htz_mem
    rw [map_smul, smul_eq_mul] at h1
    have h2 : t * f z = -(|u| + 1) := by
      have hfz : f z ≠ 0 := ne_of_lt hneg
      dsimp [t]
      field_simp [hfz]
    linarith [neg_abs_le u]
  -- Represent `f` by a symmetric matrix `H`.
  let H₀ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of (fun i j => f (matToEuc (Matrix.single i j (1 : ℝ))))
  let H : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (H₀ + H₀ᵀ)
  have hH_herm : H.IsHermitian := by
    change Hᴴ = H
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [H, Matrix.transpose_smul, Matrix.transpose_add, add_comm]
  have hf_eq : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsHermitian → f (matToEuc X) = (H * X).trace := by
    intro X hX
    have hXt : Xᵀ = X := real_isHermitian_transpose hX
    have hdecomp : X = ∑ i : Fin n, ∑ j : Fin n, X i j • Matrix.single i j (1 : ℝ) := by
      ext r c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro j _ hj; simp [hj]
        · intro hc; exact (hc (Finset.mem_univ c)).elim
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hi]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    have hf0 : f (matToEuc X) = ∑ i : Fin n, ∑ j : Fin n, X i j * H₀ i j := by
      conv_lhs => rw [hdecomp]
      rw [matToEuc_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [matToEuc_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [matToEuc_smul, map_smul, smul_eq_mul]
      rfl
    have htr_H : (H * X).trace = ∑ i : Fin n, ∑ j : Fin n, X i j * H₀ i j := by
      simp only [H, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      have h1 : ∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (H₀ i j + H₀ j i) * X j i =
          (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, H₀ i j * X j i) +
          (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, H₀ j i * X j i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h1]
      have hswap : ∑ i : Fin n, ∑ j : Fin n, H₀ j i * X j i =
          ∑ i : Fin n, ∑ j : Fin n, H₀ i j * X i j := by
        rw [Finset.sum_comm]
      have hsym_sum : ∑ i : Fin n, ∑ j : Fin n, H₀ i j * X j i =
          ∑ i : Fin n, ∑ j : Fin n, H₀ i j * X i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hXji : X j i = X i j := by
          have := congrFun (congrFun hXt i) j; simpa using this
        rw [hXji]
      rw [hswap, hsym_sum]
      have hcomm : ∑ i : Fin n, ∑ j : Fin n, H₀ i j * X i j =
          ∑ i : Fin n, ∑ j : Fin n, X i j * H₀ i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    rw [hf0, htr_H]
  refine ⟨H, hH_herm, fun v hv => ?_, ?_⟩
  · have hv_mem : matToEuc (rankOne v) ∈ C := by
      classical
      refine ⟨fun w => if w = v then 1 else 0, fun w _ => by dsimp; split_ifs <;> norm_num, ?_⟩
      simp [hv]
    have hnn := hfC_nonneg _ hv_mem
    rw [hf_eq (rankOne v) (rankOne_isHermitian v), trace_mul_rankOne] at hnn
    exact hnn
  · rwa [hf_eq X₀ hX₀] at hfx_neg

/-- **Voronoi's Theorem — Necessity (Eutaxy):**
Every extreme positive-definite quadratic form is eutactic. -/
theorem voronoi_extreme_implies_eutactic {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hExt : IsExtreme A) :
    IsEutactic A := by
  classical
  have hM_fin : (minimalVectors A).Finite := minimalVectors_finite hA
  let S : Finset (Fin n → ℤ) := hM_fin.toFinset
  have hS_eq : (S : Set (Fin n → ℤ)) = minimalVectors A := hM_fin.coe_toFinset
  have hS_ne0 : ∀ v ∈ S, v ≠ 0 := fun v hv =>
    (by rw [← hS_eq]; exact hv : v ∈ minimalVectors A).1
  let C : Set (MatEuc n) :=
    { x : MatEuc n | ∃ d : (Fin n → ℤ) → ℝ,
      (∀ v ∈ S, 0 ≤ d v) ∧ x = ∑ v ∈ S, d v • matToEuc (rankOne v) }
  by_contra hNotEut
  -- Case 1: `A⁻¹ ∉ C`
  by_cases hAinv_mem : matToEuc A⁻¹ ∈ C
  · -- Case 2: `A⁻¹ ∈ C`, yet `A⁻¹ - (k + 1)⁻¹ • w₀ ∉ C` for every `k : ℕ`.
    let w₀ : Matrix (Fin n) (Fin n) ℝ := ∑ v ∈ S, rankOne v
    have hw₀_herm : w₀.IsHermitian := by
      change w₀ᴴ = w₀
      simp only [w₀, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun v _ => (rankOne_isHermitian v).eq
    have hnot_shift : ∀ k : ℕ, matToEuc (A⁻¹ - ((k + 1 : ℝ)⁻¹) • w₀) ∉ C := by
      intro k hmem
      rcases hmem with ⟨d, hd_nn, hdeq⟩
      have hmat_eq : A⁻¹ - ((k + 1 : ℝ)⁻¹) • w₀ = ∑ v ∈ S, d v • rankOne v := by
        simp_rw [← matToEuc_smul] at hdeq
        rw [← matToEuc_sum] at hdeq
        have := congrArg eucToMat hdeq
        simpa [eucToMat_matToEuc] using this
      apply hNotEut
      refine ⟨S, fun v => d v + (k + 1 : ℝ)⁻¹, hS_eq, fun v hv => ?_, ?_⟩
      · have hpos : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := by positivity
        linarith [hd_nn v hv]
      · have h1 : A⁻¹ = (∑ v ∈ S, d v • rankOne v) + ((k + 1 : ℝ)⁻¹) • w₀ := by
          exact sub_eq_iff_eq_add.mp hmat_eq
        rw [h1]
        dsimp [w₀]
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [add_smul]
    have hsep : ∀ k : ℕ, ∃ H : Matrix (Fin n) (Fin n) ℝ, H.IsHermitian ∧
        (∀ v ∈ S, 0 ≤ quadForm H v) ∧
        (H * (A⁻¹ - ((k + 1 : ℝ)⁻¹) • w₀)).trace < 0 := by
      intro k
      have hX_herm : (A⁻¹ - ((k + 1 : ℝ)⁻¹) • w₀).IsHermitian := by
        change (A⁻¹ - ((k + 1 : ℝ)⁻¹) • w₀)ᴴ = A⁻¹ - ((k + 1 : ℝ)⁻¹) • w₀
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
          (posDef_inv_isHermitian hA).eq, hw₀_herm.eq]
      exact hahn_banach_cone_sep hS_ne0 hX_herm (hnot_shift k)
    choose Hseq hHseq_herm hHseq_min hHseq_lt using hsep
    have hHseq_ne0 : ∀ k, Hseq k ≠ 0 := by
      intro k h0
      have h := hHseq_lt k
      rw [h0, Matrix.zero_mul, Matrix.trace_zero] at h
      exact lt_irrefl 0 h
    let Useq : ℕ → MatEuc n := fun k => (‖matToEuc (Hseq k)‖)⁻¹ • matToEuc (Hseq k)
    have hUseq_sphere : ∀ k, Useq k ∈ Metric.sphere (0 : MatEuc n) 1 := by
      intro k
      have hnorm_pos : 0 < ‖matToEuc (Hseq k)‖ := by
        rw [norm_pos_iff]
        intro h0
        apply hHseq_ne0 k
        rw [← eucToMat_matToEuc (Hseq k), h0]
        ext i j; rfl
      simp only [Metric.mem_sphere, dist_zero_right, Useq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hnorm_pos))]
      exact inv_mul_cancel₀ (ne_of_gt hnorm_pos)
    rcases (isCompact_sphere (0 : MatEuc n) 1).tendsto_subseq hUseq_sphere with
      ⟨u, hu_sphere, φ, hφ_mono, hφ_tend⟩
    let U : Matrix (Fin n) (Fin n) ℝ := eucToMat u
    have hU_herm : U.IsHermitian := by
      change Uᴴ = U
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      have h1 : Tendsto (fun k => eucToMat (Useq (φ k)) i j) atTop (𝓝 (U i j)) :=
        (continuous_eucToMat_entry i j).continuousAt.tendsto.comp hφ_tend
      have h2 : Tendsto (fun k => eucToMat (Useq (φ k)) j i) atTop (𝓝 (U j i)) :=
        (continuous_eucToMat_entry j i).continuousAt.tendsto.comp hφ_tend
      have heq : (fun k => eucToMat (Useq (φ k)) i j) =
          fun k => eucToMat (Useq (φ k)) j i := by
        ext k
        have hHt : (Hseq (φ k))ᵀ = Hseq (φ k) := real_isHermitian_transpose (hHseq_herm (φ k))
        have hij : Hseq (φ k) i j = Hseq (φ k) j i := by
          have := congrFun (congrFun hHt j) i; simpa using this
        change (‖matToEuc (Hseq (φ k))‖)⁻¹ * Hseq (φ k) i j =
          (‖matToEuc (Hseq (φ k))‖)⁻¹ * Hseq (φ k) j i
        rw [hij]
      rw [heq] at h1
      exact tendsto_nhds_unique h2 h1
    have hU_ne0 : U ≠ 0 := by
      intro hU0
      have hnorm1 : ‖u‖ = 1 := by simpa using hu_sphere
      have hu0 : u = 0 := by
        rw [← matToEuc_eucToMat u]
        change matToEuc U = 0
        rw [hU0, matToEuc_zero]
      rw [hu0, norm_zero] at hnorm1
      norm_num at hnorm1
    have hU_min : ∀ v ∈ minimalVectors A, 0 ≤ quadForm U v := by
      intro v hv
      have hvS : v ∈ S := by rw [← Finset.mem_coe, hS_eq]; exact hv
      have htend_q : Tendsto (fun k => quadForm (eucToMat (Useq (φ k))) v) atTop
          (𝓝 (quadForm U v)) :=
        (continuous_quadForm_euc v).continuousAt.tendsto.comp hφ_tend
      have hnn : ∀ k, 0 ≤ quadForm (eucToMat (Useq (φ k))) v := by
        intro k
        have heq : eucToMat (Useq (φ k)) = (‖matToEuc (Hseq (φ k))‖)⁻¹ • Hseq (φ k) := by
          ext i j; rfl
        rw [heq, quadForm_smul]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hHseq_min (φ k) v hvS)
      exact ge_of_tendsto htend_q (Eventually.of_forall hnn)
    have hU_tr_le : (A⁻¹ * U).trace ≤ 0 := by
      have htend_tr : Tendsto (fun k => ⟪Useq (φ k), matToEuc A⁻¹⟫_ℝ) atTop
          (𝓝 ⟪u, matToEuc A⁻¹⟫_ℝ) :=
        (continuous_id.inner continuous_const).continuousAt.tendsto.comp hφ_tend
      have hupper : ∀ k, ⟪Useq (φ k), matToEuc A⁻¹⟫_ℝ ≤
          ((φ k + 1 : ℝ)⁻¹) * ‖matToEuc w₀‖ := by
        intro k
        have hnorm_pos : 0 < ‖matToEuc (Hseq (φ k))‖ := by
          rw [norm_pos_iff]
          intro h0
          apply hHseq_ne0 (φ k)
          rw [← eucToMat_matToEuc (Hseq (φ k)), h0]
          ext i j; rfl
        have hlt := hHseq_lt (φ k)
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hlt
        have h1 : (Hseq (φ k) * A⁻¹).trace < ((φ k + 1 : ℝ)⁻¹) * (Hseq (φ k) * w₀).trace := by
          linarith
        have h2 : ⟪Useq (φ k), matToEuc A⁻¹⟫_ℝ <
            ((φ k + 1 : ℝ)⁻¹) * ⟪Useq (φ k), matToEuc w₀⟫_ℝ := by
          simp only [Useq, real_inner_smul_left,
            inner_matToEuc_eq_trace _ A⁻¹ (posDef_inv_isHermitian hA),
            inner_matToEuc_eq_trace _ w₀ hw₀_herm]
          have := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hnorm_pos)
          linarith
        have hcs : ⟪Useq (φ k), matToEuc w₀⟫_ℝ ≤ ‖matToEuc w₀‖ := by
          have h := real_inner_le_norm (Useq (φ k)) (matToEuc w₀)
          have hnorm1 : ‖Useq (φ k)‖ = 1 := by simpa using hUseq_sphere (φ k)
          rw [hnorm1, one_mul] at h
          exact h
        have h3 : ((φ k + 1 : ℝ)⁻¹) * ⟪Useq (φ k), matToEuc w₀⟫_ℝ ≤
            ((φ k + 1 : ℝ)⁻¹) * ‖matToEuc w₀‖ :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        linarith
      have htend_rhs : Tendsto (fun k => ((φ k + 1 : ℝ)⁻¹) * ‖matToEuc w₀‖) atTop (𝓝 0) := by
        have hnat : Tendsto (fun k : ℕ => ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
            simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          exact h1.comp hφ_mono.tendsto_atTop
        simpa using hnat.mul_const ‖matToEuc w₀‖
      have hle0 : ⟪u, matToEuc A⁻¹⟫_ℝ ≤ 0 :=
        le_of_tendsto_of_tendsto htend_tr htend_rhs (Eventually.of_forall hupper)
      rw [← matToEuc_eucToMat u, inner_matToEuc_eq_trace U A⁻¹ (posDef_inv_isHermitian hA),
        Matrix.trace_mul_comm] at hle0
      exact hle0
    exact not_isExtreme_of_nonneg_minimal_trace_nonpos hA hU_herm hU_ne0 hU_min hU_tr_le hExt
  · -- Case 1: `A⁻¹ ∉ C`, direct Hahn–Banach separation!
    rcases hahn_banach_cone_sep hS_ne0 (posDef_inv_isHermitian hA) hAinv_mem with
      ⟨H, hH_herm, hH_min, hH_tr⟩
    have hH_ne0 : H ≠ 0 := by
      intro h0
      rw [h0, Matrix.zero_mul, Matrix.trace_zero] at hH_tr
      exact lt_irrefl 0 hH_tr
    rw [Matrix.trace_mul_comm] at hH_tr
    exact not_isExtreme_of_nonneg_minimal_trace_nonpos hA hH_herm hH_ne0
      (fun v hv => hH_min v (by rw [← Finset.mem_coe, hS_eq]; exact hv)) (le_of_lt hH_tr) hExt

/-- **Voronoi's Theorem — Necessity:**
Every extreme positive-definite quadratic form is both perfect and eutactic. -/
theorem voronoi_extreme_implies_perfect_and_eutactic {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hExt : IsExtreme A) :
    IsPerfect A ∧ IsEutactic A :=
  ⟨voronoi_extreme_implies_perfect hA hExt, voronoi_extreme_implies_eutactic hA hExt⟩

/-- **Voronoi's Theorem (1908, Premier Mémoire):**
A positive-definite quadratic form in `n ≥ 1` variables is **extreme** (a local maximum of
Hermite's invariant) if and only if it is both **perfect** and **eutactic**. -/
theorem voronoi_theorem {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    IsExtreme A ↔ IsPerfect A ∧ IsEutactic A :=
  ⟨voronoi_extreme_implies_perfect_and_eutactic hA,
    fun ⟨hP, hE⟩ => voronoi_perfect_eutactic_implies_extreme hA hP hE⟩

/-- **Strictness of Extreme Forms (Corollary of Voronoi's Theorem):**
Every extreme positive-definite quadratic form is automatically strictly extreme. -/
theorem voronoi_extreme_iff_strictly_extreme {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    IsExtreme A ↔ IsStrictlyExtreme A :=
  ⟨fun hExt =>
      let ⟨hP, hE⟩ := voronoi_extreme_implies_perfect_and_eutactic hA hExt
      voronoi_perfect_eutactic_implies_strictly_extreme hA hP hE,
    fun hS => hS.isExtreme hA⟩

end VoronoiTheorem

/-! ### Section 5: Explicit Verification of the Hexagonal Lattice Form `A₂` -/

section HexagonalA2

/-- The Gram matrix of the planar hexagonal (triangular) lattice `A₂`: `!![2, 1; 1, 2]`. -/
def hexagonalA2 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

/-- Explicit evaluation `Q_{A₂}(a, b) = 2 a² + 2 a b + 2 b² = a² + b² + (a + b)²`. -/
lemma hexagonalA2_quadForm (v : Fin 2 → ℤ) :
    quadForm hexagonalA2 v =
      (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 + ((v 0 : ℝ) + (v 1 : ℝ)) ^ 2 := by
  simp only [quadForm, hexagonalA2, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `A₂` is symmetric positive definite. -/
theorem hexagonalA2_posDef : hexagonalA2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · change hexagonalA2ᴴ = hexagonalA2
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hexagonalA2]
  · have hval : star x ⬝ᵥ (hexagonalA2 *ᵥ x) =
        (x 0) ^ 2 + (x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
      simp only [star_trivial, hexagonalA2, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hval]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]

/-- `det(A₂) = 3`. -/
theorem hexagonalA2_det : hexagonalA2.det = 3 := by
  rw [hexagonalA2, Matrix.det_fin_two]
  norm_num

/-- `A₂⁻¹ = !![2 / 3, -1 / 3; -1 / 3, 2 / 3]`. -/
theorem hexagonalA2_inv : hexagonalA2⁻¹ = !![(2 / 3 : ℝ), -1 / 3; -1 / 3, 2 / 3] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hexagonalA2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma hexagonalA2_quadForm_ge_two {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    2 ≤ quadForm hexagonalA2 v := by
  rw [hexagonalA2_quadForm]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h; apply hv; ext i; fin_cases i; exact h.1; exact h.2
  have hint : (2 : ℤ) ≤ (v 0) ^ 2 + (v 1) ^ 2 + (v 0 + v 1) ^ 2 := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := hne.resolve_left (not_not.mpr h0)
      have hsq : (1 : ℤ) ≤ (v 1) ^ 2 := by nlinarith [Int.one_le_abs h1, sq_abs (v 1)]
      rw [h0]; nlinarith
    · by_cases h1 : v 1 = 0
      · have hsq : (1 : ℤ) ≤ (v 0) ^ 2 := by nlinarith [Int.one_le_abs h0, sq_abs (v 0)]
        rw [h1]; nlinarith
      · have hsq0 : (1 : ℤ) ≤ (v 0) ^ 2 := by nlinarith [Int.one_le_abs h0, sq_abs (v 0)]
        have hsq1 : (1 : ℤ) ≤ (v 1) ^ 2 := by nlinarith [Int.one_le_abs h1, sq_abs (v 1)]
        nlinarith [sq_nonneg (v 0 + v 1)]
  exact_mod_cast hint

/-- The arithmetic minimum of the hexagonal form `A₂` is `2`. -/
theorem hexagonalA2_arithmeticMin : arithmeticMin hexagonalA2 = 2 := by
  apply le_antisymm
  · have he : (![1, 0] : Fin 2 → ℤ) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    have h1 := arithmeticMin_le hexagonalA2_posDef he
    have h2 : quadForm hexagonalA2 ![1, 0] = 2 := by
      rw [hexagonalA2_quadForm]; norm_num
    linarith
  · rcases minimalVectors_nonempty hexagonalA2_posDef with ⟨v, hv⟩
    linarith [hexagonalA2_quadForm_ge_two hv.1, hv.2]

/-- The 6 minimal vectors of `A₂` are precisely `±(1, 0)`, `±(0, 1)`, and `±(1, -1)`. -/
theorem hexagonalA2_minimalVectors :
    minimalVectors hexagonalA2 =
      {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1]} := by
  ext v
  simp only [minimalVectors, Set.mem_ofPred_eq, hexagonalA2_arithmeticMin, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hvne, hq⟩
    rw [hexagonalA2_quadForm] at hq
    have hint : (v 0) ^ 2 + (v 1) ^ 2 + (v 0 + v 1) ^ 2 = 2 := by exact_mod_cast hq
    have hv0_le : (v 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 0 + v 1)]
    have hv1_le : (v 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]
    have hcases0 : v 0 = -1 ∨ v 0 = 0 ∨ v 0 = 1 := by
      have : -1 ≤ v 0 ∧ v 0 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    have hcases1 : v 1 = -1 ∨ v 1 = 0 ∨ v 1 = 1 := by
      have : -1 ≤ v 1 ∧ v 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    have hvec : ∀ a b : ℤ, v 0 = a → v 1 = b → v = ![a, b] := by
      intro a b ha hb; ext i; fin_cases i <;> simp [ha, hb]
    rcases hcases0 with h0 | h0 | h0 <;> rcases hcases1 with h1 | h1 | h1
    · exfalso; rw [h0, h1] at hint; omega
    · right; left; exact hvec (-1) 0 h0 h1
    · right; right; right; right; right; exact hvec (-1) 1 h0 h1
    · right; right; right; left; exact hvec 0 (-1) h0 h1
    · exfalso; rw [h0, h1] at hint; omega
    · right; right; left; exact hvec 0 1 h0 h1
    · right; right; right; right; left; exact hvec 1 (-1) h0 h1
    · left; exact hvec 1 0 h0 h1
    · exfalso; rw [h0, h1] at hint; omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨by intro h; have := congrFun h 0; simp at this, ?_⟩
      rw [hexagonalA2_quadForm]; norm_num
    · refine ⟨by intro h; have := congrFun h 0; simp at this, ?_⟩
      rw [hexagonalA2_quadForm]; norm_num
    · refine ⟨by intro h; have := congrFun h 1; simp at this, ?_⟩
      rw [hexagonalA2_quadForm]; norm_num
    · refine ⟨by intro h; have := congrFun h 1; simp at this, ?_⟩
      rw [hexagonalA2_quadForm]; norm_num
    · refine ⟨by intro h; have := congrFun h 0; simp at this, ?_⟩
      rw [hexagonalA2_quadForm]; norm_num
    · refine ⟨by intro h; have := congrFun h 0; simp at this, ?_⟩
      rw [hexagonalA2_quadForm]; norm_num

/-- The hexagonal form `A₂` is **perfect**. -/
theorem hexagonalA2_isPerfect : IsPerfect hexagonalA2 := by
  intro H hH hzero
  have hHt : Hᵀ = H := real_isHermitian_transpose hH
  have hsym : H 1 0 = H 0 1 := by
    have := congrFun (congrFun hHt 0) 1; simpa using this
  have hmem1 : (![1, 0] : Fin 2 → ℤ) ∈ minimalVectors hexagonalA2 := by
    rw [hexagonalA2_minimalVectors]; simp
  have hmem2 : (![0, 1] : Fin 2 → ℤ) ∈ minimalVectors hexagonalA2 := by
    rw [hexagonalA2_minimalVectors]; simp
  have hmem3 : (![1, -1] : Fin 2 → ℤ) ∈ minimalVectors hexagonalA2 := by
    rw [hexagonalA2_minimalVectors]; simp
  have h1 : H 0 0 = 0 := by
    have h := hzero ![1, 0] hmem1
    simp [quadForm, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h
    exact h
  have h2 : H 1 1 = 0 := by
    have h := hzero ![0, 1] hmem2
    simp [quadForm, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h
    exact h
  have h3 : H 0 1 = 0 := by
    have h := hzero ![1, -1] hmem3
    simp [quadForm, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, hsym]

/-- The hexagonal form `A₂` is **eutactic**, with explicit uniform eutaxy weight `1 / 6` on each
of its 6 minimal vectors (`A₂⁻¹ = ∑_{v ∈ M(A₂)} (1 / 6) · v vᵀ`). -/
theorem hexagonalA2_isEutactic : IsEutactic hexagonalA2 := by
  let S : Finset (Fin 2 → ℤ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1]}
  refine ⟨S, fun _ => (1 / 6 : ℝ), ?_, fun _ _ => by norm_num, ?_⟩
  · rw [hexagonalA2_minimalVectors]
    simp [S]
  · rw [hexagonalA2_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, rankOne, Matrix.sum_apply] <;> norm_num

/-- Hermite's invariant of the hexagonal lattice form `A₂` equals `2 / √3`. -/
theorem hexagonalA2_hermiteInvariant : hermiteInvariant hexagonalA2 = 2 / Real.sqrt 3 := by
  unfold hermiteInvariant
  rw [hexagonalA2_arithmeticMin, hexagonalA2_det, Real.sqrt_eq_rpow]
  norm_num

/-- **Optimality of the Hexagonal Lattice (Voronoi 1908):**
By Voronoi's Theorem, the hexagonal lattice form `A₂` is strictly extreme (and hence extreme). -/
theorem hexagonalA2_isStrictlyExtreme : IsStrictlyExtreme hexagonalA2 :=
  voronoi_perfect_eutactic_implies_strictly_extreme
    hexagonalA2_posDef hexagonalA2_isPerfect hexagonalA2_isEutactic

theorem hexagonalA2_isExtreme : IsExtreme hexagonalA2 :=
  (voronoi_theorem hexagonalA2_posDef).mpr ⟨hexagonalA2_isPerfect, hexagonalA2_isEutactic⟩

end HexagonalA2

end SovietLean.Voronoi1908
