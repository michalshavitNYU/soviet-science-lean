module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# V. I. Arnold (1963), *Small denominators and problems of stability of motion in classical and celestial mechanics*

Original title: *Малые знаменатели и проблемы устойчивости движения в классической и небесной
механике* (*Malye znamenateli i problemy ustoichivosti dvizheniya v klassicheskoi i nebesnoi
mekhanike*), *Uspekhi Matematicheskikh Nauk* **18** (1963), no. 6(114), 91–192
(English translation: *Russian Mathematical Surveys* **18** (1963), no. 6, 85–191).

Entry: `entries/mechanics/1963-arnold-small-denominators/`.

## Main results formalized

1. **Canonical Symplectic Form, Symplectic Group $\mathrm{Sp}(2n)$, and Poisson Bracket:**
   - Standard symplectic matrix `sympJ n = !![0, I; -I, 0]` (`sympJ_transpose`, `sympJ_sq`,
     `sympJ_det`) and canonical symplectic bilinear form `sympForm` (antisymmetry, bilinearity,
     and nondegeneracy `sympForm_nondegenerate`).
   - Symplectic matrices `IsSymplecticMatrix M` (`Mᵀ J M = J`): group closure (`1`, `*`, `ᵀ`,
     `⁻¹`), symplectic transvections, and **Liouville determinant preservation**
     (`isSymplecticMatrix_det_eq_one : M.det = 1` for all `n : ℕ`!).
   - Canonical **Poisson bracket** `{F, G}`: antisymmetry, bilinearity, **Leibniz rule**
     (`poissonBracket_mul`), **Jacobi identity** (`poissonBracket_jacobi` for `C²` functions via
     Schwarz symmetry of second Fréchet derivatives), **Hamiltonian flow derivative & conservation**
     (`hamFlow_deriv_eq_poisson`, `hamFlow_energy_conserved`, `firstIntegral_iff_poisson_zero`),
     and **Liouville's divergence-free theorem** (`hamVec_div_zero`).

2. **Lagrangian Subspaces & Liouville–Arnold Involutivity Theorem:**
   - Symplectic orthogonal complement `sympOrthogonal W`, dimension identity
     `finrank_sympOrthogonal` (`dim W + dim Wᗮ = 2n`), maximal isotropic bound
     `isIsotropic_finrank_le` (`dim W ≤ n`), and characterization
     `isLagrangian_iff_eq_sympOrthogonal` (`IsLagrangian W ↔ Wᗮ = W`).
   - **Liouville–Arnold Involutivity Theorem** (`involution_spans_lagrangian`): given `n`
     independent first integrals `F_1, …, F_n` in pairwise involution (`{F_i, F_j} = 0`), their
     Hamiltonian vector fields `X_i` are linearly independent, tangent to the joint level set, and
     span an `n`-dimensional Lagrangian subspace coinciding with `⋂ j, ker(dF_j)`.

3. **Arnold's Discrete-Subgroup & Invariant-Torus Classification Lemma and Quasi-Periodic Ergodicity:**
   - **Discrete subgroups of $\mathbb{R}^n$ are free abelian lattices of rank $k \le n$**
     (`discrete_addSubgroup_free_basis`).
   - **Compact quotient $\Rightarrow$ full-rank lattice $k = n$** (`compact_quotient_full_rank`)
     and **Arnold's torus classification** (`arnold_torus_homeomorph`): every compact quotient
     $\mathbb{R}^n / \Gamma$ by a discrete subgroup $\Gamma$ is topologically and additively
     isomorphic to the standard $n$-torus $\mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n$.
   - **Quasi-periodic linear flow & non-resonant ergodicity**
     (`torus_quasiperiodic_flow`, `nonresonant_time_average_eq_space_average`): along a
     non-resonant frequency vector $\omega \in \mathbb{R}^n$, the time average of every
     trigonometric polynomial on $\mathbb{T}^n$ converges to its constant Fourier mode
     (space average).

4. **Canonical Action–Angle Coordinates for Integrable $n$-DOF Harmonic Oscillators:**
   - Explicit action–angle transformation `(θ, I) ↦ (q, p)` with
     `q_i = √(2 I_i / ω_i) sin θ_i`, `p_i = √(2 I_i ω_i) cos θ_i`.
   - Proof that its Jacobian is strictly symplectic (`actionAngle_isSymplecticMatrix`,
     `actionAngle_jacobian_det_eq_one`), that the Hamiltonian reduces to `∑ i, ω_i I_i`
     (`actionAngle_hamiltonian`), and that Hamilton's equations reduce to `I_i' = 0, θ_i' = ω_i`
     (`action_angle_canonical`).
-/

@[expose] public section

namespace SovietLean.Arnold1963

open Matrix Finset

/-! ## 1. Canonical Phase Space, Symplectic Matrix, and Symplectic Form -/

/-- Canonical `2n`-dimensional phase space `ℝ^{2n}` indexed by `Fin n ⊕ Fin n`, where
`Sum.inl i` represents the position coordinate `q_i` and `Sum.inr i` represents the conjugate
momentum `p_i`. -/
abbrev Phase (n : ℕ) := Fin n ⊕ Fin n → ℝ

/-- Position coordinate `q_i` of a phase-space point `x`. -/
def qCoord {n : ℕ} (x : Phase n) (i : Fin n) : ℝ := x (Sum.inl i)

/-- Momentum coordinate `p_i` of a phase-space point `x`. -/
def pCoord {n : ℕ} (x : Phase n) (i : Fin n) : ℝ := x (Sum.inr i)

/-- Construct a phase-space point `(q, p)` from position `q` and momentum `p`. -/
def phaseOfQP {n : ℕ} (q p : Fin n → ℝ) : Phase n := Sum.elim q p

private lemma mulVec_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (u : κ → ℝ) (v : ι → ℝ) :
    (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The standard `2n × 2n` symplectic matrix `J = !![0, I; -I, 0]`. -/
def sympJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0

theorem sympJ_eq_neg_J (n : ℕ) : sympJ n = -Matrix.J (Fin n) ℝ := by
  ext i j
  cases i <;> cases j <;> simp [sympJ, Matrix.J, Matrix.fromBlocks]

/-- `Jᵀ = -J`: the standard symplectic matrix is skew-symmetric. -/
theorem sympJ_transpose (n : ℕ) : (sympJ n)ᵀ = -sympJ n := by
  ext i j
  cases i <;> cases j <;> simp [sympJ, Matrix.fromBlocks, Matrix.one_apply, eq_comm]

theorem sympJ_antisymm (n : ℕ) (a b : Fin n ⊕ Fin n) :
    sympJ n b a = -sympJ n a b := by
  have h := congrFun (congrFun (sympJ_transpose n) a) b
  simpa [Matrix.transpose_apply] using h

/-- `J² = -I`: `J` is a complex structure on `ℝ^{2n}`. -/
theorem sympJ_sq (n : ℕ) : sympJ n * sympJ n = -1 := by
  rw [sympJ_eq_neg_J, neg_mul_neg, Matrix.J_squared]

theorem sympJ_transpose_mul_self (n : ℕ) : (sympJ n)ᵀ * sympJ n = 1 := by
  rw [sympJ_transpose, neg_mul, sympJ_sq, neg_neg]

theorem sympJ_mul_transpose (n : ℕ) : sympJ n * (sympJ n)ᵀ = 1 := by
  rw [sympJ_transpose, mul_neg, sympJ_sq, neg_neg]

theorem sympJ_mulVec_inl {n : ℕ} (v : Phase n) (i : Fin n) :
    (sympJ n *ᵥ v) (Sum.inl i) = v (Sum.inr i) := by
  simp [sympJ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

theorem sympJ_mulVec_inr {n : ℕ} (v : Phase n) (i : Fin n) :
    (sympJ n *ᵥ v) (Sum.inr i) = -v (Sum.inl i) := by
  simp [sympJ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

theorem sympJ_mulVec_sympJ_mulVec {n : ℕ} (v : Phase n) :
    sympJ n *ᵥ (sympJ n *ᵥ v) = -v := by
  rw [Matrix.mulVec_mulVec, sympJ_sq, Matrix.neg_mulVec, Matrix.one_mulVec]

/-- Product of disjoint swaps `swap (inl i) (inr i)` over a nodup list equals the partial swap. -/
private lemma list_prod_swaps_apply {n : ℕ} (L : List (Fin n)) (hL : L.Nodup)
    (x : Fin n ⊕ Fin n) :
    ((L.map (fun i => Equiv.swap (Sum.inl i : Fin n ⊕ Fin n) (Sum.inr i))).prod) x =
      match x with
      | Sum.inl k => if k ∈ L then Sum.inr k else Sum.inl k
      | Sum.inr k => if k ∈ L then Sum.inl k else Sum.inr k := by
  induction L with
  | nil => cases x <;> simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply,
      ih hL.2, List.mem_cons]
    cases x with
    | inl k =>
      by_cases hk : k = a
      · subst hk; simp [hL.1]
      · by_cases hkL : k ∈ L
        · simp [hk, hkL, Equiv.swap_apply_of_ne_of_ne]
        · simp [hk, hkL, Equiv.swap_apply_of_ne_of_ne]
    | inr k =>
      by_cases hk : k = a
      · subst hk; simp [hL.1]
      · by_cases hkL : k ∈ L
        · simp [hk, hkL, Equiv.swap_apply_of_ne_of_ne]
        · simp [hk, hkL, Equiv.swap_apply_of_ne_of_ne]

/-- Sign of the involution `Equiv.sumComm : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n` is `(-1)^n`. -/
private lemma sign_sumComm (n : ℕ) :
    (Equiv.Perm.sign (Equiv.sumComm (Fin n) (Fin n)) : ℝ) = (-1 : ℝ) ^ n := by
  have hprod :
      Equiv.sumComm (Fin n) (Fin n) =
        ((List.finRange n).map (fun i => Equiv.swap (Sum.inl i : Fin n ⊕ Fin n) (Sum.inr i))).prod := by
    ext x
    rw [list_prod_swaps_apply (List.finRange n) (List.nodup_finRange n) x]
    cases x <;> simp
  rw [hprod, map_list_prod]
  have hmap :
      ((List.finRange n).map (fun i => Equiv.swap (Sum.inl i : Fin n ⊕ Fin n) (Sum.inr i))).map
        Equiv.Perm.sign = List.replicate n (-1 : ℤˣ) := by
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp
  rw [hmap, List.prod_replicate]
  simp

/-- `det J = 1`: the standard symplectic matrix has unit determinant. -/
theorem sympJ_det (n : ℕ) : (sympJ n).det = 1 := by
  let σ : Equiv.Perm (Fin n ⊕ Fin n) := Equiv.sumComm (Fin n) (Fin n)
  have hsub : (sympJ n).submatrix id σ =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 (-1) := by
    ext i j
    cases i <;> cases j <;> simp [sympJ, σ, Matrix.fromBlocks]
  have hdet_sub : ((sympJ n).submatrix id σ).det = (-1 : ℝ) ^ n := by
    rw [hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
      Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one]
  have hdet_perm : ((sympJ n).submatrix id σ).det =
      (Equiv.Perm.sign σ : ℝ) * (sympJ n).det := by
    rw [Matrix.det_permute']
  rw [hdet_perm, sign_sumComm] at hdet_sub
  have hne : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  exact mul_left_cancel₀ hne (by simpa using hdet_sub)

/-- The canonical symplectic bilinear form
`ω(u, v) = uᵀ J v = ∑ i, (u_q i * v_p i - u_p i * v_q i)`. -/
def sympForm {n : ℕ} (u v : Phase n) : ℝ := u ⬝ᵥ (sympJ n *ᵥ v)

theorem sympForm_eq_sum {n : ℕ} (u v : Phase n) :
    sympForm u v =
      ∑ i : Fin n, (u (Sum.inl i) * v (Sum.inr i) - u (Sum.inr i) * v (Sum.inl i)) := by
  rw [Finset.sum_sub_distrib, sub_eq_add_neg]
  simp only [sympForm, dotProduct, Fintype.sum_sum_type, sympJ_mulVec_inl, sympJ_mulVec_inr,
    mul_neg, Finset.sum_neg_distrib]

/-- Antisymmetry of the canonical symplectic form: `ω(u, v) = -ω(v, u)`. -/
theorem sympForm_antisymm {n : ℕ} (u v : Phase n) : sympForm u v = -sympForm v u := by
  rw [sympForm_eq_sum, sympForm_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem sympForm_self {n : ℕ} (u : Phase n) : sympForm u u = 0 := by
  have h := sympForm_antisymm u u
  linarith

theorem sympForm_add_left {n : ℕ} (u₁ u₂ v : Phase n) :
    sympForm (u₁ + u₂) v = sympForm u₁ v + sympForm u₂ v := by
  simp [sympForm, add_dotProduct]

theorem sympForm_add_right {n : ℕ} (u v₁ v₂ : Phase n) :
    sympForm u (v₁ + v₂) = sympForm u v₁ + sympForm u v₂ := by
  simp [sympForm, Matrix.mulVec_add, dotProduct_add]

theorem sympForm_smul_left {n : ℕ} (c : ℝ) (u v : Phase n) :
    sympForm (c • u) v = c * sympForm u v := by
  simp [sympForm, smul_dotProduct]

theorem sympForm_smul_right {n : ℕ} (c : ℝ) (u v : Phase n) :
    sympForm u (c • v) = c * sympForm u v := by
  simp [sympForm, Matrix.mulVec_smul, dotProduct_smul]

theorem sympForm_zero_left {n : ℕ} (v : Phase n) : sympForm 0 v = 0 := by
  simp [sympForm]

theorem sympForm_zero_right {n : ℕ} (u : Phase n) : sympForm u 0 = 0 := by
  simp [sympForm]

theorem sympForm_neg_left {n : ℕ} (u v : Phase n) : sympForm (-u) v = -sympForm u v := by
  simp [sympForm]

theorem sympForm_neg_right {n : ℕ} (u v : Phase n) : sympForm u (-v) = -sympForm u v := by
  simp [sympForm, Matrix.mulVec_neg, dotProduct_neg]

/-- Bilinear map packaging of `sympForm`. -/
def sympBilin (n : ℕ) : Phase n →ₗ[ℝ] Phase n →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => sympForm u v
      map_add' := fun v₁ v₂ => sympForm_add_right u v₁ v₂
      map_smul' := fun c v => by simp [sympForm_smul_right] }
  map_add' u₁ u₂ := LinearMap.ext fun v => sympForm_add_left u₁ u₂ v
  map_smul' c u := LinearMap.ext fun v => by simp [sympForm_smul_left]

/-- Nondegeneracy of the canonical symplectic form: if `ω(u, v) = 0` for all `v`, then `u = 0`. -/
theorem sympForm_nondegenerate {n : ℕ} {u : Phase n} (h : ∀ v, sympForm u v = 0) : u = 0 := by
  have h1 := h (sympJ n *ᵥ u)
  rw [sympForm, sympJ_mulVec_sympJ_mulVec, dotProduct_neg, neg_eq_zero] at h1
  have hsum : ∑ k : Fin n ⊕ Fin n, (u k) ^ 2 = 0 := by
    simpa [dotProduct, sq] using h1
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (u k))).mp hsum
  ext k
  exact sq_eq_zero_iff.mp (hall k (Finset.mem_univ k))

theorem sympForm_sympJ_left {n : ℕ} (u v : Phase n) :
    sympForm (sympJ n *ᵥ u) v = u ⬝ᵥ v := by
  calc
    sympForm (sympJ n *ᵥ u) v
        = (sympJ n *ᵥ u) ⬝ᵥ (sympJ n *ᵥ v) := rfl
    _ = u ⬝ᵥ ((sympJ n)ᵀ *ᵥ (sympJ n *ᵥ v)) := mulVec_dotProduct (sympJ n) u (sympJ n *ᵥ v)
    _ = u ⬝ᵥ (((sympJ n)ᵀ * sympJ n) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ v := by rw [sympJ_transpose_mul_self, Matrix.one_mulVec]

theorem sympForm_sympJ_both {n : ℕ} (u v : Phase n) :
    sympForm (sympJ n *ᵥ u) (sympJ n *ᵥ v) = sympForm u v := by
  rw [sympForm_sympJ_left, sympForm]

/-! ## 2. Symplectic Matrices `Sp(2n)` and Liouville Determinant Preservation -/

/-- A `2n × 2n` real matrix `M` is symplectic (`M ∈ Sp(2n)`) if `Mᵀ J M = J`. -/
def IsSymplecticMatrix {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  Mᵀ * sympJ n * M = sympJ n

theorem isSymplecticMatrix_iff_preserves_sympForm {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    IsSymplecticMatrix M ↔ ∀ u v : Phase n, sympForm (M *ᵥ u) (M *ᵥ v) = sympForm u v := by
  constructor
  · intro hM u v
    calc
      sympForm (M *ᵥ u) (M *ᵥ v)
          = (M *ᵥ u) ⬝ᵥ (sympJ n *ᵥ (M *ᵥ v)) := rfl
      _ = u ⬝ᵥ (Mᵀ *ᵥ (sympJ n *ᵥ (M *ᵥ v))) := mulVec_dotProduct M u _
      _ = u ⬝ᵥ ((Mᵀ * sympJ n * M) *ᵥ v) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = u ⬝ᵥ (sympJ n *ᵥ v) := by rw [hM]
  · intro h
    ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    have hlhs : sympForm (M *ᵥ Pi.single i 1) (M *ᵥ Pi.single j 1) =
        (Mᵀ * sympJ n * M) i j := by
      calc
        sympForm (M *ᵥ Pi.single i 1) (M *ᵥ Pi.single j 1)
            = (M *ᵥ Pi.single i 1) ⬝ᵥ (sympJ n *ᵥ (M *ᵥ Pi.single j 1)) := rfl
        _ = Pi.single i 1 ⬝ᵥ (Mᵀ *ᵥ (sympJ n *ᵥ (M *ᵥ Pi.single j 1))) :=
            mulVec_dotProduct M _ _
        _ = Pi.single i 1 ⬝ᵥ ((Mᵀ * sympJ n * M) *ᵥ Pi.single j 1) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (Mᵀ * sympJ n * M) i j := by
            simp [Matrix.mulVec_single, dotProduct, Pi.single_apply]
    have hrhs : sympForm (Pi.single i 1) (Pi.single j 1) = sympJ n i j := by
      simp [sympForm, Matrix.mulVec_single, dotProduct, Pi.single_apply]
    linarith

theorem isSymplecticMatrix_one (n : ℕ) :
    IsSymplecticMatrix (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  simp [IsSymplecticMatrix]

theorem isSymplecticMatrix_mul {n : ℕ} {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : IsSymplecticMatrix M) (hN : IsSymplecticMatrix N) :
    IsSymplecticMatrix (M * N) := by
  unfold IsSymplecticMatrix at *
  calc
    (M * N)ᵀ * sympJ n * (M * N)
        = Nᵀ * (Mᵀ * sympJ n * M) * N := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Nᵀ * sympJ n * N := by rw [hM]
    _ = sympJ n := hN

theorem isSymplecticMatrix_det_sq_eq_one {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : IsSymplecticMatrix M) :
    M.det ^ 2 = 1 := by
  have h := congrArg Matrix.det hM
  simp only [Matrix.det_mul, Matrix.det_transpose, sympJ_det, mul_one] at h
  linarith [sq M.det]

theorem isSymplecticMatrix_abs_det_eq_one {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : IsSymplecticMatrix M) :
    |M.det| = 1 := by
  have h := isSymplecticMatrix_det_sq_eq_one hM
  have hsq : |M.det| ^ 2 = 1 ^ 2 := by rw [sq_abs, h, one_pow]
  nlinarith [abs_nonneg M.det]

theorem isSymplecticMatrix_det_ne_zero {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : IsSymplecticMatrix M) :
    M.det ≠ 0 := by
  intro h0
  have h := isSymplecticMatrix_det_sq_eq_one hM
  rw [h0] at h
  norm_num at h

theorem isSymplecticMatrix_inv {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : IsSymplecticMatrix M) :
    IsSymplecticMatrix M⁻¹ := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (isSymplecticMatrix_det_ne_zero hM)
  have hinvR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hinvT : (M⁻¹)ᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinvR, Matrix.transpose_one]
  unfold IsSymplecticMatrix at *
  calc
    (M⁻¹)ᵀ * sympJ n * M⁻¹
        = (M⁻¹)ᵀ * (Mᵀ * sympJ n * M) * M⁻¹ := by rw [hM]
    _ = ((M⁻¹)ᵀ * Mᵀ) * sympJ n * (M * M⁻¹) := by simp [Matrix.mul_assoc]
    _ = sympJ n := by rw [hinvT, hinvR, Matrix.one_mul, Matrix.mul_one]

theorem isSymplecticMatrix_transpose {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : IsSymplecticMatrix M) :
    IsSymplecticMatrix Mᵀ := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (isSymplecticMatrix_det_ne_zero hM)
  have hinvR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hM' : M * sympJ n * Mᵀ = sympJ n := by
    have h1 : (-sympJ n) * Mᵀ * sympJ n * M = 1 := by
      calc
        (-sympJ n) * Mᵀ * sympJ n * M
            = (-sympJ n) * (Mᵀ * sympJ n * M) := by simp [Matrix.mul_assoc]
        _ = (-sympJ n) * sympJ n := by rw [hM]
        _ = 1 := by rw [Matrix.neg_mul, sympJ_sq, neg_neg]
    have h2 : M⁻¹ = (-sympJ n) * Mᵀ * sympJ n := by
      calc
        M⁻¹ = 1 * M⁻¹ := (Matrix.one_mul _).symm
        _ = ((-sympJ n) * Mᵀ * sympJ n * M) * M⁻¹ := by rw [h1]
        _ = (-sympJ n) * Mᵀ * sympJ n * (M * M⁻¹) := by simp [Matrix.mul_assoc]
        _ = (-sympJ n) * Mᵀ * sympJ n := by rw [hinvR, Matrix.mul_one]
    have h3 : M * ((-sympJ n) * Mᵀ * sympJ n) = 1 := by rw [← h2, hinvR]
    have h4 : M * sympJ n * Mᵀ * sympJ n = -1 := by
      have := congrArg Neg.neg h3
      simpa [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc] using this
    calc
      M * sympJ n * Mᵀ
          = (M * sympJ n * Mᵀ) * (-(sympJ n * sympJ n)) := by rw [sympJ_sq, neg_neg, Matrix.mul_one]
      _ = -((M * sympJ n * Mᵀ * sympJ n) * sympJ n) := by simp [Matrix.mul_assoc]
      _ = -((-1) * sympJ n) := by rw [h4]
      _ = sympJ n := by simp
  simpa [IsSymplecticMatrix, Matrix.transpose_transpose] using hM'

theorem isSymplecticMatrix_iff_mem_symplecticGroup {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    IsSymplecticMatrix M ↔ M ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  constructor
  · intro hM
    have hT := isSymplecticMatrix_transpose hM
    simp only [IsSymplecticMatrix, Matrix.transpose_transpose, sympJ_eq_neg_J] at hT
    have h' := congrArg Neg.neg hT
    change M * Matrix.J (Fin n) ℝ * Mᵀ = Matrix.J (Fin n) ℝ
    simpa [Matrix.mul_neg, Matrix.neg_mul] using h'
  · intro hM
    change M * Matrix.J (Fin n) ℝ * Mᵀ = Matrix.J (Fin n) ℝ at hM
    have hT : IsSymplecticMatrix Mᵀ := by
      simp only [IsSymplecticMatrix, Matrix.transpose_transpose, sympJ_eq_neg_J]
      have h' := congrArg Neg.neg hM
      simpa [Matrix.mul_neg, Matrix.neg_mul] using h'
    simpa [Matrix.transpose_transpose] using isSymplecticMatrix_transpose hT

/-- Symplectic transvection matrix `T_{v, c}(x) = x + c ω(v, x) v`. -/
def sympTransvection {n : ℕ} (v : Phase n) (c : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  1 + c • Matrix.vecMulVec v (v ᵥ* sympJ n)

private lemma sympTransvection_mulVec {n : ℕ} (v : Phase n) (c : ℝ) (x : Phase n) :
    sympTransvection v c *ᵥ x = x + (c * sympForm v x) • v := by
  ext k
  have hvx : (v ᵥ* sympJ n) ⬝ᵥ x = sympForm v x := by
    rw [sympForm, Matrix.dotProduct_mulVec]
  simp only [sympTransvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (Matrix.vecMulVec v (v ᵥ* sympJ n) *ᵥ x) k = v k * sympForm v x := by
    rw [← hvx]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
  rw [h1]
  ring

theorem sympTransvection_isSymplectic {n : ℕ} (v : Phase n) (c : ℝ) :
    IsSymplecticMatrix (sympTransvection v c) := by
  rw [isSymplecticMatrix_iff_preserves_sympForm]
  intro x y
  rw [sympTransvection_mulVec, sympTransvection_mulVec,
    sympForm_add_left, sympForm_add_right, sympForm_add_right,
    sympForm_smul_left, sympForm_smul_right, sympForm_smul_left, sympForm_smul_right,
    sympForm_self, sympForm_antisymm x v]
  ring

/-- Every symplectic transvection has determinant `1` (proved by continuity along `t ↦ T_{v, t}`
and `det² = 1`). -/
theorem sympTransvection_det {n : ℕ} (v : Phase n) (c : ℝ) :
    (sympTransvection v c).det = 1 := by
  let f : ℝ → ℝ := fun t => (sympTransvection v t).det
  have hf_cont : Continuous f := by
    refine Continuous.matrix_det ?_
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [sympTransvection, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hf0 : f 0 = 1 := by simp [f, sympTransvection]
  have hf_sq : ∀ t, (f t) ^ 2 = 1 := fun t =>
    isSymplecticMatrix_det_sq_eq_one (sympTransvection_isSymplectic v t)
  by_contra hne
  have hfc : f c = -1 := by
    have := hf_sq c
    rcases sq_eq_one_iff.mp this with h1 | h2
    · exact absurd h1 hne
    · exact h2
  have h0_mem : (0 : ℝ) ∈ Set.Icc (min 0 c) (max 0 c) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hzero : ∃ t ∈ Set.uIcc 0 c, f t = 0 := by
    rcases le_total 0 c with h0c | hc0
    · have := intermediate_value_Icc' h0c hf_cont.continuousOn
      have hmem : (0 : ℝ) ∈ Set.Icc (f c) (f 0) := by rw [hfc, hf0]; norm_num
      rcases this hmem with ⟨t, ht, hft⟩
      exact ⟨t, by simpa [Set.uIcc_of_le h0c] using ht, hft⟩
    · have := intermediate_value_Icc hc0 hf_cont.continuousOn
      have hmem : (0 : ℝ) ∈ Set.Icc (f c) (f 0) := by rw [hfc, hf0]; norm_num
      rcases this hmem with ⟨t, ht, hft⟩
      exact ⟨t, by simpa [Set.uIcc_of_ge hc0] using ht, hft⟩
  rcases hzero with ⟨t, _, hft⟩
  have := hf_sq t
  rw [hft] at this
  norm_num at this

/-- Any nonzero vector in `Phase n` can be mapped to any other nonzero vector by a product of
at most two symplectic transvections (a determinant-`1` symplectic matrix). -/
private lemma exists_symp_det_one_map_vec {n : ℕ} {u w : Phase n} (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      IsSymplecticMatrix G ∧ G.det = 1 ∧ G *ᵥ u = w := by
  by_cases huw : sympForm u w ≠ 0
  · refine ⟨sympTransvection (u - w) (-1 / sympForm u w),
      sympTransvection_isSymplectic _ _, sympTransvection_det _ _, ?_⟩
    rw [sympTransvection_mulVec]
    have h1 : sympForm (u - w) u = sympForm u w := by
      rw [sub_eq_add_neg, sympForm_add_left, sympForm_self, zero_add, sympForm_neg_left,
        sympForm_antisymm w u, neg_neg]
    rw [h1]
    have h2 : (-1 / sympForm u w) * sympForm u w = -1 := by field_simp [huw]
    rw [h2]
    ext k; simp
  · push Not at huw
    -- Find a vector z with ω(u, z) ≠ 0 and ω(z, w) ≠ 0
    have hex_u : ∃ z₁ : Phase n, sympForm u z₁ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (sympForm_nondegenerate hall)
    have hex_w : ∃ z₂ : Phase n, sympForm z₂ w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hw (sympForm_nondegenerate fun z => by rw [sympForm_antisymm, hall z, neg_zero])
    rcases hex_u with ⟨z₁, hz₁⟩
    rcases hex_w with ⟨z₂, hz₂⟩
    have hex_z : ∃ z : Phase n, sympForm u z ≠ 0 ∧ sympForm z w ≠ 0 := by
      by_cases h1 : sympForm z₁ w ≠ 0
      · exact ⟨z₁, hz₁, h1⟩
      · push Not at h1
        by_cases h2 : sympForm u z₂ ≠ 0
        · exact ⟨z₂, h2, hz₂⟩
        · push Not at h2
          refine ⟨z₁ + z₂, ?_, ?_⟩
          · rw [sympForm_add_right, h2, add_zero]; exact hz₁
          · rw [sympForm_add_left, h1, zero_add]; exact hz₂
    rcases hex_z with ⟨z, huz, hzw⟩
    let G₁ := sympTransvection (u - z) (-1 / sympForm u z)
    let G₂ := sympTransvection (z - w) (-1 / sympForm z w)
    have hG₁ : G₁ *ᵥ u = z := by
      rw [sympTransvection_mulVec]
      have h1 : sympForm (u - z) u = sympForm u z := by
        rw [sub_eq_add_neg, sympForm_add_left, sympForm_self, zero_add, sympForm_neg_left,
          sympForm_antisymm z u, neg_neg]
      rw [h1]
      have h2 : (-1 / sympForm u z) * sympForm u z = -1 := by field_simp [huz]
      rw [h2]; ext k; simp
    have hG₂ : G₂ *ᵥ z = w := by
      rw [sympTransvection_mulVec]
      have h1 : sympForm (z - w) z = sympForm z w := by
        rw [sub_eq_add_neg, sympForm_add_left, sympForm_self, zero_add, sympForm_neg_left,
          sympForm_antisymm w z, neg_neg]
      rw [h1]
      have h2 : (-1 / sympForm z w) * sympForm z w = -1 := by field_simp [hzw]
      rw [h2]; ext k; simp
    refine ⟨G₂ * G₁,
      isSymplecticMatrix_mul (sympTransvection_isSymplectic _ _) (sympTransvection_isSymplectic _ _),
      by rw [Matrix.det_mul, sympTransvection_det, sympTransvection_det, mul_one],
      by rw [← Matrix.mulVec_mulVec, hG₁, hG₂]⟩

/-- Given `e₁, e₂, f` with `ω(e₁, e₂) = 1` and `ω(e₁, f) = 1`, there is a determinant-`1`
symplectic matrix fixing `e₁` and sending `f` to `e₂`. -/
private lemma exists_symp_det_one_fix_and_map {n : ℕ} {e₁ e₂ f : Phase n}
    (h12 : sympForm e₁ e₂ = 1) (h1f : sympForm e₁ f = 1) :
    ∃ G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      IsSymplecticMatrix G ∧ G.det = 1 ∧ G *ᵥ e₁ = e₁ ∧ G *ᵥ f = e₂ := by
  have step : ∀ g : Phase n, sympForm e₁ g = 1 → sympForm g e₂ ≠ 0 →
      ∃ G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        IsSymplecticMatrix G ∧ G.det = 1 ∧ G *ᵥ e₁ = e₁ ∧ G *ᵥ g = e₂ := by
    intro g h1g hge₂
    refine ⟨sympTransvection (g - e₂) (-1 / sympForm g e₂),
      sympTransvection_isSymplectic _ _, sympTransvection_det _ _, ?_, ?_⟩
    · rw [sympTransvection_mulVec]
      have h0 : sympForm (g - e₂) e₁ = 0 := by
        rw [sub_eq_add_neg, sympForm_add_left, sympForm_neg_left,
          sympForm_antisymm g e₁, sympForm_antisymm e₂ e₁, h1g, h12]
        ring
      rw [h0, mul_zero, zero_smul, add_zero]
    · rw [sympTransvection_mulVec]
      have h1 : sympForm (g - e₂) g = sympForm g e₂ := by
        rw [sub_eq_add_neg, sympForm_add_left, sympForm_self, zero_add, sympForm_neg_left,
          sympForm_antisymm e₂ g, neg_neg]
      rw [h1]
      have h2 : (-1 / sympForm g e₂) * sympForm g e₂ = -1 := by field_simp [hge₂]
      rw [h2]; ext k; simp
  by_cases hfe₂ : sympForm f e₂ ≠ 0
  · exact step f h1f hfe₂
  · push Not at hfe₂
    let G₁ := sympTransvection e₁ 1
    have hG₁e₁ : G₁ *ᵥ e₁ = e₁ := by
      rw [sympTransvection_mulVec, sympForm_self, mul_zero, zero_smul, add_zero]
    have hG₁f : G₁ *ᵥ f = f + e₁ := by
      rw [sympTransvection_mulVec, h1f, mul_one, one_smul]
    have h1g : sympForm e₁ (f + e₁) = 1 := by
      rw [sympForm_add_right, h1f, sympForm_self, add_zero]
    have hge₂ : sympForm (f + e₁) e₂ ≠ 0 := by
      rw [sympForm_add_left, hfe₂, h12, zero_add]; norm_num
    rcases step (f + e₁) h1g hge₂ with ⟨G₂, hG₂s, hG₂d, hG₂e₁, hG₂g⟩
    refine ⟨G₂ * G₁,
      isSymplecticMatrix_mul hG₂s (sympTransvection_isSymplectic _ _),
      by rw [Matrix.det_mul, hG₂d, sympTransvection_det, mul_one],
      by rw [← Matrix.mulVec_mulVec, hG₁e₁, hG₂e₁],
      by rw [← Matrix.mulVec_mulVec, hG₁f, hG₂g]⟩

/-- Embedding of `Fin n ⊕ Fin n` into `Fin (n + 1) ⊕ Fin (n + 1)` via `Fin.succ` on each block. -/
private def succSumEquiv (n : ℕ) :
    (Fin 1 ⊕ Fin 1) ⊕ (Fin n ⊕ Fin n) ≃ Fin (n + 1) ⊕ Fin (n + 1) where
  toFun
    | Sum.inl (Sum.inl _) => Sum.inl 0
    | Sum.inl (Sum.inr _) => Sum.inr 0
    | Sum.inr (Sum.inl i) => Sum.inl i.succ
    | Sum.inr (Sum.inr i) => Sum.inr i.succ
  invFun
    | Sum.inl i => Fin.cases (Sum.inl (Sum.inl 0)) (fun j => Sum.inr (Sum.inl j)) i
    | Sum.inr i => Fin.cases (Sum.inl (Sum.inr 0)) (fun j => Sum.inr (Sum.inr j)) i
  left_inv x := by
    rcases x with (x | x) | (x | x)
    · fin_cases x; rfl
    · fin_cases x; rfl
    · simp
    · simp
  right_inv x := by
    rcases x with i | i <;> refine Fin.cases rfl (fun j => rfl) i

/-- **Liouville Orientation & Volume Preservation (`det M = 1` for all `M ∈ Sp(2n)`):**
Every `2n × 2n` real symplectic matrix has determinant `+1` (proved by induction on `n`
using symplectic transvections). -/
theorem isSymplecticMatrix_det_eq_one :
    ∀ {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ},
      IsSymplecticMatrix M → M.det = 1
  | 0, M, _ => by
    rw [Matrix.det_isEmpty]
  | n + 1, M, hM => by
    let e₁ : Phase (n + 1) := Pi.single (Sum.inl 0) 1
    let e₂ : Phase (n + 1) := Pi.single (Sum.inr 0) 1
    have he₁_ne : e₁ ≠ 0 := by
      intro h; have := congrFun h (Sum.inl 0); simp [e₁] at this
    have hMe₁_ne : M *ᵥ e₁ ≠ 0 := by
      intro h
      have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (isSymplecticMatrix_det_ne_zero hM)
      have h0 : M⁻¹ *ᵥ (M *ᵥ e₁) = 0 := by rw [h, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec] at h0
      exact he₁_ne h0
    rcases exists_symp_det_one_map_vec hMe₁_ne he₁_ne with ⟨G₁, hG₁s, hG₁d, hG₁map⟩
    let M₁ := G₁ * M
    have hM₁s : IsSymplecticMatrix M₁ := isSymplecticMatrix_mul hG₁s hM
    have hM₁e₁ : M₁ *ᵥ e₁ = e₁ := by rw [← Matrix.mulVec_mulVec, hG₁map]
    have h12 : sympForm e₁ e₂ = 1 := by
      simp [e₁, e₂, sympForm_eq_sum, Pi.single_apply]
    have h1f : sympForm e₁ (M₁ *ᵥ e₂) = 1 := by
      rw [← hM₁e₁, (isSymplecticMatrix_iff_preserves_sympForm M₁).mp hM₁s, h12]
    rcases exists_symp_det_one_fix_and_map h12 h1f with ⟨G₂, hG₂s, hG₂d, hG₂e₁, hG₂e₂⟩
    let N := G₂ * M₁
    have hNs : IsSymplecticMatrix N := isSymplecticMatrix_mul hG₂s hM₁s
    have hNe₁ : N *ᵥ e₁ = e₁ := by rw [← Matrix.mulVec_mulVec, hM₁e₁, hG₂e₁]
    have hNe₂ : N *ᵥ e₂ = e₂ := by rw [← Matrix.mulVec_mulVec, hG₂e₂]
    -- Show N is block-diagonal under succSumEquiv n
    let e := succSumEquiv n
    let N' : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin n ⊕ Fin n)) ((Fin 1 ⊕ Fin 1) ⊕ (Fin n ⊕ Fin n)) ℝ :=
      N.submatrix e e
    have hdetN' : N'.det = N.det := Matrix.det_submatrix_equiv_self e N
    have hN_col_inl0 : ∀ k, N k (Sum.inl 0) = if k = Sum.inl 0 then 1 else 0 := by
      intro k
      have hk := congrFun hNe₁ k
      simpa [e₁, Matrix.mulVec_single, Pi.single_apply, eq_comm] using hk
    have hN_col_inr0 : ∀ k, N k (Sum.inr 0) = if k = Sum.inr 0 then 1 else 0 := by
      intro k
      have hk := congrFun hNe₂ k
      simpa [e₂, Matrix.mulVec_single, Pi.single_apply, eq_comm] using hk
    have hN_row_inl0 : ∀ j : Fin n, N (Sum.inl 0) (Sum.inl j.succ) = 0 ∧
        N (Sum.inl 0) (Sum.inr j.succ) = 0 := by
      intro j
      constructor
      · have h := (isSymplecticMatrix_iff_preserves_sympForm N).mp hNs e₂
          (Pi.single (Sum.inl j.succ) 1)
        rw [hNe₂] at h
        have hlhs : sympForm e₂ (N *ᵥ Pi.single (Sum.inl j.succ) 1) =
            -N (Sum.inl 0) (Sum.inl j.succ) := by
          simp [e₂, sympForm_eq_sum, Matrix.mulVec_single, Pi.single_apply]
        have hrhs : sympForm e₂ (Pi.single (Sum.inl j.succ) 1) = 0 := by
          simp [e₂, sympForm_eq_sum, Pi.single_apply]
        linarith
      · have h := (isSymplecticMatrix_iff_preserves_sympForm N).mp hNs e₂
          (Pi.single (Sum.inr j.succ) 1)
        rw [hNe₂] at h
        have hlhs : sympForm e₂ (N *ᵥ Pi.single (Sum.inr j.succ) 1) =
            -N (Sum.inl 0) (Sum.inr j.succ) := by
          simp [e₂, sympForm_eq_sum, Matrix.mulVec_single, Pi.single_apply]
        have hrhs : sympForm e₂ (Pi.single (Sum.inr j.succ) 1) = 0 := by
          simp [e₂, sympForm_eq_sum, Pi.single_apply]
        linarith
    have hN_row_inr0 : ∀ j : Fin n, N (Sum.inr 0) (Sum.inl j.succ) = 0 ∧
        N (Sum.inr 0) (Sum.inr j.succ) = 0 := by
      intro j
      constructor
      · have h := (isSymplecticMatrix_iff_preserves_sympForm N).mp hNs e₁
          (Pi.single (Sum.inl j.succ) 1)
        rw [hNe₁] at h
        have hlhs : sympForm e₁ (N *ᵥ Pi.single (Sum.inl j.succ) 1) =
            N (Sum.inr 0) (Sum.inl j.succ) := by
          simp [e₁, sympForm_eq_sum, Matrix.mulVec_single, Pi.single_apply]
        have hrhs : sympForm e₁ (Pi.single (Sum.inl j.succ) 1) = 0 := by
          simp [e₁, sympForm_eq_sum, Pi.single_apply]
        linarith
      · have h := (isSymplecticMatrix_iff_preserves_sympForm N).mp hNs e₁
          (Pi.single (Sum.inr j.succ) 1)
        rw [hNe₁] at h
        have hlhs : sympForm e₁ (N *ᵥ Pi.single (Sum.inr j.succ) 1) =
            N (Sum.inr 0) (Sum.inr j.succ) := by
          simp [e₁, sympForm_eq_sum, Matrix.mulVec_single, Pi.single_apply]
        have hrhs : sympForm e₁ (Pi.single (Sum.inr j.succ) 1) = 0 := by
          simp [e₁, sympForm_eq_sum, Pi.single_apply]
        linarith
    let D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fun a b => N (e (Sum.inr a)) (e (Sum.inr b))
    have hN'_block : N' = Matrix.fromBlocks 1 0 0 D := by
      ext a b
      rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b)
      · fin_cases a; fin_cases b; simp [N', e, succSumEquiv, hN_col_inl0]
      · fin_cases a; fin_cases b; simp [N', e, succSumEquiv, hN_col_inr0]
      · fin_cases a; simp [N', e, succSumEquiv, (hN_row_inl0 b).1]
      · fin_cases a; simp [N', e, succSumEquiv, (hN_row_inl0 b).2]
      · fin_cases a; fin_cases b; simp [N', e, succSumEquiv, hN_col_inl0]
      · fin_cases a; fin_cases b; simp [N', e, succSumEquiv, hN_col_inr0]
      · fin_cases a; simp [N', e, succSumEquiv, (hN_row_inr0 b).1]
      · fin_cases a; simp [N', e, succSumEquiv, (hN_row_inr0 b).2]
      · fin_cases b; simp [N', e, succSumEquiv, hN_col_inl0, Fin.succ_ne_zero]
      · fin_cases b; simp [N', e, succSumEquiv, hN_col_inr0]
      · rfl
      · rfl
      · fin_cases b; simp [N', e, succSumEquiv, hN_col_inl0]
      · fin_cases b; simp [N', e, succSumEquiv, hN_col_inr0, Fin.succ_ne_zero]
      · rfl
      · rfl
    have hDs : IsSymplecticMatrix D := by
      rw [isSymplecticMatrix_iff_preserves_sympForm]
      intro u v
      let u' : Phase (n + 1) := fun k =>
        match e.symm k with
        | Sum.inl _ => 0
        | Sum.inr a => u a
      let v' : Phase (n + 1) := fun k =>
        match e.symm k with
        | Sum.inl _ => 0
        | Sum.inr a => v a
      have hu'_inl0 : u' (Sum.inl 0) = 0 := rfl
      have hu'_inr0 : u' (Sum.inr 0) = 0 := rfl
      have hv'_inl0 : v' (Sum.inl 0) = 0 := rfl
      have hv'_inr0 : v' (Sum.inr 0) = 0 := rfl
      have hNu'_inl0 : (N *ᵥ u') (Sum.inl 0) = 0 := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ,
          hu'_inl0, hu'_inr0, (hN_row_inl0 _).1, (hN_row_inl0 _).2]
      have hNu'_inr0 : (N *ᵥ u') (Sum.inr 0) = 0 := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ,
          hu'_inl0, hu'_inr0, (hN_row_inr0 _).1, (hN_row_inr0 _).2]
      have hNv'_inl0 : (N *ᵥ v') (Sum.inl 0) = 0 := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ,
          hv'_inl0, hv'_inr0, (hN_row_inl0 _).1, (hN_row_inl0 _).2]
      have hNv'_inr0 : (N *ᵥ v') (Sum.inr 0) = 0 := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ,
          hv'_inl0, hv'_inr0, (hN_row_inr0 _).1, (hN_row_inr0 _).2]
      have hNu'_succ : ∀ a : Fin n ⊕ Fin n, (N *ᵥ u') (e (Sum.inr a)) = (D *ᵥ u) a := by
        intro a
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ,
          hu'_inl0, hu'_inr0, mul_zero, zero_add]
        rfl
      have hNv'_succ : ∀ a : Fin n ⊕ Fin n, (N *ᵥ v') (e (Sum.inr a)) = (D *ᵥ v) a := by
        intro a
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ,
          hv'_inl0, hv'_inr0, mul_zero, zero_add]
        rfl
      have hsymp := (isSymplecticMatrix_iff_preserves_sympForm N).mp hNs u' v'
      simp only [sympForm_eq_sum, Fin.sum_univ_succ, hu'_inl0, hu'_inr0, hv'_inl0, hv'_inr0,
        hNu'_inl0, hNu'_inr0, hNv'_inl0, hNv'_inr0, mul_zero, sub_self, zero_add] at hsymp
      have hL : ∀ i : Fin n,
          (N *ᵥ u') (Sum.inl i.succ) * (N *ᵥ v') (Sum.inr i.succ) -
            (N *ᵥ u') (Sum.inr i.succ) * (N *ᵥ v') (Sum.inl i.succ) =
          (D *ᵥ u) (Sum.inl i) * (D *ᵥ v) (Sum.inr i) -
            (D *ᵥ u) (Sum.inr i) * (D *ᵥ v) (Sum.inl i) := by
        intro i
        rw [← hNu'_succ (Sum.inl i), ← hNv'_succ (Sum.inr i),
          ← hNu'_succ (Sum.inr i), ← hNv'_succ (Sum.inl i)]
        rfl
      rw [sympForm_eq_sum, sympForm_eq_sum]
      calc
        ∑ i : Fin n,
            ((D *ᵥ u) (Sum.inl i) * (D *ᵥ v) (Sum.inr i) -
              (D *ᵥ u) (Sum.inr i) * (D *ᵥ v) (Sum.inl i))
            = ∑ i : Fin n,
                ((N *ᵥ u') (Sum.inl i.succ) * (N *ᵥ v') (Sum.inr i.succ) -
                  (N *ᵥ u') (Sum.inr i.succ) * (N *ᵥ v') (Sum.inl i.succ)) :=
              Finset.sum_congr rfl fun i _ => (hL i).symm
        _ = ∑ i : Fin n,
              (u' (Sum.inl i.succ) * v' (Sum.inr i.succ) -
                u' (Sum.inr i.succ) * v' (Sum.inl i.succ)) := hsymp
        _ = ∑ i : Fin n,
              (u (Sum.inl i) * v (Sum.inr i) - u (Sum.inr i) * v (Sum.inl i)) := rfl
    have hD_det : D.det = 1 := isSymplecticMatrix_det_eq_one hDs
    have hN_det : N.det = 1 := by
      rw [← hdetN', hN'_block, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, hD_det]
    have hN_eq : N.det = G₂.det * (G₁.det * M.det) := by
      simp [N, M₁, Matrix.det_mul]
    rw [hG₂d, hG₁d, one_mul, one_mul] at hN_eq
    linarith

/-! ## 3. Gradient, Hamiltonian Vector Field, Poisson Bracket, and Liouville's Theorem -/

/-- Phase-space gradient `∇F(x)` with components `(∂F/∂q₁, …, ∂F/∂qₙ, ∂F/∂p₁, …, ∂F/∂pₙ)`. -/
noncomputable def grad {n : ℕ} (F : Phase n → ℝ) (x : Phase n) : Phase n :=
  fun k => fderiv ℝ F x (Pi.single k 1)

theorem grad_dot_eq_fderiv {n : ℕ} (F : Phase n → ℝ) (x v : Phase n) :
    grad F x ⬝ᵥ v = fderiv ℝ F x v := by
  have hv : v = ∑ k : Fin n ⊕ Fin n, v k • Pi.single k (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [dotProduct, grad, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Hamiltonian vector field `X_F(x) = J ∇F(x)`, i.e. `q' = ∂F/∂p`, `p' = -∂F/∂q`. -/
noncomputable def hamVec {n : ℕ} (F : Phase n → ℝ) (x : Phase n) : Phase n :=
  sympJ n *ᵥ grad F x

theorem hamVec_inl {n : ℕ} (F : Phase n → ℝ) (x : Phase n) (i : Fin n) :
    hamVec F x (Sum.inl i) = fderiv ℝ F x (Pi.single (Sum.inr i) 1) := by
  rw [hamVec, sympJ_mulVec_inl, grad]

theorem hamVec_inr {n : ℕ} (F : Phase n → ℝ) (x : Phase n) (i : Fin n) :
    hamVec F x (Sum.inr i) = -fderiv ℝ F x (Pi.single (Sum.inl i) 1) := by
  rw [hamVec, sympJ_mulVec_inr, grad]

/-- Canonical Poisson bracket `{F, G}(x) = ∇F(x) · (J ∇G(x)) = ∑ i, (∂F/∂q_i ∂G/∂p_i - ∂F/∂p_i ∂G/∂q_i)`. -/
noncomputable def poissonBracket {n : ℕ} (F G : Phase n → ℝ) (x : Phase n) : ℝ :=
  sympForm (grad F x) (grad G x)

theorem poissonBracket_eq_grad_dot_hamVec {n : ℕ} (F G : Phase n → ℝ) (x : Phase n) :
    poissonBracket F G x = grad F x ⬝ᵥ hamVec G x := rfl

theorem poissonBracket_eq_sum {n : ℕ} (F G : Phase n → ℝ) (x : Phase n) :
    poissonBracket F G x =
      ∑ i : Fin n,
        (grad F x (Sum.inl i) * grad G x (Sum.inr i) -
          grad F x (Sum.inr i) * grad G x (Sum.inl i)) :=
  sympForm_eq_sum _ _

theorem poissonBracket_eq_double_sum {n : ℕ} (F G : Phase n → ℝ) (x : Phase n) :
    poissonBracket F G x =
      ∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n,
        sympJ n a b * grad F x a * grad G x b := by
  simp only [poissonBracket, sympForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Antisymmetry of the Poisson bracket: `{F, G} = -{G, F}`. -/
theorem poissonBracket_antisymm {n : ℕ} (F G : Phase n → ℝ) (x : Phase n) :
    poissonBracket F G x = -poissonBracket G F x :=
  sympForm_antisymm _ _

theorem poissonBracket_self {n : ℕ} (F : Phase n → ℝ) (x : Phase n) :
    poissonBracket F F x = 0 :=
  sympForm_self _

theorem poissonBracket_add_left {n : ℕ} {F₁ F₂ G : Phase n → ℝ} {x : Phase n}
    (h₁ : DifferentiableAt ℝ F₁ x) (h₂ : DifferentiableAt ℝ F₂ x) :
    poissonBracket (fun y => F₁ y + F₂ y) G x =
      poissonBracket F₁ G x + poissonBracket F₂ G x := by
  have hgrad : grad (fun y => F₁ y + F₂ y) x = grad F₁ x + grad F₂ x := by
    ext k
    simp [grad, fderiv_fun_add h₁ h₂]
  rw [poissonBracket, hgrad, sympForm_add_left]
  rfl

theorem poissonBracket_add_right {n : ℕ} {F G₁ G₂ : Phase n → ℝ} {x : Phase n}
    (h₁ : DifferentiableAt ℝ G₁ x) (h₂ : DifferentiableAt ℝ G₂ x) :
    poissonBracket F (fun y => G₁ y + G₂ y) x =
      poissonBracket F G₁ x + poissonBracket F G₂ x := by
  rw [poissonBracket_antisymm, poissonBracket_add_left h₁ h₂,
    poissonBracket_antisymm G₁ F, poissonBracket_antisymm G₂ F]
  ring

theorem poissonBracket_smul_left {n : ℕ} {F G : Phase n → ℝ} {x : Phase n} (c : ℝ)
    (hF : DifferentiableAt ℝ F x) :
    poissonBracket (fun y => c * F y) G x = c * poissonBracket F G x := by
  have hgrad : grad (fun y => c * F y) x = c • grad F x := by
    ext k
    simp [grad, fderiv_const_mul hF]
  rw [poissonBracket, hgrad, sympForm_smul_left]
  rfl

theorem poissonBracket_smul_right {n : ℕ} {F G : Phase n → ℝ} {x : Phase n} (c : ℝ)
    (hG : DifferentiableAt ℝ G x) :
    poissonBracket F (fun y => c * G y) x = c * poissonBracket F G x := by
  rw [poissonBracket_antisymm, poissonBracket_smul_left c hG, poissonBracket_antisymm G F]
  ring

/-- **Leibniz Rule for the Poisson Bracket:**
`{F, G * H} = G * {F, H} + {F, G} * H` for differentiable functions `G, H`. -/
theorem poissonBracket_mul {n : ℕ} {F G H : Phase n → ℝ} {x : Phase n}
    (hG : DifferentiableAt ℝ G x) (hH : DifferentiableAt ℝ H x) :
    poissonBracket F (fun y => G y * H y) x =
      G x * poissonBracket F H x + poissonBracket F G x * H x := by
  have hgrad : grad (fun y => G y * H y) x = G x • grad H x + H x • grad G x := by
    ext k
    simp [grad, fderiv_fun_mul hG hH]
  rw [poissonBracket, hgrad, sympForm_add_right, sympForm_smul_right, sympForm_smul_right]
  unfold poissonBracket
  ring

/-- Helper: Fréchet derivative of a partial derivative `y ↦ grad F y c` for a `C²` function `F`. -/
private lemma hasFDerivAt_grad_coord {n : ℕ} {F : Phase n → ℝ}
    (hF : ContDiff ℝ 2 F) (x : Phase n) (c : Fin n ⊕ Fin n) :
    HasFDerivAt (fun y => grad F y c)
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single c (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ F) x)) x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ F) x := by
    have hc1 : ContDiff ℝ 1 (fderiv ℝ F) :=
      (contDiff_succ_iff_fderiv.mp hF).2.2
    exact hc1.differentiable (by norm_num) x
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single c (1 : ℝ))).hasFDerivAt.comp x
    hdiff.hasFDerivAt

private lemma fderiv_grad_coord_symm {n : ℕ} {F : Phase n → ℝ}
    (hF : ContDiff ℝ 2 F) (x : Phase n) (a b : Fin n ⊕ Fin n) :
    fderiv ℝ (fun y => grad F y b) x (Pi.single a 1) =
      fderiv ℝ (fun y => grad F y a) x (Pi.single b 1) := by
  rw [(hasFDerivAt_grad_coord hF x b).fderiv, (hasFDerivAt_grad_coord hF x a).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hsym := ((hF.contDiffAt (x := x)).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)).eq
    (Pi.single a 1) (Pi.single b 1)
  exact hsym

/-- Derivative of `{G, H}` along coordinate `a` for `C²` functions `G, H`. -/
private lemma grad_poissonBracket {n : ℕ} {G H : Phase n → ℝ}
    (hG : ContDiff ℝ 2 G) (hH : ContDiff ℝ 2 H) (x : Phase n) (a : Fin n ⊕ Fin n) :
    grad (poissonBracket G H) x a =
      ∑ c : Fin n ⊕ Fin n, ∑ d : Fin n ⊕ Fin n,
        sympJ n c d *
          (fderiv ℝ (fun y => grad G y c) x (Pi.single a 1) * grad H x d +
            grad G x c * fderiv ℝ (fun y => grad H y d) x (Pi.single a 1)) := by
  have hfun : poissonBracket G H = fun y =>
      ∑ c : Fin n ⊕ Fin n, ∑ d : Fin n ⊕ Fin n,
        sympJ n c d * grad G y c * grad H y d := by
    ext y; exact poissonBracket_eq_double_sum G H y
  have hdG : ∀ c, DifferentiableAt ℝ (fun y => grad G y c) x :=
    fun c => (hasFDerivAt_grad_coord hG x c).differentiableAt
  have hdH : ∀ d, DifferentiableAt ℝ (fun y => grad H y d) x :=
    fun d => (hasFDerivAt_grad_coord hH x d).differentiableAt
  have hterm : ∀ c d, HasFDerivAt (fun y => sympJ n c d * grad G y c * grad H y d)
      (sympJ n c d •
        (grad H x d • fderiv ℝ (fun y => grad G y c) x +
          grad G x c • fderiv ℝ (fun y => grad H y d) x)) x := by
    intro c d
    have h1 := ((hdG c).hasFDerivAt.fun_mul (hdH d).hasFDerivAt).const_mul (sympJ n c d)
    have hfun_eq : (fun y => sympJ n c d * (grad G y c * grad H y d)) =
        (fun y => sympJ n c d * grad G y c * grad H y d) := by
      ext y; ring
    rw [hfun_eq] at h1
    convert h1 using 1
    ext v
    simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt (poissonBracket G H)
      (∑ c : Fin n ⊕ Fin n, ∑ d : Fin n ⊕ Fin n,
        sympJ n c d •
          (grad H x d • fderiv ℝ (fun y => grad G y c) x +
            grad G x c • fderiv ℝ (fun y => grad H y d) x)) x := by
    rw [hfun]
    exact HasFDerivAt.fun_sum fun c _ => HasFDerivAt.fun_sum fun d _ => hterm c d
  rw [grad, hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
    _root_.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Cancellation helper for the cyclic sum in the Jacobi identity: terms containing second
derivatives of `F` cancel identically by antisymmetry of `J` and Schwarz symmetry of `D²F`. -/
private lemma jacobi_cancel_pair {n : ℕ} {F G H : Phase n → ℝ}
    (hF : ContDiff ℝ 2 F) (x : Phase n) :
    (∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n, ∑ c : Fin n ⊕ Fin n, ∑ d : Fin n ⊕ Fin n,
      sympJ n a b * grad G x a *
        (sympJ n c d * grad H x c * fderiv ℝ (fun y => grad F y d) x (Pi.single b 1))) +
    (∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n, ∑ c : Fin n ⊕ Fin n, ∑ d : Fin n ⊕ Fin n,
      sympJ n a b * grad H x a *
        (sympJ n c d * fderiv ℝ (fun y => grad F y c) x (Pi.single b 1) * grad G x d)) = 0 := by
  -- Reindex the second 4-fold sum by (a, b, c, d) ↦ (c, d, b, a)
  have hreidx :
      (∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n, ∑ c : Fin n ⊕ Fin n, ∑ d : Fin n ⊕ Fin n,
        sympJ n a b * grad H x a *
          (sympJ n c d * fderiv ℝ (fun y => grad F y c) x (Pi.single b 1) * grad G x d)) =
      ∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n, ∑ c : Fin n ⊕ Fin n, ∑ d : Fin n ⊕ Fin n,
        -(sympJ n a b * grad G x a *
          (sympJ n c d * grad H x c * fderiv ℝ (fun y => grad F y d) x (Pi.single b 1))) := by
    calc
      ∑ a, ∑ b, ∑ c, ∑ d,
          sympJ n a b * grad H x a *
            (sympJ n c d * fderiv ℝ (fun y => grad F y c) x (Pi.single b 1) * grad G x d)
          = ∑ c, ∑ d, ∑ b, ∑ a,
              sympJ n c d * grad H x c *
                (sympJ n b a * fderiv ℝ (fun y => grad F y b) x (Pi.single d 1) * grad G x a) :=
            rfl
      _ = ∑ a, ∑ b, ∑ c, ∑ d,
            sympJ n c d * grad H x c *
              (sympJ n b a * fderiv ℝ (fun y => grad F y b) x (Pi.single d 1) * grad G x a) := by
            -- Move `a` to the outermost sum, then `b` to the second sum
            conv_lhs => enter [2, c, 2, d]; rw [Finset.sum_comm]
            conv_lhs => enter [2, c]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            conv_lhs => enter [2, a, 2, c]; rw [Finset.sum_comm]
            conv_lhs => enter [2, a]; rw [Finset.sum_comm]
      _ = ∑ a, ∑ b, ∑ c, ∑ d,
            -(sympJ n a b * grad G x a *
              (sympJ n c d * grad H x c * fderiv ℝ (fun y => grad F y d) x (Pi.single b 1))) := by
            refine Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ =>
              Finset.sum_congr rfl fun d _ => ?_
            rw [sympJ_antisymm n a b, fderiv_grad_coord_symm hF x d b]
            ring
  rw [hreidx]
  simp only [Finset.sum_neg_distrib, add_neg_cancel]

/-- **Jacobi Identity for the Canonical Poisson Bracket:**
For any `C²` functions `F, G, H : Phase n → ℝ`,
`{F, {G, H}} + {G, {H, F}} + {H, {F, G}} = 0`. -/
theorem poissonBracket_jacobi {n : ℕ} {F G H : Phase n → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hH : ContDiff ℝ 2 H) (x : Phase n) :
    poissonBracket F (poissonBracket G H) x +
      poissonBracket G (poissonBracket H F) x +
      poissonBracket H (poissonBracket F G) x = 0 := by
  have expand : ∀ {A B C : Phase n → ℝ},
      ContDiff ℝ 2 B → ContDiff ℝ 2 C →
      poissonBracket A (poissonBracket B C) x =
        (∑ a, ∑ b, ∑ c, ∑ d,
          sympJ n a b * grad A x a *
            (sympJ n c d * fderiv ℝ (fun y => grad B y c) x (Pi.single b 1) * grad C x d)) +
        (∑ a, ∑ b, ∑ c, ∑ d,
          sympJ n a b * grad A x a *
            (sympJ n c d * grad B x c * fderiv ℝ (fun y => grad C y d) x (Pi.single b 1))) := by
    intro A B C hB hC
    rw [poissonBracket_eq_double_sum]
    simp_rw [grad_poissonBracket hB hC, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1 <;>
    · refine Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => ?_
      ring
  rw [expand hG hH, expand hH hF, expand hF hG]
  have h1 := jacobi_cancel_pair (F := F) (G := G) (H := H) hF x
  have h2 := jacobi_cancel_pair (F := G) (G := H) (H := F) hG x
  have h3 := jacobi_cancel_pair (F := H) (G := F) (H := G) hH x
  linarith

/-- A trajectory `z : ℝ → Phase n` satisfies Hamilton's equations for Hamiltonian `H` if
`z'(t) = J ∇H(z(t))` for all `t ∈ ℝ`. -/
def IsHamTrajectory {n : ℕ} (H : Phase n → ℝ) (z : ℝ → Phase n) : Prop :=
  ∀ t : ℝ, HasDerivAt z (hamVec H (z t)) t

/-- Time derivative of an observable `F` along a Hamiltonian trajectory equals the Poisson bracket
`{F, H}`. -/
theorem hamFlow_hasDerivAt_poisson {n : ℕ} {H F : Phase n → ℝ} {z : ℝ → Phase n} {t : ℝ}
    (hz : HasDerivAt z (hamVec H (z t)) t) (hF : DifferentiableAt ℝ F (z t)) :
    HasDerivAt (fun s => F (z s)) (poissonBracket F H (z t)) t := by
  have hcomp := hF.hasFDerivAt.comp_hasDerivAt t hz
  rw [← grad_dot_eq_fderiv F (z t) (hamVec H (z t))] at hcomp
  exact hcomp

theorem hamFlow_deriv_eq_poisson {n : ℕ} {H F : Phase n → ℝ} {z : ℝ → Phase n} {t : ℝ}
    (hz : HasDerivAt z (hamVec H (z t)) t) (hF : DifferentiableAt ℝ F (z t)) :
    deriv (fun s => F (z s)) t = poissonBracket F H (z t) :=
  (hamFlow_hasDerivAt_poisson hz hF).deriv

/-- **Conservation of Energy:** along any Hamiltonian trajectory of a differentiable Hamiltonian
`H`, the energy `H(z(t))` is constant. -/
theorem hamFlow_energy_conserved {n : ℕ} {H : Phase n → ℝ} {z : ℝ → Phase n}
    (hz : IsHamTrajectory H z) (hH : ∀ t, DifferentiableAt ℝ H (z t)) (t : ℝ) :
    H (z t) = H (z 0) := by
  have hderiv : ∀ s, HasDerivAt (fun τ => H (z τ)) 0 s := fun s => by
    have h := hamFlow_hasDerivAt_poisson (hz s) (hH s)
    rwa [poissonBracket_self] at h
  exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0

/-- **First Integral Characterization:** a differentiable observable `F` is conserved along a
Hamiltonian trajectory `z` of `H` if and only if `{F, H}(z(t)) = 0` for all `t`. -/
theorem firstIntegral_iff_poisson_zero {n : ℕ} {H F : Phase n → ℝ} {z : ℝ → Phase n}
    (hz : IsHamTrajectory H z) (hF : ∀ t, DifferentiableAt ℝ F (z t)) :
    (∀ t, F (z t) = F (z 0)) ↔ (∀ t, poissonBracket F H (z t) = 0) := by
  constructor
  · intro hconst t
    have h1 : deriv (fun s => F (z s)) t = 0 := by
      have heq : (fun s => F (z s)) = fun _ => F (z 0) := funext hconst
      rw [heq, deriv_const]
    rw [← hamFlow_deriv_eq_poisson (hz t) (hF t), h1]
  · intro hzero t
    have hderiv : ∀ s, HasDerivAt (fun τ => F (z τ)) 0 s := fun s => by
      have h := hamFlow_hasDerivAt_poisson (hz s) (hF s)
      rwa [hzero s] at h
    exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t 0

/-- Divergence of a vector field `X : Phase n → Phase n` on canonical phase space. -/
noncomputable def divPhase {n : ℕ} (X : Phase n → Phase n) (x : Phase n) : ℝ :=
  ∑ k : Fin n ⊕ Fin n, fderiv ℝ (fun y => X y k) x (Pi.single k 1)

/-- **Liouville's Theorem (Divergence-Free Hamiltonian Flow):**
For every `C²` Hamiltonian `H : Phase n → ℝ`, the Hamiltonian vector field `X_H = J ∇H` is
identically divergence-free (`div(X_H) = 0`). -/
theorem hamVec_div_zero {n : ℕ} {H : Phase n → ℝ} (hH : ContDiff ℝ 2 H) (x : Phase n) :
    divPhase (hamVec H) x = 0 := by
  have hcoord : ∀ k : Fin n ⊕ Fin n,
      fderiv ℝ (fun y => hamVec H y k) x (Pi.single k 1) =
        ∑ j : Fin n ⊕ Fin n,
          sympJ n k j * fderiv ℝ (fun y => grad H y j) x (Pi.single k 1) := by
    intro k
    have hfun : (fun y => hamVec H y k) =
        fun y => ∑ j : Fin n ⊕ Fin n, sympJ n k j * grad H y j := by
      ext y; simp [hamVec, Matrix.mulVec, dotProduct]
    have hderiv : HasFDerivAt (fun y => hamVec H y k)
        (∑ j : Fin n ⊕ Fin n,
          sympJ n k j • fderiv ℝ (fun y => grad H y j) x) x := by
      rw [hfun]
      exact HasFDerivAt.fun_sum fun j _ =>
        ((hasFDerivAt_grad_coord hH x j).differentiableAt.hasFDerivAt).const_mul (sympJ n k j)
    rw [hderiv.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul]
  rw [divPhase]
  simp_rw [hcoord]
  have hneg :
      (∑ k : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n,
        sympJ n k j * fderiv ℝ (fun y => grad H y j) x (Pi.single k 1)) =
      -(∑ k : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n,
        sympJ n k j * fderiv ℝ (fun y => grad H y j) x (Pi.single k 1)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sympJ_antisymm n k j, fderiv_grad_coord_symm hH x j k]
    ring
  linarith

/-! ## 4. Lagrangian Subspaces & Liouville–Arnold Involutivity Theorem -/

/-- The symplectic orthogonal complement `Wᗮ = {u | ∀ v ∈ W, ω(u, v) = 0}` of a subspace `W`. -/
def sympOrthogonal {n : ℕ} (W : Submodule ℝ (Phase n)) : Submodule ℝ (Phase n) where
  carrier := {u | ∀ v ∈ W, sympForm u v = 0}
  add_mem' {u₁ u₂} h₁ h₂ v hv := by rw [sympForm_add_left, h₁ v hv, h₂ v hv, add_zero]
  zero_mem' v _ := sympForm_zero_left v
  smul_mem' c {u} hu v hv := by rw [sympForm_smul_left, hu v hv, mul_zero]

theorem mem_sympOrthogonal {n : ℕ} {W : Submodule ℝ (Phase n)} {u : Phase n} :
    u ∈ sympOrthogonal W ↔ ∀ v ∈ W, sympForm u v = 0 := Iff.rfl

/-- A subspace `W ≤ Phase n` is **isotropic** if `ω` vanishes identically on `W × W`. -/
def IsIsotropic {n : ℕ} (W : Submodule ℝ (Phase n)) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, sympForm u v = 0

theorem isIsotropic_iff_le_sympOrthogonal {n : ℕ} (W : Submodule ℝ (Phase n)) :
    IsIsotropic W ↔ W ≤ sympOrthogonal W := Iff.rfl

/-- A subspace `W ≤ Phase n` is **Lagrangian** if it is isotropic of dimension `n`. -/
def IsLagrangian {n : ℕ} (W : Submodule ℝ (Phase n)) : Prop :=
  IsIsotropic W ∧ Module.finrank ℝ W = n

/-- **Symplectic Orthogonal Dimension Theorem:**
For every subspace `W ≤ Phase n`, `dim W + dim Wᗮ = 2n`. -/
theorem finrank_sympOrthogonal {n : ℕ} (W : Submodule ℝ (Phase n)) :
    Module.finrank ℝ W + Module.finrank ℝ (sympOrthogonal W) = 2 * n := by
  let Φ : Phase n →ₗ[ℝ] Module.Dual ℝ W :=
    { toFun := fun u =>
        { toFun := fun v => sympForm u v.1
          map_add' := fun v₁ v₂ => sympForm_add_right u v₁.1 v₂.1
          map_smul' := fun c v => by simp [sympForm_smul_right] }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => sympForm_add_left u₁ u₂ v.1
      map_smul' := fun c u => LinearMap.ext fun v => by simp [sympForm_smul_left] }
  have hker : LinearMap.ker Φ = sympOrthogonal W := by
    ext u
    simp only [LinearMap.mem_ker, mem_sympOrthogonal, Φ]
    constructor
    · intro hu v hv
      have := congrArg (fun f : Module.Dual ℝ W => f ⟨v, hv⟩) hu
      simpa using this
    · intro hu
      exact LinearMap.ext fun v => hu v.1 v.2
  have hsurj : Function.Surjective Φ := by
    have hsurj_full : Function.Surjective (sympBilin n) := by
      intro ψ
      let w : Phase n := fun k => ψ (Pi.single k 1)
      refine ⟨sympJ n *ᵥ w, LinearMap.ext fun v => ?_⟩
      change sympForm (sympJ n *ᵥ w) v = ψ v
      rw [sympForm_sympJ_left]
      have hv : v = ∑ k : Fin n ⊕ Fin n, v k • Pi.single k (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      rw [map_sum]
      simp only [dotProduct, w, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    intro φ
    rcases Submodule.exists_isCompl W with ⟨W', hcomp⟩
    let ψ : Module.Dual ℝ (Phase n) :=
      φ.comp (Submodule.projectionOnto W W' hcomp)
    rcases hsurj_full ψ with ⟨u, hu⟩
    refine ⟨u, LinearMap.ext fun v => ?_⟩
    have hv := congrArg (fun f : Module.Dual ℝ (Phase n) => f v.1) hu
    have hproj : Submodule.projectionOnto W W' hcomp v.1 = v :=
      Submodule.projectionOnto_apply_left hcomp v
    simpa [Φ, sympBilin, ψ, hproj] using hv
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hrange : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, Subspace.dual_finrank_eq, hker] at hrk
  have hdim_phase : Module.finrank ℝ (Phase n) = 2 * n := by
    simp [Phase, Fintype.card_sum, Fintype.card_fin, two_mul]
  omega

/-- Every isotropic subspace of `Phase n` has dimension at most `n`. -/
theorem isIsotropic_finrank_le {n : ℕ} {W : Submodule ℝ (Phase n)} (hW : IsIsotropic W) :
    Module.finrank ℝ W ≤ n := by
  have hle : Module.finrank ℝ W ≤ Module.finrank ℝ (sympOrthogonal W) :=
    Submodule.finrank_mono ((isIsotropic_iff_le_sympOrthogonal W).mp hW)
  have hsum := finrank_sympOrthogonal W
  omega

/-- A subspace `W ≤ Phase n` is Lagrangian if and only if it equals its own symplectic orthogonal
complement (`Wᗮ = W`). -/
theorem isLagrangian_iff_eq_sympOrthogonal {n : ℕ} (W : Submodule ℝ (Phase n)) :
    IsLagrangian W ↔ sympOrthogonal W = W := by
  constructor
  · rintro ⟨hiso, hdim⟩
    have hle : W ≤ sympOrthogonal W := (isIsotropic_iff_le_sympOrthogonal W).mp hiso
    have hsum := finrank_sympOrthogonal W
    have hdim_orth : Module.finrank ℝ (sympOrthogonal W) = Module.finrank ℝ W := by omega
    exact (Submodule.eq_of_le_of_finrank_eq hle hdim_orth.symm).symm
  · intro heq
    refine ⟨?_, ?_⟩
    · rw [isIsotropic_iff_le_sympOrthogonal, heq]
    · have hsum := finrank_sympOrthogonal W
      rw [heq] at hsum
      omega

/-- **Liouville–Arnold Tangent-Space Involutivity Theorem (Arnold 1963 / §49):**
Given `n` functions `F : Fin n → Phase n → ℝ` differentiable at `x` whose gradients `∇F_i(x)`
are linearly independent and pairwise in involution (`{F_i, F_j}(x) = 0`):
1. The `n` Hamiltonian vector fields `X_i = hamVec (F i) x` are linearly independent,
2. Every `X_i` is tangent to the joint level set (`∀ i j, ∇F_j(x) · X_i = 0`),
3. Their span `W = span ℝ {X_1, …, X_n}` is an `n`-dimensional **Lagrangian subspace** of
   `(Phase n, ω)`,
4. `W` coincides with the joint tangent space `⋂ j, ker (dF_j(x))`. -/
theorem involution_spans_lagrangian {n : ℕ} (F : Fin n → Phase n → ℝ) (x : Phase n)
    (hind : LinearIndependent ℝ (fun i => grad (F i) x))
    (hinv : ∀ i j, poissonBracket (F i) (F j) x = 0) :
    let X : Fin n → Phase n := fun i => hamVec (F i) x
    let W : Submodule ℝ (Phase n) := Submodule.span ℝ (Set.range X)
    let K : Submodule ℝ (Phase n) := ⨅ j : Fin n, LinearMap.ker (fderiv ℝ (F j) x).toLinearMap
    LinearIndependent ℝ X ∧
      (∀ i j, grad (F j) x ⬝ᵥ X i = 0) ∧
      IsLagrangian W ∧
      W = K := by
  intro X W K
  -- (1) Linear independence of X_i = J ∇F_i(x)
  have hX_ind : LinearIndependent ℝ X := by
    let Jlin : Phase n →ₗ[ℝ] Phase n := Matrix.toLin' (sympJ n)
    have hJ_inj : Function.Injective Jlin := by
      intro u v huv
      have h1 : sympJ n *ᵥ (sympJ n *ᵥ u) = sympJ n *ᵥ (sympJ n *ᵥ v) :=
        congrArg (sympJ n *ᵥ ·) huv
      rw [sympJ_mulVec_sympJ_mulVec, sympJ_mulVec_sympJ_mulVec] at h1
      exact neg_inj.mp h1
    have hX_eq : X = fun i => Jlin (grad (F i) x) := rfl
    rw [hX_eq]
    exact hind.map' Jlin (LinearMap.ker_eq_bot.mpr hJ_inj)
  -- (2) Tangency to joint level set
  have htan : ∀ i j, grad (F j) x ⬝ᵥ X i = 0 := fun i j => by
    change poissonBracket (F j) (F i) x = 0
    exact hinv j i
  -- (3) W is Lagrangian
  have hW_iso : IsIsotropic W := by
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, rfl⟩
        change sympForm (sympJ n *ᵥ grad (F i) x) (sympJ n *ᵥ grad (F j) x) = 0
        rw [sympForm_sympJ_both]
        exact hinv i j
      · exact sympForm_zero_right _
      · intro y₁ y₂ _ _ hy₁ hy₂; rw [sympForm_add_right, hy₁, hy₂, add_zero]
      · intro c y _ hy; rw [sympForm_smul_right, hy, mul_zero]
    · exact sympForm_zero_left _
    · intro y₁ y₂ _ _ hy₁ hy₂; rw [sympForm_add_left, hy₁, hy₂, add_zero]
    · intro c y _ hy; rw [sympForm_smul_left, hy, mul_zero]
  have hW_dim : Module.finrank ℝ W = n := by
    rw [finrank_span_eq_card hX_ind, Fintype.card_fin]
  have hW_lag : IsLagrangian W := ⟨hW_iso, hW_dim⟩
  -- (4) K = sympOrthogonal W = W
  have hK_eq_orth : K = sympOrthogonal W := by
    ext v
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      mem_sympOrthogonal]
    constructor
    · intro hv u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨j, rfl⟩
        rw [sympForm_antisymm]
        have h1 : sympForm (X j) v = grad (F j) x ⬝ᵥ v := sympForm_sympJ_left _ _
        rw [h1, grad_dot_eq_fderiv, hv j, neg_zero]
      · exact sympForm_zero_right _
      · intro y₁ y₂ _ _ hy₁ hy₂; rw [sympForm_add_right, hy₁, hy₂, add_zero]
      · intro c y _ hy; rw [sympForm_smul_right, hy, mul_zero]
    · intro hv j
      rw [← grad_dot_eq_fderiv, ← sympForm_sympJ_left, sympForm_antisymm]
      have hmem : X j ∈ W := Submodule.subset_span ⟨j, rfl⟩
      change -sympForm v (X j) = 0
      rw [hv (X j) hmem, neg_zero]
  have hWK : W = K := by
    rw [hK_eq_orth, (isLagrangian_iff_eq_sympOrthogonal W).mp hW_lag]
  exact ⟨hX_ind, htan, hW_lag, hWK⟩

/-! ## 5. Arnold's Discrete-Subgroup & Invariant-Torus Classification Lemma -/

/-- The standard `n`-torus `𝕋ⁿ = (ℝ / ℤ)ⁿ`. -/
abbrev Torus (n : ℕ) := Fin n → AddCircle (1 : ℝ)

/-- **Arnold's Discrete-Subgroup Lattice Lemma (Arnold 1963 / §49):**
Every discrete additive subgroup `Γ ≤ ℝⁿ` is a free abelian lattice of rank `k ≤ n`,
generated over `ℤ` by `k` `ℝ`-linearly independent vectors `v₁, …, v_k ∈ ℝⁿ`. -/
theorem discrete_addSubgroup_free_basis {n : ℕ} (Γ : AddSubgroup (Fin n → ℝ))
    [DiscreteTopology Γ] :
    ∃ (k : ℕ) (_ : k ≤ n) (v : Fin k → (Fin n → ℝ)),
      LinearIndependent ℝ v ∧ AddSubgroup.closure (Set.range v) = Γ := by
  let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Γ : Set (Fin n → ℝ))
  let Γ' : Submodule ℤ W := Γ.toIntSubmodule.comap (W.subtype.restrictScalars ℤ)
  have hdisc' : DiscreteTopology Γ' := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    let f : Γ' → Γ := fun y => ⟨y.1.1, y.2⟩
    have hf_cont : Continuous f :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    have hf_inj : Function.Injective f := fun y₁ y₂ h =>
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : Γ → Fin n → ℝ) h))
    have hpre : f ⁻¹' {f x} = {x} := by
      ext y; simp [hf_inj.eq_iff]
    rw [← hpre]
    exact (isOpen_discrete {f x}).preimage hf_cont
  have hspan_top : Submodule.span ℝ (Γ' : Set W) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w.1 ∈ W := w.2
    have hmem : ∀ z ∈ W, ∃ u : W, u.1 = z ∧ u ∈ Submodule.span ℝ (Γ' : Set W) := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · intro g hg
        refine ⟨⟨g, Submodule.subset_span hg⟩, rfl, Submodule.subset_span ?_⟩
        exact hg
      · exact ⟨0, rfl, Submodule.zero_mem _⟩
      · rintro x y _ _ ⟨ux, hux, huxm⟩ ⟨uy, huy, huym⟩
        exact ⟨ux + uy, by simp [hux, huy], Submodule.add_mem _ huxm huym⟩
      · rintro c x _ ⟨ux, hux, huxm⟩
        exact ⟨c • ux, by simp [hux], Submodule.smul_mem _ c huxm⟩
    rcases hmem w.1 hw with ⟨u, hu, hum⟩
    have hwu : u = w := Subtype.ext hu
    rwa [← hwu]
  have : DiscreteTopology Γ' := hdisc'
  have : IsZLattice ℝ Γ' := ⟨hspan_top⟩
  have : Module.Free ℤ Γ' := ZLattice.module_free ℝ Γ'
  have : Module.Finite ℤ Γ' := ZLattice.module_finite ℝ Γ'
  let k : ℕ := Module.finrank ℝ W
  have hk_le : k ≤ n := by
    have h1 : Module.finrank ℝ W ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le W
    simpa [k] using h1
  have hrank : Module.finrank ℤ Γ' = k := ZLattice.rank ℝ Γ'
  let bZ : Module.Basis (Fin k) ℤ Γ' := Module.finBasisOfFinrankEq ℤ Γ' hrank
  let vW : Fin k → W := fun i => (bZ i).1
  let v : Fin k → (Fin n → ℝ) := fun i => (vW i).1
  -- Show vW spans W over ℝ
  have hvW_span : ⊤ ≤ Submodule.span ℝ (Set.range vW) := by
    rw [← hspan_top, Submodule.span_le]
    intro w hw
    have hw_mem : (⟨w, hw⟩ : Γ') ∈ Submodule.span ℤ (Set.range bZ) := by
      rw [bZ.span_eq]; trivial
    have hlin : (⟨w, hw⟩ : Γ') = ∑ i : Fin k, (bZ.repr ⟨w, hw⟩ i) • bZ i :=
      (bZ.sum_repr ⟨w, hw⟩).symm
    have hval : w = ∑ i : Fin k, ((bZ.repr ⟨w, hw⟩ i : ℤ) : ℝ) • vW i := by
      have h1 := congrArg (fun z : Γ' => (z : W)) hlin
      simp only [Submodule.coe_sum, SetLike.val_smul] at h1
      exact h1.trans (Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul ℝ _ _).symm)
    rw [hval]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, rfl⟩
  have hvW_ind : LinearIndependent ℝ vW :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hvW_span (by simp [k])
  have hv_ind : LinearIndependent ℝ v :=
    hvW_ind.map' W.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  -- Show AddSubgroup.closure (Set.range v) = Γ
  have hclos : AddSubgroup.closure (Set.range v) = Γ := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact (bZ i).2
    · intro g hg
      let gW : W := ⟨g, Submodule.subset_span hg⟩
      let g' : Γ' := ⟨gW, hg⟩
      have hrep : g' = ∑ i : Fin k, (bZ.repr g' i) • bZ i := (bZ.sum_repr g').symm
      have hg_eq : g = ∑ i : Fin k, (bZ.repr g' i) • v i := by
        have h1 := congrArg (fun z : Γ' => ((z : W) : Fin n → ℝ)) hrep
        simp only [Submodule.coe_sum, SetLike.val_smul] at h1
        exact h1
      rw [hg_eq]
      refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ ?_ _
      exact AddSubgroup.subset_closure ⟨i, rfl⟩
  exact ⟨k, hk_le, v, hv_ind, hclos⟩

/-- **Compact Quotient ⇒ Full-Rank Lattice (`k = n`):**
If `Γ ≤ ℝⁿ` is a discrete additive subgroup whose quotient `ℝⁿ / Γ` is compact, then `Γ` is
generated over `ℤ` by an `ℝ`-basis `b : Fin n → ℝⁿ` of full rank `n`. -/
theorem compact_quotient_full_rank {n : ℕ} (Γ : AddSubgroup (Fin n → ℝ))
    [DiscreteTopology Γ] [CompactSpace ((Fin n → ℝ) ⧸ Γ)] :
    ∃ b : Module.Basis (Fin n) ℝ (Fin n → ℝ), AddSubgroup.closure (Set.range b) = Γ := by
  rcases discrete_addSubgroup_free_basis Γ with ⟨k, hk_le, v, hv_ind, hclos⟩
  let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range v)
  have hΓ_sub_W : (Γ : Set (Fin n → ℝ)) ⊆ W := by
    intro g hg
    rw [← hclos] at hg
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
    · exact Submodule.zero_mem W
    · intro x y _ _ hx hy; exact Submodule.add_mem W hx hy
    · intro x _ hx; exact Submodule.neg_mem W hx
  -- Prove W = ⊤ by contradiction: otherwise a nonzero linear functional vanishing on W
  -- descends to a continuous surjection (ℝⁿ ⧸ Γ) → ℝ, contradicting compactness.
  have hW_top : W = ⊤ := by
    by_contra hne
    rcases Submodule.exists_isCompl W with ⟨W', hcomp⟩
    have hW'_ne : W' ≠ ⊥ := by
      intro hbot
      have htop := hcomp.sup_eq_top
      rw [hbot, sup_bot_eq] at htop
      exact hne htop
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne with ⟨y, hyW', hy0⟩
    have hex_i : ∃ i : Fin n, y i ≠ 0 := by
      by_contra hall; push Not at hall; exact hy0 (funext hall)
    rcases hex_i with ⟨i, hyi⟩
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj i).comp (W'.subtype.comp (Submodule.projectionOnto W' W hcomp.symm))
    have hφ_W : ∀ w ∈ W, φ w = 0 := by
      intro w hw
      have hproj : Submodule.projectionOnto W' W hcomp.symm w = 0 :=
        Submodule.projectionOnto_apply_right hcomp.symm ⟨w, hw⟩
      simp [φ, hproj]
    have hφ_y : φ y = y i := by
      have hproj : Submodule.projectionOnto W' W hcomp.symm y = ⟨y, hyW'⟩ :=
        Submodule.projectionOnto_apply_left hcomp.symm ⟨y, hyW'⟩
      simp [φ, hproj]
    have hφ_surj : Function.Surjective φ := by
      intro r
      refine ⟨(r / y i) • y, ?_⟩
      rw [map_smul, smul_eq_mul, hφ_y]
      field_simp [hyi]
    have hφ_Γ : ∀ g ∈ Γ, φ.toAddMonoidHom g = 0 := fun g hg => hφ_W g (hΓ_sub_W hg)
    let φbar : ((Fin n → ℝ) ⧸ Γ) →+ ℝ := QuotientAddGroup.lift Γ φ.toAddMonoidHom hφ_Γ
    have hφbar_cont : Continuous φbar :=
      continuous_quot_lift _ (LinearMap.continuous_of_finiteDimensional φ)
    have hφbar_surj : Function.Surjective φbar := by
      intro r
      rcases hφ_surj r with ⟨x, hx⟩
      exact ⟨QuotientAddGroup.mk x, hx⟩
    have hcompact_univ : IsCompact (Set.univ : Set ℝ) := by
      rw [← Set.range_eq_univ.mpr hφbar_surj, ← Set.image_univ]
      exact isCompact_univ.image hφbar_cont
    rcases hcompact_univ.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
    have hmem : max R 0 + 1 ∈ Metric.closedBall (0 : ℝ) R := hR (Set.mem_univ _)
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    have hpos : 0 ≤ max R 0 + 1 := by linarith [le_max_right R 0]
    rw [abs_of_nonneg hpos] at hmem
    linarith [le_max_left R 0]
  have hk_eq : k = n := by
    have hdim : Module.finrank ℝ W = k := by
      rw [finrank_span_eq_card hv_ind, Fintype.card_fin]
    rw [hW_top, finrank_top] at hdim
    simpa using hdim.symm
  subst hk_eq
  let b : Module.Basis (Fin k) ℝ (Fin k → ℝ) := Module.Basis.mk hv_ind hW_top.ge
  refine ⟨b, ?_⟩
  have hrange : Set.range b = Set.range v := by
    ext x; simp [b]
  rwa [hrange]

/-- **Arnold's Compact Connected Abelian Quotient Classification (`ℝⁿ / Γ ≃ₜ 𝕋ⁿ`):**
Every compact quotient `(Fin n → ℝ) ⧸ Γ` by a discrete additive subgroup `Γ ≤ ℝⁿ` admits an
explicit topological group isomorphism (homeomorphism and additive group isomorphism) onto the
standard `n`-torus `Torus n = Fin n → AddCircle (1 : ℝ)`. -/
theorem arnold_torus_homeomorph {n : ℕ} (Γ : AddSubgroup (Fin n → ℝ))
    [DiscreteTopology Γ] [CompactSpace ((Fin n → ℝ) ⧸ Γ)] :
    ∃ e : ((Fin n → ℝ) ⧸ Γ) ≃ₜ Torus n, ∀ x y, e (x + y) = e x + e y := by
  rcases compact_quotient_full_rank Γ with ⟨b, hclos⟩
  let ψ : (Fin n → ℝ) →+ Torus n :=
    { toFun := fun x i => (b.repr x i : AddCircle (1 : ℝ))
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  have hker : ψ.ker = Γ := by
    ext x
    simp only [AddMonoidHom.mem_ker, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    constructor
    · intro hx
      have hcoord : ∀ i : Fin n, ∃ z : ℤ, (z : ℝ) = b.repr x i := fun i => by
        have hi := congrFun hx i
        rw [Pi.zero_apply, AddCircle.coe_eq_zero_iff] at hi
        rcases hi with ⟨z, hz⟩
        exact ⟨z, by simpa using hz⟩
      choose z hz using hcoord
      have hx_eq : x = ∑ i : Fin n, z i • b i := by
        calc
          x = ∑ i : Fin n, (b.repr x i) • b i := (b.sum_repr x).symm
          _ = ∑ i : Fin n, (z i : ℝ) • b i := by
              refine Finset.sum_congr rfl fun i _ => by rw [hz i]
          _ = ∑ i : Fin n, z i • b i := by
              refine Finset.sum_congr rfl fun i _ => Int.cast_smul_eq_zsmul ℝ (z i) (b i)
      rw [hx_eq, ← hclos]
      refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ ?_ _
      exact AddSubgroup.subset_closure ⟨i, rfl⟩
    · intro hx
      rw [← hclos] at hx
      have hmem : ∀ y ∈ AddSubgroup.closure (Set.range b), ψ y = 0 := by
        intro y hy
        refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨j, rfl⟩
          ext i
          simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply, b.repr_self,
            Finsupp.single_apply]
          split_ifs
          · exact AddCircle.coe_period 1
          · exact QuotientAddGroup.mk_zero _
        · exact map_zero ψ
        · intro u w _ _ hu hw; rw [map_add ψ, hu, hw, add_zero]
        · intro u _ hu; rw [map_neg ψ, hu, neg_zero]
      exact hmem x hx
  have hsurj : Function.Surjective ψ := by
    intro θ
    have hlift : ∀ i : Fin n, ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = θ i :=
      fun i => QuotientAddGroup.mk_surjective (θ i)
    choose r hr using hlift
    refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm r), ?_⟩
    ext i
    simp [ψ, hr i]
  let eKer : ((Fin n → ℝ) ⧸ ψ.ker) ≃+ Torus n :=
    QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj
  let eAdd : ((Fin n → ℝ) ⧸ Γ) ≃+ Torus n :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans eKer
  have hψ_cont : Continuous ψ := by
    refine continuous_pi fun i => ?_
    have hcoord_cont : Continuous (fun x : Fin n → ℝ => b.repr x i) := by
      let f : (Fin n → ℝ) →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp b.repr.toLinearMap
      exact LinearMap.continuous_of_finiteDimensional f
    exact QuotientAddGroup.continuous_mk.comp hcoord_cont
  have heAdd_cont : Continuous eAdd := by
    have hq : Topology.IsQuotientMap (QuotientAddGroup.mk : (Fin n → ℝ) → (Fin n → ℝ) ⧸ Γ) :=
      isQuotientMap_quot_mk
    exact hq.continuous_iff.mpr hψ_cont
  let eHomeo : ((Fin n → ℝ) ⧸ Γ) ≃ₜ Torus n :=
    Continuous.homeoOfEquivCompactToT2 (f := eAdd.toEquiv) heAdd_cont
  exact ⟨eHomeo, fun x y => eAdd.map_add x y⟩

/-- Converse: any full-rank lattice `Γ = ℤ b₁ + ⋯ + ℤ bₙ` in `ℝⁿ` has compact quotient `ℝⁿ / Γ`. -/
theorem full_rank_lattice_compact_quotient {n : ℕ} (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    CompactSpace ((Fin n → ℝ) ⧸ AddSubgroup.closure (Set.range b)) := by
  let Γ := AddSubgroup.closure (Set.range b)
  let cube : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hcube_compact : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  let φ : (Fin n → ℝ) → ((Fin n → ℝ) ⧸ Γ) :=
    fun t => QuotientAddGroup.mk (∑ i : Fin n, t i • b i)
  have hφ_cont : Continuous φ := by
    refine QuotientAddGroup.continuous_mk.comp ?_
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact (continuous_apply i).smul continuous_const
  have hsurj : φ '' cube = Set.univ := by
    ext q
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    rcases QuotientAddGroup.mk_surjective q with ⟨x, rfl⟩
    let t : Fin n → ℝ := fun i => Int.fract (b.repr x i)
    refine ⟨t, fun i _ => ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩, ?_⟩
    show QuotientAddGroup.mk (∑ i : Fin n, t i • b i) = QuotientAddGroup.mk x
    rw [QuotientAddGroup.eq]
    have hdiff : -(∑ i : Fin n, t i • b i) + x =
        ∑ i : Fin n, (⌊b.repr x i⌋ : ℤ) • b i := by
      have hx : x = ∑ i : Fin n, (b.repr x i) • b i := (b.sum_repr x).symm
      conv_lhs => rw [hx]
      rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul, ← Int.cast_smul_eq_zsmul ℝ]
      congr 1
      dsimp only [t]
      rw [Int.fract]
      ring
    rw [hdiff]
    refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ ?_ _
    exact AddSubgroup.subset_closure ⟨i, rfl⟩
  exact ⟨by rw [← hsurj]; exact hcube_compact.image hφ_cont⟩

/-! ## 6. Quasi-Periodic Linear Torus Flow & Non-Resonant Ergodicity (Kronecker–Weyl) -/

/-- Linear quasi-periodic flow `θ(t) = θ₀ + t ω (mod ℤⁿ)` on the standard `n`-torus `𝕋ⁿ`. -/
def torusFlow {n : ℕ} (ω : Fin n → ℝ) (θ₀ : Torus n) (t : ℝ) : Torus n :=
  fun i => θ₀ i + ((t * ω i : ℝ) : AddCircle (1 : ℝ))

/-- Projection of `ℝⁿ` onto the standard `n`-torus `𝕋ⁿ = (ℝ / ℤ)ⁿ`. -/
def torusMk {n : ℕ} (x : Fin n → ℝ) : Torus n := fun i => (x i : AddCircle (1 : ℝ))

/-- **Quasi-Periodic Linear Flow on the Invariant Torus:**
The constant vector field `ω ∈ ℝⁿ` generates the linear flow `θ(t) = θ₀ + t ω (mod ℤⁿ)`,
satisfying the 1-parameter group law and equivariance under `torusMk`. -/
theorem torus_quasiperiodic_flow {n : ℕ} (ω : Fin n → ℝ) :
    (∀ θ₀, torusFlow ω θ₀ 0 = θ₀) ∧
    (∀ θ₀ s t, torusFlow ω (torusFlow ω θ₀ s) t = torusFlow ω θ₀ (s + t)) ∧
    (∀ x₀ t, torusMk (x₀ + t • ω) = torusFlow ω (torusMk x₀) t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ₀; ext i; simp [torusFlow]
  · intro θ₀ s t; ext i
    simp only [torusFlow, add_assoc, ← AddCircle.coe_add]
    congr 2; ring
  · intro x₀ t; ext i
    simp [torusMk, torusFlow]

/-- A frequency vector `ω ∈ ℝⁿ` is **non-resonant** (rationally independent) if
`k · ω ≠ 0` for every nonzero integer wavevector `k ∈ ℤⁿ \ {0}`. -/
def IsNonResonant {n : ℕ} (ω : Fin n → ℝ) : Prop :=
  ∀ k : Fin n → ℤ, k ≠ 0 → ∑ i : Fin n, (k i : ℝ) * ω i ≠ 0

/-- Multi-dimensional Fourier character `e_k(θ) = exp(2π i ∑ j, k_j θ_j)` on `𝕋ⁿ`. -/
noncomputable def torusMode {n : ℕ} (k : Fin n → ℤ) (θ : Torus n) : ℂ :=
  ∏ i : Fin n, fourier (k i) (θ i)

/-- A trigonometric polynomial `f(θ) = ∑_{k ∈ S} c_k e_k(θ)` on `𝕋ⁿ`. -/
noncomputable def trigPoly {n : ℕ} (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (θ : Torus n) : ℂ :=
  ∑ k ∈ S, c k * torusMode k θ

private lemma torusMode_zero {n : ℕ} (θ : Torus n) :
    torusMode (0 : Fin n → ℤ) θ = 1 := by
  simp [torusMode]

private lemma torusMode_torusFlow {n : ℕ} (k : Fin n → ℤ) (ω : Fin n → ℝ)
    (θ₀ : Torus n) (t : ℝ) :
    torusMode k (torusFlow ω θ₀ t) =
      torusMode k θ₀ *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin n, (k i : ℝ) * ω i : ℝ) : ℂ) * (t : ℂ)) := by
  have hcoord : ∀ i : Fin n,
      fourier (k i) (torusFlow ω θ₀ t i) =
        fourier (k i) (θ₀ i) *
          Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * ((t * ω i : ℝ) : ℂ)) := by
    intro i
    rcases QuotientAddGroup.mk_surjective (θ₀ i) with ⟨r, hr⟩
    simp only [torusFlow, ← hr, ← AddCircle.coe_add, fourier_coe_apply,
      Complex.ofReal_one, div_one, Complex.ofReal_add]
    rw [← Complex.exp_add]
    congr 1
    ring
  simp only [torusMode, hcoord, Finset.prod_mul_distrib]
  congr 1
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Time-average decay of a single nonzero non-resonant Fourier mode `e_k(θ₀ + t ω)`:
`(1 / T) ∫₀^T e_k(θ₀ + t ω) dt → 0` as `T → +∞`. -/
private lemma tendsto_time_average_mode_zero {n : ℕ} {ω : Fin n → ℝ} {k : Fin n → ℤ}
    (hα : ∑ i : Fin n, (k i : ℝ) * ω i ≠ 0) (θ₀ : Torus n) :
    Filter.Tendsto
      (fun T : ℝ => (T⁻¹ : ℂ) * ∫ t in (0 : ℝ)..T, torusMode k (torusFlow ω θ₀ t))
      Filter.atTop (nhds 0) := by
  set α : ℝ := 2 * Real.pi * ∑ i : Fin n, (k i : ℝ) * ω i
  have hα_ne : α ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hα
  have hIα_ne : (Complex.I * (α : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα_ne)
  -- Explicit antiderivative of t ↦ exp(I α t)
  let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) / (Complex.I * (α : ℂ))
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F (Complex.exp (Complex.I * (α : ℂ) * (t : ℂ))) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => Complex.I * (α : ℂ) * (s : ℂ))
        (Complex.I * (α : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (α : ℂ))
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (α : ℂ) * (s : ℂ)))
        (Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) * (Complex.I * (α : ℂ))) t :=
      hlin.cexp
    simpa [F, mul_div_cancel_right₀ _ hIα_ne] using hexp.div_const (Complex.I * (α : ℂ))
  have hint : ∀ T : ℝ,
      ∫ t in (0 : ℝ)..T, torusMode k (torusFlow ω θ₀ t) =
        torusMode k θ₀ * (F T - F 0) := by
    intro T
    have hfun : (fun t : ℝ => torusMode k (torusFlow ω θ₀ t)) =
        fun t : ℝ => torusMode k θ₀ * Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) := by
      ext t
      rw [torusMode_torusFlow]
      congr 2
      simp only [α]
      push_cast
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    congr 1
    have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * (α : ℂ) * (t : ℂ))) := by
      fun_prop
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_deriv t)
      (hcont.intervalIntegrable 0 T)
  have hnorm_mode : ‖torusMode k θ₀‖ = 1 := by
    simp only [torusMode, norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rcases QuotientAddGroup.mk_surjective (θ₀ i) with ⟨r, hr⟩
    rw [← hr, fourier_coe_apply, Complex.ofReal_one, div_one]
    have harg : (2 * Real.pi * Complex.I * (k i : ℂ) * (r : ℂ)) =
        ((2 * Real.pi * (k i : ℝ) * r : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hnorm_bound : ∀ T : ℝ, 0 < T →
      ‖(T⁻¹ : ℂ) * ∫ t in (0 : ℝ)..T, torusMode k (torusFlow ω θ₀ t)‖ ≤
        (2 / |α|) * T⁻¹ := by
    intro T hT
    rw [hint T, norm_mul, norm_mul, hnorm_mode, one_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hT]
    have hFT : ‖F T - F 0‖ ≤ 2 / |α| := by
      have heq : F T - F 0 =
          (Complex.exp (Complex.I * (α : ℂ) * (T : ℂ)) - 1) / (Complex.I * (α : ℂ)) := by
        simp [F, sub_div]
      rw [heq, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hnum : ‖Complex.exp (Complex.I * (α : ℂ) * (T : ℂ)) - 1‖ ≤ 2 := by
        calc
          ‖Complex.exp (Complex.I * (α : ℂ) * (T : ℂ)) - 1‖
              ≤ ‖Complex.exp (Complex.I * (α : ℂ) * (T : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by
              have harg : Complex.I * (α : ℂ) * (T : ℂ) = ((α * T : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I, norm_one]
          _ = 2 := by norm_num
      exact div_le_div_of_nonneg_right hnum (abs_nonneg α)
    have := mul_le_mul_of_nonneg_left hFT (le_of_lt (inv_pos.mpr hT))
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 ((2 / |α|) / ε + 1), fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hT)
  have hT_gt : (2 / |α|) / ε < T := by
    linarith [le_trans (le_max_right 1 ((2 / |α|) / ε + 1)) hT]
  rw [dist_zero_right]
  calc
    ‖(T⁻¹ : ℂ) * ∫ t in (0 : ℝ)..T, torusMode k (torusFlow ω θ₀ t)‖
        ≤ (2 / |α|) * T⁻¹ := hnorm_bound T hT_pos
    _ = (2 / |α|) / T := (div_eq_mul_inv (2 / |α|) T).symm
    _ < ε := by
        rw [div_lt_iff₀ hT_pos]
        have h1 := (div_lt_iff₀ hε).mp hT_gt
        linarith

/-- **Ergodicity of Non-Resonant Torus Flows (Kronecker–Weyl Time Average = Space Average):**
For any non-resonant frequency vector `ω ∈ ℝⁿ` and any trigonometric polynomial
`f(θ) = ∑_{k ∈ S} c_k e_k(θ)` on `𝕋ⁿ`, the Birkhoff time average
`(1 / T) ∫₀^T f(θ₀ + t ω) dt` converges as `T → +∞` to the constant Fourier mode
`if 0 ∈ S then c 0 else 0` (the space average `∫_{𝕋ⁿ} f dθ`), uniformly for every `θ₀ ∈ 𝕋ⁿ`. -/
theorem nonresonant_time_average_eq_space_average {n : ℕ} {ω : Fin n → ℝ}
    (hω : IsNonResonant ω) (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (θ₀ : Torus n) :
    Filter.Tendsto
      (fun T : ℝ => (T⁻¹ : ℂ) * ∫ t in (0 : ℝ)..T, trigPoly S c (torusFlow ω θ₀ t))
      Filter.atTop (nhds (if (0 : Fin n → ℤ) ∈ S then c 0 else 0)) := by
  have hterm_tendsto : ∀ k ∈ S,
      Filter.Tendsto
        (fun T : ℝ => (T⁻¹ : ℂ) * ∫ t in (0 : ℝ)..T, c k * torusMode k (torusFlow ω θ₀ t))
        Filter.atTop (nhds (if k = 0 then c 0 else 0)) := by
    intro k _
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, torusMode_zero, mul_one, intervalIntegral.integral_const, sub_zero,
        Complex.real_smul]
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hT)
      field_simp [hT_ne]
    · simp only [hk, ↓reduceIte]
      have hmode := tendsto_time_average_mode_zero (hω k hk) θ₀
      have hmul := hmode.const_mul (c k)
      rw [mul_zero] at hmul
      refine Filter.Tendsto.congr (fun T => ?_) hmul
      rw [intervalIntegral.integral_const_mul]
      ring
  have hsum := tendsto_finsetSum S hterm_tendsto
  have hlim : (∑ k ∈ S, if k = 0 then c 0 else 0) = if (0 : Fin n → ℤ) ∈ S then c 0 else 0 := by
    simp
  rw [hlim] at hsum
  refine Filter.Tendsto.congr (fun T => ?_) hsum
  have hint_each : ∀ k ∈ S,
      IntervalIntegrable (fun t => c k * torusMode k (torusFlow ω θ₀ t))
        MeasureTheory.volume 0 T := by
    intro k _
    have hcont : Continuous (fun t : ℝ => c k * torusMode k (torusFlow ω θ₀ t)) := by
      have hfun : (fun t : ℝ => c k * torusMode k (torusFlow ω θ₀ t)) =
          fun t : ℝ => c k * (torusMode k θ₀ *
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ i : Fin n, (k i : ℝ) * ω i : ℝ) : ℂ) * (t : ℂ))) := by
        ext t; rw [torusMode_torusFlow]
      rw [hfun]
      fun_prop
    exact hcont.intervalIntegrable 0 T
  simp only [trigPoly]
  rw [intervalIntegral.integral_finsetSum hint_each, Finset.mul_sum]

/-! ## 7. Canonical Action–Angle Coordinates for Integrable `n`-DOF Harmonic Oscillators -/

/-- The `n`-DOF decoupled harmonic oscillator Hamiltonian
`H(q, p) = ∑ i, (p_i² / 2 + ω_i² q_i² / 2)`. -/
noncomputable def harmonicOscH {n : ℕ} (ω : Fin n → ℝ) (x : Phase n) : ℝ :=
  ∑ i : Fin n, ((x (Sum.inr i)) ^ 2 / 2 + (ω i) ^ 2 * (x (Sum.inl i)) ^ 2 / 2)

/-- Individual mode energy `H_i(q, p) = p_i² / 2 + ω_i² q_i² / 2` (the `n` commuting first
integrals of the `n`-DOF harmonic oscillator). -/
noncomputable def harmonicModeH {n : ℕ} (ω : Fin n → ℝ) (i : Fin n) (x : Phase n) : ℝ :=
  (x (Sum.inr i)) ^ 2 / 2 + (ω i) ^ 2 * (x (Sum.inl i)) ^ 2 / 2

private lemma grad_harmonicModeH {n : ℕ} (ω : Fin n → ℝ) (i : Fin n) (x : Phase n) :
    grad (harmonicModeH ω i) x =
      fun k =>
        match k with
        | Sum.inl j => if j = i then (ω i) ^ 2 * x (Sum.inl i) else 0
        | Sum.inr j => if j = i then x (Sum.inr i) else 0 := by
  have hproj : ∀ c : Fin n ⊕ Fin n,
      HasFDerivAt (fun y : Phase n => y c) (ContinuousLinearMap.proj (R := ℝ) c) x :=
    fun c => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) c).hasFDerivAt
  have hp : HasFDerivAt (fun y : Phase n => (y (Sum.inr i)) ^ 2 / 2)
      ((x (Sum.inr i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inr i)) x := by
    have h1 := ((hproj (Sum.inr i)).pow 2).mul_const (2⁻¹ : ℝ)
    have hfun : (fun y : Phase n => (y (Sum.inr i)) ^ 2 * 2⁻¹) =
        fun y : Phase n => (y (Sum.inr i)) ^ 2 / 2 := by
      ext y; rw [div_eq_mul_inv]
    rw [hfun] at h1
    convert h1 using 1
    ext v; simp; ring
  have hq : HasFDerivAt (fun y : Phase n => (ω i) ^ 2 * (y (Sum.inl i)) ^ 2 / 2)
      (((ω i) ^ 2 * x (Sum.inl i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inl i)) x := by
    have h1 := (((hproj (Sum.inl i)).pow 2).const_mul ((ω i) ^ 2)).mul_const (2⁻¹ : ℝ)
    have hfun : (fun y : Phase n => (ω i) ^ 2 * (y (Sum.inl i)) ^ 2 * 2⁻¹) =
        fun y : Phase n => (ω i) ^ 2 * (y (Sum.inl i)) ^ 2 / 2 := by
      ext y; rw [div_eq_mul_inv]
    rw [hfun] at h1
    convert h1 using 1
    ext v; simp; ring
  have hsum : HasFDerivAt (harmonicModeH ω i)
      ((x (Sum.inr i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inr i) +
        ((ω i) ^ 2 * x (Sum.inl i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inl i)) x :=
    hp.add hq
  ext k
  rw [grad, hsum.fderiv]
  cases k with
  | inl j => simp [Pi.single_apply, eq_comm]
  | inr j => simp [Pi.single_apply, eq_comm]

/-- The `n` mode energies `H_1, …, H_n` of the `n`-DOF harmonic oscillator are pairwise in
involution: `{H_i, H_j} = 0` everywhere on `Phase n`. -/
theorem harmonicModeH_involution {n : ℕ} (ω : Fin n → ℝ) (i j : Fin n) (x : Phase n) :
    poissonBracket (harmonicModeH ω i) (harmonicModeH ω j) x = 0 := by
  rw [poissonBracket_eq_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [grad_harmonicModeH, grad_harmonicModeH]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki; subst hkj; simp; ring
  · subst hki; simp [hkj]
  · subst hkj; simp [hki]
  · simp [hki, hkj]

/-- Canonical action–angle map `(θ, I) ↦ (q, p)` for positive frequencies `ω`, where
`u (Sum.inl i) = θ_i` is the angle coordinate, `u (Sum.inr i) = I_i` is the action momentum,
and `q_i = √(2 I_i / ω_i) sin θ_i`, `p_i = √(2 I_i ω_i) cos θ_i`. -/
noncomputable def actionAngleMap {n : ℕ} (ω : Fin n → ℝ) (u : Phase n) : Phase n
  | Sum.inl i => Real.sqrt (2 * u (Sum.inr i) / ω i) * Real.sin (u (Sum.inl i))
  | Sum.inr i => Real.sqrt (2 * u (Sum.inr i) * ω i) * Real.cos (u (Sum.inl i))

/-- Explicit `2n × 2n` Jacobian matrix `DΦ(θ, I)` of `actionAngleMap ω`. -/
noncomputable def actionAngleJacobian {n : ℕ} (ω : Fin n → ℝ) (u : Phase n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Matrix.diagonal fun i => Real.sqrt (2 * u (Sum.inr i) / ω i) * Real.cos (u (Sum.inl i)))
    (Matrix.diagonal fun i =>
      (1 / Real.sqrt (2 * u (Sum.inr i) * ω i)) * Real.sin (u (Sum.inl i)))
    (Matrix.diagonal fun i => -Real.sqrt (2 * u (Sum.inr i) * ω i) * Real.sin (u (Sum.inl i)))
    (Matrix.diagonal fun i => Real.sqrt (ω i / (2 * u (Sum.inr i))) * Real.cos (u (Sum.inl i)))

/-- Fréchet differentiability of `actionAngleMap ω` with exact Jacobian matrix
`actionAngleJacobian ω u` whenever `ω_i > 0` and `I_i > 0`. -/
theorem actionAngleMap_hasFDerivAt {n : ℕ} {ω : Fin n → ℝ} {u : Phase n}
    (hω : ∀ i, 0 < ω i) (hI : ∀ i, 0 < u (Sum.inr i)) :
    HasFDerivAt (actionAngleMap ω)
      (Matrix.toLin' (actionAngleJacobian ω u)).toContinuousLinearMap u := by
  let L : Phase n →L[ℝ] Phase n :=
    (Matrix.toLin' (actionAngleJacobian ω u)).toContinuousLinearMap
  have hL_eq : L = ContinuousLinearMap.pi fun k =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) k).comp L := by
    ext v k; rfl
  rw [show (Matrix.toLin' (actionAngleJacobian ω u)).toContinuousLinearMap = L from rfl,
    hL_eq, hasFDerivAt_pi]
  intro k
  have hproj : ∀ c : Fin n ⊕ Fin n,
      HasFDerivAt (fun y : Phase n => y c)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) c) u :=
    fun c => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) c).hasFDerivAt
  cases k with
  | inl i =>
    have hωi : 0 < ω i := hω i
    have hIi : 0 < u (Sum.inr i) := hI i
    have harg_pos : 0 < 2 * u (Sum.inr i) / ω i := by positivity
    have hsqrt : HasFDerivAt (fun y : Phase n => Real.sqrt (2 * y (Sum.inr i) / ω i))
        ((1 / Real.sqrt (2 * u (Sum.inr i) * ω i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inr i)) u := by
      have hlin : HasFDerivAt (fun y : Phase n => 2 * y (Sum.inr i) / ω i)
          ((2 / ω i) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inr i)) u := by
        have h1 := ((hproj (Sum.inr i)).const_mul 2).mul_const ((ω i)⁻¹)
        have hfun : (fun y : Phase n => 2 * y (Sum.inr i) * (ω i)⁻¹) =
            fun y : Phase n => 2 * y (Sum.inr i) / ω i := by
          ext y; rw [div_eq_mul_inv]
        rw [hfun] at h1
        convert h1 using 1
        ext v; simp; ring
      have hs := (Real.hasDerivAt_sqrt (ne_of_gt harg_pos)).comp_hasFDerivAt u hlin
      have hcoeff : 1 / (2 * Real.sqrt (2 * u (Sum.inr i) / ω i)) * (2 / ω i) =
          1 / Real.sqrt (2 * u (Sum.inr i) * ω i) := by
        have hsq : Real.sqrt (2 * u (Sum.inr i) / ω i) * ω i =
            Real.sqrt (2 * u (Sum.inr i) * ω i) := by
          have hsq2 : (Real.sqrt (2 * u (Sum.inr i) / ω i) * ω i) ^ 2 =
              (Real.sqrt (2 * u (Sum.inr i) * ω i)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (le_of_lt harg_pos), Real.sq_sqrt (by positivity)]
            field_simp [ne_of_gt hωi]
          exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq2
        have hsq_ne : Real.sqrt (2 * u (Sum.inr i) / ω i) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr harg_pos)
        rw [← hsq]
        field_simp [hsq_ne, ne_of_gt hωi]
      have hfun_eq : (Real.sqrt ∘ fun y : Phase n => 2 * y (Sum.inr i) / ω i) =
          fun y : Phase n => Real.sqrt (2 * y (Sum.inr i) / ω i) := rfl
      rw [hfun_eq, smul_smul, hcoeff] at hs
      exact hs
    have hsin : HasFDerivAt (fun y : Phase n => Real.sin (y (Sum.inl i)))
        (Real.cos (u (Sum.inl i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inl i)) u := by
      have hs := (Real.hasDerivAt_sin (u (Sum.inl i))).comp_hasFDerivAt u (hproj (Sum.inl i))
      exact hs
    have hmul := hsqrt.fun_mul hsin
    have hderiv_eq :
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inl i)).comp L) =
          Real.sqrt (2 * u (Sum.inr i) / ω i) •
              (Real.cos (u (Sum.inl i)) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inl i)) +
            Real.sin (u (Sum.inl i)) •
              ((1 / Real.sqrt (2 * u (Sum.inr i) * ω i)) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inr i)) := by
      ext v
      simp only [L, LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        Matrix.toLin'_apply, actionAngleJacobian, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    rw [hderiv_eq]
    exact hmul
  | inr i =>
    have hωi : 0 < ω i := hω i
    have hIi : 0 < u (Sum.inr i) := hI i
    have harg_pos : 0 < 2 * u (Sum.inr i) * ω i := by positivity
    have hsqrt : HasFDerivAt (fun y : Phase n => Real.sqrt (2 * y (Sum.inr i) * ω i))
        (Real.sqrt (ω i / (2 * u (Sum.inr i))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inr i)) u := by
      have hlin : HasFDerivAt (fun y : Phase n => 2 * y (Sum.inr i) * ω i)
          ((2 * ω i) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inr i)) u := by
        have h1 := ((hproj (Sum.inr i)).const_mul 2).mul_const (ω i)
        convert h1 using 1
        ext v; simp; ring
      have hs := (Real.hasDerivAt_sqrt (ne_of_gt harg_pos)).comp_hasFDerivAt u hlin
      have hcoeff : 1 / (2 * Real.sqrt (2 * u (Sum.inr i) * ω i)) * (2 * ω i) =
          Real.sqrt (ω i / (2 * u (Sum.inr i))) := by
        have hsq : ω i / Real.sqrt (2 * u (Sum.inr i) * ω i) =
            Real.sqrt (ω i / (2 * u (Sum.inr i))) := by
          have hsq2 : (ω i / Real.sqrt (2 * u (Sum.inr i) * ω i)) ^ 2 =
              (Real.sqrt (ω i / (2 * u (Sum.inr i)))) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (le_of_lt harg_pos), Real.sq_sqrt (by positivity)]
            field_simp [ne_of_gt hωi, ne_of_gt hIi]
          exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq2
        have hsq_ne : Real.sqrt (2 * u (Sum.inr i) * ω i) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr harg_pos)
        rw [← hsq]
        field_simp [hsq_ne]
      have hfun_eq : (Real.sqrt ∘ fun y : Phase n => 2 * y (Sum.inr i) * ω i) =
          fun y : Phase n => Real.sqrt (2 * y (Sum.inr i) * ω i) := rfl
      rw [hfun_eq, smul_smul, hcoeff] at hs
      exact hs
    have hcos : HasFDerivAt (fun y : Phase n => Real.cos (y (Sum.inl i)))
        ((-Real.sin (u (Sum.inl i))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inl i)) u := by
      have hs := (Real.hasDerivAt_cos (u (Sum.inl i))).comp_hasFDerivAt u (hproj (Sum.inl i))
      exact hs
    have hmul := hsqrt.fun_mul hcos
    have hderiv_eq :
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inr i)).comp L) =
          Real.sqrt (2 * u (Sum.inr i) * ω i) •
              ((-Real.sin (u (Sum.inl i))) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inl i)) +
            Real.cos (u (Sum.inl i)) •
              (Real.sqrt (ω i / (2 * u (Sum.inr i))) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inr i)) := by
      ext v
      simp only [L, LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        Matrix.toLin'_apply, actionAngleJacobian, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    rw [hderiv_eq]
    exact hmul

/-- **Canonical Symplecticity of Action–Angle Coordinates:**
For `ω_i > 0` and `I_i > 0`, the Jacobian matrix `DΦ(θ, I)` of the action–angle map is
strictly symplectic (`Mᵀ J M = J`). -/
theorem actionAngle_isSymplecticMatrix {n : ℕ} {ω : Fin n → ℝ} {u : Phase n}
    (hω : ∀ i, 0 < ω i) (hI : ∀ i, 0 < u (Sum.inr i)) :
    IsSymplecticMatrix (actionAngleJacobian ω u) := by
  unfold IsSymplecticMatrix actionAngleJacobian sympJ
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.diagonal_transpose, Matrix.mul_zero, zero_add, add_zero,
    Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.diagonal_mul_diagonal]
  congr 1
  · ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs <;> ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      have hωi : 0 < ω i := hω i
      have hIi : 0 < u (Sum.inr i) := hI i
      have h1 : Real.sqrt (2 * u (Sum.inr i) / ω i) * Real.sqrt (ω i / (2 * u (Sum.inr i))) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have hprod : (2 * u (Sum.inr i) / ω i) * (ω i / (2 * u (Sum.inr i))) = 1 := by
          field_simp [ne_of_gt hωi, ne_of_gt hIi]
        rw [hprod, Real.sqrt_one]
      have h2 : Real.sqrt (2 * u (Sum.inr i) * ω i) * (1 / Real.sqrt (2 * u (Sum.inr i) * ω i)) = 1 := by
        have hne : Real.sqrt (2 * u (Sum.inr i) * ω i) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        field_simp [hne]
      calc
        -(-Real.sqrt (2 * u (Sum.inr i) * ω i) * Real.sin (u (Sum.inl i)) *
            (1 / Real.sqrt (2 * u (Sum.inr i) * ω i) * Real.sin (u (Sum.inl i)))) +
          Real.sqrt (2 * u (Sum.inr i) / ω i) * Real.cos (u (Sum.inl i)) *
            (Real.sqrt (ω i / (2 * u (Sum.inr i))) * Real.cos (u (Sum.inl i)))
            = (Real.sqrt (2 * u (Sum.inr i) / ω i) * Real.sqrt (ω i / (2 * u (Sum.inr i)))) *
                (Real.cos (u (Sum.inl i))) ^ 2 +
              (Real.sqrt (2 * u (Sum.inr i) * ω i) * (1 / Real.sqrt (2 * u (Sum.inr i) * ω i))) *
                (Real.sin (u (Sum.inl i))) ^ 2 := by ring
        _ = (Real.cos (u (Sum.inl i))) ^ 2 + (Real.sin (u (Sum.inl i))) ^ 2 := by
            rw [h1, h2, one_mul, one_mul]
        _ = 1 := Real.cos_sq_add_sin_sq _
    · ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      have hωi : 0 < ω i := hω i
      have hIi : 0 < u (Sum.inr i) := hI i
      have h1 : Real.sqrt (2 * u (Sum.inr i) / ω i) * Real.sqrt (ω i / (2 * u (Sum.inr i))) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have hprod : (2 * u (Sum.inr i) / ω i) * (ω i / (2 * u (Sum.inr i))) = 1 := by
          field_simp [ne_of_gt hωi, ne_of_gt hIi]
        rw [hprod, Real.sqrt_one]
      have h2 : Real.sqrt (2 * u (Sum.inr i) * ω i) * (1 / Real.sqrt (2 * u (Sum.inr i) * ω i)) = 1 := by
        have hne : Real.sqrt (2 * u (Sum.inr i) * ω i) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        field_simp [hne]
      calc
        -(Real.sqrt (ω i / (2 * u (Sum.inr i))) * Real.cos (u (Sum.inl i)) *
            (Real.sqrt (2 * u (Sum.inr i) / ω i) * Real.cos (u (Sum.inl i)))) +
          1 / Real.sqrt (2 * u (Sum.inr i) * ω i) * Real.sin (u (Sum.inl i)) *
            (-Real.sqrt (2 * u (Sum.inr i) * ω i) * Real.sin (u (Sum.inl i)))
            = -((Real.sqrt (2 * u (Sum.inr i) / ω i) * Real.sqrt (ω i / (2 * u (Sum.inr i)))) *
                  (Real.cos (u (Sum.inl i))) ^ 2 +
                (Real.sqrt (2 * u (Sum.inr i) * ω i) * (1 / Real.sqrt (2 * u (Sum.inr i) * ω i))) *
                  (Real.sin (u (Sum.inl i))) ^ 2) := by ring
        _ = -((Real.cos (u (Sum.inl i))) ^ 2 + (Real.sin (u (Sum.inl i))) ^ 2) := by
            rw [h1, h2, one_mul, one_mul]
        _ = -1 := by rw [Real.cos_sq_add_sin_sq]
    · ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs <;> ring

/-- Consequently, the action–angle Jacobian has unit determinant `det DΦ = 1`
(volume preservation `dp ∧ dq = dI ∧ dθ`). -/
theorem actionAngle_jacobian_det_eq_one {n : ℕ} {ω : Fin n → ℝ} {u : Phase n}
    (hω : ∀ i, 0 < ω i) (hI : ∀ i, 0 < u (Sum.inr i)) :
    (actionAngleJacobian ω u).det = 1 :=
  isSymplecticMatrix_det_eq_one (actionAngle_isSymplecticMatrix hω hI)

/-- **Hamiltonian Reduction in Action–Angle Coordinates:**
`H(Φ(θ, I)) = ∑ i, ω_i I_i` depends ONLY on the action variables `I` (cyclic angles `θ`). -/
theorem actionAngle_hamiltonian {n : ℕ} {ω : Fin n → ℝ} {u : Phase n}
    (hω : ∀ i, 0 < ω i) (hI : ∀ i, 0 ≤ u (Sum.inr i)) :
    harmonicOscH ω (actionAngleMap ω u) = ∑ i : Fin n, ω i * u (Sum.inr i) := by
  unfold harmonicOscH actionAngleMap
  refine Finset.sum_congr rfl fun i _ => ?_
  have hωi : 0 < ω i := hω i
  have hIi : 0 ≤ u (Sum.inr i) := hI i
  rw [mul_pow, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 2 * u (Sum.inr i) * ω i),
    Real.sq_sqrt (by positivity : 0 ≤ 2 * u (Sum.inr i) / ω i)]
  have htrig : (Real.cos (u (Sum.inl i))) ^ 2 + (Real.sin (u (Sum.inl i))) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hne : ω i ≠ 0 := ne_of_gt hωi
  calc
    2 * u (Sum.inr i) * ω i * (Real.cos (u (Sum.inl i))) ^ 2 / 2 +
      (ω i) ^ 2 * (2 * u (Sum.inr i) / ω i * (Real.sin (u (Sum.inl i))) ^ 2) / 2
        = ω i * u (Sum.inr i) *
            ((Real.cos (u (Sum.inl i))) ^ 2 + (Real.sin (u (Sum.inl i))) ^ 2) := by
          field_simp [hne]
    _ = ω i * u (Sum.inr i) := by rw [htrig, mul_one]

private lemma hasDerivAt_phase {n : ℕ} {f : ℝ → Phase n} {f' : Phase n} {t : ℝ}
    (h : ∀ k, HasDerivAt (fun s => f s k) (f' k) t) : HasDerivAt f f' t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt f
      (ContinuousLinearMap.pi fun k =>
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' k)) t :=
    hasFDerivAt_pi.mpr fun k => (h k).hasFDerivAt
  convert hpi using 1
  ext s
  simp

/-- The transformed Hamiltonian `H̃(θ, I) = ∑ i, ω_i I_i` in action–angle variables. -/
def actionAngleH {n : ℕ} (ω : Fin n → ℝ) (u : Phase n) : ℝ :=
  ∑ i : Fin n, ω i * u (Sum.inr i)

/-- **Canonical Action–Angle Flow Theorem (`I_i' = 0`, `θ_i' = ω_i`):**
1. In action–angle coordinates `(θ, I)`, the Hamiltonian vector field of `H̃(θ, I) = ∑ i, ω_i I_i`
   is constant: `θ_i' = ω_i`, `I_i' = 0`.
2. Every linear torus trajectory `u(t) = (θ₀ + t ω, I₀)` is an exact Hamiltonian trajectory of `H̃`.
3. Its image `z(t) = actionAngleMap ω (u t)` is an exact Hamiltonian trajectory of the original
   `n`-DOF harmonic oscillator `harmonicOscH ω` on `Phase n`! -/
theorem action_angle_canonical {n : ℕ} {ω : Fin n → ℝ} (hω : ∀ i, 0 < ω i)
    (θ₀ I₀ : Fin n → ℝ) (hI₀ : ∀ i, 0 < I₀ i) :
    let u : ℝ → Phase n := fun t => phaseOfQP (fun i => θ₀ i + ω i * t) I₀
    let z : ℝ → Phase n := fun t => actionAngleMap ω (u t)
    (∀ x i, hamVec (actionAngleH ω) x (Sum.inl i) = ω i ∧
            hamVec (actionAngleH ω) x (Sum.inr i) = 0) ∧
    IsHamTrajectory (actionAngleH ω) u ∧
    IsHamTrajectory (harmonicOscH ω) z := by
  intro u z
  have hgrad_Htilde : ∀ x : Phase n,
      grad (actionAngleH ω) x = fun k =>
        match k with
        | Sum.inl _ => 0
        | Sum.inr i => ω i := by
    intro x
    have hderiv : HasFDerivAt (actionAngleH ω)
        (∑ i : Fin n,
          ω i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inr i)) x := by
      unfold actionAngleH
      exact HasFDerivAt.fun_sum fun i _ =>
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inr i)).hasFDerivAt).const_mul (ω i)
    ext k
    rw [grad, hderiv.fderiv]
    cases k with
    | inl j => simp
    | inr j => simp [Pi.single_apply, eq_comm]
  have hham_Htilde : ∀ x i,
      hamVec (actionAngleH ω) x (Sum.inl i) = ω i ∧
      hamVec (actionAngleH ω) x (Sum.inr i) = 0 := by
    intro x i
    constructor
    · rw [hamVec, sympJ_mulVec_inl, hgrad_Htilde]
    · rw [hamVec, sympJ_mulVec_inr, hgrad_Htilde]; simp
  have hu_traj : IsHamTrajectory (actionAngleH ω) u := by
    intro t
    refine hasDerivAt_phase fun k => ?_
    cases k with
    | inl i =>
      rw [(hham_Htilde (u t) i).1]
      have h := (hasDerivAt_id t).const_mul (ω i)
      simpa [u, phaseOfQP] using h.const_add (θ₀ i)
    | inr i =>
      rw [(hham_Htilde (u t) i).2]
      exact hasDerivAt_const t (I₀ i)
  have hgrad_osc : ∀ x : Phase n,
      grad (harmonicOscH ω) x = fun k =>
        match k with
        | Sum.inl i => (ω i) ^ 2 * x (Sum.inl i)
        | Sum.inr i => x (Sum.inr i) := by
    intro x
    have hsum : harmonicOscH ω = fun y => ∑ i : Fin n, harmonicModeH ω i y := rfl
    have hdiff : ∀ i : Fin n, DifferentiableAt ℝ (harmonicModeH ω i) x := fun i => by
      unfold harmonicModeH
      fun_prop
    have hfderiv : fderiv ℝ (harmonicOscH ω) x =
        ∑ i : Fin n, fderiv ℝ (harmonicModeH ω i) x := by
      rw [hsum]
      exact (HasFDerivAt.fun_sum fun i _ => (hdiff i).hasFDerivAt).fderiv
    ext k
    rw [grad, hfderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have hterm : ∀ i : Fin n, (fderiv ℝ (harmonicModeH ω i) x) (Pi.single k 1) =
        grad (harmonicModeH ω i) x k := fun _ => rfl
    simp_rw [hterm, grad_harmonicModeH]
    cases k with
    | inl j => simp
    | inr j => simp
  have hz_traj : IsHamTrajectory (harmonicOscH ω) z := by
    intro t
    refine hasDerivAt_phase fun k => ?_
    cases k with
    | inl i =>
      have hωi : 0 < ω i := hω i
      have hIi : 0 < I₀ i := hI₀ i
      have hham_val : hamVec (harmonicOscH ω) (z t) (Sum.inl i) = z t (Sum.inr i) := by
        rw [hamVec, sympJ_mulVec_inl, hgrad_osc]
      rw [hham_val]
      have hθ : HasDerivAt (fun s => θ₀ i + ω i * s) (ω i) t := by
        simpa using ((hasDerivAt_id t).const_mul (ω i)).const_add (θ₀ i)
      have hsin := hθ.sin
      have hmul := hsin.const_mul (Real.sqrt (2 * I₀ i / ω i))
      have hcoeff : Real.sqrt (2 * I₀ i / ω i) * (Real.cos (θ₀ i + ω i * t) * ω i) =
          Real.sqrt (2 * I₀ i * ω i) * Real.cos (θ₀ i + ω i * t) := by
        have hsq : Real.sqrt (2 * I₀ i / ω i) * ω i = Real.sqrt (2 * I₀ i * ω i) := by
          have hsq2 : (Real.sqrt (2 * I₀ i / ω i) * ω i) ^ 2 =
              (Real.sqrt (2 * I₀ i * ω i)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            field_simp [ne_of_gt hωi]
          exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq2
        calc
          Real.sqrt (2 * I₀ i / ω i) * (Real.cos (θ₀ i + ω i * t) * ω i)
              = (Real.sqrt (2 * I₀ i / ω i) * ω i) * Real.cos (θ₀ i + ω i * t) := by ring
          _ = Real.sqrt (2 * I₀ i * ω i) * Real.cos (θ₀ i + ω i * t) := by rw [hsq]
      rw [hcoeff] at hmul
      exact hmul
    | inr i =>
      have hωi : 0 < ω i := hω i
      have hIi : 0 < I₀ i := hI₀ i
      have hham_val : hamVec (harmonicOscH ω) (z t) (Sum.inr i) =
          -((ω i) ^ 2 * z t (Sum.inl i)) := by
        rw [hamVec, sympJ_mulVec_inr, hgrad_osc]
      rw [hham_val]
      have hθ : HasDerivAt (fun s => θ₀ i + ω i * s) (ω i) t := by
        simpa using ((hasDerivAt_id t).const_mul (ω i)).const_add (θ₀ i)
      have hcos := hθ.cos
      have hmul := hcos.const_mul (Real.sqrt (2 * I₀ i * ω i))
      have hcoeff : Real.sqrt (2 * I₀ i * ω i) * (-Real.sin (θ₀ i + ω i * t) * ω i) =
          -((ω i) ^ 2 * (Real.sqrt (2 * I₀ i / ω i) * Real.sin (θ₀ i + ω i * t))) := by
        have hsq : Real.sqrt (2 * I₀ i * ω i) * ω i =
            (ω i) ^ 2 * Real.sqrt (2 * I₀ i / ω i) := by
          have hsq2 : (Real.sqrt (2 * I₀ i * ω i) * ω i) ^ 2 =
              ((ω i) ^ 2 * Real.sqrt (2 * I₀ i / ω i)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            field_simp [ne_of_gt hωi]
          exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq2
        calc
          Real.sqrt (2 * I₀ i * ω i) * (-Real.sin (θ₀ i + ω i * t) * ω i)
              = -((Real.sqrt (2 * I₀ i * ω i) * ω i) * Real.sin (θ₀ i + ω i * t)) := by ring
          _ = -((ω i) ^ 2 * (Real.sqrt (2 * I₀ i / ω i) * Real.sin (θ₀ i + ω i * t))) := by
              rw [hsq]; ring
      rw [hcoeff] at hmul
      exact hmul
  exact ⟨hham_Htilde, hu_traj, hz_traj⟩

end SovietLean.Arnold1963
