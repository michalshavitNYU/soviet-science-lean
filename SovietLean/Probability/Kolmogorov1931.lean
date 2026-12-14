module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Kolmogorov (1931), *Über die analytischen Methoden in der Wahrscheinlichkeitsrechnung*

Entry: `entries/probability/1931-kolmogorov-analytische-methoden/`.

A. N. Kolmogorov, *Über die analytischen Methoden in der Wahrscheinlichkeitsrechnung*,
Mathematische Annalen 104 (1931), 415–458.

## The paper

Kolmogorov lays the analytical foundation of continuous-time Markov processes ("stochastically
definite processes"). Starting from the Chapman–Kolmogorov integral/matrix equation for transition
probabilities $P(s, t)$ ($s \le t$), he derives two fundamental systems of differential equations
governing the evolution of $P(s, t)$:

- the **first (backward) system**, differentiating with respect to the earlier time $s$, and
- the **second (forward) system**, differentiating with respect to the later time $t$.

In the case of a finite set of states (Chapter II of the paper), the Chapman–Kolmogorov relation
becomes matrix multiplication $P(s, u) = P(s, t) P(t, u)$, and the backward and forward systems
become systems of linear ordinary differential equations driven by the infinitesimal transition
rate matrix (now called a $Q$-matrix or generator). For time-homogeneous processes, the unique
solution is the matrix exponential $P(t) = \exp(t Q)$. In the continuous-state case (Chapter IV),
the same method yields the backward and forward (Fokker–Planck) parabolic partial differential
equations.

## What this file proves

This file formalizes the finite-state continuous-time theory:

1. **Stochastic matrices and $Q$-matrices**: `IsStochastic` (nonnegative entries, row sums $1$)
   and `IsQMatrix` (nonnegative off-diagonal entries, row sums $0$, hence nonpositive diagonal
   entries `IsQMatrix.diag_nonpos`).
2. **Time-homogeneous Markov semigroup** `semigroup Q t := NormedSpace.exp (t • Q)`:
   - Initial condition `semigroup_zero`: $P(0) = I$.
   - Chapman–Kolmogorov equation `chapman_kolmogorov` and `chapman_kolmogorov_apply`:
     $P(s + t) = P(s) P(t)$.
   - Kolmogorov backward equation `kolmogorov_backward` and `kolmogorov_backward_apply`:
     $\frac{d}{dt} P(t) = Q P(t)$.
   - Kolmogorov forward equation `kolmogorov_forward` and `kolmogorov_forward_apply`:
     $\frac{d}{dt} P(t) = P(t) Q$.
   - Stochasticity characterization `semigroup_row_sum`, `semigroup_nonneg`,
     `semigroup_isStochastic`, `isQMatrix_of_isStochastic_hasDerivWithinAt`, and the full
     equivalence `semigroup_isStochastic_iff`:
     $Q$ is a $Q$-matrix iff $\exp(t Q)$ is stochastic for all $t \ge 0$.
   - Uniqueness `unique_of_kolmogorov_forward` and `unique_of_kolmogorov_backward`:
     any differentiable matrix curve with $P(0) = I$ solving the forward or backward ODE equals
     $\exp(t Q)$.
3. **Time-inhomogeneous finite-state Kolmogorov equations**:
   Given a family $P(s, t)$ satisfying $P(r, r) = I$, Chapman–Kolmogorov
   $P(a, c) = P(a, b) P(b, c)$ for $a \le b \le c$, and one-sided derivatives at the diagonal
   with rate matrix $A(t)$, we derive both the one-sided and full two-sided
   - **forward equation** (`inhomogeneous_forward_right`, `inhomogeneous_forward`,
     `inhomogeneous_forward_apply`): $\frac{\partial}{\partial t} P(s, t) = P(s, t) A(t)$, and
   - **backward equation** (`inhomogeneous_backward_left`, `inhomogeneous_backward`,
     `inhomogeneous_backward_apply`): $\frac{\partial}{\partial s} P(s, t) = -A(s) P(s, t)$.
4. **Stationary distributions**: `stationary_iff`, proving
   $\pi Q = 0 \iff \forall t \ge 0,\; \pi \exp(t Q) = \pi$.

## How the formal statements match the source

- The finite state space is an arbitrary finite type `n` with `[Fintype n]` (and `[DecidableEq n]`
  where the identity matrix or matrix exponential appears).
- All matrix derivatives (`HasDerivAt`, `HasDerivWithinAt`) are stated with respect to the
  canonical product topology on `Matrix n n ℝ` (no choice of matrix norm is needed in any theorem
  statement); `hasDerivAt_matrix_iff` and `hasDerivWithinAt_matrix_iff` confirm that matrix
  differentiability is equivalent to entrywise differentiability, and entrywise forms matching
  Kolmogorov's componentwise notation $P_{ik}(s, t)$ are also provided.
- Matrix exponential algebraic identities and differentiation of `t ↦ exp (t • Q)` build on
  Mathlib's `Mathlib.Analysis.Normed.Algebra.MatrixExponential` (Eric Wieser) and
  `Mathlib.Analysis.SpecialFunctions.Exponential` (Anatole Dedecker, Eric Wieser), using
  `Matrix.Norms.Operator` locally inside proofs.
- In the time-inhomogeneous case, Kolmogorov assumes the limits
  $\lim_{\Delta \downarrow 0} (P(t, t + \Delta) - I)/\Delta = A(t)$ and
  $\lim_{\Delta \downarrow 0} (P(t - \Delta, t) - I)/\Delta = A(t)$; in Lean these are precisely
  `HasDerivWithinAt (fun u ↦ P t u) (A t) (Set.Ici t) t` and
  `HasDerivWithinAt (fun u ↦ P u t) (-A t) (Set.Iic t) t`. No separate continuity assumption on
  $P(s, \cdot)$ or $P(\cdot, t)$ is needed: left/right continuity away from the diagonal is
  deduced via continuity of matrix inversion near the identity.
- The continuous-state diffusion PDE (Fokker–Planck / backward parabolic equation) is not
  formalized here.
-/

@[expose] public section

open Filter Topology Finset Matrix NormedSpace

namespace SovietLean.Kolmogorov1931

/-! ## Section 1: Stochastic matrices and Q-matrices -/

section Definitions

variable {n : Type*} [Fintype n]

/-- A square real matrix `P` is (row-)stochastic if all entries are nonnegative and every row
sums to `1`. -/
structure IsStochastic (P : Matrix n n ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  row_sum : ∀ i, ∑ j, P i j = 1

/-- A square real matrix `Q` is a $Q$-matrix (intensity or generator matrix) if all off-diagonal
entries are nonnegative and every row sums to `0`. -/
structure IsQMatrix (Q : Matrix n n ℝ) : Prop where
  off_diag_nonneg : ∀ i j, i ≠ j → 0 ≤ Q i j
  row_sum : ∀ i, ∑ j, Q i j = 0

namespace IsStochastic

/-- The identity matrix is stochastic. -/
theorem one [DecidableEq n] : IsStochastic (1 : Matrix n n ℝ) :=
  ⟨fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h],
   fun i ↦ by simp [Matrix.one_apply]⟩

/-- The product of two stochastic matrices is stochastic. -/
theorem mul {P R : Matrix n n ℝ} (hP : IsStochastic P) (hR : IsStochastic R) :
    IsStochastic (P * R) := by
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact sum_nonneg fun j _ ↦ mul_nonneg (hP.nonneg i j) (hR.nonneg j k)
  · simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ k, P i j * R j k
        = ∑ j, P i j * ∑ k, R j k := by simp_rw [← Finset.mul_sum]
      _ = ∑ j, P i j * 1 := by simp_rw [hR.row_sum]
      _ = 1 := by simp [hP.row_sum]

/-- Every entry of a stochastic matrix is at most `1`. -/
theorem le_one {P : Matrix n n ℝ} (hP : IsStochastic P) (i j : n) : P i j ≤ 1 := by
  calc P i j ≤ ∑ k, P i k :=
        Finset.single_le_sum (fun k _ ↦ hP.nonneg i k) (Finset.mem_univ j)
    _ = 1 := hP.row_sum i

end IsStochastic

namespace IsQMatrix

/-- Every diagonal entry of a $Q$-matrix is nonpositive:
`Q i i = - ∑_{j ≠ i} Q i j ≤ 0`. -/
theorem diag_nonpos {Q : Matrix n n ℝ} (hQ : IsQMatrix Q) (i : n) : Q i i ≤ 0 := by
  classical
  have hsum : Q i i + ∑ j ∈ Finset.univ.erase i, Q i j = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hQ.row_sum i
  have hoff : 0 ≤ ∑ j ∈ Finset.univ.erase i, Q i j :=
    Finset.sum_nonneg fun j hj ↦ hQ.off_diag_nonneg i j (Finset.ne_of_mem_erase hj).symm
  linarith

/-- Any $Q$-matrix can be shifted by a nonnegative multiple of the identity to obtain a matrix
with all entries nonnegative. -/
theorem exists_nonneg_shift [DecidableEq n] {Q : Matrix n n ℝ} (hQ : IsQMatrix Q) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i j, 0 ≤ (Q + c • (1 : Matrix n n ℝ)) i j := by
  refine ⟨∑ k, (-Q k k), Finset.sum_nonneg fun k _ ↦ neg_nonneg.2 (hQ.diag_nonpos k),
    fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hle : -Q i i ≤ ∑ k, (-Q k k) :=
      Finset.single_le_sum (fun k _ ↦ neg_nonneg.2 (hQ.diag_nonpos k)) (Finset.mem_univ i)
    linarith
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, add_zero]
    exact hQ.off_diag_nonneg i j hij

end IsQMatrix

end Definitions

/-! ## Section 2: Matrix differentiability and entrywise derivatives -/

section MatrixDeriv

variable {n : Type*}

/-- Identification of `Matrix n n ℝ` with `n → n → ℝ` as a continuous linear equivalence. -/
private def matrixCLE (n : Type*) : Matrix n n ℝ ≃L[ℝ] (n → n → ℝ) where
  toFun M i k := M i k
  invFun := Matrix.of
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun k ↦ continuous_id.matrix_elem i k
  continuous_invFun := continuous_matrix fun i k ↦ continuous_apply_apply i k

private lemma hasDerivAtFilter_matrix_iff {P : ℝ → Matrix n n ℝ} {P' : Matrix n n ℝ}
    {L : Filter (ℝ × ℝ)} :
    HasDerivAtFilter P P' L ↔ ∀ i k, HasDerivAtFilter (fun u ↦ P u i k) (P' i k) L := by
  have hcle : HasDerivAtFilter P P' L ↔
      HasDerivAtFilter (fun u i k ↦ P u i k) (fun i k ↦ P' i k) L := by
    simp only [HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS,
      ContinuousLinearMap.toSpanSingleton_apply]
    constructor
    · intro h
      have h1 := ((matrixCLE n).toContinuousLinearMap.isBigOTVS_comp
        (f := fun p : ℝ × ℝ ↦ P p.1 - P p.2 - (p.1 - p.2) • P')).trans_isLittleOTVS h
      exact h1
    · intro h
      have h1 := ((matrixCLE n).symm.toContinuousLinearMap.isBigOTVS_comp
        (f := fun p : ℝ × ℝ ↦ (fun i k ↦ P p.1 i k) - (fun i k ↦ P p.2 i k) -
          (p.1 - p.2) • (fun i k ↦ P' i k))).trans_isLittleOTVS h
      exact h1
  rw [hcle]
  simp only [HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  exact (Asymptotics.isLittleOTVS_pi (E := fun _ : n ↦ n → ℝ)).trans
    (forall_congr' fun i ↦ Asymptotics.isLittleOTVS_pi (E := fun _ : n ↦ ℝ))

/-- Matrix-valued `HasDerivAt` (in the canonical product topology) is equivalent to entrywise
`HasDerivAt`. -/
theorem hasDerivAt_matrix_iff {P : ℝ → Matrix n n ℝ} {P' : Matrix n n ℝ} {t : ℝ} :
    HasDerivAt P P' t ↔ ∀ i k, HasDerivAt (fun u ↦ P u i k) (P' i k) t :=
  hasDerivAtFilter_matrix_iff

/-- Matrix-valued `HasDerivWithinAt` (in the canonical product topology) is equivalent to
entrywise `HasDerivWithinAt`. -/
theorem hasDerivWithinAt_matrix_iff {P : ℝ → Matrix n n ℝ} {P' : Matrix n n ℝ} {s : Set ℝ}
    {t : ℝ} :
    HasDerivWithinAt P P' s t ↔ ∀ i k, HasDerivWithinAt (fun u ↦ P u i k) (P' i k) s t :=
  hasDerivAtFilter_matrix_iff

private lemma tendsto_matrix_iff {l : Filter ℝ} {f : ℝ → Matrix n n ℝ} {M : Matrix n n ℝ} :
    Tendsto f l (𝓝 M) ↔ ∀ i k, Tendsto (fun u ↦ f u i k) l (𝓝 (M i k)) := by
  have h1 : Tendsto f l (𝓝 M) ↔ Tendsto (fun u i k ↦ f u i k) l (𝓝 (fun i k ↦ M i k)) := by
    constructor
    · intro h
      exact ((matrixCLE n).continuous.tendsto M).comp h
    · intro h
      exact ((matrixCLE n).symm.continuous.tendsto (fun i k ↦ M i k)).comp h
  rw [h1]
  simp_rw [tendsto_pi_nhds]

end MatrixDeriv

/-! ## Section 3: Time-homogeneous Markov semigroup `P(t) = exp(t Q)` -/

section OperatorNormHelpers

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entry evaluation `(i, k)` as a continuous linear map under the $L^\infty$ operator norm. -/
private noncomputable def entryCLM (i k : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun A ↦ by
      rw [one_mul]
      have h1 : ‖A i k‖₊ ≤ ∑ j : n, ‖A i j‖₊ :=
        Finset.single_le_sum (f := fun j : n ↦ ‖A i j‖₊) (fun _ _ ↦ bot_le) (Finset.mem_univ k)
      have h2 : ∑ j : n, ‖A i j‖₊ ≤ ‖A‖₊ := by
        rw [Matrix.linfty_opNNNorm_def]
        exact Finset.le_sup (f := fun r : n ↦ ∑ j : n, ‖A r j‖₊) (Finset.mem_univ i)
      exact_mod_cast h1.trans h2)

set_option backward.isDefEq.respectTransparency false in
private lemma exp_smul_deriv_apply_right (Q : Matrix n n ℝ) (t : ℝ) (i k : n) :
    HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • Q) : Matrix n n ℝ) i k)
      (∑ j, (NormedSpace.exp (t • Q) : Matrix n n ℝ) i j * Q j k) t := by
  have h := (entryCLM i k).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const Q t)
  simpa [Function.comp_def, entryCLM, Matrix.mul_apply] using h

set_option backward.isDefEq.respectTransparency false in
private lemma exp_smul_deriv_apply_left (Q : Matrix n n ℝ) (t : ℝ) (i k : n) :
    HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • Q) : Matrix n n ℝ) i k)
      (∑ j, Q i j * (NormedSpace.exp (t • Q) : Matrix n n ℝ) j k) t := by
  have h := (entryCLM i k).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' Q t)
  simpa [Function.comp_def, entryCLM, Matrix.mul_apply] using h

private lemma pow_nonneg_of_nonneg {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ∀ k : ℕ, ∀ i j, 0 ≤ (M ^ k) i j
  | 0, i, j => by
      by_cases h : i = j <;> simp [h]
  | k + 1, i, j => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg_of_nonneg hM k i r) (hM r j)

set_option backward.isDefEq.respectTransparency false in
private lemma exp_nonneg_of_nonneg {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) (i j : n) :
    0 ≤ (NormedSpace.exp M : Matrix n n ℝ) i j := by
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • M ^ k) (NormedSpace.exp M) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' M).hasSum
  have hentry : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (M ^ k) i j)
      ((NormedSpace.exp M : Matrix n n ℝ) i j) := by
    simpa [entryCLM, Matrix.smul_apply, smul_eq_mul] using (entryCLM i j).hasSum hsum
  exact hentry.nonneg fun k ↦
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (pow_nonneg_of_nonneg hM k i j)

set_option backward.isDefEq.respectTransparency false in
private lemma exp_smul_one (a : ℝ) :
    NormedSpace.exp (a • (1 : Matrix n n ℝ)) = Real.exp a • (1 : Matrix n n ℝ) := by
  have hcont : Continuous (algebraMap ℝ (Matrix n n ℝ)) := by
    have : (algebraMap ℝ (Matrix n n ℝ) : ℝ → Matrix n n ℝ) = fun r ↦ r • (1 : Matrix n n ℝ) := by
      ext r i j; simp [Algebra.algebraMap_eq_smul_one]
    rw [this]
    exact continuous_id.smul continuous_const
  have hmap := NormedSpace.map_exp (algebraMap ℝ (Matrix n n ℝ)) hcont a
  simpa [Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ] using hmap.symm

end OperatorNormHelpers

section Homogeneous

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The time-homogeneous transition semigroup generated by a matrix `Q`:
`P(t) = exp(t Q)`. -/
noncomputable def semigroup (Q : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  NormedSpace.exp (t • Q)

/-- **Initial condition**: `P(0) = I`. -/
theorem semigroup_zero (Q : Matrix n n ℝ) : semigroup Q 0 = 1 := by
  simp [semigroup]

/-- **Chapman–Kolmogorov equation** (matrix form): `P(s + t) = P(s) P(t)`. -/
theorem chapman_kolmogorov (Q : Matrix n n ℝ) (s t : ℝ) :
    semigroup Q (s + t) = semigroup Q s * semigroup Q t := by
  unfold semigroup
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • Q) (t • Q)
    (((Commute.refl Q).smul_left s).smul_right t)

/-- **Chapman–Kolmogorov equation** (entrywise form):
`P_{ik}(s + t) = ∑_j P_{ij}(s) P_{jk}(t)`. -/
theorem chapman_kolmogorov_apply (Q : Matrix n n ℝ) (s t : ℝ) (i k : n) :
    semigroup Q (s + t) i k = ∑ j, semigroup Q s i j * semigroup Q t j k := by
  rw [chapman_kolmogorov, Matrix.mul_apply]

/-- **Kolmogorov forward equation** (entrywise form):
`d/dt P_{ik}(t) = ∑_j P_{ij}(t) Q_{jk}`. -/
theorem kolmogorov_forward_apply (Q : Matrix n n ℝ) (t : ℝ) (i k : n) :
    HasDerivAt (fun u ↦ semigroup Q u i k) (∑ j, semigroup Q t i j * Q j k) t :=
  exp_smul_deriv_apply_right Q t i k

/-- **Kolmogorov backward equation** (entrywise form):
`d/dt P_{ik}(t) = ∑_j Q_{ij} P_{jk}(t)`. -/
theorem kolmogorov_backward_apply (Q : Matrix n n ℝ) (t : ℝ) (i k : n) :
    HasDerivAt (fun u ↦ semigroup Q u i k) (∑ j, Q i j * semigroup Q t j k) t :=
  exp_smul_deriv_apply_left Q t i k

/-- **Kolmogorov forward equation** (matrix form): `d/dt P(t) = P(t) Q`. -/
theorem kolmogorov_forward (Q : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (semigroup Q) (semigroup Q t * Q) t := by
  rw [hasDerivAt_matrix_iff]
  intro i k
  simpa [Matrix.mul_apply] using kolmogorov_forward_apply Q t i k

/-- **Kolmogorov backward equation** (matrix form): `d/dt P(t) = Q P(t)`. -/
theorem kolmogorov_backward (Q : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (semigroup Q) (Q * semigroup Q t) t := by
  rw [hasDerivAt_matrix_iff]
  intro i k
  simpa [Matrix.mul_apply] using kolmogorov_backward_apply Q t i k

/-! ## Section 4: Stochasticity of `exp(t Q)` and characterization of Q-matrices -/

/-- If `Q` has row sums `0`, then every row of `exp(t Q)` sums to `1` for all `t ∈ ℝ`. -/
theorem semigroup_row_sum {Q : Matrix n n ℝ} (hQ : IsQMatrix Q) (t : ℝ) (i : n) :
    ∑ j, semigroup Q t i j = 1 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun r ↦ ∑ j, semigroup Q r i j) 0 u := by
    intro u
    have h := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      kolmogorov_forward_apply Q u i j
    have hzero : (∑ j, ∑ k, semigroup Q u i k * Q k j) = 0 := by
      rw [Finset.sum_comm]
      calc ∑ k, ∑ j, semigroup Q u i k * Q k j
          = ∑ k, semigroup Q u i k * ∑ j, Q k j := by simp_rw [← Finset.mul_sum]
        _ = ∑ k, semigroup Q u i k * 0 := by simp_rw [hQ.row_sum]
        _ = 0 := by simp
    rwa [hzero] at h
  have hconst : (fun r ↦ ∑ j, semigroup Q r i j) t = (fun r ↦ ∑ j, semigroup Q r i j) 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) t 0
  simpa [semigroup_zero, Matrix.one_apply] using hconst

/-- If `Q` is a $Q$-matrix, then `exp(t Q)` has nonnegative entries for all `t ≥ 0`. -/
theorem semigroup_nonneg {Q : Matrix n n ℝ} (hQ : IsQMatrix Q) {t : ℝ} (ht : 0 ≤ t) (i j : n) :
    0 ≤ semigroup Q t i j := by
  obtain ⟨c, _, hM⟩ := hQ.exists_nonneg_shift
  set M : Matrix n n ℝ := Q + c • (1 : Matrix n n ℝ)
  have hdecomp : t • Q = t • M + (-(t * c)) • (1 : Matrix n n ℝ) := by
    simp only [M, smul_add, smul_smul, neg_smul, add_neg_cancel_right]
  have hcomm : Commute (t • M) ((-(t * c)) • (1 : Matrix n n ℝ)) :=
    (Commute.one_right (t • M)).smul_right (-(t * c))
  have hexp : semigroup Q t = Real.exp (-(t * c)) • NormedSpace.exp (t • M) := by
    unfold semigroup
    rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one, mul_smul_comm, mul_one]
  rw [hexp, Matrix.smul_apply, smul_eq_mul]
  refine mul_nonneg (Real.exp_nonneg _) (exp_nonneg_of_nonneg (fun a b ↦ ?_) i j)
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg ht (hM a b)

/-- If `Q` is a $Q$-matrix, then `exp(t Q)` is a stochastic matrix for every `t ≥ 0`. -/
theorem semigroup_isStochastic {Q : Matrix n n ℝ} (hQ : IsQMatrix Q) {t : ℝ} (ht : 0 ≤ t) :
    IsStochastic (semigroup Q t) :=
  ⟨semigroup_nonneg hQ ht, semigroup_row_sum hQ t⟩

/-- Conversely, if a family `P(t)` of stochastic matrices (`t ≥ 0`) has `P(0) = I` and right
derivative `Q` at `t = 0`, then `Q` is a $Q$-matrix. -/
theorem isQMatrix_of_isStochastic_hasDerivWithinAt {P : ℝ → Matrix n n ℝ} {Q : Matrix n n ℝ}
    (h0 : P 0 = 1) (hS : ∀ t, 0 ≤ t → IsStochastic (P t))
    (hD : HasDerivWithinAt P Q (Set.Ici 0) 0) : IsQMatrix Q := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hentry : HasDerivWithinAt (fun t ↦ P t i j) (Q i j) (Set.Ici 0) 0 :=
      hasDerivWithinAt_matrix_iff.1 hD i j
    have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hentry
    have hnonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope (fun u ↦ P u i j) 0 t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [slope_def_field, h0, Matrix.one_apply_ne hij, sub_zero, sub_zero]
      exact div_nonneg ((hS t ht.le).nonneg i j) ht.le
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Ici (0 : ℝ) \ {0}] (0 : ℝ) := by
      refine nhdsWithin_mono 0 fun t ht ↦ ?_
      exact ⟨le_of_lt ht, ne_of_gt ht⟩
    exact ge_of_tendsto (hslope.mono_left hsub) hnonneg
  · have hsum : HasDerivWithinAt (fun t ↦ ∑ j, P t i j) (∑ j, Q i j) (Set.Ici 0) 0 :=
      HasDerivWithinAt.fun_sum fun j _ ↦ hasDerivWithinAt_matrix_iff.1 hD i j
    have hconst : HasDerivWithinAt (fun t ↦ ∑ j, P t i j) 0 (Set.Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (1 : ℝ)).congr (fun t ht ↦ ?_) ?_
      · exact (hS t ht).row_sum i
      · exact (hS 0 le_rfl).row_sum i
    rw [← hsum.derivWithin (uniqueDiffWithinAt_Ici 0),
      hconst.derivWithin (uniqueDiffWithinAt_Ici 0)]

/-- **Characterization of $Q$-matrices**: `Q` is a $Q$-matrix if and only if `exp(t Q)` is a
stochastic matrix for every `t ≥ 0`. -/
theorem semigroup_isStochastic_iff (Q : Matrix n n ℝ) :
    IsQMatrix Q ↔ ∀ t : ℝ, 0 ≤ t → IsStochastic (semigroup Q t) := by
  refine ⟨fun hQ _ ht ↦ semigroup_isStochastic hQ ht, fun hS ↦ ?_⟩
  refine isQMatrix_of_isStochastic_hasDerivWithinAt (semigroup_zero Q) hS ?_
  rw [hasDerivWithinAt_matrix_iff]
  intro i k
  have h := (kolmogorov_forward_apply Q 0 i k).hasDerivWithinAt (s := Set.Ici 0)
  have hval : (∑ j, semigroup Q 0 i j * Q j k) = Q i k := by
    rw [semigroup_zero, ← Matrix.mul_apply, Matrix.one_mul]
  rwa [hval] at h

/-! ## Section 5: Uniqueness of solutions to the forward and backward equations -/

/-- **Uniqueness for the Kolmogorov forward equation**: any differentiable matrix curve `P` with
`P(0) = I` and `P'(t) = P(t) Q` for all `t` equals `exp(t Q)`. -/
theorem unique_of_kolmogorov_forward {Q : Matrix n n ℝ} {P : ℝ → Matrix n n ℝ}
    (h0 : P 0 = 1) (hfwd : ∀ t, HasDerivAt P (P t * Q) t) (t : ℝ) :
    P t = semigroup Q t := by
  have hneg : ∀ u i k,
      HasDerivAt (fun r ↦ semigroup Q (-r) i k) (-(Q * semigroup Q (-u)) i k) u := by
    intro u i k
    have h1 := HasDerivAt.comp u (kolmogorov_backward_apply Q (-u) i k) (hasDerivAt_neg u)
    simpa [Function.comp_def, Matrix.mul_apply, mul_neg] using h1
  have hprod : ∀ u i k, HasDerivAt (fun r ↦ (P r * semigroup Q (-r)) i k) 0 u := by
    intro u i k
    have hP := hasDerivAt_matrix_iff.1 (hfwd u)
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hP i j).fun_mul (hneg u j k)
    have hzero : (∑ j, ((P u * Q) i j * semigroup Q (-u) j k +
        P u i j * (-(Q * semigroup Q (-u)) j k))) = 0 := by
      simp only [mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Matrix.mul_apply,
        Matrix.mul_assoc, add_neg_cancel]
    rw [hzero] at hsum
    simpa only [Matrix.mul_apply] using hsum
  have hconst : P t * semigroup Q (-t) = P 0 * semigroup Q (-0) := by
    ext i k
    exact is_const_of_deriv_eq_zero (fun u ↦ (hprod u i k).differentiableAt)
      (fun u ↦ (hprod u i k).deriv) t 0
  rw [h0, neg_zero, semigroup_zero, mul_one] at hconst
  calc P t = P t * 1 := (mul_one _).symm
    _ = P t * semigroup Q (-t + t) := by rw [neg_add_cancel, semigroup_zero]
    _ = P t * (semigroup Q (-t) * semigroup Q t) := by rw [chapman_kolmogorov]
    _ = (P t * semigroup Q (-t)) * semigroup Q t := by rw [Matrix.mul_assoc]
    _ = semigroup Q t := by rw [hconst, one_mul]

/-- **Uniqueness for the Kolmogorov backward equation**: any differentiable matrix curve `P` with
`P(0) = I` and `P'(t) = Q P(t)` for all `t` equals `exp(t Q)`. -/
theorem unique_of_kolmogorov_backward {Q : Matrix n n ℝ} {P : ℝ → Matrix n n ℝ}
    (h0 : P 0 = 1) (hbwd : ∀ t, HasDerivAt P (Q * P t) t) (t : ℝ) :
    P t = semigroup Q t := by
  have hneg : ∀ u i k,
      HasDerivAt (fun r ↦ semigroup Q (-r) i k) (-(semigroup Q (-u) * Q) i k) u := by
    intro u i k
    have h1 := HasDerivAt.comp u (kolmogorov_forward_apply Q (-u) i k) (hasDerivAt_neg u)
    simpa [Function.comp_def, Matrix.mul_apply, mul_neg] using h1
  have hprod : ∀ u i k, HasDerivAt (fun r ↦ (semigroup Q (-r) * P r) i k) 0 u := by
    intro u i k
    have hP := hasDerivAt_matrix_iff.1 (hbwd u)
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hneg u i j).fun_mul (hP j k)
    have hzero : (∑ j, ((-(semigroup Q (-u) * Q) i j) * P u j k +
        semigroup Q (-u) i j * (Q * P u) j k)) = 0 := by
      simp only [neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Matrix.mul_apply,
        Matrix.mul_assoc, neg_add_cancel]
    rw [hzero] at hsum
    simpa only [Matrix.mul_apply] using hsum
  have hconst : semigroup Q (-t) * P t = semigroup Q (-0) * P 0 := by
    ext i k
    exact is_const_of_deriv_eq_zero (fun u ↦ (hprod u i k).differentiableAt)
      (fun u ↦ (hprod u i k).deriv) t 0
  rw [h0, neg_zero, semigroup_zero, mul_one] at hconst
  calc P t = 1 * P t := (one_mul _).symm
    _ = semigroup Q (t + -t) * P t := by rw [add_neg_cancel, semigroup_zero]
    _ = (semigroup Q t * semigroup Q (-t)) * P t := by rw [chapman_kolmogorov]
    _ = semigroup Q t * (semigroup Q (-t) * P t) := by rw [Matrix.mul_assoc]
    _ = semigroup Q t := by rw [hconst, mul_one]

end Homogeneous

/-! ## Section 6: Time-inhomogeneous finite-state Kolmogorov equations -/

section Inhomogeneous

variable {n : Type*} [Fintype n]

/-- **Time-inhomogeneous forward equation (right derivative)** for `s ≤ t`:
from Chapman–Kolmogorov `P(s, u) = P(s, t) P(t, u)` (`s ≤ t ≤ u`) and the right derivative
`A(t)` of `u ↦ P(t, u)` at `t`, the right derivative of `u ↦ P(s, u)` at `t` is `P(s, t) A(t)`. -/
theorem inhomogeneous_forward_right {P : ℝ → ℝ → Matrix n n ℝ} {A : ℝ → Matrix n n ℝ}
    {s t : ℝ} (hst : s ≤ t)
    (hck : ∀ a b c, a ≤ b → b ≤ c → P a c = P a b * P b c)
    (hright : HasDerivWithinAt (fun u ↦ P t u) (A t) (Set.Ici t) t) :
    HasDerivWithinAt (fun u ↦ P s u) (P s t * A t) (Set.Ici t) t := by
  rw [hasDerivWithinAt_matrix_iff] at hright ⊢
  intro i k
  have h1 : HasDerivWithinAt (fun u ↦ (P s t * P t u) i k) ((P s t * A t) i k) (Set.Ici t) t := by
    simp_rw [Matrix.mul_apply]
    exact HasDerivWithinAt.fun_sum fun j _ ↦ (hright j k).const_mul (P s t i j)
  exact h1.congr
    (fun u hu ↦ congr_fun (congr_fun (hck s t u hst hu) i) k)
    (congr_fun (congr_fun (hck s t t hst le_rfl) i) k)

/-- **Time-inhomogeneous backward equation (left derivative)** for `s ≤ t`:
from Chapman–Kolmogorov `P(u, t) = P(u, s) P(s, t)` (`u ≤ s ≤ t`) and the left derivative
`-A(s)` of `u ↦ P(u, s)` at `s`, the left derivative of `u ↦ P(u, t)` at `s` is `-A(s) P(s, t)`. -/
theorem inhomogeneous_backward_left {P : ℝ → ℝ → Matrix n n ℝ} {A : ℝ → Matrix n n ℝ}
    {s t : ℝ} (hst : s ≤ t)
    (hck : ∀ a b c, a ≤ b → b ≤ c → P a c = P a b * P b c)
    (hleft : HasDerivWithinAt (fun u ↦ P u s) (-A s) (Set.Iic s) s) :
    HasDerivWithinAt (fun u ↦ P u t) (-A s * P s t) (Set.Iic s) s := by
  rw [hasDerivWithinAt_matrix_iff] at hleft ⊢
  intro i k
  have h1 : HasDerivWithinAt (fun u ↦ (P u s * P s t) i k) ((-A s * P s t) i k) (Set.Iic s) s := by
    simp_rw [Matrix.mul_apply]
    exact HasDerivWithinAt.fun_sum fun j _ ↦ (hleft i j).mul_const (P s t j k)
  exact h1.congr
    (fun u hu ↦ congr_fun (congr_fun (hck u s t hu hst) i) k)
    (congr_fun (congr_fun (hck s s t le_rfl hst) i) k)

private lemma matrix_inv_tendsto_one [DecidableEq n] {l : Filter ℝ} {f : ℝ → Matrix n n ℝ}
    (hf : Tendsto f l (𝓝 (1 : Matrix n n ℝ))) :
    (∀ᶠ u in l, IsUnit (f u).det) ∧ Tendsto (fun u ↦ (f u)⁻¹) l (𝓝 (1 : Matrix n n ℝ)) := by
  have hdet : Tendsto (fun u ↦ (f u).det) l (𝓝 (1 : ℝ)) := by
    have hcont : Continuous (Matrix.det : Matrix n n ℝ → ℝ) := continuous_id.matrix_det
    have h1 : Tendsto (Matrix.det ∘ f) l (𝓝 (Matrix.det (1 : Matrix n n ℝ))) :=
      (hcont.tendsto 1).comp hf
    simpa [Function.comp_def, Matrix.det_one] using h1
  have hunit : ∀ᶠ u in l, IsUnit (f u).det :=
    (hdet.eventually (isOpen_ne.mem_nhds one_ne_zero)).mono fun _ hu ↦ isUnit_iff_ne_zero.2 hu
  have hinv_cont : ContinuousAt (Inv.inv : Matrix n n ℝ → Matrix n n ℝ) 1 := by
    apply continuousAt_matrix_inv
    rw [Matrix.det_one]
    have hring : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
    rw [hring]
    exact continuousAt_inv₀ one_ne_zero
  have hinv : Tendsto (fun u ↦ (f u)⁻¹) l (𝓝 (1 : Matrix n n ℝ)) := by
    have h1 : Tendsto (Inv.inv ∘ f) l (𝓝 ((1 : Matrix n n ℝ)⁻¹)) :=
      hinv_cont.tendsto.comp hf
    simpa [Function.comp_def, inv_one] using h1
  exact ⟨hunit, hinv⟩

/-- **Time-inhomogeneous Kolmogorov forward equation** for `s < t`:
`∂/∂t P(s, t) = P(s, t) A(t)`.
Assumes `P(t, t) = I`, Chapman–Kolmogorov `P(a, c) = P(a, b) P(b, c)` for `a ≤ b ≤ c`, and both
one-sided derivatives at the diagonal `(t, t)` equal to `A(t)` (i.e. right derivative of
`u ↦ P(t, u)` is `A(t)` and left derivative of `u ↦ P(u, t)` is `-A(t)`). -/
theorem inhomogeneous_forward [DecidableEq n] {P : ℝ → ℝ → Matrix n n ℝ} {A : ℝ → Matrix n n ℝ}
    {s t : ℝ} (hst : s < t)
    (hdiag : P t t = 1)
    (hck : ∀ a b c, a ≤ b → b ≤ c → P a c = P a b * P b c)
    (hright : HasDerivWithinAt (fun u ↦ P t u) (A t) (Set.Ici t) t)
    (hleft : HasDerivWithinAt (fun u ↦ P u t) (-A t) (Set.Iic t) t) :
    HasDerivAt (fun u ↦ P s u) (P s t * A t) t := by
  have hR := hasDerivWithinAt_matrix_iff.1 (inhomogeneous_forward_right hst.le hck hright)
  have hleft_e := hasDerivWithinAt_matrix_iff.1 hleft
  have hcont_put : Tendsto (fun u ↦ P u t) (𝓝[Set.Iic t \ {t}] t) (𝓝 1) := by
    rw [tendsto_matrix_iff]
    intro i k
    have hc := (hleft_e i k).continuousWithinAt.tendsto
    rw [hdiag] at hc
    exact hc.mono_left (nhdsWithin_mono t Set.sdiff_subset)
  obtain ⟨hunit, hinv⟩ := matrix_inv_tendsto_one hcont_put
  have hmem : ∀ᶠ u in 𝓝[Set.Iic t \ {t}] t, s ≤ u ∧ u ≤ t := by
    have hgt : ∀ᶠ u in 𝓝[Set.Iic t \ {t}] t, s < u :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hst)
    filter_upwards [hgt, self_mem_nhdsWithin] with u hu1 hu2
    exact ⟨hu1.le, hu2.1⟩
  have hpsu_tendsto : Tendsto (fun u ↦ P s u) (𝓝[Set.Iic t \ {t}] t) (𝓝 (P s t)) := by
    have hprod : Tendsto (fun u ↦ P s t * (P u t)⁻¹) (𝓝[Set.Iic t \ {t}] t) (𝓝 (P s t * 1)) :=
      tendsto_const_nhds.mul hinv
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hmem, hunit] with u ⟨hsu, hut⟩ hdet
    rw [hck s u t hsu hut, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one]
  rw [hasDerivAt_matrix_iff]
  intro i k
  have hL : HasDerivWithinAt (fun u ↦ P s u i k) ((P s t * A t) i k) (Set.Iic t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hlim : Tendsto
        (fun u ↦ -(∑ j, P s u i j * slope (fun r ↦ P r t j k) t u))
        (𝓝[Set.Iic t \ {t}] t) (𝓝 ((P s t * A t) i k)) := by
      have hterm : ∀ j, Tendsto (fun u ↦ P s u i j * slope (fun r ↦ P r t j k) t u)
          (𝓝[Set.Iic t \ {t}] t) (𝓝 (P s t i j * (-A t j k))) := fun j ↦
        (tendsto_matrix_iff.1 hpsu_tendsto i j).mul
          (hasDerivWithinAt_iff_tendsto_slope.1 (hleft_e j k))
      have hsum := tendsto_finsetSum Finset.univ (fun j _ ↦ hterm j)
      simpa [Matrix.mul_apply, mul_neg, Finset.sum_neg_distrib] using hsum.neg
    refine hlim.congr' ?_
    filter_upwards [hmem] with u ⟨hsu, hut⟩
    have hdiff : P s u i k - P s t i k =
        -∑ j, P s u i j * (P u t j k - (1 : Matrix n n ℝ) j k) := by
      have hmul : P s t i k = ∑ j, P s u i j * P u t j k := by
        rw [hck s u t hsu hut, Matrix.mul_apply]
      have hone : P s u i k = ∑ j, P s u i j * (1 : Matrix n n ℝ) j k := by
        simpa [Matrix.mul_apply] using (congr_fun (congr_fun (mul_one (P s u)).symm i) k)
      rw [hmul, hone, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [slope_def_field, hdiag, hdiff, neg_div, Finset.sum_div, mul_div_assoc]
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := t)]
  exact hL.union (hR i k)

/-- **Time-inhomogeneous Kolmogorov forward equation** (entrywise form) for `s < t`:
`∂/∂t P_{ik}(s, t) = ∑_j P_{ij}(s, t) A_{jk}(t)`. -/
theorem inhomogeneous_forward_apply [DecidableEq n] {P : ℝ → ℝ → Matrix n n ℝ}
    {A : ℝ → Matrix n n ℝ} {s t : ℝ} (hst : s < t)
    (hdiag : P t t = 1)
    (hck : ∀ a b c, a ≤ b → b ≤ c → P a c = P a b * P b c)
    (hright : HasDerivWithinAt (fun u ↦ P t u) (A t) (Set.Ici t) t)
    (hleft : HasDerivWithinAt (fun u ↦ P u t) (-A t) (Set.Iic t) t) (i k : n) :
    HasDerivAt (fun u ↦ P s u i k) (∑ j, P s t i j * A t j k) t := by
  simpa [Matrix.mul_apply] using
    hasDerivAt_matrix_iff.1 (inhomogeneous_forward hst hdiag hck hright hleft) i k

/-- **Time-inhomogeneous Kolmogorov backward equation** for `s < t`:
`∂/∂s P(s, t) = -A(s) P(s, t)`.
Assumes `P(s, s) = I`, Chapman–Kolmogorov `P(a, c) = P(a, b) P(b, c)` for `a ≤ b ≤ c`, and both
one-sided derivatives at the diagonal `(s, s)` equal to `A(s)` (i.e. right derivative of
`u ↦ P(s, u)` is `A(s)` and left derivative of `u ↦ P(u, s)` is `-A(s)`). -/
theorem inhomogeneous_backward [DecidableEq n] {P : ℝ → ℝ → Matrix n n ℝ} {A : ℝ → Matrix n n ℝ}
    {s t : ℝ} (hst : s < t)
    (hdiag : P s s = 1)
    (hck : ∀ a b c, a ≤ b → b ≤ c → P a c = P a b * P b c)
    (hright : HasDerivWithinAt (fun u ↦ P s u) (A s) (Set.Ici s) s)
    (hleft : HasDerivWithinAt (fun u ↦ P u s) (-A s) (Set.Iic s) s) :
    HasDerivAt (fun u ↦ P u t) (-A s * P s t) s := by
  have hL := hasDerivWithinAt_matrix_iff.1 (inhomogeneous_backward_left hst.le hck hleft)
  have hright_e := hasDerivWithinAt_matrix_iff.1 hright
  have hcont_psu : Tendsto (fun u ↦ P s u) (𝓝[Set.Ici s \ {s}] s) (𝓝 1) := by
    rw [tendsto_matrix_iff]
    intro i k
    have hc := (hright_e i k).continuousWithinAt.tendsto
    rw [hdiag] at hc
    exact hc.mono_left (nhdsWithin_mono s Set.sdiff_subset)
  obtain ⟨hunit, hinv⟩ := matrix_inv_tendsto_one hcont_psu
  have hmem : ∀ᶠ u in 𝓝[Set.Ici s \ {s}] s, s ≤ u ∧ u ≤ t := by
    have hlt : ∀ᶠ u in 𝓝[Set.Ici s \ {s}] s, u < t :=
      nhdsWithin_le_nhds (Iio_mem_nhds hst)
    filter_upwards [hlt, self_mem_nhdsWithin] with u hu1 hu2
    exact ⟨hu2.1, hu1.le⟩
  have hput_tendsto : Tendsto (fun u ↦ P u t) (𝓝[Set.Ici s \ {s}] s) (𝓝 (P s t)) := by
    have hprod : Tendsto (fun u ↦ (P s u)⁻¹ * P s t) (𝓝[Set.Ici s \ {s}] s) (𝓝 (1 * P s t)) :=
      hinv.mul tendsto_const_nhds
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hmem, hunit] with u ⟨hsu, hut⟩ hdet
    rw [hck s u t hsu hut, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]
  rw [hasDerivAt_matrix_iff]
  intro i k
  have hR : HasDerivWithinAt (fun u ↦ P u t i k) ((-A s * P s t) i k) (Set.Ici s) s := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hlim : Tendsto
        (fun u ↦ -(∑ j, slope (fun r ↦ P s r i j) s u * P u t j k))
        (𝓝[Set.Ici s \ {s}] s) (𝓝 ((-A s * P s t) i k)) := by
      have hterm : ∀ j, Tendsto (fun u ↦ slope (fun r ↦ P s r i j) s u * P u t j k)
          (𝓝[Set.Ici s \ {s}] s) (𝓝 (A s i j * P s t j k)) := fun j ↦
        (hasDerivWithinAt_iff_tendsto_slope.1 (hright_e i j)).mul
          (tendsto_matrix_iff.1 hput_tendsto j k)
      have hsum := tendsto_finsetSum Finset.univ (fun j _ ↦ hterm j)
      simpa [Matrix.mul_apply, neg_mul, Finset.sum_neg_distrib] using hsum.neg
    refine hlim.congr' ?_
    filter_upwards [hmem] with u ⟨hsu, hut⟩
    have hdiff : P u t i k - P s t i k =
        -∑ j, (P s u i j - (1 : Matrix n n ℝ) i j) * P u t j k := by
      have hmul : P s t i k = ∑ j, P s u i j * P u t j k := by
        rw [hck s u t hsu hut, Matrix.mul_apply]
      have hone : P u t i k = ∑ j, (1 : Matrix n n ℝ) i j * P u t j k := by
        simpa [Matrix.mul_apply] using (congr_fun (congr_fun (one_mul (P u t)).symm i) k)
      rw [hmul, hone, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [slope_def_field, hdiag, hdiff, neg_div, Finset.sum_div, div_mul_eq_mul_div]
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := s)]
  exact (hL i k).union hR

/-- **Time-inhomogeneous Kolmogorov backward equation** (entrywise form) for `s < t`:
`∂/∂s P_{ik}(s, t) = - ∑_j A_{ij}(s) P_{jk}(s, t)`. -/
theorem inhomogeneous_backward_apply [DecidableEq n] {P : ℝ → ℝ → Matrix n n ℝ}
    {A : ℝ → Matrix n n ℝ} {s t : ℝ} (hst : s < t)
    (hdiag : P s s = 1)
    (hck : ∀ a b c, a ≤ b → b ≤ c → P a c = P a b * P b c)
    (hright : HasDerivWithinAt (fun u ↦ P s u) (A s) (Set.Ici s) s)
    (hleft : HasDerivWithinAt (fun u ↦ P u s) (-A s) (Set.Iic s) s) (i k : n) :
    HasDerivAt (fun u ↦ P u t i k) (-(∑ j, A s i j * P s t j k)) s := by
  simpa [Matrix.mul_apply, neg_mul] using
    hasDerivAt_matrix_iff.1 (inhomogeneous_backward hst hdiag hck hright hleft) i k

end Inhomogeneous

/-! ## Section 7: Stationary distributions -/

section Stationary

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Stationary distributions**: a row vector `π` satisfies `π Q = 0` if and only if it is
invariant under the Markov semigroup `exp(t Q)` for all `t ≥ 0`. -/
theorem stationary_iff (Q : Matrix n n ℝ) (π : n → ℝ) :
    π ᵥ* Q = 0 ↔ ∀ t : ℝ, 0 ≤ t → π ᵥ* semigroup Q t = π := by
  constructor
  · intro hπ t _
    ext k
    have hderiv : ∀ u : ℝ, HasDerivAt (fun r ↦ (π ᵥ* semigroup Q r) k) 0 u := by
      intro u
      have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        (kolmogorov_backward_apply Q u i k).const_mul (π i)
      have hzero : (∑ i, π i * ∑ j, Q i j * semigroup Q u j k) = 0 := by
        calc ∑ i, π i * ∑ j, Q i j * semigroup Q u j k
            = ∑ i, ∑ j, (π i * Q i j) * semigroup Q u j k := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j, ∑ i, (π i * Q i j) * semigroup Q u j k := Finset.sum_comm
          _ = ∑ j, (∑ i, π i * Q i j) * semigroup Q u j k := by simp_rw [← Finset.sum_mul]
          _ = ∑ j, (π ᵥ* Q) j * semigroup Q u j k := by simp [Matrix.vecMul, dotProduct]
          _ = 0 := by simp [hπ]
      simpa [Matrix.vecMul, dotProduct, hzero] using h
    have hconst : (π ᵥ* semigroup Q t) k = (π ᵥ* semigroup Q 0) k :=
      is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
        (fun u ↦ (hderiv u).deriv) t 0
    simpa [semigroup_zero] using hconst
  · intro hinv
    ext k
    have hD : HasDerivWithinAt (fun r ↦ (π ᵥ* semigroup Q r) k) ((π ᵥ* Q) k) (Set.Ici 0) 0 := by
      have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        (kolmogorov_backward_apply Q 0 i k).const_mul (π i)
      have hval : (∑ i, π i * ∑ j, Q i j * semigroup Q 0 j k) = (π ᵥ* Q) k := by
        simp [semigroup_zero, Matrix.one_apply, Matrix.vecMul, dotProduct]
      rw [hval] at h
      simpa [Matrix.vecMul, dotProduct] using h.hasDerivWithinAt
    have hconst : HasDerivWithinAt (fun r ↦ (π ᵥ* semigroup Q r) k) 0 (Set.Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (π k)).congr (fun t ht ↦ ?_) ?_
      · exact congr_fun (hinv t ht) k
      · exact congr_fun (hinv 0 le_rfl) k
    rw [← hD.derivWithin (uniqueDiffWithinAt_Ici 0),
      hconst.derivWithin (uniqueDiffWithinAt_Ici 0)]
    rfl

end Stationary

end SovietLean.Kolmogorov1931
