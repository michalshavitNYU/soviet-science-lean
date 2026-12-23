module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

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

This file formalizes both the finite-state continuous-time theory (Chapter II) and the
continuous-state diffusion theory (Chapter IV):

### Finite-state theory (Chapter II)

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

### Continuous-state diffusion theory (Chapter IV)

5. **Transition densities and Kolmogorov–Lindeberg moments**: `IsTransitionDensity` (nonnegativity,
   integrability, normalization $\int p(s, x, t, y)\,dy = 1$, and the Chapman–Kolmogorov integral
   equation $p(s, x, t, y) = \int p(s, x, r, z) p(r, z, t, y)\,dz$), `IsDiffusionMoments`
   (truncated tail vanishing and infinitesimal drift $a(s, x)$ and diffusion variance $b(s, x)$),
   and `IsDiffusionMoments.diffusion_nonneg` ($b(s, x) \ge 0$).
6. **Infinitesimal generator and Kolmogorov backward parabolic PDE (First Differential Equation)**:
   - `diffusion_generator_limit`: for any bounded continuous $g$ twice differentiable at $x$,
     $\lim_{h \downarrow 0} h^{-1} (\int p(s, x, s + h, z) g(z)\,dz - g(x)) =
      a(s, x) g'(x) + \frac{1}{2} b(s, x) g''(x)$.
   - `kolmogorov_backward_pde`: time-homogeneous backward parabolic PDE
     $\partial_t^+ u(t, x) = a(0, x) \partial_x u + \frac{1}{2} b(0, x) \partial_{xx} u$.
   - `kolmogorov_backward_pde_inhomogeneous` and `kolmogorov_backward_pde_inhomogeneous_eq_zero`:
     time-inhomogeneous backward parabolic PDE
     $\partial_s u(s, x) + a(s, x) \partial_x u(s, x) + \frac{1}{2} b(s, x) \partial_{xx} u(s, x) = 0$.
7. **Kolmogorov forward / Fokker–Planck parabolic PDE (Second Differential Equation)**:
   - `kolmogorov_forward_weak`: weak Fokker–Planck evolution against $C^2_c$ test functions
     `IsTestFunctionC2`, via Chapman–Kolmogorov, Fubini, and dominated convergence.
   - `fokker_planck_integration_by_parts`: double integration by parts transferring the generator
     to its formal adjoint $-(a p)_y + \frac{1}{2} (b p)_{yy}$.
   - `du_bois_reymond_c2`: $C^2_c$ localization via an explicit polynomial bump function.
   - `kolmogorov_forward_fokker_planck` and `kolmogorov_forward_fokker_planck_of_weak`: pointwise
     Fokker–Planck PDE
     $\partial_t p(s, x, t, y) = -\partial_y (a(t, y) p) + \frac{1}{2} \partial_{yy} (b(t, y) p)$.
8. **Canonical Chapter IV diffusion kernels**:
   - **Brownian motion / heat kernel** (`heatKernel`): positivity (`heatKernel_pos`), normalization
     (`heatKernel_integral`), Chapman–Kolmogorov convolution (`heatKernel_chapman_kolmogorov`),
     and exact backward/forward heat PDE (`heatKernel_backward_pde`, `heatKernel_forward_pde`).
   - **Ornstein–Uhlenbeck process** (`ouKernel`, `ouStationary`): normalization
     (`ouKernel_integral`), exact backward Kolmogorov PDE (`ouKernel_backward_pde`), exact forward
     Fokker–Planck PDE (`ouKernel_forward_pde`), and exact stationary Gaussian density solving the
     stationary Fokker–Planck equation (`ouStationary_integral`, `ouStationary_fokker_planck`).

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
- In the continuous-state diffusion theory (Chapter IV), integrals over $\mathbb{R}$ are Lebesgue
  integrals (`MeasureTheory.integral` with respect to `MeasureTheory.volume`). Kolmogorov's local
  truncation conditions on $\{|y - x| < \delta\}$ and $\{|y - x| \ge \delta\}$ are formalized
  verbatim in `IsDiffusionMoments`. In the forward equation, Fubini's theorem, dominated
  convergence, and twice continuous differentiability of $a p$ and $b p$ make Kolmogorov's
  Chapter IV (§15–§16) regularity assumptions completely explicit; the Gaussian integral
  computations for the heat and Ornstein–Uhlenbeck kernels build on Mathlib's
  `Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral`.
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

/-! ## Section 8: Continuous-state diffusion transition kernels and moments (Chapter IV) -/

section DiffusionKernel

open MeasureTheory

/-- A continuous-state **transition density** `p s x t y` for `s < t`: nonnegative, integrable,
normalized to integrate to `1`, and satisfying the **Chapman–Kolmogorov integral equation**
`p s x t y = ∫ z, p s x r z * p r z t y` for all `s < r < t`. -/
def IsTransitionDensity (p : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ s t, s < t → ∀ x y, 0 ≤ p s x t y) ∧
  (∀ s t, s < t → ∀ x, Integrable (p s x t)) ∧
  (∀ s t, s < t → ∀ x, ∫ y : ℝ, p s x t y = 1) ∧
  (∀ s r t, s < r → r < t → ∀ x y, p s x t y = ∫ z : ℝ, p s x r z * p r z t y)

/-- **Kolmogorov–Lindeberg local truncation condition** (Chapter IV): at `(s, x)`, the transition
density `p` has infinitesimal drift `a s x` and infinitesimal diffusion variance `b s x` if for
every truncation radius `δ > 0`, as `h → 0⁺`:
1. the tail probability outside `{|y - x| < δ}` vanishes at rate `o(h)`,
2. the truncated first moment converges to `a s x`, and
3. the truncated second moment converges to `b s x`. -/
def IsDiffusionMoments (p : ℝ → ℝ → ℝ → ℝ → ℝ) (a b : ℝ → ℝ → ℝ) (s x : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun h ↦ (1 / h) * ∫ y in {y : ℝ | δ ≤ |y - x|}, p s x (s + h) y)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun h ↦ (1 / h) * ∫ y in {y : ℝ | |y - x| < δ}, (y - x) * p s x (s + h) y)
      (𝓝[>] (0 : ℝ)) (𝓝 (a s x)) ∧
    Tendsto (fun h ↦ (1 / h) * ∫ y in {y : ℝ | |y - x| < δ}, (y - x) ^ 2 * p s x (s + h) y)
      (𝓝[>] (0 : ℝ)) (𝓝 (b s x))

/-- The infinitesimal diffusion variance `b s x` of a nonnegative transition kernel is
nonnegative. -/
theorem IsDiffusionMoments.diffusion_nonneg {p : ℝ → ℝ → ℝ → ℝ → ℝ} {a b : ℝ → ℝ → ℝ} {s x : ℝ}
    (hnonneg : ∀ h, 0 < h → ∀ y, 0 ≤ p s x (s + h) y)
    (hmom : IsDiffusionMoments p a b s x) :
    0 ≤ b s x := by
  have hlim := (hmom 1 zero_lt_one).2.2
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  refine mul_nonneg (one_div_nonneg.2 hh'.le) ?_
  refine setIntegral_nonneg (measurableSet_lt (by fun_prop) measurable_const) fun y _ ↦ ?_
  exact mul_nonneg (sq_nonneg _) (hnonneg h hh' y)

end DiffusionKernel

/-! ## Section 9: Infinitesimal generator and Kolmogorov backward parabolic PDE (Chapter IV) -/

section DiffusionBackward

open MeasureTheory

/-- Mean-value helper: if `f x = 0` and `|f' w| ≤ C` on `|w - x| < δ`, then `|f z| ≤ C * |z - x|`
for `|z - x| < δ`. -/
private lemma abs_le_mul_abs_sub_of_hasDerivAt {f f' : ℝ → ℝ} {x δ C : ℝ}
    (hfx : f x = 0) (hf : ∀ w, |w - x| < δ → HasDerivAt f (f' w) w)
    (hbound : ∀ w, |w - x| < δ → |f' w| ≤ C) {z : ℝ} (hz : |z - x| < δ) :
    |f z| ≤ C * |z - x| := by
  rcases lt_trichotomy x z with hxz | rfl | hzx
  · have hcont : ContinuousOn f (Set.Icc x z) := fun w hw ↦ by
      have hw' : |w - x| < δ := by
        rw [abs_of_nonneg (sub_nonneg.2 hw.1)]
        exact lt_of_le_of_lt (sub_le_sub_right hw.2 x) (by rwa [abs_of_pos (sub_pos.2 hxz)] at hz)
      exact (hf w hw').continuousAt.continuousWithinAt
    have hdiff : ∀ w ∈ Set.Ioo x z, HasDerivAt f (f' w) w := fun w hw ↦ by
      have hw' : |w - x| < δ := by
        rw [abs_of_nonneg (sub_nonneg.2 hw.1.le)]
        exact lt_of_le_of_lt (sub_le_sub_right hw.2.le x)
          (by rwa [abs_of_pos (sub_pos.2 hxz)] at hz)
      exact hf w hw'
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxz hcont hdiff
    have hcz : f z = f' c * (z - x) := by
      have hne : z - x ≠ 0 := sub_ne_zero.2 hxz.ne'
      rw [hfx, sub_zero] at hslope
      exact ((eq_div_iff hne).1 hslope).symm
    have hcδ : |c - x| < δ := by
      rw [abs_of_nonneg (sub_nonneg.2 hc.1.le)]
      exact lt_of_le_of_lt (sub_le_sub_right hc.2.le x) (by rwa [abs_of_pos (sub_pos.2 hxz)] at hz)
    rw [hcz, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound c hcδ) (abs_nonneg _)
  · simp [hfx]
  · have hcont : ContinuousOn f (Set.Icc z x) := fun w hw ↦ by
      have hw' : |w - x| < δ := by
        rw [abs_of_nonpos (sub_nonpos.2 hw.2), neg_sub]
        have hz' : x - z < δ := by rwa [abs_of_neg (sub_neg.2 hzx), neg_sub] at hz
        exact lt_of_le_of_lt (sub_le_sub_left hw.1 x) hz'
      exact (hf w hw').continuousAt.continuousWithinAt
    have hdiff : ∀ w ∈ Set.Ioo z x, HasDerivAt f (f' w) w := fun w hw ↦ by
      have hw' : |w - x| < δ := by
        rw [abs_of_nonpos (sub_nonpos.2 hw.2.le), neg_sub]
        have hz' : x - z < δ := by rwa [abs_of_neg (sub_neg.2 hzx), neg_sub] at hz
        exact lt_of_le_of_lt (sub_le_sub_left hw.1.le x) hz'
      exact hf w hw'
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hzx hcont hdiff
    have hcz : -f z = f' c * (x - z) := by
      have hne : x - z ≠ 0 := sub_ne_zero.2 hzx.ne'
      rw [hfx, zero_sub] at hslope
      exact ((eq_div_iff hne).1 hslope).symm
    have hcδ : |c - x| < δ := by
      rw [abs_of_nonpos (sub_nonpos.2 hc.2.le), neg_sub]
      have hz' : x - z < δ := by rwa [abs_of_neg (sub_neg.2 hzx), neg_sub] at hz
      exact lt_of_le_of_lt (sub_le_sub_left hc.1.le x) hz'
    have hfz : |f z| = |f' c| * |z - x| := by
      rw [← abs_neg (f z), hcz, abs_mul, abs_sub_comm]
    rw [hfz]
    exact mul_le_mul_of_nonneg_right (hbound c hcδ) (abs_nonneg _)

/-- Second-order Taylor expansion with Peano remainder: if `g` has derivative `g'` near `x` and
`g'` has derivative `g''` at `x`, then
`g z - g x - g' x * (z - x) - (1 / 2) * g'' * (z - x) ^ 2 = o((z - x) ^ 2)`. -/
private lemma taylor_peano_second {g g' : ℝ → ℝ} {x g'' ε : ℝ}
    (hg' : ∀ᶠ z in 𝓝 x, HasDerivAt g (g' z) z)
    (hg'' : HasDerivAt g' g'' x) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z, |z - x| < δ →
      |g z - g x - g' x * (z - x) - (1 / 2) * g'' * (z - x) ^ 2| ≤ ε * (z - x) ^ 2 := by
  obtain ⟨δ₁, hδ₁, hderiv⟩ := Metric.eventually_nhds_iff.1 hg'
  have hlim := hasDerivAt_iff_tendsto.1 hg''
  obtain ⟨δ₂, hδ₂, hslope⟩ := Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 hlim ε hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦ ?_⟩
  have hR_deriv : ∀ w, |w - x| < min δ₁ δ₂ →
      HasDerivAt (fun t ↦ g t - g x - g' x * (t - x) - (1 / 2) * g'' * (t - x) ^ 2)
        (g' w - g' x - g'' * (w - x)) w := by
    intro w hw
    have hw1 : dist w x < δ₁ := by simpa [Real.dist_eq] using lt_of_lt_of_le hw (min_le_left _ _)
    have h1 := hderiv hw1
    have h2 : HasDerivAt (fun t ↦ g' x * (t - x)) (g' x) w := by
      simpa using ((hasDerivAt_id w).sub_const x).const_mul (g' x)
    have h3 : HasDerivAt (fun t ↦ (1 / 2) * g'' * (t - x) ^ 2) (g'' * (w - x)) w := by
      have hsq : HasDerivAt (fun t ↦ (t - x) ^ 2) (2 * (w - x) ^ (2 - 1) * 1) w :=
        ((hasDerivAt_id w).sub_const x).pow 2
      convert hsq.const_mul ((1 / 2) * g'') using 1
      ring
    exact ((h1.sub_const (g x)).sub h2).sub h3
  have hR'_bound : ∀ w, |w - x| < min δ₁ δ₂ →
      |g' w - g' x - g'' * (w - x)| ≤ ε * |w - x| := by
    intro w hw
    by_cases hwx : w = x
    · subst hwx; simp
    · have hw2 : dist w x < δ₂ := by
        simpa [Real.dist_eq] using lt_of_lt_of_le hw (min_le_right _ _)
      have hs := hslope hw2
      simp only [dist_zero_right, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv, abs_abs] at hs
      have hpos : 0 < |w - x| := abs_pos.2 (sub_ne_zero.2 hwx)
      have hle : |w - x|⁻¹ * |g' w - g' x - (w - x) * g''| ≤ ε := hs.le
      have hmul := mul_le_mul_of_nonneg_left hle hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
      simpa [mul_comm] using hmul
  by_cases hzx : z = x
  · subst hzx; simp
  · have hpos : 0 < |z - x| := abs_pos.2 (sub_ne_zero.2 hzx)
    have hsub : |g z - g x - g' x * (z - x) - (1 / 2) * g'' * (z - x) ^ 2| ≤
        (ε * |z - x|) * |z - x| := by
      -- Restrict to the ball of radius `|z - x| + (min δ₁ δ₂ - |z - x|) / 2`, or directly apply MVT
      have hle_ball : ∀ w, |w - x| < min δ₁ δ₂ → |w - x| ≤ |z - x| →
          |g' w - g' x - g'' * (w - x)| ≤ ε * |z - x| := fun w hw hle ↦
        le_trans (hR'_bound w hw) (mul_le_mul_of_nonneg_left hle hε.le)
      -- Use a clean open-ball argument via MVT directly on the interval between `x` and `z`
      rcases lt_trichotomy x z with hxz | rfl | hzx'
      · have hcont : ContinuousOn
            (fun t ↦ g t - g x - g' x * (t - x) - (1 / 2) * g'' * (t - x) ^ 2) (Set.Icc x z) :=
          fun w hw ↦ by
            have hw' : |w - x| < min δ₁ δ₂ := by
              rw [abs_of_nonneg (sub_nonneg.2 hw.1)]
              exact lt_of_le_of_lt (sub_le_sub_right hw.2 x)
                (by rwa [abs_of_pos (sub_pos.2 hxz)] at hz)
            exact (hR_deriv w hw').continuousAt.continuousWithinAt
        have hdiff : ∀ w ∈ Set.Ioo x z, HasDerivAt
            (fun t ↦ g t - g x - g' x * (t - x) - (1 / 2) * g'' * (t - x) ^ 2)
            (g' w - g' x - g'' * (w - x)) w := fun w hw ↦ by
          have hw' : |w - x| < min δ₁ δ₂ := by
            rw [abs_of_nonneg (sub_nonneg.2 hw.1.le)]
            exact lt_of_le_of_lt (sub_le_sub_right hw.2.le x)
              (by rwa [abs_of_pos (sub_pos.2 hxz)] at hz)
          exact hR_deriv w hw'
        obtain ⟨c, hc, hslope_c⟩ := exists_hasDerivAt_eq_slope _ _ hxz hcont hdiff
        have hc_le : |c - x| ≤ |z - x| := by
          rw [abs_of_nonneg (sub_nonneg.2 hc.1.le), abs_of_pos (sub_pos.2 hxz)]
          exact sub_le_sub_right hc.2.le x
        have hcδ : |c - x| < min δ₁ δ₂ := lt_of_le_of_lt hc_le hz
        have hval : g z - g x - g' x * (z - x) - (1 / 2) * g'' * (z - x) ^ 2 =
            (g' c - g' x - g'' * (c - x)) * (z - x) := by
          have hne : z - x ≠ 0 := sub_ne_zero.2 hxz.ne'
          simp only [sub_self, mul_zero, sub_zero, zero_pow two_ne_zero] at hslope_c
          exact ((eq_div_iff hne).1 hslope_c).symm
        rw [hval, abs_mul]
        exact mul_le_mul_of_nonneg_right (hle_ball c hcδ hc_le) (abs_nonneg _)
      · exact absurd rfl hzx
      · have hcont : ContinuousOn
            (fun t ↦ g t - g x - g' x * (t - x) - (1 / 2) * g'' * (t - x) ^ 2) (Set.Icc z x) :=
          fun w hw ↦ by
            have hw' : |w - x| < min δ₁ δ₂ := by
              rw [abs_of_nonpos (sub_nonpos.2 hw.2), neg_sub]
              have hz' : x - z < min δ₁ δ₂ := by rwa [abs_of_neg (sub_neg.2 hzx'), neg_sub] at hz
              exact lt_of_le_of_lt (sub_le_sub_left hw.1 x) hz'
            exact (hR_deriv w hw').continuousAt.continuousWithinAt
        have hdiff : ∀ w ∈ Set.Ioo z x, HasDerivAt
            (fun t ↦ g t - g x - g' x * (t - x) - (1 / 2) * g'' * (t - x) ^ 2)
            (g' w - g' x - g'' * (w - x)) w := fun w hw ↦ by
          have hw' : |w - x| < min δ₁ δ₂ := by
            rw [abs_of_nonpos (sub_nonpos.2 hw.2.le), neg_sub]
            have hz' : x - z < min δ₁ δ₂ := by rwa [abs_of_neg (sub_neg.2 hzx'), neg_sub] at hz
            exact lt_of_le_of_lt (sub_le_sub_left hw.1.le x) hz'
          exact hR_deriv w hw'
        obtain ⟨c, hc, hslope_c⟩ := exists_hasDerivAt_eq_slope _ _ hzx' hcont hdiff
        have hc_le : |c - x| ≤ |z - x| := by
          rw [abs_of_nonpos (sub_nonpos.2 hc.2.le), abs_of_neg (sub_neg.2 hzx'), neg_sub, neg_sub]
          exact sub_le_sub_left hc.1.le x
        have hcδ : |c - x| < min δ₁ δ₂ := lt_of_le_of_lt hc_le hz
        have hval : -(g z - g x - g' x * (z - x) - (1 / 2) * g'' * (z - x) ^ 2) =
            (g' c - g' x - g'' * (c - x)) * (x - z) := by
          have hne : x - z ≠ 0 := sub_ne_zero.2 hzx'.ne'
          simp only [sub_self, mul_zero, zero_pow two_ne_zero, zero_sub] at hslope_c
          exact ((eq_div_iff hne).1 hslope_c).symm
        rw [← abs_neg, hval, abs_mul, abs_sub_comm x z]
        exact mul_le_mul_of_nonneg_right (hle_ball c hcδ hc_le) (abs_nonneg _)
    calc |g z - g x - g' x * (z - x) - (1 / 2) * g'' * (z - x) ^ 2|
        ≤ ε * |z - x| * |z - x| := hsub
      _ = ε * (z - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Uniform second-order Taylor remainder: if `|f'' w - L| ≤ ε` on `|w - x| < δ`, then
`|f z - f x - f' x * (z - x) - (1 / 2) * L * (z - x) ^ 2| ≤ ε * (z - x) ^ 2` for `|z - x| < δ`. -/
private lemma taylor_uniform_second {f f' f'' : ℝ → ℝ} {x δ ε L : ℝ} (hε : 0 ≤ ε)
    (hf' : ∀ w, |w - x| < δ → HasDerivAt f (f' w) w)
    (hf'' : ∀ w, |w - x| < δ → HasDerivAt f' (f'' w) w)
    (hbound : ∀ w, |w - x| < δ → |f'' w - L| ≤ ε) {z : ℝ} (hz : |z - x| < δ) :
    |f z - f x - f' x * (z - x) - (1 / 2) * L * (z - x) ^ 2| ≤ ε * (z - x) ^ 2 := by
  have hQ : ∀ w, |w - x| < δ → |f' w - f' x - L * (w - x)| ≤ ε * |w - x| := fun w hw ↦ by
    refine abs_le_mul_abs_sub_of_hasDerivAt (f := fun t ↦ f' t - f' x - L * (t - x))
      (f' := fun t ↦ f'' t - L) (by simp) (fun t ht ↦ ?_) hbound hw
    have hlin : HasDerivAt (fun t ↦ L * (t - x)) L t := by
      simpa using ((hasDerivAt_id t).sub_const x).const_mul L
    exact ((hf'' t ht).sub_const (f' x)).sub hlin
  have hR_deriv : ∀ w, |w - x| < δ →
      HasDerivAt (fun t ↦ f t - f x - f' x * (t - x) - (1 / 2) * L * (t - x) ^ 2)
        (f' w - f' x - L * (w - x)) w := fun w hw ↦ by
    have h1 := hf' w hw
    have h2 : HasDerivAt (fun t ↦ f' x * (t - x)) (f' x) w := by
      simpa using ((hasDerivAt_id w).sub_const x).const_mul (f' x)
    have h3 : HasDerivAt (fun t ↦ (1 / 2) * L * (t - x) ^ 2) (L * (w - x)) w := by
      have hsq : HasDerivAt (fun t ↦ (t - x) ^ 2) (2 * (w - x) ^ (2 - 1) * 1) w :=
        ((hasDerivAt_id w).sub_const x).pow 2
      convert hsq.const_mul ((1 / 2) * L) using 1
      ring
    exact ((h1.sub_const (f x)).sub h2).sub h3
  have hsub : |f z - f x - f' x * (z - x) - (1 / 2) * L * (z - x) ^ 2| ≤
      (ε * |z - x|) * |z - x| := by
    rcases lt_trichotomy x z with hxz | rfl | hzx
    · have hcont : ContinuousOn
          (fun t ↦ f t - f x - f' x * (t - x) - (1 / 2) * L * (t - x) ^ 2) (Set.Icc x z) :=
        fun w hw ↦ by
          have hw' : |w - x| < δ := by
            rw [abs_of_nonneg (sub_nonneg.2 hw.1)]
            exact lt_of_le_of_lt (sub_le_sub_right hw.2 x)
              (by rwa [abs_of_pos (sub_pos.2 hxz)] at hz)
          exact (hR_deriv w hw').continuousAt.continuousWithinAt
      have hdiff : ∀ w ∈ Set.Ioo x z, HasDerivAt
          (fun t ↦ f t - f x - f' x * (t - x) - (1 / 2) * L * (t - x) ^ 2)
          (f' w - f' x - L * (w - x)) w := fun w hw ↦ by
        have hw' : |w - x| < δ := by
          rw [abs_of_nonneg (sub_nonneg.2 hw.1.le)]
          exact lt_of_le_of_lt (sub_le_sub_right hw.2.le x)
            (by rwa [abs_of_pos (sub_pos.2 hxz)] at hz)
        exact hR_deriv w hw'
      obtain ⟨c, hc, hslope_c⟩ := exists_hasDerivAt_eq_slope _ _ hxz hcont hdiff
      have hc_le : |c - x| ≤ |z - x| := by
        rw [abs_of_nonneg (sub_nonneg.2 hc.1.le), abs_of_pos (sub_pos.2 hxz)]
        exact sub_le_sub_right hc.2.le x
      have hcδ : |c - x| < δ := lt_of_le_of_lt hc_le hz
      have hval : f z - f x - f' x * (z - x) - (1 / 2) * L * (z - x) ^ 2 =
          (f' c - f' x - L * (c - x)) * (z - x) := by
        have hne : z - x ≠ 0 := sub_ne_zero.2 hxz.ne'
        simp only [sub_self, mul_zero, sub_zero, zero_pow two_ne_zero] at hslope_c
        exact ((eq_div_iff hne).1 hslope_c).symm
      rw [hval, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (le_trans (hQ c hcδ) (mul_le_mul_of_nonneg_left hc_le hε)) (abs_nonneg _)
    · simp
    · have hcont : ContinuousOn
          (fun t ↦ f t - f x - f' x * (t - x) - (1 / 2) * L * (t - x) ^ 2) (Set.Icc z x) :=
        fun w hw ↦ by
          have hw' : |w - x| < δ := by
            rw [abs_of_nonpos (sub_nonpos.2 hw.2), neg_sub]
            have hz' : x - z < δ := by rwa [abs_of_neg (sub_neg.2 hzx), neg_sub] at hz
            exact lt_of_le_of_lt (sub_le_sub_left hw.1 x) hz'
          exact (hR_deriv w hw').continuousAt.continuousWithinAt
      have hdiff : ∀ w ∈ Set.Ioo z x, HasDerivAt
          (fun t ↦ f t - f x - f' x * (t - x) - (1 / 2) * L * (t - x) ^ 2)
          (f' w - f' x - L * (w - x)) w := fun w hw ↦ by
        have hw' : |w - x| < δ := by
          rw [abs_of_nonpos (sub_nonpos.2 hw.2.le), neg_sub]
          have hz' : x - z < δ := by rwa [abs_of_neg (sub_neg.2 hzx), neg_sub] at hz
          exact lt_of_le_of_lt (sub_le_sub_left hw.1.le x) hz'
        exact hR_deriv w hw'
      obtain ⟨c, hc, hslope_c⟩ := exists_hasDerivAt_eq_slope _ _ hzx hcont hdiff
      have hc_le : |c - x| ≤ |z - x| := by
        rw [abs_of_nonpos (sub_nonpos.2 hc.2.le), abs_of_neg (sub_neg.2 hzx), neg_sub, neg_sub]
        exact sub_le_sub_left hc.1.le x
      have hcδ : |c - x| < δ := lt_of_le_of_lt hc_le hz
      have hval : -(f z - f x - f' x * (z - x) - (1 / 2) * L * (z - x) ^ 2) =
          (f' c - f' x - L * (c - x)) * (x - z) := by
        have hne : x - z ≠ 0 := sub_ne_zero.2 hzx.ne'
        simp only [sub_self, mul_zero, zero_pow two_ne_zero, zero_sub] at hslope_c
        exact ((eq_div_iff hne).1 hslope_c).symm
      rw [← abs_neg, hval, abs_mul, abs_sub_comm x z]
      exact mul_le_mul_of_nonneg_right
        (le_trans (hQ c hcδ) (mul_le_mul_of_nonneg_left hc_le hε)) (abs_nonneg _)
  calc |f z - f x - f' x * (z - x) - (1 / 2) * L * (z - x) ^ 2|
      ≤ ε * |z - x| * |z - x| := hsub
    _ = ε * (z - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- **Infinitesimal generator of a diffusion** (Chapter IV): for any bounded continuous function
`g : ℝ → ℝ` that is twice differentiable at `x` (`HasDerivAt g (g' z) z` near `x` and
`HasDerivAt g' g'' x`), the transition kernel with diffusion moments `(a, b)` satisfies
`lim_{h → 0⁺} ((∫ z, p s x (s + h) z * g z) - g x) / h = a s x * g' x + (1 / 2) * b s x * g''`. -/
theorem diffusion_generator_limit {p : ℝ → ℝ → ℝ → ℝ → ℝ} {a b : ℝ → ℝ → ℝ} {s x : ℝ}
    (hnonneg : ∀ h, 0 < h → ∀ z, 0 ≤ p s x (s + h) z)
    (hint : ∀ h, 0 < h → Integrable (p s x (s + h)))
    (hnorm : ∀ h, 0 < h → ∫ z : ℝ, p s x (s + h) z = 1)
    (hmom : IsDiffusionMoments p a b s x)
    {g g' : ℝ → ℝ} {g'' : ℝ} (hg_cont : Continuous g)
    (hg_bdd : ∃ M : ℝ, ∀ z, |g z| ≤ M)
    (hg' : ∀ᶠ z in 𝓝 x, HasDerivAt g (g' z) z)
    (hg'' : HasDerivAt g' g'' x) :
    Tendsto (fun h ↦ ((∫ z : ℝ, p s x (s + h) z * g z) - g x) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (a s x * g' x + (1 / 2) * b s x * g'')) := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (g x)) (hM x)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' : ℝ := ε / (4 * (|b s x| + 1)) with hε'_def
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ, hδ, htaylor⟩ := taylor_peano_second hg' hg'' hε'
  set U : Set ℝ := {z : ℝ | |z - x| < δ} with hU_def
  have hU_meas : MeasurableSet U :=
    (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const)
      |>.measurableSet
  have hU_compl : Uᶜ = {z : ℝ | δ ≤ |z - x|} := by
    ext z; simp [U, not_lt]
  obtain ⟨htail, hm1, hm2⟩ := hmom δ hδ
  have hterm1 : Tendsto (fun h ↦ g' x * ((1 / h) * ∫ z in U, (z - x) * p s x (s + h) z))
      (𝓝[>] 0) (𝓝 (g' x * a s x)) := hm1.const_mul (g' x)
  have hterm2 : Tendsto
      (fun h ↦ ((1 / 2) * g'') * ((1 / h) * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z))
      (𝓝[>] 0) (𝓝 (((1 / 2) * g'') * b s x)) := hm2.const_mul ((1 / 2) * g'')
  have htail_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (2 * M) * ((1 / h) * ∫ z in Uᶜ, p s x (s + h) z) < ε / 4 := by
    have hlim : Tendsto (fun h ↦ (2 * M) * ((1 / h) * ∫ z in Uᶜ, p s x (s + h) z))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [hU_compl] using htail.const_mul (2 * M)
    filter_upwards [Metric.tendsto_nhds.1 hlim (ε / 4) (by linarith)] with h hh
    rw [Real.dist_eq, sub_zero] at hh
    exact lt_of_le_of_lt (le_abs_self _) hh
  have h1_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      |g' x * ((1 / h) * ∫ z in U, (z - x) * p s x (s + h) z) - a s x * g' x| < ε / 4 := by
    filter_upwards [Metric.tendsto_nhds.1 hterm1 (ε / 4) (by linarith)] with h hh
    rw [Real.dist_eq, mul_comm (g' x) (a s x)] at hh
    exact hh
  have h2_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      |((1 / 2) * g'') * ((1 / h) * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z) -
        (1 / 2) * b s x * g''| < ε / 4 := by
    filter_upwards [Metric.tendsto_nhds.1 hterm2 (ε / 4) (by linarith)] with h hh
    rw [Real.dist_eq, show (1 / 2) * g'' * b s x = (1 / 2) * b s x * g'' by ring] at hh
    exact hh
  have hm2_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (1 / h) * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z ≤ |b s x| + 1 := by
    filter_upwards [Metric.tendsto_nhds.1 hm2 1 zero_lt_one] with h hh
    rw [Real.dist_eq] at hh
    have h1 := (abs_sub_lt_iff.1 hh).1
    linarith [le_abs_self (b s x)]
  filter_upwards [self_mem_nhdsWithin, htail_ev, h1_ev, h2_ev, hm2_ev] with
    h hh htail_h h1_h h2_h hm2_h
  have hh_pos : 0 < h := hh
  have hp_int : Integrable (p s x (s + h)) := hint h hh_pos
  have hp_nn : ∀ z, 0 ≤ p s x (s + h) z := hnonneg h hh_pos
  have hdiff_bdd : ∀ z, |g z - g x| ≤ 2 * M := fun z ↦
    calc |g z - g x| ≤ |g z| + |g x| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM z) (hM x)
      _ = 2 * M := by ring
  have hpg_int : Integrable (fun z ↦ p s x (s + h) z * g z) := by
    refine (hp_int.const_mul M).mono'
      (hp_int.aestronglyMeasurable.mul hg_cont.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn z), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM z) (hp_nn z)
  have hpdiff_int : Integrable (fun z ↦ p s x (s + h) z * (g z - g x)) := by
    refine (hp_int.const_mul (2 * M)).mono'
      (hp_int.aestronglyMeasurable.mul (hg_cont.sub continuous_const).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn z), mul_comm (2 * M)]
    exact mul_le_mul_of_nonneg_left (hdiff_bdd z) (hp_nn z)
  have hrewrite : ((∫ z : ℝ, p s x (s + h) z * g z) - g x) / h =
      (1 / h) * ∫ z : ℝ, p s x (s + h) z * (g z - g x) := by
    have hsub : (∫ z : ℝ, p s x (s + h) z * g z) - g x =
        ∫ z : ℝ, p s x (s + h) z * (g z - g x) := by
      have hgx : g x = ∫ z : ℝ, p s x (s + h) z * g x := by
        rw [integral_mul_const, hnorm h hh_pos, one_mul]
      conv_lhs => rw [hgx]
      rw [← integral_sub hpg_int (hp_int.mul_const (g x))]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    rw [hsub, one_div, div_eq_inv_mul]
  have hsplit : ∫ z : ℝ, p s x (s + h) z * (g z - g x) =
      (∫ z in U, p s x (s + h) z * (g z - g x)) +
      (∫ z in Uᶜ, p s x (s + h) z * (g z - g x)) :=
    (integral_add_compl hU_meas hpdiff_int).symm
  -- Split the local integral on `U` using the Peano remainder
  let R : ℝ → ℝ := fun z ↦ g z - g x - g' x * (z - x) - (1 / 2) * g'' * (z - x) ^ 2
  have hR_cont : Continuous R := by
    change Continuous (fun z ↦ g z - g x - g' x * (z - x) - (1 / 2) * g'' * (z - x) ^ 2)
    fun_prop
  have hp_U : IntegrableOn (p s x (s + h)) U := hp_int.integrableOn
  have hm1_int : IntegrableOn (fun z ↦ (z - x) * p s x (s + h) z) U := by
    refine (hp_U.const_mul δ).mono'
      (((continuous_id.sub continuous_const).aestronglyMeasurable.restrict).mul
        hp_U.aestronglyMeasurable)
      ((ae_restrict_iff' hU_meas).2 (ae_of_all _ fun z hz ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn z)]
    exact mul_le_mul_of_nonneg_right (le_of_lt hz) (hp_nn z)
  have hm2_int : IntegrableOn (fun z ↦ (z - x) ^ 2 * p s x (s + h) z) U := by
    refine (hp_U.const_mul (δ ^ 2)).mono'
      ((((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable.restrict).mul
        hp_U.aestronglyMeasurable)
      ((ae_restrict_iff' hU_meas).2 (ae_of_all _ fun z hz ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hp_nn z)]
    have hsq : (z - x) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (z - x), hδ]) (le_of_lt hz)
    exact mul_le_mul_of_nonneg_right hsq (hp_nn z)
  have hR_int : IntegrableOn (fun z ↦ p s x (s + h) z * R z) U := by
    refine (hm2_int.const_mul ε').mono'
      (hp_U.aestronglyMeasurable.mul hR_cont.aestronglyMeasurable.restrict)
      ((ae_restrict_iff' hU_meas).2 (ae_of_all _ fun z hz ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn z)]
    have hRle : |R z| ≤ ε' * (z - x) ^ 2 := htaylor z hz
    calc p s x (s + h) z * |R z|
        ≤ p s x (s + h) z * (ε' * (z - x) ^ 2) := mul_le_mul_of_nonneg_left hRle (hp_nn z)
      _ = ε' * ((z - x) ^ 2 * p s x (s + h) z) := by ring
  have hU_eq : ∫ z in U, p s x (s + h) z * (g z - g x) =
      g' x * (∫ z in U, (z - x) * p s x (s + h) z) +
      ((1 / 2) * g'') * (∫ z in U, (z - x) ^ 2 * p s x (s + h) z) +
      ∫ z in U, p s x (s + h) z * R z := by
    have hfun : ∀ z, p s x (s + h) z * (g z - g x) =
        g' x * ((z - x) * p s x (s + h) z) +
        ((1 / 2) * g'') * ((z - x) ^ 2 * p s x (s + h) z) +
        p s x (s + h) z * R z := fun z ↦ by
      simp only [R]; ring
    simp_rw [hfun]
    have h12 : IntegrableOn
        (fun z ↦ g' x * ((z - x) * p s x (s + h) z) +
          (1 / 2) * g'' * ((z - x) ^ 2 * p s x (s + h) z)) U :=
      (hm1_int.const_mul (g' x)).add (hm2_int.const_mul ((1 / 2) * g''))
    rw [integral_add h12 hR_int,
      integral_add (hm1_int.const_mul (g' x)) (hm2_int.const_mul ((1 / 2) * g'')),
      integral_const_mul, integral_const_mul]
  -- Bound the tail integral
  have htail_bound : |(1 / h) * ∫ z in Uᶜ, p s x (s + h) z * (g z - g x)| ≤
      (2 * M) * ((1 / h) * ∫ z in Uᶜ, p s x (s + h) z) := by
    rw [abs_mul, abs_of_nonneg (one_div_nonneg.2 hh_pos.le)]
    have h1 : |∫ z in Uᶜ, p s x (s + h) z * (g z - g x)| ≤
        ∫ z in Uᶜ, (2 * M) * p s x (s + h) z := by
      calc |∫ z in Uᶜ, p s x (s + h) z * (g z - g x)|
          ≤ ∫ z in Uᶜ, |p s x (s + h) z * (g z - g x)| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun z ↦ p s x (s + h) z * (g z - g x))
        _ ≤ ∫ z in Uᶜ, (2 * M) * p s x (s + h) z := by
            refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ abs_nonneg _)
              (hp_int.integrableOn.const_mul (2 * M)) (ae_of_all _ fun z ↦ ?_)
            dsimp only
            rw [abs_mul, abs_of_nonneg (hp_nn z), mul_comm (2 * M)]
            exact mul_le_mul_of_nonneg_left (hdiff_bdd z) (hp_nn z)
    rw [integral_const_mul] at h1
    calc (1 / h) * |∫ z in Uᶜ, p s x (s + h) z * (g z - g x)|
        ≤ (1 / h) * ((2 * M) * ∫ z in Uᶜ, p s x (s + h) z) :=
          mul_le_mul_of_nonneg_left h1 (one_div_nonneg.2 hh_pos.le)
      _ = (2 * M) * ((1 / h) * ∫ z in Uᶜ, p s x (s + h) z) := by ring
  -- Bound the Peano remainder integral
  have hR_bound : |(1 / h) * ∫ z in U, p s x (s + h) z * R z| ≤ ε / 4 := by
    rw [abs_mul, abs_of_nonneg (one_div_nonneg.2 hh_pos.le)]
    have h1 : |∫ z in U, p s x (s + h) z * R z| ≤
        ε' * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z := by
      calc |∫ z in U, p s x (s + h) z * R z|
          ≤ ∫ z in U, |p s x (s + h) z * R z| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun z ↦ p s x (s + h) z * R z)
        _ ≤ ∫ z in U, ε' * ((z - x) ^ 2 * p s x (s + h) z) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ abs_nonneg _)
              (hm2_int.const_mul ε') ((ae_restrict_iff' hU_meas).2 (ae_of_all _ fun z hz ↦ ?_))
            dsimp only
            rw [abs_mul, abs_of_nonneg (hp_nn z)]
            calc p s x (s + h) z * |R z|
                ≤ p s x (s + h) z * (ε' * (z - x) ^ 2) :=
                  mul_le_mul_of_nonneg_left (htaylor z hz) (hp_nn z)
              _ = ε' * ((z - x) ^ 2 * p s x (s + h) z) := by ring
        _ = ε' * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z := integral_const_mul _ _
    calc (1 / h) * |∫ z in U, p s x (s + h) z * R z|
        ≤ (1 / h) * (ε' * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z) :=
          mul_le_mul_of_nonneg_left h1 (one_div_nonneg.2 hh_pos.le)
      _ = ε' * ((1 / h) * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z) := by ring
      _ ≤ ε' * (|b s x| + 1) := mul_le_mul_of_nonneg_left hm2_h hε'.le
      _ = ε / 4 := by
          have hpos : |b s x| + 1 ≠ 0 := by positivity
          rw [hε'_def]
          field_simp [hpos]
  -- Combine all four terms
  rw [Real.dist_eq, hrewrite, hsplit, mul_add, hU_eq]
  have hdecomp :
      (1 / h) * ((g' x * (∫ z in U, (z - x) * p s x (s + h) z) +
          (1 / 2) * g'' * (∫ z in U, (z - x) ^ 2 * p s x (s + h) z)) +
          (∫ z in U, p s x (s + h) z * R z)) +
        (1 / h) * (∫ z in Uᶜ, p s x (s + h) z * (g z - g x)) -
        (a s x * g' x + (1 / 2) * b s x * g'') =
      (g' x * ((1 / h) * (∫ z in U, (z - x) * p s x (s + h) z)) - a s x * g' x) +
      (((1 / 2) * g'') * ((1 / h) * (∫ z in U, (z - x) ^ 2 * p s x (s + h) z)) -
          (1 / 2) * b s x * g'') +
      (1 / h) * (∫ z in U, p s x (s + h) z * R z) +
      (1 / h) * (∫ z in Uᶜ, p s x (s + h) z * (g z - g x)) := by ring
  rw [hdecomp]
  have htri1 := abs_add_le
    ((g' x * ((1 / h) * ∫ z in U, (z - x) * p s x (s + h) z) - a s x * g' x) +
      ((1 / 2 * g'') * ((1 / h) * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z) -
        1 / 2 * b s x * g'') +
      (1 / h) * ∫ z in U, p s x (s + h) z * R z)
    ((1 / h) * ∫ z in Uᶜ, p s x (s + h) z * (g z - g x))
  have htri2 := abs_add_le
    ((g' x * ((1 / h) * ∫ z in U, (z - x) * p s x (s + h) z) - a s x * g' x) +
      ((1 / 2 * g'') * ((1 / h) * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z) -
        1 / 2 * b s x * g''))
    ((1 / h) * ∫ z in U, p s x (s + h) z * R z)
  have htri3 := abs_add_le
    (g' x * ((1 / h) * ∫ z in U, (z - x) * p s x (s + h) z) - a s x * g' x)
    ((1 / 2 * g'') * ((1 / h) * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z) -
      1 / 2 * b s x * g'')
  linarith

/-- **Kolmogorov's backward parabolic PDE** (time-homogeneous form, Chapter IV, First Differential
Equation): if `u` satisfies the semigroup step `u (t + h) x = ∫ z, p 0 x h z * u t z` for `h > 0`
(for example `u τ ξ = p 0 ξ τ y` by Chapman–Kolmogorov, or `u τ ξ = ∫ y, p 0 ξ τ y * φ y` by
Fubini), and `u t` is bounded, continuous, and twice differentiable at `x`, then
`∂_t⁺ u(t, x) = a(0, x) ∂_x u(t, x) + (1 / 2) b(0, x) ∂_{xx} u(t, x)`. -/
theorem kolmogorov_backward_pde {p : ℝ → ℝ → ℝ → ℝ → ℝ} {a b : ℝ → ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {u_x : ℝ → ℝ} {u_xx t x : ℝ}
    (hp : IsTransitionDensity p)
    (hmom : IsDiffusionMoments p a b 0 x)
    (hsemi : ∀ h, 0 < h → u (t + h) x = ∫ z : ℝ, p 0 x h z * u t z)
    (hu_cont : Continuous (u t))
    (hu_bdd : ∃ M : ℝ, ∀ z, |u t z| ≤ M)
    (hu_x : ∀ᶠ z in 𝓝 x, HasDerivAt (u t) (u_x z) z)
    (hu_xx : HasDerivAt u_x u_xx x) :
    HasDerivWithinAt (fun τ ↦ u τ x) (a 0 x * u_x x + (1 / 2) * b 0 x * u_xx) (Set.Ici t) t := by
  have hlim := diffusion_generator_limit
    (fun h hh ↦ hp.1 0 (0 + h) (by linarith) x)
    (fun h hh ↦ hp.2.1 0 (0 + h) (by linarith) x)
    (fun h hh ↦ hp.2.2.1 0 (0 + h) (by linarith) x)
    hmom hu_cont hu_bdd hu_x hu_xx
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hshift : Tendsto (fun τ ↦ τ - t) (𝓝[Set.Ici t \ {t}] t) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Tendsto (fun τ ↦ τ - t) (𝓝 t) (𝓝 (t - t)) :=
        (continuous_id.sub continuous_const).continuousAt.tendsto
      rw [sub_self] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact sub_pos.2 (lt_of_le_of_ne hτ.1 (Ne.symm hτ.2))
  refine (hlim.comp hshift).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hpos : 0 < τ - t := sub_pos.2 (lt_of_le_of_ne hτ.1 (Ne.symm hτ.2))
  simp only [Function.comp_apply, slope_def_field, zero_add]
  rw [← hsemi (τ - t) hpos, add_sub_cancel]

/-- **Kolmogorov's backward parabolic PDE** (time-inhomogeneous form, Chapter IV, First Differential
Equation): given `s < t`, a transition density `p` with diffusion moments `(a, b)` at `(s, x)`, and
`u` satisfying the backward Chapman–Kolmogorov relation
`u s x = ∫ z, p s x (s + h) z * u (s + h) z` for `0 < h < t - s` (e.g., `u r ξ = p r ξ t y`),
if `u` is uniformly bounded and continuous in space, twice differentiable in space near `(s⁺, x)`
with `u_x(r, x) → u_x(s, x)` as `r → s⁺` and `u_xx(r, z) → u_xx(s, x)` as `(r, z) → (s⁺, x)`,
then the right backward time derivative satisfies
`∂_s⁺ u(s, x) = -(a(s, x) u_x(s, x) + (1 / 2) b(s, x) u_xx(s, x))`. -/
theorem kolmogorov_backward_pde_inhomogeneous {p : ℝ → ℝ → ℝ → ℝ → ℝ} {a b : ℝ → ℝ → ℝ}
    {u u_x u_xx : ℝ → ℝ → ℝ} {s t x : ℝ} (hst : s < t)
    (hp : IsTransitionDensity p)
    (hmom : IsDiffusionMoments p a b s x)
    (hck : ∀ h, 0 < h → s + h < t → u s x = ∫ z : ℝ, p s x (s + h) z * u (s + h) z)
    (hu_cont : ∀ r, s < r → r < t → Continuous (u r))
    (hu_bdd : ∃ M : ℝ, ∀ r, s < r → r < t → ∀ z, |u r z| ≤ M)
    (hdiff : ∃ η > 0, ∃ δ₀ > 0, ∀ r, s < r → r < s + η → ∀ w, |w - x| < δ₀ →
      HasDerivAt (u r) (u_x r w) w ∧ HasDerivAt (u_x r) (u_xx r w) w)
    (hux_lim : Tendsto (fun r ↦ u_x r x) (𝓝[>] s) (𝓝 (u_x s x)))
    (huxx_lim : Tendsto (Function.uncurry u_xx) (𝓝[>] s ×ˢ 𝓝 x) (𝓝 (u_xx s x))) :
    HasDerivWithinAt (fun r ↦ u r x)
      (-(a s x * u_x s x + (1 / 2) * b s x * u_xx s x)) (Set.Ici s) s := by
  obtain ⟨M, hM⟩ := hu_bdd
  have hM0 : 0 ≤ M := by
    have hmid : s < (s + t) / 2 ∧ (s + t) / 2 < t := ⟨by linarith, by linarith⟩
    exact le_trans (abs_nonneg (u ((s + t) / 2) x)) (hM _ hmid.1 hmid.2 x)
  obtain ⟨η₀, hη₀, δ₀, hδ₀, hdiff₀⟩ := hdiff
  -- First prove the right-difference-quotient limit as `h → 0⁺`
  have hlim : Tendsto (fun h ↦ (u (s + h) x - u s x) / h) (𝓝[>] (0 : ℝ))
      (𝓝 (-(a s x * u_x s x + (1 / 2) * b s x * u_xx s x))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set ε' : ℝ := ε / (4 * (|b s x| + 1)) with hε'_def
    have hε' : 0 < ε' := div_pos hε (by positivity)
    -- Extract small `η₁, δ₁` from continuity of `u_xx` at `(s⁺, x)`
    have huxx_ev := Metric.tendsto_nhds.1 huxx_lim ε' hε'
    rw [Filter.eventually_prod_iff] at huxx_ev
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := huxx_ev
    obtain ⟨δ₁, hδ₁, hQ_ball⟩ := Metric.eventually_nhds_iff.1 hQ
    have hadd_tendsto : Tendsto (fun h : ℝ ↦ s + h) (𝓝[>] 0) (𝓝[>] s) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((continuous_const_add s).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact lt_add_of_pos_right s hh
    have hP_shift : ∀ᶠ h in 𝓝[>] (0 : ℝ), P (s + h) := hadd_tendsto.eventually hP
    set δ : ℝ := min δ₀ δ₁ with hδ_def
    have hδ : 0 < δ := lt_min hδ₀ hδ₁
    set U : Set ℝ := {z : ℝ | |z - x| < δ} with hU_def
    have hU_meas : MeasurableSet U :=
      (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const)
        |>.measurableSet
    have hU_compl : Uᶜ = {z : ℝ | δ ≤ |z - x|} := by
      ext z; simp [U, not_lt]
    obtain ⟨htail, hm1, hm2⟩ := hmom δ hδ
    have hux_shift : Tendsto (fun h ↦ u_x (s + h) x) (𝓝[>] 0) (𝓝 (u_x s x)) :=
      hux_lim.comp hadd_tendsto
    have hterm1 : Tendsto
        (fun h ↦ u_x (s + h) x * ((1 / h) * ∫ z in U, (z - x) * p s x (s + h) z))
        (𝓝[>] 0) (𝓝 (u_x s x * a s x)) := hux_shift.mul hm1
    have hterm2 : Tendsto
        (fun h ↦ ((1 / 2) * u_xx s x) * ((1 / h) * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z))
        (𝓝[>] 0) (𝓝 (((1 / 2) * u_xx s x) * b s x)) := hm2.const_mul ((1 / 2) * u_xx s x)
    have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), s + h < t ∧ h < η₀ := by
      have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < t - s :=
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hst))
      have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < η₀ :=
        nhdsWithin_le_nhds (Iio_mem_nhds hη₀)
      filter_upwards [h1, h2] with h h1 h2
      exact ⟨by linarith, h2⟩
    have htail_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        (2 * M) * ((1 / h) * ∫ z in Uᶜ, p s x (s + h) z) < ε / 4 := by
      have hlim0 : Tendsto (fun h ↦ (2 * M) * ((1 / h) * ∫ z in Uᶜ, p s x (s + h) z))
          (𝓝[>] 0) (𝓝 0) := by
        simpa [hU_compl] using htail.const_mul (2 * M)
      filter_upwards [Metric.tendsto_nhds.1 hlim0 (ε / 4) (by linarith)] with h hh
      rw [Real.dist_eq, sub_zero] at hh
      exact lt_of_le_of_lt (le_abs_self _) hh
    have h1_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        |u_x (s + h) x * ((1 / h) * ∫ z in U, (z - x) * p s x (s + h) z) -
          a s x * u_x s x| < ε / 4 := by
      filter_upwards [Metric.tendsto_nhds.1 hterm1 (ε / 4) (by linarith)] with h hh
      rw [Real.dist_eq, mul_comm (u_x s x) (a s x)] at hh
      exact hh
    have h2_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        |((1 / 2) * u_xx s x) * ((1 / h) * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z) -
          (1 / 2) * b s x * u_xx s x| < ε / 4 := by
      filter_upwards [Metric.tendsto_nhds.1 hterm2 (ε / 4) (by linarith)] with h hh
      rw [Real.dist_eq, show (1 / 2) * u_xx s x * b s x = (1 / 2) * b s x * u_xx s x by ring] at hh
      exact hh
    have hm2_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        (1 / h) * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z ≤ |b s x| + 1 := by
      filter_upwards [Metric.tendsto_nhds.1 hm2 1 zero_lt_one] with h hh
      rw [Real.dist_eq] at hh
      linarith [(abs_sub_lt_iff.1 hh).1, le_abs_self (b s x)]
    filter_upwards [self_mem_nhdsWithin, hsmall, hP_shift, htail_ev, h1_ev, h2_ev, hm2_ev] with
      h hh ⟨hsht, hhη⟩ hPh htail_h h1_h h2_h hm2_h
    have hh_pos : 0 < h := hh
    have hsh : s < s + h := lt_add_of_pos_right s hh_pos
    have hp_int : Integrable (p s x (s + h)) := hp.2.1 s (s + h) hsh x
    have hp_nn : ∀ z, 0 ≤ p s x (s + h) z := hp.1 s (s + h) hsh x
    have hp_norm : ∫ z : ℝ, p s x (s + h) z = 1 := hp.2.2.1 s (s + h) hsh x
    have hu_h_cont : Continuous (u (s + h)) := hu_cont (s + h) hsh hsht
    have hu_h_bdd : ∀ z, |u (s + h) z| ≤ M := hM (s + h) hsh hsht
    have hdiff_bdd : ∀ z, |u (s + h) z - u (s + h) x| ≤ 2 * M := fun z ↦
      calc |u (s + h) z - u (s + h) x| ≤ |u (s + h) z| + |u (s + h) x| := abs_sub _ _
        _ ≤ M + M := add_le_add (hu_h_bdd z) (hu_h_bdd x)
        _ = 2 * M := by ring
    -- Uniform Taylor bound for `u (s + h)` on `U`
    have htaylor_h : ∀ z, |z - x| < δ →
        |u (s + h) z - u (s + h) x - u_x (s + h) x * (z - x) -
          (1 / 2) * u_xx s x * (z - x) ^ 2| ≤ ε' * (z - x) ^ 2 := by
      intro z hz
      refine taylor_uniform_second hε'.le
        (fun w hw ↦ (hdiff₀ (s + h) hsh (by linarith) w (lt_of_lt_of_le hw (min_le_left _ _))).1)
        (fun w hw ↦ (hdiff₀ (s + h) hsh (by linarith) w (lt_of_lt_of_le hw (min_le_left _ _))).2)
        (fun w hw ↦ ?_) hz
      have hw1 : dist w x < δ₁ := by
        simpa [Real.dist_eq] using lt_of_lt_of_le hw (min_le_right _ _)
      have hlt := hPQ hPh (hQ_ball hw1)
      simpa [Function.uncurry, Real.dist_eq] using hlt.le
    have hpu_int : Integrable (fun z ↦ p s x (s + h) z * u (s + h) z) := by
      refine (hp_int.const_mul M).mono'
        (hp_int.aestronglyMeasurable.mul hu_h_cont.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn z), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hu_h_bdd z) (hp_nn z)
    have hpdiff_int : Integrable (fun z ↦ p s x (s + h) z * (u (s + h) z - u (s + h) x)) := by
      refine (hp_int.const_mul (2 * M)).mono'
        (hp_int.aestronglyMeasurable.mul (hu_h_cont.sub continuous_const).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn z), mul_comm (2 * M)]
      exact mul_le_mul_of_nonneg_left (hdiff_bdd z) (hp_nn z)
    have hrewrite : (u (s + h) x - u s x) / h =
        -((1 / h) * ∫ z : ℝ, p s x (s + h) z * (u (s + h) z - u (s + h) x)) := by
      have hsub : u s x - u (s + h) x =
          ∫ z : ℝ, p s x (s + h) z * (u (s + h) z - u (s + h) x) := by
        rw [hck h hh_pos hsht]
        have hux : u (s + h) x = ∫ z : ℝ, p s x (s + h) z * u (s + h) x := by
          rw [integral_mul_const, hp_norm, one_mul]
        conv_lhs => rw [hux]
        rw [← integral_sub hpu_int (hp_int.mul_const (u (s + h) x))]
        exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
      rw [← hsub]
      ring
    have hsplit : ∫ z : ℝ, p s x (s + h) z * (u (s + h) z - u (s + h) x) =
        (∫ z in U, p s x (s + h) z * (u (s + h) z - u (s + h) x)) +
        (∫ z in Uᶜ, p s x (s + h) z * (u (s + h) z - u (s + h) x)) :=
      (integral_add_compl hU_meas hpdiff_int).symm
    let R : ℝ → ℝ := fun z ↦
      u (s + h) z - u (s + h) x - u_x (s + h) x * (z - x) - (1 / 2) * u_xx s x * (z - x) ^ 2
    have hR_cont : Continuous R := by
      change Continuous (fun z ↦
        u (s + h) z - u (s + h) x - u_x (s + h) x * (z - x) - (1 / 2) * u_xx s x * (z - x) ^ 2)
      fun_prop
    have hp_U : IntegrableOn (p s x (s + h)) U := hp_int.integrableOn
    have hm1_int : IntegrableOn (fun z ↦ (z - x) * p s x (s + h) z) U := by
      refine (hp_U.const_mul δ).mono'
        (((continuous_id.sub continuous_const).aestronglyMeasurable.restrict).mul
          hp_U.aestronglyMeasurable)
        ((ae_restrict_iff' hU_meas).2 (ae_of_all _ fun z hz ↦ ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn z)]
      exact mul_le_mul_of_nonneg_right (le_of_lt hz) (hp_nn z)
    have hm2_int : IntegrableOn (fun z ↦ (z - x) ^ 2 * p s x (s + h) z) U := by
      refine (hp_U.const_mul (δ ^ 2)).mono'
        ((((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable.restrict).mul
          hp_U.aestronglyMeasurable)
        ((ae_restrict_iff' hU_meas).2 (ae_of_all _ fun z hz ↦ ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hp_nn z)]
      have hsq : (z - x) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (z - x), hδ]) (le_of_lt hz)
      exact mul_le_mul_of_nonneg_right hsq (hp_nn z)
    have hR_int : IntegrableOn (fun z ↦ p s x (s + h) z * R z) U := by
      refine (hm2_int.const_mul ε').mono'
        (hp_U.aestronglyMeasurable.mul hR_cont.aestronglyMeasurable.restrict)
        ((ae_restrict_iff' hU_meas).2 (ae_of_all _ fun z hz ↦ ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn z)]
      calc p s x (s + h) z * |R z|
          ≤ p s x (s + h) z * (ε' * (z - x) ^ 2) :=
            mul_le_mul_of_nonneg_left (htaylor_h z hz) (hp_nn z)
        _ = ε' * ((z - x) ^ 2 * p s x (s + h) z) := by ring
    have hU_eq : ∫ z in U, p s x (s + h) z * (u (s + h) z - u (s + h) x) =
        u_x (s + h) x * (∫ z in U, (z - x) * p s x (s + h) z) +
        ((1 / 2) * u_xx s x) * (∫ z in U, (z - x) ^ 2 * p s x (s + h) z) +
        ∫ z in U, p s x (s + h) z * R z := by
      have hfun : ∀ z, p s x (s + h) z * (u (s + h) z - u (s + h) x) =
          u_x (s + h) x * ((z - x) * p s x (s + h) z) +
          ((1 / 2) * u_xx s x) * ((z - x) ^ 2 * p s x (s + h) z) +
          p s x (s + h) z * R z := fun z ↦ by
        simp only [R]; ring
      simp_rw [hfun]
      have h12 : IntegrableOn
          (fun z ↦ u_x (s + h) x * ((z - x) * p s x (s + h) z) +
            (1 / 2) * u_xx s x * ((z - x) ^ 2 * p s x (s + h) z)) U :=
        (hm1_int.const_mul (u_x (s + h) x)).add (hm2_int.const_mul ((1 / 2) * u_xx s x))
      rw [integral_add h12 hR_int,
        integral_add (hm1_int.const_mul (u_x (s + h) x)) (hm2_int.const_mul ((1 / 2) * u_xx s x)),
        integral_const_mul, integral_const_mul]
    have htail_bound : |(1 / h) * ∫ z in Uᶜ, p s x (s + h) z * (u (s + h) z - u (s + h) x)| ≤
        (2 * M) * ((1 / h) * ∫ z in Uᶜ, p s x (s + h) z) := by
      rw [abs_mul, abs_of_nonneg (one_div_nonneg.2 hh_pos.le)]
      have h1 : |∫ z in Uᶜ, p s x (s + h) z * (u (s + h) z - u (s + h) x)| ≤
          ∫ z in Uᶜ, (2 * M) * p s x (s + h) z := by
        calc |∫ z in Uᶜ, p s x (s + h) z * (u (s + h) z - u (s + h) x)|
            ≤ ∫ z in Uᶜ, |p s x (s + h) z * (u (s + h) z - u (s + h) x)| := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun z ↦ p s x (s + h) z * (u (s + h) z - u (s + h) x))
          _ ≤ ∫ z in Uᶜ, (2 * M) * p s x (s + h) z := by
              refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ abs_nonneg _)
                (hp_int.integrableOn.const_mul (2 * M)) (ae_of_all _ fun z ↦ ?_)
              dsimp only
              rw [abs_mul, abs_of_nonneg (hp_nn z), mul_comm (2 * M)]
              exact mul_le_mul_of_nonneg_left (hdiff_bdd z) (hp_nn z)
      rw [integral_const_mul] at h1
      calc (1 / h) * |∫ z in Uᶜ, p s x (s + h) z * (u (s + h) z - u (s + h) x)|
          ≤ (1 / h) * ((2 * M) * ∫ z in Uᶜ, p s x (s + h) z) :=
            mul_le_mul_of_nonneg_left h1 (one_div_nonneg.2 hh_pos.le)
        _ = (2 * M) * ((1 / h) * ∫ z in Uᶜ, p s x (s + h) z) := by ring
    have hR_bound : |(1 / h) * ∫ z in U, p s x (s + h) z * R z| ≤ ε / 4 := by
      rw [abs_mul, abs_of_nonneg (one_div_nonneg.2 hh_pos.le)]
      have h1 : |∫ z in U, p s x (s + h) z * R z| ≤
          ε' * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z := by
        calc |∫ z in U, p s x (s + h) z * R z|
            ≤ ∫ z in U, |p s x (s + h) z * R z| := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun z ↦ p s x (s + h) z * R z)
          _ ≤ ∫ z in U, ε' * ((z - x) ^ 2 * p s x (s + h) z) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ abs_nonneg _)
                (hm2_int.const_mul ε') ((ae_restrict_iff' hU_meas).2 (ae_of_all _ fun z hz ↦ ?_))
              dsimp only
              rw [abs_mul, abs_of_nonneg (hp_nn z)]
              calc p s x (s + h) z * |R z|
                  ≤ p s x (s + h) z * (ε' * (z - x) ^ 2) :=
                    mul_le_mul_of_nonneg_left (htaylor_h z hz) (hp_nn z)
                _ = ε' * ((z - x) ^ 2 * p s x (s + h) z) := by ring
          _ = ε' * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z := integral_const_mul _ _
      calc (1 / h) * |∫ z in U, p s x (s + h) z * R z|
          ≤ (1 / h) * (ε' * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z) :=
            mul_le_mul_of_nonneg_left h1 (one_div_nonneg.2 hh_pos.le)
        _ = ε' * ((1 / h) * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z) := by ring
        _ ≤ ε' * (|b s x| + 1) := mul_le_mul_of_nonneg_left hm2_h hε'.le
        _ = ε / 4 := by
            have hpos : |b s x| + 1 ≠ 0 := by positivity
            rw [hε'_def]
            field_simp [hpos]
    rw [Real.dist_eq, hrewrite, hsplit, mul_add, hU_eq]
    have hneg_abs : ∀ A B : ℝ, |-A - -B| = |A - B| := fun A B ↦ by
      rw [show -A - -B = -(A - B) by ring, abs_neg]
    rw [hneg_abs]
    have hdecomp :
        (1 / h) * ((u_x (s + h) x * (∫ z in U, (z - x) * p s x (s + h) z) +
            (1 / 2) * u_xx s x * (∫ z in U, (z - x) ^ 2 * p s x (s + h) z)) +
            (∫ z in U, p s x (s + h) z * R z)) +
          (1 / h) * (∫ z in Uᶜ, p s x (s + h) z * (u (s + h) z - u (s + h) x)) -
          (a s x * u_x s x + (1 / 2) * b s x * u_xx s x) =
        (u_x (s + h) x * ((1 / h) * (∫ z in U, (z - x) * p s x (s + h) z)) -
            a s x * u_x s x) +
        (((1 / 2) * u_xx s x) * ((1 / h) * (∫ z in U, (z - x) ^ 2 * p s x (s + h) z)) -
            (1 / 2) * b s x * u_xx s x) +
        (1 / h) * (∫ z in U, p s x (s + h) z * R z) +
        (1 / h) * (∫ z in Uᶜ, p s x (s + h) z * (u (s + h) z - u (s + h) x)) := by ring
    rw [hdecomp]
    have htri1 := abs_add_le
      ((u_x (s + h) x * ((1 / h) * ∫ z in U, (z - x) * p s x (s + h) z) - a s x * u_x s x) +
        ((1 / 2 * u_xx s x) * ((1 / h) * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z) -
          1 / 2 * b s x * u_xx s x) +
        (1 / h) * ∫ z in U, p s x (s + h) z * R z)
      ((1 / h) * ∫ z in Uᶜ, p s x (s + h) z * (u (s + h) z - u (s + h) x))
    have htri2 := abs_add_le
      ((u_x (s + h) x * ((1 / h) * ∫ z in U, (z - x) * p s x (s + h) z) - a s x * u_x s x) +
        ((1 / 2 * u_xx s x) * ((1 / h) * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z) -
          1 / 2 * b s x * u_xx s x))
      ((1 / h) * ∫ z in U, p s x (s + h) z * R z)
    have htri3 := abs_add_le
      (u_x (s + h) x * ((1 / h) * ∫ z in U, (z - x) * p s x (s + h) z) - a s x * u_x s x)
      ((1 / 2 * u_xx s x) * ((1 / h) * ∫ z in U, (z - x) ^ 2 * p s x (s + h) z) -
        1 / 2 * b s x * u_xx s x)
    linarith
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hshift : Tendsto (fun r ↦ r - s) (𝓝[Set.Ici s \ {s}] s) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Tendsto (fun r ↦ r - s) (𝓝 s) (𝓝 (s - s)) :=
        (continuous_id.sub continuous_const).continuousAt.tendsto
      rw [sub_self] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.2 (lt_of_le_of_ne hr.1 (Ne.symm hr.2))
  refine (hlim.comp hshift).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  simp [slope_def_field]

/-- **Kolmogorov's backward parabolic PDE** (equational form): if in addition `r ↦ u r x` is
differentiable at `s` with derivative `u_s`, then
`u_s + a(s, x) u_x(s, x) + (1 / 2) b(s, x) u_xx(s, x) = 0`. -/
theorem kolmogorov_backward_pde_inhomogeneous_eq_zero {p : ℝ → ℝ → ℝ → ℝ → ℝ} {a b : ℝ → ℝ → ℝ}
    {u u_x u_xx : ℝ → ℝ → ℝ} {s t x u_s : ℝ} (hst : s < t)
    (hp : IsTransitionDensity p)
    (hmom : IsDiffusionMoments p a b s x)
    (hck : ∀ h, 0 < h → s + h < t → u s x = ∫ z : ℝ, p s x (s + h) z * u (s + h) z)
    (hu_cont : ∀ r, s < r → r < t → Continuous (u r))
    (hu_bdd : ∃ M : ℝ, ∀ r, s < r → r < t → ∀ z, |u r z| ≤ M)
    (hdiff : ∃ η > 0, ∃ δ₀ > 0, ∀ r, s < r → r < s + η → ∀ w, |w - x| < δ₀ →
      HasDerivAt (u r) (u_x r w) w ∧ HasDerivAt (u_x r) (u_xx r w) w)
    (hux_lim : Tendsto (fun r ↦ u_x r x) (𝓝[>] s) (𝓝 (u_x s x)))
    (huxx_lim : Tendsto (Function.uncurry u_xx) (𝓝[>] s ×ˢ 𝓝 x) (𝓝 (u_xx s x)))
    (hus : HasDerivAt (fun r ↦ u r x) u_s s) :
    u_s + a s x * u_x s x + (1 / 2) * b s x * u_xx s x = 0 := by
  have hback := kolmogorov_backward_pde_inhomogeneous hst hp hmom hck hu_cont hu_bdd hdiff
    hux_lim huxx_lim
  have heq : u_s = -(a s x * u_x s x + (1 / 2) * b s x * u_xx s x) := by
    rw [← hus.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici s),
      hback.derivWithin (uniqueDiffWithinAt_Ici s)]
  linarith

end DiffusionBackward

/-! ## Section 10: Kolmogorov forward (Fokker–Planck) parabolic PDE (Chapter IV) -/

section DiffusionForward

open MeasureTheory

/-- A compactly supported `C²` test function `φ` on `ℝ` with first derivative `φ'` and continuous
second derivative `φ''`, vanishing for `|y| ≥ R`. -/
def IsTestFunctionC2 (φ φ' φ'' : ℝ → ℝ) : Prop :=
  (∀ y, HasDerivAt φ (φ' y) y) ∧
  (∀ y, HasDerivAt φ' (φ'' y) y) ∧
  Continuous φ'' ∧
  ∃ R : ℝ, 0 < R ∧ ∀ y, R ≤ |y| → φ y = 0

/-- A compactly supported `C²` test function is continuous and bounded. -/
private lemma IsTestFunctionC2.continuous_and_bounded {φ φ' φ'' : ℝ → ℝ}
    (hφ : IsTestFunctionC2 φ φ' φ'') :
    Continuous φ ∧ ∃ M : ℝ, ∀ y, |φ y| ≤ M := by
  have hcont : Continuous φ := continuous_iff_continuousAt.2 fun y ↦ (hφ.1 y).continuousAt
  obtain ⟨R, hR, hsupp⟩ := hφ.2.2.2
  have hcomp : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨hcont, max M 0, fun y ↦ ?_⟩
  by_cases hy : |y| ≤ R
  · have hmem : y ∈ Set.Icc (-R) R := abs_le.1 hy
    exact le_trans (by simpa [Real.norm_eq_abs] using hM y hmem) (le_max_left M 0)
  · rw [hsupp y (le_of_not_ge hy), abs_zero]
    exact le_max_right M 0

/-- If `g` vanishes for `|y| ≥ R` and has derivative `g'` everywhere, then `g'` vanishes for
`|y| > R`. -/
private lemma deriv_eq_zero_of_eq_zero_outside {g g' : ℝ → ℝ} {R : ℝ}
    (hg : ∀ y, HasDerivAt g (g' y) y) (hsupp : ∀ y, R ≤ |y| → g y = 0)
    {y : ℝ} (hy : R < |y|) : g' y = 0 := by
  have hopen : IsOpen {z : ℝ | R < |z|} :=
    isOpen_lt continuous_const continuous_abs
  have hev : g =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact hsupp z hz.le
  have h0 : HasDerivAt g 0 y := (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
  exact (hg y).unique h0

/-- **Weak Kolmogorov forward (Fokker–Planck) identity** (Chapter IV, §15–§16): for `s < t`, a
transition density `p` with diffusion moments `(a, b)` at every `(t, y)`, and a compactly supported
`C²` test function `φ`, Chapman–Kolmogorov + Fubini + dominated convergence yield
`d/dt⁺ (∫ y, p s x t y * φ y) = ∫ y, p s x t y * (a t y * φ' y + (1 / 2) * b t y * φ'' y)`. -/
theorem kolmogorov_forward_weak {p : ℝ → ℝ → ℝ → ℝ → ℝ} {a b : ℝ → ℝ → ℝ}
    {φ φ' φ'' : ℝ → ℝ} {s t x : ℝ} (hst : s < t)
    (hp : IsTransitionDensity p)
    (hmom : ∀ y, IsDiffusionMoments p a b t y)
    (hφ : IsTestFunctionC2 φ φ' φ'')
    (hmeas : ∀ h, 0 < h →
      AEStronglyMeasurable (fun q : ℝ × ℝ ↦ p s x t q.1 * p t q.1 (t + h) q.2 * φ q.2)
        (volume.prod volume))
    (hdom : ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ y,
        |p s x t y * (((∫ z : ℝ, p t y (t + h) z * φ z) - φ y) / h)| ≤ bound y) :
    HasDerivWithinAt (fun τ ↦ ∫ y : ℝ, p s x τ y * φ y)
      (∫ y : ℝ, p s x t y * (a t y * φ' y + (1 / 2) * b t y * φ'' y)) (Set.Ici t) t := by
  obtain ⟨hφ_cont, M, hM⟩ := hφ.continuous_and_bounded
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (φ 0)) (hM 0)
  obtain ⟨bound, hbound_int, hbound_ev⟩ := hdom
  have hp_st_int : Integrable (p s x t) := hp.2.1 s t hst x
  have hp_st_nn : ∀ y, 0 ≤ p s x t y := hp.1 s t hst x
  have hpφ_int : Integrable (fun y ↦ p s x t y * φ y) := by
    refine (hp_st_int.const_mul M).mono'
      (hp_st_int.aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_st_nn y), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM y) (hp_st_nn y)
  -- For each `h > 0`, rewrite the difference quotient via Chapman–Kolmogorov + Fubini
  have hF_eq : ∀ h, 0 < h →
      ((∫ z : ℝ, p s x (t + h) z * φ z) - (∫ y : ℝ, p s x t y * φ y)) / h =
      ∫ y : ℝ, p s x t y * (((∫ z : ℝ, p t y (t + h) z * φ z) - φ y) / h) := by
    intro h hh
    have hth : t < t + h := lt_add_of_pos_right t hh
    have hprod_int : Integrable
        (Function.uncurry fun y z ↦ p s x t y * p t y (t + h) z * φ z) (volume.prod volume) := by
      have hmeas' : AEStronglyMeasurable
          (Function.uncurry fun y z ↦ p s x t y * p t y (t + h) z * φ z) (volume.prod volume) :=
        hmeas h hh
      rw [integrable_prod_iff hmeas']
      refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
      · have hp_y_int : Integrable (p t y (t + h)) := hp.2.1 t (t + h) hth y
        have hp_y_nn : ∀ z, 0 ≤ p t y (t + h) z := hp.1 t (t + h) hth y
        refine (hp_y_int.const_mul (p s x t y * M)).mono'
          ((hp_y_int.const_mul (p s x t y)).aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable)
          (ae_of_all _ fun z ↦ ?_)
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp_st_nn y),
          abs_of_nonneg (hp_y_nn z)]
        calc p s x t y * p t y (t + h) z * |φ z|
            ≤ p s x t y * p t y (t + h) z * M :=
              mul_le_mul_of_nonneg_left (hM z) (mul_nonneg (hp_st_nn y) (hp_y_nn z))
          _ = p s x t y * M * p t y (t + h) z := by ring
      · have hnorm_meas : AEStronglyMeasurable
            (fun y ↦ ∫ z : ℝ, ‖p s x t y * p t y (t + h) z * φ z‖) volume :=
          (hmeas h hh).norm.integral_prod_right'
        refine (hp_st_int.const_mul M).mono' hnorm_meas (ae_of_all _ fun y ↦ ?_)
        have hp_y_int : Integrable (p t y (t + h)) := hp.2.1 t (t + h) hth y
        have hp_y_nn : ∀ z, 0 ≤ p t y (t + h) z := hp.1 t (t + h) hth y
        have hle : ∫ z : ℝ, ‖p s x t y * p t y (t + h) z * φ z‖ ≤ M * p s x t y := by
          calc ∫ z : ℝ, ‖p s x t y * p t y (t + h) z * φ z‖
              ≤ ∫ z : ℝ, (M * p s x t y) * p t y (t + h) z := by
                refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ norm_nonneg _)
                  (hp_y_int.const_mul (M * p s x t y)) (ae_of_all _ fun z ↦ ?_)
                dsimp only
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp_st_nn y),
                  abs_of_nonneg (hp_y_nn z)]
                calc p s x t y * p t y (t + h) z * |φ z|
                    ≤ p s x t y * p t y (t + h) z * M :=
                      mul_le_mul_of_nonneg_left (hM z) (mul_nonneg (hp_st_nn y) (hp_y_nn z))
                  _ = M * p s x t y * p t y (t + h) z := by ring
            _ = M * p s x t y := by
                rw [integral_const_mul, hp.2.2.1 t (t + h) hth y, mul_one]
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z ↦ norm_nonneg _)]
        exact hle
    have hswap : ∫ z : ℝ, (∫ y : ℝ, p s x t y * p t y (t + h) z * φ z) =
        ∫ y : ℝ, (∫ z : ℝ, p s x t y * p t y (t + h) z * φ z) :=
      (integral_integral_swap hprod_int).symm
    have hlhs : ∫ z : ℝ, p s x (t + h) z * φ z =
        ∫ y : ℝ, p s x t y * ∫ z : ℝ, p t y (t + h) z * φ z := by
      have h1 : ∀ z, p s x (t + h) z * φ z = ∫ y : ℝ, p s x t y * p t y (t + h) z * φ z := by
        intro z
        rw [hp.2.2.2 s t (t + h) hst hth x z, ← integral_mul_const]
      have h2 : ∀ y, ∫ z : ℝ, p s x t y * p t y (t + h) z * φ z =
          p s x t y * ∫ z : ℝ, p t y (t + h) z * φ z := by
        intro y
        simp_rw [mul_assoc, integral_const_mul]
      simp_rw [h1, hswap, h2]
    have houter_int : Integrable (fun y ↦ p s x t y * ∫ z : ℝ, p t y (t + h) z * φ z) := by
      have hint_right := hprod_int.integral_prod_left
      refine hint_right.congr (ae_of_all _ fun y ↦ ?_)
      simp_rw [Function.uncurry, mul_assoc, integral_const_mul]
    rw [hlhs, ← integral_sub houter_int hpφ_int, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    ring
  -- Apply dominated convergence as `h → 0⁺`
  have hlim : Tendsto
      (fun h ↦ ∫ y : ℝ, p s x t y * (((∫ z : ℝ, p t y (t + h) z * φ z) - φ y) / h))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y : ℝ, p s x t y * (a t y * φ' y + (1 / 2) * b t y * φ'' y))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hmeas_y : AEStronglyMeasurable
          (fun y ↦ ∫ z : ℝ, p s x t y * p t y (t + h) z * φ z) volume :=
        (hmeas h hh).integral_prod_right'
      have hsub_meas : AEStronglyMeasurable
          (fun y ↦ ((∫ z : ℝ, p s x t y * p t y (t + h) z * φ z) - p s x t y * φ y) * h⁻¹)
          volume :=
        (hmeas_y.sub hpφ_int.aestronglyMeasurable).mul_const h⁻¹
      refine hsub_meas.congr (ae_of_all _ fun y ↦ ?_)
      simp_rw [mul_assoc, integral_const_mul, div_eq_mul_inv]
      ring
    · filter_upwards [hbound_ev] with h hh
      filter_upwards [hh] with y hy
      rwa [Real.norm_eq_abs]
    · refine ae_of_all _ fun y ↦ ?_
      have hgen := diffusion_generator_limit
        (fun h hh ↦ hp.1 t (t + h) (lt_add_of_pos_right t hh) y)
        (fun h hh ↦ hp.2.1 t (t + h) (lt_add_of_pos_right t hh) y)
        (fun h hh ↦ hp.2.2.1 t (t + h) (lt_add_of_pos_right t hh) y)
        (hmom y) hφ_cont ⟨M, hM⟩ (Eventually.of_forall hφ.1) (hφ.2.1 y)
      exact hgen.const_mul (p s x t y)
  -- Convert `h → 0⁺` limit to `HasDerivWithinAt` on `Ici t`
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hshift : Tendsto (fun τ ↦ τ - t) (𝓝[Set.Ici t \ {t}] t) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Tendsto (fun τ ↦ τ - t) (𝓝 t) (𝓝 (t - t)) :=
        (continuous_id.sub continuous_const).continuousAt.tendsto
      rw [sub_self] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact sub_pos.2 (lt_of_le_of_ne hτ.1 (Ne.symm hτ.2))
  refine (hlim.comp hshift).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hpos : 0 < τ - t := sub_pos.2 (lt_of_le_of_ne hτ.1 (Ne.symm hτ.2))
  simp only [Function.comp_apply, slope_def_field]
  rw [← hF_eq (τ - t) hpos, add_sub_cancel]

/-- Integration by parts on `ℝ` for a `C¹` function `f` and a compactly supported `C¹` function `g`:
`∫ y, f y * g' y = - ∫ y, f' y * g y`. -/
private lemma integral_mul_deriv_eq_neg_integral_deriv_mul {f f' g g' : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : Continuous f')
    (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : Continuous g')
    (hsupp : ∀ y, R ≤ |y| → g y = 0) :
    ∫ y : ℝ, f y * g' y = - ∫ y : ℝ, f' y * g y := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun y ↦ (hf y).continuousAt
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun y ↦ (hg y).continuousAt
  set A : ℝ := -(R + 1)
  set B : ℝ := R + 1
  have hAB : A ≤ B := by linarith
  have hg_out : ∀ y, y ∉ Set.Ioc A B → g y = 0 := fun y hy ↦ by
    apply hsupp
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
    rcases hy with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hg'_out : ∀ y, y ∉ Set.Ioc A B → g' y = 0 := fun y hy ↦ by
    apply deriv_eq_zero_of_eq_zero_outside hg hsupp
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
    rcases hy with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hfg'_eq : ∫ y : ℝ, f y * g' y = ∫ y in A..B, f y * g' y := by
    rw [intervalIntegral.integral_of_le hAB]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      simp [hg'_out y hy]).symm
  have hf'g_eq : ∫ y : ℝ, f' y * g y = ∫ y in A..B, f' y * g y := by
    rw [intervalIntegral.integral_of_le hAB]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      simp [hg_out y hy]).symm
  have hftc : ∫ y in A..B, (f' y * g y + f y * g' y) = f B * g B - f A * g A := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ f y * g y)
      (fun y _ ↦ ?_) ?_
    · exact (hf y).mul (hg y)
    · exact ((hf'.mul hg_cont).add (hf_cont.mul hg')).intervalIntegrable A B
  have hzero : f B * g B - f A * g A = 0 := by
    have hB : g B = 0 := hsupp B (by rw [abs_of_pos (by linarith)]; linarith)
    have hA : g A = 0 := hsupp A (by rw [abs_of_neg (by linarith)]; linarith)
    simp [hA, hB]
  rw [hzero] at hftc
  have hadd : ∫ y in A..B, (f' y * g y + f y * g' y) =
      (∫ y in A..B, f' y * g y) + ∫ y in A..B, f y * g' y :=
    intervalIntegral.integral_add (f := fun y ↦ f' y * g y) (g := fun y ↦ f y * g' y) (μ := volume)
      ((hf'.mul hg_cont).intervalIntegrable A B) ((hf_cont.mul hg').intervalIntegrable A B)
  rw [hfg'_eq, hf'g_eq]
  linarith

/-- **Kolmogorov's forward (Fokker–Planck) adjoint identity** (double integration by parts):
for any `C²_c` test function `φ`,
`∫ y, p y * (a y * φ' y + (1 / 2) * b y * φ'' y) = ∫ y, (-ap' y + (1 / 2) * bp'' y) * φ y`,
where `ap' = (a * p)'` and `bp'' = (b * p)''`. -/
theorem fokker_planck_integration_by_parts {p a b ap' bp' bp'' φ φ' φ'' : ℝ → ℝ}
    (hφ : IsTestFunctionC2 φ φ' φ'')
    (hap : ∀ y, HasDerivAt (fun z ↦ a z * p z) (ap' y) y)
    (hap'_cont : Continuous ap')
    (hbp : ∀ y, HasDerivAt (fun z ↦ b z * p z) (bp' y) y)
    (hbp' : ∀ y, HasDerivAt bp' (bp'' y) y)
    (hbp''_cont : Continuous bp'') :
    ∫ y : ℝ, p y * (a y * φ' y + (1 / 2) * b y * φ'' y) =
      ∫ y : ℝ, (-ap' y + (1 / 2) * bp'' y) * φ y := by
  obtain ⟨R, hR, hsupp⟩ := hφ.2.2.2
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.2 fun y ↦ (hφ.1 y).continuousAt
  have hφ'_cont : Continuous φ' := continuous_iff_continuousAt.2 fun y ↦ (hφ.2.1 y).continuousAt
  have hbp'_cont : Continuous bp' := continuous_iff_continuousAt.2 fun y ↦ (hbp' y).continuousAt
  have hφ'_supp : ∀ y, R + 1 ≤ |y| → φ' y = 0 := fun y hy ↦
    deriv_eq_zero_of_eq_zero_outside hφ.1 hsupp (by linarith)
  have hφ''_supp : ∀ y, R + 2 ≤ |y| → φ'' y = 0 := fun y hy ↦
    deriv_eq_zero_of_eq_zero_outside hφ.2.1 hφ'_supp (by linarith)
  have h1 : ∫ y : ℝ, (a y * p y) * φ' y = - ∫ y : ℝ, ap' y * φ y :=
    integral_mul_deriv_eq_neg_integral_deriv_mul hR hap hap'_cont hφ.1 hφ'_cont hsupp
  have h2 : ∫ y : ℝ, (b y * p y) * φ'' y = ∫ y : ℝ, bp'' y * φ y := by
    have hstep1 := integral_mul_deriv_eq_neg_integral_deriv_mul (R := R + 1) (by linarith)
      hbp hbp'_cont hφ.2.1 hφ.2.2.1 hφ'_supp
    have hstep2 := integral_mul_deriv_eq_neg_integral_deriv_mul hR
      hbp' hbp''_cont hφ.1 hφ'_cont hsupp
    linarith
  -- Compactly supported continuous functions are integrable on `ℝ`
  have hint_compact : ∀ (f : ℝ → ℝ), Continuous f → (∃ S > 0, ∀ y, S ≤ |y| → f y = 0) →
      Integrable f := fun f hf ⟨S, hS, hS_supp⟩ ↦ by
    refine (hf.integrableOn_Icc (a := -S) (b := S)).integrable_of_forall_notMem_eq_zero fun y hy ↦ ?_
    apply hS_supp
    simp only [Set.mem_Icc, not_and_or, not_le] at hy
    rcases hy with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hap_cont : Continuous (fun z ↦ a z * p z) :=
    continuous_iff_continuousAt.2 fun y ↦ (hap y).continuousAt
  have hbp_cont : Continuous (fun z ↦ b z * p z) :=
    continuous_iff_continuousAt.2 fun y ↦ (hbp y).continuousAt
  have hint1 : Integrable (fun y ↦ (a y * p y) * φ' y) :=
    hint_compact _ (hap_cont.mul hφ'_cont)
      ⟨R + 1, by linarith, fun y hy ↦ by simp [hφ'_supp y hy]⟩
  have hint2 : Integrable (fun y ↦ (1 / 2) * ((b y * p y) * φ'' y)) :=
    (hint_compact _ (hbp_cont.mul hφ.2.2.1)
      ⟨R + 2, by linarith, fun y hy ↦ by simp [hφ''_supp y hy]⟩).const_mul (1 / 2)
  have hint3 : Integrable (fun y ↦ -(ap' y * φ y)) :=
    (hint_compact _ (hap'_cont.mul hφ_cont) ⟨R, hR, fun y hy ↦ by simp [hsupp y hy]⟩).neg
  have hint4 : Integrable (fun y ↦ (1 / 2) * (bp'' y * φ y)) :=
    (hint_compact _ (hbp''_cont.mul hφ_cont) ⟨R, hR, fun y hy ↦ by simp [hsupp y hy]⟩).const_mul
      (1 / 2)
  have hlhs : ∫ y : ℝ, p y * (a y * φ' y + (1 / 2) * b y * φ'' y) =
      (∫ y : ℝ, (a y * p y) * φ' y) + (1 / 2) * ∫ y : ℝ, (b y * p y) * φ'' y := by
    have hfun : ∀ y, p y * (a y * φ' y + (1 / 2) * b y * φ'' y) =
        (a y * p y) * φ' y + (1 / 2) * ((b y * p y) * φ'' y) := fun y ↦ by ring
    simp_rw [hfun]
    rw [integral_add hint1 hint2, integral_const_mul]
  have hrhs : ∫ y : ℝ, (-ap' y + (1 / 2) * bp'' y) * φ y =
      -(∫ y : ℝ, ap' y * φ y) + (1 / 2) * ∫ y : ℝ, bp'' y * φ y := by
    have hfun : ∀ y, (-ap' y + (1 / 2) * bp'' y) * φ y =
        -(ap' y * φ y) + (1 / 2) * (bp'' y * φ y) := fun y ↦ by ring
    simp_rw [hfun]
    rw [integral_add hint3 hint4, integral_neg, integral_const_mul]
  rw [hlhs, hrhs, h1, h2]

/-- Helper for piecewise derivatives on an open ball `|z - y₀| < r` when both `f` and `f'` vanish
at the endpoints `y₀ ± r`. -/
private lemma hasDerivAt_piecewise_ball {f f' : ℝ → ℝ} {y₀ r : ℝ} (hr : 0 < r)
    (hf : ∀ z, HasDerivAt f (f' z) z)
    (h1 : f (y₀ + r) = 0) (h2 : f (y₀ - r) = 0)
    (h1' : f' (y₀ + r) = 0) (h2' : f' (y₀ - r) = 0) (y : ℝ) :
    HasDerivAt (fun z ↦ if |z - y₀| < r then f z else 0)
      (if |y - y₀| < r then f' y else 0) y := by
  by_cases hlt : |y - y₀| < r
  · simp only [hlt, ↓reduceIte]
    have hopen : IsOpen {z : ℝ | |z - y₀| < r} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    refine (hf y).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hlt] with z hz
    simp only [hz, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    by_cases hgt : r < |y - y₀|
    · have hopen : IsOpen {z : ℝ | r < |z - y₀|} :=
        isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
      refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hgt] with z hz
      simp only [not_lt.2 hz.le, ↓reduceIte]
    · have heq : |y - y₀| = r := le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
      rcases eq_or_eq_neg_of_abs_eq heq with hy | hy
      · have hy' : y = y₀ + r := by linarith
        subst hy'
        rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := y₀ + r)]
        refine HasDerivWithinAt.union ?_ ?_
        · have hL : (fun z ↦ if |z - y₀| < r then f z else 0) =ᶠ[𝓝[Set.Iic (y₀ + r)] (y₀ + r)] f := by
            have hgt' : ∀ᶠ z in 𝓝[Set.Iic (y₀ + r)] (y₀ + r), y₀ - r < z :=
              nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
            filter_upwards [hgt', self_mem_nhdsWithin] with z hz1 hz2
            have hz2' : z ≤ y₀ + r := Set.mem_Iic.1 hz2
            rcases eq_or_lt_of_le hz2' with rfl | hlt'
            · simp [h1]
            · have habs : |z - y₀| < r := abs_lt.2 ⟨by linarith, by linarith⟩
              simp only [habs, ↓reduceIte]
          have hderiv := (hf (y₀ + r)).hasDerivWithinAt (s := Set.Iic (y₀ + r))
          rw [h1'] at hderiv
          exact hderiv.congr_of_eventuallyEq hL (by simp [h1])
        · have hR : (fun z ↦ if |z - y₀| < r then f z else 0) =ᶠ[𝓝[Set.Ici (y₀ + r)] (y₀ + r)]
              fun _ ↦ (0 : ℝ) := by
            filter_upwards [self_mem_nhdsWithin] with z hz
            have hz' : y₀ + r ≤ z := Set.mem_Ici.1 hz
            have hge : r ≤ |z - y₀| := by
              rw [abs_of_nonneg (by linarith)]; linarith
            simp only [not_lt.2 hge, ↓reduceIte]
          exact (hasDerivWithinAt_const (y₀ + r) (Set.Ici (y₀ + r)) (0 : ℝ)).congr_of_eventuallyEq
            hR (by simp [abs_of_pos hr])
      · have hy' : y = y₀ - r := by linarith
        subst hy'
        rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := y₀ - r)]
        refine HasDerivWithinAt.union ?_ ?_
        · have hL : (fun z ↦ if |z - y₀| < r then f z else 0) =ᶠ[𝓝[Set.Iic (y₀ - r)] (y₀ - r)]
              fun _ ↦ (0 : ℝ) := by
            filter_upwards [self_mem_nhdsWithin] with z hz
            have hz' : z ≤ y₀ - r := Set.mem_Iic.1 hz
            have hge : r ≤ |z - y₀| := by
              rw [abs_of_nonpos (by linarith)]; linarith
            simp only [not_lt.2 hge, ↓reduceIte]
          exact (hasDerivWithinAt_const (y₀ - r) (Set.Iic (y₀ - r)) (0 : ℝ)).congr_of_eventuallyEq
            hL (by simp [abs_of_pos hr])
        · have hR : (fun z ↦ if |z - y₀| < r then f z else 0) =ᶠ[𝓝[Set.Ici (y₀ - r)] (y₀ - r)] f := by
            have hlt' : ∀ᶠ z in 𝓝[Set.Ici (y₀ - r)] (y₀ - r), z < y₀ + r :=
              nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
            filter_upwards [hlt', self_mem_nhdsWithin] with z hz1 hz2
            have hz2' : y₀ - r ≤ z := Set.mem_Ici.1 hz2
            rcases eq_or_lt_of_le hz2' with rfl | hgt'
            · simp [h2]
            · have habs : |z - y₀| < r := abs_lt.2 ⟨by linarith, by linarith⟩
              simp only [habs, ↓reduceIte]
          have hderiv := (hf (y₀ - r)).hasDerivWithinAt (s := Set.Ici (y₀ - r))
          rw [h2'] at hderiv
          exact hderiv.congr_of_eventuallyEq hR (by simp [h2])

/-- Helper for continuity of a function cut off outside `|z - y₀| < r` when it vanishes at `y₀ ± r`. -/
private lemma continuous_piecewise_ball {f : ℝ → ℝ} {y₀ r : ℝ} (hf : Continuous f)
    (h1 : f (y₀ + r) = 0) (h2 : f (y₀ - r) = 0) :
    Continuous (fun z ↦ if |z - y₀| < r then f z else 0) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hlt : |y - y₀| < r
  · have hopen : IsOpen {z : ℝ | |z - y₀| < r} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    exact hf.continuousAt.congr (by
      filter_upwards [hopen.mem_nhds hlt] with z hz
      simp only [hz, ↓reduceIte])
  · by_cases hgt : r < |y - y₀|
    · have hopen : IsOpen {z : ℝ | r < |z - y₀|} :=
        isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
      exact (continuousAt_const (y := (0 : ℝ))).congr (by
        filter_upwards [hopen.mem_nhds hgt] with z hz
        simp only [not_lt.2 hz.le, ↓reduceIte])
    · have heq : |y - y₀| = r := le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
      have hfy : f y = 0 := by
        rcases eq_or_eq_neg_of_abs_eq heq with hy | hy
        · rw [show y = y₀ + r by linarith, h1]
        · rw [show y = y₀ - r by linarith, h2]
      rw [ContinuousAt]
      simp only [hlt, ↓reduceIte]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hfc := Metric.tendsto_nhds.1 (hf.continuousAt (x := y)) ε hε
      filter_upwards [hfc] with z hz
      rw [Real.dist_eq, hfy, sub_zero] at hz
      rw [Real.dist_eq, sub_zero]
      split_ifs
      · exact hz
      · simpa using hε

/-- **Du Bois-Reymond localization lemma for `C²_c` test functions**: if `w : ℝ → ℝ` is continuous
and `∫ y, w y * φ y = 0` for every compactly supported `C²` test function `φ`, then `w y = 0`
for all `y : ℝ`. Proved via the explicit polynomial bump `φ(y) = (r² - (y - y₀)²)³_+`. -/
theorem du_bois_reymond_c2 {w : ℝ → ℝ} (hw : Continuous w)
    (hzero : ∀ φ φ' φ'', IsTestFunctionC2 φ φ' φ'' → ∫ y : ℝ, w y * φ y = 0) :
    ∀ y : ℝ, w y = 0 := by
  intro y₀
  by_contra hne
  -- Without loss of generality `w y₀ > 0` (otherwise work with `-w`)
  suffices hpos : ∀ (v : ℝ → ℝ), Continuous v →
      (∀ φ φ' φ'', IsTestFunctionC2 φ φ' φ'' → ∫ y : ℝ, v y * φ y = 0) →
      v y₀ ≤ 0 by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hneg := hpos (fun y ↦ -w y) hw.neg (fun φ φ' φ'' hφ ↦ by
        simp_rw [neg_mul, integral_neg, hzero φ φ' φ'' hφ, neg_zero])
      linarith
    · linarith [hpos w hw hzero]
  intro v hv hv0
  by_contra hlt
  push Not at hlt
  -- Choose `r > 0` such that `v y ≥ v y₀ / 2` on `|y - y₀| < r`
  obtain ⟨r, hr, hvr⟩ := Metric.eventually_nhds_iff.1
    (Metric.tendsto_nhds.1 (hv.continuousAt (x := y₀)) (v y₀ / 2) (by linarith))
  -- Construct the explicit `C²_c` polynomial bump `(r² - (y - y₀)²)³` on `|y - y₀| < r`
  let q : ℝ → ℝ := fun z ↦ (r ^ 2 - (z - y₀) ^ 2) ^ 3
  let q' : ℝ → ℝ := fun z ↦ -6 * (z - y₀) * (r ^ 2 - (z - y₀) ^ 2) ^ 2
  let q'' : ℝ → ℝ := fun z ↦
    -6 * (r ^ 2 - (z - y₀) ^ 2) ^ 2 + 24 * (z - y₀) ^ 2 * (r ^ 2 - (z - y₀) ^ 2)
  let φ : ℝ → ℝ := fun z ↦ if |z - y₀| < r then q z else 0
  let φ' : ℝ → ℝ := fun z ↦ if |z - y₀| < r then q' z else 0
  let φ'' : ℝ → ℝ := fun z ↦ if |z - y₀| < r then q'' z else 0
  have hq : ∀ z, HasDerivAt q (q' z) z := fun z ↦ by
    have h1 : HasDerivAt (fun t ↦ r ^ 2 - (t - y₀) ^ 2) (-(2 * (z - y₀) ^ (2 - 1) * 1)) z :=
      (((hasDerivAt_id z).sub_const y₀).pow 2).const_sub (r ^ 2)
    convert h1.pow 3 using 1
    simp only [q']; ring
  have hq' : ∀ z, HasDerivAt q' (q'' z) z := fun z ↦ by
    have h1 : HasDerivAt (fun t ↦ -6 * (t - y₀)) (-6) z := by
      simpa using ((hasDerivAt_id z).sub_const y₀).const_mul (-6 : ℝ)
    have h2 : HasDerivAt (fun t ↦ r ^ 2 - (t - y₀) ^ 2) (-(2 * (z - y₀) ^ (2 - 1) * 1)) z :=
      (((hasDerivAt_id z).sub_const y₀).pow 2).const_sub (r ^ 2)
    convert h1.mul (h2.pow 2) using 1
    simp only [q'', Pi.pow_apply]; ring
  have htest : IsTestFunctionC2 φ φ' φ'' := by
    refine ⟨?_, ?_, ?_, |y₀| + r + 1, by positivity, ?_⟩
    · exact hasDerivAt_piecewise_ball hr hq
        (by simp [q]) (by simp [q]) (by simp [q']) (by simp [q'])
    · exact hasDerivAt_piecewise_ball hr hq'
        (by simp [q']) (by simp [q']) (by simp [q'']) (by simp [q''])
    · exact continuous_piecewise_ball (by simp only [q'']; fun_prop)
        (by simp [q'']) (by simp [q''])
    · intro y hy
      have hge : r ≤ |y - y₀| := by
        have htri : |y| ≤ |y - y₀| + |y₀| := by
          simpa using abs_add_le (y - y₀) y₀
        linarith
      simp only [φ, not_lt.2 hge, ↓reduceIte]
  have hint_zero : ∫ y : ℝ, v y * φ y = 0 := hv0 φ φ' φ'' htest
  -- Show `∫ y, v y * φ y > 0` by restricting to `[y₀ - r/2, y₀ + r/2]`
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.2 fun y ↦ (htest.1 y).continuousAt
  have hnonneg : ∀ y, 0 ≤ v y * φ y := fun y ↦ by
    by_cases hy : |y - y₀| < r
    · have hv_ge : v y₀ / 2 ≤ v y := by
        have h1 := hvr (by simpa [Real.dist_eq] using hy)
        rw [Real.dist_eq] at h1
        linarith [(abs_sub_lt_iff.1 h1).2]
      have hq_nn : 0 ≤ q y := by
        simp only [q]
        have hsq : (y - y₀) ^ 2 ≤ r ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (y - y₀)]) hy.le
        exact pow_nonneg (sub_nonneg.2 hsq) 3
      rw [show φ y = q y by simp only [φ, hy, ↓reduceIte]]
      exact mul_nonneg (by linarith) hq_nn
    · rw [show φ y = 0 by simp only [φ, hy, ↓reduceIte], mul_zero]
  have hvφ_int : Integrable (fun y ↦ v y * φ y) := by
    refine ((hv.mul hφ_cont).integrableOn_Icc (a := y₀ - r) (b := y₀ + r)).integrable_of_forall_notMem_eq_zero
      fun y hy ↦ ?_
    simp only [Set.mem_Icc, not_and_or, not_le] at hy
    have hge : r ≤ |y - y₀| := by
      rcases hy with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [φ, not_lt.2 hge]
  set c : ℝ := (v y₀ / 2) * (3 * r ^ 2 / 4) ^ 3
  have hc_pos : 0 < c := by positivity
  have hIcc_le : c * r ≤ ∫ y in Set.Icc (y₀ - r / 2) (y₀ + r / 2), v y * φ y := by
    have hconst : ∫ _ in Set.Icc (y₀ - r / 2) (y₀ + r / 2), c = c * r := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hvφ_int.integrableOn
      measurableSet_Icc fun y hy ↦ ?_
    have hy_abs : |y - y₀| ≤ r / 2 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hy_lt : |y - y₀| < r := by linarith
    have hv_ge : v y₀ / 2 ≤ v y := by
      have h1 := hvr (by simpa [Real.dist_eq] using hy_lt)
      rw [Real.dist_eq] at h1
      linarith [(abs_sub_lt_iff.1 h1).2]
    have hq_ge : (3 * r ^ 2 / 4) ^ 3 ≤ q y := by
      simp only [q]
      have hsq : (y - y₀) ^ 2 ≤ (r / 2) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (y - y₀)]) hy_abs
      have hsub : 3 * r ^ 2 / 4 ≤ r ^ 2 - (y - y₀) ^ 2 := by nlinarith
      exact pow_le_pow_left₀ (by positivity) hsub 3
    rw [show φ y = q y by simp only [φ, hy_lt, ↓reduceIte]]
    exact mul_le_mul hv_ge hq_ge (by positivity) (by linarith)
  have hle_full : ∫ y in Set.Icc (y₀ - r / 2) (y₀ + r / 2), v y * φ y ≤ ∫ y : ℝ, v y * φ y :=
    setIntegral_le_integral hvφ_int (ae_of_all _ hnonneg)
  have hcr_pos : 0 < c * r := mul_pos hc_pos hr
  linarith

/-- **Pointwise Kolmogorov forward (Fokker–Planck) parabolic PDE** (Chapter IV, Second Differential
Equation): if `p_t`, `a * p`, and `b * p` satisfy the weak Fokker–Planck identity against all `C²_c`
test functions, then pointwise for every `y : ℝ`:
`p_t y = -∂_y (a y * p y) + (1 / 2) * ∂_{yy} (b y * p y)`. -/
theorem kolmogorov_forward_fokker_planck {p a b p_t ap' bp' bp'' : ℝ → ℝ}
    (hpt_cont : Continuous p_t)
    (hap : ∀ y, HasDerivAt (fun z ↦ a z * p z) (ap' y) y)
    (hap'_cont : Continuous ap')
    (hbp : ∀ y, HasDerivAt (fun z ↦ b z * p z) (bp' y) y)
    (hbp' : ∀ y, HasDerivAt bp' (bp'' y) y)
    (hbp''_cont : Continuous bp'')
    (hweak : ∀ φ φ' φ'', IsTestFunctionC2 φ φ' φ'' →
      ∫ y : ℝ, p_t y * φ y = ∫ y : ℝ, p y * (a y * φ' y + (1 / 2) * b y * φ'' y)) :
    ∀ y : ℝ, p_t y = -ap' y + (1 / 2) * bp'' y := by
  have hw_cont : Continuous (fun y ↦ p_t y - (-ap' y + (1 / 2) * bp'' y)) := by fun_prop
  have hw_zero : ∀ φ φ' φ'', IsTestFunctionC2 φ φ' φ'' →
      ∫ y : ℝ, (p_t y - (-ap' y + (1 / 2) * bp'' y)) * φ y = 0 := by
    intro φ φ' φ'' hφ
    obtain ⟨R, hR, hsupp⟩ := hφ.2.2.2
    have hφ_cont : Continuous φ := continuous_iff_continuousAt.2 fun y ↦ (hφ.1 y).continuousAt
    have hint_compact : ∀ (f : ℝ → ℝ), Continuous f → Integrable (fun y ↦ f y * φ y) :=
      fun f hf ↦ ((hf.mul hφ_cont).integrableOn_Icc (a := -R) (b := R)).integrable_of_forall_notMem_eq_zero
        fun y hy ↦ by
          simp only [Set.mem_Icc, not_and_or, not_le] at hy
          have hge : R ≤ |y| := by
            rcases hy with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          simp [hsupp y hge]
    have hsub : ∀ y, (p_t y - (-ap' y + (1 / 2) * bp'' y)) * φ y =
        p_t y * φ y - (-ap' y + (1 / 2) * bp'' y) * φ y := fun y ↦ by ring
    simp_rw [hsub]
    rw [integral_sub (hint_compact p_t hpt_cont) (hint_compact _ (by fun_prop)),
      hweak φ φ' φ'' hφ,
      fokker_planck_integration_by_parts hφ hap hap'_cont hbp hbp' hbp''_cont, sub_self]
  intro y
  have hy := du_bois_reymond_c2 hw_cont hw_zero y
  linarith

/-- End-to-end **Kolmogorov forward (Fokker–Planck) PDE** from Chapman–Kolmogorov, diffusion
moments, and differentiation under the integral sign:
`∂_t p(s, x, t, y) = -∂_y (a(t, y) p(s, x, t, y)) + (1 / 2) ∂_{yy} (b(t, y) p(s, x, t, y))`
for all `y : ℝ`. -/
theorem kolmogorov_forward_fokker_planck_of_moments {p : ℝ → ℝ → ℝ → ℝ → ℝ} {a b : ℝ → ℝ → ℝ}
    {p_t ap' bp' bp'' : ℝ → ℝ} {s t x : ℝ} (hst : s < t)
    (hp : IsTransitionDensity p)
    (hmom : ∀ y, IsDiffusionMoments p a b t y)
    (hpt_cont : Continuous p_t)
    (hap : ∀ y, HasDerivAt (fun z ↦ a t z * p s x t z) (ap' y) y)
    (hap'_cont : Continuous ap')
    (hbp : ∀ y, HasDerivAt (fun z ↦ b t z * p s x t z) (bp' y) y)
    (hbp' : ∀ y, HasDerivAt bp' (bp'' y) y)
    (hbp''_cont : Continuous bp'')
    (hmeas : ∀ φ φ' φ'', IsTestFunctionC2 φ φ' φ'' → ∀ h, 0 < h →
      AEStronglyMeasurable (fun q : ℝ × ℝ ↦ p s x t q.1 * p t q.1 (t + h) q.2 * φ q.2)
        (volume.prod volume))
    (hdom : ∀ φ φ' φ'', IsTestFunctionC2 φ φ' φ'' →
      ∃ bound : ℝ → ℝ, Integrable bound ∧
        ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ y,
          |p s x t y * (((∫ z : ℝ, p t y (t + h) z * φ z) - φ y) / h)| ≤ bound y)
    (hdiff_t : ∀ φ φ' φ'', IsTestFunctionC2 φ φ' φ'' →
      HasDerivWithinAt (fun τ ↦ ∫ y : ℝ, p s x τ y * φ y) (∫ y : ℝ, p_t y * φ y) (Set.Ici t) t) :
    ∀ y : ℝ, p_t y = -ap' y + (1 / 2) * bp'' y := by
  refine kolmogorov_forward_fokker_planck hpt_cont hap hap'_cont hbp hbp' hbp''_cont ?_
  intro φ φ' φ'' hφ
  have h1 := hdiff_t φ φ' φ'' hφ
  have h2 := kolmogorov_forward_weak hst hp hmom hφ (hmeas φ φ' φ'' hφ) (hdom φ φ' φ'' hφ)
  rw [← h1.derivWithin (uniqueDiffWithinAt_Ici t), h2.derivWithin (uniqueDiffWithinAt_Ici t)]

end DiffusionForward

/-! ## Section 11: Canonical diffusion kernels — Brownian motion and Ornstein–Uhlenbeck -/

section CanonicalDiffusions

open MeasureTheory

/-- **Brownian motion / heat kernel** with diffusion coefficient `σ > 0`:
`p(t, x, y) = (√(2 π σ² t))⁻¹ exp(-(y - x)² / (2 σ² t))`. -/
noncomputable def heatKernel (σ t x y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ ^ 2 * t))⁻¹ * Real.exp (-((y - x) ^ 2) / (2 * σ ^ 2 * t))

/-- The heat kernel is strictly positive for `σ > 0` and `t > 0`. -/
theorem heatKernel_pos {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    0 < heatKernel σ t x y := by
  unfold heatKernel
  have hden : 0 < 2 * Real.pi * σ ^ 2 * t := by positivity
  exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 hden)) (Real.exp_pos _)

/-- Exact normalization of a 1D Gaussian density `(√(2 π v))⁻¹ exp(-(y - m)² / (2 v))` for `v > 0`. -/
private lemma integral_gaussian_density {v : ℝ} (hv : 0 < v) (m : ℝ) :
    ∫ y : ℝ, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-((y - m) ^ 2) / (2 * v)) = 1 := by
  rw [integral_const_mul]
  have hshift : ∫ y : ℝ, Real.exp (-((y - m) ^ 2) / (2 * v)) =
      ∫ u : ℝ, Real.exp (-(1 / (2 * v)) * u ^ 2) := by
    have h1 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ ↦ Real.exp (-((u) ^ 2) / (2 * v))) m
    rw [h1]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only; congr 1; ring
  rw [hshift, integral_gaussian]
  have harg : Real.pi / (1 / (2 * v)) = 2 * Real.pi * v := by
    field_simp [hv.ne']
  rw [harg]
  have hpos : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.2 (by positivity)
  exact inv_mul_cancel₀ hpos.ne'

/-- **Exact normalization of the heat kernel**: `∫ y, heatKernel σ t x y = 1` for `σ > 0, t > 0`. -/
theorem heatKernel_integral {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x : ℝ) :
    ∫ y : ℝ, heatKernel σ t x y = 1 := by
  have hv : 0 < σ ^ 2 * t := by positivity
  simpa [heatKernel, mul_assoc] using integral_gaussian_density hv x

/-- **Chapman–Kolmogorov convolution for the heat kernel**:
`∫ z, heatKernel σ s x z * heatKernel σ t z y = heatKernel σ (s + t) x y` for `σ, s, t > 0`. -/
theorem heatKernel_chapman_kolmogorov {σ s t : ℝ} (hσ : 0 < σ) (hs : 0 < s) (ht : 0 < t)
    (x y : ℝ) :
    ∫ z : ℝ, heatKernel σ s x z * heatKernel σ t z y = heatKernel σ (s + t) x y := by
  have hst : 0 < s + t := add_pos hs ht
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  set c : ℝ := (t * x + s * y) / (s + t)
  set v : ℝ := σ ^ 2 * s * t / (s + t)
  have hv : 0 < v := by positivity
  have hsq : ∀ z : ℝ,
      -((z - x) ^ 2) / (2 * σ ^ 2 * s) + -((y - z) ^ 2) / (2 * σ ^ 2 * t) =
      -((z - c) ^ 2) / (2 * v) + -((y - x) ^ 2) / (2 * σ ^ 2 * (s + t)) := by
    intro z
    simp only [c, v]
    field_simp [hσ2, hs.ne', ht.ne', hst.ne']
    ring
  have hfun : ∀ z : ℝ, heatKernel σ s x z * heatKernel σ t z y =
      ((Real.sqrt (2 * Real.pi * σ ^ 2 * s))⁻¹ * (Real.sqrt (2 * Real.pi * σ ^ 2 * t))⁻¹ *
        Real.exp (-((y - x) ^ 2) / (2 * σ ^ 2 * (s + t))) * Real.sqrt (2 * Real.pi * v)) *
      ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-((z - c) ^ 2) / (2 * v))) := by
    intro z
    have hsqrtv : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    unfold heatKernel
    calc (Real.sqrt (2 * Real.pi * σ ^ 2 * s))⁻¹ * Real.exp (-((z - x) ^ 2) / (2 * σ ^ 2 * s)) *
          ((Real.sqrt (2 * Real.pi * σ ^ 2 * t))⁻¹ * Real.exp (-((y - z) ^ 2) / (2 * σ ^ 2 * t)))
        = (Real.sqrt (2 * Real.pi * σ ^ 2 * s))⁻¹ * (Real.sqrt (2 * Real.pi * σ ^ 2 * t))⁻¹ *
          Real.exp (-((z - x) ^ 2) / (2 * σ ^ 2 * s) + -((y - z) ^ 2) / (2 * σ ^ 2 * t)) := by
            rw [Real.exp_add]; ring
      _ = (Real.sqrt (2 * Real.pi * σ ^ 2 * s))⁻¹ * (Real.sqrt (2 * Real.pi * σ ^ 2 * t))⁻¹ *
          Real.exp (-((y - x) ^ 2) / (2 * σ ^ 2 * (s + t))) *
          Real.exp (-((z - c) ^ 2) / (2 * v)) := by
            rw [hsq z, Real.exp_add]; ring
      _ = _ := by field_simp [hsqrtv]
  simp_rw [hfun]
  rw [integral_const_mul, integral_gaussian_density hv c, mul_one]
  unfold heatKernel
  -- Simplify the prefactor square roots
  have hpref :
      (Real.sqrt (2 * Real.pi * σ ^ 2 * s))⁻¹ * (Real.sqrt (2 * Real.pi * σ ^ 2 * t))⁻¹ *
        Real.sqrt (2 * Real.pi * v) =
      (Real.sqrt (2 * Real.pi * σ ^ 2 * (s + t)))⁻¹ := by
    have h1 : 0 < Real.sqrt (2 * Real.pi * σ ^ 2 * s) := Real.sqrt_pos.2 (by positivity)
    have h2 : 0 < Real.sqrt (2 * Real.pi * σ ^ 2 * t) := Real.sqrt_pos.2 (by positivity)
    have h3 : 0 < Real.sqrt (2 * Real.pi * σ ^ 2 * (s + t)) := Real.sqrt_pos.2 (by positivity)
    have hprod : Real.sqrt (2 * Real.pi * v) * Real.sqrt (2 * Real.pi * σ ^ 2 * (s + t)) =
        Real.sqrt (2 * Real.pi * σ ^ 2 * s) * Real.sqrt (2 * Real.pi * σ ^ 2 * t) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1
      simp only [v]
      field_simp [hst.ne']
    field_simp [h1.ne', h2.ne', h3.ne']
    linarith
  calc (Real.sqrt (2 * Real.pi * σ ^ 2 * s))⁻¹ * (Real.sqrt (2 * Real.pi * σ ^ 2 * t))⁻¹ *
        Real.exp (-((y - x) ^ 2) / (2 * σ ^ 2 * (s + t))) * Real.sqrt (2 * Real.pi * v)
      = ((Real.sqrt (2 * Real.pi * σ ^ 2 * s))⁻¹ * (Real.sqrt (2 * Real.pi * σ ^ 2 * t))⁻¹ *
          Real.sqrt (2 * Real.pi * v)) * Real.exp (-((y - x) ^ 2) / (2 * σ ^ 2 * (s + t))) := by
        ring
    _ = (Real.sqrt (2 * Real.pi * σ ^ 2 * (s + t)))⁻¹ *
        Real.exp (-((y - x) ^ 2) / (2 * σ ^ 2 * (s + t))) := by rw [hpref]

/-- General derivative formula for a smooth Gaussian density
`τ ↦ (√(2 π v(τ)))⁻¹ exp(-u(τ)² / (2 v(τ)))` with `v(τ) > 0`. -/
private lemma hasDerivAt_gaussian_density {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hv : 0 < v t) (hu : HasDerivAt u u' t) (hv' : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ (Real.sqrt (2 * Real.pi * v τ))⁻¹ * Real.exp (-(u τ ^ 2) / (2 * v τ)))
      ((-(v' / (2 * v t)) - u t * u' / v t + u t ^ 2 * v' / (2 * v t ^ 2)) *
        ((Real.sqrt (2 * Real.pi * v t))⁻¹ * Real.exp (-(u t ^ 2) / (2 * v t)))) t := by
  have h2πv : 0 < 2 * Real.pi * v t := by positivity
  have hsq : Real.sqrt (2 * Real.pi * v t) ≠ 0 := (Real.sqrt_pos.2 h2πv).ne'
  have hsq2 : Real.sqrt (2 * Real.pi * v t) ^ 2 = 2 * Real.pi * v t := Real.sq_sqrt h2πv.le
  have hpref : HasDerivAt (fun τ ↦ (Real.sqrt (2 * Real.pi * v τ))⁻¹)
      (-(v' / (2 * v t)) * (Real.sqrt (2 * Real.pi * v t))⁻¹) t := by
    have h1 : HasDerivAt (fun τ ↦ 2 * Real.pi * v τ) (2 * Real.pi * v') t :=
      hv'.const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun τ ↦ Real.sqrt (2 * Real.pi * v τ))
        (1 / (2 * Real.sqrt (2 * Real.pi * v t)) * (2 * Real.pi * v')) t :=
      (Real.hasDerivAt_sqrt h2πv.ne').comp t h1
    convert h2.inv hsq using 1
    field_simp [hsq, hv.ne', Real.pi_ne_zero]
    rw [Real.sq_sqrt (by positivity)]; ring
  have hexp_arg : HasDerivAt (fun τ ↦ -(u τ ^ 2) / (2 * v τ))
      (-(u t * u' / v t) + u t ^ 2 * v' / (2 * v t ^ 2)) t := by
    have hnum : HasDerivAt (fun τ ↦ -(u τ ^ 2)) (-(2 * u t ^ (2 - 1) * u')) t := (hu.pow 2).neg
    have hden : HasDerivAt (fun τ ↦ 2 * v τ) (2 * v') t := hv'.const_mul 2
    convert hnum.div hden (by positivity) using 1
    field_simp [hv.ne']; ring
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-(u τ ^ 2) / (2 * v τ)))
      ((-(u t * u' / v t) + u t ^ 2 * v' / (2 * v t ^ 2)) *
        Real.exp (-(u t ^ 2) / (2 * v t))) t := by
    simpa [mul_comm] using hexp_arg.exp
  convert hpref.mul hexp using 1
  ring

/-- Time derivative of `heatKernel σ τ x y`. -/
private lemma hasDerivAt_heatKernel_t {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun τ ↦ heatKernel σ τ x y)
      ((-1 / (2 * t) + (y - x) ^ 2 / (2 * σ ^ 2 * t ^ 2)) * heatKernel σ t x y) t := by
  have h1 := hasDerivAt_gaussian_density (u := fun _ ↦ y - x) (v := fun τ ↦ σ ^ 2 * τ)
    (by positivity) (hasDerivAt_const t (y - x)) (by simpa using (hasDerivAt_id t).const_mul (σ ^ 2))
  have hfun : (fun τ ↦ heatKernel σ τ x y) =
      fun τ ↦ (Real.sqrt (2 * Real.pi * (σ ^ 2 * τ)))⁻¹ *
        Real.exp (-((y - x) ^ 2) / (2 * (σ ^ 2 * τ))) := by
    ext τ; unfold heatKernel; ring_nf
  rw [hfun]
  convert h1 using 1
  unfold heatKernel
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  field_simp [hσ2, ht.ne']
  ring_nf

/-- First spatial derivative in `x` of `heatKernel σ t x y`. -/
private lemma hasDerivAt_heatKernel_x {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun ζ ↦ heatKernel σ t ζ y)
      (((y - x) / (σ ^ 2 * t)) * heatKernel σ t x y) x := by
  have h1 := hasDerivAt_gaussian_density (u := fun ζ ↦ y - ζ) (v := fun _ ↦ σ ^ 2 * t)
    (by positivity) ((hasDerivAt_id x).const_sub y) (hasDerivAt_const x (σ ^ 2 * t))
  have hfun : (fun ζ ↦ heatKernel σ t ζ y) =
      fun ζ ↦ (Real.sqrt (2 * Real.pi * (σ ^ 2 * t)))⁻¹ *
        Real.exp (-((y - ζ) ^ 2) / (2 * (σ ^ 2 * t))) := by
    ext ζ; unfold heatKernel; ring_nf
  rw [hfun]
  convert h1 using 1
  unfold heatKernel
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  field_simp [hσ2, ht.ne']
  ring_nf

/-- Second spatial derivative in `x` of `heatKernel σ t x y`. -/
private lemma hasDerivAt_heatKernel_xx {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ heatKernel σ t ζ y) ξ)
      ((-1 / (σ ^ 2 * t) + (y - x) ^ 2 / (σ ^ 2 * t) ^ 2) * heatKernel σ t x y) x := by
  have hderiv_eq : (fun ξ ↦ deriv (fun ζ ↦ heatKernel σ t ζ y) ξ) =
      fun ξ ↦ ((y - ξ) / (σ ^ 2 * t)) * heatKernel σ t ξ y := by
    ext ξ; exact (hasDerivAt_heatKernel_x hσ ht ξ y).deriv
  rw [hderiv_eq]
  have h1 : HasDerivAt (fun ξ ↦ (y - ξ) / (σ ^ 2 * t)) (-1 / (σ ^ 2 * t)) x :=
    ((hasDerivAt_id x).const_sub y).div_const (σ ^ 2 * t)
  convert h1.mul (hasDerivAt_heatKernel_x hσ ht x y) using 1
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  field_simp [hσ2, ht.ne']

/-- First spatial derivative in `y` of `heatKernel σ t x y`. -/
private lemma hasDerivAt_heatKernel_y {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun ζ ↦ heatKernel σ t x ζ)
      ((-(y - x) / (σ ^ 2 * t)) * heatKernel σ t x y) y := by
  have h1 := hasDerivAt_gaussian_density (u := fun ζ ↦ ζ - x) (v := fun _ ↦ σ ^ 2 * t)
    (by positivity) ((hasDerivAt_id y).sub_const x) (hasDerivAt_const y (σ ^ 2 * t))
  have hfun : (fun ζ ↦ heatKernel σ t x ζ) =
      fun ζ ↦ (Real.sqrt (2 * Real.pi * (σ ^ 2 * t)))⁻¹ *
        Real.exp (-((ζ - x) ^ 2) / (2 * (σ ^ 2 * t))) := by
    ext ζ; unfold heatKernel; ring_nf
  rw [hfun]
  convert h1 using 1
  unfold heatKernel
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  field_simp [hσ2, ht.ne']
  ring_nf

/-- Second spatial derivative in `y` of `heatKernel σ t x y`. -/
private lemma hasDerivAt_heatKernel_yy {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun η ↦ deriv (fun ζ ↦ heatKernel σ t x ζ) η)
      ((-1 / (σ ^ 2 * t) + (y - x) ^ 2 / (σ ^ 2 * t) ^ 2) * heatKernel σ t x y) y := by
  have hderiv_eq : (fun η ↦ deriv (fun ζ ↦ heatKernel σ t x ζ) η) =
      fun η ↦ (-(η - x) / (σ ^ 2 * t)) * heatKernel σ t x η := by
    ext η; exact (hasDerivAt_heatKernel_y hσ ht x η).deriv
  rw [hderiv_eq]
  have h1 : HasDerivAt (fun η ↦ -(η - x) / (σ ^ 2 * t)) (-1 / (σ ^ 2 * t)) y :=
    (((hasDerivAt_id y).sub_const x).neg).div_const (σ ^ 2 * t)
  convert h1.mul (hasDerivAt_heatKernel_y hσ ht x y) using 1
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  field_simp [hσ2, ht.ne']

/-- **Backward heat / Kolmogorov PDE for Brownian motion**:
`∂_t p(t, x, y) = (σ² / 2) ∂_{xx} p(t, x, y)` for `σ > 0, t > 0`. -/
theorem heatKernel_backward_pde {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun τ ↦ heatKernel σ τ x y)
      ((σ ^ 2 / 2) * deriv (fun ξ ↦ deriv (fun ζ ↦ heatKernel σ t ζ y) ξ) x) t := by
  rw [(hasDerivAt_heatKernel_xx hσ ht x y).deriv]
  convert hasDerivAt_heatKernel_t hσ ht x y using 1
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  field_simp [hσ2, ht.ne']

/-- **Forward Fokker–Planck / heat PDE for Brownian motion**:
`∂_t p(t, x, y) = (σ² / 2) ∂_{yy} p(t, x, y)` for `σ > 0, t > 0`. -/
theorem heatKernel_forward_pde {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun τ ↦ heatKernel σ τ x y)
      ((σ ^ 2 / 2) * deriv (fun η ↦ deriv (fun ζ ↦ heatKernel σ t x ζ) η) y) t := by
  rw [(hasDerivAt_heatKernel_yy hσ ht x y).deriv]
  convert hasDerivAt_heatKernel_t hσ ht x y using 1
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  field_simp [hσ2, ht.ne']

/-- Mean `m(t, x) = x exp(-θ t)` of the Ornstein–Uhlenbeck transition density. -/
noncomputable def ouMean (θ t x : ℝ) : ℝ :=
  x * Real.exp (-θ * t)

/-- Variance `v(t) = (σ² / (2 θ)) (1 - exp(-2 θ t))` of the Ornstein–Uhlenbeck transition density. -/
noncomputable def ouVar (θ σ t : ℝ) : ℝ :=
  (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t))

/-- **Ornstein–Uhlenbeck transition density** for mean-reversion rate `θ > 0` and diffusion
coefficient `σ > 0`:
`p(t, x, y) = (√(2 π v(t)))⁻¹ exp(-(y - m(t, x))² / (2 v(t)))`. -/
noncomputable def ouKernel (θ σ t x y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * ouVar θ σ t))⁻¹ *
    Real.exp (-((y - ouMean θ t x) ^ 2) / (2 * ouVar θ σ t))

private lemma ouVar_pos {θ σ t : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (ht : 0 < t) :
    0 < ouVar θ σ t := by
  unfold ouVar
  have hexp : Real.exp (-2 * θ * t) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  exact mul_pos (by positivity) (sub_pos.2 hexp)

/-- **Exact normalization of the Ornstein–Uhlenbeck transition density**:
`∫ y, ouKernel θ σ t x y = 1` for `θ > 0, σ > 0, t > 0`. -/
theorem ouKernel_integral {θ σ t : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (ht : 0 < t) (x : ℝ) :
    ∫ y : ℝ, ouKernel θ σ t x y = 1 :=
  integral_gaussian_density (ouVar_pos hθ hσ ht) (ouMean θ t x)

/-- Time derivative of `ouKernel θ σ τ x y`. -/
private lemma hasDerivAt_ouKernel_t {θ σ t : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun τ ↦ ouKernel θ σ τ x y)
      ((-(σ ^ 2 * Real.exp (-2 * θ * t) / (2 * ouVar θ σ t)) -
        (y - ouMean θ t x) * (θ * ouMean θ t x) / ouVar θ σ t +
        (y - ouMean θ t x) ^ 2 * (σ ^ 2 * Real.exp (-2 * θ * t)) / (2 * ouVar θ σ t ^ 2)) *
        ouKernel θ σ t x y) t := by
  have hm : HasDerivAt (fun τ ↦ y - ouMean θ τ x) (θ * ouMean θ t x) t := by
    have hlin : HasDerivAt (fun τ ↦ -θ * τ) (-θ) t := by
      simpa using (hasDerivAt_id t).const_mul (-θ)
    have hmean : HasDerivAt (fun τ ↦ ouMean θ τ x) (-(θ * ouMean θ t x)) t := by
      unfold ouMean
      convert (hlin.exp).const_mul x using 1
      ring
    simpa using hmean.const_sub y
  have hv : HasDerivAt (fun τ ↦ ouVar θ σ τ) (σ ^ 2 * Real.exp (-2 * θ * t)) t := by
    unfold ouVar
    have hlin : HasDerivAt (fun τ ↦ -2 * θ * τ) (-2 * θ) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * θ)
    convert ((hlin.exp).const_sub 1).const_mul (σ ^ 2 / (2 * θ)) using 1
    field_simp [hθ.ne']
  exact hasDerivAt_gaussian_density (ouVar_pos hθ hσ ht) hm hv

/-- First derivative in `x` of `ouKernel θ σ t x y`. -/
private lemma hasDerivAt_ouKernel_x {θ σ t : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun ζ ↦ ouKernel θ σ t ζ y)
      ((Real.exp (-θ * t) * (y - ouMean θ t x) / ouVar θ σ t) * ouKernel θ σ t x y) x := by
  have hu : HasDerivAt (fun ζ ↦ y - ouMean θ t ζ) (-Real.exp (-θ * t)) x := by
    unfold ouMean
    have h1 : HasDerivAt (fun ζ ↦ ζ * Real.exp (-θ * t)) (Real.exp (-θ * t)) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.exp (-θ * t))
    exact h1.const_sub y
  have h1 := hasDerivAt_gaussian_density (v := fun _ ↦ ouVar θ σ t) (ouVar_pos hθ hσ ht) hu
    (hasDerivAt_const x (ouVar θ σ t))
  unfold ouKernel
  convert h1 using 1
  have hvne : ouVar θ σ t ≠ 0 := (ouVar_pos hθ hσ ht).ne'
  field_simp [hvne]
  ring

/-- Second derivative in `x` of `ouKernel θ σ t x y`. -/
private lemma hasDerivAt_ouKernel_xx {θ σ t : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (ht : 0 < t)
    (x y : ℝ) :
    HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ ouKernel θ σ t ζ y) ξ)
      ((-(Real.exp (-θ * t) ^ 2 / ouVar θ σ t) +
        Real.exp (-θ * t) ^ 2 * (y - ouMean θ t x) ^ 2 / ouVar θ σ t ^ 2) *
        ouKernel θ σ t x y) x := by
  have hderiv_eq : (fun ξ ↦ deriv (fun ζ ↦ ouKernel θ σ t ζ y) ξ) =
      fun ξ ↦ (Real.exp (-θ * t) * (y - ouMean θ t ξ) / ouVar θ σ t) * ouKernel θ σ t ξ y := by
    ext ξ; exact (hasDerivAt_ouKernel_x hθ hσ ht ξ y).deriv
  rw [hderiv_eq]
  have h1 : HasDerivAt (fun ξ ↦ Real.exp (-θ * t) * (y - ouMean θ t ξ) / ouVar θ σ t)
      (-(Real.exp (-θ * t) ^ 2 / ouVar θ σ t)) x := by
    unfold ouMean
    have hm : HasDerivAt (fun ξ ↦ y - ξ * Real.exp (-θ * t)) (-Real.exp (-θ * t)) x := by
      simpa using ((hasDerivAt_id x).mul_const (Real.exp (-θ * t))).const_sub y
    convert (hm.const_mul (Real.exp (-θ * t))).div_const (ouVar θ σ t) using 1
    ring
  convert h1.mul (hasDerivAt_ouKernel_x hθ hσ ht x y) using 1
  have hvne : ouVar θ σ t ≠ 0 := (ouVar_pos hθ hσ ht).ne'
  field_simp [hvne]

/-- First derivative in `y` of `ouKernel θ σ t x y`. -/
private lemma hasDerivAt_ouKernel_y {θ σ t : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun ζ ↦ ouKernel θ σ t x ζ)
      ((-(y - ouMean θ t x) / ouVar θ σ t) * ouKernel θ σ t x y) y := by
  have hu : HasDerivAt (fun ζ ↦ ζ - ouMean θ t x) 1 y := (hasDerivAt_id y).sub_const _
  have h1 := hasDerivAt_gaussian_density (v := fun _ ↦ ouVar θ σ t) (ouVar_pos hθ hσ ht) hu
    (hasDerivAt_const y (ouVar θ σ t))
  unfold ouKernel
  convert h1 using 1
  have hvne : ouVar θ σ t ≠ 0 := (ouVar_pos hθ hσ ht).ne'
  field_simp [hvne]
  ring

/-- Second derivative in `y` of `ouKernel θ σ t x y`. -/
private lemma hasDerivAt_ouKernel_yy {θ σ t : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (ht : 0 < t)
    (x y : ℝ) :
    HasDerivAt (fun η ↦ deriv (fun ζ ↦ ouKernel θ σ t x ζ) η)
      ((-1 / ouVar θ σ t + (y - ouMean θ t x) ^ 2 / ouVar θ σ t ^ 2) * ouKernel θ σ t x y) y := by
  have hderiv_eq : (fun η ↦ deriv (fun ζ ↦ ouKernel θ σ t x ζ) η) =
      fun η ↦ (-(η - ouMean θ t x) / ouVar θ σ t) * ouKernel θ σ t x η := by
    ext η; exact (hasDerivAt_ouKernel_y hθ hσ ht x η).deriv
  rw [hderiv_eq]
  have h1 : HasDerivAt (fun η ↦ -(η - ouMean θ t x) / ouVar θ σ t) (-1 / ouVar θ σ t) y :=
    (((hasDerivAt_id y).sub_const _).neg).div_const _
  convert h1.mul (hasDerivAt_ouKernel_y hθ hσ ht x y) using 1
  have hvne : ouVar θ σ t ≠ 0 := (ouVar_pos hθ hσ ht).ne'
  field_simp [hvne]

/-- **Kolmogorov backward PDE for the Ornstein–Uhlenbeck process**:
`∂_t p = -θ x ∂_x p + (σ² / 2) ∂_{xx} p` for `θ > 0, σ > 0, t > 0`. -/
theorem ouKernel_backward_pde {θ σ t : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun τ ↦ ouKernel θ σ τ x y)
      (-θ * x * deriv (fun ζ ↦ ouKernel θ σ t ζ y) x +
        (σ ^ 2 / 2) * deriv (fun ξ ↦ deriv (fun ζ ↦ ouKernel θ σ t ζ y) ξ) x) t := by
  rw [(hasDerivAt_ouKernel_x hθ hσ ht x y).deriv, (hasDerivAt_ouKernel_xx hθ hσ ht x y).deriv]
  convert hasDerivAt_ouKernel_t hθ hσ ht x y using 1
  have hvne : ouVar θ σ t ≠ 0 := (ouVar_pos hθ hσ ht).ne'
  have hexp2 : Real.exp (-θ * t) ^ 2 = Real.exp (-2 * θ * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp2]
  unfold ouMean
  field_simp [hvne]
  ring

/-- **Kolmogorov forward (Fokker–Planck) PDE for the Ornstein–Uhlenbeck process**:
`∂_t p = ∂_y (θ y p) + (σ² / 2) ∂_{yy} p` for `θ > 0, σ > 0, t > 0`. -/
theorem ouKernel_forward_pde {θ σ t : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun τ ↦ ouKernel θ σ τ x y)
      (deriv (fun η ↦ θ * η * ouKernel θ σ t x η) y +
        (σ ^ 2 / 2) * deriv (fun η ↦ deriv (fun ζ ↦ ouKernel θ σ t x ζ) η) y) t := by
  have hdrift : HasDerivAt (fun η ↦ θ * η * ouKernel θ σ t x η)
      ((θ + θ * y * (-(y - ouMean θ t x) / ouVar θ σ t)) * ouKernel θ σ t x y) y := by
    have hlin : HasDerivAt (fun η ↦ θ * η) θ y := by
      simpa using (hasDerivAt_id y).const_mul θ
    convert hlin.mul (hasDerivAt_ouKernel_y hθ hσ ht x y) using 1
    ring
  rw [hdrift.deriv, (hasDerivAt_ouKernel_yy hθ hσ ht x y).deriv]
  convert hasDerivAt_ouKernel_t hθ hσ ht x y using 1
  have hvne : ouVar θ σ t ≠ 0 := (ouVar_pos hθ hσ ht).ne'
  have hvt : σ ^ 2 * Real.exp (-2 * θ * t) = σ ^ 2 - 2 * θ * ouVar θ σ t := by
    unfold ouVar
    field_simp [hθ.ne']
    ring
  rw [hvt]
  field_simp [hvne]
  ring

/-- **Stationary Gaussian invariant density** of the Ornstein–Uhlenbeck process:
`π(y) = (√(π σ² / θ))⁻¹ exp(-θ y² / σ²)`. -/
noncomputable def ouStationary (θ σ y : ℝ) : ℝ :=
  (Real.sqrt (Real.pi * σ ^ 2 / θ))⁻¹ * Real.exp (-θ * y ^ 2 / σ ^ 2)

/-- **Exact normalization of the Ornstein–Uhlenbeck stationary density**:
`∫ y, ouStationary θ σ y = 1` for `θ > 0, σ > 0`. -/
theorem ouStationary_integral {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) :
    ∫ y : ℝ, ouStationary θ σ y = 1 := by
  have hv : 0 < σ ^ 2 / (2 * θ) := by positivity
  have hfun : ∀ y : ℝ, ouStationary θ σ y =
      (Real.sqrt (2 * Real.pi * (σ ^ 2 / (2 * θ))))⁻¹ *
        Real.exp (-((y - 0) ^ 2) / (2 * (σ ^ 2 / (2 * θ)))) := by
    intro y
    unfold ouStationary
    have h1 : 2 * Real.pi * (σ ^ 2 / (2 * θ)) = Real.pi * σ ^ 2 / θ := by
      field_simp [hθ.ne']
    have h2 : -((y - 0) ^ 2) / (2 * (σ ^ 2 / (2 * θ))) = -θ * y ^ 2 / σ ^ 2 := by
      field_simp [hθ.ne', hσ.ne']; ring
    rw [h1, h2]
  simp_rw [hfun]
  exact integral_gaussian_density hv 0

/-- **Stationary Fokker–Planck equation for the Ornstein–Uhlenbeck invariant density**:
`∂_y (θ y π(y)) + (σ² / 2) ∂_{yy} π(y) = 0` for all `y : ℝ` (`σ > 0`). -/
theorem ouStationary_fokker_planck {θ σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    deriv (fun η ↦ θ * η * ouStationary θ σ η) y +
      (σ ^ 2 / 2) * deriv (fun η ↦ deriv (fun ζ ↦ ouStationary θ σ ζ) η) y = 0 := by
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hderiv1 : ∀ η : ℝ, HasDerivAt (fun ζ ↦ ouStationary θ σ ζ)
      ((-2 * θ * η / σ ^ 2) * ouStationary θ σ η) η := fun η ↦ by
    unfold ouStationary
    have harg : HasDerivAt (fun ζ ↦ -θ * ζ ^ 2 / σ ^ 2) (-2 * θ * η / σ ^ 2) η := by
      have h1 : HasDerivAt (fun ζ ↦ -θ * ζ ^ 2) (-θ * (2 * η ^ (2 - 1) * 1)) η :=
        ((hasDerivAt_id η).pow 2).const_mul (-θ)
      convert h1.div_const (σ ^ 2) using 1
      ring
    convert (harg.exp).const_mul (Real.sqrt (Real.pi * σ ^ 2 / θ))⁻¹ using 1
    ring
  have hflux_zero : ∀ η : ℝ,
      θ * η * ouStationary θ σ η + (σ ^ 2 / 2) * deriv (fun ζ ↦ ouStationary θ σ ζ) η = 0 := by
    intro η
    rw [(hderiv1 η).deriv]
    field_simp [hσ2]
    ring
  have hderiv_sum : HasDerivAt
      (fun η ↦ θ * η * ouStationary θ σ η + (σ ^ 2 / 2) * deriv (fun ζ ↦ ouStationary θ σ ζ) η)
      (deriv (fun η ↦ θ * η * ouStationary θ σ η) y +
        (σ ^ 2 / 2) * deriv (fun η ↦ deriv (fun ζ ↦ ouStationary θ σ ζ) η) y) y := by
    have h1 : DifferentiableAt ℝ (fun η ↦ θ * η * ouStationary θ σ η) y :=
      (((hasDerivAt_id y).const_mul θ).mul (hderiv1 y)).differentiableAt
    have h2 : DifferentiableAt ℝ (fun η ↦ deriv (fun ζ ↦ ouStationary θ σ ζ) η) y := by
      have heq : (fun η ↦ deriv (fun ζ ↦ ouStationary θ σ ζ) η) =
          fun η ↦ (-2 * θ * η / σ ^ 2) * ouStationary θ σ η := by
        ext η; exact (hderiv1 η).deriv
      rw [heq]
      have hl : HasDerivAt (fun η ↦ -2 * θ * η / σ ^ 2) (-2 * θ / σ ^ 2) y := by
        simpa using (((hasDerivAt_id y).const_mul (-2 * θ)).div_const (σ ^ 2))
      exact (hl.mul (hderiv1 y)).differentiableAt
    exact (h1.hasDerivAt).add ((h2.hasDerivAt).const_mul (σ ^ 2 / 2))
  have h0 : HasDerivAt
      (fun η ↦ θ * η * ouStationary θ σ η + (σ ^ 2 / 2) * deriv (fun ζ ↦ ouStationary θ σ ζ) η)
      0 y := by
    simpa only [hflux_zero] using hasDerivAt_const y (0 : ℝ)
  exact hderiv_sum.unique h0

end CanonicalDiffusions

end SovietLean.Kolmogorov1931
