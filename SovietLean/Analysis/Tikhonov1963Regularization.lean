module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Tikhonov (1963), *Solution of incorrectly formulated problems and the regularization method*
(«О решении некорректно поставленных задач и методе регуляризации»)

Entry: `entries/analysis/1963-tikhonov-regularization/`.

In his foundational 1963 note in *Doklady Akademii Nauk SSSR* **151**, no. 3, 501–504
(English translation: *Soviet Mathematics. Doklady* **4** (1963), 1035–1038), Andrei Nikolaevich
Tikhonov introduced the variational **regularization method** (now universally known as **Tikhonov
regularization**) for solving ill-posed linear operator equations $A x = y$ where $A^{-1}$ may
fail to exist or fail to be continuous.

Replacing the unregularized residual minimization $\min_x \|A x - y\|^2$ with the stabilized
smoothing functional
$$M^\alpha[x, y] = \|A x - y\|^2 + \alpha \|x\|^2 \qquad (\alpha > 0)$$
transforms an ill-posed inverse problem into a strictly convex, uniformly coercive variational
problem whose unique minimizer $x_\alpha = (A^* A + \alpha I)^{-1} A^* y$ depends continuously on
the observed data $y$ and converges to the minimum-norm exact solution $x^\dagger$ as the noise
level $\delta \to 0^+$ under the parameter choice rule $\alpha(\delta) \to 0$,
$\delta^2 / \alpha(\delta) \to 0$.

## What is formalized

Working on arbitrary real Hilbert spaces $H_1, H_2$ and any bounded linear operator
$A : H_1 \to H_2$ with regularization parameter $\alpha > 0$:

1. **Variational functional, normal operator, and unique global minimizer (1963, §1)**
   (`tikhonovFunctional`, `normalOp`, `normalOp_inner_self`, `normalOp_symmetric`,
   `normalOp_coercive`, `normalOpEquiv`, `normalOp_equiv`, `normalOpEquiv_symm_norm_le`,
   `tikhonovOperator`, `tikhonovSol`, `tikhonovSol_normal_eq`, `tikhonovFunctional_excess`,
   `tikhonov_unique_minimizer`, `tikhonovSol_mem_ker_orthogonal`):
   coercivity and continuous invertibility of $A^* A + \alpha I$ via Lax–Milgram, the exact
   Euler–Lagrange normal equation $(A^* A + \alpha I) x_\alpha = A^* y$, the exact quadratic
   excess identity, existence and uniqueness of the global minimizer, and automatic orthogonality
   $x_\alpha \in (\ker A)^\perp$.
2. **Sharp stability estimates and ill-posedness control (1963, §1)**
   (`tikhonov_stability_sharp`, `tikhonovOperator_norm_le`, `comp_tikhonovOperator_norm_le`):
   the sharp perturbation bounds
   $\|x_\alpha(y_1) - x_\alpha(y_2)\| \le \|y_1 - y_2\| / (2\sqrt{\alpha})$ and
   $\|A(x_\alpha(y_1) - x_\alpha(y_2))\| \le \|y_1 - y_2\|$, together with the operator-norm
   bound $\|(A^* A + \alpha I)^{-1} A^*\| \le 1 / (2\sqrt{\alpha})$.
3. **Convergence as $\alpha \to 0^+$ and noisy regularization convergence as $\delta \to 0^+$
   (Tikhonov's Main Theorem, 1963, §2)**
   (`minNorm_solution_iff`, `minNorm_solution_unique`, `exists_minNorm_solution`,
   `tikhonovSol_norm_le_exact`, `tikhonovSol_error_le_norm`, `tikhonov_source_condition_rate`,
   `orthogonal_range_adjoint`, `topologicalClosure_range_adjoint`,
   `tikhonov_convergence_noiseless`, `tikhonov_convergence_noisy`, `tikhonov_optimal_rate`,
   `tikhonov_optimal_rate_balanced`):
   characterization and existence/uniqueness of the minimum-norm solution
   $x^\dagger \in (\ker A)^\perp$,
   uniform energy bounds, the sharp source-condition bias estimate
   $\|x_\alpha(A x^\dagger) - x^\dagger\| \le (\sqrt{\alpha} / 2) \|w\|$ for $x^\dagger = A^* w$,
   strong convergence $x_\alpha(A x^\dagger) \to x^\dagger$ for every $x^\dagger \in (\ker A)^\perp$
   without source conditions, Tikhonov's noisy convergence theorem under $\alpha(\delta) \to 0$ and
   $\delta^2 / \alpha(\delta) \to 0$, and the optimal $O(\sqrt{\delta})$ convergence rate under
   $\alpha = c \delta$.
4. **Singular-value / ridge-regression spectral filter specialization**
   (`tikhonovFilter`, `tikhonov_singular_mode`, `tikhonov_diagonal_filter`,
   `tikhonovFilter_tendsto_inv`, `tikhonovFilter_zero`, `tikhonovFilter_abs_le`,
   `tikhonovFilter_sqrt_eq`):
   spectral action of Tikhonov regularization on singular modes $A e_i = \sigma_i f_i$,
   $A^* f_i = \sigma_i e_i$ with filter factor $\sigma_i / (\sigma_i^2 + \alpha)$, its limit as
   $\alpha \to 0^+$, and exact sharpness of the constant $1 / (2\sqrt{\alpha})$ at
   $\sigma = \sqrt{\alpha}$.
-/

@[expose] public section

namespace SovietLean.Tikhonov1963

open scoped InnerProductSpace
open Filter Topology

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-! ### Part 1: Tikhonov Variational Functional, Normal Operator & Unique Global Minimizer -/

/-- The **Tikhonov smoothing functional** $M^\alpha[x, y] = \|A x - y\|^2 + \alpha \|x\|^2$
(Tikhonov 1963, §1) balancing data fidelity $\|A x - y\|^2$ against the stabilizing penalty
$\alpha \|x\|^2$. -/
def tikhonovFunctional (A : H₁ →L[ℝ] H₂) (α : ℝ) (y : H₂) (x : H₁) : ℝ :=
  ‖A x - y‖ ^ 2 + α * ‖x‖ ^ 2

/-- The **regularized normal operator** $A^* A + \alpha I : H_1 \to H_1$ associated with the
Euler–Lagrange equation of the Tikhonov functional. -/
noncomputable def normalOp (A : H₁ →L[ℝ] H₂) (α : ℝ) : H₁ →L[ℝ] H₁ :=
  A.adjoint.comp A + α • ContinuousLinearMap.id ℝ H₁

/-- Exact quadratic form of the normal operator:
$\langle (A^* A + \alpha I) x, x \rangle = \|A x\|^2 + \alpha \|x\|^2$. -/
theorem normalOp_inner_self (A : H₁ →L[ℝ] H₂) (α : ℝ) (x : H₁) :
    ⟪normalOp A α x, x⟫_ℝ = ‖A x‖ ^ 2 + α * ‖x‖ ^ 2 := by
  simp only [normalOp, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    inner_smul_left, RCLike.conj_to_real]
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- The normal operator $A^* A + \alpha I$ is symmetric. -/
theorem normalOp_symmetric (A : H₁ →L[ℝ] H₂) (α : ℝ) (u v : H₁) :
    ⟪normalOp A α u, v⟫_ℝ = ⟪u, normalOp A α v⟫_ℝ := by
  simp only [normalOp, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- **Coercivity of the normal operator**:
$\alpha \|x\|^2 \le \langle (A^* A + \alpha I) x, x \rangle$ for every $x \in H_1$. -/
theorem normalOp_coercive (A : H₁ →L[ℝ] H₂) (α : ℝ) (x : H₁) :
    α * ‖x‖ ^ 2 ≤ ⟪normalOp A α x, x⟫_ℝ := by
  rw [normalOp_inner_self]
  linarith [sq_nonneg ‖A x‖]

/-- Continuous bilinear form $B(u, v) = \langle (A^* A + \alpha I) u, v \rangle$ associated with
the Tikhonov normal operator. -/
noncomputable def normalBilin (A : H₁ →L[ℝ] H₂) (α : ℝ) : H₁ →L[ℝ] H₁ →L[ℝ] ℝ :=
  (innerSL ℝ).comp (normalOp A α)

theorem normalBilin_apply (A : H₁ →L[ℝ] H₂) (α : ℝ) (u v : H₁) :
    normalBilin A α u v = ⟪normalOp A α u, v⟫_ℝ :=
  rfl

/-- For $\alpha > 0$, the bilinear form $B(u, v) = \langle (A^* A + \alpha I) u, v \rangle$ is
coercive in the sense of Lax–Milgram with coercivity constant $\alpha$. -/
theorem normalBilin_isCoercive (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) :
    IsCoercive (normalBilin A α) := by
  refine ⟨α, hα, fun x => ?_⟩
  rw [normalBilin_apply]
  simpa [mul_assoc, sq] using normalOp_coercive A α x

/-- For $\alpha > 0$, the normal operator $A^* A + \alpha I$ is a continuous linear equivalence
$H_1 \simeq_L H_1$, obtained via the Lax–Milgram theorem. -/
noncomputable def normalOpEquiv (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) : H₁ ≃L[ℝ] H₁ :=
  (normalBilin_isCoercive A hα).continuousLinearEquivOfBilin

/-- `normalOpEquiv A hα` agrees pointwise with `normalOp A α`. -/
@[simp]
theorem normalOpEquiv_apply (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (x : H₁) :
    normalOpEquiv A hα x = normalOp A α x := by
  apply ext_inner_right ℝ
  intro v
  exact (normalBilin_isCoercive A hα).continuousLinearEquivOfBilin_apply x v

/-- `normalOpEquiv A hα` as a continuous linear map is `normalOp A α`. -/
theorem normalOp_equiv (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) :
    (normalOpEquiv A hα : H₁ →L[ℝ] H₁) = normalOp A α := by
  ext x
  exact normalOpEquiv_apply A hα x

/-- Operator-norm bound on the inverse normal operator:
$\|(A^* A + \alpha I)^{-1} x\| \le \alpha^{-1} \|x\|$. -/
theorem normalOpEquiv_symm_norm_le (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (x : H₁) :
    ‖(normalOpEquiv A hα).symm x‖ ≤ (1 / α) * ‖x‖ := by
  set u := (normalOpEquiv A hα).symm x
  have hu : normalOp A α u = x := by
    rw [← normalOpEquiv_apply A hα u]
    exact (normalOpEquiv A hα).apply_symm_apply x
  have h1 : α * ‖u‖ ^ 2 ≤ ⟪x, u⟫_ℝ := by
    rw [← hu]
    exact normalOp_coercive A α u
  have h2 : ⟪x, u⟫_ℝ ≤ ‖x‖ * ‖u‖ := real_inner_le_norm x u
  have h3 : α * ‖u‖ ^ 2 ≤ ‖x‖ * ‖u‖ := le_trans h1 h2
  by_cases h0 : ‖u‖ = 0
  · rw [h0]
    positivity
  · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm h0)
    have h4 : α * ‖u‖ ≤ ‖x‖ := by nlinarith
    rw [one_div_mul_eq_div, le_div_iff₀' hα]
    exact h4

/-- The **Tikhonov regularization operator**
$R_\alpha = (A^* A + \alpha I)^{-1} A^* : H_2 \to_L H_1$. -/
noncomputable def tikhonovOperator (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) : H₂ →L[ℝ] H₁ :=
  (normalOpEquiv A hα).symm.toContinuousLinearMap.comp A.adjoint

/-- The **Tikhonov regularized solution** $x_\alpha(y) = (A^* A + \alpha I)^{-1} A^* y$
for data $y \in H_2$ and regularization parameter $\alpha > 0$. -/
noncomputable def tikhonovSol (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (y : H₂) : H₁ :=
  tikhonovOperator A hα y

theorem tikhonovSol_eq_apply (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (y : H₂) :
    tikhonovSol A hα y = (normalOpEquiv A hα).symm (A.adjoint y) :=
  rfl

/-- **Exact Euler–Lagrange normal equation**:
$(A^* A + \alpha I) x_\alpha(y) = A^* y$. -/
theorem tikhonovSol_normal_eq (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (y : H₂) :
    normalOp A α (tikhonovSol A hα y) = A.adjoint y := by
  rw [← normalOpEquiv_apply A hα, tikhonovSol_eq_apply]
  exact (normalOpEquiv A hα).apply_symm_apply (A.adjoint y)

/-- **Exact quadratic excess identity** for the Tikhonov functional around its minimizer:
$$M^\alpha[x, y] - M^\alpha[x_\alpha(y), y]
  = \|A(x - x_\alpha(y))\|^2 + \alpha \|x - x_\alpha(y)\|^2.$$ -/
theorem tikhonovFunctional_excess (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (y : H₂) (x : H₁) :
    tikhonovFunctional A α y x - tikhonovFunctional A α y (tikhonovSol A hα y) =
      ‖A (x - tikhonovSol A hα y)‖ ^ 2 + α * ‖x - tikhonovSol A hα y‖ ^ 2 := by
  set x₀ := tikhonovSol A hα y
  set h := x - x₀
  have hx : x = x₀ + h := (add_sub_cancel x₀ x).symm
  have hAx : A x - y = (A x₀ - y) + A h := by
    rw [hx, map_add]
    abel
  have hnorm1 : ‖A x - y‖ ^ 2 = ‖A x₀ - y‖ ^ 2 + 2 * ⟪A x₀ - y, A h⟫_ℝ + ‖A h‖ ^ 2 := by
    rw [hAx, norm_add_sq_real]
  have hnorm2 : ‖x‖ ^ 2 = ‖x₀‖ ^ 2 + 2 * ⟪x₀, h⟫_ℝ + ‖h‖ ^ 2 := by
    rw [hx, norm_add_sq_real]
  have hcross : ⟪A x₀ - y, A h⟫_ℝ + α * ⟪x₀, h⟫_ℝ = 0 := by
    have hne := tikhonovSol_normal_eq A hα y
    have h0 : A.adjoint (A x₀ - y) + α • x₀ = 0 := by
      have hne' : A.adjoint (A x₀) + α • x₀ = A.adjoint y := by
        simpa [normalOp, add_apply, ContinuousLinearMap.comp_apply,
          smul_apply, ContinuousLinearMap.id_apply] using hne
      rw [map_sub]
      rw [sub_add_eq_add_sub, hne', sub_self]
    calc
      ⟪A x₀ - y, A h⟫_ℝ + α * ⟪x₀, h⟫_ℝ
          = ⟪A.adjoint (A x₀ - y), h⟫_ℝ + ⟪α • x₀, h⟫_ℝ := by
              rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, RCLike.conj_to_real]
      _ = ⟪A.adjoint (A x₀ - y) + α • x₀, h⟫_ℝ := by rw [inner_add_left]
      _ = ⟪(0 : H₁), h⟫_ℝ := by rw [h0]
      _ = 0 := inner_zero_left h
  simp only [tikhonovFunctional]
  rw [hnorm1, hnorm2]
  linarith

/-- **Existence and uniqueness of the global minimizer (Tikhonov 1963, §1)**:
$x \in H_1$ minimizes $M^\alpha[\cdot, y]$ globally over $H_1$ if and only if
$x = x_\alpha(y)$. -/
theorem tikhonov_unique_minimizer (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (y : H₂) (x : H₁) :
    (∀ z : H₁, tikhonovFunctional A α y x ≤ tikhonovFunctional A α y z) ↔
      x = tikhonovSol A hα y := by
  constructor
  · intro hmin
    have hle : tikhonovFunctional A α y x - tikhonovFunctional A α y (tikhonovSol A hα y) ≤ 0 :=
      sub_nonpos.mpr (hmin (tikhonovSol A hα y))
    rw [tikhonovFunctional_excess A hα y x] at hle
    have hnorm_sq : ‖x - tikhonovSol A hα y‖ ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ‖A (x - tikhonovSol A hα y)‖]
    have hnorm_zero : ‖x - tikhonovSol A hα y‖ = 0 := by
      nlinarith [norm_nonneg (x - tikhonovSol A hα y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  · rintro rfl z
    have hge : 0 ≤ tikhonovFunctional A α y z - tikhonovFunctional A α y (tikhonovSol A hα y) := by
      rw [tikhonovFunctional_excess A hα y z]
      positivity
    linarith

/-- **Automatic orthogonality to $\ker A$**: every Tikhonov regularized solution lies in
$(\ker A)^\perp$. -/
theorem tikhonovSol_mem_ker_orthogonal (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (y : H₂) :
    tikhonovSol A hα y ∈ (LinearMap.ker A.toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  have hAv : A v = 0 := hv
  have hne := tikhonovSol_normal_eq A hα y
  have hinner : ⟪normalOp A α (tikhonovSol A hα y), v⟫_ℝ = ⟪A.adjoint y, v⟫_ℝ := by
    rw [hne]
  simp only [normalOp, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    inner_smul_left, RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_left,
    hAv, inner_zero_right, zero_add] at hinner
  rw [real_inner_comm]
  exact (mul_eq_zero.mp hinner).resolve_left (ne_of_gt hα)

/-! ### Part 2: Sharp Stability Estimates & Ill-Posedness Control -/

/-- **Sharp data-perturbation stability (Tikhonov 1963, §1)**:
for any $y_1, y_2 \in H_2$ and $\alpha > 0$,
$$\|x_\alpha(y_1) - x_\alpha(y_2)\| \le \frac{\|y_1 - y_2\|}{2\sqrt{\alpha}}
  \quad\text{and}\quad
  \|A(x_\alpha(y_1) - x_\alpha(y_2))\| \le \|y_1 - y_2\|.$$ -/
theorem tikhonov_stability_sharp (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (y₁ y₂ : H₂) :
    ‖tikhonovSol A hα y₁ - tikhonovSol A hα y₂‖ ≤ ‖y₁ - y₂‖ / (2 * Real.sqrt α) ∧
      ‖A (tikhonovSol A hα y₁ - tikhonovSol A hα y₂)‖ ≤ ‖y₁ - y₂‖ := by
  set d := tikhonovSol A hα y₁ - tikhonovSol A hα y₂
  set r := y₁ - y₂
  have hd : d = tikhonovSol A hα r := by
    simp only [d, r, tikhonovSol, map_sub]
  have hne : normalOp A α d = A.adjoint r := by
    rw [hd]
    exact tikhonovSol_normal_eq A hα r
  have hquad : ‖A d‖ ^ 2 + α * ‖d‖ ^ 2 = ⟪r, A d⟫_ℝ := by
    calc
      ‖A d‖ ^ 2 + α * ‖d‖ ^ 2 = ⟪normalOp A α d, d⟫_ℝ := (normalOp_inner_self A α d).symm
      _ = ⟪A.adjoint r, d⟫_ℝ := by rw [hne]
      _ = ⟪r, A d⟫_ℝ := ContinuousLinearMap.adjoint_inner_left A d r
  have hcs : ‖A d‖ ^ 2 + α * ‖d‖ ^ 2 ≤ ‖r‖ * ‖A d‖ := by
    rw [hquad]
    exact real_inner_le_norm r (A d)
  constructor
  · have hsq_le : 4 * α * ‖d‖ ^ 2 ≤ ‖r‖ ^ 2 := by
      nlinarith [sq_nonneg (2 * ‖A d‖ - ‖r‖)]
    have hsqrt_pos : 0 < 2 * Real.sqrt α := by positivity
    rw [le_div_iff₀ hsqrt_pos]
    have hmul_sq : (‖d‖ * (2 * Real.sqrt α)) ^ 2 ≤ ‖r‖ ^ 2 := by
      have : (‖d‖ * (2 * Real.sqrt α)) ^ 2 = 4 * (Real.sqrt α) ^ 2 * ‖d‖ ^ 2 := by ring
      rw [this, Real.sq_sqrt (le_of_lt hα)]
      exact hsq_le
    nlinarith [norm_nonneg d, norm_nonneg r, hsqrt_pos]
  · have hAd_sq : ‖A d‖ ^ 2 ≤ ‖r‖ * ‖A d‖ := by
      nlinarith [sq_nonneg ‖d‖]
    by_cases hAd0 : ‖A d‖ = 0
    · rw [hAd0]
      exact norm_nonneg r
    · have hAd_pos : 0 < ‖A d‖ := lt_of_le_of_ne (norm_nonneg (A d)) (Ne.symm hAd0)
      nlinarith

/-- **Operator-norm bound on the Tikhonov regularization operator**:
$\|(A^* A + \alpha I)^{-1} A^*\| \le \frac{1}{2\sqrt{\alpha}}$. -/
theorem tikhonovOperator_norm_le (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) :
    ‖tikhonovOperator A hα‖ ≤ 1 / (2 * Real.sqrt α) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  have h := (tikhonov_stability_sharp A hα y 0).1
  have h0 : tikhonovSol A hα 0 = 0 := map_zero (tikhonovOperator A hα)
  rw [h0, sub_zero, sub_zero] at h
  calc
    ‖tikhonovOperator A hα y‖ ≤ ‖y‖ / (2 * Real.sqrt α) := h
    _ = 1 / (2 * Real.sqrt α) * ‖y‖ := by ring

/-- The smoothed forward-inverse operator $A R_\alpha = A(A^* A + \alpha I)^{-1} A^*$ is a
contraction: $\|A R_\alpha\| \le 1$. -/
theorem comp_tikhonovOperator_norm_le (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) :
    ‖A.comp (tikhonovOperator A hα)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  have h := (tikhonov_stability_sharp A hα y 0).2
  have h0 : tikhonovSol A hα 0 = 0 := map_zero (tikhonovOperator A hα)
  rw [h0, sub_zero, sub_zero] at h
  simpa [tikhonovSol, ContinuousLinearMap.comp_apply, one_mul] using h

/-! ### Part 3: Convergence as $\alpha \to 0^+$ and Tikhonov's Noisy Convergence Theorem -/

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- **Minimum-norm solution characterization**: $x_0$ minimizes $\|x\|$ among all solutions of
$A x = y$ if and only if $A x_0 = y$ and $x_0 \in (\ker A)^\perp$. -/
theorem minNorm_solution_iff (A : H₁ →L[ℝ] H₂) (y : H₂) (x₀ : H₁) :
    (A x₀ = y ∧ ∀ x : H₁, A x = y → ‖x₀‖ ≤ ‖x‖) ↔
      (A x₀ = y ∧ x₀ ∈ (LinearMap.ker A.toLinearMap)ᗮ) := by
  constructor
  · rintro ⟨hAx₀, hmin⟩
    refine ⟨hAx₀, ?_⟩
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hAv : A v = 0 := hv
    set c := ⟪x₀, v⟫_ℝ
    set d := ‖v‖ ^ 2
    set t := -c / (d + 1)
    have hAt : A (x₀ + t • v) = y := by
      rw [map_add, map_smul, hAx₀, hAv, smul_zero, add_zero]
    have hle : ‖x₀‖ ^ 2 ≤ ‖x₀ + t • v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg x₀) (hmin _ hAt) 2
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hle
    have hquad : 0 ≤ 2 * t * c + t ^ 2 * d := by linarith
    have hpos : 0 < (d + 1) ^ 2 := by positivity
    have hd1 : d + 1 ≠ 0 := by positivity
    have hident : (2 * t * c + t ^ 2 * d) * (d + 1) ^ 2 = -(c ^ 2 * (d + 2)) := by
      dsimp only [t]
      field_simp
      ring
    have hnonpos : c ^ 2 * (d + 2) ≤ 0 := by
      have : 0 ≤ (2 * t * c + t ^ 2 * d) * (d + 1) ^ 2 := mul_nonneg hquad (le_of_lt hpos)
      linarith
    have hc0 : c = 0 := by
      have hd2 : 0 < d + 2 := by positivity
      have hc2 : c ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hnonpos hd2
      nlinarith [sq_nonneg c]
    rw [real_inner_comm]
    exact hc0
  · rintro ⟨hAx₀, horth⟩
    refine ⟨hAx₀, fun x hAx => ?_⟩
    have hker : x - x₀ ∈ LinearMap.ker A.toLinearMap := by
      show A (x - x₀) = 0
      rw [map_sub, hAx, hAx₀, sub_self]
    have hinner : ⟪x₀, x - x₀⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp horth (x - x₀) hker
    have hx : x = x₀ + (x - x₀) := (add_sub_cancel x₀ x).symm
    have hsq : ‖x‖ ^ 2 = ‖x₀‖ ^ 2 + ‖x - x₀‖ ^ 2 := by
      conv_lhs => rw [hx]
      rw [norm_add_sq_real, hinner, mul_zero, add_zero]
    have hle : ‖x₀‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x - x₀‖]
    nlinarith [norm_nonneg x₀, norm_nonneg x]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Uniqueness of the minimum-norm solution $x^\dagger \in (\ker A)^\perp$. -/
theorem minNorm_solution_unique (A : H₁ →L[ℝ] H₂) (y : H₂) {x₁ x₂ : H₁}
    (h₁ : A x₁ = y) (ho₁ : x₁ ∈ (LinearMap.ker A.toLinearMap)ᗮ)
    (h₂ : A x₂ = y) (ho₂ : x₂ ∈ (LinearMap.ker A.toLinearMap)ᗮ) : x₁ = x₂ := by
  have hker : x₁ - x₂ ∈ LinearMap.ker A.toLinearMap := by
    show A (x₁ - x₂) = 0
    rw [map_sub, h₁, h₂, sub_self]
  have horth : x₁ - x₂ ∈ (LinearMap.ker A.toLinearMap)ᗮ := Submodule.sub_mem _ ho₁ ho₂
  have hinner : ⟪x₁ - x₂, x₁ - x₂⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth (x₁ - x₂) hker
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)

omit [CompleteSpace H₂] in
/-- Whenever $A x = y$ is solvable, there exists a unique minimum-norm solution $x^\dagger$. -/
theorem exists_minNorm_solution (A : H₁ →L[ℝ] H₂) {y : H₂} (hy : ∃ x : H₁, A x = y) :
    ∃! x₀ : H₁, A x₀ = y ∧ ∀ x : H₁, A x = y → ‖x₀‖ ≤ ‖x‖ := by
  obtain ⟨x, hx⟩ := hy
  have hclosed : IsClosed (LinearMap.ker A.toLinearMap : Set H₁) :=
    isClosed_eq A.continuous continuous_const
  have : CompleteSpace (LinearMap.ker A.toLinearMap) := hclosed.completeSpace_coe
  have : (LinearMap.ker A.toLinearMap).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (LinearMap.ker A.toLinearMap)
  have hsup : LinearMap.ker A.toLinearMap ⊔ (LinearMap.ker A.toLinearMap)ᗮ = ⊤ :=
    Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hx_mem : x ∈ LinearMap.ker A.toLinearMap ⊔ (LinearMap.ker A.toLinearMap)ᗮ := by
    rw [hsup]
    trivial
  obtain ⟨p, hp_ker, x₀, hx₀_orth, hpx⟩ := Submodule.mem_sup.mp hx_mem
  have hAx₀ : A x₀ = y := by
    have hAp : A p = 0 := hp_ker
    have hsum : A p + A x₀ = y := by rw [← map_add, hpx, hx]
    rw [hAp, zero_add] at hsum
    exact hsum
  refine ⟨x₀, (minNorm_solution_iff A y x₀).mpr ⟨hAx₀, hx₀_orth⟩, ?_⟩
  intro z hz
  obtain ⟨hAz, hz_orth⟩ := (minNorm_solution_iff A y z).mp hz
  exact minNorm_solution_unique A y hAz hz_orth hAx₀ hx₀_orth

/-- **Monotonicity and uniform energy bounds**: if $A x^\dagger = y$, then for every $\alpha > 0$,
$\|x_\alpha(y)\| \le \|x^\dagger\|$ and $\|A x_\alpha(y) - y\| \le \sqrt{\alpha} \|x^\dagger\|$. -/
theorem tikhonovSol_norm_le_exact (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) {x₀ : H₁} {y : H₂}
    (hAx : A x₀ = y) :
    ‖tikhonovSol A hα y‖ ≤ ‖x₀‖ ∧
      ‖A (tikhonovSol A hα y) - y‖ ≤ Real.sqrt α * ‖x₀‖ := by
  have hopt := (tikhonov_unique_minimizer A hα y (tikhonovSol A hα y)).mpr rfl x₀
  simp only [tikhonovFunctional, hAx, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add] at hopt
  constructor
  · have hsq : ‖tikhonovSol A hα y‖ ^ 2 ≤ ‖x₀‖ ^ 2 := by
      nlinarith [sq_nonneg ‖A (tikhonovSol A hα y) - y‖]
    nlinarith [norm_nonneg (tikhonovSol A hα y), norm_nonneg x₀]
  · have hsq : ‖A (tikhonovSol A hα y) - y‖ ^ 2 ≤ (Real.sqrt α * ‖x₀‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hα)]
      nlinarith [sq_nonneg ‖tikhonovSol A hα y‖]
    have hrhs : 0 ≤ Real.sqrt α * ‖x₀‖ := by positivity
    nlinarith [norm_nonneg (A (tikhonovSol A hα y) - y)]

/-- **Uniform bias contraction**: for every $u \in H_1$ and $\alpha > 0$,
$\|x_\alpha(A u) - u\| \le \|u\|$. -/
theorem tikhonovSol_error_le_norm (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (u : H₁) :
    ‖tikhonovSol A hα (A u) - u‖ ≤ ‖u‖ := by
  set e := tikhonovSol A hα (A u) - u
  have hne : normalOp A α e = -(α • u) := by
    rw [map_sub, tikhonovSol_normal_eq A hα (A u)]
    simp only [normalOp, add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply]
    abel
  have hquad : ‖A e‖ ^ 2 + α * ‖e‖ ^ 2 = -α * ⟪u, e⟫_ℝ := by
    calc
      ‖A e‖ ^ 2 + α * ‖e‖ ^ 2 = ⟪normalOp A α e, e⟫_ℝ := (normalOp_inner_self A α e).symm
      _ = ⟪-(α • u), e⟫_ℝ := by rw [hne]
      _ = -α * ⟪u, e⟫_ℝ := by
          rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real]
          ring
  have hcs : -⟪u, e⟫_ℝ ≤ ‖u‖ * ‖e‖ := by
    have := neg_le_abs ⟪u, e⟫_ℝ
    have := abs_real_inner_le_norm u e
    linarith
  have hineq : α * ‖e‖ ^ 2 ≤ α * (‖u‖ * ‖e‖) := by
    nlinarith [sq_nonneg ‖A e‖]
  by_cases he0 : ‖e‖ = 0
  · rw [he0]
    exact norm_nonneg u
  · have he_pos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) (Ne.symm he0)
    have hαe : 0 < α * ‖e‖ := mul_pos hα he_pos
    nlinarith

/-- **Source-condition quantitative convergence rate (sharp factor $1/2$)**:
if $x^\dagger = A^* w$ (the canonical Tikhonov/Engl source condition
$x^\dagger \in \operatorname{ran} A^*$),
then for every $\alpha > 0$,
$$\|x_\alpha(A x^\dagger) - x^\dagger\| \le \frac{\sqrt{\alpha}}{2} \|w\|.$$ -/
theorem tikhonov_source_condition_rate (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α)
    {x₀ : H₁} {w : H₂} (hw : x₀ = A.adjoint w) :
    ‖tikhonovSol A hα (A x₀) - x₀‖ ≤ (Real.sqrt α / 2) * ‖w‖ := by
  set e := tikhonovSol A hα (A x₀) - x₀
  have hne : normalOp A α e = -(α • A.adjoint w) := by
    rw [map_sub, tikhonovSol_normal_eq A hα (A x₀)]
    simp only [normalOp, add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, hw]
    abel
  have hquad : ‖A e‖ ^ 2 + α * ‖e‖ ^ 2 = -α * ⟪w, A e⟫_ℝ := by
    calc
      ‖A e‖ ^ 2 + α * ‖e‖ ^ 2 = ⟪normalOp A α e, e⟫_ℝ := (normalOp_inner_self A α e).symm
      _ = ⟪-(α • A.adjoint w), e⟫_ℝ := by rw [hne]
      _ = -α * ⟪A.adjoint w, e⟫_ℝ := by
          rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real]
          ring
      _ = -α * ⟪w, A e⟫_ℝ := by rw [ContinuousLinearMap.adjoint_inner_left]
  have hcs : -⟪w, A e⟫_ℝ ≤ ‖w‖ * ‖A e‖ := by
    have := neg_le_abs ⟪w, A e⟫_ℝ
    have := abs_real_inner_le_norm w (A e)
    linarith
  have hineq : ‖A e‖ ^ 2 + α * ‖e‖ ^ 2 ≤ α * ‖w‖ * ‖A e‖ := by nlinarith
  have hdisc : α * ‖e‖ ^ 2 ≤ (α ^ 2 / 4) * ‖w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖A e‖ - (α / 2) * ‖w‖)]
  have hsq : ‖e‖ ^ 2 ≤ ((Real.sqrt α / 2) * ‖w‖) ^ 2 := by
    have hrhs : ((Real.sqrt α / 2) * ‖w‖) ^ 2 = (α / 4) * ‖w‖ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hα)]
      ring
    rw [hrhs]
    nlinarith
  have hrhs_nonneg : 0 ≤ (Real.sqrt α / 2) * ‖w‖ := by positivity
  nlinarith [norm_nonneg e]

/-- Fundamental Hilbert-space duality: $(\operatorname{ran} A^*)^\perp = \ker A$. -/
theorem orthogonal_range_adjoint (A : H₁ →L[ℝ] H₂) :
    (LinearMap.range A.adjoint.toLinearMap)ᗮ = LinearMap.ker A.toLinearMap := by
  ext x
  simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · intro h
    have h0 : ⟪A.adjoint (A x), x⟫_ℝ = 0 := h _ ⟨A x, rfl⟩
    rw [ContinuousLinearMap.adjoint_inner_left] at h0
    exact inner_self_eq_zero.mp h0
  · rintro hx _ ⟨y, rfl⟩
    have hx' : A x = 0 := hx
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_left, hx', inner_zero_right]

/-- Density of $\operatorname{ran} A^*$ in $(\ker A)^\perp$:
$\overline{\operatorname{ran} A^*} = (\ker A)^\perp$. -/
theorem topologicalClosure_range_adjoint (A : H₁ →L[ℝ] H₂) :
    (LinearMap.range A.adjoint.toLinearMap).topologicalClosure =
      (LinearMap.ker A.toLinearMap)ᗮ := by
  set K := (LinearMap.range A.adjoint.toLinearMap).topologicalClosure
  have hclosed : IsClosed (K : Set H₁) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hclosed.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hK_orth : Kᗮ = (LinearMap.range A.adjoint.toLinearMap)ᗮ := by
    apply le_antisymm
    · exact Submodule.orthogonal_le (Submodule.le_topologicalClosure _)
    · intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro u hu
      have hsub : (LinearMap.range A.adjoint.toLinearMap : Set H₁) ⊆ {v : H₁ | ⟪v, x⟫_ℝ = 0} :=
        fun v hv => hx v hv
      have hcl : IsClosed {v : H₁ | ⟪v, x⟫_ℝ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      exact closure_minimal hsub hcl hu
  calc
    K = Kᗮᗮ := (Submodule.orthogonal_orthogonal K).symm
    _ = (LinearMap.range A.adjoint.toLinearMap)ᗮᗮ := by rw [hK_orth]
    _ = (LinearMap.ker A.toLinearMap)ᗮ := by rw [orthogonal_range_adjoint A]

/-- **General noiseless convergence without source conditions (Tikhonov 1963, §2)**:
for every $x^\dagger \in (\ker A)^\perp$, the Tikhonov regularized solutions converge strongly
to $x^\dagger$ as $\alpha \to 0^+$. -/
theorem tikhonov_convergence_noiseless (A : H₁ →L[ℝ] H₂) {x₀ : H₁}
    (hx : x₀ ∈ (LinearMap.ker A.toLinearMap)ᗮ) :
    Tendsto (fun α : ℝ => if hα : 0 < α then tikhonovSol A hα (A x₀) else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hx_cl : x₀ ∈ closure (LinearMap.range A.adjoint.toLinearMap : Set H₁) := by
    rw [← Submodule.topologicalClosure_coe, topologicalClosure_range_adjoint A]
    exact hx
  obtain ⟨u, ⟨w, rfl⟩, hu_dist⟩ :=
    Metric.mem_closure_iff.mp hx_cl (ε / 2) (half_pos hε)
  set r := x₀ - A.adjoint w
  have hr : ‖r‖ < ε / 2 := by
    simpa [r, dist_eq_norm] using hu_dist
  set δ := (ε / (‖w‖ + 1)) ^ 2
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun α hα_mem hα_dist => ?_⟩
  have hα : 0 < α := hα_mem
  simp only [hα, ↓reduceDIte, dist_eq_norm]
  have hα_lt : α < δ := by
    simpa [Real.dist_eq, abs_of_pos hα] using hα_dist
  have hsqrt_lt : Real.sqrt α < ε / (‖w‖ + 1) := by
    calc
      Real.sqrt α < Real.sqrt δ := Real.sqrt_lt_sqrt (le_of_lt hα) hα_lt
      _ = ε / (‖w‖ + 1) := Real.sqrt_sq (by positivity)
  have hsplit :
      tikhonovSol A hα (A x₀) - x₀ =
        (tikhonovSol A hα (A (A.adjoint w)) - A.adjoint w) +
          (tikhonovSol A hα (A r) - r) := by
    have hx₀ : x₀ = A.adjoint w + r := (add_sub_cancel (A.adjoint w) x₀).symm
    conv_lhs => rw [hx₀, map_add]
    simp only [tikhonovSol, map_add]
    abel
  have h1 : ‖tikhonovSol A hα (A (A.adjoint w)) - A.adjoint w‖ ≤ (Real.sqrt α / 2) * ‖w‖ :=
    tikhonov_source_condition_rate A hα rfl
  have h2 : ‖tikhonovSol A hα (A r) - r‖ ≤ ‖r‖ :=
    tikhonovSol_error_le_norm A hα r
  have h1_lt : (Real.sqrt α / 2) * ‖w‖ < ε / 2 := by
    have hmul : Real.sqrt α * ‖w‖ < ε := by
      have hle : Real.sqrt α * ‖w‖ ≤ Real.sqrt α * (‖w‖ + 1) := by
        nlinarith [Real.sqrt_nonneg α]
      have hlt : Real.sqrt α * (‖w‖ + 1) < ε := by
        have hpos : 0 < ‖w‖ + 1 := by positivity
        exact (lt_div_iff₀ hpos).mp hsqrt_lt
      linarith
    linarith
  calc
    ‖tikhonovSol A hα (A x₀) - x₀‖
        ≤ ‖tikhonovSol A hα (A (A.adjoint w)) - A.adjoint w‖ +
            ‖tikhonovSol A hα (A r) - r‖ := by
              rw [hsplit]
              exact norm_add_le _ _
    _ ≤ (Real.sqrt α / 2) * ‖w‖ + ‖r‖ := add_le_add h1 h2
    _ < ε / 2 + ε / 2 := add_lt_add h1_lt hr
    _ = ε := add_halves ε

/-- **Tikhonov's Noisy Regularization Convergence Theorem (Tikhonov 1963, §2)**:
suppose $x^\dagger \in (\ker A)^\perp$ solves $A x^\dagger = y$, the observed data $y_\delta$
satisfy $\|y_\delta - y\| \le \delta$, and the regularization parameter $\alpha(\delta) > 0$
satisfies $\alpha(\delta) \to 0$ and $\delta^2 / \alpha(\delta) \to 0$ as $\delta \to 0^+$.
Then the regularized solutions $x_{\alpha(\delta)}(y_\delta)$ converge strongly to $x^\dagger$ as
$\delta \to 0^+$. -/
theorem tikhonov_convergence_noisy (A : H₁ →L[ℝ] H₂) {x₀ : H₁}
    (hx : x₀ ∈ (LinearMap.ker A.toLinearMap)ᗮ)
    (α : ℝ → ℝ) (hα : ∀ δ, 0 < α δ)
    (y_δ : ℝ → H₂) (hnoise : ∀ δ, 0 < δ → ‖y_δ δ - A x₀‖ ≤ δ)
    (hα_zero : Tendsto α (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hratio : Tendsto (fun δ => δ ^ 2 / α δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Tendsto (fun δ => tikhonovSol A (hα δ) (y_δ δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀) := by
  have hα_within : Tendsto α (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within α hα_zero
      (Eventually.of_forall fun δ => hα δ)
  have hbias_sol :
      Tendsto (fun δ => tikhonovSol A (hα δ) (A x₀))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀) := by
    have hcomp := (tikhonov_convergence_noiseless A hx).comp hα_within
    refine hcomp.congr fun δ => ?_
    simp [Function.comp_apply, hα δ]
  have hbias :
      Tendsto (fun δ => ‖tikhonovSol A (hα δ) (A x₀) - x₀‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [tendsto_iff_norm_sub_tendsto_zero] using hbias_sol
  have hvar_bound :
      Tendsto (fun δ => Real.sqrt (δ ^ 2 / α δ) / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsqrt : Tendsto (fun δ => Real.sqrt (δ ^ 2 / α δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hratio
    simpa using hsqrt.div_const 2
  have hsum :
      Tendsto (fun δ => Real.sqrt (δ ^ 2 / α δ) / 2 + ‖tikhonovSol A (hα δ) (A x₀) - x₀‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hvar_bound.add hbias
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ_pos : 0 < δ := hδ
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hstab := (tikhonov_stability_sharp A (hα δ) (y_δ δ) (A x₀)).1
  have hnoise_δ : ‖y_δ δ - A x₀‖ / (2 * Real.sqrt (α δ)) ≤ Real.sqrt (δ ^ 2 / α δ) / 2 := by
    have hle1 : ‖y_δ δ - A x₀‖ / (2 * Real.sqrt (α δ)) ≤ δ / (2 * Real.sqrt (α δ)) :=
      div_le_div_of_nonneg_right (hnoise δ hδ_pos) (by positivity)
    have heq : δ / (2 * Real.sqrt (α δ)) = Real.sqrt (δ ^ 2 / α δ) / 2 := by
      rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq (le_of_lt hδ_pos)]
      ring
    linarith
  have htri :
      ‖tikhonovSol A (hα δ) (y_δ δ) - x₀‖ ≤
        ‖tikhonovSol A (hα δ) (y_δ δ) - tikhonovSol A (hα δ) (A x₀)‖ +
          ‖tikhonovSol A (hα δ) (A x₀) - x₀‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith

/-- **Optimal $O(\sqrt{\delta})$ convergence rate under the source condition**:
when $x^\dagger = A^* w$ and $\|y_\delta - A x^\dagger\| \le \delta$ ($\delta > 0$), choosing
$\alpha = c \delta$ ($c > 0$) achieves the explicit error bound
$$\|x_{c\delta}(y_\delta) - x^\dagger\| \le
  \left(\frac{1}{2\sqrt{c}} + \frac{\sqrt{c}}{2}\|w\|\right) \sqrt{\delta}.$$ -/
theorem tikhonov_optimal_rate (A : H₁ →L[ℝ] H₂) {x₀ : H₁} {w : H₂}
    (hw : x₀ = A.adjoint w) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    {y_δ : H₂} (hnoise : ‖y_δ - A x₀‖ ≤ δ) :
    ‖tikhonovSol A (mul_pos hc hδ) y_δ - x₀‖ ≤
      (1 / (2 * Real.sqrt c) + (Real.sqrt c / 2) * ‖w‖) * Real.sqrt δ := by
  have hα : 0 < c * δ := mul_pos hc hδ
  have htri :
      ‖tikhonovSol A hα y_δ - x₀‖ ≤
        ‖tikhonovSol A hα y_δ - tikhonovSol A hα (A x₀)‖ +
          ‖tikhonovSol A hα (A x₀) - x₀‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hstab :
      ‖tikhonovSol A hα y_δ - tikhonovSol A hα (A x₀)‖ ≤ δ / (2 * Real.sqrt (c * δ)) :=
    le_trans (tikhonov_stability_sharp A hα y_δ (A x₀)).1
      (div_le_div_of_nonneg_right hnoise (by positivity))
  have hbias :
      ‖tikhonovSol A hα (A x₀) - x₀‖ ≤ (Real.sqrt (c * δ) / 2) * ‖w‖ :=
    tikhonov_source_condition_rate A hα hw
  have hsqrt_mul : Real.sqrt (c * δ) = Real.sqrt c * Real.sqrt δ :=
    Real.sqrt_mul (le_of_lt hc) δ
  have hterm1 : δ / (2 * Real.sqrt (c * δ)) = (1 / (2 * Real.sqrt c)) * Real.sqrt δ := by
    rw [hsqrt_mul]
    have hsd : Real.sqrt δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hδ)
    have hsc : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
    have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt (le_of_lt hδ)
    field_simp
    linarith
  have hterm2 : (Real.sqrt (c * δ) / 2) * ‖w‖ = ((Real.sqrt c / 2) * ‖w‖) * Real.sqrt δ := by
    rw [hsqrt_mul]
    ring
  linarith

/-- Optimizing $c = 1 / \|w\|$ in `tikhonov_optimal_rate` (when $w \ne 0$) balances bias and
noise propagation to yield
$\|x_{\delta / \|w\|}(y_\delta) - x^\dagger\| \le \sqrt{\|w\| \delta}$. -/
theorem tikhonov_optimal_rate_balanced (A : H₁ →L[ℝ] H₂) {x₀ : H₁} {w : H₂}
    (hw : x₀ = A.adjoint w) (hw0 : w ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    {y_δ : H₂} (hnoise : ‖y_δ - A x₀‖ ≤ δ) :
    ‖tikhonovSol A (mul_pos (one_div_pos.mpr (norm_pos_iff.mpr hw0)) hδ) y_δ - x₀‖ ≤
      Real.sqrt (‖w‖ * δ) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hc : 0 < 1 / ‖w‖ := one_div_pos.mpr hw_pos
  have h := tikhonov_optimal_rate A hw hδ hc hnoise
  have hcoeff :
      (1 / (2 * Real.sqrt (1 / ‖w‖)) + (Real.sqrt (1 / ‖w‖) / 2) * ‖w‖) * Real.sqrt δ =
        Real.sqrt (‖w‖ * δ) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (le_of_lt hw_pos)]
    have hsw : Real.sqrt ‖w‖ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hw_pos)
    have hsq : Real.sqrt ‖w‖ * Real.sqrt ‖w‖ = ‖w‖ := Real.mul_self_sqrt (le_of_lt hw_pos)
    field_simp
    nlinarith
  linarith

/-! ### Part 4: Singular-Value Filter & Ridge Regression Specialization -/

/-- The **Tikhonov spectral filter factor** $g_\alpha(\sigma) = \frac{\sigma}{\sigma^2 + \alpha}$
damping small singular values $\sigma \ll \sqrt{\alpha}$ while approximating $\sigma^{-1}$ for
$\sigma \gg \sqrt{\alpha}$. -/
noncomputable def tikhonovFilter (α σ : ℝ) : ℝ :=
  σ / (σ ^ 2 + α)

/-- **Action on a singular mode**: if $(e, f, \sigma)$ is a singular triple of $A$
($A e = \sigma f$ and $A^* f = \sigma e$), then Tikhonov regularization maps $f$ to
$\frac{\sigma}{\sigma^2 + \alpha} e$. -/
theorem tikhonov_singular_mode (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α)
    {σ : ℝ} {e : H₁} {f : H₂} (hAe : A e = σ • f) (hAf : A.adjoint f = σ • e) :
    tikhonovSol A hα f = tikhonovFilter α σ • e := by
  apply (normalOpEquiv A hα).injective
  rw [normalOpEquiv_apply, tikhonovSol_normal_eq, normalOpEquiv_apply, map_smul]
  have hden : σ ^ 2 + α ≠ 0 := ne_of_gt (by positivity)
  have hnorm : normalOp A α e = (σ ^ 2 + α) • e := by
    simp only [normalOp, add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, hAe, map_smul, hAf, smul_smul, ← add_smul, sq]
  rw [hnorm, smul_smul, hAf]
  congr 1
  unfold tikhonovFilter
  field_simp

/-- **Finite-dimensional ridge regression / SVD filter formula**: on any finite linear
combination $y = \sum_i c_i f_i$ of singular modes ($A e_i = \sigma_i f_i$,
$A^* f_i = \sigma_i e_i$), Tikhonov regularization applies the exact spectral filter
$x_\alpha(y) = \sum_i \frac{\sigma_i}{\sigma_i^2 + \alpha} c_i e_i$. -/
theorem tikhonov_diagonal_filter {ι : Type*} [Fintype ι] (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α)
    (σ : ι → ℝ) (e : ι → H₁) (f : ι → H₂)
    (hAe : ∀ i, A (e i) = σ i • f i) (hAf : ∀ i, A.adjoint (f i) = σ i • e i)
    (c : ι → ℝ) :
    tikhonovSol A hα (∑ i, c i • f i) = ∑ i, (tikhonovFilter α (σ i) * c i) • e i := by
  simp only [tikhonovSol, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmode : tikhonovOperator A hα (f i) = tikhonovFilter α (σ i) • e i :=
    tikhonov_singular_mode A hα (hAe i) (hAf i)
  rw [hmode, smul_smul, mul_comm]

/-- For every nonzero singular value $\sigma \ne 0$, the Tikhonov filter factor converges to
the exact inverse $\sigma^{-1}$ as $\alpha \to 0^+$. -/
theorem tikhonovFilter_tendsto_inv {σ : ℝ} (hσ : σ ≠ 0) :
    Tendsto (fun α => tikhonovFilter α σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds σ⁻¹) := by
  have hcont : Tendsto (fun α => σ / (σ ^ 2 + α)) (nhds 0) (nhds (σ / (σ ^ 2 + 0))) := by
    apply Tendsto.div tendsto_const_nhds
    · exact tendsto_const_nhds.add tendsto_id
    · simp [hσ]
  have hval : σ / (σ ^ 2 + 0) = σ⁻¹ := by
    rw [add_zero]
    field_simp
  rw [hval] at hcont
  exact hcont.mono_left nhdsWithin_le_nhds

/-- For a vanishing singular value $\sigma = 0$, the Tikhonov filter factor is identically $0$. -/
@[simp]
theorem tikhonovFilter_zero (α : ℝ) : tikhonovFilter α 0 = 0 := by
  simp [tikhonovFilter]

/-- Uniform bound on the Tikhonov filter factor:
$\left|\frac{\sigma}{\sigma^2 + \alpha}\right| \le \frac{1}{2\sqrt{\alpha}}$ for all
$\sigma \in \mathbb{R}$ and $\alpha > 0$. -/
theorem tikhonovFilter_abs_le {α : ℝ} (hα : 0 < α) (σ : ℝ) :
    |tikhonovFilter α σ| ≤ 1 / (2 * Real.sqrt α) := by
  unfold tikhonovFilter
  have hden : 0 < σ ^ 2 + α := by positivity
  rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by positivity), one_mul]
  have hsq : (|σ| - Real.sqrt α) ^ 2 ≥ 0 := sq_nonneg _
  have habs : |σ| ^ 2 = σ ^ 2 := sq_abs σ
  have hsqrt : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt (le_of_lt hα)
  nlinarith

/-- Exact sharpness of the stability constant $1 / (2\sqrt{\alpha})$: the Tikhonov filter factor
attains $\frac{1}{2\sqrt{\alpha}}$ at the critical singular value $\sigma = \sqrt{\alpha}$. -/
theorem tikhonovFilter_sqrt_eq {α : ℝ} (hα : 0 < α) :
    tikhonovFilter α (Real.sqrt α) = 1 / (2 * Real.sqrt α) := by
  unfold tikhonovFilter
  rw [Real.sq_sqrt (le_of_lt hα)]
  have hs : Real.sqrt α ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hα)
  have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt (le_of_lt hα)
  field_simp
  linarith

end SovietLean.Tikhonov1963
