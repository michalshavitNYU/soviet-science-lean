module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# A. M. Lyapunov (1897), *Sur l'instabilité de l'équilibre...*

Full title: *Sur l'instabilité de l'équilibre dans certains cas où la fonction de forces
n'est pas un maximum*.

Entry: `entries/mechanics/1897-lyapunov-instability-equilibrium/`.

**Source.** A. Liapounoff, *Sur l'instabilité de l'équilibre dans certains cas où la fonction de
forces n'est pas un maximum*, *Journal de Mathématiques Pures et Appliquées*, 5e série, tome 3
(1897), pp. 81–94.

**Overview of the paper.** In this landmark 14-page note, Lyapunov presents both his first
(linearization / asymptotic-solution) and second (direct / auxiliary-function) methods for
instability, and applies them to establish two rigorous partial converses to the
Lagrange–Dirichlet stability theorem for conservative holonomic mechanical systems with kinetic
energy $T = T_0(q') + T_1(q, q')$ and force function $U(q) = U_2(q) + U_3(q) + \dots$:

1. **Section 1 (p. 81)**: Recalls the Lagrange–Dirichlet stability criterion (a strict local
   maximum of the force function $U$ implies stability of equilibrium) and states the goal of
   proving instability when $U$ is not a maximum.
2. **Section 2 (pp. 82–86)**: Defines Lyapunov stability and instability of the equilibrium
   $x = 0$ of $\dot{x} = X(x)$ with $X(x) = P x + R(x)$, and states the **Linearization
   Instability Theorem** (if $\det(P - \lambda I) = 0$ has a root with positive real part, then
   $x = 0$ is unstable), proving the real-root case via Poincaré–Lyapunov asymptotic solutions
   $x(t) = f(\alpha e^{\lambda t})$.
3. **Section 3 (pp. 86–88)**: Applies the linearization theorem to a conservative mechanical
   system (**Case 1°**): if the quadratic form $U_2$ can take a positive value, then the
   determining equation of small oscillations has a positive real root $\lambda > 0$, so the
   equilibrium is unstable; moreover, by conservation of energy (*équation des forces vives*),
   instability already occurs in the coordinates $q$ alone.
4. **Section 4 (pp. 88–91)**: Introduces the **Direct Method** and proves **Lyapunov's First
   Instability Theorem** ($V'$ definite, $V V' > 0$ arbitrarily near $0 \implies$ instability)
   and states **Lyapunov's Second Instability Theorem** ($\dot{V} = \lambda V + W$ with
   $\lambda > 0$, $W$ semidefinite, $V$ taking the sign of $W$ arbitrarily near $0 \implies$
   instability).
5. **Section 5 (pp. 91–92)**: Reproves the Linearization Instability Theorem of Section 2 via the
   Second Instability Theorem, solving the algebraic Lyapunov equation
   $\sum_i (Px)_i \partial V/\partial x_i = \lambda V + U$ for a quadratic form $V$.
6. **Section 6 (pp. 92–93)**: Applies the First Instability Theorem using the auxiliary function
   $$V = \sum_{i=1}^n q_i \frac{\partial T}{\partial q'_i},$$
   computing $\dot{V} = 2T + \sum_i q_i \frac{\partial T_1}{\partial q_i} + 2 U_2 + 3 U_3 + \dots$,
   and proves **Case 2°**: if $U_2 = \dots = U_{2m-1} = 0$ and $U_{2m}$ is positive definite
   (so $U$ has a strict local minimum recognized by its lowest-order homogeneous term), then
   $\dot{V}$ is positive definite near $0$ and the equilibrium is unstable.
7. **Section 7 (pp. 93–94)**: Summarizes Cases 1° and 2° and closes with the famous open
   question: *Mais pourra-t-on le démontrer en général?*

## How the formalization matches the paper

- **Norm and cubes.** On `ι → ℝ` (for a finite nonempty index type `ι`), Mathlib's default norm
  is the $\ell_\infty$ norm `‖x‖ = sup_i |x i|`. Thus `‖x‖ < l` is literally Lyapunov's
  `|x₁| < l, ..., |xₙ| < l`, and `Metric.closedBall 0 l` is literally his compact cube (6),
  `|x₁| ≤ l, ..., |xₙ| ≤ l`. For mechanical phase space `(q, q')`, we use `ι = Fin n ⊕ Fin n`.
- **Finite-time exit vs. global existence.** For a general nonlinear ODE $\dot{x} = X(x)$,
  trajectories may blow up in finite time after leaving the ball `‖x‖ ≤ l`. We therefore state
  the core instability theorems in their sharpest trajectory-exit form: *every* trajectory
  starting at a point in `‖x‖ < l` with $V(x_0) > 0$ must hit the boundary `|x_i(t)| = l` at
  some finite `t > 0` (requiring no existence hypothesis). We also package the full
  `IsLyapunovUnstable` corollaries under the standard local-solution assumption.
- **Section 5 algebraic equation.** Rather than diagonalizing $P$ over $\mathbb{C}$, we observe
  that the linear operator $B \mapsto P^T B + B P$ on the finite-dimensional space of symmetric
  matrices has finitely many eigenvalues (as roots of its characteristic polynomial), so for any
  $\alpha > 0$ there exists $\lambda \in (0, \alpha)$ with $P^T B + B P - \lambda B = I$.
  Positivity of $V$ for any real or complex eigenvalue $\alpha + i\beta$ with $\alpha > 0$ then
  follows from a pure real quadratic identity:
  $(2\alpha - \lambda)(V(u) + V(w)) = \|u\|_2^2 + \|w\|_2^2 > 0$.
- **Section 3 positive eigenvalue.** Using compactness of the ellipsoid $\{q : q^T A q = 1\}$,
  the maximum of $q \mapsto q^T B q$ yields an eigenvector $q_* \neq 0$ with $B q_* = \mu A q_*$
  and $\mu > 0$, giving the positive real eigenvalue $\lambda = \sqrt{\mu} > 0$ of the linearized
  mechanical system without needing the full spectral theorem.
- **Section 6 & homogeneous energy-surface extensions.** We formalize the general Riemannian
  kinetic energy $T = T_0 + T_1$ with $T_1 = \frac12 \sum Q_{ij}(q) q'_i q'_j$ (matching Section 6,
  with $Q_{ij}$ symmetric $C^1$ vanishing at $0$), prove Euler's homogeneous function theorem,
  energy conservation $T - U = h$, the exact derivative formula for
  $V = \sum q_i \partial T/\partial q'_i$, Lyapunov's Section 6 theorem (Case 2°), and companion
  energy-surface instability theorems for purely homogeneous potentials $U = U_m$ ($m \ge 2$)
  taking any positive value (both constant metric and general Riemannian metric).
-/

@[expose] public section

open Real Set Filter Topology Metric Finset Matrix

namespace SovietLean.Lyapunov1897

/-! ### Section 1: Stability, instability, and auxiliary-function definitions (Lyapunov §2 & §4) -/

section Definitions

variable {ι : Type*}

/-- A trajectory `x : ℝ → ι → ℝ` solves the autonomous ODE `dx/dt = X(x)` for `t ≥ 0`
(Lyapunov §2, eq. (1), p. 82). -/
def IsODETrajectory (X : (ι → ℝ) → (ι → ℝ)) (x : ℝ → ι → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt x (X (x t)) t

/-- **Lyapunov stability** of the zero equilibrium (Lyapunov §2, pp. 82–83): for every `l > 0`,
there exists `ε > 0` such that every trajectory starting with `|x_i(0)| < ε` for all `i`
satisfies `|x_i(t)| < l` for all `t > 0` and all `i`. -/
def IsLyapunovStable (X : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ l > 0, ∃ ε > 0, ∀ x : ℝ → ι → ℝ, IsODETrajectory X x →
    (∀ i, |x 0 i| < ε) → ∀ t > 0, ∀ i, |x t i| < l

/-- **Lyapunov instability** of the zero equilibrium (Lyapunov §2, p. 83): there exists `l > 0`
such that for every `ε > 0`, there is a trajectory starting with `|x_i(0)| < ε` for all `i`
that reaches `|x_i(t)| = l` for some `t > 0` and some `i`. -/
def IsLyapunovUnstable (X : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∃ l > 0, ∀ ε > 0, ∃ x : ℝ → ι → ℝ, IsODETrajectory X x ∧
    (∀ i, |x 0 i| < ε) ∧ ∃ t > 0, ∃ i, |x t i| = l

/-- An unstable equilibrium is not stable. -/
theorem unstable_not_stable {X : (ι → ℝ) → (ι → ℝ)} (hu : IsLyapunovUnstable X) :
    ¬ IsLyapunovStable X := by
  intro hs
  obtain ⟨l, hl, hU⟩ := hu
  obtain ⟨ε, hε, hS⟩ := hs l hl
  obtain ⟨x, hx, hx0, t, ht, i, hit⟩ := hU ε hε
  have hlt := hS x hx hx0 t ht i
  linarith

/-- A trajectory `IsODETrajectory X x` is continuous on `[0, ∞)`. -/
lemma isODETrajectory_continuousOn {X : (ι → ℝ) → (ι → ℝ)} {x : ℝ → ι → ℝ}
    (hx : IsODETrajectory X x) : ContinuousOn x (Ici 0) :=
  fun t ht ↦ continuousWithinAt_pi.2 fun i ↦
    ((hasDerivAt_pi.1 (hx t ht)) i).continuousAt.continuousWithinAt

variable [Fintype ι]

/-- Positive definiteness on the closed cube `‖x‖ ≤ l` (Lyapunov §4, *fonction définie positive*,
p. 89): `f 0 = 0` and `f x > 0` for all `0 < ‖x‖ ≤ l`. -/
def IsPosDefOnBall (f : (ι → ℝ) → ℝ) (l : ℝ) : Prop :=
  f 0 = 0 ∧ ∀ x : ι → ℝ, ‖x‖ ≤ l → x ≠ 0 → 0 < f x

/-- Positive semidefiniteness on the closed cube `‖x‖ ≤ l` (Lyapunov §4, *fonction de signe
invariable*, p. 89). -/
def IsPosSemidefOnBall (f : (ι → ℝ) → ℝ) (l : ℝ) : Prop :=
  f 0 = 0 ∧ ∀ x : ι → ℝ, ‖x‖ ≤ l → 0 ≤ f x

/-- `V'` is the orbital (total time) derivative of `V` along trajectories of `X` inside the
closed cube `‖x‖ ≤ l`. -/
def HasOrbitalDeriv (X : (ι → ℝ) → (ι → ℝ)) (V V' : (ι → ℝ) → ℝ) (l : ℝ) : Prop :=
  ∀ x : ℝ → ι → ℝ, IsODETrajectory X x → ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ l →
    HasDerivAt (fun s ↦ V (x s)) (V' (x t)) t

/-- Chain rule: if `V` has Fréchet derivative `fV x` on `‖x‖ ≤ l`, then `V'(x) = fV x (X x)` is
its orbital derivative along trajectories of `X`. -/
theorem hasOrbitalDeriv_of_hasFDerivAt {X : (ι → ℝ) → (ι → ℝ)} {V : (ι → ℝ) → ℝ}
    {fV : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} {l : ℝ}
    (hV : ∀ x, ‖x‖ ≤ l → HasFDerivAt V (fV x) x) :
    HasOrbitalDeriv X V (fun x ↦ fV x (X x)) l := by
  intro x hx t ht hxt
  exact (hV (x t) hxt).comp_hasDerivAt t (hx t ht)

/-- On `ι → ℝ`, `‖x‖ < l` is equivalent to `∀ i, |x i| < l` (for `l > 0`). -/
lemma norm_lt_iff_forall_abs_lt {l : ℝ} (hl : 0 < l) (x : ι → ℝ) :
    ‖x‖ < l ↔ ∀ i, |x i| < l := by
  rw [pi_norm_lt_iff hl]
  simp [Real.norm_eq_abs]

/-- On `ι → ℝ`, `‖x‖ ≤ l` is equivalent to `∀ i, |x i| ≤ l` (for `l ≥ 0`). -/
lemma norm_le_iff_forall_abs_le {l : ℝ} (hl : 0 ≤ l) (x : ι → ℝ) :
    ‖x‖ ≤ l ↔ ∀ i, |x i| ≤ l := by
  rw [pi_norm_le_iff_of_nonneg hl]
  simp [Real.norm_eq_abs]

/-- If `ι` is nonempty and `‖x‖ = l` with `l > 0`, then some coordinate attains `|x i| = l`. -/
lemma exists_abs_eq_of_norm_eq [Nonempty ι] {l : ℝ} (hl : 0 < l) {x : ι → ℝ} (hx : ‖x‖ = l) :
    ∃ i : ι, |x i| = l := by
  have hle : ∀ i, |x i| ≤ l := (norm_le_iff_forall_abs_le hl.le x).1 hx.le
  by_contra h
  push Not at h
  have hlt : ∀ i, |x i| < l := fun i ↦ lt_of_le_of_ne (hle i) (h i)
  have : ‖x‖ < l := (norm_lt_iff_forall_abs_lt hl x).2 hlt
  linarith

/-- Intermediate value boundary-hitting lemma: if a continuous curve `x : ℝ → ι → ℝ` starts
strictly inside `‖x 0‖ < l` and leaves the closed ball `‖x‖ ≤ l` (or hits `l ≤ ‖x t₁‖`) at some
`t₁ > 0`, then it hits `|x t i| = l` for some `t ∈ (0, t₁]` and some coordinate `i`. -/
lemma exists_hit_boundary [Nonempty ι] {x : ℝ → ι → ℝ} {l : ℝ} (hl : 0 < l)
    (hcont : ContinuousOn x (Ici 0)) (h0 : ‖x 0‖ < l) (hexit : ∃ t₁ > 0, l ≤ ‖x t₁‖) :
    ∃ t > 0, ∃ i : ι, |x t i| = l := by
  obtain ⟨t₁, ht₁, hnorm⟩ := hexit
  have hcn : ContinuousOn (fun t ↦ ‖x t‖) (Icc 0 t₁) :=
    (hcont.mono Icc_subset_Ici_self).norm
  have hmem : l ∈ Icc ‖x 0‖ ‖x t₁‖ := ⟨h0.le, hnorm⟩
  obtain ⟨t, ht, htnorm⟩ := intermediate_value_Icc ht₁.le hcn hmem
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · linarith
    · exact hlt
  obtain ⟨i, hi⟩ := exists_abs_eq_of_norm_eq hl htnorm
  exact ⟨t, htpos, i, hi⟩

end Definitions

section ScalarCalculus

/-- Mean value lower bound: if `g : ℝ → ℝ` has derivative `g'(t) ≥ μ` on `[0, T]`, then
`g(T) ≥ g(0) + μ * T`. -/
lemma linear_lower_bound_of_hasDerivAt {g g' : ℝ → ℝ} {μ T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt g (g' t) t) (hμ : ∀ t ∈ Icc 0 T, μ ≤ g' t) :
    g 0 + μ * T ≤ g T := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp
  · have hcont : ContinuousOn g (Icc 0 T) :=
      fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Ioo 0 T, HasDerivAt g (g' t) t :=
      fun t ht ↦ hd t (Ioo_subset_Icc_self ht)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hTpos hcont hdiff
    have hge : μ ≤ g' c := hμ c (Ioo_subset_Icc_self hc)
    rw [hslope] at hge
    have hsub : 0 < T - 0 := by linarith
    rw [le_div_iff₀ hsub] at hge
    linarith

/-- Non-decreasing criterion: if `g` has derivative `≥ 0` on `[0, T]`, then `g 0 ≤ g T`. -/
lemma le_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt g (g' t) t) (h0 : ∀ t ∈ Icc 0 T, 0 ≤ g' t) :
    g 0 ≤ g T := by
  have h := linear_lower_bound_of_hasDerivAt hT hd h0
  linarith

/-- Non-increasing criterion: if `g` has derivative `≤ 0` on `[0, T]`, then `g T ≤ g 0`. -/
lemma le_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt g (g' t) t) (h0 : ∀ t ∈ Icc 0 T, g' t ≤ 0) :
    g T ≤ g 0 := by
  have h := linear_lower_bound_of_hasDerivAt (g := fun t ↦ -g t) (g' := fun t ↦ -g' t) (μ := 0)
    hT (fun t ht ↦ (hd t ht).neg) (fun t ht ↦ neg_nonneg.2 (h0 t ht))
  linarith

end ScalarCalculus

/-! ### Section 2: Section 1 benchmark — Lyapunov and Dirichlet–Lagrange stability (p. 81) -/

section StabilityBenchmark

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Lyapunov's Stability Theorem** (direct method benchmark for Section 1, p. 81):
if `V` is continuous and positive definite on `‖x‖ ≤ l₀`, and its orbital derivative satisfies
`V' ≤ 0` on `‖x‖ ≤ l₀`, then the zero equilibrium is Lyapunov stable. -/
theorem lyapunov_stability_theorem {X : (ι → ℝ) → (ι → ℝ)} {V V' : (ι → ℝ) → ℝ} {l₀ : ℝ}
    (hl₀ : 0 < l₀) (hVcont : ContinuousOn V (closedBall 0 l₀))
    (hVpos : IsPosDefOnBall V l₀) (hV' : HasOrbitalDeriv X V V' l₀)
    (hV'le : ∀ x, ‖x‖ ≤ l₀ → V' x ≤ 0) :
    IsLyapunovStable X := by
  intro l hl
  set r := min l l₀
  have hr : 0 < r := lt_min hl hl₀
  have hrl : r ≤ l := min_le_left l l₀
  have hrl₀ : r ≤ l₀ := min_le_right l l₀
  let S : Set (ι → ℝ) := {x | ‖x‖ = r}
  have hS_sub : S ⊆ closedBall 0 l₀ := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]; exact le_trans hx.le hrl₀
  have hS_closed : IsClosed S := isClosed_eq continuous_norm continuous_const
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : ι → ℝ) l₀).of_isClosed_subset hS_closed hS_sub
  have hS_nonempty : S.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨fun _ ↦ r, ?_⟩
    change ‖(fun _ : ι ↦ r)‖ = r
    have hle : ‖(fun _ : ι ↦ r)‖ ≤ r :=
      (norm_le_iff_forall_abs_le hr.le _).2 (fun _ ↦ by rw [abs_of_pos hr])
    have hge : r ≤ ‖(fun _ : ι ↦ r)‖ := by
      have := norm_le_pi_norm (fun _ : ι ↦ r) i₀
      rw [Real.norm_eq_abs, abs_of_pos hr] at this
      exact this
    exact le_antisymm hle hge
  obtain ⟨x_min, hx_min_S, hmin⟩ := hS_compact.exists_isMinOn hS_nonempty (hVcont.mono hS_sub)
  have hx_min_ne : x_min ≠ 0 := by
    intro h0; have : ‖x_min‖ = 0 := by simp [h0]
    have : ‖x_min‖ = r := hx_min_S
    linarith
  have hm_pos : 0 < V x_min := hVpos.2 x_min (le_trans hx_min_S.le hrl₀) hx_min_ne
  have hcont0 : ContinuousAt V 0 :=
    hVcont.continuousAt (closedBall_mem_nhds 0 hl₀)
  have hlt_nhds : ∀ᶠ a in 𝓝 (0 : ι → ℝ), V a < V x_min := by
    have hopen : IsOpen {y : ℝ | y < V x_min} := isOpen_Iio
    have h0mem : V 0 ∈ {y : ℝ | y < V x_min} := by simp [hVpos.1, hm_pos]
    exact hcont0.preimage_mem_nhds (hopen.mem_nhds h0mem)
  rw [Metric.eventually_nhds_iff] at hlt_nhds
  obtain ⟨δ, hδ, hVlt⟩ := hlt_nhds
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  intro x hx hx0 t ht
  have hx0_norm : ‖x 0‖ < min δ r := (norm_lt_iff_forall_abs_lt (lt_min hδ hr) (x 0)).2 hx0
  have hx0_lt_r : ‖x 0‖ < r := lt_of_lt_of_le hx0_norm (min_le_right δ r)
  have hx0_lt_δ : ‖x 0‖ < δ := lt_of_lt_of_le hx0_norm (min_le_left δ r)
  have hVx0_lt : V (x 0) < V x_min := hVlt (by simpa [dist_zero_right] using hx0_lt_δ)
  have hstay : ‖x t‖ < r := by
    by_contra hge
    push Not at hge
    let E : Set ℝ := {s ∈ Icc 0 t | r ≤ ‖x s‖}
    have hcont_x : ContinuousOn x (Icc 0 t) :=
      (isODETrajectory_continuousOn hx).mono Icc_subset_Ici_self
    have hE_closed : IsClosed E :=
      hcont_x.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hE_compact : IsCompact E :=
      isCompact_Icc.of_isClosed_subset hE_closed (fun s hs ↦ hs.1)
    have hE_ne : E.Nonempty := ⟨t, ⟨⟨ht.le, le_rfl⟩, hge⟩⟩
    obtain ⟨t_star, ht_star_E, ht_star_min⟩ := hE_compact.exists_isMinOn hE_ne continuousOn_id
    have ht_star_pos : 0 < t_star := by
      rcases eq_or_lt_of_le ht_star_E.1.1 with h0 | hpos
      · have := ht_star_E.2; rw [← h0] at this; linarith
      · exact hpos
    have hbound : ∀ s ∈ Icc 0 t_star, ‖x s‖ ≤ r := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with hs_eq | hslt
      · rw [hs_eq]
        by_contra hgt
        push Not at hgt
        have hcn : ContinuousOn (fun u ↦ ‖x u‖) (Icc 0 t_star) :=
          (hcont_x.mono (Icc_subset_Icc_right ht_star_E.1.2)).norm
        obtain ⟨u, hu, hunorm⟩ :=
          intermediate_value_Icc ht_star_pos.le hcn ⟨hx0_lt_r.le, hgt.le⟩
        have hu_ne : u ≠ t_star := by intro h; rw [h] at hunorm; linarith
        have hu_lt : u < t_star := lt_of_le_of_ne hu.2 hu_ne
        have hu_E : u ∈ E := ⟨⟨hu.1, le_trans hu.2 ht_star_E.1.2⟩, hunorm.ge⟩
        have hmin_u : t_star ≤ u := ht_star_min hu_E
        linarith
      · by_contra hgt
        push Not at hgt
        have hs_E : s ∈ E := ⟨⟨hs.1, le_trans hs.2 ht_star_E.1.2⟩, hgt.le⟩
        have hmin_s : t_star ≤ s := ht_star_min hs_E
        linarith
    have hnorm_eq : ‖x t_star‖ = r :=
      le_antisymm (hbound t_star ⟨ht_star_pos.le, le_rfl⟩) ht_star_E.2
    have hVle : V (x t_star) ≤ V (x 0) :=
      le_of_hasDerivAt_nonpos ht_star_pos.le
        (fun s hs ↦ hV' x hx s hs.1 (le_trans (hbound s hs) hrl₀))
        (fun s hs ↦ hV'le (x s) (le_trans (hbound s hs) hrl₀))
    have hVge : V x_min ≤ V (x t_star) := hmin hnorm_eq
    linarith
  exact (norm_lt_iff_forall_abs_lt hl (x t)).1 (lt_of_lt_of_le hstay hrl)

/-- **Dirichlet–Lagrange Stability Theorem** (Lyapunov §1, p. 81):
for a conservative mechanical system whose energy `E(q, v) = T(q, v) - U(q)` is conserved along
trajectories, with `T(q, v)` continuous and positive definite in `v` (uniformly for small `q`) and
force function `U` continuous with a strict local maximum at `q = 0` (`U 0 = 0`, `U q < 0` for
`0 < ‖q‖ ≤ l₀`), the equilibrium `(0, 0)` is Lyapunov stable. -/
theorem dirichlet_lagrange_stability {n : ℕ} [NeZero n]
    {X : (Fin n ⊕ Fin n → ℝ) → (Fin n ⊕ Fin n → ℝ)}
    {T : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {U : (Fin n → ℝ) → ℝ} {l₀ cT : ℝ}
    (hl₀ : 0 < l₀) (hcT : 0 < cT)
    (hTcont : ContinuousOn (fun z : Fin n ⊕ Fin n → ℝ ↦ T (z ∘ Sum.inl) (z ∘ Sum.inr))
      (closedBall 0 l₀))
    (hT0 : T 0 0 = 0)
    (hTlb : ∀ q v, ‖q‖ ≤ l₀ → ‖v‖ ≤ l₀ → cT * ‖v‖ ^ 2 ≤ T q v)
    (hUcont : ContinuousOn U (closedBall 0 l₀))
    (hUmax : U 0 = 0 ∧ ∀ q : Fin n → ℝ, ‖q‖ ≤ l₀ → q ≠ 0 → U q < 0)
    (hcons : ∀ x : ℝ → Fin n ⊕ Fin n → ℝ, IsODETrajectory X x →
      ∀ t ≥ 0, ‖x t‖ ≤ l₀ →
        HasDerivAt (fun s ↦ T (x s ∘ Sum.inl) (x s ∘ Sum.inr) - U (x s ∘ Sum.inl)) 0 t) :
    IsLyapunovStable X := by
  let V : (Fin n ⊕ Fin n → ℝ) → ℝ := fun z ↦ T (z ∘ Sum.inl) (z ∘ Sum.inr) - U (z ∘ Sum.inl)
  have hq_norm : ∀ z : Fin n ⊕ Fin n → ℝ, ‖z ∘ Sum.inl‖ ≤ ‖z‖ := fun z ↦ by
    rw [norm_le_iff_forall_abs_le (norm_nonneg z)]
    intro i
    have := norm_le_pi_norm z (Sum.inl i)
    simpa [Real.norm_eq_abs] using this
  have hv_norm : ∀ z : Fin n ⊕ Fin n → ℝ, ‖z ∘ Sum.inr‖ ≤ ‖z‖ := fun z ↦ by
    rw [norm_le_iff_forall_abs_le (norm_nonneg z)]
    intro i
    have := norm_le_pi_norm z (Sum.inr i)
    simpa [Real.norm_eq_abs] using this
  have hVcont : ContinuousOn V (closedBall 0 l₀) := by
    have hUcomp : ContinuousOn (fun z : Fin n ⊕ Fin n → ℝ ↦ U (z ∘ Sum.inl)) (closedBall 0 l₀) := by
      refine hUcont.comp (f := fun z : Fin n ⊕ Fin n → ℝ ↦ z ∘ Sum.inl) ?_ ?_
      · exact (continuous_pi fun i ↦ continuous_apply (Sum.inl i)).continuousOn
      · intro z hz
        rw [mem_closedBall_zero_iff] at hz ⊢
        exact le_trans (hq_norm z) hz
    exact hTcont.sub hUcomp
  have hVpos : IsPosDefOnBall V l₀ := by
    refine ⟨?_, ?_⟩
    · change T ((0 : Fin n ⊕ Fin n → ℝ) ∘ Sum.inl) ((0 : Fin n ⊕ Fin n → ℝ) ∘ Sum.inr) -
        U ((0 : Fin n ⊕ Fin n → ℝ) ∘ Sum.inl) = 0
      change T 0 0 - U 0 = 0
      rw [hT0, hUmax.1, sub_zero]
    · intro z hz hzne
      have hqle : ‖z ∘ Sum.inl‖ ≤ l₀ := le_trans (hq_norm z) hz
      have hvle : ‖z ∘ Sum.inr‖ ≤ l₀ := le_trans (hv_norm z) hz
      have hTge := hTlb (z ∘ Sum.inl) (z ∘ Sum.inr) hqle hvle
      by_cases hq0 : z ∘ Sum.inl = 0
      · have hvne : z ∘ Sum.inr ≠ 0 := by
          intro hv0; apply hzne; funext s
          cases s with
          | inl i => exact congrFun hq0 i
          | inr i => exact congrFun hv0 i
        have hvpos : 0 < ‖z ∘ Sum.inr‖ := norm_pos_iff.2 hvne
        have hTpos : 0 < T (z ∘ Sum.inl) (z ∘ Sum.inr) := by
          have : 0 < cT * ‖z ∘ Sum.inr‖ ^ 2 := by positivity
          linarith
        change 0 < T (z ∘ Sum.inl) (z ∘ Sum.inr) - U (z ∘ Sum.inl)
        rw [hq0] at hTpos ⊢
        rw [hUmax.1, sub_zero]
        exact hTpos
      · have hUneg : U (z ∘ Sum.inl) < 0 := hUmax.2 (z ∘ Sum.inl) hqle hq0
        have hTnonneg : 0 ≤ T (z ∘ Sum.inl) (z ∘ Sum.inr) :=
          le_trans (by positivity : (0 : ℝ) ≤ cT * ‖z ∘ Sum.inr‖ ^ 2) hTge
        change 0 < T (z ∘ Sum.inl) (z ∘ Sum.inr) - U (z ∘ Sum.inl)
        linarith
  have horb : HasOrbitalDeriv X V (fun _ ↦ 0) l₀ := fun x hx t ht hxt ↦ hcons x hx t ht hxt
  exact lyapunov_stability_theorem hl₀ hVcont hVpos horb (fun _ _ ↦ le_rfl)

end StabilityBenchmark

/-! ### Section 3: Lyapunov's First and Second Instability Theorems (Lyapunov §4, pp. 88–91) -/

section DirectMethodInstability

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Lyapunov's First Instability Theorem — Finite-Time Exit** (Lyapunov §4, First Proposition,
pp. 89–90): if `V, V'` are continuous on `‖x‖ ≤ l`, `V 0 = 0`, `V'` is positive definite on
`‖x‖ ≤ l`, and `d/dt V(x(t)) = V'(x(t))` along trajectories while `‖x(t)‖ ≤ l`, then **every**
trajectory starting with `‖x 0‖ < l` and `V(x 0) > 0` must reach `|x_i(t)| = l` for some `t > 0`
and some coordinate `i`.

This follows Lyapunov's exact proof on pp. 89–90: on the compact set `{‖x‖ ≤ l, V(x) ≥ V(x 0)}`
(which avoids `0`), `V'` has a positive minimum `μ > 0`, forcing `V(x t) ≥ V(x 0) + μ t`, which
contradicts the upper bound of `V` on `‖x‖ ≤ l`. -/
theorem lyapunov_first_instability_exit {X : (ι → ℝ) → (ι → ℝ)} {V V' : (ι → ℝ) → ℝ} {l : ℝ}
    (hl : 0 < l)
    (hVcont : ContinuousOn V (closedBall 0 l))
    (hV'cont : ContinuousOn V' (closedBall 0 l))
    (hV0 : V 0 = 0)
    (hV'pos : IsPosDefOnBall V' l)
    (horb : HasOrbitalDeriv X V V' l)
    {x : ℝ → ι → ℝ} (hx : IsODETrajectory X x)
    (hx0_norm : ‖x 0‖ < l) (hx0_pos : 0 < V (x 0)) :
    ∃ t > 0, ∃ i : ι, |x t i| = l := by
  refine exists_hit_boundary hl (isODETrajectory_continuousOn hx) hx0_norm ?_
  by_contra hstay
  push Not at hstay
  have hle : ∀ t ≥ 0, ‖x t‖ ≤ l := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · exact hx0_norm.le
    · exact (hstay t htpos).le
  have hV_ge : ∀ t ≥ 0, V (x 0) ≤ V (x t) := fun t ht ↦
    le_of_hasDerivAt_nonneg ht
      (fun s hs ↦ horb x hx s hs.1 (hle s hs.1))
      (fun s hs ↦ by
        by_cases h0 : x s = 0
        · rw [h0, hV'pos.1]
        · exact (hV'pos.2 (x s) (hle s hs.1) h0).le)
  let K : Set (ι → ℝ) := {y ∈ closedBall 0 l | V (x 0) ≤ V y}
  have hK_sub : K ⊆ closedBall 0 l := fun y hy ↦ hy.1
  have hK_closed : IsClosed K :=
    hVcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ι → ℝ) l).of_isClosed_subset hK_closed hK_sub
  have hK_ne : K.Nonempty := ⟨x 0, by rw [mem_closedBall_zero_iff]; exact hx0_norm.le, le_rfl⟩
  obtain ⟨y_min, hy_min_K, hmin⟩ := hK_compact.exists_isMinOn hK_ne (hV'cont.mono hK_sub)
  have hy_min_ne : y_min ≠ 0 := by
    intro h0; have := hy_min_K.2; rw [h0, hV0] at this; linarith
  have hμ_pos : 0 < V' y_min :=
    hV'pos.2 y_min (mem_closedBall_zero_iff.1 hy_min_K.1) hy_min_ne
  have hB_ne : (closedBall (0 : ι → ℝ) l).Nonempty := ⟨0, mem_closedBall_self hl.le⟩
  obtain ⟨y_max, _, hmax⟩ := (isCompact_closedBall (0 : ι → ℝ) l).exists_isMaxOn hB_ne hVcont
  let T : ℝ := (V y_max - V (x 0) + 1) / V' y_min
  have hV0_le_max : V (x 0) ≤ V y_max :=
    hmax (mem_closedBall_zero_iff.2 hx0_norm.le)
  have hT_pos : 0 < T := div_pos (by linarith) hμ_pos
  have hgrowth : V (x 0) + V' y_min * T ≤ V (x T) :=
    linear_lower_bound_of_hasDerivAt hT_pos.le
      (fun s hs ↦ horb x hx s hs.1 (hle s hs.1))
      (fun s hs ↦ hmin ⟨mem_closedBall_zero_iff.2 (hle s hs.1), hV_ge s hs.1⟩)
  have hbound : V (x T) ≤ V y_max := hmax (mem_closedBall_zero_iff.2 (hle T hT_pos.le))
  have hcalc : V (x 0) + V' y_min * T = V y_max + 1 := by
    dsimp [T]; field_simp [hμ_pos.ne']; ring
  linarith

/-- **Lyapunov's First Instability Theorem** (Lyapunov §4, First Proposition, pp. 89–91):
full sign-symmetric statement (`V'` positive definite or negative definite on `‖x‖ ≤ l`, with
`V(a) * V'(a) > 0` achievable arbitrarily close to `0`). Given local trajectories from small
initial data, the zero equilibrium is Lyapunov unstable. -/
theorem lyapunov_first_instability_theorem {X : (ι → ℝ) → (ι → ℝ)} {V V' : (ι → ℝ) → ℝ} {l : ℝ}
    (hl : 0 < l)
    (hVcont : ContinuousOn V (closedBall 0 l))
    (hV'cont : ContinuousOn V' (closedBall 0 l))
    (hV0 : V 0 = 0)
    (hV'def : IsPosDefOnBall V' l ∨ IsPosDefOnBall (fun x ↦ -V' x) l)
    (hVV' : ∀ ε > 0, ∃ a : ι → ℝ, (∀ i, |a i| < ε) ∧ 0 < V a * V' a)
    (horb : HasOrbitalDeriv X V V' l)
    (hsol : ∀ a : ι → ℝ, ‖a‖ < l → ∃ x : ℝ → ι → ℝ, IsODETrajectory X x ∧ x 0 = a) :
    IsLyapunovUnstable X := by
  refine ⟨l, hl, fun ε hε ↦ ?_⟩
  obtain ⟨a, ha_lt, ha_prod⟩ := hVV' (min ε l) (lt_min hε hl)
  have ha_norm_min : ‖a‖ < min ε l := (norm_lt_iff_forall_abs_lt (lt_min hε hl) a).2 ha_lt
  have ha_norm_l : ‖a‖ < l := lt_of_lt_of_le ha_norm_min (min_le_right ε l)
  have ha_lt_ε : ∀ i, |a i| < ε := fun i ↦ lt_of_lt_of_le (ha_lt i) (min_le_left ε l)
  obtain ⟨x, hx, hx0⟩ := hsol a ha_norm_l
  have ha_ne : a ≠ 0 := by intro h0; rw [h0, hV0, zero_mul] at ha_prod; linarith
  rcases hV'def with hpos | hneg
  · have hV'a : 0 < V' a := hpos.2 a ha_norm_l.le ha_ne
    have hVa : 0 < V a := pos_of_mul_pos_left ha_prod hV'a.le
    refine ⟨x, hx, by simpa [hx0] using ha_lt_ε, ?_⟩
    exact lyapunov_first_instability_exit hl hVcont hV'cont hV0 hpos horb hx
      (by simpa [hx0] using ha_norm_l) (by simpa [hx0] using hVa)
  · have hV'a_neg : 0 < -V' a := hneg.2 a ha_norm_l.le ha_ne
    have hVa_neg : 0 < -V a := by
      have : 0 < (-V a) * (-V' a) := by linarith
      exact pos_of_mul_pos_left this hV'a_neg.le
    refine ⟨x, hx, by simpa [hx0] using ha_lt_ε, ?_⟩
    have horb_neg : HasOrbitalDeriv X (fun y ↦ -V y) (fun y ↦ -V' y) l :=
      fun y hy t ht hyt ↦ (horb y hy t ht hyt).neg
    exact lyapunov_first_instability_exit hl hVcont.neg hV'cont.neg (by simp [hV0]) hneg
      horb_neg hx (by simpa [hx0] using ha_norm_l) (by simpa [hx0] using hVa_neg)

/-- **Lyapunov's Second Instability Theorem — Finite-Time Exit** (Lyapunov §4, Second Proposition,
p. 91): if `V, W` are continuous on `‖x‖ ≤ l`, `lam > 0`, `W ≥ 0` on `‖x‖ ≤ l`, and
`d/dt V(x(t)) = lam * V(x(t)) + W(x(t))` along trajectories while `‖x(t)‖ ≤ l`, then **every**
trajectory starting with `‖x 0‖ < l` and `V(x 0) > 0` must reach `|x_i(t)| = l` for some `t > 0`
and some coordinate `i`.

Proof: `d/dt (exp(-lam * t) * V(x t)) = exp(-lam * t) * W(x t) ≥ 0`, so
`V(x t) ≥ V(x 0) * exp(lam * t) → +∞`, contradicting boundedness of `V` on `‖x‖ ≤ l`. -/
theorem lyapunov_second_instability_exit {X : (ι → ℝ) → (ι → ℝ)} {V W : (ι → ℝ) → ℝ} {l lam : ℝ}
    (hl : 0 < l) (hlam : 0 < lam)
    (hVcont : ContinuousOn V (closedBall 0 l))
    (hWnonneg : ∀ y : ι → ℝ, ‖y‖ ≤ l → 0 ≤ W y)
    (horb : HasOrbitalDeriv X V (fun y ↦ lam * V y + W y) l)
    {x : ℝ → ι → ℝ} (hx : IsODETrajectory X x)
    (hx0_norm : ‖x 0‖ < l) (hx0_pos : 0 < V (x 0)) :
    ∃ t > 0, ∃ i : ι, |x t i| = l := by
  refine exists_hit_boundary hl (isODETrajectory_continuousOn hx) hx0_norm ?_
  by_contra hstay
  push Not at hstay
  have hle : ∀ t ≥ 0, ‖x t‖ ≤ l := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · exact hx0_norm.le
    · exact (hstay t htpos).le
  have hg_deriv : ∀ t ≥ 0,
      HasDerivAt (fun s ↦ Real.exp (-lam * s) * V (x s))
        (Real.exp (-lam * t) * W (x t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    have h2 : HasDerivAt (fun s ↦ Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam)) t :=
      h1.exp
    have h3 : HasDerivAt (fun s ↦ V (x s)) (lam * V (x t) + W (x t)) t :=
      horb x hx t ht (hle t ht)
    convert h2.mul h3 using 1
    ring
  have hB_ne : (closedBall (0 : ι → ℝ) l).Nonempty := ⟨0, mem_closedBall_self hl.le⟩
  obtain ⟨y_max, _, hmax⟩ := (isCompact_closedBall (0 : ι → ℝ) l).exists_isMaxOn hB_ne hVcont
  have hV0_le_max : V (x 0) ≤ V y_max := hmax (mem_closedBall_zero_iff.2 hx0_norm.le)
  have hexp_lb : ∀ T ≥ 0, V (x 0) * Real.exp (lam * T) ≤ V (x T) := by
    intro T hT
    have hmono := le_of_hasDerivAt_nonneg (g := fun s ↦ Real.exp (-lam * s) * V (x s))
      (g' := fun s ↦ Real.exp (-lam * s) * W (x s)) hT
      (fun s hs ↦ hg_deriv s hs.1)
      (fun s hs ↦ mul_nonneg (Real.exp_pos _).le (hWnonneg (x s) (hle s hs.1)))
    simp only [mul_zero, Real.exp_zero, one_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_right hmono (Real.exp_pos (lam * T)).le
    have hcancel : Real.exp (-lam * T) * V (x T) * Real.exp (lam * T) = V (x T) := by
      calc Real.exp (-lam * T) * V (x T) * Real.exp (lam * T)
          = (Real.exp (-lam * T) * Real.exp (lam * T)) * V (x T) := by ring
        _ = Real.exp (-lam * T + lam * T) * V (x T) := by rw [← Real.exp_add]
        _ = V (x T) := by simp
    linarith
  let R : ℝ := (V y_max + 1) / V (x 0)
  have hR_pos : 0 < R := div_pos (by linarith) hx0_pos
  let T : ℝ := (max (Real.log R) 0 + 1) / lam
  have hT_pos : 0 < T := div_pos (by linarith [le_max_right (Real.log R) 0]) hlam
  have hlamT : Real.log R < lam * T := by
    have : lam * T = max (Real.log R) 0 + 1 := by dsimp [T]; field_simp [hlam.ne']
    linarith [le_max_left (Real.log R) 0]
  have hR_lt_exp : R < Real.exp (lam * T) := by
    have h1 : Real.exp (Real.log R) < Real.exp (lam * T) := Real.exp_lt_exp.2 hlamT
    rwa [Real.exp_log hR_pos] at h1
  have hV_gt : V y_max + 1 < V (x 0) * Real.exp (lam * T) := by
    have h1 := mul_lt_mul_of_pos_left hR_lt_exp hx0_pos
    have h2 : V (x 0) * R = V y_max + 1 := by dsimp [R]; field_simp [hx0_pos.ne']
    linarith
  have h1 := hexp_lb T hT_pos.le
  have h2 : V (x T) ≤ V y_max := hmax (mem_closedBall_zero_iff.2 (hle T hT_pos.le))
  linarith

/-- **Lyapunov's Second Instability Theorem** (Lyapunov §4, Second Proposition, p. 91):
full sign-symmetric statement (`W` semidefinite of constant sign `≥ 0` or `≤ 0`, `V` capable of
taking that sign arbitrarily close to `0`, `dV/dt = λ V + W` with `λ > 0`). -/
theorem lyapunov_second_instability_theorem {X : (ι → ℝ) → (ι → ℝ)} {V W : (ι → ℝ) → ℝ}
    {l lam : ℝ} (hl : 0 < l) (hlam : 0 < lam)
    (hVcont : ContinuousOn V (closedBall 0 l))
    (hsign : (∀ y, ‖y‖ ≤ l → 0 ≤ W y) ∧ (∀ ε > 0, ∃ a, (∀ i, |a i| < ε) ∧ 0 < V a) ∨
             (∀ y, ‖y‖ ≤ l → W y ≤ 0) ∧ (∀ ε > 0, ∃ a, (∀ i, |a i| < ε) ∧ V a < 0))
    (horb : HasOrbitalDeriv X V (fun y ↦ lam * V y + W y) l)
    (hsol : ∀ a : ι → ℝ, ‖a‖ < l → ∃ x : ℝ → ι → ℝ, IsODETrajectory X x ∧ x 0 = a) :
    IsLyapunovUnstable X := by
  refine ⟨l, hl, fun ε hε ↦ ?_⟩
  rcases hsign with ⟨hWpos, hVpos⟩ | ⟨hWneg, hVneg⟩
  · obtain ⟨a, ha_lt, hVa⟩ := hVpos (min ε l) (lt_min hε hl)
    have ha_norm : ‖a‖ < l :=
      lt_of_lt_of_le ((norm_lt_iff_forall_abs_lt (lt_min hε hl) a).2 ha_lt) (min_le_right ε l)
    have ha_ε : ∀ i, |a i| < ε := fun i ↦ lt_of_lt_of_le (ha_lt i) (min_le_left ε l)
    obtain ⟨x, hx, hx0⟩ := hsol a ha_norm
    exact ⟨x, hx, by simpa [hx0] using ha_ε,
      lyapunov_second_instability_exit hl hlam hVcont hWpos horb hx
        (by simpa [hx0] using ha_norm) (by simpa [hx0] using hVa)⟩
  · obtain ⟨a, ha_lt, hVa⟩ := hVneg (min ε l) (lt_min hε hl)
    have ha_norm : ‖a‖ < l :=
      lt_of_lt_of_le ((norm_lt_iff_forall_abs_lt (lt_min hε hl) a).2 ha_lt) (min_le_right ε l)
    have ha_ε : ∀ i, |a i| < ε := fun i ↦ lt_of_lt_of_le (ha_lt i) (min_le_left ε l)
    obtain ⟨x, hx, hx0⟩ := hsol a ha_norm
    have horb_neg : HasOrbitalDeriv X (fun y ↦ -V y) (fun y ↦ lam * (-V y) + (-W y)) l := by
      intro y hy t ht hyt
      convert (horb y hy t ht hyt).neg using 1
      ring
    exact ⟨x, hx, by simpa [hx0] using ha_ε,
      lyapunov_second_instability_exit hl hlam hVcont.neg
        (fun y hy ↦ neg_nonneg.2 (hWneg y hy)) horb_neg hx
        (by simpa [hx0] using ha_norm) (by simpa [hx0] using neg_pos.2 hVa)⟩

end DirectMethodInstability

/-! ### Section 4: Asymptotic solutions (§2) & Algebraic Lyapunov equation (§5) -/

section AsymptoticAndQuadratic

/-- **Section 2 Asymptotic-Solution Instability Argument** (Lyapunov §2, pp. 85–86):
if `f : ℝ → ι → ℝ` is continuous at `0` with `f 0 = 0` and `f h ≠ 0` (`h > 0`), and for every
`α ∈ (0, h)` the asymptotic curve `x_α(t) = f(α e^{λ t})` (`λ > 0`) is defined for `α e^{λ t} ≤ h`,
then for every `ε > 0` there exists `α ∈ (0, h)` with initial condition `|f(α)_i| < ε` for all
`i` that reaches `|x_α(t)_i| = ‖f(h)‖ > 0` at the exact positive time `t = (1/λ) log(h/α)`. -/
theorem instability_of_asymptotic_solution {ι : Type*} [Finite ι] [Nonempty ι]
    {f : ℝ → ι → ℝ} {h lam : ℝ}
    (hh : 0 < h) (hlam : 0 < lam)
    (hf0 : f 0 = 0) (hfcont : ContinuousAt f 0) (hfh : f h ≠ 0) :
    ∃ l : ℝ, 0 < l ∧ ∀ ε > 0, ∃ α : ℝ, 0 < α ∧ α < h ∧
      (∀ i, |f α i| < ε) ∧
      ∃ t > 0, t = (1 / lam) * Real.log (h / α) ∧
        ∃ i : ι, |f (α * Real.exp (lam * t)) i| = l := by
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨‖f h‖, norm_pos_iff.2 hfh, fun ε hε ↦ ?_⟩
  have hev : ∀ᶠ α in 𝓝 (0 : ℝ), ‖f α‖ < ε := by
    have hopen : IsOpen {y : ι → ℝ | ‖y‖ < ε} := isOpen_lt continuous_norm continuous_const
    have h0mem : f 0 ∈ {y : ι → ℝ | ‖y‖ < ε} := by simp [hf0, hε]
    exact hfcont.preimage_mem_nhds (hopen.mem_nhds h0mem)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hflt⟩ := hev
  let α : ℝ := min (δ / 2) (h / 2)
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_lt_h : α < h := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hα_lt_δ : dist α 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hfα_lt : ∀ i, |f α i| < ε := (norm_lt_iff_forall_abs_lt hε (f α)).1 (hflt hα_lt_δ)
  let t : ℝ := (1 / lam) * Real.log (h / α)
  have hdiv_gt : 1 < h / α := (one_lt_div hα_pos).2 hα_lt_h
  have ht_pos : 0 < t := mul_pos (by positivity) (Real.log_pos hdiv_gt)
  have heval : α * Real.exp (lam * t) = h := by
    have hlt : lam * t = Real.log (h / α) := by dsimp [t]; field_simp [hlam.ne']
    rw [hlt, Real.exp_log (div_pos hh hα_pos)]
    field_simp [hα_pos.ne']
  obtain ⟨i, hi⟩ := exists_abs_eq_of_norm_eq (norm_pos_iff.2 hfh) (rfl : ‖f h‖ = ‖f h‖)
  exact ⟨α, hα_pos, hα_lt_h, hfα_lt, t, ht_pos, rfl, i, by rwa [heval]⟩

/-- Derivative of a symmetric quadratic form `t ↦ x(t) ⬝ᵥ (B *ᵥ x(t))` along a differentiable
curve `x : ℝ → ι → ℝ`. -/
lemma hasDerivAt_quadratic_form {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} (hBsym : Bᵀ = B)
    {x : ℝ → ι → ℝ} {v : ι → ℝ} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s ↦ dotProduct (x s) (B *ᵥ x s)) (2 * dotProduct v (B *ᵥ x t)) t := by
  have hxi : ∀ i, HasDerivAt (fun s ↦ x s i) (v i) t :=
    fun i ↦ (hasDerivAt_pi.1 hx) i
  have hfun : (fun s ↦ dotProduct (x s) (B *ᵥ x s)) =
      fun s ↦ ∑ i, ∑ j, B i j * (x s i * x s j) := by
    funext s
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun]
  have hd : HasDerivAt (fun s ↦ ∑ i, ∑ j, B i j * (x s i * x s j))
      (∑ i, ∑ j, B i j * (v i * x t j + x t i * v j)) t := by
    refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ ?_
    exact ((hxi i).mul (hxi j)).const_mul (B i j)
  convert hd using 1
  have hsplit : ∑ i, ∑ j, B i j * (v i * x t j + x t i * v j) =
      (∑ i, ∑ j, B i j * v i * x t j) + (∑ i, ∑ j, B i j * x t i * v j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hfirst : ∑ i, ∑ j, B i j * v i * x t j = dotProduct v (B *ᵥ x t) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsecond : ∑ i, ∑ j, B i j * x t i * v j = dotProduct v (B *ᵥ x t) := by
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : B i j = B j i := by
      have := congrFun (congrFun hBsym j) i
      simpa [Matrix.transpose_apply] using this
    rw [hij]; ring
  rw [hsplit, hfirst, hsecond]; ring

end AsymptoticAndQuadratic

section LinearizationInstability

/-- The real subspace of symmetric matrices `Bᵀ = B` on `ι`. -/
def symMatrixSubmodule (ι : Type*) [Fintype ι] :
    Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {B | Bᵀ = B}
  add_mem' {A B} hA hB := by change (A + B)ᵀ = A + B; rw [Matrix.transpose_add, hA, hB]
  zero_mem' := Matrix.transpose_zero
  smul_mem' c A hA := by change (c • A)ᵀ = c • A; rw [Matrix.transpose_smul, hA]

/-- The Lyapunov linear operator `B ↦ Pᵀ * B + B * P` on symmetric matrices. -/
def lyapunovOp {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) :
    symMatrixSubmodule ι →ₗ[ℝ] symMatrixSubmodule ι where
  toFun B := ⟨Pᵀ * B.1 + B.1 * P, by
    change (Pᵀ * B.1 + B.1 * P)ᵀ = Pᵀ * B.1 + B.1 * P
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, B.2, add_comm]⟩
  map_add' A B := by ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
  map_smul' c A := by ext i j; simp

/-- **Section 5 Algebraic Lyapunov Equation** (Lyapunov §5, p. 91):
for any real matrix `P` and any `α > 0`, there exist `lam ∈ (0, α)` and a symmetric matrix
`B` (`Bᵀ = B`) satisfying
$$P^T B + B P - \lambda B = I,$$
which in quadratic-form notation `V(x) = xᵀ B x` is Lyapunov's equation
`∑_i (Px)_i ∂V/∂x_i = lam * V + 2 ‖x‖₂²` (or `lam * V + ‖x‖₂²` for `½ xᵀ B x`). -/
theorem exists_lyapunov_quadratic_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ lam : ℝ, 0 < lam ∧ lam < α ∧
      ∃ B : Matrix ι ι ℝ, Bᵀ = B ∧ Pᵀ * B + B * P - lam • B = 1 := by
  let L := lyapunovOp P
  have hchar_ne : L.charpoly ≠ 0 := (LinearMap.charpoly_monic L).ne_zero
  have hinf : (Ioo (0 : ℝ) α).Infinite := Set.Ioo_infinite hα
  have hfin : {r : ℝ | L.charpoly.IsRoot r}.Finite :=
    L.charpoly.finite_setOfPred_isRoot hchar_ne
  obtain ⟨lam, hlam_Ioo, hlam_not_root⟩ := (hinf.sdiff hfin).nonempty
  have hlam_pos : 0 < lam := hlam_Ioo.1
  have hlam_lt : lam < α := hlam_Ioo.2
  let M : symMatrixSubmodule ι →ₗ[ℝ] symMatrixSubmodule ι := L - lam • LinearMap.id
  have hM_inj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hvne
    have heig : L v = lam • v := sub_eq_zero.1 hv
    have haeval : ∀ p : Polynomial ℝ, (Polynomial.aeval L p) v = (p.eval lam) • v := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, hp, hq, add_smul]
      | monomial k a =>
        have hpow : ∀ m : ℕ, (L ^ m) v = (lam ^ m) • v := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', Module.End.mul_apply, ih, map_smul, heig, smul_smul, mul_comm,
              pow_succ']
        rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, LinearMap.smul_apply, hpow, smul_smul]
    have h0 : (L.charpoly.eval lam) • v = 0 := by
      rw [← haeval L.charpoly, LinearMap.aeval_self_charpoly]; simp
    have hroot : L.charpoly.IsRoot lam := (smul_eq_zero.1 h0).resolve_right hvne
    exact hlam_not_root hroot
  have hM_surj : Function.Surjective M := LinearMap.surjective_of_injective hM_inj
  let I_sym : symMatrixSubmodule ι := ⟨1, Matrix.transpose_one⟩
  obtain ⟨B, hB⟩ := hM_surj I_sym
  refine ⟨lam, hlam_pos, hlam_lt, B.1, B.2, ?_⟩
  exact congrArg Subtype.val hB

/-- **Section 5 Positivity of `V`** (Lyapunov §5, pp. 91–92):
if `P` has a real or complex eigenvalue `α + i β` with `α > 0` (expressed via real vectors `u, w`
not both zero with `P *ᵥ u = α • u - β • w`, `P *ᵥ w = β • u + α • w`), and `Bᵀ = B` satisfies
`Pᵀ * B + B * P - lam • B = 1` with `lam < 2 * α`, then the quadratic form `x ↦ xᵀ B x`
takes a strictly positive value. -/
theorem lyapunov_quadratic_form_pos_of_complex_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P B : Matrix ι ι ℝ} {α β lam : ℝ} {u w : ι → ℝ}
    (hBsym : Bᵀ = B) (hBeq : Pᵀ * B + B * P - lam • B = 1)
    (hlam : lam < 2 * α) (huw : u ≠ 0 ∨ w ≠ 0)
    (hPu : P *ᵥ u = α • u - β • w) (hPw : P *ᵥ w = β • u + α • w) :
    ∃ x₀ : ι → ℝ, 0 < dotProduct x₀ (B *ᵥ x₀) := by
  have hsym_dot : ∀ x y : ι → ℝ, dotProduct x (B *ᵥ y) = dotProduct y (B *ᵥ x) := by
    intro x y
    calc dotProduct x (B *ᵥ y)
        = dotProduct (x ᵥ* B) y := Matrix.dotProduct_mulVec x B y
      _ = dotProduct (Bᵀ *ᵥ x) y := by rw [Matrix.mulVec_transpose]
      _ = dotProduct (B *ᵥ x) y := by rw [hBsym]
      _ = dotProduct y (B *ᵥ x) := dotProduct_comm _ _
  have hquad : ∀ x : ι → ℝ,
      2 * dotProduct (P *ᵥ x) (B *ᵥ x) - lam * dotProduct x (B *ᵥ x) = dotProduct x x := by
    intro x
    have h1 : dotProduct x ((Pᵀ * B + B * P - lam • B) *ᵥ x) = dotProduct x x := by
      rw [hBeq, Matrix.one_mulVec]
    have h2 : dotProduct x ((Pᵀ * B) *ᵥ x) = dotProduct (P *ᵥ x) (B *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]
    have h3 : dotProduct x ((B * P) *ᵥ x) = dotProduct (P *ᵥ x) (B *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, hsym_dot x (P *ᵥ x)]
    have h4 : dotProduct x ((lam • B) *ᵥ x) = lam * dotProduct x (B *ᵥ x) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, h2, h3, h4] at h1
    linarith
  have hqu := hquad u
  have hqw := hquad w
  rw [hPu, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hqu
  rw [hPw, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hqw
  have hcross : dotProduct w (B *ᵥ u) = dotProduct u (B *ᵥ w) := hsym_dot w u
  have hsum : (2 * α - lam) * (dotProduct u (B *ᵥ u) + dotProduct w (B *ᵥ w)) =
      dotProduct u u + dotProduct w w := by
    linear_combination hqu + hqw + (2 * β) * hcross
  have hnorm_pos : 0 < dotProduct u u + dotProduct w w := by
    have hu_nn : 0 ≤ dotProduct u u :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
    have hw_nn : 0 ≤ dotProduct w w :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
    rcases huw with hune | hwne
    · have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.1 hune
      have hupos : 0 < dotProduct u u :=
        Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (u j)) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
      linarith
    · have ⟨i, hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.1 hwne
      have hwpos : 0 < dotProduct w w :=
        Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (w j)) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
      linarith
  have hVsum_pos : 0 < dotProduct u (B *ᵥ u) + dotProduct w (B *ᵥ w) := by
    nlinarith
  by_cases hu_pos : 0 < dotProduct u (B *ᵥ u)
  · exact ⟨u, hu_pos⟩
  · exact ⟨w, by linarith⟩

/-- Real-eigenvalue special case of `lyapunov_quadratic_form_pos_of_complex_eigenvalue`. -/
theorem lyapunov_quadratic_form_pos_of_real_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P B : Matrix ι ι ℝ} {α lam : ℝ} {u : ι → ℝ}
    (hBsym : Bᵀ = B) (hBeq : Pᵀ * B + B * P - lam • B = 1)
    (hlam : lam < 2 * α) (hu : u ≠ 0) (hPu : P *ᵥ u = α • u) :
    0 < dotProduct u (B *ᵥ u) := by
  have hsym_dot : ∀ x y : ι → ℝ, dotProduct x (B *ᵥ y) = dotProduct y (B *ᵥ x) := by
    intro x y
    calc dotProduct x (B *ᵥ y)
        = dotProduct (x ᵥ* B) y := Matrix.dotProduct_mulVec x B y
      _ = dotProduct (Bᵀ *ᵥ x) y := by rw [Matrix.mulVec_transpose]
      _ = dotProduct (B *ᵥ x) y := by rw [hBsym]
      _ = dotProduct y (B *ᵥ x) := dotProduct_comm _ _
  have h1 : dotProduct u ((Pᵀ * B + B * P - lam • B) *ᵥ u) = dotProduct u u := by
    rw [hBeq, Matrix.one_mulVec]
  have h2 : dotProduct u ((Pᵀ * B) *ᵥ u) = α * dotProduct u (B *ᵥ u) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, hPu, smul_dotProduct, smul_eq_mul]
  have h3 : dotProduct u ((B * P) *ᵥ u) = α * dotProduct u (B *ᵥ u) := by
    rw [← Matrix.mulVec_mulVec, hsym_dot u (P *ᵥ u), hPu, smul_dotProduct, smul_eq_mul]
  have h4 : dotProduct u ((lam • B) *ᵥ u) = lam * dotProduct u (B *ᵥ u) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, h2, h3, h4] at h1
  have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.1 hu
  have hupos : 0 < dotProduct u u :=
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (u j)) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
  nlinarith

/-- **Linearization Instability Theorem** (Lyapunov §2, p. 83 & §5, pp. 91–92):
consider the nonlinear system `dx/dt = P *ᵥ x + R(x)` where `R(x) = o(‖x‖)` as `x → 0`.
If `P` admits an eigenvalue `α + i β` with strictly positive real part `α > 0`, then there exist
a radius `l > 0` and a nonzero direction `x₀` such that for every `c > 0` with `‖c • x₀‖ < l`,
**every** trajectory starting at `c • x₀` reaches `|x_i(t)| = l` at some finite `t > 0`.

Proved by Lyapunov's exact Section 5 method using the algebraic equation `Pᵀ B + B P - λ B = I`
and the Second Instability Theorem of Section 4. -/
theorem linearization_instability_exit {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} {R : (ι → ℝ) → (ι → ℝ)}
    {α β : ℝ} {u w : ι → ℝ}
    (hα : 0 < α) (huw : u ≠ 0 ∨ w ≠ 0)
    (hPu : P *ᵥ u = α • u - β • w) (hPw : P *ᵥ w = β • u + α • w)
    (hR_o : ∀ ε > 0, ∃ δ > 0, ∀ x : ι → ℝ, ‖x‖ ≤ δ → ‖R x‖ ≤ ε * ‖x‖) :
    ∃ l : ℝ, 0 < l ∧ ∃ x₀ : ι → ℝ, x₀ ≠ 0 ∧
      ∀ c : ℝ, 0 < c → ‖c • x₀‖ < l →
        ∀ x : ℝ → ι → ℝ, IsODETrajectory (fun y ↦ P *ᵥ y + R y) x →
          x 0 = c • x₀ → ∃ t > 0, ∃ i : ι, |x t i| = l := by
  classical
  obtain ⟨lam, hlam_pos, hlam_lt, B, hBsym, hBeq⟩ :=
    exists_lyapunov_quadratic_form P (by linarith : 0 < 2 * α)
  obtain ⟨x₀, hx₀_pos⟩ :=
    lyapunov_quadratic_form_pos_of_complex_eigenvalue hBsym hBeq hlam_lt huw hPu hPw
  have hx₀_ne : x₀ ≠ 0 := by intro h0; simp [h0] at hx₀_pos
  let C : ℝ := 2 * ∑ i : ι, ∑ j : ι, |B i j|
  have hC_nn : 0 ≤ C := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
  have hC1_pos : 0 < C + 1 := by linarith
  obtain ⟨l, hl_pos, hR_bound⟩ := hR_o (1 / (2 * (C + 1))) (by positivity)
  refine ⟨l, hl_pos, x₀, hx₀_ne, ?_⟩
  let V : (ι → ℝ) → ℝ := fun y ↦ dotProduct y (B *ᵥ y)
  let W : (ι → ℝ) → ℝ := fun y ↦ dotProduct y y + 2 * dotProduct (R y) (B *ᵥ y)
  have hVcont : ContinuousOn V (closedBall 0 l) := by
    have hfun : V = fun y ↦ ∑ i, ∑ j, B i j * y i * y j := by
      funext y; simp only [V, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    exact (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)).continuousOn
  have hWnonneg : ∀ y : ι → ℝ, ‖y‖ ≤ l → 0 ≤ W y := by
    intro y hy
    have hnorm_le_dot : ‖y‖ ^ 2 ≤ dotProduct y y := by
      by_cases hy0 : y = 0
      · simp [hy0]
      · obtain ⟨i₀, hi₀⟩ := exists_abs_eq_of_norm_eq (norm_pos_iff.2 hy0) rfl
        have hsq : ‖y‖ ^ 2 = y i₀ * y i₀ := by rw [← hi₀, sq_abs, sq]
        rw [hsq]
        exact Finset.single_le_sum (f := fun j ↦ y j * y j)
          (fun j _ ↦ mul_self_nonneg (y j)) (Finset.mem_univ i₀)
    have hrem : |2 * dotProduct (R y) (B *ᵥ y)| ≤ C * ‖R y‖ * ‖y‖ := by
      have h1 : dotProduct (R y) (B *ᵥ y) = ∑ i, ∑ j, B i j * R y i * y j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |∑ i, ∑ j, B i j * R y i * y j|
          ≤ 2 * ∑ i, |∑ j, B i j * R y i * y j| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ 2 * ∑ i, ∑ j, |B i j * R y i * y j| := by
            gcongr with i; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ 2 * ∑ i, ∑ j, |B i j| * ‖R y‖ * ‖y‖ := by
            gcongr with i _ j _
            rw [abs_mul, abs_mul]
            have hRi : |R y i| ≤ ‖R y‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (R y) i
            have hyj : |y j| ≤ ‖y‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm y j
            have h1' := mul_le_mul_of_nonneg_left hRi (abs_nonneg (B i j))
            exact mul_le_mul h1' hyj (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        _ = C * ‖R y‖ * ‖y‖ := by
            dsimp [C]
            have hinner : ∀ i : ι, ∑ j : ι, |B i j| * ‖R y‖ * ‖y‖ =
                (∑ j : ι, |B i j|) * (‖R y‖ * ‖y‖) := fun i ↦ by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            simp_rw [hinner, ← Finset.sum_mul]
            ring
    have hRle := hR_bound y hy
    have hfrac : C / (2 * (C + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hrem2 : |2 * dotProduct (R y) (B *ᵥ y)| ≤ (1 / 2) * ‖y‖ ^ 2 := by
      calc |2 * dotProduct (R y) (B *ᵥ y)|
          ≤ C * ‖R y‖ * ‖y‖ := hrem
        _ ≤ C * ((1 / (2 * (C + 1))) * ‖y‖) * ‖y‖ := by gcongr
        _ = (C / (2 * (C + 1))) * ‖y‖ ^ 2 := by ring
        _ ≤ (1 / 2) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg ‖y‖)
    have hneg := neg_abs_le (2 * dotProduct (R y) (B *ᵥ y))
    change 0 ≤ dotProduct y y + 2 * dotProduct (R y) (B *ᵥ y)
    linarith [sq_nonneg ‖y‖]
  have horb : HasOrbitalDeriv (fun y ↦ P *ᵥ y + R y) V (fun y ↦ lam * V y + W y) l := by
    intro x hx t ht _
    have hd := hasDerivAt_quadratic_form hBsym (hx t ht)
    convert hd using 1
    have hsym_dot : ∀ a b : ι → ℝ, dotProduct a (B *ᵥ b) = dotProduct b (B *ᵥ a) := by
      intro a b
      calc dotProduct a (B *ᵥ b)
          = dotProduct (a ᵥ* B) b := Matrix.dotProduct_mulVec a B b
        _ = dotProduct (Bᵀ *ᵥ a) b := by rw [Matrix.mulVec_transpose]
        _ = dotProduct (B *ᵥ a) b := by rw [hBsym]
        _ = dotProduct b (B *ᵥ a) := dotProduct_comm _ _
    have h1 : dotProduct (x t) ((Pᵀ * B + B * P - lam • B) *ᵥ x t) = dotProduct (x t) (x t) := by
      rw [hBeq, Matrix.one_mulVec]
    have h2 : dotProduct (x t) ((Pᵀ * B) *ᵥ x t) = dotProduct (P *ᵥ x t) (B *ᵥ x t) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]
    have h3 : dotProduct (x t) ((B * P) *ᵥ x t) = dotProduct (P *ᵥ x t) (B *ᵥ x t) := by
      rw [← Matrix.mulVec_mulVec, hsym_dot (x t) (P *ᵥ x t)]
    have h4 : dotProduct (x t) ((lam • B) *ᵥ x t) = lam * dotProduct (x t) (B *ᵥ x t) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, h2, h3, h4] at h1
    rw [add_dotProduct]
    dsimp [V, W]
    linarith
  intro c hc hcnorm x hx hx0
  have hVx0 : 0 < V (x 0) := by
    rw [hx0]
    dsimp [V]
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have : c * (c * dotProduct x₀ (B *ᵥ x₀)) = c ^ 2 * dotProduct x₀ (B *ᵥ x₀) := by ring
    rw [this]; positivity
  exact lyapunov_second_instability_exit hl_pos hlam_pos hVcont hWnonneg horb hx
    (by simpa [hx0] using hcnorm) hVx0

end LinearizationInstability

/-! ### Section 5: Conservative mechanical systems, Case 1° (Lyapunov §3, pp. 86–88) -/

section Section3Case1

/-- **Small Oscillations Positive Eigenvalue Lemma** (Lyapunov §3, pp. 87–88):
given symmetric real `n × n` matrices `A` (kinetic energy, positive definite: `∀ v ≠ 0, vᵀ A v > 0`)
and `B` (second-order force function `U₂(q) = ½ qᵀ B q`, capable of taking a strictly positive
value `q₀ᵀ B q₀ > 0`), there exist `lam > 0` and a nonzero vector `q_*` such that
`B *ᵥ q_* = lam² • (A *ᵥ q_*)`.

Equivalently, the linearized mechanical system `(q, v) ↦ (v, A⁻¹ B q)` admits the strictly
positive real eigenvalue `lam > 0` with eigenvector `(q_*, lam • q_*)`. -/
theorem exists_pos_eigenvalue_of_U2_pos {n : ℕ} [NeZero n]
    {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAsym : Aᵀ = A) (hBsym : Bᵀ = B)
    (hApos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (A *ᵥ v))
    (hBpos : ∃ q₀ : Fin n → ℝ, 0 < dotProduct q₀ (B *ᵥ q₀)) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ q_star : Fin n → ℝ,
      q_star ≠ 0 ∧ B *ᵥ q_star = (lam ^ 2) • (A *ᵥ q_star) := by
  let qA : (Fin n → ℝ) → ℝ := fun v ↦ dotProduct v (A *ᵥ v)
  let qB : (Fin n → ℝ) → ℝ := fun v ↦ dotProduct v (B *ᵥ v)
  have hqA_cont : Continuous qA := by
    have hfun : qA = fun y ↦ ∑ i, ∑ j, A i j * y i * y j := by
      funext y; simp only [qA, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)
  have hqB_cont : Continuous qB := by
    have hfun : qB = fun y ↦ ∑ i, ∑ j, B i j * y i * y j := by
      funext y; simp only [qB, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)
  let U1 : Set (Fin n → ℝ) := {v | ‖v‖ = 1}
  have hU1_compact : IsCompact U1 :=
    (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset
      (isClosed_eq continuous_norm continuous_const)
      (fun v hv ↦ by rw [mem_closedBall_zero_iff]; exact hv.le)
  have hU1_ne : U1.Nonempty := ⟨fun _ ↦ 1, by change ‖(fun _ : Fin n ↦ (1 : ℝ))‖ = 1; simp⟩
  obtain ⟨v_min, hv_min_U1, hv_min⟩ := hU1_compact.exists_isMinOn hU1_ne hqA_cont.continuousOn
  have hv_min_ne : v_min ≠ 0 := by
    intro h0; have : ‖v_min‖ = 1 := hv_min_U1; simp [h0] at this
  have hcA_pos : 0 < qA v_min := hApos v_min hv_min_ne
  have hqA_smul : ∀ (t : ℝ) (v : Fin n → ℝ), qA (t • v) = t ^ 2 * qA v := fun t v ↦ by
    dsimp [qA]; simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hqB_smul : ∀ (t : ℝ) (v : Fin n → ℝ), qB (t • v) = t ^ 2 * qB v := fun t v ↦ by
    dsimp [qB]; simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hcoerc : ∀ v : Fin n → ℝ, qA v_min * ‖v‖ ^ 2 ≤ qA v := by
    intro v
    by_cases hv : v = 0
    · simp [hv, qA]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hu : (‖v‖⁻¹ • v) ∈ U1 := by
        change ‖‖v‖⁻¹ • v‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnv), inv_mul_cancel₀ hnv.ne']
      have h1 : qA v_min ≤ qA (‖v‖⁻¹ • v) := hv_min hu
      rw [hqA_smul] at h1
      have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖)
      have h2 : (‖v‖⁻¹) ^ 2 * qA v * ‖v‖ ^ 2 = qA v := by field_simp [hnv.ne']
      linarith
  let S : Set (Fin n → ℝ) := {v | qA v = 1}
  have hS_sub : S ⊆ closedBall 0 (Real.sqrt (1 / qA v_min)) := by
    intro v hv
    rw [mem_closedBall_zero_iff]
    have h1 : qA v_min * ‖v‖ ^ 2 ≤ 1 := by linarith [hcoerc v, show qA v = 1 from hv]
    have h2 : ‖v‖ ^ 2 ≤ 1 / qA v_min := (le_div_iff₀ hcA_pos).2 (by linarith)
    exact Real.le_sqrt_of_sq_le h2
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : Fin n → ℝ) (Real.sqrt (1 / qA v_min))).of_isClosed_subset
      (isClosed_eq hqA_cont continuous_const) hS_sub
  obtain ⟨q₀, hq₀_pos⟩ := hBpos
  have hq₀_ne : q₀ ≠ 0 := by intro h0; simp [h0] at hq₀_pos
  have hqA0_pos : 0 < qA q₀ := hApos q₀ hq₀_ne
  let q₀_unit : Fin n → ℝ := (Real.sqrt (qA q₀))⁻¹ • q₀
  have hq₀_unit_S : q₀_unit ∈ S := by
    change qA ((Real.sqrt (qA q₀))⁻¹ • q₀) = 1
    rw [hqA_smul, inv_pow, Real.sq_sqrt hqA0_pos.le, inv_mul_cancel₀ hqA0_pos.ne']
  have hS_ne : S.Nonempty := ⟨q₀_unit, hq₀_unit_S⟩
  obtain ⟨q_star, hq_star_S, hq_star_max⟩ := hS_compact.exists_isMaxOn hS_ne hqB_cont.continuousOn
  have hq_star_ne : q_star ≠ 0 := by
    intro h0; have : qA q_star = 1 := hq_star_S; simp [h0, qA] at this
  let μ : ℝ := qB q_star
  have hμ_pos : 0 < μ := by
    have h1 : qB q₀_unit ≤ μ := hq_star_max hq₀_unit_S
    have h2 : 0 < qB q₀_unit := by
      dsimp [q₀_unit]; rw [hqB_smul]
      exact mul_pos (by positivity) hq₀_pos
    linarith
  have hrayleigh : ∀ v : Fin n → ℝ, qB v ≤ μ * qA v := by
    intro v
    by_cases hv : v = 0
    · simp [hv, qA, qB]
    · have hAv : 0 < qA v := hApos v hv
      have hv_S : ((Real.sqrt (qA v))⁻¹ • v) ∈ S := by
        change qA ((Real.sqrt (qA v))⁻¹ • v) = 1
        rw [hqA_smul, inv_pow, Real.sq_sqrt hAv.le, inv_mul_cancel₀ hAv.ne']
      have h1 : qB ((Real.sqrt (qA v))⁻¹ • v) ≤ μ := hq_star_max hv_S
      rw [hqB_smul, inv_pow, Real.sq_sqrt hAv.le] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hAv.le
      have h3 : (qA v)⁻¹ * qB v * qA v = qB v := by field_simp [hAv.ne']
      linarith
  have hgrad_zero : ∀ h : Fin n → ℝ, dotProduct h (B *ᵥ q_star - μ • (A *ᵥ q_star)) = 0 := by
    intro h
    let f : ℝ → ℝ := fun t ↦ qB (q_star + t • h) - μ * qA (q_star + t • h)
    have hf_le : ∀ t : ℝ, f t ≤ 0 := fun t ↦ sub_nonpos.2 (hrayleigh (q_star + t • h))
    have hf0 : f 0 = 0 := by
      change qB (q_star + (0 : ℝ) • h) - μ * qA (q_star + (0 : ℝ) • h) = 0
      simp only [zero_smul, add_zero, show qA q_star = 1 from hq_star_S, mul_one, sub_self, μ]
    have hcurve : HasDerivAt (fun t : ℝ ↦ q_star + t • h) h 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • h) ((1 : ℝ) • h) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const h
      simpa using h1.const_add q_star
    have hf_deriv : HasDerivAt f (2 * dotProduct h (B *ᵥ q_star - μ • (A *ᵥ q_star))) 0 := by
      have hB' := hasDerivAt_quadratic_form hBsym hcurve
      have hA' := (hasDerivAt_quadratic_form hAsym hcurve).const_mul μ
      convert hB'.sub hA' using 1
      simp only [zero_smul, add_zero, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    have hmax0 : IsLocalMax f 0 :=
      Filter.Eventually.of_forall fun t ↦ by rw [hf0]; exact hf_le t
    have h0 : 2 * dotProduct h (B *ᵥ q_star - μ • (A *ᵥ q_star)) = 0 :=
      IsLocalMax.hasDerivAt_eq_zero hmax0 hf_deriv
    linarith
  have heig : B *ᵥ q_star = μ • (A *ᵥ q_star) := by
    funext i
    have hi := hgrad_zero (Pi.single i 1)
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  refine ⟨Real.sqrt μ, Real.sqrt_pos.2 hμ_pos, q_star, hq_star_ne, ?_⟩
  rw [Real.sq_sqrt hμ_pos.le]
  exact heig

/-- **Lyapunov (1897), Section 3 Main Theorem — Case 1°** (p. 87):
for a conservative mechanical system with positive definite kinetic energy matrix `A` and
second-order force function `U₂(q) = ½ qᵀ B q` capable of taking a positive value, the linearized
system `q' = v`, `v' = A⁻¹ B q` has a strictly positive real eigenvalue `lam > 0`, and therefore
for any nonlinear mechanical system `q' = v`, `v' = A⁻¹ B q + R(q, v)` with `R(q, v) = o(‖(q, v)‖)`,
the equilibrium `(q, v) = (0, 0)` is **Lyapunov unstable** (every trajectory starting along the
unstable direction arbitrarily close to `0` exits a fixed ball in finite time). -/
theorem lyapunov_1897_section3_instability {n : ℕ} [NeZero n]
    {A B : Matrix (Fin n) (Fin n) ℝ}
    {R : (Fin n ⊕ Fin n → ℝ) → (Fin n ⊕ Fin n → ℝ)}
    (hAsym : Aᵀ = A) (hBsym : Bᵀ = B)
    (hApos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (A *ᵥ v))
    (hBpos : ∃ q₀ : Fin n → ℝ, 0 < dotProduct q₀ (B *ᵥ q₀))
    (hR_o : ∀ ε > 0, ∃ δ > 0, ∀ z : Fin n ⊕ Fin n → ℝ, ‖z‖ ≤ δ → ‖R z‖ ≤ ε * ‖z‖) :
    ∃ l : ℝ, 0 < l ∧ ∃ z₀ : Fin n ⊕ Fin n → ℝ, z₀ ≠ 0 ∧
      ∀ c : ℝ, 0 < c → ‖c • z₀‖ < l →
        ∀ z : ℝ → Fin n ⊕ Fin n → ℝ,
          IsODETrajectory
            (fun y ↦ Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (A⁻¹ * B) 0 *ᵥ y + R y) z →
          z 0 = c • z₀ → ∃ t > 0, ∃ s : Fin n ⊕ Fin n, |z t s| = l := by
  have hA_inj : Function.Injective A.mulVec := by
    intro v₁ v₂ hv
    by_contra hne
    have hdiff : v₁ - v₂ ≠ 0 := sub_ne_zero.2 hne
    have h0 : A *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
    have hpos := hApos (v₁ - v₂) hdiff
    rw [h0, dotProduct_zero] at hpos
    linarith
  have hA_det : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    exact hv_ne (hA_inj (by simpa using hv0))
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_det
  obtain ⟨lam, hlam, q_star, hq_ne, hBq⟩ := exists_pos_eigenvalue_of_U2_pos hAsym hBsym hApos hBpos
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 1 (A⁻¹ * B) 0
  let u : Fin n ⊕ Fin n → ℝ := Sum.elim q_star (lam • q_star)
  have hu_ne : u ≠ 0 := by
    intro h0; apply hq_ne; funext i
    exact congrFun h0 (Sum.inl i)
  have hPu : P *ᵥ u = lam • u := by
    funext s
    cases s with
    | inl i =>
      dsimp [P, u]
      rw [Matrix.fromBlocks_mulVec]
      simp [Matrix.zero_mulVec, Matrix.one_mulVec]
    | inr i =>
      dsimp [P, u]
      rw [Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_inr, Sum.elim_comp_inl, Matrix.zero_mulVec, add_zero,
        ← Matrix.mulVec_mulVec, hBq, Matrix.mulVec_smul]
      rw [Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  exact linearization_instability_exit (P := P) (R := R) (α := lam) (β := 0) (u := u) (w := 0)
    hlam (Or.inl hu_ne) (by simp [hPu]) (by simp) hR_o

/-- **Section 3 Energy Remark — Instability Occurs in Coordinates Alone** (Lyapunov §3, p. 88):
by the *équation des forces vives* (`T(q, v) - U(q) = const`), if a conservative system is stable
with respect to the coordinates `q`, then it is automatically stable with respect to the velocities
`v` as well (contrapositively, phase-space instability already manifests in the coordinates `q`). -/
theorem coordinate_instability_of_phase_instability {n : ℕ} [NeZero n]
    {X : (Fin n ⊕ Fin n → ℝ) → (Fin n ⊕ Fin n → ℝ)}
    {T : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {U : (Fin n → ℝ) → ℝ} {l₀ cT : ℝ}
    (hl₀ : 0 < l₀) (hcT : 0 < cT)
    (hTcont0 : ContinuousAt (fun z : Fin n ⊕ Fin n → ℝ ↦ T (z ∘ Sum.inl) (z ∘ Sum.inr)) 0)
    (hT0 : T 0 0 = 0)
    (hTlb : ∀ q v, ‖q‖ ≤ l₀ → cT * ‖v‖ ^ 2 ≤ T q v)
    (hUcont0 : ContinuousAt U 0) (hU0 : U 0 = 0)
    (hcons : ∀ x : ℝ → Fin n ⊕ Fin n → ℝ, IsODETrajectory X x →
      ∀ t ≥ 0, T (x t ∘ Sum.inl) (x t ∘ Sum.inr) - U (x t ∘ Sum.inl) =
               T (x 0 ∘ Sum.inl) (x 0 ∘ Sum.inr) - U (x 0 ∘ Sum.inl))
    (hcoord_stable : ∀ lq > 0, ∃ ε > 0, ∀ x : ℝ → Fin n ⊕ Fin n → ℝ, IsODETrajectory X x →
      (∀ s, |x 0 s| < ε) → ∀ t > 0, ∀ i : Fin n, |x t (Sum.inl i)| < lq) :
    IsLyapunovStable X := by
  intro l hl
  have hU_ev : ∀ᶠ q in 𝓝 (0 : Fin n → ℝ), |U q| < cT * l ^ 2 / 4 := by
    have hopen : IsOpen {y : ℝ | |y| < cT * l ^ 2 / 4} :=
      isOpen_lt continuous_abs continuous_const
    have h0mem : U 0 ∈ {y : ℝ | |y| < cT * l ^ 2 / 4} := by
      change |U 0| < cT * l ^ 2 / 4
      rw [hU0, abs_zero]
      positivity
    exact hUcont0.preimage_mem_nhds (hopen.mem_nhds h0mem)
  rw [Metric.eventually_nhds_iff] at hU_ev
  obtain ⟨δU, hδU, hUsmall⟩ := hU_ev
  let lq : ℝ := min (min l l₀) δU
  have hlq_pos : 0 < lq := lt_min (lt_min hl hl₀) hδU
  have hproj_cont : Continuous (fun z : Fin n ⊕ Fin n → ℝ ↦ z ∘ Sum.inl) :=
    continuous_pi fun i ↦ continuous_apply (Sum.inl i)
  have hUcomp_cont0 : ContinuousAt (fun z : Fin n ⊕ Fin n → ℝ ↦ U (z ∘ Sum.inl)) 0 :=
    hUcont0.comp (f := fun z : Fin n ⊕ Fin n → ℝ ↦ z ∘ Sum.inl) hproj_cont.continuousAt
  have hEcont0 : ContinuousAt (fun z : Fin n ⊕ Fin n → ℝ ↦
      T (z ∘ Sum.inl) (z ∘ Sum.inr) - U (z ∘ Sum.inl)) 0 :=
    hTcont0.sub hUcomp_cont0
  have hE_ev : ∀ᶠ z in 𝓝 (0 : Fin n ⊕ Fin n → ℝ),
      |T (z ∘ Sum.inl) (z ∘ Sum.inr) - U (z ∘ Sum.inl)| < cT * l ^ 2 / 4 := by
    have hopen : IsOpen {y : ℝ | |y| < cT * l ^ 2 / 4} :=
      isOpen_lt continuous_abs continuous_const
    have h0mem : T ((0 : Fin n ⊕ Fin n → ℝ) ∘ Sum.inl) ((0 : Fin n ⊕ Fin n → ℝ) ∘ Sum.inr) -
        U ((0 : Fin n ⊕ Fin n → ℝ) ∘ Sum.inl) ∈ {y : ℝ | |y| < cT * l ^ 2 / 4} := by
      change |T 0 0 - U 0| < cT * l ^ 2 / 4
      rw [hT0, hU0, sub_self, abs_zero]
      positivity
    exact hEcont0.preimage_mem_nhds (hopen.mem_nhds h0mem)
  rw [Metric.eventually_nhds_iff] at hE_ev
  obtain ⟨δE, hδE, hEsmall⟩ := hE_ev
  obtain ⟨εq, hεq, hstab⟩ := hcoord_stable lq hlq_pos
  refine ⟨min εq δE, lt_min hεq hδE, ?_⟩
  intro x hx hx0 t ht s
  have hx0_εq : ∀ s', |x 0 s'| < εq := fun s' ↦ lt_of_lt_of_le (hx0 s') (min_le_left εq δE)
  have hx0_δE : ‖x 0‖ < δE :=
    lt_of_lt_of_le ((norm_lt_iff_forall_abs_lt (lt_min hεq hδE) (x 0)).2 hx0) (min_le_right εq δE)
  have hqt_lq : ∀ i, |x t (Sum.inl i)| < lq := hstab x hx hx0_εq t ht
  have hqt_norm_lq : ‖x t ∘ Sum.inl‖ < lq :=
    (norm_lt_iff_forall_abs_lt hlq_pos (x t ∘ Sum.inl)).2 hqt_lq
  cases s with
  | inl i =>
    exact lt_of_lt_of_le (hqt_lq i) (le_trans (min_le_left _ _) (min_le_left _ _))
  | inr i =>
    have hqt_l₀ : ‖x t ∘ Sum.inl‖ ≤ l₀ :=
      le_trans hqt_norm_lq.le (le_trans (min_le_left _ _) (min_le_right _ _))
    have hqt_δU : dist (x t ∘ Sum.inl) 0 < δU := by
      rw [dist_zero_right]
      exact lt_of_lt_of_le hqt_norm_lq (min_le_right _ _)
    have hUqt := hUsmall hqt_δU
    have hE0 := hEsmall (by simpa [dist_zero_right] using hx0_δE)
    have hEc := hcons x hx t ht.le
    have hTge := hTlb (x t ∘ Sum.inl) (x t ∘ Sum.inr) hqt_l₀
    have hTlt : T (x t ∘ Sum.inl) (x t ∘ Sum.inr) < cT * l ^ 2 := by
      have h1 : U (x t ∘ Sum.inl) < cT * l ^ 2 / 4 := (abs_lt.1 hUqt).2
      have h2 : T (x 0 ∘ Sum.inl) (x 0 ∘ Sum.inr) - U (x 0 ∘ Sum.inl) < cT * l ^ 2 / 4 :=
        (abs_lt.1 hE0).2
      have hpos : 0 < cT * l ^ 2 := by positivity
      linarith
    have hsq_lt : ‖x t ∘ Sum.inr‖ ^ 2 < l ^ 2 := by nlinarith
    have hvt_lt : ‖x t ∘ Sum.inr‖ < l := by
      nlinarith [norm_nonneg (x t ∘ Sum.inr)]
    exact (norm_lt_iff_forall_abs_lt hl (x t ∘ Sum.inr)).1 hvt_lt i

end Section3Case1

/-! ### Section 6: Euler's theorem & general Riemannian Lagrangian systems (Lyapunov §6) -/

section Section6Lagrangian

/-- **Euler's Homogeneous Function Theorem** (used in Lyapunov §6, p. 93):
if `F : (Fin n → ℝ) → ℝ` is positively homogeneous of degree `m : ℕ`
(`∀ t > 0, F (t • q) = t ^ m * F q`) and Fréchet differentiable at `q` with derivative `f'`,
then `f' q = m * F q` (in coordinates, `∑ i, q_i ∂F/∂q_i = m F(q)`). -/
theorem euler_homogeneous_function_theorem {n m : ℕ} {F : (Fin n → ℝ) → ℝ}
    {f' : (Fin n → ℝ) →L[ℝ] ℝ} {q : Fin n → ℝ}
    (hhom : ∀ t : ℝ, 0 < t → F (t • q) = t ^ m * F q)
    (hf : HasFDerivAt F f' q) :
    f' q = (m : ℝ) * F q := by
  have h1 : HasDerivAt (fun t : ℝ ↦ F (t • q)) (f' q) 1 := by
    have hline : HasDerivAt (fun t : ℝ ↦ t • q) ((1 : ℝ) • q) 1 :=
      (hasDerivAt_id (1 : ℝ)).smul_const q
    have hf1 : HasFDerivAt F f' ((1 : ℝ) • q) := by simpa using hf
    have hcomp := hf1.comp_hasDerivAt 1 hline
    simpa only [Function.comp_def, one_smul] using hcomp
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ m * F q) ((m : ℝ) * F q) 1 := by
    have hp := (hasDerivAt_pow m (1 : ℝ)).mul_const (F q)
    simpa using hp
  have hev : (fun t : ℝ ↦ t ^ m * F q) =ᶠ[𝓝 (1 : ℝ)] (fun t : ℝ ↦ F (t • q)) := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact (hhom t ht).symm
  exact (h1.congr_of_eventuallyEq hev).unique h2

/-- Coordinate form of Euler's homogeneous function theorem:
`∑ i, q i * f' (Pi.single i 1) = m * F q`. -/
theorem euler_homogeneous_sum {n m : ℕ} {F : (Fin n → ℝ) → ℝ}
    {f' : (Fin n → ℝ) →L[ℝ] ℝ} {q : Fin n → ℝ}
    (hhom : ∀ t : ℝ, 0 < t → F (t • q) = t ^ m * F q)
    (hf : HasFDerivAt F f' q) :
    ∑ i : Fin n, q i * f' (Pi.single i 1) = (m : ℝ) * F q := by
  have hdecomp : q = ∑ i : Fin n, q i • Pi.single i (1 : ℝ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  calc ∑ i : Fin n, q i * f' (Pi.single i 1)
      = ∑ i : Fin n, f' (q i • Pi.single i 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, smul_eq_mul]
    _ = f' (∑ i : Fin n, q i • Pi.single i 1) := (map_sum f' _ _).symm
    _ = f' q := by rw [← hdecomp]
    _ = (m : ℝ) * F q := euler_homogeneous_function_theorem hhom hf

/-- Lower bound for a continuous positive definite homogeneous function `U_d` of degree `d ≥ 1`:
`cU * ‖q‖^d ≤ U_d q` for all `q`. -/
lemma exists_homogeneous_lower_bound {n d : ℕ} [NeZero n] (hd : 1 ≤ d) {U_d : (Fin n → ℝ) → ℝ}
    (hcont : Continuous U_d)
    (hhom : ∀ t : ℝ, 0 < t → ∀ q, U_d (t • q) = t ^ d * U_d q)
    (hpos : ∀ q : Fin n → ℝ, q ≠ 0 → 0 < U_d q)
    (hzero : U_d 0 = 0) :
    ∃ cU : ℝ, 0 < cU ∧ ∀ q : Fin n → ℝ, cU * ‖q‖ ^ d ≤ U_d q := by
  let S : Set (Fin n → ℝ) := {q | ‖q‖ = 1}
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset
      (isClosed_eq continuous_norm continuous_const)
      (fun q hq ↦ by rw [mem_closedBall_zero_iff]; exact hq.le)
  have hS_ne : S.Nonempty := ⟨fun _ ↦ 1, by change ‖(fun _ : Fin n ↦ (1 : ℝ))‖ = 1; simp⟩
  obtain ⟨q_min, hq_S, hq_min⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
  have hq_ne : q_min ≠ 0 := by intro h0; have : ‖q_min‖ = 1 := hq_S; simp [h0] at this
  have hc_pos : 0 < U_d q_min := hpos q_min hq_ne
  refine ⟨U_d q_min, hc_pos, fun q ↦ ?_⟩
  by_cases hq0 : q = 0
  · subst hq0
    have hd_ne : d ≠ 0 := by omega
    simp [hzero, zero_pow hd_ne]
  · have hnq : 0 < ‖q‖ := norm_pos_iff.2 hq0
    have hu : (‖q‖⁻¹ • q) ∈ S := by
      change ‖‖q‖⁻¹ • q‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnq), inv_mul_cancel₀ hnq.ne']
    have h1 : U_d q_min ≤ U_d (‖q‖⁻¹ • q) := hq_min hu
    rw [hhom ‖q‖⁻¹ (inv_pos.2 hnq) q] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hnq.le d)
    have h3 : (‖q‖⁻¹) ^ d * U_d q * ‖q‖ ^ d = U_d q := by
      rw [inv_pow]; field_simp [pow_ne_zero d hnq.ne']
    linarith

/-- A general Riemannian kinetic energy `T(q, v) = T₀(v) + T₁(q, v)` as in Lyapunov §6 (p. 92):
`T₀(v) = ½ vᵀ A₀ v` is constant positive definite, and `T₁(q, v) = ½ ∑ i j, Q(q)_{ij} v_i v_j`
has symmetric `C¹` metric perturbation `Q(q)` vanishing at `q = 0`. -/
structure RiemannianKinetic (n : ℕ) where
  /-- Constant leading metric matrix `A₀` (positive definite, symmetric). -/
  A₀ : Matrix (Fin n) (Fin n) ℝ
  A₀_symm : A₀ᵀ = A₀
  A₀_posDef : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (A₀ *ᵥ v)
  /-- Position-dependent metric perturbation `Q(q)` (symmetric, vanishing at `0`). -/
  Q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  Q_symm : ∀ q, (Q q)ᵀ = Q q
  Q_zero : Q 0 = 0
  /-- Fréchet derivative of each component `q ↦ Q(q)_{ij}`. -/
  dQ : (Fin n → ℝ) → Fin n → Fin n → (Fin n → ℝ) →L[ℝ] ℝ
  Q_hasFDeriv : ∀ q i j, HasFDerivAt (fun x ↦ Q x i j) (dQ q i j) q
  dQ_cont : ∀ i j k, Continuous (fun q ↦ dQ q i j (Pi.single k 1))

namespace RiemannianKinetic

variable {n : ℕ} (K : RiemannianKinetic n)

/-- Full metric matrix `A(q) = A₀ + Q(q)`. -/
def metric (q : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := K.A₀ + K.Q q

lemma metric_symm (q : Fin n → ℝ) : (K.metric q)ᵀ = K.metric q := by
  simp [metric, Matrix.transpose_add, K.A₀_symm, K.Q_symm]

/-- Constant-coefficient kinetic energy `T₀(v) = ½ ∑ i j, (A₀)_{ij} v_i v_j`. -/
noncomputable def T₀ (v : Fin n → ℝ) : ℝ := (1 / 2) * dotProduct v (K.A₀ *ᵥ v)

/-- Perturbation kinetic energy `T₁(q, v) = ½ ∑ i j, Q(q)_{ij} v_i v_j`. -/
noncomputable def T₁ (q v : Fin n → ℝ) : ℝ := (1 / 2) * dotProduct v (K.Q q *ᵥ v)

/-- Total semi-kinetic energy (*demi-force vive*) `T(q, v) = T₀(v) + T₁(q, v)`. -/
noncomputable def T (q v : Fin n → ℝ) : ℝ := K.T₀ v + K.T₁ q v

lemma T_eq_metric (q v : Fin n → ℝ) :
    K.T q v = (1 / 2) * dotProduct v (K.metric q *ᵥ v) := by
  simp only [T, T₀, T₁, metric, Matrix.add_mulVec, dotProduct_add]
  ring

/-- Generalized momentum `∂T/∂q'_i = ∑ j, (A₀ + Q(q))_{ij} v_j`. -/
def momentum (q v : Fin n → ℝ) (i : Fin n) : ℝ := (K.metric q *ᵥ v) i

/-- Partial derivative `∂T/∂q_k = ∂T₁/∂q_k = ½ ∑ i j, (∂Q_{ij}/∂q_k) v_i v_j`. -/
noncomputable def dT₁_dq (q v : Fin n → ℝ) (k : Fin n) : ℝ :=
  (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, K.dQ q i j (Pi.single k 1) * v i * v j

/-- **Lyapunov's exact 1897 auxiliary function** (Lyapunov §6, p. 92):
`V(q, v) = ∑ i, q_i * ∂T/∂q'_i = qᵀ (A₀ + Q(q)) v`. -/
def lyapunovV (q v : Fin n → ℝ) : ℝ := ∑ i : Fin n, q i * K.momentum q v i

/-- Euler's identity for `T` in velocities: `∑ i, v_i * ∂T/∂q'_i = 2 * T(q, v)`. -/
lemma sum_vel_momentum (q v : Fin n → ℝ) :
    ∑ i : Fin n, v i * K.momentum q v i = 2 * K.T q v := by
  rw [K.T_eq_metric]
  simp only [momentum, dotProduct]
  ring

/-- An Euler–Lagrange trajectory `(q, v)` for kinetic energy `K` and force function `U` with
gradient `gradU` (Lyapunov §6, p. 93):
`dq/dt = v` and `d/dt (∂T/∂q'_i) = ∂T₁/∂q_i + ∂U/∂q_i`. -/
def IsEulerLagrangeTrajectory (gradU : (Fin n → ℝ) → Fin n → ℝ)
    (q v : ℝ → Fin n → ℝ) : Prop :=
  (∀ t ≥ 0, HasDerivAt q (v t) t) ∧
  (∀ t ≥ 0, ∀ i : Fin n,
    HasDerivAt (fun s ↦ K.momentum (q s) (v s) i)
      (K.dT₁_dq (q t) (v t) i + gradU (q t) i) t)

/-- Time derivative of `Q(q(t))_{ij}` along `dq/dt = v`. -/
lemma hasDerivAt_Q_comp {q v : ℝ → Fin n → ℝ} {t : ℝ}
    (hq : HasDerivAt q (v t) t) (i j : Fin n) :
    HasDerivAt (fun s ↦ K.Q (q s) i j)
      (∑ k : Fin n, K.dQ (q t) i j (Pi.single k 1) * v t k) t := by
  have hd : HasDerivAt (fun s ↦ K.Q (q s) i j) (K.dQ (q t) i j (v t)) t :=
    (K.Q_hasFDeriv (q t) i j).comp_hasDerivAt t hq
  convert hd using 1
  have hdecomp : v t = ∑ k : Fin n, v t k • Pi.single k (1 : ℝ) := by
    funext m; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hdecomp, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul]; ring

/-- **Conservation of Energy** (*équation des forces vives*) for a general Riemannian Lagrangian
system: along any Euler–Lagrange trajectory where `U` has Fréchet derivative `fU` with partial
derivatives `gradU q k = fU q (Pi.single k 1)`, the total energy `T(q, v) - U(q)` has time
derivative `0` and is therefore constant for all `t ≥ 0`. -/
theorem lagrangian_energy_conserved {U : (Fin n → ℝ) → ℝ}
    {fU : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ}
    (hU : ∀ q, HasFDerivAt U (fU q) q)
    {q v : ℝ → Fin n → ℝ}
    (hEL : K.IsEulerLagrangeTrajectory (fun q k ↦ fU q (Pi.single k 1)) q v)
    (hv_diff : ∀ t ≥ 0, DifferentiableAt ℝ v t) :
    ∀ t ≥ 0, K.T (q t) (v t) - U (q t) = K.T (q 0) (v 0) - U (q 0) := by
  have hderiv0 : ∀ t ≥ 0, HasDerivAt (fun s ↦ K.T (q s) (v s) - U (q s)) 0 t := by
    intro t ht
    have hq := hEL.1 t ht
    have hv : HasDerivAt v (deriv v t) t := (hv_diff t ht).hasDerivAt
    have hvi : ∀ i, HasDerivAt (fun s ↦ v s i) (deriv v t i) t :=
      fun i ↦ (hasDerivAt_pi.1 hv) i
    have h2T : HasDerivAt (fun s ↦ ∑ i : Fin n, v s i * K.momentum (q s) (v s) i)
        (∑ i : Fin n, (deriv v t i * K.momentum (q t) (v t) i +
          v t i * (K.dT₁_dq (q t) (v t) i + fU (q t) (Pi.single i 1)))) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hvi i).mul (hEL.2 t ht i)
    have h2T_alt : HasDerivAt (fun s ↦ ∑ i : Fin n, ∑ j : Fin n,
        (K.A₀ i j + K.Q (q s) i j) * (v s i * v s j))
        (∑ i : Fin n, ∑ j : Fin n,
          ((∑ k : Fin n, K.dQ (q t) i j (Pi.single k 1) * v t k) * (v t i * v t j) +
           (K.A₀ i j + K.Q (q t) i j) * (deriv v t i * v t j + v t i * deriv v t j))) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
          ((K.hasDerivAt_Q_comp hq i j).const_add (K.A₀ i j)).mul ((hvi i).mul (hvi j))
    have h2T_eq : (fun s ↦ ∑ i : Fin n, v s i * K.momentum (q s) (v s) i) =
        fun s ↦ ∑ i : Fin n, ∑ j : Fin n, (K.A₀ i j + K.Q (q s) i j) * (v s i * v s j) := by
      funext s; simp only [momentum, metric, Matrix.mulVec, dotProduct, Matrix.add_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2T_eq] at h2T
    have heq_deriv := h2T.unique h2T_alt
    have hdv_eq : ∑ i : Fin n, ∑ j : Fin n,
        (K.A₀ i j + K.Q (q t) i j) * (deriv v t i * v t j + v t i * deriv v t j) =
        2 * ∑ i : Fin n, deriv v t i * K.momentum (q t) (v t) i := by
      have hsplit : ∑ i : Fin n, ∑ j : Fin n,
          (K.A₀ i j + K.Q (q t) i j) * (deriv v t i * v t j + v t i * deriv v t j) =
          (∑ i, ∑ j, (K.A₀ i j + K.Q (q t) i j) * deriv v t i * v t j) +
          (∑ i, ∑ j, (K.A₀ i j + K.Q (q t) i j) * v t i * deriv v t j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h1 : ∑ i, ∑ j, (K.A₀ i j + K.Q (q t) i j) * deriv v t i * v t j =
          ∑ i, deriv v t i * K.momentum (q t) (v t) i := by
        simp only [momentum, metric, Matrix.mulVec, dotProduct, Matrix.add_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : ∑ i, ∑ j, (K.A₀ i j + K.Q (q t) i j) * v t i * deriv v t j =
          ∑ i, deriv v t i * K.momentum (q t) (v t) i := by
        rw [Finset.sum_comm]
        simp only [momentum, metric, Matrix.mulVec, dotProduct, Matrix.add_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hsym : K.A₀ i j + K.Q (q t) i j = K.A₀ j i + K.Q (q t) j i := by
          have hA : K.A₀ i j = K.A₀ j i := by
            have := congrFun (congrFun K.A₀_symm j) i; simpa using this
          have hQ : K.Q (q t) i j = K.Q (q t) j i := by
            have := congrFun (congrFun (K.Q_symm (q t)) j) i; simpa using this
          rw [hA, hQ]
        rw [hsym]; ring
      rw [hsplit, h1, h2]; ring
    have hdQ_eq : ∑ i : Fin n, ∑ j : Fin n,
        (∑ k : Fin n, K.dQ (q t) i j (Pi.single k 1) * v t k) * (v t i * v t j) =
        2 * ∑ k : Fin n, v t k * K.dT₁_dq (q t) (v t) k := by
      simp only [dT₁_dq, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans (∑ i, ∑ k, ∑ j, K.dQ (q t) i j (Pi.single k 1) * v t k * (v t i * v t j))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
    have hsplitL : ∑ i : Fin n, (deriv v t i * K.momentum (q t) (v t) i +
        v t i * (K.dT₁_dq (q t) (v t) i + fU (q t) (Pi.single i 1))) =
        (∑ i, deriv v t i * K.momentum (q t) (v t) i) +
        (∑ i, v t i * K.dT₁_dq (q t) (v t) i) +
        (∑ i, v t i * fU (q t) (Pi.single i 1)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsplitR : ∑ i : Fin n, ∑ j : Fin n,
        ((∑ k : Fin n, K.dQ (q t) i j (Pi.single k 1) * v t k) * (v t i * v t j) +
         (K.A₀ i j + K.Q (q t) i j) * (deriv v t i * v t j + v t i * deriv v t j)) =
        (2 * ∑ k, v t k * K.dT₁_dq (q t) (v t) k) +
        (2 * ∑ i, deriv v t i * K.momentum (q t) (v t) i) := by
      rw [← hdQ_eq, ← hdv_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
    rw [hsplitL, hsplitR] at heq_deriv
    have hT_deriv : HasDerivAt (fun s ↦ K.T (q s) (v s))
        (∑ i : Fin n, v t i * fU (q t) (Pi.single i 1)) t := by
      have hfunT : (fun s ↦ K.T (q s) (v s)) =
          fun s ↦ (1 / 2) * ∑ i : Fin n, ∑ j : Fin n,
            (K.A₀ i j + K.Q (q s) i j) * (v s i * v s j) := by
        funext s
        have hs := congrFun h2T_eq s
        rw [← hs, K.sum_vel_momentum]; ring
      rw [hfunT]
      convert h2T.const_mul (1 / 2) using 1
      rw [hsplitL]; linarith
    have hU_deriv : HasDerivAt (fun s ↦ U (q s))
        (∑ i : Fin n, v t i * fU (q t) (Pi.single i 1)) t := by
      have hd : HasDerivAt (fun s ↦ U (q s)) (fU (q t) (v t)) t :=
        (hU (q t)).comp_hasDerivAt t hq
      convert hd using 1
      have hdecomp : v t = ∑ i : Fin n, v t i • Pi.single i (1 : ℝ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdecomp, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    convert hT_deriv.sub hU_deriv using 1
    ring
  intro t ht
  exact constant_of_has_deriv_right_zero
    (fun s hs ↦ (hderiv0 s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv0 s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

/-- **Lyapunov's Exact Section 6 Derivative Formula** (Lyapunov §6, p. 93):
along any Euler–Lagrange trajectory, Lyapunov's auxiliary function
`V(q, v) = ∑ i, q_i * ∂T/∂q'_i` satisfies
$$\frac{dV}{dt} = 2 T(q, v) + \sum_{i=1}^n q_i \frac{\partial T_1}{\partial q_i}(q, v) +
  \sum_{i=1}^n q_i \frac{\partial U}{\partial q_i}(q).$$ -/
theorem lyapunov_V_hasDerivAt {gradU : (Fin n → ℝ) → Fin n → ℝ}
    {q v : ℝ → Fin n → ℝ} (hEL : K.IsEulerLagrangeTrajectory gradU q v)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ K.lyapunovV (q s) (v s))
      (2 * K.T (q t) (v t) + ∑ i : Fin n, q t i * K.dT₁_dq (q t) (v t) i +
        ∑ i : Fin n, q t i * gradU (q t) i) t := by
  have hqi : ∀ i, HasDerivAt (fun s ↦ q s i) (v t i) t :=
    fun i ↦ (hasDerivAt_pi.1 (hEL.1 t ht)) i
  have hd : HasDerivAt (fun s ↦ K.lyapunovV (q s) (v s))
      (∑ i : Fin n, (v t i * K.momentum (q t) (v t) i +
        q t i * (K.dT₁_dq (q t) (v t) i + gradU (q t) i))) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hqi i).mul (hEL.2 t ht i)
  convert hd using 1
  rw [← K.sum_vel_momentum (q t) (v t)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Energy-Surface Derivative Identity** for `V = ∑ i, q_i * ∂T/∂q'_i` when `U = U_m + R`
with `U_m` homogeneous of degree `m`:
$$\frac{dV}{dt} = (m + 2) T - m h + \sum_{i=1}^n q_i \frac{\partial T_1}{\partial q_i} +
  \left(\sum_{i=1}^n q_i \frac{\partial R}{\partial q_i} - m R\right),$$
where `h = T(q, v) - U(q)`. -/
theorem lyapunov_V_energy_identity {m : ℕ} {U_m R : (Fin n → ℝ) → ℝ}
    {fUm fR : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ}
    (hhom : ∀ t : ℝ, 0 < t → ∀ q, U_m (t • q) = t ^ m * U_m q)
    (hUm : ∀ q, HasFDerivAt U_m (fUm q) q)
    {q v : ℝ → Fin n → ℝ}
    (hEL : K.IsEulerLagrangeTrajectory
      (fun x k ↦ fUm x (Pi.single k 1) + fR x (Pi.single k 1)) q v)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ K.lyapunovV (q s) (v s))
      (((m : ℝ) + 2) * K.T (q t) (v t) - (m : ℝ) * (K.T (q t) (v t) - (U_m (q t) + R (q t))) +
        ∑ i : Fin n, q t i * K.dT₁_dq (q t) (v t) i +
        ((∑ i : Fin n, q t i * fR (q t) (Pi.single i 1)) - (m : ℝ) * R (q t))) t := by
  have hd := K.lyapunov_V_hasDerivAt hEL ht
  convert hd using 1
  have heuler := euler_homogeneous_sum (hhom := fun s hs ↦ hhom s hs (q t)) (hUm (q t))
  have hsplit : ∑ i : Fin n, q t i * (fUm (q t) (Pi.single i 1) + fR (q t) (Pi.single i 1)) =
      (∑ i : Fin n, q t i * fUm (q t) (Pi.single i 1)) +
      (∑ i : Fin n, q t i * fR (q t) (Pi.single i 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, heuler]
  ring

/-- Coercivity helper for `T₀(v)`: `c₀ * ‖v‖^2 ≤ T₀(v)` for a positive constant `c₀`. -/
lemma exists_T₀_lower_bound [NeZero n] :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ v : Fin n → ℝ, c₀ * ‖v‖ ^ 2 ≤ K.T₀ v := by
  have hT0_cont : Continuous K.T₀ := by
    have hfun : K.T₀ = fun v ↦ (1 / 2) * ∑ i, ∑ j, K.A₀ i j * v i * v j := by
      funext v
      dsimp [T₀]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_const.mul (continuous_apply i)).mul (continuous_apply j))
  let S : Set (Fin n → ℝ) := {v | ‖v‖ = 1}
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset
      (isClosed_eq continuous_norm continuous_const)
      (fun v hv ↦ by rw [mem_closedBall_zero_iff]; exact hv.le)
  have hS_ne : S.Nonempty := ⟨fun _ ↦ 1, by change ‖(fun _ : Fin n ↦ (1 : ℝ))‖ = 1; simp⟩
  obtain ⟨v_min, hv_S, hv_min⟩ := hS_compact.exists_isMinOn hS_ne hT0_cont.continuousOn
  have hv_ne : v_min ≠ 0 := by intro h0; have : ‖v_min‖ = 1 := hv_S; simp [h0] at this
  have hc_pos : 0 < K.T₀ v_min := mul_pos (by norm_num) (K.A₀_posDef v_min hv_ne)
  refine ⟨K.T₀ v_min, hc_pos, fun v ↦ ?_⟩
  by_cases hv0 : v = 0
  · simp [hv0, T₀]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hu : (‖v‖⁻¹ • v) ∈ S := by
      change ‖‖v‖⁻¹ • v‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnv), inv_mul_cancel₀ hnv.ne']
    have h1 : K.T₀ v_min ≤ K.T₀ (‖v‖⁻¹ • v) := hv_min hu
    have hsmul : K.T₀ (‖v‖⁻¹ • v) = (‖v‖⁻¹) ^ 2 * K.T₀ v := by
      dsimp [T₀]; simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hsmul] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖)
    have h3 : (‖v‖⁻¹) ^ 2 * K.T₀ v * ‖v‖ ^ 2 = K.T₀ v := by field_simp [hnv.ne']
    linarith

/-- Perturbation bound: for sufficiently small `‖q‖ ≤ δ`,
`|2 * T₁(q, v) + ∑ k, q_k ∂T₁/∂q_k(q, v)| ≤ T₀(v)` and `|T₁(q, v)| ≤ ½ T₀(v)` for all `v`. -/
lemma exists_kinetic_perturbation_bound [NeZero n] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q v : Fin n → ℝ, ‖q‖ ≤ δ →
      |2 * K.T₁ q v + ∑ k : Fin n, q k * K.dT₁_dq q v k| ≤ K.T₀ v ∧
      |K.T₁ q v| ≤ (1 / 2) * K.T₀ v := by
  obtain ⟨c₀, hc₀, hT0_lb⟩ := K.exists_T₀_lower_bound
  have hQ_cont : ∀ i j, Continuous (fun q ↦ K.Q q i j) :=
    fun i j ↦ continuous_iff_continuousAt.2 fun q ↦ (K.Q_hasFDeriv q i j).continuousAt
  let φ : (Fin n → ℝ) → ℝ := fun q ↦
    (∑ i : Fin n, ∑ j : Fin n, |K.Q q i j|) +
    (1 / 2) * ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, |q k| * |K.dQ q i j (Pi.single k 1)|
  have hφ_cont : Continuous φ := by
    dsimp [φ]
    refine (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (hQ_cont i j).abs).add (continuous_const.mul (continuous_finsetSum _ fun k _ ↦
        continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          (continuous_apply k).abs.mul (K.dQ_cont i j k).abs))
  have hφ0 : φ 0 = 0 := by
    dsimp [φ]; simp [K.Q_zero]
  have hφ_ev : ∀ᶠ q in 𝓝 (0 : Fin n → ℝ), φ q < c₀ := by
    have hopen : IsOpen {y : ℝ | y < c₀} := isOpen_Iio
    exact hφ_cont.continuousAt.preimage_mem_nhds (hopen.mem_nhds (by simpa [hφ0] using hc₀))
  rw [Metric.eventually_nhds_iff] at hφ_ev
  obtain ⟨δ', hδ', hφ_lt⟩ := hφ_ev
  refine ⟨δ' / 2, by positivity, fun q v hq ↦ ?_⟩
  have hφ_le : φ q ≤ c₀ :=
    (hφ_lt (by rw [dist_zero_right]; linarith)).le
  have hT1_abs : |2 * K.T₁ q v| ≤ (∑ i : Fin n, ∑ j : Fin n, |K.Q q i j|) * ‖v‖ ^ 2 := by
    have h1 : 2 * K.T₁ q v = ∑ i : Fin n, ∑ j : Fin n, K.Q q i j * v i * v j := by
      dsimp [T₁]
      rw [show (2 : ℝ) * ((1 / 2) * dotProduct v (K.Q q *ᵥ v)) = dotProduct v (K.Q q *ᵥ v) by ring]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1]
    calc |∑ i, ∑ j, K.Q q i j * v i * v j|
        ≤ ∑ i, |∑ j, K.Q q i j * v i * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |K.Q q i j * v i * v j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |K.Q q i j| * ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, sq]
          have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
          have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
          have h1' := mul_le_mul_of_nonneg_left hvi (abs_nonneg (K.Q q i j))
          have h2' := mul_le_mul h1' hvj (abs_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          linarith
      _ = (∑ i, ∑ j, |K.Q q i j|) * ‖v‖ ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
  have hdT1_abs : |∑ k : Fin n, q k * K.dT₁_dq q v k| ≤
      ((1 / 2) * ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        |q k| * |K.dQ q i j (Pi.single k 1)|) * ‖v‖ ^ 2 := by
    have h1 : ∑ k : Fin n, q k * K.dT₁_dq q v k =
        (1 / 2) * ∑ k, ∑ i, ∑ j, q k * K.dQ q i j (Pi.single k 1) * v i * v j := by
      simp only [dT₁_dq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2) * |∑ k, ∑ i, ∑ j, q k * K.dQ q i j (Pi.single k 1) * v i * v j|
        ≤ (1 / 2) * ∑ k, |∑ i, ∑ j, q k * K.dQ q i j (Pi.single k 1) * v i * v j| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / 2) * ∑ k, ∑ i, |∑ j, q k * K.dQ q i j (Pi.single k 1) * v i * v j| := by
          gcongr with k; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / 2) * ∑ k, ∑ i, ∑ j, |q k * K.dQ q i j (Pi.single k 1) * v i * v j| := by
          gcongr with k _ i; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / 2) * ∑ k, ∑ i, ∑ j, |q k| * |K.dQ q i j (Pi.single k 1)| * ‖v‖ ^ 2 := by
          gcongr with k _ i _ j _
          rw [abs_mul, abs_mul, abs_mul, sq]
          have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
          have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
          have h1' := mul_le_mul_of_nonneg_left hvi
            (mul_nonneg (abs_nonneg (q k)) (abs_nonneg (K.dQ q i j (Pi.single k 1))))
          have h2' := mul_le_mul h1' hvj (abs_nonneg _)
            (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _))
          linarith
      _ = ((1 / 2) * ∑ k, ∑ i, ∑ j, |q k| * |K.dQ q i j (Pi.single k 1)|) * ‖v‖ ^ 2 := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
  have hsum_nn : 0 ≤ (1 / 2) * ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      |q k| * |K.dQ q i j (Pi.single k 1)| :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (abs_nonneg _) (abs_nonneg _))
  constructor
  · calc |2 * K.T₁ q v + ∑ k, q k * K.dT₁_dq q v k|
        ≤ |2 * K.T₁ q v| + |∑ k, q k * K.dT₁_dq q v k| := abs_add_le _ _
      _ ≤ φ q * ‖v‖ ^ 2 := by dsimp [φ]; linarith
      _ ≤ c₀ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hφ_le (sq_nonneg ‖v‖)
      _ ≤ K.T₀ v := hT0_lb v
  · have hQ_le : ∑ i : Fin n, ∑ j : Fin n, |K.Q q i j| ≤ c₀ := by dsimp [φ] at hφ_le; linarith
    have h2T1 : |2 * K.T₁ q v| ≤ K.T₀ v := by
      calc |2 * K.T₁ q v| ≤ (∑ i, ∑ j, |K.Q q i j|) * ‖v‖ ^ 2 := hT1_abs
        _ ≤ c₀ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hQ_le (sq_nonneg ‖v‖)
        _ ≤ K.T₀ v := hT0_lb v
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2T1
    linarith

/-- **Lyapunov (1897), Section 6 Main Theorem — Case 2°** (pp. 92–93):
consider a general conservative mechanical system with Riemannian kinetic energy
`T(q, v) = T₀(v) + T₁(q, v)` (`T₀` positive definite, `T₁` vanishing at `q = 0`) and force
function `U(q) = U_{2m}(q) + R(q)` (`m ≥ 1`), where:
- `U_{2m}` is continuous, homogeneous of degree `2m`, and positive definite (so `U` has a strict
  local minimum at `q = 0`, recognized by its lowest-order homogeneous term `U_{2m}`);
- the higher-order remainder `R` satisfies `∑ i, q_i ∂R/∂q_i = o(‖q‖^(2m))` as `q → 0`.

Then there exists a fixed radius `l > 0` such that:
1. `V(q, v) = ∑ i, q_i ∂T/∂q'_i` takes strictly positive values arbitrarily close to `(0, 0)`
   (specifically `V(q, q) = 2 T(q, q) > 0` for all `0 < ‖q‖ ≤ l`);
2. its orbital derivative `V'(q, v) = 2T + ∑ q_i ∂T₁/∂q_i + 2m U_{2m} + ∑ q_i ∂R/∂q_i` is
   **positive definite** on the closed cube `‖(q, v)‖ ≤ l`; and
3. **every** Euler–Lagrange trajectory starting with `‖q(0)‖ < l`, `‖v(0)‖ < l`, and
   `V(q(0), v(0)) > 0` exits the cube in finite time. -/
theorem lyapunov_1897_section6_instability [NeZero n] {m : ℕ} (hm : 1 ≤ m)
    {U2m : (Fin n → ℝ) → ℝ} {fU2m fR : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ}
    (hU2m_cont : Continuous U2m)
    (hU2m_hom : ∀ t : ℝ, 0 < t → ∀ q, U2m (t • q) = t ^ (2 * m) * U2m q)
    (hU2m_pos : ∀ q : Fin n → ℝ, q ≠ 0 → 0 < U2m q)
    (hU2m_zero : U2m 0 = 0)
    (hU2m_deriv : ∀ q, HasFDerivAt U2m (fU2m q) q)
    (hfR_cont : Continuous (fun q ↦ ∑ i : Fin n, q i * fR q (Pi.single i 1)))
    (hR_o : ∀ ε > 0, ∃ δ > 0, ∀ q : Fin n → ℝ, ‖q‖ ≤ δ →
      |∑ i : Fin n, q i * fR q (Pi.single i 1)| ≤ ε * ‖q‖ ^ (2 * m)) :
    ∃ l : ℝ, 0 < l ∧
      (∀ ε > 0, ∃ q v : Fin n → ℝ, ‖q‖ < ε ∧ ‖v‖ < ε ∧ 0 < K.lyapunovV q v) ∧
      ∀ q v : ℝ → Fin n → ℝ,
        K.IsEulerLagrangeTrajectory
          (fun x k ↦ fU2m x (Pi.single k 1) + fR x (Pi.single k 1)) q v →
        (∀ t ≥ 0, ContinuousAt v t) →
        ‖q 0‖ < l → ‖v 0‖ < l → 0 < K.lyapunovV (q 0) (v 0) →
        ∃ t > 0, (∃ i : Fin n, |q t i| = l) ∨ (∃ i : Fin n, |v t i| = l) := by
  obtain ⟨δ₁, hδ₁, hkin⟩ := K.exists_kinetic_perturbation_bound
  obtain ⟨cU, hcU, hU_lb⟩ :=
    exists_homogeneous_lower_bound (by omega : 1 ≤ 2 * m) hU2m_cont hU2m_hom hU2m_pos hU2m_zero
  obtain ⟨δ₂, hδ₂, hR_bd⟩ := hR_o (m * cU) (by positivity)
  let l : ℝ := min δ₁ δ₂
  have hl : 0 < l := lt_min hδ₁ hδ₂
  let V : (Fin n ⊕ Fin n → ℝ) → ℝ := fun z ↦ K.lyapunovV (z ∘ Sum.inl) (z ∘ Sum.inr)
  let V' : (Fin n ⊕ Fin n → ℝ) → ℝ := fun z ↦
    2 * K.T (z ∘ Sum.inl) (z ∘ Sum.inr) +
    (∑ i : Fin n, z (Sum.inl i) * K.dT₁_dq (z ∘ Sum.inl) (z ∘ Sum.inr) i) +
    ((2 * m : ℕ) : ℝ) * U2m (z ∘ Sum.inl) +
    (∑ i : Fin n, z (Sum.inl i) * fR (z ∘ Sum.inl) (Pi.single i 1))
  have hQ_cont : ∀ i j, Continuous (fun q ↦ K.Q q i j) :=
    fun i j ↦ continuous_iff_continuousAt.2 fun q ↦ (K.Q_hasFDeriv q i j).continuousAt
  have hq_cont : Continuous (fun z : Fin n ⊕ Fin n → ℝ ↦ z ∘ Sum.inl) :=
    continuous_pi fun i ↦ continuous_apply (Sum.inl i)
  have hV_cont : Continuous V := by
    have hfun : V = fun z ↦ ∑ i, ∑ j, (K.A₀ i j + K.Q (z ∘ Sum.inl) i j) *
        z (Sum.inl i) * z (Sum.inr j) := by
      funext z
      simp only [V, lyapunovV, momentum, metric, Matrix.mulVec, dotProduct, Matrix.add_apply,
        Finset.mul_sum, Function.comp_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_const.add ((hQ_cont i j).comp hq_cont)).mul
        (continuous_apply (Sum.inl i))).mul (continuous_apply (Sum.inr j))
  have hV'_cont : Continuous V' := by
    have hT_cont : Continuous (fun z : Fin n ⊕ Fin n → ℝ ↦ K.T (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
      have hfun : (fun z : Fin n ⊕ Fin n → ℝ ↦ K.T (z ∘ Sum.inl) (z ∘ Sum.inr)) =
          fun z ↦ (1 / 2) * ∑ i, ∑ j, (K.A₀ i j + K.Q (z ∘ Sum.inl) i j) *
            z (Sum.inr i) * z (Sum.inr j) := by
        funext z; rw [K.T_eq_metric]
        congr 1
        simp only [metric, Matrix.mulVec, dotProduct, Matrix.add_apply, Finset.mul_sum,
          Function.comp_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfun]
      exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        continuous_finsetSum _ fun j _ ↦
          ((continuous_const.add ((hQ_cont i j).comp hq_cont)).mul
            (continuous_apply (Sum.inr i))).mul (continuous_apply (Sum.inr j)))
    have hdT_cont : Continuous (fun z : Fin n ⊕ Fin n → ℝ ↦
        ∑ i : Fin n, z (Sum.inl i) * K.dT₁_dq (z ∘ Sum.inl) (z ∘ Sum.inr) i) := by
      refine continuous_finsetSum _ fun k _ ↦ (continuous_apply (Sum.inl k)).mul ?_
      dsimp [dT₁_dq]
      exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        continuous_finsetSum _ fun j _ ↦
          (((K.dQ_cont i j k).comp hq_cont).mul (continuous_apply (Sum.inr i))).mul
            (continuous_apply (Sum.inr j)))
    exact (((continuous_const.mul hT_cont).add hdT_cont).add
      (continuous_const.mul (hU2m_cont.comp hq_cont))).add (hfR_cont.comp hq_cont)
  have hV0 : V 0 = 0 := by simp [V, lyapunovV]
  have hq_norm : ∀ z : Fin n ⊕ Fin n → ℝ, ‖z ∘ Sum.inl‖ ≤ ‖z‖ := fun z ↦
    (norm_le_iff_forall_abs_le (norm_nonneg z) _).2 fun i ↦ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm z (Sum.inl i)
  have hV'pos : IsPosDefOnBall V' l := by
    refine ⟨?_, ?_⟩
    · change 2 * K.T 0 0 + (∑ i : Fin n, (0 : ℝ) * K.dT₁_dq 0 0 i) +
        ((2 * m : ℕ) : ℝ) * U2m 0 + (∑ i : Fin n, (0 : ℝ) * fR 0 (Pi.single i 1)) = 0
      simp [T, T₀, T₁, hU2m_zero]
    · intro z hz hzne
      have hqle : ‖z ∘ Sum.inl‖ ≤ l := le_trans (hq_norm z) hz
      have hqδ₁ : ‖z ∘ Sum.inl‖ ≤ δ₁ := le_trans hqle (min_le_left δ₁ δ₂)
      have hqδ₂ : ‖z ∘ Sum.inl‖ ≤ δ₂ := le_trans hqle (min_le_right δ₁ δ₂)
      have hkin_z := (hkin (z ∘ Sum.inl) (z ∘ Sum.inr) hqδ₁).1
      simp only [Function.comp_apply] at hkin_z
      have hT_part : K.T₀ (z ∘ Sum.inr) ≤
          2 * K.T (z ∘ Sum.inl) (z ∘ Sum.inr) +
          ∑ i : Fin n, z (Sum.inl i) * K.dT₁_dq (z ∘ Sum.inl) (z ∘ Sum.inr) i := by
        have hTdef : 2 * K.T (z ∘ Sum.inl) (z ∘ Sum.inr) =
            2 * K.T₀ (z ∘ Sum.inr) + 2 * K.T₁ (z ∘ Sum.inl) (z ∘ Sum.inr) := by
          dsimp [T]; ring
        have habs := neg_abs_le (2 * K.T₁ (z ∘ Sum.inl) (z ∘ Sum.inr) +
          ∑ i : Fin n, z (Sum.inl i) * K.dT₁_dq (z ∘ Sum.inl) (z ∘ Sum.inr) i)
        linarith
      have hU_part : (m : ℝ) * cU * ‖z ∘ Sum.inl‖ ^ (2 * m) ≤
          ((2 * m : ℕ) : ℝ) * U2m (z ∘ Sum.inl) +
          ∑ i : Fin n, z (Sum.inl i) * fR (z ∘ Sum.inl) (Pi.single i 1) := by
        have h1 := hU_lb (z ∘ Sum.inl)
        have h2 := hR_bd (z ∘ Sum.inl) hqδ₂
        simp only [Function.comp_apply] at h2
        have h3 := neg_abs_le (∑ i : Fin n, z (Sum.inl i) * fR (z ∘ Sum.inl) (Pi.single i 1))
        push_cast
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        nlinarith
      have hT0_nn : 0 ≤ K.T₀ (z ∘ Sum.inr) := by
        by_cases hv0 : z ∘ Sum.inr = 0
        · simp [hv0, T₀]
        · exact (mul_pos (by norm_num) (K.A₀_posDef _ hv0)).le
      have hU_nn : 0 ≤ (m : ℝ) * cU * ‖z ∘ Sum.inl‖ ^ (2 * m) := by positivity
      by_cases hq0 : z ∘ Sum.inl = 0
      · have hv_ne : z ∘ Sum.inr ≠ 0 := by
          intro hv0; apply hzne; funext s
          cases s with
          | inl i => exact congrFun hq0 i
          | inr i => exact congrFun hv0 i
        have hT0_pos : 0 < K.T₀ (z ∘ Sum.inr) :=
          mul_pos (by norm_num) (K.A₀_posDef _ hv_ne)
        dsimp [V']; linarith
      · have hq_pos : 0 < ‖z ∘ Sum.inl‖ := norm_pos_iff.2 hq0
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hU_pos : 0 < (m : ℝ) * cU * ‖z ∘ Sum.inl‖ ^ (2 * m) := by positivity
        dsimp [V']; linarith
  refine ⟨l, hl, ?_, ?_⟩
  · intro ε hε
    let r : ℝ := min (ε / 2) δ₁
    have hr : 0 < r := lt_min (by positivity) hδ₁
    let q : Fin n → ℝ := fun _ ↦ r
    have hq_norm_eq : ‖q‖ = r := by simp [q, hr.le]
    have hq_ne : q ≠ 0 := by intro h0; rw [h0, norm_zero] at hq_norm_eq; linarith
    have hq_lt : ‖q‖ < ε := by
      rw [hq_norm_eq]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hV_pos : 0 < K.lyapunovV q q := by
      have h1 : K.lyapunovV q q = 2 * K.T q q := K.sum_vel_momentum q q
      have h2 := (hkin q q (by rw [hq_norm_eq]; exact min_le_right _ _)).2
      have hT0_pos : 0 < K.T₀ q := mul_pos (by norm_num) (K.A₀_posDef q hq_ne)
      have h3 := neg_abs_le (K.T₁ q q)
      rw [h1]; dsimp [T]; linarith
    exact ⟨q, q, hq_lt, hq_lt, hV_pos⟩
  · intro q v hEL hv_cont_t hq0 hv0 hV0_pos
    let z : ℝ → Fin n ⊕ Fin n → ℝ := fun t ↦ Sum.elim (q t) (v t)
    have hz_cont : ContinuousOn z (Ici 0) := by
      intro t ht
      have hqt : ContinuousAt q t := (hEL.1 t ht).continuousAt
      have hvt : ContinuousAt v t := hv_cont_t t ht
      have hzt : ContinuousAt z t := by
        rw [continuousAt_pi]
        intro s
        cases s with
        | inl i => exact (continuousAt_pi.1 hqt) i
        | inr i => exact (continuousAt_pi.1 hvt) i
      exact hzt.continuousWithinAt
    have hz0_norm : ‖z 0‖ < l := by
      rw [norm_lt_iff_forall_abs_lt hl]
      intro s
      cases s with
      | inl i => exact (norm_lt_iff_forall_abs_lt hl (q 0)).1 hq0 i
      | inr i => exact (norm_lt_iff_forall_abs_lt hl (v 0)).1 hv0 i
    have hexit : ∃ t > 0, ∃ s : Fin n ⊕ Fin n, |z t s| = l := by
      refine exists_hit_boundary hl hz_cont hz0_norm ?_
      by_contra hstay
      push Not at hstay
      have hle : ∀ t ≥ 0, ‖z t‖ ≤ l := fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | htpos
        · exact hz0_norm.le
        · exact (hstay t htpos).le
      have hVz_deriv : ∀ t ≥ 0, HasDerivAt (fun s ↦ V (z s)) (V' (z t)) t := by
        intro t ht
        have hd := K.lyapunov_V_hasDerivAt hEL ht
        have hfeq : (fun s ↦ V (z s)) = fun s ↦ K.lyapunovV (q s) (v s) := by
          funext s; rfl
        rw [hfeq]
        convert hd using 1
        have heuler := euler_homogeneous_sum (hhom := fun s hs ↦ hU2m_hom s hs (q t))
          (hU2m_deriv (q t))
        have hsplit : ∑ i : Fin n, q t i * (fU2m (q t) (Pi.single i 1) + fR (q t) (Pi.single i 1)) =
            (∑ i : Fin n, q t i * fU2m (q t) (Pi.single i 1)) +
            (∑ i : Fin n, q t i * fR (q t) (Pi.single i 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        dsimp [V', z]
        change 2 * K.T (q t) (v t) + ∑ i, q t i * K.dT₁_dq (q t) (v t) i +
            ((2 * m : ℕ) : ℝ) * U2m (q t) + ∑ i, q t i * fR (q t) (Pi.single i 1) =
            2 * K.T (q t) (v t) + ∑ i, q t i * K.dT₁_dq (q t) (v t) i +
            ∑ i, q t i * (fU2m (q t) (Pi.single i 1) + fR (q t) (Pi.single i 1))
        rw [hsplit, heuler]
        ring
      have hV_ge : ∀ t ≥ 0, V (z 0) ≤ V (z t) := fun t ht ↦
        le_of_hasDerivAt_nonneg ht
          (fun s hs ↦ hVz_deriv s hs.1)
          (fun s hs ↦ by
            by_cases h0 : z s = 0
            · rw [h0, hV'pos.1]
            · exact (hV'pos.2 (z s) (hle s hs.1) h0).le)
      let Kset : Set (Fin n ⊕ Fin n → ℝ) := {y ∈ closedBall 0 l | V (z 0) ≤ V y}
      have hK_compact : IsCompact Kset :=
        (isCompact_closedBall (0 : Fin n ⊕ Fin n → ℝ) l).of_isClosed_subset
          (hV_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici)
          (fun y hy ↦ hy.1)
      have hK_ne : Kset.Nonempty := ⟨z 0, mem_closedBall_zero_iff.2 hz0_norm.le, le_rfl⟩
      obtain ⟨y_min, hy_min_K, hmin⟩ :=
        hK_compact.exists_isMinOn hK_ne hV'_cont.continuousOn
      have hy_min_ne : y_min ≠ 0 := by
        intro h0; have := hy_min_K.2; rw [h0, hV0] at this; exact not_le_of_gt hV0_pos this
      have hμ_pos : 0 < V' y_min :=
        hV'pos.2 y_min (mem_closedBall_zero_iff.1 hy_min_K.1) hy_min_ne
      obtain ⟨y_max, _, hmax⟩ :=
        (isCompact_closedBall (0 : Fin n ⊕ Fin n → ℝ) l).exists_isMaxOn
          ⟨0, mem_closedBall_self hl.le⟩ hV_cont.continuousOn
      have hV0_le_max : V (z 0) ≤ V y_max := hmax (mem_closedBall_zero_iff.2 hz0_norm.le)
      let T_end : ℝ := (V y_max - V (z 0) + 1) / V' y_min
      have hT_pos : 0 < T_end := div_pos (by linarith) hμ_pos
      have hgrowth : V (z 0) + V' y_min * T_end ≤ V (z T_end) :=
        linear_lower_bound_of_hasDerivAt hT_pos.le
          (fun s hs ↦ hVz_deriv s hs.1)
          (fun s hs ↦ hmin ⟨mem_closedBall_zero_iff.2 (hle s hs.1), hV_ge s hs.1⟩)
      have hbound : V (z T_end) ≤ V y_max :=
        hmax (mem_closedBall_zero_iff.2 (hle T_end hT_pos.le))
      have hcalc : V (z 0) + V' y_min * T_end = V y_max + 1 := by
        dsimp [T_end]; field_simp [hμ_pos.ne']; ring
      linarith
    obtain ⟨t, ht, s, hs⟩ := hexit
    cases s with
    | inl i => exact ⟨t, ht, Or.inl ⟨i, hs⟩⟩
    | inr i => exact ⟨t, ht, Or.inr ⟨i, hs⟩⟩

/-- **Energy-Surface Instability for Homogeneous Potentials (General Riemannian Metric)**:
for a general Riemannian kinetic energy `T = T₀ + T₁` and a homogeneous force function `U = U_m`
of **any** degree `m ≥ 2` taking a strictly positive value `U_m(q_*) > 0` (NOT requiring `U_m` to
be positive definite!), there exists `l > 0` such that for every `c > 0` with `‖c • q_*‖ < l`,
every Euler–Lagrange trajectory starting from rest at `q(0) = c • q_*`, `v(0) = 0` (on the
negative-energy surface `h = -c^m U_m(q_*) < 0`) satisfies `dV/dt ≥ m * (-h) > 0` while
`‖q(t)‖ ≤ l`, and therefore **must exit the coordinate ball `‖q‖ < l` in finite time**! -/
theorem instability_homogeneous_riemannian [NeZero n] {m : ℕ} (hm : 2 ≤ m)
    {U_m : (Fin n → ℝ) → ℝ} {fUm : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ}
    (hUm_cont : Continuous U_m)
    (hUm_hom : ∀ t : ℝ, 0 < t → ∀ q, U_m (t • q) = t ^ m * U_m q)
    (hUm_deriv : ∀ q, HasFDerivAt U_m (fUm q) q)
    {q_star : Fin n → ℝ} (hq_star_pos : 0 < U_m q_star) :
    ∃ l : ℝ, 0 < l ∧ ∀ c : ℝ, 0 < c → ‖c • q_star‖ < l →
      ∀ q v : ℝ → Fin n → ℝ,
        K.IsEulerLagrangeTrajectory (fun x k ↦ fUm x (Pi.single k 1)) q v →
        (∀ t ≥ 0, DifferentiableAt ℝ v t) →
        q 0 = c • q_star → v 0 = 0 →
        ∃ t > 0, ∃ i : Fin n, |q t i| = l := by
  obtain ⟨δ, hδ, hkin⟩ := K.exists_kinetic_perturbation_bound
  obtain ⟨c₀, hc₀, hT0_lb⟩ := K.exists_T₀_lower_bound
  refine ⟨δ, hδ, fun c hc hcnorm q v hEL hv_diff hq0 hv0 ↦ ?_⟩
  have hcont_q : ContinuousOn q (Ici 0) :=
    fun t ht ↦ (hEL.1 t ht).continuousAt.continuousWithinAt
  refine exists_hit_boundary hδ hcont_q (by simpa [hq0] using hcnorm) ?_
  by_contra hstay
  push Not at hstay
  have hle : ∀ t ≥ 0, ‖q t‖ ≤ δ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simpa [hq0] using hcnorm.le
    · exact (hstay t htpos).le
  have hcons := K.lagrangian_energy_conserved hUm_deriv hEL hv_diff
  have hT0_zero : K.T (q 0) (v 0) = 0 := by rw [hv0]; simp [T, T₀, T₁]
  have hU0_pos : 0 < U_m (q 0) := by
    rw [hq0, hUm_hom c hc q_star]; positivity
  obtain ⟨q_max, _, hUmax⟩ := (isCompact_closedBall (0 : Fin n → ℝ) δ).exists_isMaxOn
    ⟨0, mem_closedBall_self hδ.le⟩ hUm_cont.continuousOn
  have hv_bound : ∀ t ≥ 0, ‖v t‖ ≤ Real.sqrt (2 * U_m q_max / c₀) := by
    intro t ht
    have h1 := hcons t ht
    rw [hT0_zero, zero_sub] at h1
    have hT_le : K.T (q t) (v t) ≤ U_m q_max := by
      have hUt : U_m (q t) ≤ U_m q_max := hUmax (mem_closedBall_zero_iff.2 (hle t ht))
      linarith
    have hT1_bd := (hkin (q t) (v t) (hle t ht)).2
    have hT_ge : (1 / 2) * K.T₀ (v t) ≤ K.T (q t) (v t) := by
      have := neg_abs_le (K.T₁ (q t) (v t))
      dsimp [T]; linarith
    have hsq : ‖v t‖ ^ 2 ≤ 2 * U_m q_max / c₀ := by
      have hlb := hT0_lb (v t)
      rw [le_div_iff₀ hc₀]
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  let Mv : ℝ := Real.sqrt (2 * U_m q_max / c₀)
  have hQ_cont : ∀ i j, Continuous (fun x ↦ K.Q x i j) :=
    fun i j ↦ continuous_iff_continuousAt.2 fun x ↦ (K.Q_hasFDeriv x i j).continuousAt
  let A_norm : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, ∑ j : Fin n, |K.A₀ i j + K.Q x i j|
  have hAn_cont : Continuous A_norm :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_const.add (hQ_cont i j)).abs
  obtain ⟨q_A, _, hAmax⟩ := (isCompact_closedBall (0 : Fin n → ℝ) δ).exists_isMaxOn
    ⟨0, mem_closedBall_self hδ.le⟩ hAn_cont.continuousOn
  let M : ℝ := A_norm q_A * δ * Mv
  have hV_le_M : ∀ t ≥ 0, K.lyapunovV (q t) (v t) ≤ M := by
    intro t ht
    have hfun : K.lyapunovV (q t) (v t) =
        ∑ i, ∑ j, (K.A₀ i j + K.Q (q t) i j) * q t i * v t j := by
      simp only [lyapunovV, momentum, metric, Matrix.mulVec, dotProduct, Matrix.add_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    have hMv_nn : 0 ≤ Mv := Real.sqrt_nonneg _
    have hvt_le : ‖v t‖ ≤ Mv := hv_bound t ht
    calc ∑ i, ∑ j, (K.A₀ i j + K.Q (q t) i j) * q t i * v t j
        ≤ ∑ i, ∑ j, |K.A₀ i j + K.Q (q t) i j| * δ * Mv := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hqi : |q t i| ≤ δ :=
            le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (q t) i) (hle t ht)
          have hvj : |v t j| ≤ Mv :=
            le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v t) j) hvt_le
          have h1 := le_abs_self ((K.A₀ i j + K.Q (q t) i j) * q t i * v t j)
          rw [abs_mul, abs_mul] at h1
          have h2 := mul_le_mul_of_nonneg_left hqi (abs_nonneg (K.A₀ i j + K.Q (q t) i j))
          have h3 := mul_le_mul h2 hvj (abs_nonneg _) (mul_nonneg (abs_nonneg _) hδ.le)
          linarith
      _ = A_norm (q t) * δ * Mv := by
          dsimp [A_norm]; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ M := by
          dsimp [M]
          have hAn_le : A_norm (q t) ≤ A_norm q_A := hAmax (mem_closedBall_zero_iff.2 (hle t ht))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAn_le hδ.le) hMv_nn
  have hdV_ge : ∀ t ≥ 0,
      HasDerivAt (fun s ↦ K.lyapunovV (q s) (v s))
        (2 * K.T (q t) (v t) + ∑ i : Fin n, q t i * K.dT₁_dq (q t) (v t) i +
          (m : ℝ) * U_m (q t)) t := by
    intro t ht
    have hd := K.lyapunov_V_hasDerivAt hEL ht
    convert hd using 1
    rw [euler_homogeneous_sum (hhom := fun s hs ↦ hUm_hom s hs (q t)) (hUm_deriv (q t))]
  have hrate : ∀ t ≥ 0, (m : ℝ) * U_m (q 0) ≤
      2 * K.T (q t) (v t) + ∑ i : Fin n, q t i * K.dT₁_dq (q t) (v t) i + (m : ℝ) * U_m (q t) := by
    intro t ht
    have h1 := hcons t ht
    rw [hT0_zero, zero_sub] at h1
    have hU_eq : U_m (q t) = K.T (q t) (v t) + U_m (q 0) := by linarith
    have hkin_t := hkin (q t) (v t) (hle t ht)
    have hT0_nn : 0 ≤ K.T₀ (v t) := by
      by_cases hv0' : v t = 0
      · simp [hv0', T₀]
      · exact (mul_pos (by norm_num) (K.A₀_posDef _ hv0')).le
    have hT_nn : 0 ≤ K.T (q t) (v t) := by
      have := neg_abs_le (K.T₁ (q t) (v t))
      dsimp [T]; linarith [hkin_t.2]
    have hkin_part : 0 ≤ 2 * K.T (q t) (v t) + ∑ i : Fin n, q t i * K.dT₁_dq (q t) (v t) i := by
      have := neg_abs_le (2 * K.T₁ (q t) (v t) + ∑ i : Fin n, q t i * K.dT₁_dq (q t) (v t) i)
      have hTdef : 2 * K.T (q t) (v t) = 2 * K.T₀ (v t) + 2 * K.T₁ (q t) (v t) := by
        dsimp [T]; ring
      linarith [hkin_t.1]
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [hU_eq]
    nlinarith
  have hμ_pos : 0 < (m : ℝ) * U_m (q 0) := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    positivity
  have hV0_eq : K.lyapunovV (q 0) (v 0) = 0 := by rw [hv0]; simp [lyapunovV, momentum]
  have hM_nn : 0 ≤ M := by
    have h0 := hV_le_M 0 le_rfl; linarith
  let T_end : ℝ := (M + 1) / ((m : ℝ) * U_m (q 0))
  have hT_pos : 0 < T_end := div_pos (by linarith) hμ_pos
  have hgrowth := linear_lower_bound_of_hasDerivAt hT_pos.le
    (fun s hs ↦ hdV_ge s hs.1) (fun s hs ↦ hrate s hs.1)
  have hbound := hV_le_M T_end hT_pos.le
  have hcalc : (m : ℝ) * U_m (q 0) * T_end = M + 1 := by
    dsimp [T_end]; field_simp [hμ_pos.ne']
  linarith

end RiemannianKinetic

/-- Standard Euclidean kinetic energy `T(v) = ½ ‖v‖₂²` (`A₀ = I`, `Q = 0`). -/
def euclideanKinetic (n : ℕ) : RiemannianKinetic n where
  A₀ := 1
  A₀_symm := Matrix.transpose_one
  A₀_posDef := fun v hv ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    rw [Matrix.one_mulVec]
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
      ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
  Q := fun _ ↦ 0
  Q_symm := fun _ ↦ Matrix.transpose_zero
  Q_zero := rfl
  dQ := fun _ _ _ ↦ 0
  Q_hasFDeriv := fun _ _ _ ↦ hasFDerivAt_const (0 : ℝ) _
  dQ_cont := fun _ _ _ ↦ continuous_const

/-- **Constant-Metric Instability Theorem for Homogeneous Potentials** (`T = ½ ‖q'‖₂²`,
`q'' = ∇U_m(q)`): if `U_m` is homogeneous of any degree `m ≥ 2` and takes a positive value
`U_m(q_*) > 0`, then there exists `l > 0` such that for every `c > 0` with `‖c • q_*‖ < l`,
every Newtonian trajectory starting from rest at `q(0) = c • q_*`, `v(0) = 0` exits the ball
`‖q‖ < l` in finite time. -/
theorem instability_homogeneous_constant_metric {n m : ℕ} [NeZero n] (hm : 2 ≤ m)
    {U_m : (Fin n → ℝ) → ℝ} {fUm : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ}
    (hUm_cont : Continuous U_m)
    (hUm_hom : ∀ t : ℝ, 0 < t → ∀ q, U_m (t • q) = t ^ m * U_m q)
    (hUm_deriv : ∀ q, HasFDerivAt U_m (fUm q) q)
    {q_star : Fin n → ℝ} (hq_star_pos : 0 < U_m q_star) :
    ∃ l : ℝ, 0 < l ∧ ∀ c : ℝ, 0 < c → ‖c • q_star‖ < l →
      ∀ q v : ℝ → Fin n → ℝ,
        (∀ t ≥ 0, HasDerivAt q (v t) t) →
        (∀ t ≥ 0, HasDerivAt v (fun k ↦ fUm (q t) (Pi.single k 1)) t) →
        q 0 = c • q_star → v 0 = 0 →
        ∃ t > 0, ∃ i : Fin n, |q t i| = l := by
  have hmain := (euclideanKinetic n).instability_homogeneous_riemannian hm
    hUm_cont hUm_hom hUm_deriv hq_star_pos
  obtain ⟨l, hl, hrun⟩ := hmain
  refine ⟨l, hl, fun c hc hcnorm q v hq hv hq0 hv0 ↦ ?_⟩
  have hEL : (euclideanKinetic n).IsEulerLagrangeTrajectory
      (fun x k ↦ fUm x (Pi.single k 1)) q v := by
    refine ⟨hq, fun t ht i ↦ ?_⟩
    have hmom : (fun s ↦ (euclideanKinetic n).momentum (q s) (v s) i) = fun s ↦ v s i := by
      funext s; simp [RiemannianKinetic.momentum, RiemannianKinetic.metric, euclideanKinetic]
    have hdT : (euclideanKinetic n).dT₁_dq (q t) (v t) i = 0 := by
      simp [RiemannianKinetic.dT₁_dq, euclideanKinetic]
    rw [hmom, hdT, zero_add]
    exact (hasDerivAt_pi.1 (hv t ht)) i
  exact hrun c hc hcnorm q v hEL (fun t ht ↦ (hv t ht).differentiableAt) hq0 hv0

end Section6Lagrangian

end SovietLean.Lyapunov1897
