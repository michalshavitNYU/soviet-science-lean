module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Basic.Complex.Basic

/-!
# A. M. Lyapunov (1892), *The General Problem of the Stability of Motion*

Original title: *Общая задача об устойчивости движения* (*Obshchaya zadacha ob ustoichivosti
dvizheniya*), doctoral dissertation, Kharkov Mathematical Society (Tipografiya Zilberberga,
Kharkov, 1892, [i–xi], 1–251 pp.).

Entry: `entries/mechanics/1892-lyapunov-stability-of-motion/`.

**Overview.** Lyapunov's 1892 Kharkov doctoral dissertation founded modern stability theory for
ordinary differential equations and dynamical systems. In Chapter I (§16), Lyapunov introduces
his **Direct (Second) Method**: determining stability, asymptotic stability, and instability of
an equilibrium directly from the sign of an auxiliary scalar function $V(x)$ and its total time
derivative $\dot{V}(x)$ along trajectories, without solving the differential equations. In
Chapter II (§20), Lyapunov applies the direct method to constant-coefficient linear systems
$\dot{x} = Ax$ via quadratic forms $V(x) = x^T P x$, introducing the **Lyapunov matrix
equation** $A^T P + P A = -Q$ and linking its positive-definite solutions to exponential decay
and Hurwitz stability ($\operatorname{Re}(\mu) < 0$ for every eigenvalue $\mu$ of $A$).

## Main results formalized

1. **Compactness of spheres & annuli (`exists_min_on_sphere`, `exists_pos_inf_on_sphere`,
   `exists_pos_inf_on_annulus`)**: A continuous positive-definite function $V$ on $B(0, R)
   \subset \mathbb{R}^n$ is bounded below by a strictly positive constant on every sphere
   $\|x\| = r$ ($0 < r < R$) and every closed annulus $r_1 \le \|x\| \le r_2 < R$.
2. **Lyapunov's Stability Theorem (§16, Theorem I — `lyapunov_stability`,
   `lyapunov_stability_of_antitone`)**: If $V$ is continuous, $V(0) = 0$, positive definite on
   $B(0, R)$, and $\frac{d}{dt} V(x(t)) \le 0$ while $x(t) \in B(0, R)$, then for every
   $\varepsilon \in (0, R)$ there exists $\delta > 0$ such that any continuous trajectory
   starting in $\|x(0)\| < \delta$ satisfies $\|x(t)\| < \varepsilon$ for all $t \ge 0$.
   Proved without assuming a priori that trajectories remain in $B(0, R)$, via a first-exit
   argument on the compact interval $[0, t_1]$.
3. **Lyapunov's Asymptotic & Exponential Stability Theorems (§16, Theorem II —
   `lyapunov_exponential_stability`, `lyapunov_asymptotic_stability`)**:
   - Exponential stability from quadratic bounds $c_1 \|x\|^2 \le V(x) \le c_2 \|x\|^2$ and
     $\frac{d}{dt} V(x(t)) \le -\alpha V(x(t))$, yielding $\|x(t)\| \le \sqrt{c_2/c_1}\,
     \|x(0)\| e^{-(\alpha/2) t}$ and $x(t) \to 0$.
   - General asymptotic stability (Lyapunov's 1892 proof): if $V$ and $W$ are continuous and
     positive definite on $B(0, R)$ and $\frac{d}{dt} V(x(t)) \le -W(x(t))$ while $x(t) \in
     B(0, R)$, then every trajectory starting sufficiently close to $0$ remains in $B(0, R)$ and
     converges to $0$ as $t \to \infty$.
4. **Lyapunov's Instability Theorem (§16, Theorem III — `lyapunov_instability_exit`,
   `lyapunov_instability_exit_of_posDef`, `lyapunov_instability`)**: If $V(0) = 0$, $V, W$ are
   continuous on $\overline{B}(0, \varepsilon)$, $W(y) > 0$ whenever $\|y\| \le \varepsilon$ and
   $V(y) > 0$, and $\frac{d}{dt} V(x(t)) \ge W(x(t))$ while $\|x(t)\| \le \varepsilon$, then
   every continuous trajectory starting at $x(0)$ with $\|x(0)\| < \varepsilon$ and $V(x(0)) > 0$
   must reach $\|x(t)\| = \varepsilon$ in finite time $t > 0$.
5. **Lyapunov's Matrix Equation for Linear Systems (§20 — `lyapunov_quadratic_hasDerivAt`,
   `lyapunov_matrix_equation_complex_eigenvalue_re_neg`,
   `lyapunov_matrix_equation_real_eigenvalue_neg`, `lyapunov_matrix_equation_stability`)**:
   Along $\dot{x} = Ax$, $\frac{d}{dt}(x^T P x) = x^T (A^T P + P A) x$. If $P, Q \succ 0$
   satisfy $A^T P + P A = -Q$, then $V(x(t)) = x(t)^T P x(t)$ decays exponentially, every
   solution decays exponentially to $0$, and every real or complex eigenvalue $\mu$ of $A$
   satisfies $\operatorname{Re}(\mu) < 0$.
-/

@[expose] public section

open Real Set Filter Topology Metric Finset Matrix

namespace SovietLean.Lyapunov1892

/-! ### Section 1: Scalar calculus and first-exit helpers -/

section Helpers

/-- Mean value lower bound: if `g : ℝ → ℝ` has derivative `≥ μ` at every point of `[a, b]`
with `a ≤ b`, then `g a + μ * (b - a) ≤ g b`. -/
lemma linear_lower_bound_of_hasDerivAt_Icc {g : ℝ → ℝ} {a b μ : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, ∃ d, HasDerivAt g d t ∧ μ ≤ d) :
    g a + μ * (b - a) ≤ g b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · choose g' hg' hμ using fun t (ht : t ∈ Icc a b) => hd t ht
    let f' : ℝ → ℝ := fun t => if h : t ∈ Icc a b then g' t h else 0
    have hcont : ContinuousOn g (Icc a b) := fun t ht =>
      (hg' t ht).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Ioo a b, HasDerivAt g (f' t) t := fun t ht => by
      have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
      dsimp only [f']
      split_ifs
      exact hg' t ht'
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g f' hlt hcont hdiff
    have hc' : c ∈ Icc a b := Ioo_subset_Icc_self hc
    have hge : μ ≤ f' c := by
      dsimp only [f']
      split_ifs
      exact hμ c hc'
    rw [hslope] at hge
    have hsub : 0 < b - a := sub_pos.mpr hlt
    rw [le_div_iff₀ hsub] at hge
    linarith

/-- Non-decreasing criterion on `[a, b]`: if `g` has derivative `≥ 0` on `[a, b]`, then
`g a ≤ g b`. -/
lemma le_of_hasDerivAt_nonneg_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, ∃ d, HasDerivAt g d t ∧ 0 ≤ d) :
    g a ≤ g b := by
  have h := linear_lower_bound_of_hasDerivAt_Icc hab hd
  linarith

/-- Non-increasing criterion on `[a, b]`: if `g` has derivative `≤ 0` on `[a, b]`, then
`g b ≤ g a`. -/
lemma le_of_hasDerivAt_nonpos_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, ∃ d, HasDerivAt g d t ∧ d ≤ 0) :
    g b ≤ g a := by
  have h := le_of_hasDerivAt_nonneg_Icc (g := fun t => -g t) hab fun t ht => by
    obtain ⟨d, hgd, hdle⟩ := hd t ht
    exact ⟨-d, hgd.neg, neg_nonneg.mpr hdle⟩
  linarith

/-- Mean value upper bound: if `g` has derivative `≤ -μ` on `[a, b]`, then
`g b ≤ g a - μ * (b - a)`. -/
lemma linear_upper_bound_of_hasDerivAt_Icc {g : ℝ → ℝ} {a b μ : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, ∃ d, HasDerivAt g d t ∧ d ≤ -μ) :
    g b ≤ g a - μ * (b - a) := by
  have h := linear_lower_bound_of_hasDerivAt_Icc (g := fun t => -g t) (μ := μ) hab fun t ht => by
    obtain ⟨d, hgd, hdle⟩ := hd t ht
    exact ⟨-d, hgd.neg, by linarith⟩
  linarith

/-- **First-exit lemma for a continuous scalar function**: if `φ : ℝ → ℝ` is continuous on
`[0, t₁]` (`0 ≤ t₁`) with `φ 0 < ε` and `ε ≤ φ t₁`, then there exists a first hitting time
`t* ∈ (0, t₁]` such that `φ t* = ε` and `φ t < ε` for all `t ∈ [0, t*)`. -/
lemma exists_first_hit_above {φ : ℝ → ℝ} {t₁ ε : ℝ} (ht₁ : 0 ≤ t₁)
    (hcont : ContinuousOn φ (Icc 0 t₁)) (h0 : φ 0 < ε) (h1 : ε ≤ φ t₁) :
    ∃ tstar ∈ Ioc 0 t₁, φ tstar = ε ∧ ∀ t ∈ Ico 0 tstar, φ t < ε := by
  let K : Set ℝ := {t ∈ Icc 0 t₁ | ε ≤ φ t}
  have hK_sub : K ⊆ Icc 0 t₁ := fun _ ht => ht.1
  have hK_closed : IsClosed K := by
    have hpre : K = Icc 0 t₁ ∩ φ ⁻¹' Ici ε := rfl
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hK_compact : IsCompact K := isCompact_Icc.of_isClosed_subset hK_closed hK_sub
  have hK_nonempty : K.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, h1⟩
  obtain ⟨tstar, htstar_mem, htstar_min⟩ :=
    hK_compact.exists_isMinOn hK_nonempty continuous_id.continuousOn
  have htstar_pos : 0 < tstar := by
    rcases eq_or_lt_of_le htstar_mem.1.1 with hzero | hpos
    · exfalso; rw [← hzero] at htstar_mem; linarith [htstar_mem.2]
    · exact hpos
  have hlt_before : ∀ t ∈ Ico 0 tstar, φ t < ε := by
    intro t ht
    by_contra hge
    push Not at hge
    have htK : t ∈ K := ⟨⟨ht.1, le_trans ht.2.le htstar_mem.1.2⟩, hge⟩
    have hle : tstar ≤ t := htstar_min htK
    linarith [ht.2]
  have hφ_eq : φ tstar = ε := by
    refine le_antisymm ?_ htstar_mem.2
    by_contra hgt
    push Not at hgt
    have hcont_sub : ContinuousOn φ (Icc 0 tstar) :=
      hcont.mono (Icc_subset_Icc_right htstar_mem.1.2)
    have hmid : (φ 0 + ε) / 2 ∈ Icc (φ 0) (φ tstar) := by constructor <;> linarith
    have hε_mem : ε ∈ Icc (φ 0) (φ tstar) := ⟨h0.le, hgt.le⟩
    -- Use continuity of φ at tstar from the left to contradict φ t < ε on [0, tstar)
    have hnhds : ContinuousWithinAt φ (Icc 0 tstar) tstar :=
      hcont_sub tstar ⟨htstar_pos.le, le_rfl⟩
    have hopen : Ioi ε ∈ 𝓝 (φ tstar) := isOpen_Ioi.mem_nhds hgt
    have hev : φ ⁻¹' Ioi ε ∈ 𝓝[Icc 0 tstar] tstar := hnhds hopen
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let t' := max 0 (tstar - δ / 2)
    have ht'_lt : t' < tstar := by
      simp only [t', max_lt_iff]
      exact ⟨htstar_pos, by linarith⟩
    have ht'_ge : 0 ≤ t' := le_max_left _ _
    have ht'_dist : dist t' tstar < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
      have : tstar - δ / 2 ≤ t' := le_max_right _ _
      linarith
    have hgt' : ε < φ t' := hδ_prop ⟨ht'_dist, ht'_ge, ht'_lt.le⟩
    have hlt' : φ t' < ε := hlt_before t' ⟨ht'_ge, ht'_lt⟩
    linarith
  exact ⟨tstar, ⟨htstar_pos, htstar_mem.1.2⟩, hφ_eq, hlt_before⟩

/-- **First-exit lemma for a continuous trajectory in `EuclideanSpace ℝ (Fin n)`**:
if `x` is continuous on `[0, ∞)` with `‖x 0‖ < ε` and `ε ≤ ‖x t₁‖` for some `t₁ ≥ 0`, then
there exists `t* > 0` such that `‖x t*‖ = ε` and `‖x t‖ ≤ ε` for all `t ∈ [0, t*]`. -/
lemma exists_first_exit_sphere {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {t₁ ε : ℝ}
    (ht₁ : 0 ≤ t₁) (hcont : ContinuousOn x (Ici 0)) (h0 : ‖x 0‖ < ε) (h1 : ε ≤ ‖x t₁‖) :
    ∃ tstar > 0, ‖x tstar‖ = ε ∧ ∀ t ∈ Icc 0 tstar, ‖x t‖ ≤ ε := by
  have hφ : ContinuousOn (fun t => ‖x t‖) (Icc 0 t₁) :=
    (hcont.mono Icc_subset_Ici_self).norm
  obtain ⟨tstar, htstar_Ioc, hnorm_eq, hlt⟩ := exists_first_hit_above ht₁ hφ h0 h1
  refine ⟨tstar, htstar_Ioc.1, hnorm_eq, fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt_t
  · exact hnorm_eq.le
  · exact (hlt t ⟨ht.1, hlt_t⟩).le

end Helpers

/-! ### Section 2: Lyapunov functions and compactness of spheres & annuli -/

section LyapunovFunctions

/-- Positive definiteness of a scalar function `V` on the open ball `B(0, R)` in
`EuclideanSpace ℝ (Fin n)` (Lyapunov 1892, §16): `V(0) = 0` and `V(x) > 0` for all
`0 < ‖x‖ < R`. -/
def IsPosDefOn {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) : Prop :=
  V 0 = 0 ∧ ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖x‖ < R → 0 < V x

/-- A **Lyapunov function** on the open ball `B(0, R)` in `EuclideanSpace ℝ (Fin n)`:
continuous on `B(0, R)`, vanishing at `0`, and strictly positive on `B(0, R) \ {0}`. -/
def IsLyapunovFunction {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) : Prop :=
  ContinuousOn V (Metric.ball 0 R) ∧ IsPosDefOn V R

/-- A Lyapunov function is nonnegative everywhere on `B(0, R)`. -/
lemma IsLyapunovFunction.nonneg {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ} {R : ℝ}
    (hV : IsLyapunovFunction V R) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < R) :
    0 ≤ V x := by
  by_cases h0 : x = 0
  · rw [h0, hV.2.1]
  · exact (hV.2.2 x h0 hx).le

/-- **Minimum of a Lyapunov function on a sphere** (finite-dimensional compactness):
for `n ≥ 1` and `0 < r < R`, a Lyapunov function `V` on `B(0, R)` attains a strictly positive
minimum on the sphere `{x | ‖x‖ = r}`. -/
lemma exists_min_on_sphere {n : ℕ} [NeZero n] {V : EuclideanSpace ℝ (Fin n) → ℝ} {R r : ℝ}
    (hV : IsLyapunovFunction V R) (hr : 0 < r) (hrR : r < R) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ = r ∧ 0 < V x₀ ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = r → V x₀ ≤ V x := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x‖ = r}
  have hS_sub_closed : S ⊆ Metric.closedBall 0 r := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx.le
  have hS_sub_ball : S ⊆ Metric.ball 0 R := fun x hx => by
    rw [Metric.mem_ball, dist_zero_right]; exact hx.trans_lt hrR
  have hS_closed : IsClosed S := isClosed_eq continuous_norm continuous_const
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).of_isClosed_subset hS_closed
      hS_sub_closed
  have hS_nonempty : S.Nonempty := by
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    refine ⟨r • e, ?_⟩
    show ‖r • e‖ = r
    rw [norm_smul, Real.norm_of_nonneg hr.le, he, mul_one]
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    hS_compact.exists_isMinOn hS_nonempty (hV.1.mono hS_sub_ball)
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hnorm : ‖x₀‖ = r := hx₀_mem
    rw [h0, norm_zero] at hnorm
    linarith
  have hx₀_pos : 0 < V x₀ := hV.2.2 x₀ hx₀_ne (hx₀_mem.trans_lt hrR)
  exact ⟨x₀, hx₀_mem, hx₀_pos, fun x hx => hx₀_min hx⟩

/-- **Strict positive lower bound on a sphere** (for all `n : ℕ`):
for `0 < r < R`, any Lyapunov function `V` on `B(0, R)` admits `m > 0` such that
`m ≤ V x` for all `x` with `‖x‖ = r`. -/
lemma exists_pos_inf_on_sphere {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ} {R r : ℝ}
    (hV : IsLyapunovFunction V R) (hr : 0 < r) (hrR : r < R) :
    ∃ m > 0, ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = r → m ≤ V x := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, one_pos, fun x hx => ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, norm_zero] at hx
    linarith
  · have : NeZero n := ⟨hn⟩
    obtain ⟨x₀, _, hx₀_pos, hx₀_min⟩ := exists_min_on_sphere hV hr hrR
    exact ⟨V x₀, hx₀_pos, hx₀_min⟩

/-- **Strict positive lower bound on a closed annulus** (for all `n : ℕ`):
for `0 < r₁` and `r₂ < R`, any Lyapunov function `V` on `B(0, R)` admits `m > 0` such that
`m ≤ V x` for all `x` with `r₁ ≤ ‖x‖ ≤ r₂`. -/
lemma exists_pos_inf_on_annulus {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ} {R r₁ r₂ : ℝ}
    (hV : IsLyapunovFunction V R) (hr₁ : 0 < r₁) (hr₂R : r₂ < R) :
    ∃ m > 0, ∀ x : EuclideanSpace ℝ (Fin n), r₁ ≤ ‖x‖ → ‖x‖ ≤ r₂ → m ≤ V x := by
  let A : Set (EuclideanSpace ℝ (Fin n)) := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
  by_cases hA : A.Nonempty
  · have hA_sub_closed : A ⊆ Metric.closedBall 0 r₂ := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2
    have hA_sub_ball : A ⊆ Metric.ball 0 R := fun x hx => by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hx.2 hr₂R
    have hA_closed : IsClosed A :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hA_compact : IsCompact A :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂).of_isClosed_subset hA_closed
        hA_sub_closed
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      hA_compact.exists_isMinOn hA (hV.1.mono hA_sub_ball)
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have : r₁ ≤ (0 : ℝ) := by simpa [h0] using hx₀_mem.1
      linarith
    have hx₀_pos : 0 < V x₀ := hV.2.2 x₀ hx₀_ne (lt_of_le_of_lt hx₀_mem.2 hr₂R)
    exact ⟨V x₀, hx₀_pos, fun x hx1 hx2 => hx₀_min ⟨hx1, hx2⟩⟩
  · refine ⟨1, one_pos, fun x hx1 hx2 => ?_⟩
    exact False.elim (hA ⟨x, hx1, hx2⟩)

end LyapunovFunctions

/-! ### Section 3: Lyapunov's Direct Method — Stability Theorem (§16, Theorem I) -/

section Stability

/-- **Lyapunov's First Stability Theorem (§16, Theorem I)**:
If `V` is a Lyapunov function on `B(0, R)` (`0 < R`), then for every `ε ∈ (0, R)` there exists
`δ ∈ (0, ε]` such that every continuous trajectory `x : ℝ → EuclideanSpace ℝ (Fin n)` on
`[0, ∞)` with `‖x 0‖ < δ` and `(V ∘ x)'(t) ≤ 0` whenever `t ≥ 0` and `‖x t‖ < R` remains
inside `‖x t‖ < ε` for all `t ≥ 0`.

Note that `‖x t‖ < R` is NOT assumed globally a priori; it is established along the first-exit
segment `[0, t*]` via `exists_first_exit_sphere`. -/
theorem lyapunov_stability {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ} {R ε : ℝ}
    (hV : IsLyapunovFunction V R) (hε : 0 < ε) (hεR : ε < R) :
    ∃ δ > 0, δ ≤ ε ∧
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        ContinuousOn x (Ici 0) →
        ‖x 0‖ < δ →
        (∀ t ≥ 0, ‖x t‖ < R → ∃ d ≤ 0, HasDerivAt (V ∘ x) d t) →
        ∀ t ≥ 0, ‖x t‖ < ε := by
  obtain ⟨m, hm_pos, hm_sphere⟩ := exists_pos_inf_on_sphere hV hε hεR
  have hR : 0 < R := hε.trans hεR
  have hV_cont0 : ContinuousAt V 0 :=
    hV.1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  have hnhds : Metric.ball (V 0) m ∈ 𝓝 (V 0) := Metric.ball_mem_nhds (V 0) hm_pos
  obtain ⟨δ₀, hδ₀_pos, hδ₀_prop⟩ := Metric.mem_nhds_iff.mp (hV_cont0 hnhds)
  let δ := min δ₀ ε
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hε
  refine ⟨δ, hδ_pos, min_le_right _ _, ?_⟩
  intro x hcont hx0 hderiv t₁ ht₁
  by_contra hge
  push Not at hge
  have hx0_lt_ε : ‖x 0‖ < ε := lt_of_lt_of_le hx0 (min_le_right _ _)
  obtain ⟨tstar, htstar_pos, hnorm_tstar, hnorm_le⟩ :=
    exists_first_exit_sphere ht₁ hcont hx0_lt_ε hge
  have hV_dec : V (x tstar) ≤ V (x 0) :=
    le_of_hasDerivAt_nonpos_Icc htstar_pos.le fun t ht => by
      have htR : ‖x t‖ < R := lt_of_le_of_lt (hnorm_le t ht) hεR
      obtain ⟨d, hdle, hgd⟩ := hderiv t ht.1 htR
      exact ⟨d, hgd, hdle⟩
  have hV0_lt : V (x 0) < m := by
    have hx0_ball : x 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hx0 (min_le_left _ _)
    have hmem : V (x 0) ∈ Metric.ball (V 0) m := hδ₀_prop hx0_ball
    rw [Metric.mem_ball, hV.2.1, Real.dist_eq, sub_zero] at hmem
    exact lt_of_le_of_lt (le_abs_self _) hmem
  have hVtstar_ge : m ≤ V (x tstar) := hm_sphere (x tstar) hnorm_tstar
  linarith

/-- **Lyapunov's Stability Theorem (antitone formulation)**:
Same conclusion as `lyapunov_stability` when `V ∘ x` is directly nonincreasing on every compact
initial interval `[0, T]` along which `x` stays inside `B(0, R)` (requiring no differentiability
of `V ∘ x`). -/
theorem lyapunov_stability_of_antitone {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ} {R ε : ℝ}
    (hV : IsLyapunovFunction V R) (hε : 0 < ε) (hεR : ε < R) :
    ∃ δ > 0, δ ≤ ε ∧
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        ContinuousOn x (Ici 0) →
        ‖x 0‖ < δ →
        (∀ T : ℝ, 0 ≤ T → (∀ t ∈ Set.Icc 0 T, ‖x t‖ < R) → AntitoneOn (V ∘ x) (Set.Icc 0 T)) →
        ∀ t ≥ 0, ‖x t‖ < ε := by
  obtain ⟨m, hm_pos, hm_sphere⟩ := exists_pos_inf_on_sphere hV hε hεR
  have hR : 0 < R := hε.trans hεR
  have hV_cont0 : ContinuousAt V 0 :=
    hV.1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_prop⟩ :=
    Metric.mem_nhds_iff.mp (hV_cont0 (Metric.ball_mem_nhds (V 0) hm_pos))
  let δ := min δ₀ ε
  refine ⟨δ, lt_min hδ₀_pos hε, min_le_right _ _, ?_⟩
  intro x hcont hx0 hanti t₁ ht₁
  by_contra hge
  push Not at hge
  have hx0_lt_ε : ‖x 0‖ < ε := lt_of_lt_of_le hx0 (min_le_right _ _)
  obtain ⟨tstar, htstar_pos, hnorm_tstar, hnorm_le⟩ :=
    exists_first_exit_sphere ht₁ hcont hx0_lt_ε hge
  have hanti_tstar : AntitoneOn (V ∘ x) (Icc 0 tstar) :=
    hanti tstar htstar_pos.le fun t ht => lt_of_le_of_lt (hnorm_le t ht) hεR
  have hV_dec : V (x tstar) ≤ V (x 0) :=
    hanti_tstar ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩ htstar_pos.le
  have hV0_lt : V (x 0) < m := by
    have hx0_ball : x 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hx0 (min_le_left _ _)
    have hmem : V (x 0) ∈ Metric.ball (V 0) m := hδ₀_prop hx0_ball
    rw [Metric.mem_ball, hV.2.1, Real.dist_eq, sub_zero] at hmem
    exact lt_of_le_of_lt (le_abs_self _) hmem
  have hVtstar_ge : m ≤ V (x tstar) := hm_sphere (x tstar) hnorm_tstar
  linarith

end Stability

/-! ### Section 4: Lyapunov's Asymptotic and Exponential Stability Theorems (§16, Theorem II) -/

section AsymptoticStability

/-- **Scalar Grönwall exponential decay**: if `g'(t) ≤ -α * g(t)` for all `t ≥ 0`, then
`g(t) ≤ g(0) * exp(-α * t)` for all `t ≥ 0`. -/
theorem lyapunov_exp_decay_scalar {g : ℝ → ℝ} {α : ℝ}
    (hd : ∀ t ≥ 0, ∃ d, HasDerivAt g d t ∧ d ≤ -α * g t) :
    ∀ t ≥ 0, g t ≤ g 0 * Real.exp (-α * t) := by
  intro t ht
  let h : ℝ → ℝ := fun s => Real.exp (α * s) * g s
  have hdec : h t ≤ h 0 := le_of_hasDerivAt_nonpos_Icc ht fun s hs => by
    obtain ⟨d, hgd, hdle⟩ := hd s hs.1
    have hexp : HasDerivAt (fun u => Real.exp (α * u)) (Real.exp (α * s) * α) s := by
      have hlin : HasDerivAt (fun u => α * u) α s := by
        simpa using (hasDerivAt_id s).const_mul α
      simpa [mul_comm] using hlin.exp
    have hprod : HasDerivAt h (Real.exp (α * s) * α * g s + Real.exp (α * s) * d) s :=
      hexp.mul hgd
    refine ⟨Real.exp (α * s) * α * g s + Real.exp (α * s) * d, hprod, ?_⟩
    have hpos : 0 ≤ Real.exp (α * s) := (Real.exp_pos _).le
    have hfac : Real.exp (α * s) * α * g s + Real.exp (α * s) * d =
        Real.exp (α * s) * (α * g s + d) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos hpos (by linarith)
  have h0 : h 0 = g 0 := by simp [h]
  rw [h0] at hdec
  have hmul := mul_le_mul_of_nonneg_right hdec (Real.exp_pos (-α * t)).le
  have hcancel : Real.exp (α * t) * g t * Real.exp (-α * t) = g t := by
    calc Real.exp (α * t) * g t * Real.exp (-α * t)
        = (Real.exp (α * t) * Real.exp (-α * t)) * g t := by ring
      _ = Real.exp (α * t + -α * t) * g t := by rw [← Real.exp_add]
      _ = g t := by simp
  linarith

/-- **Lyapunov's Exponential Stability Theorem**:
If `c₁ ‖x t‖² ≤ V (x t)` for all `t ≥ 0`, `V (x 0) ≤ c₂ ‖x 0‖²`, and
`(V ∘ x)'(t) ≤ -α * V (x t)` for all `t ≥ 0` (with `c₁, c₂, α > 0`), then
`‖x t‖ ≤ √(c₂ / c₁) * ‖x 0‖ * exp(-(α / 2) * t)` for all `t ≥ 0`, and `x t → 0` as `t → ∞`. -/
theorem lyapunov_exponential_stability {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : 0 < α)
    (hlower : ∀ t ≥ 0, c₁ * ‖x t‖ ^ 2 ≤ V (x t))
    (hupper0 : V (x 0) ≤ c₂ * ‖x 0‖ ^ 2)
    (hderiv : ∀ t ≥ 0, ∃ d, HasDerivAt (V ∘ x) d t ∧ d ≤ -α * V (x t)) :
    (∀ t ≥ 0, ‖x t‖ ≤ Real.sqrt (c₂ / c₁) * ‖x 0‖ * Real.exp (-(α / 2) * t)) ∧
      Tendsto x atTop (nhds 0) := by
  have hV_decay : ∀ t ≥ 0, V (x t) ≤ V (x 0) * Real.exp (-α * t) :=
    lyapunov_exp_decay_scalar hderiv
  have hbound : ∀ t ≥ 0, ‖x t‖ ≤ Real.sqrt (c₂ / c₁) * ‖x 0‖ * Real.exp (-(α / 2) * t) := by
    intro t ht
    have hsq : ‖x t‖ ^ 2 ≤ (Real.sqrt (c₂ / c₁) * ‖x 0‖ * Real.exp (-(α / 2) * t)) ^ 2 := by
      have h1 : c₁ * ‖x t‖ ^ 2 ≤ c₂ * ‖x 0‖ ^ 2 * Real.exp (-α * t) := by
        calc c₁ * ‖x t‖ ^ 2 ≤ V (x t) := hlower t ht
          _ ≤ V (x 0) * Real.exp (-α * t) := hV_decay t ht
          _ ≤ c₂ * ‖x 0‖ ^ 2 * Real.exp (-α * t) :=
              mul_le_mul_of_nonneg_right hupper0 (Real.exp_pos _).le
      have h2 : ‖x t‖ ^ 2 ≤ (c₂ / c₁) * ‖x 0‖ ^ 2 * Real.exp (-α * t) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]
        linarith
      have hrhs : (Real.sqrt (c₂ / c₁) * ‖x 0‖ * Real.exp (-(α / 2) * t)) ^ 2 =
          (c₂ / c₁) * ‖x 0‖ ^ 2 * Real.exp (-α * t) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hc₂.le hc₁.le), ← Real.exp_nat_mul]
        congr 1
        congr 1
        ring
      linarith
    have hnonneg : 0 ≤ Real.sqrt (c₂ / c₁) * ‖x 0‖ * Real.exp (-(α / 2) * t) := by
      positivity
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnonneg] at hsqrt
    exact hsqrt
  refine ⟨hbound, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hexp_tend : Tendsto (fun t : ℝ => Real.sqrt (c₂ / c₁) * ‖x 0‖ * Real.exp (-(α / 2) * t))
      atTop (nhds 0) := by
    have hneg : Tendsto (fun t : ℝ => -(α / 2) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(α / 2) * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using h1.const_mul (Real.sqrt (c₂ / c₁) * ‖x 0‖)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hexp_tend
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hbound t ht

/-- **Lyapunov's Asymptotic Stability Theorem (§16, Theorem II)**:
If `V` and `W` are Lyapunov functions on `B(0, R)` (`0 < R`), then there exists `δ > 0` such
that every continuous trajectory `x : ℝ → EuclideanSpace ℝ (Fin n)` on `[0, ∞)` with
`‖x 0‖ < δ` and `(V ∘ x)'(t) ≤ -W (x t)` whenever `t ≥ 0` and `‖x t‖ < R` stays inside
`B(0, R)` for all `t ≥ 0` and converges to `0`: `‖x t‖ → 0` and `x t → 0` as `t → ∞`. -/
theorem lyapunov_asymptotic_stability {n : ℕ} {V W : EuclideanSpace ℝ (Fin n) → ℝ} {R : ℝ}
    (hR : 0 < R) (hV : IsLyapunovFunction V R) (hW : IsLyapunovFunction W R) :
    ∃ δ > 0,
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        ContinuousOn x (Ici 0) →
        ‖x 0‖ < δ →
        (∀ t ≥ 0, ‖x t‖ < R → ∃ d, HasDerivAt (V ∘ x) d t ∧ d ≤ -W (x t)) →
        (∀ t ≥ 0, ‖x t‖ < R) ∧
          Tendsto (fun t => ‖x t‖) atTop (nhds 0) ∧
          Tendsto x atTop (nhds 0) := by
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  obtain ⟨δ, hδ_pos, _, hstab⟩ := lyapunov_stability hV hr hrR
  refine ⟨δ, hδ_pos, ?_⟩
  intro x hcont hx0 hderiv
  -- Step 1: By Lyapunov's Stability Theorem, x(t) remains in B(0, r) ⊂ B(0, R) for all t ≥ 0.
  have hstay_r : ∀ t ≥ 0, ‖x t‖ < r := by
    refine hstab x hcont hx0 fun t ht htR => ?_
    obtain ⟨d, hgd, hdle⟩ := hderiv t ht htR
    have hWnn : 0 ≤ W (x t) := hW.nonneg htR
    exact ⟨d, by linarith, hgd⟩
  have hstay_R : ∀ t ≥ 0, ‖x t‖ < R := fun t ht => (hstay_r t ht).trans hrR
  -- Step 2: V ∘ x is nonincreasing and nonnegative on [0, ∞).
  have hV_anti : ∀ s t, 0 ≤ s → s ≤ t → V (x t) ≤ V (x s) := by
    intro s t hs hst
    exact le_of_hasDerivAt_nonpos_Icc (g := V ∘ x) hst fun u hu => by
      have hu0 : 0 ≤ u := le_trans hs hu.1
      obtain ⟨d, hgd, hdle⟩ := hderiv u hu0 (hstay_R u hu0)
      have hWnn : 0 ≤ W (x u) := hW.nonneg (hstay_R u hu0)
      exact ⟨d, hgd, by linarith⟩
  have hV_nonneg : ∀ t ≥ 0, 0 ≤ V (x t) := fun t ht => hV.nonneg (hstay_R t ht)
  -- Step 3: Show V(x(t)) → 0 as t → ∞ (Lyapunov's 1892 annulus contradiction).
  have hV_tendsto : Tendsto (V ∘ x) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    -- First show ∃ T ≥ 0, V (x T) < η.
    have hex_small : ∃ T ≥ 0, V (x T) < η := by
      by_contra h_all
      push Not at h_all
      -- Since V is continuous at 0 with V 0 = 0, pick ρ > 0 with ‖y‖ < ρ → V y < η.
      have hV_cont0 : ContinuousAt V 0 :=
        hV.1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
      obtain ⟨ρ, hρ_pos, hρ_prop⟩ :=
        Metric.mem_nhds_iff.mp (hV_cont0 (Metric.ball_mem_nhds (V 0) hη))
      -- Every x(t) lies in the compact annulus {y | ρ ≤ ‖y‖ ∧ ‖y‖ ≤ r}.
      have h_ge_ρ : ∀ t ≥ 0, ρ ≤ ‖x t‖ := by
        intro t ht
        by_contra hlt
        push Not at hlt
        have hmem : V (x t) ∈ Metric.ball (V 0) η := by
          apply hρ_prop
          rw [Metric.mem_ball, dist_zero_right]
          exact hlt
        rw [Metric.mem_ball, hV.2.1, Real.dist_eq, sub_zero] at hmem
        have hVt_lt : V (x t) < η := lt_of_le_of_lt (le_abs_self _) hmem
        linarith [h_all t ht]
      obtain ⟨μ, hμ_pos, hμ_ann⟩ := exists_pos_inf_on_annulus hW hρ_pos hrR
      -- Therefore (V ∘ x)'(t) ≤ -μ for all t ≥ 0, forcing V(x(T)) < 0 for large T.
      let T : ℝ := (V (x 0) + 1) / μ
      have hT_pos : 0 < T := div_pos (by linarith [hV_nonneg 0 le_rfl]) hμ_pos
      have hVT_le : V (x T) ≤ V (x 0) - μ * (T - 0) :=
        linear_upper_bound_of_hasDerivAt_Icc (g := V ∘ x) (μ := μ) hT_pos.le fun u hu => by
          obtain ⟨d, hgd, hdle⟩ := hderiv u hu.1 (hstay_R u hu.1)
          have hWu : μ ≤ W (x u) := hμ_ann (x u) (h_ge_ρ u hu.1) (hstay_r u hu.1).le
          exact ⟨d, hgd, by linarith⟩
      have hμT : μ * (T - 0) = V (x 0) + 1 := by
        simp only [T, sub_zero]
        exact mul_div_cancel₀ _ hμ_pos.ne'
      linarith [hV_nonneg T hT_pos.le]
    obtain ⟨T, hT0, hVT_lt⟩ := hex_small
    refine ⟨T, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := le_trans hT0 ht
    rw [Real.dist_eq, sub_zero, Function.comp_apply, abs_of_nonneg (hV_nonneg t ht0)]
    exact lt_of_le_of_lt (hV_anti T t hT0 ht) hVT_lt
  -- Step 4: Deduce ‖x t‖ → 0 from V(x(t)) → 0 using annulus positivity of V.
  have hnorm_tendsto : Tendsto (fun t => ‖x t‖) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_cases hεr : r ≤ ε
    · refine ⟨0, fun t ht => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact lt_of_lt_of_le (hstay_r t ht) hεr
    · push Not at hεr
      obtain ⟨m, hm_pos, hm_ann⟩ := exists_pos_inf_on_annulus hV hε hrR
      obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hV_tendsto) m hm_pos
      refine ⟨max T 0, fun t ht => ?_⟩
      have htT : T ≤ t := le_trans (le_max_left _ _) ht
      have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
      have hVt_lt : V (x t) < m := by
        have hdist := hT t htT
        rw [Real.dist_eq, sub_zero, Function.comp_apply] at hdist
        exact lt_of_le_of_lt (le_abs_self _) hdist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      by_contra hge
      push Not at hge
      have hVt_ge : m ≤ V (x t) := hm_ann (x t) hge (hstay_r t ht0).le
      linarith
  exact ⟨hstay_R, hnorm_tendsto, tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto⟩

end AsymptoticStability

/-! ### Section 5: Lyapunov's Instability Theorem (§16, Theorem III) -/

section Instability

/-- **Lyapunov's Instability Exit Theorem (§16, Theorem III)**:
Let `V, W : EuclideanSpace ℝ (Fin n) → ℝ` be continuous on the closed ball `‖y‖ ≤ ε` (`ε > 0`)
with `V 0 = 0`, and suppose `W y > 0` whenever `‖y‖ ≤ ε` and `V y > 0`. If `x` is a continuous
trajectory on `[0, ∞)` with `‖x 0‖ < ε`, `V (x 0) > 0`, and `(V ∘ x)'(t) ≥ W (x t)` whenever
`t ≥ 0` and `‖x t‖ ≤ ε`, then `x` MUST exit `B(0, ε)` in finite time: `∃ t > 0, ‖x t‖ = ε`. -/
theorem lyapunov_instability_exit {n : ℕ} {V W : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hVcont : ContinuousOn V (Metric.closedBall 0 ε))
    (hWcont : ContinuousOn W (Metric.closedBall 0 ε))
    (hWpos : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ ε → 0 < V y → 0 < W y)
    (hcont : ContinuousOn x (Ici 0))
    (hx0_norm : ‖x 0‖ < ε)
    (hx0_Vpos : 0 < V (x 0))
    (hderiv : ∀ t ≥ 0, ‖x t‖ ≤ ε → ∃ d, HasDerivAt (V ∘ x) d t ∧ W (x t) ≤ d) :
    ∃ t > 0, ‖x t‖ = ε := by
  -- First show ∃ t₁ ≥ 0, ε ≤ ‖x t₁‖.
  have hexit : ∃ t₁ ≥ 0, ε ≤ ‖x t₁‖ := by
    by_contra hstay
    push Not at hstay
    have hstay_le : ∀ t ≥ 0, ‖x t‖ ≤ ε := fun t ht => (hstay t ht).le
    have hVx_cont : ContinuousOn (V ∘ x) (Ici 0) :=
      hVcont.comp hcont fun t ht => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hstay_le t ht
    -- Claim 1: V(x(t)) ≥ V(x(0)) > 0 for all t ≥ 0.
    have hV_ge : ∀ t ≥ 0, V (x 0) ≤ V (x t) := by
      intro t₁ ht₁
      by_contra hlt
      push Not at hlt
      -- Pick a threshold a ∈ (0, V(x(0))) with V(x(t₁)) < a, and apply first-hit to -V ∘ x.
      set a := (V (x 0) + max (V (x t₁)) 0) / 2 with ha
      have ha_pos : 0 < a := by
        have hmax : 0 ≤ max (V (x t₁)) 0 := le_max_right _ _
        linarith
      have ha_lt : a < V (x 0) := by
        have hmax : max (V (x t₁)) 0 < V (x 0) := max_lt hlt hx0_Vpos
        linarith
      have hVt1_lt_a : V (x t₁) < a := by
        have hle : V (x t₁) ≤ max (V (x t₁)) 0 := le_max_left _ _
        have hmax : max (V (x t₁)) 0 < V (x 0) := max_lt hlt hx0_Vpos
        linarith
      have hφ_cont : ContinuousOn (fun t => -V (x t)) (Icc 0 t₁) :=
        (hVx_cont.mono Icc_subset_Ici_self).neg
      obtain ⟨tstar, htstar_Ioc, hhit, hbefore⟩ :=
        exists_first_hit_above ht₁ hφ_cont (show -V (x 0) < -a by linarith)
          (show -a ≤ -V (x t₁) by linarith)
      have hpos_on : ∀ t ∈ Icc 0 tstar, 0 < V (x t) := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt_t
        · linarith
        · have := hbefore t ⟨ht.1, hlt_t⟩
          linarith
      have hinc : V (x 0) ≤ V (x tstar) :=
        le_of_hasDerivAt_nonneg_Icc htstar_Ioc.1.le fun t ht => by
          obtain ⟨d, hgd, hdge⟩ := hderiv t ht.1 (hstay_le t ht.1)
          have hWt : 0 < W (x t) := hWpos (x t) (hstay_le t ht.1) (hpos_on t ht)
          exact ⟨d, hgd, by linarith⟩
      linarith
    -- Claim 2: The compact set K = {y | ‖y‖ ≤ ε ∧ V(x(0)) ≤ V(y)} contains the whole orbit,
    -- so V is bounded above on K and W has a positive minimum μ > 0 on K.
    let K : Set (EuclideanSpace ℝ (Fin n)) := {y | ‖y‖ ≤ ε ∧ V (x 0) ≤ V y}
    have hK_sub : K ⊆ Metric.closedBall 0 ε := fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hy.1
    have hK_closed : IsClosed K := by
      have heq : K = Metric.closedBall 0 ε ∩ V ⁻¹' Ici (V (x 0)) := by
        ext y; simp [K, Metric.mem_closedBall, dist_zero_right]
      rw [heq]
      exact hVcont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Ici
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ε).of_isClosed_subset hK_closed hK_sub
    have hK_nonempty : K.Nonempty := ⟨x 0, hx0_norm.le, le_rfl⟩
    obtain ⟨y_max, hy_max_mem, hy_max⟩ :=
      hK_compact.exists_isMaxOn hK_nonempty (hVcont.mono hK_sub)
    obtain ⟨y_min, hy_min_mem, hy_min⟩ :=
      hK_compact.exists_isMinOn hK_nonempty (hWcont.mono hK_sub)
    have hμ_pos : 0 < W y_min :=
      hWpos y_min hy_min_mem.1 (lt_of_lt_of_le hx0_Vpos hy_min_mem.2)
    -- Claim 3: V(x(T)) ≥ V(x(0)) + W(y_min) * T exceeds V(y_max) for large T, contradiction.
    let T : ℝ := max 0 ((V y_max - V (x 0) + 1) / W y_min)
    have hT_nonneg : 0 ≤ T := le_max_left _ _
    have hVT_ge : V (x 0) + W y_min * (T - 0) ≤ V (x T) :=
      linear_lower_bound_of_hasDerivAt_Icc hT_nonneg fun t ht => by
        obtain ⟨d, hgd, hdge⟩ := hderiv t ht.1 (hstay_le t ht.1)
        have hxt_K : x t ∈ K := ⟨hstay_le t ht.1, hV_ge t ht.1⟩
        exact ⟨d, hgd, le_trans (hy_min hxt_K) hdge⟩
    have hVT_le : V (x T) ≤ V y_max := hy_max ⟨hstay_le T hT_nonneg, hV_ge T hT_nonneg⟩
    have hT_ge : (V y_max - V (x 0) + 1) / W y_min ≤ T := le_max_right _ _
    have hmul : V y_max - V (x 0) + 1 ≤ W y_min * T := by
      have := mul_le_mul_of_nonneg_left hT_ge hμ_pos.le
      rwa [mul_div_cancel₀ _ hμ_pos.ne'] at this
    linarith
  obtain ⟨t₁, ht₁, hnorm_t₁⟩ := hexit
  obtain ⟨tstar, htstar_pos, hnorm_tstar, _⟩ :=
    exists_first_exit_sphere ht₁ hcont hx0_norm hnorm_t₁
  exact ⟨tstar, htstar_pos, hnorm_tstar⟩

/-- Corollary of `lyapunov_instability_exit` when `W` is positive definite (`IsLyapunovFunction W R`)
and `V 0 = 0` is continuous on `B(0, R)`. -/
theorem lyapunov_instability_exit_of_posDef {n : ℕ} {V W : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {R ε : ℝ}
    (hεR : ε < R)
    (hVcont : ContinuousOn V (Metric.ball 0 R))
    (hV0 : V 0 = 0)
    (hW : IsLyapunovFunction W R)
    (hcont : ContinuousOn x (Ici 0))
    (hx0_norm : ‖x 0‖ < ε)
    (hx0_Vpos : 0 < V (x 0))
    (hderiv : ∀ t ≥ 0, ‖x t‖ ≤ ε → ∃ d, HasDerivAt (V ∘ x) d t ∧ W (x t) ≤ d) :
    ∃ t > 0, ‖x t‖ = ε := by
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hεR
  refine lyapunov_instability_exit (hVcont.mono hsub) (hW.1.mono hsub) ?_
    hcont hx0_norm hx0_Vpos hderiv
  intro y hy hyV
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, hV0] at hyV; exact lt_irrefl 0 hyV
  exact hW.2.2 y hy_ne (lt_of_le_of_lt hy hεR)

/-- **Lyapunov's Instability Theorem (§16, Theorem III)**:
If `V` vanishes at `0`, takes strictly positive values arbitrarily close to `0`, and `W > 0`
wherever `‖y‖ ≤ ε` and `V y > 0`, then for every `δ > 0` there is an initial state `x₀` with
`‖x₀‖ < δ` such that EVERY continuous trajectory starting at `x₀` with `(V ∘ x)'(t) ≥ W (x t)`
inside `‖x‖ ≤ ε` hits the boundary sphere `‖x t‖ = ε` at some finite time `t > 0`. -/
theorem lyapunov_instability {n : ℕ} {V W : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hVcont : ContinuousOn V (Metric.closedBall 0 ε))
    (hWcont : ContinuousOn W (Metric.closedBall 0 ε))
    (hWpos : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ ε → 0 < V y → 0 < W y)
    (hV_pos_near : ∀ δ > 0, ∃ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ ∧ 0 < V x₀) :
    ∀ δ > 0, ∃ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ ∧
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        ContinuousOn x (Ici 0) →
        x 0 = x₀ →
        (∀ t ≥ 0, ‖x t‖ ≤ ε → ∃ d, HasDerivAt (V ∘ x) d t ∧ W (x t) ≤ d) →
        ∃ t > 0, ‖x t‖ = ε := by
  intro δ hδ
  obtain ⟨x₀, hx₀_lt, hx₀_Vpos⟩ := hV_pos_near (min δ ε) (lt_min hδ hε)
  refine ⟨x₀, lt_of_lt_of_le hx₀_lt (min_le_left _ _), ?_⟩
  intro x hcont hx0_eq hderiv
  refine lyapunov_instability_exit hVcont hWcont hWpos hcont ?_ ?_ hderiv
  · rw [hx0_eq]; exact lt_of_lt_of_le hx₀_lt (min_le_right _ _)
  · rw [hx0_eq]; exact hx₀_Vpos

end Instability

/-! ### Section 6: Lyapunov's Matrix Equation for Linear Systems (§20) -/

section LinearSystems

/-- Helper: Euclidean squared norm of `WithLp.toLp 2 x` equals the dot product `x ⬝ᵥ x`. -/
lemma norm_sq_toLp_eq_dotProduct {n : ℕ} (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [dotProduct, sq]

/-- **Rayleigh quotient bounds for a symmetric positive-definite real matrix**:
if `M : Matrix (Fin n) (Fin n) ℝ` satisfies `M.PosDef`, then there exist constants
`0 < c_min` and `0 < c_max` such that
`c_min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) ≤ c_max * (x ⬝ᵥ x)` for all `x : Fin n → ℝ`. -/
lemma posDef_quadratic_bounds {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ c_min c_max : ℝ, 0 < c_min ∧ 0 < c_max ∧
      ∀ x : Fin n → ℝ,
        c_min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) ∧ x ⬝ᵥ (M *ᵥ x) ≤ c_max * (x ⬝ᵥ x) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, 1, one_pos, one_pos, fun x => ?_⟩
    simp [dotProduct]
  · have : NeZero n := ⟨hn⟩
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun u => u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)
    have hq_cont : Continuous q := by
      have hcoord : ∀ i : Fin n, Continuous (fun u : EuclideanSpace ℝ (Fin n) => u.ofLp i) :=
        fun i => (EuclideanSpace.proj i).continuous
      simp only [q, dotProduct, mulVec]
      exact continuous_finsetSum _ fun i _ =>
        (hcoord i).mul (continuous_finsetSum _ fun j _ => continuous_const.mul (hcoord j))
    let S : Set (EuclideanSpace ℝ (Fin n)) := {u | ‖u‖ = 1}
    have hS_sub : S ⊆ Metric.closedBall 0 1 := fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hu.le
    have hS_closed : IsClosed S := isClosed_eq continuous_norm continuous_const
    have hS_compact : IsCompact S :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).of_isClosed_subset hS_closed hS_sub
    have hS_nonempty : S.Nonempty := by
      refine ⟨EuclideanSpace.single (0 : Fin n) (1 : ℝ), ?_⟩
      show ‖EuclideanSpace.single (0 : Fin n) (1 : ℝ)‖ = 1
      simp
    obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
      hS_compact.exists_isMinOn hS_nonempty hq_cont.continuousOn
    obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
      hS_compact.exists_isMaxOn hS_nonempty hq_cont.continuousOn
    have hu_min_ne : u_min.ofLp ≠ 0 := by
      intro h0
      have hnorm0 : ‖u_min‖ = 0 := by
        rw [EuclideanSpace.norm_eq]; simp [h0]
      have : (0 : ℝ) = 1 := by linarith [hu_min_mem.symm]
      norm_num at this
    have hc_min_pos : 0 < q u_min := by
      simpa [q] using hM.dotProduct_mulVec_pos hu_min_ne
    have hc_max_pos : 0 < q u_max := lt_of_lt_of_le hc_min_pos (hu_max hu_min_mem)
    refine ⟨q u_min, q u_max, hc_min_pos, hc_max_pos, fun x => ?_⟩
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    by_cases hx : x = 0
    · subst hx; simp [dotProduct]
    · have hu_norm_pos : 0 < ‖u‖ := by
        have hu_ne : u ≠ 0 := fun h => hx (congrArg WithLp.ofLp h)
        exact norm_pos_iff.mpr hu_ne
      let v : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
      have hv_mem : v ∈ S := by
        show ‖‖u‖⁻¹ • u‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_norm_pos.le),
          inv_mul_cancel₀ hu_norm_pos.ne']
      have hscale : q v = (‖u‖ ^ 2)⁻¹ * (x ⬝ᵥ (M *ᵥ x)) := by
        have hv_ofLp : v.ofLp = ‖u‖⁻¹ • x := rfl
        simp only [q, hv_ofLp, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      have hmin_v : q u_min ≤ q v := hu_min hv_mem
      have hmax_v : q v ≤ q u_max := hu_max hv_mem
      rw [hscale] at hmin_v hmax_v
      have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_norm_pos
      have hdot : ‖u‖ ^ 2 = x ⬝ᵥ x := norm_sq_toLp_eq_dotProduct x
      rw [← hdot]
      constructor
      · have := mul_le_mul_of_nonneg_left hmin_v hsq_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul, mul_comm (‖u‖ ^ 2)] at this
      · have := mul_le_mul_of_nonneg_left hmax_v hsq_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul, mul_comm (‖u‖ ^ 2)] at this

/-- **Exact orbital derivative of a quadratic form along `x' = A *ᵥ x` (§20)**:
for any real matrices `A, P : Matrix (Fin n) (Fin n) ℝ`, if `HasDerivAt x (A *ᵥ x t) t`, then
`HasDerivAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) (x t ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x t)) t`. -/
theorem lyapunov_quadratic_hasDerivAt {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ)
    {x : ℝ → Fin n → ℝ} {t : ℝ} (hx : HasDerivAt x (A *ᵥ x t) t) :
    HasDerivAt (fun s => x s ⬝ᵥ (P *ᵥ x s))
      (x t ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x t)) t := by
  have hcoord : ∀ i : Fin n, HasDerivAt (fun s => x s i) ((A *ᵥ x t) i) t :=
    fun i => (hasDerivAt_pi.mp hx) i
  have hsum : HasDerivAt (fun s => ∑ i : Fin n, ∑ j : Fin n, x s i * (P i j * x s j))
      (∑ i : Fin n, ∑ j : Fin n,
        ((A *ᵥ x t) i * (P i j * x t j) + x t i * (P i j * (A *ᵥ x t) j))) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have h2 : HasDerivAt (fun s => P i j * x s j) (P i j * (A *ᵥ x t) j) t :=
      (hcoord j).const_mul (P i j)
    exact (hcoord i).mul h2
  have hfun_eq : (fun s => x s ⬝ᵥ (P *ᵥ x s)) =
      (fun s => ∑ i : Fin n, ∑ j : Fin n, x s i * (P i j * x s j)) := by
    ext s
    simp only [dotProduct, mulVec, Finset.mul_sum]
  have hval_eq : (∑ i : Fin n, ∑ j : Fin n,
      ((A *ᵥ x t) i * (P i j * x t j) + x t i * (P i j * (A *ᵥ x t) j))) =
      x t ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x t) := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, (A *ᵥ x t) i * (P i j * x t j)) =
        (A *ᵥ x t) ⬝ᵥ (P *ᵥ x t) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
    have h2 : (∑ i : Fin n, ∑ j : Fin n, x t i * (P i j * (A *ᵥ x t) j)) =
        x t ⬝ᵥ (P *ᵥ (A *ᵥ x t)) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
    have h1' : (A *ᵥ x t) ⬝ᵥ (P *ᵥ x t) = x t ⬝ᵥ ((Aᵀ * P) *ᵥ x t) := by
      calc (A *ᵥ x t) ⬝ᵥ (P *ᵥ x t)
          = (x t ᵥ* Aᵀ) ⬝ᵥ (P *ᵥ x t) := by rw [vecMul_transpose]
        _ = x t ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x t)) := by rw [← dotProduct_mulVec]
        _ = x t ⬝ᵥ ((Aᵀ * P) *ᵥ x t) := by rw [mulVec_mulVec]
    have h2' : x t ⬝ᵥ (P *ᵥ (A *ᵥ x t)) = x t ⬝ᵥ ((P * A) *ᵥ x t) := by
      rw [mulVec_mulVec]
    calc ∑ i : Fin n, ∑ j : Fin n,
          ((A *ᵥ x t) i * (P i j * x t j) + x t i * (P i j * (A *ᵥ x t) j))
        = (∑ i : Fin n, ∑ j : Fin n, (A *ᵥ x t) i * (P i j * x t j)) +
          (∑ i : Fin n, ∑ j : Fin n, x t i * (P i j * (A *ᵥ x t) j)) := by
            simp only [Finset.sum_add_distrib]
      _ = x t ⬝ᵥ ((Aᵀ * P) *ᵥ x t) + x t ⬝ᵥ ((P * A) *ᵥ x t) := by rw [h1, h2, h1', h2']
      _ = x t ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x t) := by rw [add_mulVec, dotProduct_add]
  rw [hfun_eq, ← hval_eq]
  exact hsum

/-- Helper: For a real symmetric matrix `M` (`Mᵀ = M`) and a complex vector `v : Fin n → ℂ`,
the Hermitian quadratic form `star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)` is purely real and equals
`u ⬝ᵥ (M *ᵥ u) + w ⬝ᵥ (M *ᵥ w)` where `u = Re(v)` and `w = Im(v)`. -/
lemma complex_hermitian_quad_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M)
    (v : Fin n → ℂ) :
    star v ⬝ᵥ ((M.map Complex.ofReal) *ᵥ v) =
      (((fun i => (v i).re) ⬝ᵥ (M *ᵥ fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ (M *ᵥ fun i => (v i).im) : ℝ) : ℂ) := by
  have hexpand : star v ⬝ᵥ ((M.map Complex.ofReal) *ᵥ v) =
      ∑ i : Fin n, ∑ j : Fin n, (star (v i)) * ((M i j : ℂ) * v j) := by
    simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum]
  rw [hexpand]
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, neg_mul, sub_neg_eq_add,
      dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib]
  · simp only [Complex.im_sum, Complex.star_def, Complex.mul_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, neg_mul]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, (v i).re * (M i j * (v j).im)) =
        (∑ i : Fin n, ∑ j : Fin n, (v i).im * (M i j * (v j).re)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      have hij : M j i = M i j := congrFun (congrFun hM i) j
      rw [hij]; ring
    have hsplit : (∑ i : Fin n, ∑ j : Fin n,
        ((v i).re * (M i j * (v j).im) + -((v i).im * (M i j * (v j).re)))) =
        (∑ i : Fin n, ∑ j : Fin n, (v i).re * (M i j * (v j).im)) -
        (∑ i : Fin n, ∑ j : Fin n, (v i).im * (M i j * (v j).re)) := by
      simp only [← sub_eq_add_neg, Finset.sum_sub_distrib]
    rw [hsplit, hswap, sub_self]

/-- Helper: For a real positive-definite matrix `M` and nonzero complex vector `v : Fin n → ℂ`,
`u ⬝ᵥ (M *ᵥ u) + w ⬝ᵥ (M *ᵥ w) > 0` where `u = Re(v)` and `w = Im(v)`. -/
lemma complex_posDef_re_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {v : Fin n → ℂ} (hv : v ≠ 0) :
    0 < (fun i => (v i).re) ⬝ᵥ (M *ᵥ fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ (M *ᵥ fun i => (v i).im) := by
  let u : Fin n → ℝ := fun i => (v i).re
  let w : Fin n → ℝ := fun i => (v i).im
  have hu_nn : 0 ≤ u ⬝ᵥ (M *ᵥ u) := by
    by_cases hu : u = 0
    · simp [hu]
    · exact (hM.dotProduct_mulVec_pos hu).le
  have hw_nn : 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hM.dotProduct_mulVec_pos hw).le
  have hne : u ≠ 0 ∨ w ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    · exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)
  change 0 < u ⬝ᵥ (M *ᵥ u) + w ⬝ᵥ (M *ᵥ w)
  rcases hne with hu | hw
  · have hu_pos : 0 < u ⬝ᵥ (M *ᵥ u) := by simpa using hM.dotProduct_mulVec_pos hu
    linarith
  · have hw_pos : 0 < w ⬝ᵥ (M *ᵥ w) := by simpa using hM.dotProduct_mulVec_pos hw
    linarith

/-- **Hurwitz stability of Lyapunov's matrix equation (complex eigenvalues, §20)**:
if `P, Q : Matrix (Fin n) (Fin n) ℝ` are positive definite and satisfy `Aᵀ * P + P * A = -Q`,
then every complex eigenvalue `μ : ℂ` of `A` has strictly negative real part (`μ.re < 0`). -/
theorem lyapunov_matrix_equation_complex_eigenvalue_re_neg {n : ℕ}
    {A P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : Aᵀ * P + P * A = -Q) {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (heig : (A.map Complex.ofReal) *ᵥ v = μ • v) :
    μ.re < 0 := by
  let Ac : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  let Pc : Matrix (Fin n) (Fin n) ℂ := P.map Complex.ofReal
  let Qc : Matrix (Fin n) (Fin n) ℂ := Q.map Complex.ofReal
  have hmap_lyap : Acᴴ * Pc + Pc * Ac = -Qc := by
    ext i j
    have hij := congrFun (congrFun hlyap i) j
    simp only [Ac, Pc, Qc, Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply,
      Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply,
      Complex.star_def, Complex.conj_ofReal] at hij ⊢
    exact_mod_cast hij
  have hterm1 : star v ⬝ᵥ ((Pc * Ac) *ᵥ v) = μ * (star v ⬝ᵥ (Pc *ᵥ v)) := by
    rw [← mulVec_mulVec, heig, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hterm2 : star v ⬝ᵥ ((Acᴴ * Pc) *ᵥ v) = star μ * (star v ⬝ᵥ (Pc *ᵥ v)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec]
    have hvec : star v ᵥ* Acᴴ = star (Ac *ᵥ v) := by
      ext j
      simp [vecMul, mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hvec, heig, star_smul, smul_dotProduct, smul_eq_mul]
  have hlhs : star v ⬝ᵥ ((Acᴴ * Pc + Pc * Ac) *ᵥ v) =
      (star μ + μ) * (star v ⬝ᵥ (Pc *ᵥ v)) := by
    rw [add_mulVec, dotProduct_add, hterm1, hterm2, add_mul]
  have hrhs : star v ⬝ᵥ ((Acᴴ * Pc + Pc * Ac) *ᵥ v) = -(star v ⬝ᵥ (Qc *ᵥ v)) := by
    rw [hmap_lyap, neg_mulVec, dotProduct_neg]
  have hP_symm : Pᵀ = P := by
    have hH := hP.isHermitian
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH i) j
  have hQ_symm : Qᵀ = Q := by
    have hH := hQ.isHermitian
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH i) j
  let pVal : ℝ := (fun i => (v i).re) ⬝ᵥ (P *ᵥ fun i => (v i).re) +
      (fun i => (v i).im) ⬝ᵥ (P *ᵥ fun i => (v i).im)
  let qVal : ℝ := (fun i => (v i).re) ⬝ᵥ (Q *ᵥ fun i => (v i).re) +
      (fun i => (v i).im) ⬝ᵥ (Q *ᵥ fun i => (v i).im)
  have hPc_eq : star v ⬝ᵥ (Pc *ᵥ v) = (pVal : ℂ) := complex_hermitian_quad_eq hP_symm v
  have hQc_eq : star v ⬝ᵥ (Qc *ᵥ v) = (qVal : ℂ) := complex_hermitian_quad_eq hQ_symm v
  have hcomb : (star μ + μ) * (pVal : ℂ) = -(qVal : ℂ) := by
    rw [← hPc_eq, ← hQc_eq, ← hlhs, hrhs]
  have hre := congrArg Complex.re hcomb
  simp only [Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re] at hre
  have hp_pos : 0 < pVal := complex_posDef_re_pos hP hv
  have hq_pos : 0 < qVal := complex_posDef_re_pos hQ hv
  nlinarith

/-- **Real eigenvalues of Lyapunov's matrix equation are strictly negative (§20)**:
if `P, Q` are positive definite and `Aᵀ * P + P * A = -Q`, then every real eigenvalue `μ : ℝ`
of `A` satisfies `μ < 0`. -/
theorem lyapunov_matrix_equation_real_eigenvalue_neg {n : ℕ}
    {A P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : Aᵀ * P + P * A = -Q) {μ : ℝ} {v : Fin n → ℝ} (hv : v ≠ 0)
    (heig : A *ᵥ v = μ • v) :
    μ < 0 := by
  let vc : Fin n → ℂ := fun i => (v i : ℂ)
  have hvc : vc ≠ 0 := by
    intro h0; apply hv; ext i
    exact Complex.ofReal_eq_zero.mp (congrFun h0 i)
  have heig_c : (A.map Complex.ofReal) *ᵥ vc = (μ : ℂ) • vc := by
    ext i
    have hi := congrFun heig i
    simp only [vc, mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact_mod_cast hi
  have hre := lyapunov_matrix_equation_complex_eigenvalue_re_neg hP hQ hlyap hvc heig_c
  simpa using hre

/-- **Lyapunov's Algebraic Stability Criterion for Linear Systems (§20)**:
If `P, Q : Matrix (Fin n) (Fin n) ℝ` are symmetric positive definite (`P.PosDef`, `Q.PosDef`)
and satisfy **Lyapunov's matrix equation** `Aᵀ * P + P * A = -Q`, then:
1. There exist explicit exponential decay constants `lam > 0` and `C > 0` (from Rayleigh
   quotient bounds on the unit sphere) such that for EVERY solution `x : ℝ → Fin n → ℝ` of
   the linear ODE `x'(t) = A *ᵥ x(t)` on `[0, ∞)`:
   - `x t ⬝ᵥ (P *ᵥ x t) ≤ (x 0 ⬝ᵥ (P *ᵥ x 0)) * Real.exp (-lam * t)` for all `t ≥ 0`,
   - `‖WithLp.toLp 2 (x t)‖ ≤ C * ‖WithLp.toLp 2 (x 0)‖ * Real.exp (-(lam / 2) * t)` for all
     `t ≥ 0`,
   - `Tendsto x atTop (nhds 0)`.
2. Every real eigenvalue `μ : ℝ` of `A` satisfies `μ < 0`, and every complex eigenvalue `μ : ℂ`
   of `A` satisfies `μ.re < 0`. -/
theorem lyapunov_matrix_equation_stability {n : ℕ} {A P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hlyap : Aᵀ * P + P * A = -Q) :
    (∃ lam > 0, ∃ C > 0,
      ∀ x : ℝ → Fin n → ℝ, (∀ t ≥ 0, HasDerivAt x (A *ᵥ x t) t) →
        (∀ t ≥ 0, x t ⬝ᵥ (P *ᵥ x t) ≤ (x 0 ⬝ᵥ (P *ᵥ x 0)) * Real.exp (-lam * t)) ∧
        (∀ t ≥ 0, ‖WithLp.toLp 2 (x t)‖ ≤
          C * ‖WithLp.toLp 2 (x 0)‖ * Real.exp (-(lam / 2) * t)) ∧
        Tendsto x atTop (nhds 0)) ∧
    (∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 → A *ᵥ v = μ • v → μ < 0) ∧
    (∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → (A.map Complex.ofReal) *ᵥ v = μ • v → μ.re < 0) := by
  obtain ⟨cP_min, cP_max, hcP_min, hcP_max, hP_bds⟩ := posDef_quadratic_bounds hP
  obtain ⟨cQ_min, _, hcQ_min, _, hQ_bds⟩ := posDef_quadratic_bounds hQ
  let lam : ℝ := cQ_min / cP_max
  have hlam_pos : 0 < lam := div_pos hcQ_min hcP_max
  let C : ℝ := Real.sqrt (cP_max / cP_min)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (div_pos hcP_max hcP_min)
  refine ⟨⟨lam, hlam_pos, C, hC_pos, ?_⟩,
    fun μ v hv heig => lyapunov_matrix_equation_real_eigenvalue_neg hP hQ hlyap hv heig,
    fun μ v hv heig => lyapunov_matrix_equation_complex_eigenvalue_re_neg hP hQ hlyap hv heig⟩
  intro x hode
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun u => u.ofLp ⬝ᵥ (P *ᵥ u.ofLp)
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun t => WithLp.toLp 2 (x t)
  have hV_deriv : ∀ t ≥ 0, ∃ d, HasDerivAt (V ∘ y) d t ∧ d ≤ -lam * V (y t) := by
    intro t ht
    have hd := lyapunov_quadratic_hasDerivAt A P (hode t ht)
    rw [hlyap, neg_mulVec, dotProduct_neg] at hd
    refine ⟨-(x t ⬝ᵥ (Q *ᵥ x t)), hd, ?_⟩
    have hleP : x t ⬝ᵥ (P *ᵥ x t) ≤ cP_max * (x t ⬝ᵥ x t) := (hP_bds (x t)).2
    have hgeQ : cQ_min * (x t ⬝ᵥ x t) ≤ x t ⬝ᵥ (Q *ᵥ x t) := (hQ_bds (x t)).1
    have hmul : lam * (x t ⬝ᵥ (P *ᵥ x t)) ≤ x t ⬝ᵥ (Q *ᵥ x t) := by
      calc lam * (x t ⬝ᵥ (P *ᵥ x t))
          ≤ lam * (cP_max * (x t ⬝ᵥ x t)) := mul_le_mul_of_nonneg_left hleP hlam_pos.le
        _ = (cQ_min / cP_max * cP_max) * (x t ⬝ᵥ x t) := by ring
        _ = cQ_min * (x t ⬝ᵥ x t) := by rw [div_mul_cancel₀ _ hcP_max.ne']
        _ ≤ x t ⬝ᵥ (Q *ᵥ x t) := hgeQ
    change -(x t ⬝ᵥ (Q *ᵥ x t)) ≤ -lam * (x t ⬝ᵥ (P *ᵥ x t))
    linarith
  have hV_decay : ∀ t ≥ 0, x t ⬝ᵥ (P *ᵥ x t) ≤ (x 0 ⬝ᵥ (P *ᵥ x 0)) * Real.exp (-lam * t) :=
    lyapunov_exp_decay_scalar hV_deriv
  have hlower : ∀ t ≥ 0, cP_min * ‖y t‖ ^ 2 ≤ V (y t) := by
    intro t _
    change cP_min * ‖WithLp.toLp 2 (x t)‖ ^ 2 ≤ x t ⬝ᵥ (P *ᵥ x t)
    rw [norm_sq_toLp_eq_dotProduct]
    exact (hP_bds (x t)).1
  have hupper0 : V (y 0) ≤ cP_max * ‖y 0‖ ^ 2 := by
    change x 0 ⬝ᵥ (P *ᵥ x 0) ≤ cP_max * ‖WithLp.toLp 2 (x 0)‖ ^ 2
    rw [norm_sq_toLp_eq_dotProduct]
    exact (hP_bds (x 0)).2
  obtain ⟨hnorm_decay, hy_tendsto⟩ :=
    lyapunov_exponential_stability hcP_min hcP_max hlam_pos hlower hupper0 hV_deriv
  have hx_tendsto : Tendsto x atTop (nhds 0) := by
    have hcont_ofLp : Continuous (fun u : EuclideanSpace ℝ (Fin n) => u.ofLp) :=
      continuous_pi fun i => (EuclideanSpace.proj i).continuous
    have hcomp := (hcont_ofLp.tendsto 0).comp hy_tendsto
    exact hcomp
  exact ⟨hV_decay, hnorm_decay, hx_tendsto⟩

end LinearSystems

end SovietLean.Lyapunov1892
