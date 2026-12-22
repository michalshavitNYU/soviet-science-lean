module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Kantorovich (1942), *On the translocation of masses* («О перемещении масс»)

Entry: `entries/analysis/1942-kantorovich-translocation-masses/`.

In his three-page 1942 *Doklady* note, L. V. Kantorovich recasts Monge's problem of
transporting mass between two distributions `μ` and `ν` on a compact metric space `R` as a
linear minimization problem over joint distributions ("transport plans" or couplings) `π`
with marginals `μ` and `ν`. He proves his celebrated **optimality criterion**: a transport
plan `π` is optimal for the distance cost `r(x, y)` if and only if there exists a
1-Lipschitz potential `U` (satisfying `|U(x) - U(y)| ≤ r(x, y)`) such that
`U(x) - U(y) = r(x, y)` on the support of `π` (up to sign convention `U ↦ -U`). This
launched modern optimal transport theory and linear programming duality, later extended to
the Kantorovich–Rubinstein metric and duality theorem (1957–1958).

## What is formalized

This file formalizes both the complete **finite discrete** optimal transport theory (Sections 1–6)
and its full extension to **Borel probability measures on general compact metric spaces**
(Section 7), the exact setting of Kantorovich's 1942 *Doklady* note:

1. **Finite discrete couplings and existence of optimal plans** (`exists_transportPlan`,
   `exists_optimalPlan`): for nonnegative balanced distributions `μ : X → ℝ`, `ν : Y → ℝ` on
   finite types `X, Y`, the product coupling is a valid transport plan, and every cost matrix
   `c : X → Y → ℝ` admits a minimal-cost optimal plan by compactness of the transport polytope.
2. **Weak and strong Kantorovich duality (finite general cost)** (`weak_duality`,
   `complementary_slackness_suff`, `strong_duality`, `optimalPlan_iff_exists_potentials`): using
   Mathlib's geometric Hahn–Banach separation theorem (`geometric_hahn_banach_point_closed`) on
   the closed convex epigraph cone together with compactness of double `c`-transforms, we prove
   zero duality gap and exact attainment of dual potentials `(u, v)`.
3. **Finite metric-space case — Kantorovich (1942) Theorem, Kantorovich–Rubinstein duality, and
   `W₁` metric axioms** (`kantorovich_rubinstein_weak`, `kantorovich_1942_potential_criterion`,
   `kantorovich_rubinstein_duality`, `wassersteinDist_isGreatest_lipschitz`,
   `wassersteinDist_nonneg`, `wassersteinDist_self`, `wassersteinDist_eq_zero_iff`,
   `wassersteinDist_symm`, `wassersteinDist_triangle`).
4. **General compact metric spaces — Borel couplings, weak-* compactness, and existence of optimal
   plans** (`IsBorelCoupling`, `prod_isBorelCoupling`, `borelTransportCost`, `borelWasserstein`,
   `krDual`, `borel_kantorovich_rubinstein_weak`, `krDual_le_borelWasserstein`,
   `isCompact_borelCouplings`, `exists_optimal_borelCoupling`): for Borel probability measures
   `μ, ν` on any compact metric space `X`, the set of Borel couplings is compact in the weak
   topology on `ProbabilityMeasure (X × X)` (via Prokhorov compactness), yielding an optimal
   Borel coupling.
5. **General compact metric spaces — Strong Kantorovich–Rubinstein duality & Kantorovich's 1942
   potential/support criterion** (`borel_kantorovich_rubinstein_duality`,
   `borelWasserstein_isGreatest_lipschitz`, `borel_kantorovich_1942_potential_criterion`,
   `borel_kantorovich_1942_support_criterion`): via finite `ε`-net measurable quantization, the
   finite-space duality theorem, McShane–Whitney 1-Lipschitz extension, weak-* cluster points in
   `ProbabilityMeasure (X × X)`, and Arzelà–Ascoli compactness (`ArzelaAscoli`), we prove
   `borelWasserstein μ ν = krDual μ ν` with exact attainment by a 1-Lipschitz potential `u*`, and
   characterize optimal Borel couplings `π` by `u x - u y = dist x y` holding `π`-a.e. and
   equivalently everywhere on `π.support`.
6. **General compact metric spaces — Borel Wasserstein-1 metric axioms**
   (`borelWasserstein_nonneg`, `borelWasserstein_self`, `borelWasserstein_symm`,
   `borelWasserstein_triangle`, `borelWasserstein_eq_zero_iff`).

## How the formal statements match the source

Kantorovich (1942) states his main theorem for Borel measures on a general compact metric space
`R` and also discusses the finite discrete case (applications to freight transport). Both settings
are formalized here: Sections 1–6 treat finite spaces `[Fintype X] [Fintype Y]`, while Section 7
treats general compact metric spaces `[MetricSpace X] [CompactSpace X] [MeasurableSpace X]
[BorelSpace X]` with Borel probability measures `μ, ν : Measure X`. Replacing `u` by `-u` switches
between Kantorovich's sign convention `U(y) - U(x) = r(x, y)` (objective
`∫ U dν - ∫ U dμ`) and the equivalent convention `u(x) - u(y) = dist x y` (objective
`∫ u dμ - ∫ u dν`) used below.
-/

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace SovietLean.Kantorovich1942

/-! ### 1. Definitions -/

section Defs

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A transport plan (coupling) between `μ : X → ℝ` and `ν : Y → ℝ` is a nonnegative matrix
`π : X → Y → ℝ` whose row sums equal `μ` and whose column sums equal `ν`. -/
def IsTransportPlan (μ : X → ℝ) (ν : Y → ℝ) (π : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ π x y) ∧ (∀ x, ∑ y, π x y = μ x) ∧ (∀ y, ∑ x, π x y = ν y)

/-- Total transport cost `∑ x, ∑ y, c x y * π x y` of a transport plan `π` under cost `c`. -/
def transportCost (c : X → Y → ℝ) (π : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, c x y * π x y

/-- A transport plan `π` is optimal for `(c, μ, ν)` if it minimizes `transportCost c` over all
transport plans between `μ` and `ν`. -/
def IsOptimalPlan (c : X → Y → ℝ) (μ : X → ℝ) (ν : Y → ℝ) (π : X → Y → ℝ) : Prop :=
  IsTransportPlan μ ν π ∧ ∀ π', IsTransportPlan μ ν π' → transportCost c π ≤ transportCost c π'

/-- Dual feasibility for Kantorovich potentials `(u, v)`: `u x + v y ≤ c x y` for all `x, y`. -/
def IsDualFeasible (c : X → Y → ℝ) (u : X → ℝ) (v : Y → ℝ) : Prop :=
  ∀ x y, u x + v y ≤ c x y

/-- Dual objective `∑ x, u x * μ x + ∑ y, v y * ν y` of potentials `(u, v)`. -/
def dualObj (μ : X → ℝ) (ν : Y → ℝ) (u : X → ℝ) (v : Y → ℝ) : ℝ :=
  ∑ x, u x * μ x + ∑ y, v y * ν y

/-- A potential `u : X → ℝ` on a (pseudo-)metric space is 1-Lipschitz if
`|u x - u y| ≤ dist x y` for all `x, y`. -/
def IsOneLipschitz {Z : Type*} [PseudoMetricSpace Z] (u : Z → ℝ) : Prop :=
  ∀ x y, |u x - u y| ≤ dist x y

/-- The Wasserstein-1 (Kantorovich–Rubinstein) distance between distributions `μ, ν` on a
finite (pseudo-)metric space, defined as the infimum of `transportCost dist π` over all
transport plans `π` between `μ` and `ν`. -/
noncomputable def wassersteinDist {Z : Type*} [Fintype Z] [PseudoMetricSpace Z]
    (μ ν : Z → ℝ) : ℝ :=
  sInf {t : ℝ | ∃ π, IsTransportPlan μ ν π ∧ transportCost dist π = t}

end Defs

/-! ### 2. Basic properties and existence of optimal transport plans -/

section Existence

variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma isTransportPlan_nonneg_left {μ : X → ℝ} {ν : Y → ℝ} {π : X → Y → ℝ}
    (hπ : IsTransportPlan μ ν π) (x : X) : 0 ≤ μ x := by
  rw [← hπ.2.1 x]
  exact Finset.sum_nonneg fun y _ => hπ.1 x y

lemma isTransportPlan_nonneg_right {μ : X → ℝ} {ν : Y → ℝ} {π : X → Y → ℝ}
    (hπ : IsTransportPlan μ ν π) (y : Y) : 0 ≤ ν y := by
  rw [← hπ.2.2 y]
  exact Finset.sum_nonneg fun x _ => hπ.1 x y

lemma isTransportPlan_balanced {μ : X → ℝ} {ν : Y → ℝ} {π : X → Y → ℝ}
    (hπ : IsTransportPlan μ ν π) : ∑ x, μ x = ∑ y, ν y := by
  calc
    ∑ x, μ x = ∑ x, ∑ y, π x y := by simp_rw [hπ.2.1]
    _ = ∑ y, ∑ x, π x y := Finset.sum_comm
    _ = ∑ y, ν y := by simp_rw [hπ.2.2]

/-- **Existence of a transport plan (product coupling).** Any two nonnegative distributions
`μ, ν` of equal total mass admit a transport plan. -/
theorem exists_transportPlan {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hbal : ∑ x, μ x = ∑ y, ν y) :
    ∃ π, IsTransportPlan μ ν π := by
  by_cases hM : ∑ x, μ x = 0
  · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, ?_, ?_⟩
    · intro x
      have h0 : μ x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hμ a).mp hM x (Finset.mem_univ x)
      simp [h0]
    · intro y
      have hM' : ∑ b, ν b = 0 := hbal.symm.trans hM
      have h0 : ν y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hν b).mp hM' y (Finset.mem_univ y)
      simp [h0]
  · set M := ∑ x, μ x
    have hMpos : 0 < M := lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hμ x) (Ne.symm hM)
    refine ⟨fun x y => μ x * ν y / M, ?_, ?_, ?_⟩
    · intro x y
      exact div_nonneg (mul_nonneg (hμ x) (hν y)) hMpos.le
    · intro x
      calc
        ∑ y, μ x * ν y / M = (∑ y, μ x * ν y) / M := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        _ = μ x * (∑ y, ν y) / M := by rw [Finset.mul_sum]
        _ = μ x * M / M := by rw [← hbal]
        _ = μ x := mul_div_cancel_right₀ (μ x) hM
    · intro y
      calc
        ∑ x, μ x * ν y / M = (∑ x, μ x * ν y) / M := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        _ = (∑ x, μ x) * ν y / M := by rw [Finset.sum_mul]
        _ = M * ν y / M := rfl
        _ = ν y := mul_div_cancel_left₀ (ν y) hM

lemma isCompact_transportPlans (μ : X → ℝ) (ν : Y → ℝ) :
    IsCompact {π : X → Y → ℝ | IsTransportPlan μ ν π} := by
  let box : Set (X → Y → ℝ) :=
    Set.univ.pi fun x => Set.univ.pi fun _ => Set.Icc 0 (μ x)
  have hbox : IsCompact box :=
    isCompact_univ_pi fun x => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : {π : X → Y → ℝ | IsTransportPlan μ ν π} ⊆ box := by
    intro π hπ x _ y _
    refine ⟨hπ.1 x y, ?_⟩
    rw [← hπ.2.1 x]
    exact Finset.single_le_sum (fun y' _ => hπ.1 x y') (Finset.mem_univ y)
  have hclosed : IsClosed {π : X → Y → ℝ | IsTransportPlan μ ν π} := by
    have h1 : IsClosed {π : X → Y → ℝ | ∀ x y, 0 ≤ π x y} := by
      have : {π : X → Y → ℝ | ∀ x y, 0 ≤ π x y} =
          ⋂ x, ⋂ y, {π : X → Y → ℝ | 0 ≤ π x y} := by ext π; simp
      rw [this]
      exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le continuous_const ((continuous_apply y).comp (continuous_apply x))
    have h2 : IsClosed {π : X → Y → ℝ | ∀ x, ∑ y, π x y = μ x} := by
      have : {π : X → Y → ℝ | ∀ x, ∑ y, π x y = μ x} =
          ⋂ x, {π : X → Y → ℝ | ∑ y, π x y = μ x} := by ext π; simp
      rw [this]
      refine isClosed_iInter fun x => isClosed_eq ?_ continuous_const
      exact continuous_finsetSum _ fun y _ => (continuous_apply y).comp (continuous_apply x)
    have h3 : IsClosed {π : X → Y → ℝ | ∀ y, ∑ x, π x y = ν y} := by
      have : {π : X → Y → ℝ | ∀ y, ∑ x, π x y = ν y} =
          ⋂ y, {π : X → Y → ℝ | ∑ x, π x y = ν y} := by ext π; simp
      rw [this]
      refine isClosed_iInter fun y => isClosed_eq ?_ continuous_const
      exact continuous_finsetSum _ fun x _ => (continuous_apply y).comp (continuous_apply x)
    exact h1.inter (h2.inter h3)
  exact hbox.of_isClosed_subset hclosed hsub

lemma continuous_transportCost (c : X → Y → ℝ) :
    Continuous (transportCost c) := by
  unfold transportCost
  exact continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun y _ =>
      continuous_const.mul ((continuous_apply y).comp (continuous_apply x))

/-- **Existence of an optimal transport plan.** For any cost matrix `c : X → Y → ℝ` and
nonnegative balanced distributions `μ, ν`, the minimum transport cost is attained. -/
theorem exists_optimalPlan (c : X → Y → ℝ) {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hbal : ∑ x, μ x = ∑ y, ν y) :
    ∃ π, IsOptimalPlan c μ ν π := by
  have hne : {π : X → Y → ℝ | IsTransportPlan μ ν π}.Nonempty :=
    exists_transportPlan hμ hν hbal
  obtain ⟨π, hπ, hmin⟩ :=
    (isCompact_transportPlans μ ν).exists_isMinOn hne (continuous_transportCost c).continuousOn
  exact ⟨π, hπ, fun π' hπ' => hmin hπ'⟩

end Existence

/-! ### 3. Weak duality and complementary slackness -/

section WeakDuality

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Exact duality-gap identity for any transport plan `π` and any potentials `(u, v)`. -/
lemma transportCost_sub_dualObj (c : X → Y → ℝ) {μ : X → ℝ} {ν : Y → ℝ} {π : X → Y → ℝ}
    (u : X → ℝ) (v : Y → ℝ) (hπ : IsTransportPlan μ ν π) :
    transportCost c π - dualObj μ ν u v =
      ∑ x, ∑ y, (c x y - u x - v y) * π x y := by
  have hu : ∑ x, u x * μ x = ∑ x, ∑ y, u x * π x y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hπ.2.1 x, Finset.mul_sum]
  have hv : ∑ y, v y * ν y = ∑ x, ∑ y, v y * π x y := by
    calc
      ∑ y, v y * ν y = ∑ y, v y * ∑ x, π x y := by simp_rw [hπ.2.2]
      _ = ∑ y, ∑ x, v y * π x y := by simp_rw [Finset.mul_sum]
      _ = ∑ x, ∑ y, v y * π x y := Finset.sum_comm
  unfold transportCost dualObj
  rw [hu, hv, sub_add_eq_sub_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- **Weak Kantorovich duality.** For any transport plan `π` and any dual-feasible potentials
`(u, v)` (`u x + v y ≤ c x y`), `∑ u μ + ∑ v ν ≤ ∑ c π`. -/
theorem weak_duality (c : X → Y → ℝ) {μ : X → ℝ} {ν : Y → ℝ} {π : X → Y → ℝ}
    {u : X → ℝ} {v : Y → ℝ}
    (hπ : IsTransportPlan μ ν π) (huv : IsDualFeasible c u v) :
    dualObj μ ν u v ≤ transportCost c π := by
  have hgap := transportCost_sub_dualObj c u v hπ
  have hnonneg : 0 ≤ ∑ x, ∑ y, (c x y - u x - v y) * π x y :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (by linarith [huv x y]) (hπ.1 x y)
  linarith

/-- Zero duality gap is equivalent to complementary slackness on the support of `π`. -/
lemma dualObj_eq_transportCost_iff (c : X → Y → ℝ) {μ : X → ℝ} {ν : Y → ℝ} {π : X → Y → ℝ}
    {u : X → ℝ} {v : Y → ℝ}
    (hπ : IsTransportPlan μ ν π) (huv : IsDualFeasible c u v) :
    dualObj μ ν u v = transportCost c π ↔ ∀ x y, 0 < π x y → u x + v y = c x y := by
  have hterm : ∀ x y, 0 ≤ (c x y - u x - v y) * π x y := fun x y =>
    mul_nonneg (by linarith [huv x y]) (hπ.1 x y)
  constructor
  · intro heq x y hpos
    have hzero : ∑ a, ∑ b, (c a b - u a - v b) * π a b = 0 := by
      linarith [transportCost_sub_dualObj c u v hπ]
    have hx : ∑ b, (c x b - u x - v b) * π x b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => hterm a b).mp hzero x (Finset.mem_univ x)
    have hxy : (c x y - u x - v y) * π x y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hterm x b).mp hx y (Finset.mem_univ y)
    have hdiff : c x y - u x - v y = 0 := (mul_eq_zero.mp hxy).resolve_right hpos.ne'
    linarith
  · intro hcs
    have hzero : ∑ x, ∑ y, (c x y - u x - v y) * π x y = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      rcases eq_or_lt_of_le (hπ.1 x y) with h0 | hpos
      · simp [← h0]
      · have := hcs x y hpos
        have hdiff : c x y - u x - v y = 0 := by linarith
        simp [hdiff]
    linarith [transportCost_sub_dualObj c u v hπ]

/-- **Complementary slackness (sufficiency).** If a transport plan `π` and dual-feasible
potentials `(u, v)` satisfy `u x + v y = c x y` wherever `π x y > 0`, then `π` is optimal
and `(u, v)` achieves zero duality gap. -/
theorem complementary_slackness_suff (c : X → Y → ℝ) {μ : X → ℝ} {ν : Y → ℝ}
    {π : X → Y → ℝ} {u : X → ℝ} {v : Y → ℝ}
    (hπ : IsTransportPlan μ ν π) (huv : IsDualFeasible c u v)
    (hcs : ∀ x y, 0 < π x y → u x + v y = c x y) :
    IsOptimalPlan c μ ν π ∧ dualObj μ ν u v = transportCost c π := by
  have heq : dualObj μ ν u v = transportCost c π :=
    (dualObj_eq_transportCost_iff c hπ huv).mpr hcs
  refine ⟨⟨hπ, fun π' hπ' => ?_⟩, heq⟩
  calc
    transportCost c π = dualObj μ ν u v := heq.symm
    _ ≤ transportCost c π' := weak_duality c hπ' huv

end WeakDuality

/-! ### 4. Strong Kantorovich duality via Hahn–Banach separation -/

section StrongDuality

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The epigraph cone of feasible marginals and costs:
`K(c) = { (rowSum π, colSum π, cost c π + t) | π ≥ 0, t ≥ 0 }`. -/
private def transportCone (c : X → Y → ℝ) : Set ((X → ℝ) × (Y → ℝ) × ℝ) :=
  {p | ∃ (π : X → Y → ℝ) (t : ℝ),
    (∀ x y, 0 ≤ π x y) ∧ 0 ≤ t ∧
    p = (fun x => ∑ y, π x y, fun y => ∑ x, π x y, transportCost c π + t)}

private lemma transportCone_zero (c : X → Y → ℝ) :
    (0 : (X → ℝ) × (Y → ℝ) × ℝ) ∈ transportCone c := by
  refine ⟨0, 0, fun _ _ => le_rfl, le_rfl, ?_⟩
  ext x <;> simp [transportCost]

private lemma transportCone_smul (c : X → Y → ℝ) {a : ℝ} (ha : 0 ≤ a)
    {p : (X → ℝ) × (Y → ℝ) × ℝ} (hp : p ∈ transportCone c) :
    a • p ∈ transportCone c := by
  rcases hp with ⟨π, t, hπ, ht, rfl⟩
  refine ⟨fun x y => a * π x y, a * t,
    fun x y => mul_nonneg ha (hπ x y), mul_nonneg ha ht, ?_⟩
  ext x
  · simp [Finset.mul_sum]
  · simp [Finset.mul_sum]
  · simp [transportCost, Finset.mul_sum, mul_add, mul_left_comm]

private lemma transportCone_add (c : X → Y → ℝ)
    {p₁ p₂ : (X → ℝ) × (Y → ℝ) × ℝ}
    (hp₁ : p₁ ∈ transportCone c) (hp₂ : p₂ ∈ transportCone c) :
    p₁ + p₂ ∈ transportCone c := by
  rcases hp₁ with ⟨π₁, t₁, hπ₁, ht₁, rfl⟩
  rcases hp₂ with ⟨π₂, t₂, hπ₂, ht₂, rfl⟩
  refine ⟨fun x y => π₁ x y + π₂ x y, t₁ + t₂,
    fun x y => add_nonneg (hπ₁ x y) (hπ₂ x y), add_nonneg ht₁ ht₂, ?_⟩
  ext x
  · simp [Finset.sum_add_distrib]
  · simp [Finset.sum_add_distrib]
  · simp only [Prod.snd_add, transportCost, mul_add, Finset.sum_add_distrib]
    ring

private lemma transportCone_convex (c : X → Y → ℝ) : Convex ℝ (transportCone c) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb _
  exact transportCone_add c (transportCone_smul c ha hp₁) (transportCone_smul c hb hp₂)

/-- The epigraph cone `transportCone c` is closed: because `π ≥ 0`, its row sums bound every
entry `π x y` in a compact box, and hence also bound the slack `t`. -/
private lemma transportCone_isClosed (c : X → Y → ℝ) : IsClosed (transportCone c) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq lim hmem hlim
  choose π t hπ ht heq using hmem
  have h1lim : Tendsto (fun n => (seq n).1) atTop (𝓝 lim.1) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have h3lim : Tendsto (fun n => (seq n).2.2) atTop (𝓝 lim.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hrow_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, (seq n).1 x ≤ M := by
    have hnorm : Tendsto (fun n => ‖(seq n).1‖) atTop (𝓝 ‖lim.1‖) :=
      continuous_norm.continuousAt.tendsto.comp h1lim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm 1 zero_lt_one
    let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun n => ‖(seq n).1‖)
    refine ⟨max M₀ (‖lim.1‖ + 1), le_trans (norm_nonneg _) (le_max_of_le_left
      (Finset.le_sup' (fun n => ‖(seq n).1‖) (Finset.mem_range.mpr (Nat.zero_lt_succ N)))),
      fun n x => ?_⟩
    have hle : (seq n).1 x ≤ ‖(seq n).1‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (seq n).1 x)
    by_cases hn : n < N + 1
    · exact hle.trans ((Finset.le_sup' (fun k => ‖(seq k).1‖) (Finset.mem_range.mpr hn)).trans
        (le_max_left _ _))
    · have hge : N ≤ n := by omega
      have hdist := hN n hge
      rw [Real.dist_eq] at hdist
      have : ‖(seq n).1‖ ≤ ‖lim.1‖ + 1 := by linarith [(abs_lt.mp hdist).2]
      exact hle.trans (this.trans (le_max_right _ _))
  obtain ⟨M, hM0, hM⟩ := hrow_bdd
  have h3_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ n, (seq n).2.2 ≤ R := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h3lim 1 zero_lt_one
    let R₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun n => |(seq n).2.2|)
    refine ⟨max R₀ (|lim.2.2| + 1), le_trans (abs_nonneg _) (le_max_of_le_left
      (Finset.le_sup' (fun n => |(seq n).2.2|) (Finset.mem_range.mpr (Nat.zero_lt_succ N)))),
      fun n => ?_⟩
    by_cases hn : n < N + 1
    · exact (le_abs_self _).trans ((Finset.le_sup' (fun k => |(seq k).2.2|)
        (Finset.mem_range.mpr hn)).trans (le_max_left _ _))
    · have hge : N ≤ n := by omega
      have hdist := hN n hge
      rw [Real.dist_eq] at hdist
      have h1 : (seq n).2.2 ≤ |lim.2.2| + 1 := by
        linarith [(abs_lt.mp hdist).2, le_abs_self lim.2.2]
      exact h1.trans (le_max_right _ _)
  obtain ⟨R, hR0, hR⟩ := h3_bdd
  let C : ℝ := ∑ x, ∑ y, |c x y|
  let T : ℝ := R + C * M
  let box : Set ((X → Y → ℝ) × ℝ) :=
    (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc 0 M) ×ˢ Set.Icc 0 T
  have hbox_compact : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hmem_box : ∀ n, (π n, t n) ∈ box := by
    intro n
    refine ⟨fun x _ y _ => ⟨hπ n x y, ?_⟩, ht n, ?_⟩
    · have hrow : ∑ y', π n x y' = (seq n).1 x := by
        have := congr_arg Prod.fst (heq n)
        exact (congr_fun this x).symm
      calc
        π n x y ≤ ∑ y', π n x y' := Finset.single_le_sum (fun y' _ => hπ n x y') (Finset.mem_univ y)
        _ = (seq n).1 x := hrow
        _ ≤ M := hM n x
    · have hcost_eq : transportCost c (π n) + t n = (seq n).2.2 := by
        have := congr_arg (fun p => p.2.2) (heq n)
        exact this.symm
      have hcost_lb : -(C * M) ≤ transportCost c (π n) := by
        have hπM : ∀ x y, π n x y ≤ M := by
          intro x y
          have hrow : ∑ y', π n x y' = (seq n).1 x := by
            have := congr_arg Prod.fst (heq n)
            exact (congr_fun this x).symm
          exact (Finset.single_le_sum (fun y' _ => hπ n x y') (Finset.mem_univ y)).trans
            (hrow.le.trans (hM n x))
        have habs : |transportCost c (π n)| ≤ C * M := by
          unfold transportCost
          calc
            |∑ x, ∑ y, c x y * π n x y|
              ≤ ∑ x, |∑ y, c x y * π n x y| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ x, ∑ y, |c x y * π n x y| :=
                Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
            _ = ∑ x, ∑ y, |c x y| * π n x y := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                rw [abs_mul, abs_of_nonneg (hπ n x y)]
            _ ≤ ∑ x, ∑ y, |c x y| * M :=
                Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
                  mul_le_mul_of_nonneg_left (hπM x y) (abs_nonneg _)
            _ = C * M := by
                simp_rw [← Finset.sum_mul]
                rfl
        linarith [(abs_le.mp habs).1]
      linarith [hR n]
  obtain ⟨⟨π₀, t₀⟩, hbox₀, φ, hφ_mono, hφ_lim⟩ := hbox_compact.tendsto_subseq hmem_box
  let F : ((X → Y → ℝ) × ℝ) → ((X → ℝ) × (Y → ℝ) × ℝ) :=
    fun q => (fun x => ∑ y, q.1 x y, fun y => ∑ x, q.1 x y, transportCost c q.1 + q.2)
  have hF_cont : Continuous F := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact continuous_pi fun x => continuous_finsetSum _ fun y _ =>
        (continuous_apply y).comp ((continuous_apply x).comp continuous_fst)
    · exact continuous_pi fun y => continuous_finsetSum _ fun x _ =>
        (continuous_apply y).comp ((continuous_apply x).comp continuous_fst)
    · exact ((continuous_transportCost c).comp continuous_fst).add continuous_snd
  have hF_lim1 : Tendsto (fun k => F (π (φ k), t (φ k))) atTop (𝓝 (F (π₀, t₀))) :=
    hF_cont.continuousAt.tendsto.comp hφ_lim
  have hF_lim2 : Tendsto (fun k => F (π (φ k), t (φ k))) atTop (𝓝 lim) := by
    have hEq : (fun k => F (π (φ k), t (φ k))) = fun k => seq (φ k) := by
      funext k
      exact (heq (φ k)).symm
    rw [hEq]
    exact hlim.comp hφ_mono.tendsto_atTop
  have hlim_eq : lim = F (π₀, t₀) := tendsto_nhds_unique hF_lim2 hF_lim1
  exact ⟨π₀, t₀, fun x y => (hbox₀.1 x (Set.mem_univ x) y (Set.mem_univ y)).1,
    hbox₀.2.1, hlim_eq⟩

/-- Approximate strong duality via geometric Hahn–Banach separation on `transportCone c`:
for every `ε > 0`, there exist dual-feasible potentials `(u, v)` within `ε` of the optimal
transport cost. -/
private lemma exists_dual_gt_sub_eps (c : X → Y → ℝ) {μ : X → ℝ} {ν : Y → ℝ}
    {πStar : X → Y → ℝ} (hopt : IsOptimalPlan c μ ν πStar) {ε : ℝ} (hε : 0 < ε) :
    ∃ u v, IsDualFeasible c u v ∧ transportCost c πStar - ε < dualObj μ ν u v := by
  classical
  let p : (X → ℝ) × (Y → ℝ) × ℝ := (μ, ν, transportCost c πStar - ε)
  have hp_not_mem : p ∉ transportCone c := by
    rintro ⟨π, t, hπ, ht, hpeq⟩
    have hrow : ∀ x, ∑ y, π x y = μ x := fun x =>
      (congr_fun (congr_arg Prod.fst hpeq) x).symm
    have hcol : ∀ y, ∑ x, π x y = ν y := fun y =>
      (congr_fun (congr_arg (fun q => q.2.1) hpeq) y).symm
    have hcost : transportCost c π + t = transportCost c πStar - ε :=
      (congr_arg (fun q => q.2.2) hpeq).symm
    have hplan : IsTransportPlan μ ν π := ⟨hπ, hrow, hcol⟩
    have hle : transportCost c πStar ≤ transportCost c π := hopt.2 π hplan
    linarith
  obtain ⟨L, s, hLp, hLK⟩ :=
    geometric_hahn_banach_point_closed
      (transportCone_convex c) (transportCone_isClosed c) hp_not_mem
  have hL0 : s < 0 := by
    have := hLK 0 (transportCone_zero c)
    simpa using this
  have hLp_neg : L p < 0 := hLp.trans hL0
  have hL_nonneg : ∀ z ∈ transportCone c, 0 ≤ L z := by
    intro z hz
    by_contra hneg
    push Not at hneg
    let lam : ℝ := (|s| + 1) / (-L z)
    have hlam_pos : 0 < lam := div_pos (by positivity) (by linarith)
    have hmem : lam • z ∈ transportCone c := transportCone_smul c hlam_pos.le hz
    have hgt : s < L (lam • z) := hLK (lam • z) hmem
    have hval : L (lam • z) = -(|s| + 1) := by
      rw [map_smul, smul_eq_mul]
      have hne : -L z ≠ 0 := by linarith
      calc
        (|s| + 1) / (-L z) * L z = -((|s| + 1) / (-L z) * (-L z)) := by ring
        _ = -(|s| + 1) := by rw [div_mul_cancel₀ _ hne]
    linarith [neg_abs_le s]
  let a : X → ℝ := fun x => L (Pi.single x 1, 0, 0)
  let b : Y → ℝ := fun y => L (0, Pi.single y 1, 0)
  let γ : ℝ := L (0, 0, 1)
  have hL_eval : ∀ (f : X → ℝ) (g : Y → ℝ) (r : ℝ),
      L (f, g, r) = (∑ x, f x * a x) + (∑ y, g y * b y) + r * γ := by
    intro f g r
    have hdecomp : (f, g, r) =
        (∑ x, f x • ((Pi.single x (1 : ℝ), (0 : Y → ℝ), (0 : ℝ)))) +
        (∑ y, g y • (((0 : X → ℝ), Pi.single y (1 : ℝ), (0 : ℝ)))) +
        r • ((0 : X → ℝ), (0 : Y → ℝ), (1 : ℝ)) := by
      ext x
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    conv_lhs => rw [hdecomp]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, a, b, γ]
  have hγ_nonneg : 0 ≤ γ := by
    have hmem : ((0 : X → ℝ), (0 : Y → ℝ), (1 : ℝ)) ∈ transportCone c := by
      refine ⟨0, 1, fun _ _ => le_rfl, zero_le_one, ?_⟩
      ext x <;> simp [transportCost]
    exact hL_nonneg _ hmem
  have hgen : ∀ x y, 0 ≤ a x + b y + c x y * γ := by
    intro x y
    let πxy : X → Y → ℝ := fun x' y' => if x' = x ∧ y' = y then 1 else 0
    have hmem : (Pi.single x (1 : ℝ), Pi.single y (1 : ℝ), c x y) ∈ transportCone c := by
      refine ⟨πxy, 0, fun x' y' => by dsimp [πxy]; split_ifs <;> norm_num, le_rfl, ?_⟩
      ext x'
      · by_cases hx : x' = x <;> simp [πxy, hx]
      · by_cases hy : x' = y <;> simp [πxy, hy]
      · simp only [add_zero, transportCost, πxy, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hy'; simp [hy']
          · intro hy; exact (hy (Finset.mem_univ y)).elim
        · intro x₁ _ hx₁
          exact Finset.sum_eq_zero fun y₁ _ => by simp [hx₁]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
    have h0 := hL_nonneg _ hmem
    rw [hL_eval] at h0
    have hfx : ∑ x', (Pi.single x (1 : ℝ) : X → ℝ) x' * a x' = a x := by
      simp [Pi.single_apply]
    have hgy : ∑ y', (Pi.single y (1 : ℝ) : Y → ℝ) y' * b y' = b y := by
      simp [Pi.single_apply]
    linarith
  have hLp_eval : (∑ x, μ x * a x) + (∑ y, ν y * b y) + (transportCost c πStar - ε) * γ < 0 := by
    simpa [p, hL_eval] using hLp_neg
  have hγ_pos : 0 < γ := by
    refine lt_of_le_of_ne hγ_nonneg ?_
    intro h0
    have hab : ∀ x y, 0 ≤ a x + b y := by
      intro x y
      have := hgen x y
      rw [← h0, mul_zero, add_zero] at this
      exact this
    have hsum_nonneg : 0 ≤ (∑ x, μ x * a x) + (∑ y, ν y * b y) := by
      have hu : ∑ x, μ x * a x = ∑ x, ∑ y, a x * πStar x y := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hopt.1.2.1 x, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => mul_comm _ _
      have hv : ∑ y, ν y * b y = ∑ x, ∑ y, b y * πStar x y := by
        calc
          ∑ y, ν y * b y = ∑ y, (∑ x, πStar x y) * b y := by simp_rw [hopt.1.2.2]
          _ = ∑ y, ∑ x, b y * πStar x y := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun x _ => mul_comm _ _
          _ = ∑ x, ∑ y, b y * πStar x y := Finset.sum_comm
      rw [hu, hv, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun y _ => ?_
      have : a x * πStar x y + b y * πStar x y = (a x + b y) * πStar x y := by ring
      rw [this]
      exact mul_nonneg (hab x y) (hopt.1.1 x y)
    rw [← h0, mul_zero, add_zero] at hLp_eval
    linarith
  refine ⟨fun x => -a x / γ, fun y => -b y / γ, ?_, ?_⟩
  · intro x y
    have h1 := hgen x y
    have h2 : (-a x - b y) / γ ≤ c x y := by
      rw [div_le_iff₀ hγ_pos]
      linarith
    linarith [show -a x / γ + -b y / γ = (-a x - b y) / γ by ring]
  · unfold dualObj
    have hdiv : ((∑ x, (-a x) * μ x) + (∑ y, (-b y) * ν y)) / γ =
        (∑ x, (-a x / γ) * μ x) + (∑ y, (-b y / γ) * ν y) := by
      rw [add_div]
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
    rw [← hdiv, lt_div_iff₀ hγ_pos]
    have hsum1 : ∑ x, (-a x) * μ x = -(∑ x, μ x * a x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hsum2 : ∑ y, (-b y) * ν y = -(∑ y, ν y * b y) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hsum1, hsum2]
    linarith

/-- Regularization via the double `c`-transform: on nonempty finite `X, Y`, every dual-feasible
pair `(u, v)` can be replaced by a uniformly bounded dual-feasible pair `(ũ, ṽ)` with at least
as large a dual objective. -/
private lemma exists_bounded_dual_ge [Nonempty X] [Nonempty Y] (c : X → Y → ℝ)
    {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hbal : ∑ x, μ x = ∑ y, ν y)
    {u : X → ℝ} {v : Y → ℝ} (huv : IsDualFeasible c u v) :
    ∃ u' v', IsDualFeasible c u' v' ∧
      dualObj μ ν u v ≤ dualObj μ ν u' v' ∧
      (∀ x, -2 * (∑ a, ∑ b, |c a b|) ≤ u' x ∧ u' x ≤ 4 * (∑ a, ∑ b, |c a b|)) ∧
      (∀ y, -3 * (∑ a, ∑ b, |c a b|) ≤ v' y ∧ v' y ≤ (∑ a, ∑ b, |c a b|)) := by
  let M : ℝ := ∑ a, ∑ b, |c a b|
  have hc_abs : ∀ x y, |c x y| ≤ M := fun x y => by
    have h1 : |c x y| ≤ ∑ b, |c x b| :=
      Finset.single_le_sum (fun b _ => abs_nonneg (c x b)) (Finset.mem_univ y)
    have h2 : ∑ b, |c x b| ≤ ∑ a, ∑ b, |c a b| :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg (c a b))
        (Finset.mem_univ x)
    exact h1.trans h2
  have hc_lb : ∀ x y, -M ≤ c x y := fun x y => (abs_le.mp (hc_abs x y)).1
  have hc_ub : ∀ x y, c x y ≤ M := fun x y => (abs_le.mp (hc_abs x y)).2
  let v₁ : Y → ℝ := fun y =>
    Finset.univ.inf' Finset.univ_nonempty fun x => c x y - u x
  have hv₁_feas : ∀ x y, u x + v₁ y ≤ c x y := fun x y => by
    have hle : v₁ y ≤ c x y - u x := Finset.inf'_le _ (Finset.mem_univ x)
    linarith
  have hv_le : ∀ y, v y ≤ v₁ y := fun y =>
    Finset.le_inf' _ _ fun x _ => by linarith [huv x y]
  have hv₁_osc : ∀ y y', -2 * M ≤ v₁ y - v₁ y' := by
    intro y y'
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun x => c x y - u x)
    have hle : v₁ y' ≤ c x₀ y' - u x₀ := Finset.inf'_le _ (Finset.mem_univ x₀)
    have hv1eq : v₁ y = c x₀ y - u x₀ := hx₀
    linarith [hc_lb x₀ y, hc_ub x₀ y']
  let u₁ : X → ℝ := fun x =>
    Finset.univ.inf' Finset.univ_nonempty fun y => c x y - v₁ y
  have hu₁_feas : ∀ x y, u₁ x + v₁ y ≤ c x y := fun x y => by
    have hle : u₁ x ≤ c x y - v₁ y := Finset.inf'_le _ (Finset.mem_univ y)
    linarith
  have hu_le : ∀ x, u x ≤ u₁ x := fun x =>
    Finset.le_inf' _ _ fun y _ => by linarith [hv₁_feas x y]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let u₂ : X → ℝ := fun x => u₁ x - u₁ x₀
  let v₂ : Y → ℝ := fun y => v₁ y + u₁ x₀
  refine ⟨u₂, v₂, ?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp [u₂, v₂]
    linarith [hu₁_feas x y]
  · have hshift : dualObj μ ν u₂ v₂ = dualObj μ ν u₁ v₁ := by
      unfold dualObj
      dsimp [u₂, v₂]
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hbal]
      ring
    rw [hshift]
    unfold dualObj
    exact add_le_add
      (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hu_le x) (hμ x))
      (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hv_le y) (hν y))
  · intro x
    obtain ⟨y_x, -, hy_x⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun y => c x y - v₁ y)
    obtain ⟨y₀, -, hy₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun y => c x₀ y - v₁ y)
    have hv₂_ub_yx : v₂ y_x ≤ M := by
      have : u₁ x₀ + v₁ y_x ≤ c x₀ y_x := hu₁_feas x₀ y_x
      dsimp [v₂]
      linarith [hc_ub x₀ y_x]
    have hv₂_lb_y0 : -3 * M ≤ v₂ y₀ := by
      dsimp [v₂]
      have hu1_x0 : u₁ x₀ = c x₀ y₀ - v₁ y₀ := hy₀
      linarith [hc_lb x₀ y₀, hv₁_osc y₀ y₀]
    have hu₂_lb : -2 * M ≤ u₂ x := by
      dsimp [u₂, v₂] at *
      have hu1_x : u₁ x = c x y_x - v₁ y_x := hy_x
      linarith [hc_lb x y_x]
    have hu₂_ub : u₂ x ≤ 4 * M := by
      have hfeas : u₂ x + v₂ y₀ ≤ c x y₀ := by
        dsimp [u₂, v₂]
        linarith [hu₁_feas x y₀]
      linarith [hc_ub x y₀]
    exact ⟨hu₂_lb, hu₂_ub⟩
  · intro y
    obtain ⟨y₀, -, hy₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun y' => c x₀ y' - v₁ y')
    have hv₂_ub : v₂ y ≤ M := by
      dsimp [v₂]
      linarith [hu₁_feas x₀ y, hc_ub x₀ y]
    have hv₂_lb : -3 * M ≤ v₂ y := by
      dsimp [v₂]
      have hu1_x0 : u₁ x₀ = c x₀ y₀ - v₁ y₀ := hy₀
      linarith [hc_lb x₀ y₀, hv₁_osc y y₀]
    exact ⟨hv₂_lb, hv₂_ub⟩

/-- **Strong Kantorovich duality.** For any finite cost matrix `c : X → Y → ℝ` and any
nonnegative balanced distributions `μ, ν`, there exist an optimal transport plan `π` and
dual-feasible potentials `(u, v)` achieving zero duality gap:
`∑ x, u x * μ x + ∑ y, v y * ν y = ∑ x, ∑ y, c x y * π x y`. -/
theorem strong_duality (c : X → Y → ℝ) {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hbal : ∑ x, μ x = ∑ y, ν y) :
    ∃ π u v, IsOptimalPlan c μ ν π ∧ IsDualFeasible c u v ∧
      dualObj μ ν u v = transportCost c π := by
  obtain ⟨πStar, hopt⟩ := exists_optimalPlan c hμ hν hbal
  by_cases hX : IsEmpty X
  · refine ⟨πStar, 0, 0, hopt, fun x _ => (hX.false x).elim, ?_⟩
    have hM : ∑ y, ν y = 0 := by rw [← hbal]; simp
    have hν0 : ∀ y, ν y = 0 := fun y =>
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hν b).mp hM y (Finset.mem_univ y)
    simp [dualObj, transportCost, hν0]
  by_cases hY : IsEmpty Y
  · refine ⟨πStar, 0, 0, hopt, fun _ y => (hY.false y).elim, ?_⟩
    have hM : ∑ x, μ x = 0 := by rw [hbal]; simp
    have hμ0 : ∀ x, μ x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hμ a).mp hM x (Finset.mem_univ x)
    simp [dualObj, transportCost, hμ0]
  have : Nonempty X := not_isEmpty_iff.mp hX
  have : Nonempty Y := not_isEmpty_iff.mp hY
  let M : ℝ := ∑ a, ∑ b, |c a b|
  have hseq : ∀ n : ℕ, ∃ q : (X → ℝ) × (Y → ℝ),
      IsDualFeasible c q.1 q.2 ∧
      transportCost c πStar - 1 / (n + 1 : ℝ) < dualObj μ ν q.1 q.2 ∧
      (∀ x, -2 * M ≤ q.1 x ∧ q.1 x ≤ 4 * M) ∧
      (∀ y, -3 * M ≤ q.2 y ∧ q.2 y ≤ M) := by
    intro n
    have hε : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨u, v, huv, hgt⟩ := exists_dual_gt_sub_eps c hopt hε
    obtain ⟨u', v', huv', hge, hu'b, hv'b⟩ := exists_bounded_dual_ge c hμ hν hbal huv
    exact ⟨(u', v'), huv', hgt.trans_le hge, hu'b, hv'b⟩
  choose q hq_feas hq_gt hq_ub hq_vb using hseq
  let box : Set ((X → ℝ) × (Y → ℝ)) :=
    (Set.univ.pi fun _ => Set.Icc (-2 * M) (4 * M)) ×ˢ (Set.univ.pi fun _ => Set.Icc (-3 * M) M)
  have hbox_compact : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hmem_box : ∀ n, q n ∈ box := fun n =>
    ⟨fun x _ => hq_ub n x, fun y _ => hq_vb n y⟩
  obtain ⟨⟨uStar, vStar⟩, -, φ, hφ_mono, hφ_lim⟩ := hbox_compact.tendsto_subseq hmem_box
  have huv_feas : IsDualFeasible c uStar vStar := by
    intro x y
    have hcont : Continuous (fun p : (X → ℝ) × (Y → ℝ) => p.1 x + p.2 y) :=
      ((continuous_apply x).comp continuous_fst).add ((continuous_apply y).comp continuous_snd)
    exact le_of_tendsto (hcont.continuousAt.tendsto.comp hφ_lim)
      (Eventually.of_forall fun k => hq_feas (φ k) x y)
  have hdual_ge : transportCost c πStar ≤ dualObj μ ν uStar vStar := by
    have hcont : Continuous (fun p : (X → ℝ) × (Y → ℝ) => dualObj μ ν p.1 p.2) := by
      unfold dualObj
      exact (continuous_finsetSum _ fun x _ =>
        ((continuous_apply x).comp continuous_fst).mul continuous_const).add
        (continuous_finsetSum _ fun y _ =>
          ((continuous_apply y).comp continuous_snd).mul continuous_const)
    have hlim_obj : Tendsto (fun k => dualObj μ ν (q (φ k)).1 (q (φ k)).2) atTop
        (𝓝 (dualObj μ ν uStar vStar)) :=
      hcont.continuousAt.tendsto.comp hφ_lim
    have hlim_lb : Tendsto (fun k : ℕ => transportCost c πStar - 1 / ((φ k : ℝ) + 1)) atTop
        (𝓝 (transportCost c πStar)) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact hnat.comp hφ_mono.tendsto_atTop
      simpa using tendsto_const_nhds.sub h0
    exact le_of_tendsto_of_tendsto hlim_lb hlim_obj
      (Eventually.of_forall fun k => (hq_gt (φ k)).le)
  have hdual_le : dualObj μ ν uStar vStar ≤ transportCost c πStar :=
    weak_duality c hopt.1 huv_feas
  exact ⟨πStar, uStar, vStar, hopt, huv_feas, le_antisymm hdual_le hdual_ge⟩

/-- **Kantorovich's optimality criterion (general cost).** A transport plan `π` is optimal if
and only if there exist dual-feasible potentials `(u, v)` (`u x + v y ≤ c x y`) such that
`u x + v y = c x y` on the support `{(x, y) | π x y > 0}`. -/
theorem optimalPlan_iff_exists_potentials (c : X → Y → ℝ) {μ : X → ℝ} {ν : Y → ℝ}
    {π : X → Y → ℝ} (hπ : IsTransportPlan μ ν π) :
    IsOptimalPlan c μ ν π ↔
      ∃ u v, IsDualFeasible c u v ∧ ∀ x y, 0 < π x y → u x + v y = c x y := by
  constructor
  · intro hopt
    have hμ : ∀ x, 0 ≤ μ x := isTransportPlan_nonneg_left hπ
    have hν : ∀ y, 0 ≤ ν y := isTransportPlan_nonneg_right hπ
    have hbal : ∑ x, μ x = ∑ y, ν y := isTransportPlan_balanced hπ
    obtain ⟨π', u, v, hopt', huv, heq'⟩ := strong_duality c hμ hν hbal
    have hcost_eq : transportCost c π = transportCost c π' :=
      le_antisymm (hopt.2 π' hopt'.1) (hopt'.2 π hπ)
    have heq : dualObj μ ν u v = transportCost c π := heq'.trans hcost_eq.symm
    exact ⟨u, v, huv, (dualObj_eq_transportCost_iff c hπ huv).mp heq⟩
  · rintro ⟨u, v, huv, hcs⟩
    exact (complementary_slackness_suff c hπ huv hcs).1

end StrongDuality

/-! ### 5. Metric-space case: Kantorovich (1942) Theorem and Kantorovich–Rubinstein duality -/

section MetricSpace

lemma isOneLipschitz_iff_sub_le {X : Type*} [PseudoMetricSpace X] (u : X → ℝ) :
    IsOneLipschitz u ↔ ∀ x y, u x - u y ≤ dist x y := by
  constructor
  · intro hu x y
    exact (le_abs_self _).trans (hu x y)
  · intro hu x y
    rw [abs_le]
    refine ⟨?_, hu x y⟩
    have := hu y x
    rw [dist_comm] at this
    linarith

lemma isDualFeasible_neg_of_isOneLipschitz {X : Type*} [PseudoMetricSpace X] {u : X → ℝ}
    (hu : IsOneLipschitz u) :
    IsDualFeasible (dist : X → X → ℝ) u (fun y => -u y) := by
  intro x y
  have := (isOneLipschitz_iff_sub_le u).mp hu x y
  linarith

lemma dualObj_neg {X : Type*} [Fintype X] (μ ν u : X → ℝ) :
    dualObj μ ν u (fun y => -u y) = ∑ x, u x * (μ x - ν x) := by
  unfold dualObj
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- The `dist`-transform `ũ x = inf_y (dist x y - v y)` of any dual-feasible pair `(u, v)` is
1-Lipschitz and satisfies `u ≤ ũ` and `v ≤ -ũ`. -/
private lemma exists_oneLipschitz_ge_dual {X : Type*} [Finite X] [Nonempty X]
    [PseudoMetricSpace X] {u v : X → ℝ}
    (huv : IsDualFeasible (dist : X → X → ℝ) u v) :
    ∃ u' : X → ℝ, IsOneLipschitz u' ∧ (∀ x, u x ≤ u' x) ∧ (∀ y, v y ≤ -u' y) := by
  have := Fintype.ofFinite X
  let u' : X → ℝ := fun x =>
    Finset.univ.inf' Finset.univ_nonempty fun y => dist x y - v y
  refine ⟨u', ?_, ?_, ?_⟩
  · rw [isOneLipschitz_iff_sub_le]
    intro x₁ x₂
    obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun y => dist x₂ y - v y)
    have hle : u' x₁ ≤ dist x₁ y - v y := Finset.inf'_le _ (Finset.mem_univ y)
    have htri : dist x₁ y ≤ dist x₁ x₂ + dist x₂ y := dist_triangle x₁ x₂ y
    have hu2 : u' x₂ = dist x₂ y - v y := hy
    linarith
  · intro x
    exact Finset.le_inf' _ _ fun y _ => by linarith [huv x y]
  · intro y
    have hle : u' y ≤ dist y y - v y := Finset.inf'_le _ (Finset.mem_univ y)
    rw [dist_self] at hle
    linarith

variable {X : Type*} [Fintype X] [PseudoMetricSpace X]

/-- **Weak Kantorovich–Rubinstein duality.** For any 1-Lipschitz potential `u` and any
transport plan `π` between `μ` and `ν`, `∑ x, u x * (μ x - ν x) ≤ ∑ x, ∑ y, dist x y * π x y`. -/
theorem kantorovich_rubinstein_weak {μ ν : X → ℝ} {π : X → X → ℝ} {u : X → ℝ}
    (hπ : IsTransportPlan μ ν π) (hu : IsOneLipschitz u) :
    ∑ x, u x * (μ x - ν x) ≤ transportCost dist π := by
  rw [← dualObj_neg]
  exact weak_duality dist hπ (isDualFeasible_neg_of_isOneLipschitz hu)

/-- **Kantorovich's 1942 Theorem (Doklady AN SSSR 37, pp. 227–229).** On a finite
(pseudo-)metric space, a transport plan `π` between `μ` and `ν` is optimal for the distance
cost `dist` if and only if there exists a 1-Lipschitz potential `u : X → ℝ`
(`|u x - u y| ≤ dist x y`) such that `u x - u y = dist x y` whenever `π x y > 0`. -/
theorem kantorovich_1942_potential_criterion {μ ν : X → ℝ} {π : X → X → ℝ}
    (hπ : IsTransportPlan μ ν π) :
    IsOptimalPlan dist μ ν π ↔
      ∃ u : X → ℝ, IsOneLipschitz u ∧ ∀ x y, 0 < π x y → u x - u y = dist x y := by
  constructor
  · intro hopt
    by_cases hX : IsEmpty X
    · exact ⟨0, fun x => (hX.false x).elim, fun x => (hX.false x).elim⟩
    have : Nonempty X := not_isEmpty_iff.mp hX
    have hμ : ∀ x, 0 ≤ μ x := isTransportPlan_nonneg_left hπ
    have hν : ∀ y, 0 ≤ ν y := isTransportPlan_nonneg_right hπ
    obtain ⟨u, v, huv, hcs⟩ := (optimalPlan_iff_exists_potentials dist hπ).mp hopt
    obtain ⟨u', hu'lip, hu_le, hv_le⟩ := exists_oneLipschitz_ge_dual huv
    have hgap1 : dualObj μ ν u v = transportCost dist π :=
      (dualObj_eq_transportCost_iff dist hπ huv).mpr hcs
    have hle1 : dualObj μ ν u v ≤ dualObj μ ν u' (fun y => -u' y) := by
      unfold dualObj
      exact add_le_add
        (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hu_le x) (hμ x))
        (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hv_le y) (hν y))
    have hfeas' : IsDualFeasible (dist : X → X → ℝ) u' (fun y => -u' y) :=
      isDualFeasible_neg_of_isOneLipschitz hu'lip
    have hle2 : dualObj μ ν u' (fun y => -u' y) ≤ transportCost dist π :=
      weak_duality dist hπ hfeas'
    have heq' : dualObj μ ν u' (fun y => -u' y) = transportCost dist π :=
      le_antisymm hle2 (hgap1 ▸ hle1)
    have hcs' := (dualObj_eq_transportCost_iff dist hπ hfeas').mp heq'
    refine ⟨u', hu'lip, fun x y hpos => ?_⟩
    have := hcs' x y hpos
    linarith
  · rintro ⟨u, hulip, hcs⟩
    have hfeas : IsDualFeasible (dist : X → X → ℝ) u (fun y => -u y) :=
      isDualFeasible_neg_of_isOneLipschitz hulip
    refine (complementary_slackness_suff dist hπ hfeas ?_).1
    intro x y hpos
    have := hcs x y hpos
    linarith

/-- **Strong Kantorovich–Rubinstein duality.** For nonnegative balanced distributions `μ, ν`
on a finite (pseudo-)metric space, there exist an optimal transport plan `π` and a
1-Lipschitz potential `u` achieving `∑ x, u x * (μ x - ν x) = ∑ x, ∑ y, dist x y * π x y`
and `u x - u y = dist x y` on the support of `π`. -/
theorem kantorovich_rubinstein_duality {μ ν : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hbal : ∑ x, μ x = ∑ y, ν y) :
    ∃ π u, IsOptimalPlan dist μ ν π ∧ IsOneLipschitz u ∧
      (∑ x, u x * (μ x - ν x) = transportCost dist π) ∧
      (∀ x y, 0 < π x y → u x - u y = dist x y) := by
  obtain ⟨π, hopt⟩ := exists_optimalPlan (dist : X → X → ℝ) hμ hν hbal
  obtain ⟨u, hulip, hcs⟩ := (kantorovich_1942_potential_criterion hopt.1).mp hopt
  have hfeas : IsDualFeasible (dist : X → X → ℝ) u (fun y => -u y) :=
    isDualFeasible_neg_of_isOneLipschitz hulip
  have heq : dualObj μ ν u (fun y => -u y) = transportCost dist π :=
    (dualObj_eq_transportCost_iff dist hopt.1 hfeas).mpr fun x y hpos => by
      linarith [hcs x y hpos]
  rw [dualObj_neg] at heq
  exact ⟨π, u, hopt, hulip, heq, hcs⟩

/-! ### 6. Wasserstein-1 distance and its metric axioms -/

lemma wassersteinDist_eq_of_isOptimalPlan {μ ν : X → ℝ} {π : X → X → ℝ}
    (hopt : IsOptimalPlan dist μ ν π) :
    wassersteinDist μ ν = transportCost dist π := by
  unfold wassersteinDist
  apply IsLeast.csInf_eq
  refine ⟨⟨π, hopt.1, rfl⟩, ?_⟩
  rintro t ⟨π', hπ', rfl⟩
  exact hopt.2 π' hπ'

/-- **Dual representation of the Wasserstein-1 distance.** `W₁(μ, ν)` is the attained maximum
of `∑ x, u x * (μ x - ν x)` over all 1-Lipschitz potentials `u : X → ℝ`. -/
theorem wassersteinDist_isGreatest_lipschitz {μ ν : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hbal : ∑ x, μ x = ∑ y, ν y) :
    IsGreatest {t : ℝ | ∃ u : X → ℝ, IsOneLipschitz u ∧ ∑ x, u x * (μ x - ν x) = t}
      (wassersteinDist μ ν) := by
  obtain ⟨π, u, hopt, hulip, heq, -⟩ := kantorovich_rubinstein_duality hμ hν hbal
  rw [wassersteinDist_eq_of_isOptimalPlan hopt]
  refine ⟨⟨u, hulip, heq⟩, ?_⟩
  rintro t ⟨v, hvlip, rfl⟩
  exact kantorovich_rubinstein_weak hopt.1 hvlip

/-- **Nonnegativity of `W₁`.** -/
theorem wassersteinDist_nonneg {μ ν : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hbal : ∑ x, μ x = ∑ y, ν y) :
    0 ≤ wassersteinDist μ ν := by
  obtain ⟨π, hopt⟩ := exists_optimalPlan (dist : X → X → ℝ) hμ hν hbal
  rw [wassersteinDist_eq_of_isOptimalPlan hopt]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg dist_nonneg (hopt.1.1 x y)

/-- **Self-distance vanishes:** `W₁(μ, μ) = 0`. -/
theorem wassersteinDist_self {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    wassersteinDist μ μ = 0 := by
  classical
  let π : X → X → ℝ := fun x y => if x = y then μ x else 0
  have hplan : IsTransportPlan μ μ π := by
    refine ⟨fun x y => ?_, ?_, ?_⟩
    · dsimp [π]
      split_ifs
      · exact hμ x
      · exact le_rfl
    · intro x
      simp [π]
    · intro y
      simp [π]
  have hcost : transportCost dist π = 0 := by
    unfold transportCost
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    dsimp [π]
    split_ifs with h
    · subst h; simp
    · simp
  have hopt : IsOptimalPlan dist μ μ π := by
    refine ⟨hplan, fun π' hπ' => ?_⟩
    rw [hcost]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg dist_nonneg (hπ'.1 x y)
  rw [wassersteinDist_eq_of_isOptimalPlan hopt, hcost]

/-- **Symmetry of `W₁`:** `W₁(μ, ν) = W₁(ν, μ)`. -/
theorem wassersteinDist_symm {μ ν : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hbal : ∑ x, μ x = ∑ y, ν y) :
    wassersteinDist μ ν = wassersteinDist ν μ := by
  obtain ⟨π₁, hopt₁⟩ := exists_optimalPlan (dist : X → X → ℝ) hμ hν hbal
  obtain ⟨π₂, hopt₂⟩ := exists_optimalPlan (dist : X → X → ℝ) hν hμ hbal.symm
  rw [wassersteinDist_eq_of_isOptimalPlan hopt₁, wassersteinDist_eq_of_isOptimalPlan hopt₂]
  have hswap : ∀ {a b : X → ℝ} {π : X → X → ℝ},
      IsTransportPlan a b π →
      IsTransportPlan b a (fun x y => π y x) ∧
        transportCost dist (fun x y => π y x) = transportCost dist π := by
    intro a b π hπ
    refine ⟨⟨fun x y => hπ.1 y x, fun x => hπ.2.2 x, fun y => hπ.2.1 y⟩, ?_⟩
    unfold transportCost
    calc
      ∑ x, ∑ y, dist x y * π y x = ∑ y, ∑ x, dist x y * π y x := Finset.sum_comm
      _ = ∑ y, ∑ x, dist y x * π y x := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          rw [dist_comm]
  have h1 : transportCost dist π₁ ≤ transportCost dist π₂ := by
    have ⟨hp, hc⟩ := hswap hopt₂.1
    rw [← hc]
    exact hopt₁.2 _ hp
  have h2 : transportCost dist π₂ ≤ transportCost dist π₁ := by
    have ⟨hp, hc⟩ := hswap hopt₁.1
    rw [← hc]
    exact hopt₂.2 _ hp
  exact le_antisymm h1 h2

/-- **Triangle inequality for `W₁`:** `W₁(μ, ρ) ≤ W₁(μ, ν) + W₁(ν, ρ)`, proved directly from
the Kantorovich–Rubinstein 1-Lipschitz dual representation. -/
theorem wassersteinDist_triangle {μ ν ρ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x) (hρ : ∀ x, 0 ≤ ρ x)
    (hbal₁ : ∑ x, μ x = ∑ x, ν x) (hbal₂ : ∑ x, ν x = ∑ x, ρ x) :
    wassersteinDist μ ρ ≤ wassersteinDist μ ν + wassersteinDist ν ρ := by
  have hbal₁₃ : ∑ x, μ x = ∑ x, ρ x := hbal₁.trans hbal₂
  obtain ⟨⟨u, hulip, hu_eq⟩, -⟩ := wassersteinDist_isGreatest_lipschitz hμ hρ hbal₁₃
  have hle₁ := (wassersteinDist_isGreatest_lipschitz hμ hν hbal₁).2 ⟨u, hulip, rfl⟩
  have hle₂ := (wassersteinDist_isGreatest_lipschitz hν hρ hbal₂).2 ⟨u, hulip, rfl⟩
  have hsplit : ∑ x, u x * (μ x - ρ x) =
      (∑ x, u x * (μ x - ν x)) + (∑ x, u x * (ν x - ρ x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  linarith

/-- **Definiteness of `W₁` on a metric space:** `W₁(μ, ν) = 0 ↔ μ = ν`. -/
theorem wassersteinDist_eq_zero_iff {Z : Type*} [Fintype Z] [MetricSpace Z]
    {μ ν : Z → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hbal : ∑ x, μ x = ∑ y, ν y) :
    wassersteinDist μ ν = 0 ↔ μ = ν := by
  constructor
  · intro hzero
    obtain ⟨π, hopt⟩ := exists_optimalPlan (dist : Z → Z → ℝ) hμ hν hbal
    have hcost0 : transportCost dist π = 0 := by
      rw [← wassersteinDist_eq_of_isOptimalPlan hopt]
      exact hzero
    unfold transportCost at hcost0
    have hoff : ∀ x y, x ≠ y → π x y = 0 := by
      intro x y hne
      have hx : ∑ b, dist x b * π x b = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => mul_nonneg dist_nonneg (hopt.1.1 a b)).mp
          hcost0 x (Finset.mem_univ x)
      have hxy : dist x y * π x y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          mul_nonneg dist_nonneg (hopt.1.1 x b)).mp hx y (Finset.mem_univ y)
      exact (mul_eq_zero.mp hxy).resolve_left (dist_pos.mpr hne).ne'
    funext x
    have hμx : μ x = π x x := by
      rw [← hopt.1.2.1 x, Finset.sum_eq_single x]
      · intro y _ hyx; exact hoff x y hyx.symm
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    have hνx : ν x = π x x := by
      rw [← hopt.1.2.2 x, Finset.sum_eq_single x]
      · intro y _ hyx; exact hoff y x hyx
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    exact hμx.trans hνx.symm
  · rintro rfl
    exact wassersteinDist_self hμ

end MetricSpace

/-! ### 7. General compact metric spaces: Borel probability measures and Kantorovich–Rubinstein
duality -/

section BorelCompactMetric

open MeasureTheory

/-! #### 7.1 Definitions and product coupling -/

/-- A Borel coupling (transport plan) between Borel probability measures `μ` and `ν` on `X` is a
Borel probability measure `π` on `X × X` whose first and second marginals equal `μ` and `ν`. -/
def IsBorelCoupling {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (π : Measure (X × X)) : Prop :=
  IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧ π.map Prod.snd = ν

/-- The total transport cost `∫ p, dist p.1 p.2 ∂π` of a Borel measure `π` on `X × X`. -/
noncomputable def borelTransportCost {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (π : Measure (X × X)) : ℝ :=
  ∫ p : X × X, dist p.1 p.2 ∂π

/-- A Borel coupling `π` between `μ` and `ν` is optimal if it minimizes `borelTransportCost` over
all Borel couplings of `μ` and `ν`. -/
def IsOptimalBorelCoupling {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) (π : Measure (X × X)) : Prop :=
  IsBorelCoupling μ ν π ∧
    ∀ π', IsBorelCoupling μ ν π' → borelTransportCost π ≤ borelTransportCost π'

/-- The Wasserstein-1 distance between Borel probability measures `μ, ν` on `X`, defined as the
infimum of `borelTransportCost π` over all Borel couplings `π` of `μ` and `ν`. -/
noncomputable def borelWasserstein {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  sInf {t : ℝ | ∃ π : Measure (X × X), IsBorelCoupling μ ν π ∧ borelTransportCost π = t}

/-- The Kantorovich–Rubinstein dual supremum over 1-Lipschitz functions `f : X → ℝ`:
`sup { ∫ f dμ - ∫ f dν | LipschitzWith 1 f }`. -/
noncomputable def krDual {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  sSup {t : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) = t}

/-- The set of Borel couplings between `μ` and `ν` viewed as a subset of
`ProbabilityMeasure (X × X)`. -/
def borelCouplings {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : Set (ProbabilityMeasure (X × X)) :=
  {π | (π : Measure (X × X)).map Prod.fst = μ ∧ (π : Measure (X × X)).map Prod.snd = ν}

/-- The product measure `μ.prod ν` is always a valid Borel coupling of two probability measures
`μ` and `ν`. -/
theorem prod_isBorelCoupling {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsBorelCoupling μ ν (μ.prod ν) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · rw [Measure.map_snd_prod, measure_univ, one_smul]

/-! #### 7.2 Weak duality, weak-* compactness of couplings, and existence of optimal plans -/

section CompactMetric

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private lemma nonempty_of_isProbabilityMeasure (μ : Measure X) [IsProbabilityMeasure μ] :
    Nonempty X := by
  by_contra h
  have : IsEmpty X := not_nonempty_iff.mp h
  have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), measure_empty] at h1
  exact zero_ne_one h1

private lemma lipschitzWith_one_iff_isOneLipschitz {Z : Type*} [PseudoMetricSpace Z]
    (f : Z → ℝ) : LipschitzWith 1 f ↔ IsOneLipschitz f := by
  rw [lipschitzWith_iff_dist_le_mul]
  simp [IsOneLipschitz, Real.dist_eq]

private lemma integrable_of_continuous {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {g : Y → ℝ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma integral_sub_marginals {μ ν : Measure X} {π : Measure (X × X)}
    (hπ : IsBorelCoupling μ ν π) {f : X → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) = ∫ p : X × X, (f p.1 - f p.2) ∂π := by
  have : IsProbabilityMeasure π := hπ.1
  have h1 : ∫ x, f x ∂μ = ∫ p : X × X, f p.1 ∂π := by
    rw [← hπ.2.1]
    exact integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable
  have h2 : ∫ x, f x ∂ν = ∫ p : X × X, f p.2 ∂π := by
    rw [← hπ.2.2]
    exact integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable
  rw [h1, h2]
  exact (integral_sub (integrable_of_continuous (hf.comp continuous_fst))
    (integrable_of_continuous (hf.comp continuous_snd))).symm

/-- **Weak Kantorovich–Rubinstein duality on a compact metric space.** For any Borel coupling `π`
of `μ` and `ν` and any 1-Lipschitz function `f : X → ℝ`,
`∫ f dμ - ∫ f dν ≤ ∫ dist(x, y) dπ(x, y)`. -/
theorem borel_kantorovich_rubinstein_weak {μ ν : Measure X}
    {π : Measure (X × X)} {f : X → ℝ}
    (hπ : IsBorelCoupling μ ν π) (hf : LipschitzWith 1 f) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) ≤ borelTransportCost π := by
  have : IsProbabilityMeasure π := hπ.1
  rw [integral_sub_marginals hπ hf.continuous]
  unfold borelTransportCost
  refine integral_mono
    (integrable_of_continuous ((hf.continuous.comp continuous_fst).sub
      (hf.continuous.comp continuous_snd)))
    (integrable_of_continuous continuous_dist) fun p => ?_
  have hlip := (lipschitzWith_one_iff_isOneLipschitz f).mp hf p.1 p.2
  exact (le_abs_self _).trans hlip

/-- The Kantorovich–Rubinstein dual supremum is always bounded above by the Wasserstein-1
distance: `krDual μ ν ≤ borelWasserstein μ ν`. -/
theorem krDual_le_borelWasserstein (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    krDual μ ν ≤ borelWasserstein μ ν := by
  unfold krDual borelWasserstein
  have h0lip : LipschitzWith 1 (0 : X → ℝ) :=
    (lipschitzWith_one_iff_isOneLipschitz (0 : X → ℝ)).mpr fun _ _ => by simp
  have hdual_ne : {t : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
      (∫ x, f x ∂μ) - (∫ x, f x ∂ν) = t}.Nonempty :=
    ⟨0, 0, h0lip, by simp⟩
  have hprimal_ne : {t : ℝ | ∃ π : Measure (X × X),
      IsBorelCoupling μ ν π ∧ borelTransportCost π = t}.Nonempty :=
    ⟨borelTransportCost (μ.prod ν), μ.prod ν, prod_isBorelCoupling μ ν, rfl⟩
  refine csSup_le hdual_ne ?_
  rintro t ⟨f, hf, rfl⟩
  refine le_csInf hprimal_ne ?_
  rintro s ⟨π, hπ, rfl⟩
  exact borel_kantorovich_rubinstein_weak hπ hf

/-- **Weak-* compactness of the set of Borel couplings.** On a compact metric space `X`, the set
of probability couplings with prescribed marginals `μ` and `ν` is compact in the weak topology on
`ProbabilityMeasure (X × X)`. -/
theorem isCompact_borelCouplings (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCompact (borelCouplings μ ν) := by
  let μp : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  let νp : ProbabilityMeasure X := ⟨ν, inferInstance⟩
  have hset : borelCouplings μ ν =
      (fun π : ProbabilityMeasure (X × X) => π.map Prod.fst) ⁻¹' {μp} ∩
        (fun π : ProbabilityMeasure (X × X) => π.map Prod.snd) ⁻¹' {νp} := by
    ext π
    simp only [borelCouplings, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Subtype.ext (by simpa [ProbabilityMeasure.toMeasure_map, μp] using h1),
        Subtype.ext (by simpa [ProbabilityMeasure.toMeasure_map, νp] using h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa [ProbabilityMeasure.toMeasure_map, μp] using congrArg Subtype.val h1,
        by simpa [ProbabilityMeasure.toMeasure_map, νp] using congrArg Subtype.val h2⟩
  rw [hset]
  have hclosed : IsClosed
      ((fun π : ProbabilityMeasure (X × X) => π.map Prod.fst) ⁻¹' {μp} ∩
        (fun π : ProbabilityMeasure (X × X) => π.map Prod.snd) ⁻¹' {νp}) :=
    (isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_fst)).inter
      (isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_snd))
  exact hclosed.isCompact

private noncomputable def distBCF (X : Type*) [MetricSpace X] [CompactSpace X] :
    BoundedContinuousFunction (X × X) ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun p => dist p.1 p.2, continuous_dist⟩

private lemma continuous_borelTransportCost :
    Continuous (fun π : ProbabilityMeasure (X × X) =>
      borelTransportCost (π : Measure (X × X))) := by
  simpa [borelTransportCost, distBCF] using
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (distBCF X))

/-- **Existence of an optimal Borel coupling.** Any two Borel probability measures `μ, ν` on a
compact metric space admit a Borel coupling minimizing the transport cost
`∫ dist(x, y) dπ(x, y)`. -/
theorem exists_optimal_borelCoupling (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π : Measure (X × X), IsOptimalBorelCoupling μ ν π := by
  have hcomp : IsCompact (borelCouplings μ ν) := isCompact_borelCouplings μ ν
  have hne : (borelCouplings μ ν).Nonempty := by
    have hprod := prod_isBorelCoupling μ ν
    exact ⟨⟨μ.prod ν, hprod.1⟩, hprod.2.1, hprod.2.2⟩
  obtain ⟨πStar, hπStar_mem, hπStar_min⟩ :=
    hcomp.exists_isMinOn hne continuous_borelTransportCost.continuousOn
  refine ⟨(πStar : Measure (X × X)), ⟨πStar.prop, hπStar_mem.1, hπStar_mem.2⟩,
    fun π' hπ' => ?_⟩
  exact hπStar_min (⟨hπ'.2.1, hπ'.2.2⟩ :
    (⟨π', hπ'.1⟩ : ProbabilityMeasure (X × X)) ∈ borelCouplings μ ν)

omit [CompactSpace X] [BorelSpace X] in
lemma borelWasserstein_eq_of_isOptimalBorelCoupling {μ ν : Measure X} {π : Measure (X × X)}
    (hopt : IsOptimalBorelCoupling μ ν π) :
    borelWasserstein μ ν = borelTransportCost π := by
  unfold borelWasserstein
  apply IsLeast.csInf_eq
  refine ⟨⟨π, hopt.1, rfl⟩, ?_⟩
  rintro t ⟨π', hπ', rfl⟩
  exact hopt.2 π' hπ'

/-! #### 7.3 Finite `ε`-net quantization and McShane–Whitney extension -/

/-- Given `ε > 0` on a compact metric space `X`, there exist a finite nonempty subset
`s : Finset X` and a measurable quantization map `q : X → ↥s` moving every point by `< ε`. -/
private lemma exists_measurable_eps_quantizer [Nonempty X] {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset X) (q : X → ↥s), Measurable q ∧ ∀ x : X, dist x (q x : X) < ε := by
  classical
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, Metric.ball x ε := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hε⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X => Metric.ball x ε)
    (fun _ => Metric.isOpen_ball) hcov
  have hxs : ∀ x : X, ∃ y ∈ s, dist x y < ε := by
    intro x
    have hx := hs (Set.mem_univ x)
    simp only [Set.mem_iUnion, Metric.mem_ball] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨y, hy, hxy⟩
  let e : ↥s ≃ Fin s.card := s.equivFin
  let pts : Fin s.card → X := fun i => (e.symm i : X)
  have hcover_fin : ∀ x : X, (Finset.univ.filter fun i : Fin s.card =>
      x ∈ Metric.ball (pts i) ε).Nonempty := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hxs x
    refine ⟨e ⟨y, hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [pts, Metric.mem_ball] using hxy
  let qFin : X → Fin s.card := fun x =>
    (Finset.univ.filter fun i : Fin s.card => x ∈ Metric.ball (pts i) ε).min' (hcover_fin x)
  have hqFin_pre : ∀ i : Fin s.card,
      qFin ⁻¹' {i} =
        Metric.ball (pts i) ε \ ⋃ (j : Fin s.card) (_ : j < i), Metric.ball (pts j) ε := by
    intro i
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_iUnion, not_exists]
    let Sx : Finset (Fin s.card) :=
      Finset.univ.filter fun k : Fin s.card => x ∈ Metric.ball (pts k) ε
    constructor
    · intro h
      have hmem : qFin x ∈ Sx := Finset.min'_mem Sx (hcover_fin x)
      rw [h] at hmem
      have hmem' := (Finset.mem_filter.mp hmem).2
      refine ⟨hmem', fun j hj hxj => ?_⟩
      have hjmem : j ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
      have hle : qFin x ≤ j := Finset.min'_le Sx j hjmem
      rw [h] at hle
      exact not_lt_of_ge hle hj
    · rintro ⟨hxi, hno⟩
      have hmem : i ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
      have hle1 : qFin x ≤ i := Finset.min'_le Sx i hmem
      have hle2 : i ≤ qFin x := by
        by_contra hlt
        push Not at hlt
        have hqmem : qFin x ∈ Sx := Finset.min'_mem Sx (hcover_fin x)
        exact hno (qFin x) hlt (Finset.mem_filter.mp hqmem).2
      exact le_antisymm hle1 hle2
  have hqFin_meas : Measurable qFin := by
    refine measurable_to_countable' fun i => ?_
    rw [hqFin_pre i]
    exact Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
        Metric.isOpen_ball.measurableSet)
  let q : X → ↥s := fun x => e.symm (qFin x)
  have hq_meas : Measurable q := (measurable_of_countable e.symm).comp hqFin_meas
  refine ⟨s, q, hq_meas, fun x => ?_⟩
  have hmem := Finset.min'_mem _ (hcover_fin x)
  rw [Finset.mem_filter, Metric.mem_ball] at hmem
  exact hmem.2

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- McShane–Whitney 1-Lipschitz extension of a 1-Lipschitz function from a finite nonempty
subset `s : Finset X` to all of `X`. -/
private lemma exists_mcshane_extension {s : Finset X} (hs : s.Nonempty)
    {u : ↥s → ℝ} (hu : IsOneLipschitz u) :
    ∃ U : X → ℝ, LipschitzWith 1 U ∧ ∀ a : ↥s, U (a : X) = u a := by
  have : Nonempty ↥s := hs.to_subtype
  let U : X → ℝ := fun x =>
    Finset.univ.inf' Finset.univ_nonempty fun a : ↥s => u a + dist x (a : X)
  have hU_lip : IsOneLipschitz U := by
    rw [isOneLipschitz_iff_sub_le]
    intro x y
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a : ↥s => u a + dist y (a : X))
    have hle : U x ≤ u a + dist x (a : X) := Finset.inf'_le _ (Finset.mem_univ a)
    have htri : dist x (a : X) ≤ dist x y + dist y (a : X) := dist_triangle x y (a : X)
    have hUy : U y = u a + dist y (a : X) := ha
    linarith
  refine ⟨U, (lipschitzWith_one_iff_isOneLipschitz U).mpr hU_lip, fun a => ?_⟩
  apply le_antisymm
  · have hle : U (a : X) ≤ u a + dist (a : X) (a : X) := Finset.inf'_le _ (Finset.mem_univ a)
    simpa using hle
  · refine Finset.le_inf' _ _ fun b _ => ?_
    have hba := (isOneLipschitz_iff_sub_le u).mp hu a b
    have hdist : dist a b = dist (a : X) (b : X) := rfl
    linarith

omit [CompactSpace X] in
/-- For a measurable quantizer `q : X → ↥s`, the integral of `g (q x)` against `μ` equals the
weighted finite sum `∑ a : ↥s, (μ (q ⁻¹' {a})).toReal * g a`. -/
private lemma integral_comp_quantizer {s : Finset X} {q : X → ↥s} (hq : Measurable q)
    (μ : Measure X) [IsProbabilityMeasure μ] (g : X → ℝ) :
    ∫ x, g (q x : X) ∂μ = ∑ a : ↥s, (μ (q ⁻¹' {a})).toReal * g (a : X) := by
  have hsum : (fun x : X => g (q x : X)) =
      fun x : X => ∑ a : ↥s, (q ⁻¹' {a}).indicator (fun _ => g (a : X)) x := by
    funext x
    symm
    rw [Finset.sum_eq_single (q x)]
    · simp [Set.indicator_of_mem]
    · intro a _ ha
      exact Set.indicator_of_notMem (by simp [Ne.symm ha]) _
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hma : MeasurableSet (q ⁻¹' ({a} : Set ↥s)) := hq (measurableSet_singleton a)
    rw [integral_indicator_const _ hma, smul_eq_mul, Measure.real]
  · intro a _
    exact (integrable_const _).indicator (hq (measurableSet_singleton a))

/-- Single-step finite `ε`-net approximation: for every `ε > 0`, there exists a discrete atomic
probability measure `P` on `X × X` whose marginals are `ε`-close in integral to `μ` and `ν` (for
every continuous function, via the quantizer `q`) and whose transport cost is at most
`krDual μ ν + 2 * ε`. -/
private lemma exists_eps_approx_coupling (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : ProbabilityMeasure (X × X)) (s : Finset X) (q : X → ↥s),
      Measurable q ∧
      (∀ x : X, dist x (q x : X) < ε) ∧
      (∀ g : X → ℝ, Continuous g →
        ∫ x, g x ∂((P : Measure (X × X)).map Prod.fst) = ∫ x, g (q x : X) ∂μ) ∧
      (∀ g : X → ℝ, Continuous g →
        ∫ x, g x ∂((P : Measure (X × X)).map Prod.snd) = ∫ x, g (q x : X) ∂ν) ∧
      borelTransportCost (P : Measure (X × X)) ≤ krDual μ ν + 2 * ε := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨s, q, hq_meas, hq_dist⟩ := exists_measurable_eps_quantizer (X := X) hε
  have hs_ne : s.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨(q x : X), (q x).2⟩
  let wμ : ↥s → ℝ := fun a => (μ (q ⁻¹' {a})).toReal
  let wν : ↥s → ℝ := fun a => (ν (q ⁻¹' {a})).toReal
  have hwμ_nonneg : ∀ a : ↥s, 0 ≤ wμ a := fun _ => ENNReal.toReal_nonneg
  have hwν_nonneg : ∀ a : ↥s, 0 ≤ wν a := fun _ => ENNReal.toReal_nonneg
  have hsum_wμ : ∑ a : ↥s, wμ a = 1 := by
    have h := integral_comp_quantizer hq_meas μ (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h
    exact h.symm
  have hsum_wν : ∑ a : ↥s, wν a = 1 := by
    have h := integral_comp_quantizer hq_meas ν (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h
    exact h.symm
  have hbal : ∑ a : ↥s, wμ a = ∑ a : ↥s, wν a := hsum_wμ.trans hsum_wν.symm
  obtain ⟨πf, uf, hoptf, huf_lip, heqf, -⟩ :=
    kantorovich_rubinstein_duality hwμ_nonneg hwν_nonneg hbal
  obtain ⟨U, hU_lip, hU_eq⟩ := exists_mcshane_extension hs_ne huf_lip
  let Pm : Measure (X × X) :=
    ∑ a : ↥s, ∑ b : ↥s, ENNReal.ofReal (πf a b) • Measure.dirac ((a : X), (b : X))
  have hPm_prob : IsProbabilityMeasure Pm := by
    constructor
    simp only [Pm, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    have h1 : ∀ a : ↥s,
        ∑ b : ↥s, ENNReal.ofReal (πf a b) = ENNReal.ofReal (∑ b : ↥s, πf a b) := fun a =>
      (ENNReal.ofReal_sum_of_nonneg fun b _ => hoptf.1.1 a b).symm
    simp_rw [h1, hoptf.1.2.1]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hwμ_nonneg a, hsum_wμ, ENNReal.ofReal_one]
  let P : ProbabilityMeasure (X × X) := ⟨Pm, hPm_prob⟩
  have hfst : Pm.map Prod.fst = ∑ a : ↥s, ENNReal.ofReal (wμ a) • Measure.dirac (a : X) := by
    unfold Pm
    rw [Measure.map_finset_sum measurable_fst.aemeasurable]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Measure.map_finset_sum measurable_fst.aemeasurable]
    have hterm : ∀ b : ↥s,
        Measure.map Prod.fst (ENNReal.ofReal (πf a b) • Measure.dirac ((a : X), (b : X))) =
          ENNReal.ofReal (πf a b) • Measure.dirac (a : X) := fun b => by
      rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac]
    simp_rw [hterm, ← Finset.sum_smul,
      ← ENNReal.ofReal_sum_of_nonneg fun b _ => hoptf.1.1 a b, hoptf.1.2.1 a]
  have hsnd : Pm.map Prod.snd = ∑ b : ↥s, ENNReal.ofReal (wν b) • Measure.dirac (b : X) := by
    unfold Pm
    rw [Measure.map_finset_sum measurable_snd.aemeasurable]
    simp_rw [Measure.map_finset_sum measurable_snd.aemeasurable]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hterm : ∀ a : ↥s,
        Measure.map Prod.snd (ENNReal.ofReal (πf a b) • Measure.dirac ((a : X), (b : X))) =
          ENNReal.ofReal (πf a b) • Measure.dirac (b : X) := fun a => by
      rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac]
    simp_rw [hterm, ← Finset.sum_smul,
      ← ENNReal.ofReal_sum_of_nonneg fun a _ => hoptf.1.1 a b, hoptf.1.2.2 b]
  have hint_fst : ∀ g : X → ℝ, Continuous g →
      ∫ x, g x ∂(Pm.map Prod.fst) = ∫ x, g (q x : X) ∂μ := by
    intro g hg
    rw [hfst, integral_finsetSum_measure (fun a _ => by
      have : IsFiniteMeasure (ENNReal.ofReal (wμ a) • Measure.dirac (a : X)) :=
        ⟨by simp [ENNReal.ofReal_lt_top]⟩
      exact integrable_of_continuous hg)]
    rw [integral_comp_quantizer hq_meas μ g]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hwμ_nonneg a), smul_eq_mul]
  have hint_snd : ∀ g : X → ℝ, Continuous g →
      ∫ x, g x ∂(Pm.map Prod.snd) = ∫ x, g (q x : X) ∂ν := by
    intro g hg
    rw [hsnd, integral_finsetSum_measure (fun b _ => by
      have : IsFiniteMeasure (ENNReal.ofReal (wν b) • Measure.dirac (b : X)) :=
        ⟨by simp [ENNReal.ofReal_lt_top]⟩
      exact integrable_of_continuous hg)]
    rw [integral_comp_quantizer hq_meas ν g]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hwν_nonneg b), smul_eq_mul]
  have hcost_eq : borelTransportCost Pm = transportCost dist πf := by
    unfold borelTransportCost Pm transportCost
    rw [integral_finsetSum_measure (fun a _ => by
      have : IsFiniteMeasure
          (∑ b : ↥s, ENNReal.ofReal (πf a b) • Measure.dirac ((a : X), (b : X))) := by
        constructor
        simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
        exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
      exact integrable_of_continuous continuous_dist)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum_measure (fun b _ => by
      have : IsFiniteMeasure (ENNReal.ofReal (πf a b) • Measure.dirac ((a : X), (b : X))) :=
        ⟨by simp [ENNReal.ofReal_lt_top]⟩
      exact integrable_of_continuous continuous_dist)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hoptf.1.1 a b), smul_eq_mul,
      mul_comm]
    rfl
  have hU_approx_μ : ∫ x, U (q x : X) ∂μ - ∫ x, U x ∂μ ≤ ε := by
    have hUq_int : Integrable (fun x => U (q x : X)) μ := by
      have hsum : (fun x : X => U (q x : X)) =
          fun x : X => ∑ a : ↥s, (q ⁻¹' {a}).indicator (fun _ => U (a : X)) x := by
        funext x; symm
        rw [Finset.sum_eq_single (q x)]
        · simp [Set.indicator_of_mem]
        · intro a _ ha; exact Set.indicator_of_notMem (by simp [Ne.symm ha]) _
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]
      exact integrable_finsetSum _ fun a _ =>
        (integrable_const _).indicator (hq_meas (measurableSet_singleton a))
    rw [← integral_sub hUq_int (integrable_of_continuous hU_lip.continuous)]
    calc
      ∫ x, (U (q x : X) - U x) ∂μ ≤ ∫ _ : X, ε ∂μ := by
        refine integral_mono (hUq_int.sub (integrable_of_continuous hU_lip.continuous))
          (integrable_const ε) fun x => ?_
        have hlip := (lipschitzWith_one_iff_isOneLipschitz U).mp hU_lip (q x : X) x
        have h1 : U (q x : X) - U x ≤ dist (q x : X) x := (le_abs_self _).trans hlip
        rw [dist_comm] at h1
        exact h1.trans (hq_dist x).le
      _ = ε := by simp
  have hU_approx_ν : ∫ x, U x ∂ν - ∫ x, U (q x : X) ∂ν ≤ ε := by
    have hUq_int : Integrable (fun x => U (q x : X)) ν := by
      have hsum : (fun x : X => U (q x : X)) =
          fun x : X => ∑ a : ↥s, (q ⁻¹' {a}).indicator (fun _ => U (a : X)) x := by
        funext x; symm
        rw [Finset.sum_eq_single (q x)]
        · simp [Set.indicator_of_mem]
        · intro a _ ha; exact Set.indicator_of_notMem (by simp [Ne.symm ha]) _
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]
      exact integrable_finsetSum _ fun a _ =>
        (integrable_const _).indicator (hq_meas (measurableSet_singleton a))
    rw [← integral_sub (integrable_of_continuous hU_lip.continuous) hUq_int]
    calc
      ∫ x, (U x - U (q x : X)) ∂ν ≤ ∫ _ : X, ε ∂ν := by
        refine integral_mono ((integrable_of_continuous hU_lip.continuous).sub hUq_int)
          (integrable_const ε) fun x => ?_
        have hlip := (lipschitzWith_one_iff_isOneLipschitz U).mp hU_lip x (q x : X)
        exact ((le_abs_self _).trans hlip).trans (hq_dist x).le
      _ = ε := by simp
  have hU_dual_eq :
      (∫ x, U (q x : X) ∂μ) - (∫ x, U (q x : X) ∂ν) = transportCost dist πf := by
    rw [integral_comp_quantizer hq_meas μ U, integral_comp_quantizer hq_meas ν U, ← heqf,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hU_eq a]
    ring
  have hU_le_krDual : (∫ x, U x ∂μ) - (∫ x, U x ∂ν) ≤ krDual μ ν := by
    unfold krDual
    refine le_csSup ?_ ⟨U, hU_lip, rfl⟩
    refine ⟨borelTransportCost (μ.prod ν), ?_⟩
    rintro t ⟨f, hf, rfl⟩
    exact borel_kantorovich_rubinstein_weak (prod_isBorelCoupling μ ν) hf
  refine ⟨P, s, q, hq_meas, hq_dist, hint_fst, hint_snd, ?_⟩
  change borelTransportCost Pm ≤ krDual μ ν + 2 * ε
  linarith

/-! #### 7.4 Arzelà–Ascoli compactness of normalized 1-Lipschitz potentials and strong duality -/

omit [MeasurableSpace X] [BorelSpace X] in
/-- The set of 1-Lipschitz continuous functions vanishing at a basepoint `x₀` is compact in
`C(X, ℝ)` by Arzelà–Ascoli. -/
private lemma isCompact_oneLipschitz_zero (x₀ : X) :
    IsCompact {f : C(X, ℝ) | LipschitzWith 1 f ∧ f x₀ = 0} := by
  let S : Set C(X, ℝ) := {f | LipschitzWith 1 f ∧ f x₀ = 0}
  refine ArzelaAscoli.isCompact_of_equicontinuous S ?_ ?_
  · let D : ℝ := Metric.diam (Set.univ : Set X)
    have hD_sub : ContinuousMap.toFun '' S ⊆ Set.univ.pi fun _ : X => Set.Icc (-D) D := by
      rintro _ ⟨f, ⟨hflip, hfx₀⟩, rfl⟩ x _
      have h1 : |f x| ≤ dist x x₀ := by
        simpa [hfx₀] using (lipschitzWith_one_iff_isOneLipschitz f).mp hflip x x₀
      have h2 : dist x x₀ ≤ D :=
        Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ x₀)
      exact abs_le.mp (h1.trans h2)
    have hclosed : IsClosed (ContinuousMap.toFun '' S) := by
      have heq : ContinuousMap.toFun '' S =
          (⋂ x : X, ⋂ y : X, {g : X → ℝ | |g x - g y| ≤ dist x y}) ∩
            {g : X → ℝ | g x₀ = 0} := by
        ext g
        simp only [Set.mem_image, S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨f, ⟨hflip, hfx₀⟩, rfl⟩
          exact ⟨fun x y => (lipschitzWith_one_iff_isOneLipschitz f).mp hflip x y, hfx₀⟩
        · rintro ⟨hlip, hgx₀⟩
          have hlip' : LipschitzWith 1 g := (lipschitzWith_one_iff_isOneLipschitz g).mpr hlip
          exact ⟨⟨g, hlip'.continuous⟩, ⟨hlip', hgx₀⟩, rfl⟩
      rw [heq]
      refine (isClosed_iInter fun x => isClosed_iInter fun y => ?_).inter ?_
      · exact isClosed_le ((continuous_apply x).sub (continuous_apply y)).abs continuous_const
      · exact isClosed_eq (continuous_apply x₀) continuous_const
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hD_sub
  · refine UniformEquicontinuous.equicontinuous ?_
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨ε, hε, fun x y hxy ⟨f, hflip, _⟩ => ?_⟩
    have h := (lipschitzWith_iff_dist_le_mul.mp hflip) x y
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans_lt hxy

/-- **Strong Kantorovich–Rubinstein duality on a general compact metric space.** For any Borel
probability measures `μ, ν` on a compact metric space `X`, `borelWasserstein μ ν = krDual μ ν`
and the dual supremum is attained by a 1-Lipschitz potential `u : X → ℝ`. -/
theorem borel_kantorovich_rubinstein_duality (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    borelWasserstein μ ν = krDual μ ν ∧
      ∃ u : X → ℝ, LipschitzWith 1 u ∧
        (∫ x, u x ∂μ) - (∫ x, u x ∂ν) = borelWasserstein μ ν := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let μp : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  let νp : ProbabilityMeasure X := ⟨ν, inferInstance⟩
  -- Step 1: Build the `1 / (n + 1)`-quantized couplings and pass to a weak-* cluster point.
  have hseq : ∀ n : ℕ, ∃ (P : ProbabilityMeasure (X × X)) (s : Finset X) (q : X → ↥s),
      Measurable q ∧
      (∀ x : X, dist x (q x : X) < 1 / ((n : ℝ) + 1)) ∧
      (∀ g : X → ℝ, Continuous g →
        ∫ x, g x ∂((P : Measure (X × X)).map Prod.fst) = ∫ x, g (q x : X) ∂μ) ∧
      (∀ g : X → ℝ, Continuous g →
        ∫ x, g x ∂((P : Measure (X × X)).map Prod.snd) = ∫ x, g (q x : X) ∂ν) ∧
      borelTransportCost (P : Measure (X × X)) ≤ krDual μ ν + 2 / ((n : ℝ) + 1) := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨P, s, q, hqm, hqd, hfst, hsnd, hcost⟩ := exists_eps_approx_coupling μ ν hε
    refine ⟨P, s, q, hqm, hqd, hfst, hsnd, ?_⟩
    rw [mul_one_div] at hcost
    exact hcost
  choose P s q hqm hqd hfst hsnd hcost using hseq
  -- Step 2: Show the marginals `(P n).map Prod.fst` and `(P n).map Prod.snd` converge weakly.
  have htend_marginal : ∀ (ρp : ProbabilityMeasure X) (proj : X × X → X)
      (f_int : ∀ (n : ℕ) (g : X → ℝ), Continuous g →
        ∫ x, g x ∂((P n : Measure (X × X)).map proj) =
          ∫ x, g (q n x : X) ∂(ρp : Measure X)),
      Tendsto (fun n => (P n).map proj) atTop (𝓝 ρp) := by
    intro ρp proj f_int
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
    rw [Metric.uniformContinuous_iff] at huc
    obtain ⟨η, hη, hηg⟩ := huc (δ / 2) (half_pos hδ)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun n hn => ?_⟩
    have hεlt : 1 / ((n : ℝ) + 1) < η := by
      calc
        1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        _ < η := hN
    have hmap : ∫ x, g x ∂(((P n).map proj : ProbabilityMeasure X) : Measure X) =
        ∫ x, g (q n x : X) ∂(ρp : Measure X) := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact f_int n g g.continuous
    rw [hmap, Real.dist_eq]
    have hgq_int : Integrable (fun x => g (q n x : X)) (ρp : Measure X) := by
      have hsum : (fun x : X => g (q n x : X)) =
          fun x : X => ∑ a : ↥(s n), (q n ⁻¹' {a}).indicator (fun _ => g (a : X)) x := by
        funext x; symm
        rw [Finset.sum_eq_single (q n x)]
        · simp [Set.indicator_of_mem]
        · intro a _ ha; exact Set.indicator_of_notMem (by simp [Ne.symm ha]) _
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]
      exact integrable_finsetSum _ fun a _ =>
        (integrable_const _).indicator (hqm n (measurableSet_singleton a))
    rw [← integral_sub hgq_int (integrable_of_continuous g.continuous)]
    have hle : |∫ x, (g (q n x : X) - g x) ∂(ρp : Measure X)| ≤ δ / 2 := by
      calc
        |∫ x, (g (q n x : X) - g x) ∂(ρp : Measure X)|
            ≤ ∫ x, |g (q n x : X) - g x| ∂(ρp : Measure X) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : X, (δ / 2) ∂(ρp : Measure X) := by
            refine integral_mono
              (hgq_int.sub (integrable_of_continuous g.continuous)).abs
              (integrable_const _) fun x => ?_
            have hd : dist (q n x : X) x < η := by
              rw [dist_comm]; exact (hqd n x).trans hεlt
            exact (hηg hd).le
        _ = δ / 2 := by simp
    linarith
  have htend_fst : Tendsto (fun n => (P n).map Prod.fst) atTop (𝓝 μp) :=
    htend_marginal μp Prod.fst hfst
  have htend_snd : Tendsto (fun n => (P n).map Prod.snd) atTop (𝓝 νp) :=
    htend_marginal νp Prod.snd hsnd
  -- Step 3: Extract a weak-* cluster point `PStar` in compact `ProbabilityMeasure (X × X)`.
  have hcp_ex : ∃ PStar ∈ (Set.univ : Set (ProbabilityMeasure (X × X))),
      ClusterPt PStar (Filter.map P atTop) :=
    isCompact_univ (f := Filter.map P atTop) (by simp)
  obtain ⟨PStar, -, hcp⟩ := hcp_ex
  let l : Filter (ProbabilityMeasure (X × X)) := 𝓝 PStar ⊓ Filter.map P atTop
  have hl_ne : l.NeBot := hcp
  have hPStar_fst : (PStar : Measure (X × X)).map Prod.fst = μ := by
    have h1 : Tendsto (fun π : ProbabilityMeasure (X × X) => π.map Prod.fst) l
        (𝓝 (PStar.map Prod.fst)) :=
      (ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.mono_left
        inf_le_left
    have h2 : Tendsto (fun π : ProbabilityMeasure (X × X) => π.map Prod.fst) l (𝓝 μp) :=
      (show Tendsto (fun π : ProbabilityMeasure (X × X) => π.map Prod.fst)
          (Filter.map P atTop) (𝓝 μp) by
        rw [tendsto_map'_iff]; exact htend_fst).mono_left inf_le_right
    have heq : PStar.map Prod.fst = μp := tendsto_nhds_unique h1 h2
    simpa [ProbabilityMeasure.toMeasure_map, μp] using congrArg Subtype.val heq
  have hPStar_snd : (PStar : Measure (X × X)).map Prod.snd = ν := by
    have h1 : Tendsto (fun π : ProbabilityMeasure (X × X) => π.map Prod.snd) l
        (𝓝 (PStar.map Prod.snd)) :=
      (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.mono_left
        inf_le_left
    have h2 : Tendsto (fun π : ProbabilityMeasure (X × X) => π.map Prod.snd) l (𝓝 νp) :=
      (show Tendsto (fun π : ProbabilityMeasure (X × X) => π.map Prod.snd)
          (Filter.map P atTop) (𝓝 νp) by
        rw [tendsto_map'_iff]; exact htend_snd).mono_left inf_le_right
    have heq : PStar.map Prod.snd = νp := tendsto_nhds_unique h1 h2
    simpa [ProbabilityMeasure.toMeasure_map, νp] using congrArg Subtype.val heq
  have hPStar_coup : IsBorelCoupling μ ν (PStar : Measure (X × X)) :=
    ⟨PStar.prop, hPStar_fst, hPStar_snd⟩
  have hcost_le : borelTransportCost (PStar : Measure (X × X)) ≤ krDual μ ν := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hlim : Tendsto (fun π : ProbabilityMeasure (X × X) =>
        borelTransportCost (π : Measure (X × X))) l
        (𝓝 (borelTransportCost (PStar : Measure (X × X)))) :=
      continuous_borelTransportCost.continuousAt.tendsto.mono_left inf_le_left
    have hev_nat : ∀ᶠ n : ℕ in atTop,
        borelTransportCost (P n : Measure (X × X)) ≤ krDual μ ν + δ := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have h2 : 2 / ((n : ℝ) + 1) ≤ δ := by
        have : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
        linarith
      exact (hcost n).trans (by linarith)
    have hev : ∀ᶠ π : ProbabilityMeasure (X × X) in l,
        borelTransportCost (π : Measure (X × X)) ≤ krDual μ ν + δ :=
      Filter.mem_inf_of_right (Filter.eventually_map.mpr hev_nat)
    exact le_of_tendsto hlim hev
  have hW_le : borelWasserstein μ ν ≤ borelTransportCost (PStar : Measure (X × X)) := by
    unfold borelWasserstein
    refine csInf_le ⟨0, ?_⟩ ⟨(PStar : Measure (X × X)), hPStar_coup, rfl⟩
    rintro t ⟨π, _, rfl⟩
    exact integral_nonneg fun _ => dist_nonneg
  have hduality : borelWasserstein μ ν = krDual μ ν :=
    le_antisymm (hW_le.trans hcost_le) (krDual_le_borelWasserstein μ ν)
  -- Step 4: Attainment of the dual supremum by a 1-Lipschitz potential via Arzelà–Ascoli.
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let L : Set C(X, ℝ) := {f | LipschitzWith 1 f ∧ f x₀ = 0}
  have hL_comp : IsCompact L := isCompact_oneLipschitz_zero x₀
  have h0lip : LipschitzWith 1 ((0 : C(X, ℝ)) : X → ℝ) :=
    (lipschitzWith_one_iff_isOneLipschitz _).mpr fun _ _ => by simp
  have hL_ne : L.Nonempty := ⟨0, h0lip, rfl⟩
  let J : C(X, ℝ) → ℝ := fun f => (∫ x, f x ∂μ) - (∫ x, f x ∂ν)
  have hJ_cont : Continuous J := by
    rw [Metric.continuous_iff]
    intro f ε hε
    refine ⟨ε / 3, by positivity, fun g hg => ?_⟩
    rw [Real.dist_eq]
    have hdiff : J g - J f = (∫ x, (g x - f x) ∂μ) - (∫ x, (g x - f x) ∂ν) := by
      simp only [J]
      rw [integral_sub (integrable_of_continuous g.continuous)
          (integrable_of_continuous f.continuous),
        integral_sub (integrable_of_continuous g.continuous)
          (integrable_of_continuous f.continuous)]
      ring
    have hbd_μ : |∫ x, (g x - f x) ∂μ| ≤ dist g f := by
      calc
        |∫ x, (g x - f x) ∂μ| ≤ ∫ x, |g x - f x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : X, dist g f ∂μ := by
          refine integral_mono
            ((integrable_of_continuous g.continuous).sub
              (integrable_of_continuous f.continuous)).abs
            (integrable_const _) fun x => ?_
          have h := ContinuousMap.dist_apply_le_dist (f := g) (g := f) x
          rw [Real.dist_eq] at h
          exact h
        _ = dist g f := by simp
    have hbd_ν : |∫ x, (g x - f x) ∂ν| ≤ dist g f := by
      calc
        |∫ x, (g x - f x) ∂ν| ≤ ∫ x, |g x - f x| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _ : X, dist g f ∂ν := by
          refine integral_mono
            ((integrable_of_continuous g.continuous).sub
              (integrable_of_continuous f.continuous)).abs
            (integrable_const _) fun x => ?_
          have h := ContinuousMap.dist_apply_le_dist (f := g) (g := f) x
          rw [Real.dist_eq] at h
          exact h
        _ = dist g f := by simp
    have htri : |J g - J f| ≤ |∫ x, (g x - f x) ∂μ| + |∫ x, (g x - f x) ∂ν| := by
      rw [hdiff]; exact abs_sub _ _
    linarith
  obtain ⟨uStar, huStar_mem, huStar_max⟩ := hL_comp.exists_isMaxOn hL_ne hJ_cont.continuousOn
  have huStar_eq : (∫ x, uStar x ∂μ) - (∫ x, uStar x ∂ν) = krDual μ ν := by
    apply le_antisymm
    · unfold krDual
      refine le_csSup ?_ ⟨uStar, huStar_mem.1, rfl⟩
      refine ⟨borelTransportCost (μ.prod ν), ?_⟩
      rintro t ⟨f, hf, rfl⟩
      exact borel_kantorovich_rubinstein_weak (prod_isBorelCoupling μ ν) hf
    · unfold krDual
      have h0lip' : LipschitzWith 1 (0 : X → ℝ) :=
        (lipschitzWith_one_iff_isOneLipschitz (0 : X → ℝ)).mpr fun _ _ => by simp
      refine csSup_le ⟨0, 0, h0lip', by simp⟩ ?_
      rintro t ⟨f, hf, rfl⟩
      let f0 : C(X, ℝ) := ⟨fun x => f x - f x₀, hf.continuous.sub continuous_const⟩
      have hf0_mem : f0 ∈ L := by
        refine ⟨?_, sub_self _⟩
        rw [lipschitzWith_one_iff_isOneLipschitz]
        intro x y
        simpa [f0] using (lipschitzWith_one_iff_isOneLipschitz f).mp hf x y
      have hJ_eq : J f0 = (∫ x, f x ∂μ) - (∫ x, f x ∂ν) := by
        simp only [J, f0, ContinuousMap.coe_mk]
        rw [integral_sub (integrable_of_continuous hf.continuous) (integrable_const _),
          integral_sub (integrable_of_continuous hf.continuous) (integrable_const _)]
        simp
      rw [← hJ_eq]
      exact huStar_max hf0_mem
  exact ⟨hduality, uStar, huStar_mem.1, huStar_eq.trans hduality.symm⟩

/-- **Dual maximum characterization of the Wasserstein-1 distance** on a compact metric space:
`borelWasserstein μ ν` is the attained maximum of `∫ f dμ - ∫ f dν` over all 1-Lipschitz
functions `f : X → ℝ`. -/
theorem borelWasserstein_isGreatest_lipschitz (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsGreatest
      {t : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
        (∫ x, f x ∂μ) - (∫ x, f x ∂ν) = t}
      (borelWasserstein μ ν) := by
  obtain ⟨_, u, hu, heq⟩ := borel_kantorovich_rubinstein_duality μ ν
  refine ⟨⟨u, hu, heq⟩, ?_⟩
  rintro t ⟨f, hf, rfl⟩
  obtain ⟨π, hopt⟩ := exists_optimal_borelCoupling μ ν
  rw [borelWasserstein_eq_of_isOptimalBorelCoupling hopt]
  exact borel_kantorovich_rubinstein_weak hopt.1 hf

/-! #### 7.5 Kantorovich (1942) potential & support criterion on compact metric spaces -/

/-- **Kantorovich's 1942 Potential Criterion (general compact metric space, a.e. form).** A Borel
coupling `π` between `μ` and `ν` is optimal for the distance cost if and only if there exists a
1-Lipschitz potential `u : X → ℝ` with `u x - u y = dist x y` for `π`-almost every `(x, y)`. -/
theorem borel_kantorovich_1942_potential_criterion {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (X × X)} (hπ : IsBorelCoupling μ ν π) :
    IsOptimalBorelCoupling μ ν π ↔
      ∃ u : X → ℝ, LipschitzWith 1 u ∧ ∀ᵐ p ∂π, u p.1 - u p.2 = dist p.1 p.2 := by
  have : IsProbabilityMeasure π := hπ.1
  constructor
  · intro hopt
    obtain ⟨_, u, hu, heq⟩ := borel_kantorovich_rubinstein_duality μ ν
    rw [borelWasserstein_eq_of_isOptimalBorelCoupling hopt] at heq
    refine ⟨u, hu, ?_⟩
    let g : X × X → ℝ := fun p => dist p.1 p.2 - (u p.1 - u p.2)
    have hg_nonneg : 0 ≤ g := fun p => by
      have hlip := (lipschitzWith_one_iff_isOneLipschitz u).mp hu p.1 p.2
      have hle : u p.1 - u p.2 ≤ dist p.1 p.2 := (le_abs_self _).trans hlip
      change 0 ≤ dist p.1 p.2 - (u p.1 - u p.2)
      linarith
    have hg_int : Integrable g π :=
      integrable_of_continuous (continuous_dist.sub
        ((hu.continuous.comp continuous_fst).sub (hu.continuous.comp continuous_snd)))
    have hg_zero : ∫ p, g p ∂π = 0 := by
      have hsub : ∫ p, g p ∂π =
          borelTransportCost π - ∫ p : X × X, (u p.1 - u p.2) ∂π := by
        unfold g borelTransportCost
        exact integral_sub (integrable_of_continuous continuous_dist)
          (integrable_of_continuous
            ((hu.continuous.comp continuous_fst).sub (hu.continuous.comp continuous_snd)))
      rw [hsub, ← integral_sub_marginals hπ hu.continuous, heq, sub_self]
    have hae : g =ᵐ[π] 0 := (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hg_zero
    filter_upwards [hae] with p hp
    change dist p.1 p.2 - (u p.1 - u p.2) = 0 at hp
    linarith
  · rintro ⟨u, hu, hae⟩
    refine ⟨hπ, fun π' hπ' => ?_⟩
    have heq : (∫ x, u x ∂μ) - (∫ x, u x ∂ν) = borelTransportCost π := by
      rw [integral_sub_marginals hπ hu.continuous]
      exact integral_congr_ae hae
    rw [← heq]
    exact borel_kantorovich_rubinstein_weak hπ' hu

/-- **Kantorovich's 1942 Support Criterion (general compact metric space).** A Borel coupling `π`
between `μ` and `ν` is optimal if and only if there exists a 1-Lipschitz potential `u : X → ℝ`
such that `u p.1 - u p.2 = dist p.1 p.2` everywhere on the topological support `π.support`. -/
theorem borel_kantorovich_1942_support_criterion {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (X × X)} (hπ : IsBorelCoupling μ ν π) :
    IsOptimalBorelCoupling μ ν π ↔
      ∃ u : X → ℝ, LipschitzWith 1 u ∧
        ∀ p ∈ π.support, u p.1 - u p.2 = dist p.1 p.2 := by
  rw [borel_kantorovich_1942_potential_criterion hπ]
  constructor
  · rintro ⟨u, hu, hae⟩
    refine ⟨u, hu, ?_⟩
    have hclosed : IsClosed {p : X × X | u p.1 - u p.2 = dist p.1 p.2} :=
      isClosed_eq ((hu.continuous.comp continuous_fst).sub (hu.continuous.comp continuous_snd))
        continuous_dist
    exact Measure.support_subset_of_isClosed hclosed hae
  · rintro ⟨u, hu, hsupp⟩
    refine ⟨u, hu, ?_⟩
    filter_upwards [Measure.support_mem_ae (μ := π)] with p hp
    exact hsupp p hp

/-! #### 7.6 Metric axioms for the Borel Wasserstein-1 distance -/

/-- **Nonnegativity of `borelWasserstein`:** `0 ≤ borelWasserstein μ ν`. -/
theorem borelWasserstein_nonneg (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 ≤ borelWasserstein μ ν := by
  obtain ⟨π, hopt⟩ := exists_optimal_borelCoupling μ ν
  rw [borelWasserstein_eq_of_isOptimalBorelCoupling hopt]
  exact integral_nonneg fun _ => dist_nonneg

/-- **Self-distance vanishes:** `borelWasserstein μ μ = 0`. -/
theorem borelWasserstein_self (μ : Measure X) [IsProbabilityMeasure μ] :
    borelWasserstein μ μ = 0 := by
  let diag : X → X × X := fun x => (x, x)
  have hdiag_meas : Measurable diag := measurable_id.prodMk measurable_id
  let π : Measure (X × X) := μ.map diag
  have hπ_prob : IsProbabilityMeasure π :=
    ⟨by rw [Measure.map_apply hdiag_meas MeasurableSet.univ]; simp⟩
  have hπ_coup : IsBorelCoupling μ μ π := by
    refine ⟨hπ_prob, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hdiag_meas]; exact Measure.map_id
    · rw [Measure.map_map measurable_snd hdiag_meas]; exact Measure.map_id
  have hcost : borelTransportCost π = 0 := by
    unfold borelTransportCost π
    rw [integral_map hdiag_meas.aemeasurable continuous_dist.aestronglyMeasurable]
    simp [diag]
  apply le_antisymm
  · rw [← hcost]
    unfold borelWasserstein
    refine csInf_le ⟨0, ?_⟩ ⟨π, hπ_coup, rfl⟩
    rintro t ⟨π', _, rfl⟩
    exact integral_nonneg fun _ => dist_nonneg
  · exact borelWasserstein_nonneg μ μ

/-- **Symmetry of `borelWasserstein`:** `borelWasserstein μ ν = borelWasserstein ν μ`. -/
theorem borelWasserstein_symm (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    borelWasserstein μ ν = borelWasserstein ν μ := by
  have hle : ∀ (a b : Measure X) [IsProbabilityMeasure a] [IsProbabilityMeasure b],
      borelWasserstein a b ≤ borelWasserstein b a := by
    intro a b _ _
    obtain ⟨⟨u, hu, heq⟩, -⟩ := borelWasserstein_isGreatest_lipschitz a b
    have hneg : LipschitzWith 1 (fun x => -u x) := by
      rw [lipschitzWith_one_iff_isOneLipschitz]
      intro x y
      have h := (lipschitzWith_one_iff_isOneLipschitz u).mp hu y x
      rw [dist_comm] at h
      have heq_sub : -u x - -u y = u y - u x := by ring
      rw [heq_sub]
      exact h
    have hval :
        (∫ x, -u x ∂b) - (∫ x, -u x ∂a) = (∫ x, u x ∂a) - (∫ x, u x ∂b) := by
      rw [integral_neg, integral_neg]; ring
    rw [← heq, ← hval]
    exact (borelWasserstein_isGreatest_lipschitz b a).2 ⟨fun x => -u x, hneg, rfl⟩
  exact le_antisymm (hle μ ν) (hle ν μ)

/-- **Triangle inequality for `borelWasserstein`:**
`borelWasserstein μ ρ ≤ borelWasserstein μ ν + borelWasserstein ν ρ`. -/
theorem borelWasserstein_triangle (μ ν ρ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    borelWasserstein μ ρ ≤ borelWasserstein μ ν + borelWasserstein ν ρ := by
  obtain ⟨⟨u, hu, heq⟩, -⟩ := borelWasserstein_isGreatest_lipschitz μ ρ
  have h1 := (borelWasserstein_isGreatest_lipschitz μ ν).2 ⟨u, hu, rfl⟩
  have h2 := (borelWasserstein_isGreatest_lipschitz ν ρ).2 ⟨u, hu, rfl⟩
  linarith

/-- **Definiteness of `borelWasserstein`:** `borelWasserstein μ ν = 0 ↔ μ = ν`. -/
theorem borelWasserstein_eq_zero_iff (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    borelWasserstein μ ν = 0 ↔ μ = ν := by
  constructor
  · intro hzero
    obtain ⟨π, hopt⟩ := exists_optimal_borelCoupling μ ν
    have : IsProbabilityMeasure π := hopt.1.1
    have hcost0 : ∫ p : X × X, dist p.1 p.2 ∂π = 0 := by
      rw [← borelTransportCost, ← borelWasserstein_eq_of_isOptimalBorelCoupling hopt]
      exact hzero
    have hae_dist : (fun p : X × X => dist p.1 p.2) =ᵐ[π] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => dist_nonneg)
        (integrable_of_continuous continuous_dist)).mp hcost0
    have hae_eq : ∀ᵐ p : X × X ∂π, p.1 = p.2 := by
      filter_upwards [hae_dist] with p hp
      exact dist_eq_zero.mp hp
    ext s hs
    rw [← hopt.1.2.1, ← hopt.1.2.2, Measure.map_apply measurable_fst hs,
      Measure.map_apply measurable_snd hs]
    apply measure_congr
    filter_upwards [hae_eq] with p hp
    simp [hp]
  · rintro rfl
    exact borelWasserstein_self μ

end CompactMetric

end BorelCompactMetric

end SovietLean.Kantorovich1942
