module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Sequences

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

This file formalizes the complete **finite discrete** optimal transport theory and
Kantorovich–Rubinstein duality, with all proofs self-contained (using Mathlib's geometric
Hahn–Banach separation theorem `geometric_hahn_banach_point_closed` and compactness):

1. **Couplings and existence of optimal plans** (`exists_transportPlan`, `exists_optimalPlan`):
   for nonnegative balanced distributions `μ : X → ℝ`, `ν : Y → ℝ` (`∑ μ = ∑ ν`) on finite
   types `X, Y`, the product coupling (or `0` when total mass is `0`) is a valid transport
   plan, and every cost matrix `c : X → Y → ℝ` admits a minimal-cost optimal plan by
   compactness of the transport polytope.
2. **Weak Kantorovich duality** (`weak_duality`): for any transport plan `π` and any dual
   potentials `u : X → ℝ`, `v : Y → ℝ` with `u x + v y ≤ c x y`,
   `∑ x, u x * μ x + ∑ y, v y * ν y ≤ ∑ x, ∑ y, c x y * π x y`.
3. **Complementary slackness and strong Kantorovich duality** (`complementary_slackness_suff`,
   `strong_duality`, `optimalPlan_iff_exists_potentials`): using Hahn–Banach hyperplane
   separation on the closed convex cone of `(rowSum π, colSum π, cost c π + t)` together with
   compactness of double `c`-transforms, we prove zero duality gap and exact attainment of
   dual potentials `(u, v)`. Consequently, a transport plan `π` is optimal iff there exist
   dual-feasible potentials `(u, v)` with `u x + v y = c x y` whenever `π x y > 0`.
4. **Metric-space case — Kantorovich (1942) Theorem and Kantorovich–Rubinstein duality**
   (`kantorovich_rubinstein_weak`, `kantorovich_1942_potential_criterion`,
   `kantorovich_rubinstein_duality`, `wassersteinDist_isGreatest_lipschitz`): when `X = Y` is
   a finite (pseudo-)metric space and `c = dist`, passing to the `c`-transform
   `ũ x = inf_y (dist x y - v y)` produces a 1-Lipschitz potential `|ũ x - ũ y| ≤ dist x y`
   achieving `∑ x, ũ x * (μ x - ν x) = ∑ x, ∑ y, dist x y * π x y` and
   `ũ x - ũ y = dist x y` on the support of `π`.
5. **Wasserstein-1 metric axioms** (`wassersteinDist_nonneg`, `wassersteinDist_self`,
   `wassersteinDist_eq_zero_iff`, `wassersteinDist_symm`, `wassersteinDist_triangle`): the
   minimal transport cost `W₁(μ, ν)` is a metric on nonnegative distributions of fixed total
   mass, with the triangle inequality proved in a few lines directly from the
   Kantorovich–Rubinstein dual representation.

## How the formal statements match the source

Kantorovich (1942) states his main theorem for Borel measures on a general compact metric
space `R` and also discusses the finite discrete case (applications to freight transport).
Here we restrict to finite spaces `[Fintype X] [Fintype Y]`, where measures are represented
by nonnegative weight functions `μ : X → ℝ`, `ν : Y → ℝ` and couplings by `π : X → Y → ℝ`.
Replacing `u` by `-u` switches between Kantorovich's sign convention `U(y) - U(x) = r(x, y)`
(with objective `∑ U(y) ν(y) - ∑ U(x) μ(x)`) and the equivalent convention
`u(x) - u(y) = dist x y` (with objective `∑ u(x) (μ(x) - ν(x))`) used below.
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

end SovietLean.Kantorovich1942
