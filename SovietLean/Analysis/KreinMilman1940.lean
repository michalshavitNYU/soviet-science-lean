module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Krein and Milman (1940), *On extreme points of regular convex sets*

Entry: `entries/analysis/1940-krein-milman-extreme-points/`.

M. G. Krein and D. P. Milman's landmark 1940 note (*Studia Mathematica* **9**, 133–138) proved
that every weak-*-compact convex subset of the dual of a Banach space is the weak-* closed convex
hull of its extreme points—a theorem quickly generalized to arbitrary locally convex Hausdorff
topological vector spaces, where it became one of the foundational pillars of functional analysis,
convex geometry, optimization, and representation theory (Choquet theory).

This file formalizes:
1. **Krein–Milman Theorem & Support-Face Existence (1940, Theorem 1):**
   - `krein_milman_exists_extremePoint`: every nonempty compact set in a locally convex Hausdorff
     real TVS has at least one extreme point.
   - `isExtreme_maximizingFace_linear`, `exists_extremePoint_maximizing_linear`,
     `exists_extremePoint_minimizing_linear`: every continuous linear functional attains its
     maximum (and minimum) on a nonempty compact set at an extreme point.
   - `krein_milman_theorem`: every compact convex set `K` in a locally convex Hausdorff real TVS
     equals `closure (convexHull ℝ (K.extremePoints ℝ))`.
   - `krein_milman_weakStar_unitBall`, `strongDual_closedBall_extremePoints_nonempty`,
     `strongDual_closedBall_extremePoint_norm_eq_one`: the weak-* Krein–Milman theorem for the
     closed unit ball of any dual normed space `StrongDual ℝ E`.
2. **Bauer Maximum Principle (Bauer 1958):**
   - `isExtreme_maximizingFace_convex`, `bauer_maximum_principle_usc`, `bauer_maximum_principle`:
     every upper semicontinuous (in particular continuous) convex function on a nonempty compact
     convex set in a locally convex Hausdorff real TVS attains its maximum at an extreme point.
3. **Milman's Partial Converse (D. P. Milman 1947):**
   - `isCompact_convexHull_union`, `isCompact_convexHull_biUnion`: the convex hull of a finite
     union of compact convex sets in a real TVS is compact.
   - `milman_converse`: if `K` is compact convex, `S ⊆ K`, and `K ⊆ closure (convexHull ℝ S)`,
     then `K.extremePoints ℝ ⊆ closure S`.
   - `extremePoints_closure_isLeast`: `closure (K.extremePoints ℝ)` is the smallest closed subset
     of `K` whose closed convex hull equals `K`.
4. **Concrete Extreme-Point Characterizations & Non-Dualizability of `c₀`:**
   - `extremePoints_stdSimplex`: extreme points of the probability simplex `Δ_n` are the standard
     basis vectors `e_i`.
   - `extremePoints_Icc`, `extremePoints_linfty_ball`: extreme points of the hypercube `[-1, 1]^n`
     (unit ball of `ℓ^∞(Fin n)`) are `{±1}^n`.
   - `extremePoints_l1_ball`: extreme points of the `ℓ¹(Fin n)` ball (`n > 0`) are `{±e_i}`.
   - `extremePoints_hilbert_closedBall`: extreme points of the closed unit ball of any nontrivial
     real inner product space are precisely the unit sphere.
   - `c0_unitBall_no_extremePoints`, `c0_not_isometric_strongDual`: the closed unit ball of
     `c₀ = C₀(ℕ, ℝ)` has no extreme points; consequently, by the Krein–Milman theorem,
     `c₀` is not linearly isometrically isomorphic to the strong dual of any real normed space.

## Mathlib credits

The core Krein–Milman theorems (`IsCompact.extremePoints_nonempty` and
`closure_convexHull_extremePoints`), extreme-set calculus (`Mathlib.Analysis.Convex.Extreme`),
Banach–Alaoglu compactness (`WeakDual.isCompact_closedBall`), and weak locally convex structure
(`WeakBilin.locallyConvexSpace`) are due to Mathlib contributors in
`Mathlib.Analysis.Convex.KreinMilman`, `Mathlib.Analysis.Convex.Extreme`,
`Mathlib.Analysis.Normed.Module.WeakDual`, and `Mathlib.Analysis.LocallyConvex.WeakDual`.
Bauer's Maximum Principle, Milman's partial converse, the finite-union compact convex hull
theorems, all concrete extreme-point characterizations, and the `c₀` non-dualizability theorem
are proved from scratch here.
-/

@[expose] public section

open Filter Topology Set
open scoped BigOperators Pointwise

namespace SovietLean.KreinMilman1940

/-! ### Section 1: Krein–Milman Theorem & Support-Face Existence (1940) -/

/-- The maximizing face `{x ∈ K | f x = f x₁}` of a continuous linear functional `f` on `K`
is an extreme subset of `K`. -/
theorem isExtreme_maximizingFace_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} {f : E →L[ℝ] ℝ} {x₁ : E}
    (hmax : IsMaxOn f K x₁) :
    IsExtreme ℝ K {x ∈ K | f x = f x₁} := by
  refine ⟨fun _ hx => hx.1, ?_⟩
  intro y₁ hy₁ y₂ hy₂ x hx hxseg
  rcases hxseg with ⟨a, b, ha, hb, hab, rfl⟩
  have h1 : f y₁ ≤ f x₁ := hmax hy₁
  have h2 : f y₂ ≤ f x₁ := hmax hy₂
  have heq : a * f y₁ + b * f y₂ = f x₁ := by
    have := hx.2
    simpa [map_add, map_smul, smul_eq_mul] using this
  have hsum : a * (f x₁ - f y₁) + b * (f x₁ - f y₂) = 0 := by
    have : a * f x₁ + b * f x₁ = f x₁ := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hterm1 : 0 ≤ a * (f x₁ - f y₁) := mul_nonneg ha.le (sub_nonneg.mpr h1)
  have hterm2 : 0 ≤ b * (f x₁ - f y₂) := mul_nonneg hb.le (sub_nonneg.mpr h2)
  have hz1 : a * (f x₁ - f y₁) = 0 := by linarith
  have hfy1 : f y₁ = f x₁ := by
    have := (mul_eq_zero.mp hz1).resolve_left ha.ne'
    linarith
  exact ⟨hy₁, hfy1⟩

section KreinMilman

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E]

/-- **Krein–Milman existence of extreme points (1940).**
Every nonempty compact set `K` in a locally convex Hausdorff real topological vector space
admits at least one extreme point. (Uses Mathlib's `IsCompact.extremePoints_nonempty`.) -/
theorem krein_milman_exists_extremePoint {K : Set E}
    (hK : IsCompact K) (hKne : K.Nonempty) :
    (K.extremePoints ℝ).Nonempty :=
  hK.extremePoints_nonempty hKne

/-- **Support-face extreme-point existence (Krein–Milman 1940).**
Every continuous linear functional `f : E →L[ℝ] ℝ` attains its maximum on a nonempty compact
set `K` at an extreme point of `K`. -/
theorem exists_extremePoint_maximizing_linear {K : Set E}
    (hK : IsCompact K) (hKne : K.Nonempty) (f : E →L[ℝ] ℝ) :
    ∃ x₀ ∈ K.extremePoints ℝ, ∀ x ∈ K, f x ≤ f x₀ := by
  obtain ⟨x₁, hx₁K, hmax⟩ := hK.exists_isMaxOn hKne f.continuous.continuousOn
  let F : Set E := {x ∈ K | f x = f x₁}
  have hFclosed : IsClosed F :=
    hK.isClosed.inter (isClosed_eq f.continuous continuous_const)
  have hFcompact : IsCompact F := hK.of_isClosed_subset hFclosed (fun _ hx => hx.1)
  have hFne : F.Nonempty := ⟨x₁, hx₁K, rfl⟩
  obtain ⟨x₀, hx₀F⟩ := hFcompact.extremePoints_nonempty hFne
  have hExt : IsExtreme ℝ K F := isExtreme_maximizingFace_linear hmax
  refine ⟨x₀, hExt.extremePoints_subset_extremePoints hx₀F, ?_⟩
  intro x hx
  have hx₀val : f x₀ = f x₁ := (extremePoints_subset hx₀F).2
  rw [hx₀val]
  exact hmax hx

/-- Every continuous linear functional `f : E →L[ℝ] ℝ` attains its minimum on a nonempty
compact set `K` at an extreme point of `K`. -/
theorem exists_extremePoint_minimizing_linear {K : Set E}
    (hK : IsCompact K) (hKne : K.Nonempty) (f : E →L[ℝ] ℝ) :
    ∃ x₀ ∈ K.extremePoints ℝ, ∀ x ∈ K, f x₀ ≤ f x := by
  obtain ⟨x₀, hx₀, hmax⟩ := exists_extremePoint_maximizing_linear hK hKne (-f)
  refine ⟨x₀, hx₀, fun x hx => ?_⟩
  have := hmax x hx
  simp only [neg_apply, neg_le_neg_iff] at this
  exact this

/-- **Krein–Milman Theorem (1940, Theorem 1).**
Every compact convex set `K` in a locally convex Hausdorff real topological vector space is the
closed convex hull of its extreme points: `K = closure (convexHull ℝ (K.extremePoints ℝ))`.
(Wraps Mathlib's `closure_convexHull_extremePoints`.) -/
theorem krein_milman_theorem {K : Set E}
    (hK : IsCompact K) (hKconv : Convex ℝ K) :
    K = closure (convexHull ℝ (K.extremePoints ℝ)) :=
  (closure_convexHull_extremePoints hK hKconv).symm

end KreinMilman

section WeakStarDual

/-- **Weak-* Krein–Milman Theorem for the dual unit ball (Krein–Milman 1940).**
For any real normed space `E`, the closed unit ball of the dual space `StrongDual ℝ E`, viewed
in the weak-* topology `WeakDual ℝ E`, equals the weak-* closed convex hull of its extreme
points. -/
theorem krein_milman_weakStar_unitBall (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    let B : Set (WeakDual ℝ E) :=
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
    B = closure (convexHull ℝ (B.extremePoints ℝ)) := by
  intro B
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakBilin.locallyConvexSpace
  have hBcomp : IsCompact B := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1
  have hBconv : Convex ℝ B :=
    (convex_closedBall (0 : StrongDual ℝ E) 1).linear_preimage WeakDual.toStrongDual.toLinearMap
  exact krein_milman_theorem hBcomp hBconv

/-- Linear equivalences preserve extreme points. -/
lemma image_extremePoints_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (s : Set E) :
    e '' (s.extremePoints ℝ) = (e '' s).extremePoints ℝ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro y₁ ⟨x₁, hx₁, rfl⟩ y₂ ⟨x₂, hx₂, rfl⟩ hseg
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hxseg : x ∈ openSegment ℝ x₁ x₂ := by
      refine ⟨a, b, ha, hb, hab, e.injective ?_⟩
      simpa [map_add, map_smul] using hcomb
    exact congrArg e (hx.2 hx₁ hx₂ hxseg)
  · intro hy
    rcases hy.1 with ⟨x, hx, rfl⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro x₁ hx₁ x₂ hx₂ hseg
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hyseg : e x ∈ openSegment ℝ (e x₁) (e x₂) :=
      ⟨a, b, ha, hb, hab, by rw [← map_smul, ← map_smul, ← map_add, hcomb]⟩
    exact e.injective (hy.2 ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ hyseg)

/-- The closed unit ball of the strong dual `StrongDual ℝ E` of any real seminormed space `E`
has at least one extreme point. -/
theorem strongDual_closedBall_extremePoints_nonempty (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ((Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ).Nonempty := by
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakBilin.locallyConvexSpace
  let B : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
  have hBcomp : IsCompact B := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1
  have hBne : B.Nonempty := ⟨0, by simp [B]⟩
  obtain ⟨φ, hφ⟩ := krein_milman_exists_extremePoint hBcomp hBne
  have himg : WeakDual.toStrongDual '' B = Metric.closedBall (0 : StrongDual ℝ E) 1 :=
    WeakDual.toStrongDual.surjective.image_preimage _
  rw [← himg, ← image_extremePoints_linearEquiv WeakDual.toStrongDual B]
  exact ⟨WeakDual.toStrongDual φ, ⟨φ, hφ, rfl⟩⟩

/-- When `E` is a nontrivial real normed space, every extreme point of the closed unit ball of
`StrongDual ℝ E` lies on the unit sphere (`‖φ‖ = 1`). -/
theorem strongDual_closedBall_extremePoint_norm_eq_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {φ : StrongDual ℝ E}
    (hφ : φ ∈ (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ) :
    ‖φ‖ = 1 := by
  have hle : ‖φ‖ ≤ 1 := by simpa using hφ.1
  by_contra hne
  have hlt : ‖φ‖ < 1 := lt_of_le_of_ne hle hne
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨ψ, hψnorm, _⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
  set r : ℝ := 1 - ‖φ‖
  have hr : 0 < r := sub_pos.mpr hlt
  have hnorm_plus : ‖φ + r • ψ‖ ≤ 1 := by
    calc ‖φ + r • ψ‖ ≤ ‖φ‖ + ‖r • ψ‖ := norm_add_le _ _
      _ = ‖φ‖ + r * ‖ψ‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      _ = ‖φ‖ + r := by rw [hψnorm, mul_one]
      _ = 1 := by simp [r]
  have hnorm_minus : ‖φ - r • ψ‖ ≤ 1 := by
    calc ‖φ - r • ψ‖ ≤ ‖φ‖ + ‖r • ψ‖ := norm_sub_le _ _
      _ = ‖φ‖ + r * ‖ψ‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      _ = ‖φ‖ + r := by rw [hψnorm, mul_one]
      _ = 1 := by simp [r]
  have hseg : φ ∈ openSegment ℝ (φ + r • ψ) (φ - r • ψ) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by positivity, by positivity, by norm_num, ?_⟩
    module
  have heq : φ + r • ψ = φ :=
    hφ.2 (by simpa using hnorm_plus) (by simpa using hnorm_minus) hseg
  have hrψ : r • ψ = 0 := by
    have := sub_eq_zero.mpr heq
    simpa [add_sub_cancel_left] using this
  have hψ0 : ψ = 0 := (smul_eq_zero.mp hrψ).resolve_left hr.ne'
  rw [hψ0, norm_zero] at hψnorm
  norm_num at hψnorm

end WeakStarDual

/-! ### Section 2: Bauer Maximum Principle (Bauer 1958) -/

/-- For a convex function `f` on `K` attaining its maximum at `x₁`, the maximizing set
`{x ∈ K | f x = f x₁}` is an extreme subset of `K`. -/
theorem isExtreme_maximizingFace_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {f : E → ℝ} {x₁ : E}
    (hfconv : ConvexOn ℝ K f) (hmax : IsMaxOn f K x₁) :
    IsExtreme ℝ K {x ∈ K | f x = f x₁} := by
  refine ⟨fun _ hx => hx.1, ?_⟩
  intro y₁ hy₁ y₂ hy₂ x hx hxseg
  rcases hxseg with ⟨a, b, ha, hb, hab, rfl⟩
  have h1 : f y₁ ≤ f x₁ := hmax hy₁
  have h2 : f y₂ ≤ f x₁ := hmax hy₂
  have hconv_ineq : f (a • y₁ + b • y₂) ≤ a * f y₁ + b * f y₂ :=
    hfconv.2 hy₁ hy₂ ha.le hb.le hab
  have hM : f x₁ ≤ a * f y₁ + b * f y₂ := by
    rw [← hx.2]
    exact hconv_ineq
  have hsum : a * (f x₁ - f y₁) + b * (f x₁ - f y₂) ≤ 0 := by
    have : a * f x₁ + b * f x₁ = f x₁ := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hterm1 : 0 ≤ a * (f x₁ - f y₁) := mul_nonneg ha.le (sub_nonneg.mpr h1)
  have hterm2 : 0 ≤ b * (f x₁ - f y₂) := mul_nonneg hb.le (sub_nonneg.mpr h2)
  have hz1 : a * (f x₁ - f y₁) = 0 := by linarith
  have hfy1 : f y₁ = f x₁ := by
    have := (mul_eq_zero.mp hz1).resolve_left ha.ne'
    linarith
  exact ⟨hy₁, hfy1⟩

section BauerMaximumPrinciple

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E]

/-- **Bauer Maximum Principle (upper semicontinuous form, Bauer 1958).**
Every upper semicontinuous convex function `f : E → ℝ` on a nonempty compact convex set `K`
in a locally convex Hausdorff real TVS attains its maximum at an extreme point of `K`. -/
theorem bauer_maximum_principle_usc {K : Set E} {f : E → ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hfconv : ConvexOn ℝ K f) (hfusc : UpperSemicontinuousOn f K) :
    ∃ x₀ ∈ K.extremePoints ℝ, ∀ x ∈ K, f x ≤ f x₀ := by
  obtain ⟨x₁, hx₁K, hmax⟩ := hfusc.exists_isMaxOn hKne hK
  let F : Set E := {x ∈ K | f x = f x₁}
  have hFclosed : IsClosed F := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hxK : x ∈ K := hK.isClosed.closure_subset (closure_mono (fun _ hz => hz.1) hx)
    refine ⟨hxK, le_antisymm (hmax hxK) ?_⟩
    by_contra hlt
    push Not at hlt
    have hnhds : ∀ᶠ z in 𝓝[K] x, f z < f x₁ := hfusc x hxK (f x₁) hlt
    have hne : (𝓝[F] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hle : 𝓝[F] x ≤ 𝓝[K] x := nhdsWithin_mono x (fun _ hz => hz.1)
    have hnhdsF : ∀ᶠ z in 𝓝[F] x, f z < f x₁ := hle hnhds
    have hEqF : ∀ᶠ z in 𝓝[F] x, f z = f x₁ :=
      eventually_nhdsWithin_of_forall fun z hz => hz.2
    obtain ⟨z, hzlt, hzeq⟩ := (hnhdsF.and hEqF).exists
    linarith
  have hFcompact : IsCompact F := hK.of_isClosed_subset hFclosed (fun _ hx => hx.1)
  have hFne : F.Nonempty := ⟨x₁, hx₁K, rfl⟩
  obtain ⟨x₀, hx₀F⟩ := hFcompact.extremePoints_nonempty hFne
  have hExt : IsExtreme ℝ K F := isExtreme_maximizingFace_convex hfconv hmax
  refine ⟨x₀, hExt.extremePoints_subset_extremePoints hx₀F, ?_⟩
  intro x hx
  rw [(extremePoints_subset hx₀F).2]
  exact hmax hx

/-- **Bauer Maximum Principle (continuous form, Bauer 1958).**
Every continuous convex function `f : E → ℝ` on a nonempty compact convex set `K` in a
locally convex Hausdorff real TVS attains its maximum at an extreme point of `K`. -/
theorem bauer_maximum_principle {K : Set E} {f : E → ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hfconv : ConvexOn ℝ K f) (hfcont : ContinuousOn f K) :
    ∃ x₀ ∈ K.extremePoints ℝ, ∀ x ∈ K, f x ≤ f x₀ :=
  bauer_maximum_principle_usc hK hKne hfconv hfcont.upperSemicontinuousOn

end BauerMaximumPrinciple

/-! ### Section 3: Milman's Partial Converse (D. P. Milman 1947) -/

section MilmanConverse

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- The convex hull of the union of two compact convex sets in a real topological vector space
is compact. -/
theorem isCompact_convexHull_union {A B : Set E}
    (hAc : IsCompact A) (hAconv : Convex ℝ A)
    (hBc : IsCompact B) (hBconv : Convex ℝ B) :
    IsCompact (convexHull ℝ (A ∪ B)) := by
  by_cases hAe : A.Nonempty
  · by_cases hBe : B.Nonempty
    · let φ : (ℝ × E) × E → E := fun p => p.1.1 • p.1.2 + (1 - p.1.1) • p.2
      have hφcont : Continuous φ :=
        (continuous_fst.comp continuous_fst |>.smul (continuous_snd.comp continuous_fst)).add
          ((continuous_const.sub (continuous_fst.comp continuous_fst)).smul continuous_snd)
      let R : Set E := φ '' ((Set.Icc (0 : ℝ) 1 ×ˢ A) ×ˢ B)
      have hRcomp : IsCompact R :=
        ((isCompact_Icc.prod hAc).prod hBc).image hφcont
      suffices hEq : convexHull ℝ (A ∪ B) = R by rwa [hEq]
      apply Subset.antisymm
      · refine convexHull_min ?_ ?_
        · rintro x (hxA | hxB)
          · obtain ⟨b₀, hb₀⟩ := hBe
            exact ⟨((1, x), b₀), ⟨⟨⟨by norm_num, le_rfl⟩, hxA⟩, hb₀⟩,
              by simp [φ]⟩
          · obtain ⟨a₀, ha₀⟩ := hAe
            exact ⟨((0, a₀), x), ⟨⟨⟨le_rfl, by norm_num⟩, ha₀⟩, hxB⟩,
              by simp [φ]⟩
        · rintro x₁ ⟨⟨⟨t₁, a₁⟩, b₁⟩,
              ⟨⟨⟨ht₁0, ht₁1⟩, ha₁⟩, hb₁⟩, rfl⟩
                 x₂ ⟨⟨⟨t₂, a₂⟩, b₂⟩,
              ⟨⟨⟨ht₂0, ht₂1⟩, ha₂⟩, hb₂⟩, rfl⟩
                 α β hα hβ hαβ
          set t : ℝ := α * t₁ + β * t₂
          have ht0 : 0 ≤ t := by positivity
          have ht1 : t ≤ 1 := by nlinarith
          have h1mt : 1 - t = α * (1 - t₁) + β * (1 - t₂) := by linarith
          by_cases ht_zero : t = 0
          · have hαt₁ : α * t₁ = 0 := by
              nlinarith [mul_nonneg hα ht₁0, mul_nonneg hβ ht₂0]
            have hβt₂ : β * t₂ = 0 := by linarith
            have hα1 : α * (1 - t₁) = α := by linarith
            have hβ1 : β * (1 - t₂) = β := by linarith
            have hb : α • b₁ + β • b₂ ∈ B := hBconv hb₁ hb₂ hα hβ hαβ
            obtain ⟨a₀, ha₀⟩ := hAe
            refine ⟨((0, a₀), α • b₁ + β • b₂),
              ⟨⟨⟨le_rfl, by norm_num⟩, ha₀⟩, hb⟩, ?_⟩
            simp only [φ, zero_smul, zero_add, sub_zero, smul_add, smul_smul,
              hαt₁, hβt₂, hα1, hβ1, one_mul]
          · by_cases ht_one : t = 1
            · have hα1 : α * (1 - t₁) = 0 := by
                have h1 := mul_nonneg hα (sub_nonneg.mpr ht₁1)
                have h2 := mul_nonneg hβ (sub_nonneg.mpr ht₂1)
                nlinarith
              have hβ1 : β * (1 - t₂) = 0 := by linarith
              have hαt₁ : α * t₁ = α := by linarith
              have hβt₂ : β * t₂ = β := by linarith
              have ha : α • a₁ + β • a₂ ∈ A := hAconv ha₁ ha₂ hα hβ hαβ
              obtain ⟨b₀, hb₀⟩ := hBe
              refine ⟨((1, α • a₁ + β • a₂), b₀),
                ⟨⟨⟨by norm_num, le_rfl⟩, ha⟩, hb₀⟩, ?_⟩
              simp only [φ, sub_self, zero_smul, add_zero, smul_add, smul_smul,
                hαt₁, hβt₂, hα1, hβ1, one_mul]
            · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
              have h1mt_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_one)
              let a : E := (α * t₁ / t) • a₁ + (β * t₂ / t) • a₂
              let b : E :=
                (α * (1 - t₁) / (1 - t)) • b₁ + (β * (1 - t₂) / (1 - t)) • b₂
              have haA : a ∈ A := hAconv ha₁ ha₂
                (div_nonneg (mul_nonneg hα ht₁0) ht_pos.le)
                (div_nonneg (mul_nonneg hβ ht₂0) ht_pos.le)
                (by rw [← add_div, div_self ht_pos.ne'])
              have hbB : b ∈ B := hBconv hb₁ hb₂
                (div_nonneg (mul_nonneg hα (sub_nonneg.mpr ht₁1)) h1mt_pos.le)
                (div_nonneg (mul_nonneg hβ (sub_nonneg.mpr ht₂1)) h1mt_pos.le)
                (by rw [← add_div, ← h1mt, div_self h1mt_pos.ne'])
              refine ⟨((t, a), b), ⟨⟨⟨ht0, ht1⟩, haA⟩, hbB⟩, ?_⟩
              have hta : t • a = (α * t₁) • a₁ + (β * t₂) • a₂ := by
                simp only [a, smul_add, smul_smul, mul_div_cancel₀ _ ht_pos.ne']
              have htb :
                  (1 - t) • b = (α * (1 - t₁)) • b₁ + (β * (1 - t₂)) • b₂ := by
                simp only [b, smul_add, smul_smul, mul_div_cancel₀ _ h1mt_pos.ne']
              simp only [φ, hta, htb, smul_add, smul_smul]
              abel
      · rintro _ ⟨⟨⟨t, a⟩, b⟩, ⟨⟨⟨ht0, ht1⟩, ha⟩, hb⟩, rfl⟩
        exact convex_convexHull ℝ (A ∪ B)
          (subset_convexHull ℝ (A ∪ B) (Or.inl ha))
          (subset_convexHull ℝ (A ∪ B) (Or.inr hb))
          ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
    · rw [not_nonempty_iff_eq_empty.mp hBe, union_empty, hAconv.convexHull_eq]
      exact hAc
  · rw [not_nonempty_iff_eq_empty.mp hAe, empty_union, hBconv.convexHull_eq]
    exact hBc

/-- The convex hull of a finite union of compact convex sets in a real topological vector space
is compact. -/
theorem isCompact_convexHull_biUnion {ι : Type*} (t : Finset ι) (C : ι → Set E)
    (hcomp : ∀ i ∈ t, IsCompact (C i)) (hconv : ∀ i ∈ t, Convex ℝ (C i)) :
    IsCompact (convexHull ℝ (⋃ i ∈ t, C i)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp
  | insert a s has ih =>
    have hcomp_s : ∀ i ∈ s, IsCompact (C i) := fun i hi => hcomp i (Finset.mem_insert_of_mem hi)
    have hconv_s : ∀ i ∈ s, Convex ℝ (C i) :=
      fun i hi => hconv i (Finset.mem_insert_of_mem hi)
    have hBcomp : IsCompact (convexHull ℝ (⋃ i ∈ s, C i)) := ih hcomp_s hconv_s
    have hEq : convexHull ℝ (⋃ i ∈ insert a s, C i) =
        convexHull ℝ (C a ∪ convexHull ℝ (⋃ i ∈ s, C i)) := by
      have hunion : (⋃ i ∈ insert a s, C i) = C a ∪ ⋃ i ∈ s, C i := by
        ext x; simp
      rw [hunion]
      apply Subset.antisymm
      · exact convexHull_mono (union_subset_union_right (C a) (subset_convexHull ℝ _))
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        refine union_subset (subset_convexHull ℝ _ |>.trans' subset_union_left) ?_
        exact convexHull_mono subset_union_right
    rw [hEq]
    exact isCompact_convexHull_union
      (hcomp a (Finset.mem_insert_self a s))
      (hconv a (Finset.mem_insert_self a s))
      hBcomp (convex_convexHull ℝ _)

/-- **Milman's Partial Converse to the Krein–Milman Theorem (D. P. Milman 1947).**
Let `K` be a compact convex set in a locally convex Hausdorff real TVS `E`, and let `S ⊆ K`
be any subset whose closed convex hull contains `K` (e.g., `K = closure (convexHull ℝ S)`).
Then every extreme point of `K` lies in the closure of `S`: `K.extremePoints ℝ ⊆ closure S`. -/
theorem milman_converse [T2Space E] [LocallyConvexSpace ℝ E] {K S : Set E}
    (hK : IsCompact K) (hKconv : Convex ℝ K)
    (hSK : S ⊆ K) (hgen : K ⊆ closure (convexHull ℝ S)) :
    K.extremePoints ℝ ⊆ closure S := by
  intro x hx
  by_contra hxS
  -- Construct a closed, convex, symmetric neighborhood V of 0 with (x + V) ∩ closure S = ∅.
  have hWopen : IsOpen (closure S)ᶜ := isClosed_closure.isOpen_compl
  have hWnhds : (closure S)ᶜ ∈ 𝓝 x := hWopen.mem_nhds hxS
  have hGnhds : (fun v => x + v) ⁻¹' (closure S)ᶜ ∈ 𝓝 (0 : E) := by
    have hcont : Continuous (fun v : E => x + v) := continuous_const.add continuous_id
    have htend : Tendsto (fun v : E => x + v) (𝓝 (0 : E)) (𝓝 x) := by
      simpa [add_zero] using hcont.tendsto 0
    exact htend hWnhds
  obtain ⟨F, ⟨hFnhds, hFclosed⟩, hFG⟩ := (closed_nhds_basis (0 : E)).mem_iff.mp hGnhds
  obtain ⟨U, ⟨hUnhds, hUconv⟩, hUF⟩ :=
    (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp hFnhds
  let U₀ : Set E := U ∩ (-U)
  have hU₀nhds : U₀ ∈ 𝓝 (0 : E) := Filter.inter_mem hUnhds (neg_mem_nhds_zero E hUnhds)
  have hU₀conv : Convex ℝ U₀ := hUconv.inter hUconv.neg
  have hU₀symm : -U₀ = U₀ := by
    ext v; simp [U₀, and_comm]
  let V : Set E := closure U₀
  have hVclosed : IsClosed V := isClosed_closure
  have hVconv : Convex ℝ V := hU₀conv.closure
  have hVnhds : V ∈ 𝓝 (0 : E) := Filter.mem_of_superset hU₀nhds subset_closure
  have hVsymm : ∀ v ∈ V, -v ∈ V := by
    intro v hv
    have hmem : (Homeomorph.neg E) v ∈ (Homeomorph.neg E) '' closure U₀ := ⟨v, hv, rfl⟩
    rw [(Homeomorph.neg E).image_closure] at hmem
    simpa [V, hU₀symm] using hmem
  have hVF : V ⊆ F := closure_minimal (inter_subset_left.trans hUF) hFclosed
  have hx_not_mem : ∀ y ∈ closure S, x ∉ y +ᵥ V := by
    intro y hy hxy
    rcases hxy with ⟨v, hv, hvy⟩
    have hvy' : y + v = x := hvy
    have hxv : x + (-v) = y := by
      rw [← hvy']
      abel
    have hmemG : -v ∈ (fun w => x + w) ⁻¹' (closure S)ᶜ := hFG (hVF (hVsymm v hv))
    have : y ∈ (closure S)ᶜ := by simpa [hxv] using hmemG
    exact this hy
  -- Cover the compact set closure S by finitely many translates y +ᵥ interior V.
  have hScl_sub : closure S ⊆ K := closure_minimal hSK hK.isClosed
  have hScl_comp : IsCompact (closure S) := hK.of_isClosed_subset isClosed_closure hScl_sub
  have hopen_cov : ∀ y ∈ closure S, IsOpen (y +ᵥ interior V) :=
    fun y _ => isOpen_interior.vadd y
  have hcov : closure S ⊆ ⋃ y ∈ closure S, (y +ᵥ interior V) := by
    intro y hy
    refine mem_biUnion hy ?_
    exact ⟨0, mem_interior_iff_mem_nhds.mpr hVnhds, by simp⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hScl_comp.elim_finite_subcover_image hopen_cov hcov
  -- Define compact convex pieces C y = K ∩ (y +ᵥ V), none of which contains x.
  let C : E → Set E := fun y => K ∩ (y +ᵥ V)
  have hCcomp : ∀ y ∈ ht_fin.toFinset, IsCompact (C y) := fun y _ =>
    hK.inter_right (hVclosed.vadd y)
  have hCconv : ∀ y ∈ ht_fin.toFinset, Convex ℝ (C y) := fun y _ =>
    hKconv.inter (hVconv.vadd y)
  have hUcomp : IsCompact (convexHull ℝ (⋃ y ∈ ht_fin.toFinset, C y)) :=
    isCompact_convexHull_biUnion ht_fin.toFinset C hCcomp hCconv
  -- S ⊆ ⋃ y ∈ ht_fin.toFinset, C y, so K ⊆ closure (convexHull ℝ S) ⊆ convexHull ℝ (⋃ ...).
  have hS_sub_U : S ⊆ ⋃ y ∈ ht_fin.toFinset, C y := by
    intro z hz
    have hzcl : z ∈ closure S := subset_closure hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (ht_cov hzcl)
    refine mem_biUnion (ht_fin.mem_toFinset.mpr hy) ⟨hSK hz, ?_⟩
    exact (vadd_set_subset_vadd_set_iff.mpr interior_subset) hzy
  have hx_in_hull : x ∈ convexHull ℝ (⋃ y ∈ ht_fin.toFinset, C y) := by
    have hcl_sub : closure (convexHull ℝ S) ⊆ convexHull ℝ (⋃ y ∈ ht_fin.toFinset, C y) :=
      closure_minimal (convexHull_mono hS_sub_U) hUcomp.isClosed
    exact hcl_sub (hgen hx.1)
  -- Yet ⋃ y ∈ ht_fin.toFinset, C y ⊆ K \ {x}, contradicting that x is an extreme point of K.
  have hU_sub_diff : (⋃ y ∈ ht_fin.toFinset, C y) ⊆ K \ {x} := by
    intro z hz
    obtain ⟨y, hy, hzK, hzyV⟩ := mem_iUnion₂.mp hz
    refine ⟨hzK, ?_⟩
    rintro rfl
    exact hx_not_mem y (ht_sub (ht_fin.mem_toFinset.mp hy)) hzyV
  have hx_in_diff_hull : x ∈ convexHull ℝ (K \ {x}) :=
    convexHull_mono hU_sub_diff hx_in_hull
  exact (hKconv.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx).2 hx_in_diff_hull

/-- **Minimality of `closure (K.extremePoints ℝ)`.**
For any compact convex set `K` in a locally convex Hausdorff real TVS,
`closure (K.extremePoints ℝ)` is the least closed subset `F ⊆ K` whose closed convex hull
equals `K`. -/
theorem extremePoints_closure_isLeast [T2Space E] [LocallyConvexSpace ℝ E] {K : Set E}
    (hK : IsCompact K) (hKconv : Convex ℝ K) :
    IsLeast {F : Set E | IsClosed F ∧ F ⊆ K ∧ K = closure (convexHull ℝ F)}
      (closure (K.extremePoints ℝ)) := by
  refine ⟨⟨isClosed_closure, closure_minimal extremePoints_subset hK.isClosed, ?_⟩, ?_⟩
  · apply Subset.antisymm
    · calc K = closure (convexHull ℝ (K.extremePoints ℝ)) := krein_milman_theorem hK hKconv
        _ ⊆ closure (convexHull ℝ (closure (K.extremePoints ℝ))) :=
          closure_mono (convexHull_mono subset_closure)
    · exact closure_minimal
        (convexHull_min (closure_minimal extremePoints_subset hK.isClosed) hKconv)
        hK.isClosed
  · rintro F ⟨hFclosed, hFK, hFgen⟩
    have hsub : K.extremePoints ℝ ⊆ closure F :=
      milman_converse hK hKconv hFK hFgen.le
    rw [hFclosed.closure_eq] at hsub
    exact closure_minimal hsub hFclosed

end MilmanConverse

/-! ### Section 4: Concrete Extreme-Point Characterizations & Non-Dualizability of `c₀` -/

section ConcreteExamples

/-- Standard probability simplex `Δ_n = {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}`. -/
def stdSimplexSet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- **Extreme points of the standard probability simplex `Δ_n`.**
The extreme points of `Δ_n` are precisely the standard basis vectors `e_i = Pi.single i 1`. -/
theorem extremePoints_stdSimplex (n : ℕ) :
    (stdSimplexSet n).extremePoints ℝ = Set.range (fun i : Fin n => Pi.single i (1 : ℝ)) := by
  ext x
  constructor
  · intro hx
    have hsum1 : ∑ i : Fin n, x i = 1 := hx.1.2
    have hpos : ∃ i : Fin n, 0 < x i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin n, x i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
      linarith
    obtain ⟨i, hi⟩ := hpos
    have hxi_le : x i ≤ 1 := by
      have := Finset.single_le_sum (f := x) (fun j _ => hx.1.1 j) (Finset.mem_univ i)
      linarith
    have hxi_eq : x i = 1 := by
      by_contra hne
      have hlt : x i < 1 := lt_of_le_of_ne hxi_le hne
      set t : ℝ := x i
      have h1mt : 0 < 1 - t := sub_pos.mpr hlt
      let u : Fin n → ℝ := Pi.single i 1
      let v : Fin n → ℝ := (1 - t)⁻¹ • (x - t • u)
      have hu : u ∈ stdSimplexSet n := by
        refine ⟨fun j => ?_, by simp [u]⟩
        by_cases hji : j = i
        · subst hji; simp [u]
        · simp [u, Pi.single_eq_of_ne hji]
      have hv : v ∈ stdSimplexSet n := by
        refine ⟨fun j => ?_, ?_⟩
        · simp only [v, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          refine mul_nonneg (inv_nonneg.mpr h1mt.le) ?_
          by_cases hji : j = i
          · subst hji; simp [u, t]
          · simp [u, Pi.single_eq_of_ne hji, hx.1.1 j]
        · simp only [v, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, hsum1, ← Finset.mul_sum, hu.2, mul_one]
          exact inv_mul_cancel₀ h1mt.ne'
      have hseg : x ∈ openSegment ℝ u v := by
        refine ⟨t, 1 - t, hi, h1mt, add_sub_cancel t 1, ?_⟩
        ext j
        simp only [v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ h1mt.ne', one_mul]
        ring
      have hux : u = x := hx.2 hu hv hseg
      have : x i = 1 := by simpa [u] using congr_fun hux.symm i
      exact hne this
    refine ⟨i, ?_⟩
    ext j
    dsimp only
    by_cases hji : j = i
    · subst hji; simp [hxi_eq]
    · rw [Pi.single_eq_of_ne hji]
      have hsum_rest : ∑ k ∈ Finset.univ.erase i, x k = 0 := by
        have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
        linarith
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => hx.1.1 k).mp hsum_rest j hjmem).symm
  · rintro ⟨i, rfl⟩
    have hei : Pi.single i (1 : ℝ) ∈ stdSimplexSet n := by
      refine ⟨fun j => ?_, by simp⟩
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]
    refine ⟨hei, ?_⟩
    intro y₁ hy₁ y₂ hy₂ hseg
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hzero : ∀ j ≠ i, y₁ j = 0 := by
      intro j hji
      have hj := congr_fun hcomb j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hji] at hj
      have h1 : 0 ≤ a * y₁ j := mul_nonneg ha.le (hy₁.1 j)
      have h2 : 0 ≤ b * y₂ j := mul_nonneg hb.le (hy₂.1 j)
      exact (mul_eq_zero.mp (by linarith)).resolve_left ha.ne'
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same]
      have hrest : ∑ k ∈ Finset.univ.erase j, y₁ k = 0 :=
        Finset.sum_eq_zero fun k hk => hzero k (Finset.mem_erase.mp hk).1
      have := Finset.add_sum_erase Finset.univ y₁ (Finset.mem_univ j)
      linarith [hy₁.2]
    · simp [Pi.single_eq_of_ne hji, hzero j hji]

/-- Extreme points of a closed interval `[a, b]` (with `a ≤ b`) are its endpoints `{a, b}`. -/
theorem extremePoints_Icc {a b : ℝ} (hab : a ≤ b) :
    (Set.Icc a b).extremePoints ℝ = {a, b} := by
  ext x
  constructor
  · intro hx
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have hlt1 : a < x := lt_of_le_of_ne hx.1.1 (Ne.symm hne.1)
    have hlt2 : x < b := lt_of_le_of_ne hx.1.2 hne.2
    set ε : ℝ := min (x - a) (b - x)
    have hε : 0 < ε := lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2)
    have hm1 : x - ε ∈ Set.Icc a b :=
      ⟨by linarith [min_le_left (x - a) (b - x)], by linarith⟩
    have hm2 : x + ε ∈ Set.Icc a b :=
      ⟨by linarith, by linarith [min_le_right (x - a) (b - x)]⟩
    have hseg : x ∈ openSegment ℝ (x - ε) (x + ε) :=
      ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by positivity, by positivity, by norm_num, by ring⟩
    have := hx.2 hm1 hm2 hseg
    linarith
  · rintro (rfl | rfl)
    · refine ⟨⟨le_rfl, hab⟩, ?_⟩
      rintro y₁ ⟨hy₁a, _⟩ y₂ ⟨hy₂a, _⟩ ⟨s, t, hs, ht, hst, hcomb⟩
      simp only [smul_eq_mul] at hcomb
      have h1 : 0 ≤ s * (y₁ - x) := mul_nonneg hs.le (sub_nonneg.mpr hy₁a)
      have h2 : 0 ≤ t * (y₂ - x) := mul_nonneg ht.le (sub_nonneg.mpr hy₂a)
      have hsum : s * (y₁ - x) + t * (y₂ - x) = 0 := by
        have hstx : s * x + t * x = x := by rw [← add_mul, hst, one_mul]
        linarith
      have hz : s * (y₁ - x) = 0 := by linarith
      have := (mul_eq_zero.mp hz).resolve_left hs.ne'
      linarith
    · refine ⟨⟨hab, le_rfl⟩, ?_⟩
      rintro y₁ ⟨_, hy₁b⟩ y₂ ⟨_, hy₂b⟩ ⟨s, t, hs, ht, hst, hcomb⟩
      simp only [smul_eq_mul] at hcomb
      have h1 : 0 ≤ s * (x - y₁) := mul_nonneg hs.le (sub_nonneg.mpr hy₁b)
      have h2 : 0 ≤ t * (x - y₂) := mul_nonneg ht.le (sub_nonneg.mpr hy₂b)
      have hsum : s * (x - y₁) + t * (x - y₂) = 0 := by
        have hstx : s * x + t * x = x := by rw [← add_mul, hst, one_mul]
        linarith
      have hz : s * (x - y₁) = 0 := by linarith
      have := (mul_eq_zero.mp hz).resolve_left hs.ne'
      linarith

/-- **Extreme points of the hypercube `[-1, 1]^n` (unit ball of `ℓ^∞(Fin n)`).**
The extreme points are precisely the vertices `{x | ∀ i, |x i| = 1}`. -/
theorem extremePoints_linfty_ball (n : ℕ) :
    ({x : Fin n → ℝ | ∀ i, |x i| ≤ 1}).extremePoints ℝ =
      {x : Fin n → ℝ | ∀ i, |x i| = 1} := by
  have hpi : {x : Fin n → ℝ | ∀ i, |x i| ≤ 1} =
      Set.univ.pi (fun _ : Fin n => Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp [Pi.le_def, abs_le, forall_and]
  rw [hpi, extremePoints_pi]
  ext x
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left,
    extremePoints_Icc (by norm_num : (-1 : ℝ) ≤ 1),
    mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1), or_comm]

/-- **Extreme points of the `ℓ¹(Fin n)` closed unit ball (`n > 0`).**
For `n > 0`, the extreme points of `{x : Fin n → ℝ | ∑ i, |x i| ≤ 1}` are precisely the
`2n` signed standard basis vectors `{±e_i}`. -/
theorem extremePoints_l1_ball {n : ℕ} (hn : 0 < n) :
    ({x : Fin n → ℝ | ∑ i, |x i| ≤ 1}).extremePoints ℝ =
      {x : Fin n → ℝ |
        ∃ (s : ℝ) (i : Fin n), (s = 1 ∨ s = -1) ∧ x = s • Pi.single i (1 : ℝ)} := by
  ext x
  constructor
  · intro hx
    -- First show ∑ i, |x i| = 1.
    have hnorm1 : ∑ i : Fin n, |x i| = 1 := by
      by_contra hne
      have hlt : ∑ i : Fin n, |x i| < 1 := lt_of_le_of_ne hx.1 hne
      set ε : ℝ := 1 - ∑ i : Fin n, |x i|
      have hε : 0 < ε := sub_pos.mpr hlt
      let i₀ : Fin n := ⟨0, hn⟩
      let e : Fin n → ℝ := ε • Pi.single i₀ 1
      have he_sum : ∑ j : Fin n, |e j| = ε := by
        have : ∀ j : Fin n, |e j| = if j = i₀ then ε else 0 := by
          intro j
          by_cases hji : j = i₀
          · subst hji; simp [e, abs_of_pos hε]
          · simp [e, hji]
        simp_rw [this]
        simp
      have hp : ∑ j : Fin n, |(x + e) j| ≤ 1 := by
        calc ∑ j, |x j + e j| ≤ ∑ j, (|x j| + |e j|) :=
              Finset.sum_le_sum fun j _ => abs_add_le _ _
          _ = (∑ j, |x j|) + ∑ j, |e j| := Finset.sum_add_distrib
          _ = 1 := by rw [he_sum]; ring
      have hm : ∑ j : Fin n, |(x - e) j| ≤ 1 := by
        calc ∑ j, |x j - e j| ≤ ∑ j, (|x j| + |e j|) :=
              Finset.sum_le_sum fun j _ => abs_sub _ _
          _ = (∑ j, |x j|) + ∑ j, |e j| := Finset.sum_add_distrib
          _ = 1 := by rw [he_sum]; ring
      have hseg : x ∈ openSegment ℝ (x + e) (x - e) := by
        refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by positivity, by positivity, by norm_num, ?_⟩
        module
      have heq : x + e = x := hx.2 hp hm hseg
      have : e i₀ = 0 := by
        have := congr_fun heq i₀
        simp only [Pi.add_apply] at this
        linarith
      simp [e] at this
      linarith
    -- Pick a coordinate i with |x i| > 0, and show |x i| = 1.
    have hex : ∃ i : Fin n, 0 < |x i| := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin n, |x i| ≤ 0 := Finset.sum_nonpos fun i _ => hall i
      linarith
    obtain ⟨i, hi⟩ := hex
    have hxi_le : |x i| ≤ 1 := by
      have := Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
      linarith
    set s : ℝ := if 0 ≤ x i then 1 else -1
    have hs_cases : s = 1 ∨ s = -1 := by
      by_cases h : 0 ≤ x i <;> simp [s, h]
    have hs_abs : |s| = 1 := by
      rcases hs_cases with h | h <;> simp [h]
    have hs_mul : s * |x i| = x i := by
      by_cases h : 0 ≤ x i
      · simp [s, h, abs_of_nonneg h]
      · push Not at h
        simp [s, not_le.mpr h, abs_of_neg h]
    have hxi_eq : |x i| = 1 := by
      by_contra hne
      have hlt : |x i| < 1 := lt_of_le_of_ne hxi_le hne
      set t : ℝ := |x i|
      have h1mt : 0 < 1 - t := sub_pos.mpr hlt
      let u : Fin n → ℝ := s • Pi.single i 1
      let v : Fin n → ℝ := (1 - t)⁻¹ • (x - t • u)
      have hu : ∑ j : Fin n, |u j| ≤ 1 := by
        have : ∀ j : Fin n, |u j| = if j = i then 1 else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji; simp [u, hs_abs]
          · simp [u, hji]
        simp_rw [this]
        simp
      have hv : ∑ j : Fin n, |v j| ≤ 1 := by
        have hvi : v i = 0 := by
          simp only [v, u, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          rw [mul_comm t s, hs_mul, sub_self, mul_zero]
        have hvj : ∀ j ≠ i, |v j| = (1 - t)⁻¹ * |x j| := by
          intro j hji
          simp only [v, u, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hji, smul_eq_mul,
            mul_zero, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr h1mt)]
        have hsum_v :
            ∑ j : Fin n, |v j| = (1 - t)⁻¹ * ∑ j ∈ Finset.univ.erase i, |x j| := by
          rw [← Finset.add_sum_erase Finset.univ (fun j => |v j|) (Finset.mem_univ i),
            hvi, abs_zero, zero_add, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j hj => hvj j (Finset.mem_erase.mp hj).1
        have hsum_rest : ∑ j ∈ Finset.univ.erase i, |x j| = 1 - t := by
          have := Finset.add_sum_erase Finset.univ (fun j => |x j|) (Finset.mem_univ i)
          linarith
        rw [hsum_v, hsum_rest, inv_mul_cancel₀ h1mt.ne']
      have hseg : x ∈ openSegment ℝ u v := by
        refine ⟨t, 1 - t, hi, h1mt, add_sub_cancel t 1, ?_⟩
        ext j
        simp only [v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ h1mt.ne', one_mul]
        ring
      have hux : u = x := hx.2 hu hv hseg
      have : |x i| = 1 := by
        have := congr_fun hux.symm i
        simp only [u, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at this
        rw [this, hs_abs]
      exact hne this
    refine ⟨s, i, hs_cases, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      rw [← hs_mul, hxi_eq, mul_one]
    · rw [Pi.smul_apply, Pi.single_eq_of_ne hji, smul_zero]
      have hsum_rest : ∑ k ∈ Finset.univ.erase i, |x k| = 0 := by
        have := Finset.add_sum_erase Finset.univ (fun k => |x k|) (Finset.mem_univ i)
        linarith
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have habs0 : |x j| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => abs_nonneg _).mp hsum_rest j hjmem
      exact abs_eq_zero.mp habs0
  · rintro ⟨s, i, hs, rfl⟩
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hmem : ∑ j : Fin n, |(s • Pi.single i (1 : ℝ)) j| ≤ 1 := by
      have : ∀ j : Fin n, |(s • Pi.single i (1 : ℝ)) j| = if j = i then 1 else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [hs_abs]
        · simp [hji]
      simp_rw [this]
      simp
    refine ⟨hmem, ?_⟩
    intro y₁ hy₁ y₂ hy₂ hseg
    change ∑ j, |y₁ j| ≤ 1 at hy₁
    change ∑ j, |y₂ j| ≤ 1 at hy₂
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hi := congr_fun hcomb i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hi
    have hle1 : s * y₁ i ≤ 1 := by
      have h1 : |y₁ i| ≤ 1 := by
        have := Finset.single_le_sum (f := fun j => |y₁ j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ i)
        linarith
      calc s * y₁ i ≤ |s * y₁ i| := le_abs_self _
        _ = |s| * |y₁ i| := abs_mul _ _
        _ = |y₁ i| := by rw [hs_abs, one_mul]
        _ ≤ 1 := h1
    have hle2 : s * y₂ i ≤ 1 := by
      have h2 : |y₂ i| ≤ 1 := by
        have := Finset.single_le_sum (f := fun j => |y₂ j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ i)
        linarith
      calc s * y₂ i ≤ |s * y₂ i| := le_abs_self _
        _ = |s| * |y₂ i| := abs_mul _ _
        _ = |y₂ i| := by rw [hs_abs, one_mul]
        _ ≤ 1 := h2
    have hcomb_s : a * (s * y₁ i) + b * (s * y₂ i) = 1 := by
      calc a * (s * y₁ i) + b * (s * y₂ i)
          = s * (a * y₁ i + b * y₂ i) := by ring
        _ = s * s := by rw [hi]
        _ = 1 := hs_sq
    have hsum0 : a * (1 - s * y₁ i) + b * (1 - s * y₂ i) = 0 := by nlinarith
    have hs1 : s * y₁ i = 1 := by
      have h1 : 0 ≤ a * (1 - s * y₁ i) := mul_nonneg ha.le (sub_nonneg.mpr hle1)
      have h2 : 0 ≤ b * (1 - s * y₂ i) := mul_nonneg hb.le (sub_nonneg.mpr hle2)
      have := (mul_eq_zero.mp (by linarith : a * (1 - s * y₁ i) = 0)).resolve_left ha.ne'
      linarith
    have hy₁i : y₁ i = s := by
      calc y₁ i = (s * s) * y₁ i := by rw [hs_sq, one_mul]
        _ = s * (s * y₁ i) := by ring
        _ = s := by rw [hs1, mul_one]
    ext j
    by_cases hji : j = i
    · subst hji; simp [hy₁i]
    · rw [Pi.smul_apply, Pi.single_eq_of_ne hji, smul_zero]
      have hsum_rest : ∑ k ∈ Finset.univ.erase i, |y₁ k| = 0 := by
        have h1 := Finset.add_sum_erase Finset.univ (fun k => |y₁ k|) (Finset.mem_univ i)
        have hnonneg : 0 ≤ ∑ k ∈ Finset.univ.erase i, |y₁ k| :=
          Finset.sum_nonneg fun k _ => abs_nonneg _
        rw [hy₁i, hs_abs] at h1
        linarith
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      exact abs_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => abs_nonneg _).mp hsum_rest j hjmem)

/-- **Extreme points of the Euclidean / Hilbert closed unit ball.**
In any nontrivial real inner product space `H`, the extreme points of `Metric.closedBall 0 1`
are precisely the unit sphere `Metric.sphere 0 1`. -/
theorem extremePoints_hilbert_closedBall {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    (Metric.closedBall (0 : H) 1).extremePoints ℝ = Metric.sphere (0 : H) 1 := by
  ext x
  constructor
  · intro hx
    have hle : ‖x‖ ≤ 1 := by simpa using hx.1
    rw [Metric.mem_sphere, dist_zero_right]
    by_contra hne
    have hlt : ‖x‖ < 1 := lt_of_le_of_ne hle hne
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let y : H := ((1 - ‖x‖) / ‖v‖) • v
    have hynorm : ‖y‖ = 1 - ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hle) hvnorm.le),
        div_mul_cancel₀ _ hvnorm.ne']
    have hp : x + y ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [norm_add_le x y]
    have hm : x - y ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [norm_sub_le x y]
    have hseg : x ∈ openSegment ℝ (x + y) (x - y) := by
      refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by positivity, by positivity, by norm_num, ?_⟩
      module
    have heq : x + y = x := hx.2 hp hm hseg
    have hy0 : y = 0 := by
      have := sub_eq_zero.mpr heq
      simpa [add_sub_cancel_left] using this
    rw [hy0, norm_zero] at hynorm
    linarith
  · intro hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    refine ⟨by simp [hx], ?_⟩
    intro u hu v hv hseg
    rw [Metric.mem_closedBall, dist_zero_right] at hu hv
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    -- Exact Hilbert-space identity: a*b*‖u - v‖² = a*‖u‖² + b*‖v‖² - ‖a•u + b•v‖².
    have hid :
        a * b * ‖u - v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 := by
      have h1 : ‖a • u + b • v‖ ^ 2 =
          a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * inner ℝ u v + b ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
          Real.norm_of_nonneg hb.le, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        ring
      have h2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 :=
        norm_sub_sq_real u v
      rw [h1, h2]
      have ha1 : a * (1 - a) = a * b := by nlinarith
      have hb1 : b * (1 - b) = a * b := by nlinarith
      nlinarith
    have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    have hx2 : ‖a • u + b • v‖ ^ 2 = 1 := by rw [hcomb, hx, one_pow]
    have hle0 : a * b * ‖u - v‖ ^ 2 ≤ 0 := by
      rw [hid, hx2]
      nlinarith
    have hge0 : 0 ≤ a * b * ‖u - v‖ ^ 2 := by positivity
    have hzero : a * b * ‖u - v‖ ^ 2 = 0 := le_antisymm hle0 hge0
    have hnorm0 : ‖u - v‖ ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left (mul_pos ha hb).ne'
    have huv : u = v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    subst huv
    rw [← hcomb, ← add_smul, hab, one_smul]

/-! #### The Banach space `c₀` and its non-dualizability -/

/-- The classical Banach space `c₀` of real sequences vanishing at infinity, equipped with the
supremum norm, modeled as `ZeroAtInftyContinuousMap ℕ ℝ` (`C₀(ℕ, ℝ)`). -/
abbrev c0 : Type := ZeroAtInftyContinuousMap ℕ ℝ

/-- Every element of `c₀` is a real sequence tending to `0` as `n → ∞`. -/
theorem c0_tendsto_zero (f : c0) : Tendsto f atTop (nhds 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hmem : f ⁻¹' Metric.ball (0 : ℝ) ε ∈ Filter.cocompact ℕ :=
    f.zero_at_infty' (Metric.ball_mem_nhds 0 hε)
  obtain ⟨K, hKcomp, hKsub⟩ := Filter.mem_cocompact.mp hmem
  have hKfin : K.Finite := hKcomp.finite_of_discrete
  obtain ⟨N, hN⟩ := hKfin.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  have hnK : n ∉ K := fun h => by have := hN h; omega
  exact hKsub hnK

/-- Construct an element of `c₀` from any real sequence tending to `0` at infinity. -/
def c0.ofTendsto (f : ℕ → ℝ) (hf : Tendsto f atTop (nhds 0)) : c0 where
  toFun := f
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    intro U hU
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp (hf hU)
    refine Filter.mem_cocompact.mpr ⟨Set.Iio N, (Set.finite_lt_nat N).isCompact, ?_⟩
    intro n hn
    exact hN n (not_lt.mp hn)

@[simp]
lemma c0.ofTendsto_apply (f : ℕ → ℝ) (hf : Tendsto f atTop (nhds 0)) (n : ℕ) :
    c0.ofTendsto f hf n = f n :=
  rfl

/-- **The closed unit ball of `c₀` has no extreme points.**
For every `f ∈ c₀` with `‖f‖ ≤ 1`, since `f n → 0` there is `N` with `|f N| < 1 / 2`;
perturbing the `N`-th coordinate by `± 1 / 2` writes `f` as the midpoint of two distinct
points in the closed unit ball of `c₀`. -/
theorem c0_unitBall_no_extremePoints :
    (Metric.closedBall (0 : c0) 1).extremePoints ℝ = ∅ := by
  ext f
  simp only [mem_empty_iff_false, iff_false]
  intro hf
  have hfnorm : ‖f‖ ≤ 1 := by simpa using hf.1
  have hconv : Tendsto f atTop (nhds 0) := c0_tendsto_zero f
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv) (1 / 2 : ℝ) (by norm_num)
  have hfN : |f N| < 1 / 2 := by
    have := hN N le_rfl
    simpa [Real.dist_eq] using this
  -- Define the bump sequence δ_N = (1/2) • e_N in c₀.
  let δ : c0 := c0.ofTendsto (Pi.single N (1 / 2 : ℝ) : ℕ → ℝ) (by
    refine Metric.tendsto_atTop.mpr fun ε hε => ⟨N + 1, fun n hn => ?_⟩
    have hne : n ≠ N := by omega
    simpa [Pi.single_eq_of_ne hne] using hε)
  have hδ_apply : ∀ n, δ n = (Pi.single N (1 / 2 : ℝ) : ℕ → ℝ) n := fun _ => rfl
  have hle_coord : ∀ n, |f n| ≤ 1 := fun n => by
    have h1 : ‖f.toBCF n‖ ≤ ‖f.toBCF‖ :=
      BoundedContinuousFunction.norm_coe_le_norm f.toBCF n
    rw [ZeroAtInftyContinuousMap.toBCF_apply, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      Real.norm_eq_abs] at h1
    exact h1.trans hfnorm
  have hplus : f + δ ∈ Metric.closedBall (0 : c0) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro n
    rw [ZeroAtInftyContinuousMap.toBCF_apply, ZeroAtInftyContinuousMap.add_apply, hδ_apply,
      Real.norm_eq_abs]
    by_cases hn : n = N
    · subst hn
      simp only [Pi.single_eq_same]
      calc |f n + 1 / 2| ≤ |f n| + |1 / 2| := abs_add_le _ _
        _ ≤ 1 := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    · simp [Pi.single_eq_of_ne hn, hle_coord n]
  have hminus : f - δ ∈ Metric.closedBall (0 : c0) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro n
    rw [ZeroAtInftyContinuousMap.toBCF_apply, ZeroAtInftyContinuousMap.sub_apply, hδ_apply,
      Real.norm_eq_abs]
    by_cases hn : n = N
    · subst hn
      simp only [Pi.single_eq_same]
      calc |f n - 1 / 2| ≤ |f n| + |1 / 2| := abs_sub _ _
        _ ≤ 1 := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    · simp [Pi.single_eq_of_ne hn, hle_coord n]
  have hseg : f ∈ openSegment ℝ (f + δ) (f - δ) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by positivity, by positivity, by norm_num, ?_⟩
    module
  have heq : f + δ = f := hf.2 hplus hminus hseg
  have hN_eq : (f + δ) N = f N := congrArg (fun g : c0 => g N) heq
  rw [ZeroAtInftyContinuousMap.add_apply, hδ_apply, Pi.single_eq_same] at hN_eq
  linarith

/-- **Krein–Milman Non-Dualizability of `c₀`.**
The Banach space `c₀` is NOT linearly isometrically isomorphic to the strong dual
`StrongDual ℝ E` of any real seminormed (in particular Banach) space `E`.

*Proof:* Any dual unit ball has at least one extreme point by the weak-* Krein–Milman theorem
(`strongDual_closedBall_extremePoints_nonempty`), whereas the closed unit ball of `c₀` has no
extreme points (`c0_unitBall_no_extremePoints`), and linear isometries preserve both the closed
unit ball and its extreme points. -/
theorem c0_not_isometric_strongDual (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsEmpty (c0 ≃ₗᵢ[ℝ] StrongDual ℝ E) := by
  refine ⟨fun e => ?_⟩
  have hball : e.toLinearEquiv '' Metric.closedBall (0 : c0) 1 =
      Metric.closedBall (0 : StrongDual ℝ E) 1 := by
    ext φ
    constructor
    · rintro ⟨f, hf, rfl⟩
      simpa using hf
    · intro hφ
      refine ⟨e.symm φ, ?_, by simp⟩
      simpa using hφ
  obtain ⟨φ, hφ⟩ := strongDual_closedBall_extremePoints_nonempty E
  rw [← hball, ← image_extremePoints_linearEquiv e.toLinearEquiv] at hφ
  rw [c0_unitBall_no_extremePoints, image_empty] at hφ
  exact hφ

end ConcreteExamples

end SovietLean.KreinMilman1940
