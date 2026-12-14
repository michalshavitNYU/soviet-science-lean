module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Gelfand & Naimark (1943), *On the imbedding of normed rings into the ring of operators*

Entry: `entries/analysis/1943-gelfand-naimark-imbedding-normed-rings/`.

Gelfand and Naimark's landmark 1943 paper (*Mat. Sbornik* (N.S.) 12(54), 197–217) axiomatizes
abstract $C^*$-algebras ("normed rings with involution") and establishes both of the fundamental
representation theorems that bear their name:

- **Theorem 1 (Non-commutative Gelfand–Naimark theorem)**: Every unital $C^*$-algebra $A$ admits an
  isometric unital $*$-representation into the algebra $\mathcal{B}(H)$ of bounded linear operators
  on some Hilbert space $H$ (and hence is isometrically $*$-isomorphic to a norm-closed
  self-adjoint subalgebra of $\mathcal{B}(H)$). The non-unital version follows via unitization.
- **Theorem 2 (Commutative Gelfand–Naimark theorem)**: Every unital commutative $C^*$-algebra $A$
  is isometrically $*$-isomorphic to the algebra $C(X, \mathbb{C})$ of all continuous complex-valued
  functions on a compact Hausdorff space $X$ (namely its space of maximal ideals / character space),
  via the Gelfand transform. In the non-unital commutative case, $A \cong C_0(X, \mathbb{C})$ for a
  locally compact Hausdorff space $X$.

## Match with the original paper

In the 1943 paper, Gelfand and Naimark start from a complex unital Banach algebra $R$ equipped with
a conjugate-linear anti-multiplicative involution $x \mapsto x^*$ satisfying:
- $\|x^* x\| = \|x^*\| \|x\|$,
- $\|x^*\| = \|x\|$ (Axiom 5),
- $e + x^* x$ is invertible for all $x \in R$ (Axiom 6).

In Mathlib, a unital complex $C^*$-algebra `[CStarAlgebra A]` assumes the modern $C^*$-identity
`‖x‖ * ‖x‖ ≤ ‖star x * x‖` (`CStarRing`), from which both $\|x^*\| = \|x\|$ (`norm_star_eq`) and
the invertibility of $1 + x^* x$ (`isUnit_one_add_star_mul_self`, proved later by Fukamiya,
Kelley–Vaught, and Kaplansky, and established here via Mathlib's continuous functional calculus and
spectral order) follow as theorems.

## What this file proves

1. `norm_star_eq`: In any $C^*$-ring, `‖star x‖ = ‖x‖` and `‖star x * x‖ = ‖x‖ ^ 2`.
2. `isUnit_one_add_star_mul_self`: In any unital $C^*$-algebra, `1 + star x * x` is invertible
   (Gelfand–Naimark's 6th axiom deduced as a theorem).
3. `spectrum_selfAdjoint_real`: Self-adjoint elements have real spectrum.
4. `spectralRadius_eq_norm_of_normal`: For normal (in particular self-adjoint) elements, the
   spectral radius equals the norm.
5. `character_map_star`: Every character on a unital $C^*$-algebra is automatically $*$-preserving.
6. `commutative_gelfand_naimark` (**Theorem 2**, unital): The character space is compact Hausdorff
   and `gelfandStarTransform A : A ≃⋆ₐ[ℂ] C(characterSpace ℂ A, ℂ)` is a bijective isometric
   $*$-isomorphism.
7. `commutative_gelfand_naimark_nonunital` (**Theorem 2**, non-unital): Every non-unital
   commutative $C^*$-algebra is isometrically $*$-isomorphic to `C₀(X, ℂ)` for a locally compact
   Hausdorff space `X`.
8. `positive_functional_cauchy_schwarz`: Cauchy–Schwarz inequality for positive linear functionals.
9. `positive_functional_iff_norm_eq_map_one`: A bounded linear functional on a unital $C^*$-algebra
   is positive iff `‖f‖ = f 1`.
10. `exists_norm_attaining_state`: For every element `a` of a nontrivial unital $C^*$-algebra, there
    exists a state `f` with `f 1 = 1` and `f (star a * a) = ‖a‖ ^ 2` (proved via Theorem 2 on
    $C^*(1, a^* a)$ and the Hahn–Banach extension theorem).
11. `gns_representation`: For every positive linear functional `f`, the GNS construction yields a
    unital $*$-representation on `f.GNS` with a cyclic vector `ξ` satisfying
    `⟪ξ, π a ξ⟫_ℂ = f a`, `‖π a ξ‖ ^ 2 = f (star a * a)`, and `‖π a‖ ≤ ‖a‖`.
12. `noncommutative_gelfand_naimark` (**Theorem 1**, unital): Every unital $C^*$-algebra admits an
    isometric unital $*$-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` on a Hilbert space `H`
    (constructed as the $\ell^2$-Hilbert direct sum of the GNS representations for norm-attaining
    states).
13. `noncommutative_gelfand_naimark_nonunital` (**Theorem 1**, non-unital): Every non-unital
    $C^*$-algebra admits an isometric non-unital $*$-representation `π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)`
    on a Hilbert space `H` (via unitization).

## Mathlib credits

Foundational results, Gelfand duality, positive functionals, the GNS construction, Hahn–Banach,
and Hilbert sums are drawn from Mathlib:
- `Mathlib.Analysis.CStarAlgebra.Basic` & `ContinuousFunctionalCalculus.Order` (Frédéric Dupuis)
- `Mathlib.Analysis.CStarAlgebra.Spectrum`, `GelfandDuality`, `Unitization` (Jireh Loreaux)
- `Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal` (Gregory Wickham)
- `Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional` (Monica Omar)
- `Mathlib.Analysis.InnerProductSpace.l2Space` (Heather Macbeth)
- `Mathlib.Analysis.Normed.Module.HahnBanach` (Yury Kudryashov, Heather Macbeth)
-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder ENNReal InnerProductSpace NNReal ZeroAtInfty

namespace SovietLean.GelfandNaimark1943

universe u

/-! ### Section 1: Foundational properties of $C^*$-algebras -/

/-- **Isometry of the involution and $C^*$-identity**: in any $C^*$-ring, `‖star x‖ = ‖x‖` and
`‖star x * x‖ = ‖x‖ ^ 2`. -/
theorem norm_star_eq {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] (x : A) :
    ‖star x‖ = ‖x‖ ∧ ‖star x * x‖ = ‖x‖ ^ 2 :=
  ⟨norm_star x, by rw [CStarRing.norm_star_mul_self, sq]⟩

/-- **Invertibility of `1 + x* x`** (Gelfand–Naimark's 6th axiom deduced as a theorem in any unital
$C^*$-algebra via the spectral order). -/
theorem isUnit_one_add_star_mul_self {A : Type*} [CStarAlgebra A] (x : A) :
    IsUnit (1 + star x * x) := by
  nontriviality A
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have h1 : algebraMap ℝ A 1 ≤ 1 + star x * x := by
    rw [map_one]
    exact le_add_of_nonneg_right (star_mul_self_nonneg x)
  have hpos : ∀ r ∈ spectrum ℝ (1 + star x * x), 0 < r :=
    (CFC.exists_pos_algebraMap_le_iff (1 + star x * x)).mp ⟨1, one_pos, h1⟩
  have hzero : (0 : ℝ) ∉ spectrum ℝ (1 + star x * x) := fun h0 => lt_irrefl 0 (hpos 0 h0)
  rw [← spectrum.zero_notMem_iff ℝ]
  exact hzero

/-- **Self-adjoint elements have real spectrum**: every element of the complex spectrum of a
self-adjoint element in a unital $C^*$-algebra has imaginary part zero. -/
theorem spectrum_selfAdjoint_real {A : Type*} [CStarAlgebra A] {x : A}
    (hx : IsSelfAdjoint x) {z : ℂ} (hz : z ∈ spectrum ℂ x) : z.im = 0 :=
  hx.im_eq_zero_of_mem_spectrum hz

/-- **Spectral radius equals norm for normal (and in particular self-adjoint) elements** in a
unital $C^*$-algebra. -/
theorem spectralRadius_eq_norm_of_normal {A : Type*} [CStarAlgebra A] (x : A)
    [IsStarNormal x] : spectralRadius ℂ x = ‖x‖₊ :=
  IsStarNormal.spectralRadius_eq_nnnorm x

/-- **Characters are automatically $*$-preserving**: every multiplicative linear functional on a
unital $C^*$-algebra satisfies `φ (star x) = star (φ x)`. -/
theorem character_map_star {A : Type*} [CStarAlgebra A]
    (φ : WeakDual.characterSpace ℂ A) (x : A) :
    φ (star x) = star (φ x) :=
  map_star φ x

/-! ### Section 2: Commutative Gelfand–Naimark Theorem (Theorem 2) -/

/-- **Theorem 2 (Commutative Gelfand–Naimark theorem, unital case)**: for every unital commutative
$C^*$-algebra `A`, its character space `WeakDual.characterSpace ℂ A` is compact Hausdorff, and the
Gelfand transform `gelfandStarTransform A : A ≃⋆ₐ[ℂ] C(WeakDual.characterSpace ℂ A, ℂ)` is a
bijective isometric $*$-isomorphism. -/
theorem commutative_gelfand_naimark {A : Type*} [CommCStarAlgebra A] :
    CompactSpace (WeakDual.characterSpace ℂ A) ∧
    T2Space (WeakDual.characterSpace ℂ A) ∧
    Isometry (gelfandStarTransform A) ∧
    Function.Bijective (gelfandStarTransform A) :=
  ⟨inferInstance, inferInstance, gelfandTransform_isometry A, gelfandTransform_bijective A⟩

section NonUnitalCommutative

private noncomputable def unitizationFstCharacter (A : Type*) [NonUnitalCommCStarAlgebra A] :
    WeakDual.characterSpace ℂ (Unitization ℂ A) :=
  ⟨{ toFun := fun x => x.fst
     map_add' := fun _ _ => Unitization.fst_add _ _
     map_smul' := fun _ _ => Unitization.fst_smul _ _
     cont := Unitization.continuous_fst },
   ⟨fun h => by
      have h2 := congr_arg (fun f : WeakDual ℂ (Unitization ℂ A) => f 1) h
      change (1 : Unitization ℂ A).fst = 0 at h2
      simp at h2,
    fun x y => Unitization.fst_mul x y⟩⟩

private lemma unitizationFstCharacter_apply {A : Type*} [NonUnitalCommCStarAlgebra A]
    (x : Unitization ℂ A) :
    unitizationFstCharacter A x = x.fst :=
  rfl

/-- Extension of a `C₀` function on the punctured compact Hausdorff space `{x : K // x ≠ p}` by
zero at `p`. -/
private noncomputable def extendByZero {K : Type*} [DecidableEq K] [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (p : K) (g : C₀({x : K // x ≠ p}, ℂ)) : C(K, ℂ) where
  toFun x := if h : x = p then 0 else g ⟨x, h⟩
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = p
    · subst hx
      rw [ContinuousAt]
      simp only [↓reduceDIte]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hmem : Metric.ball (0 : ℂ) ε ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hε
      have hpre := g.zero_at_infty' hmem
      rw [Filter.mem_map, Filter.mem_cocompact] at hpre
      obtain ⟨t, ht_cpct, ht_sub⟩ := hpre
      let s : Set K := Subtype.val '' t
      have hs_closed : IsClosed s := (ht_cpct.image continuous_subtype_val).isClosed
      have hp_not_mem : x ∉ s := by
        rintro ⟨y, -, hy⟩
        exact y.2 hy
      have hopen : IsOpen sᶜ := hs_closed.isOpen_compl
      filter_upwards [hopen.mem_nhds hp_not_mem] with y hy
      by_cases hyx : y = x
      · simp [hyx, hε]
      · simp only [hyx, ↓reduceDIte]
        have hy_not_t : (⟨y, hyx⟩ : {z : K // z ≠ x}) ∉ t := fun hyt =>
          hy ⟨⟨y, hyx⟩, hyt, rfl⟩
        exact ht_sub hy_not_t
    · have hopen : IsOpen {y : K | y ≠ p} := isClosed_singleton.isOpen_compl
      have hcont : ContinuousAt (fun y : {z : K // z ≠ p} => g y) ⟨x, hx⟩ :=
        g.continuous.continuousAt
      rw [ContinuousAt]
      simp only [hx, ↓reduceDIte]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hnbhd := (Metric.tendsto_nhds.mp hcont) ε hε
      rw [nhds_induced, Filter.eventually_comap] at hnbhd
      filter_upwards [hnbhd, hopen.mem_nhds hx] with y hy hyp
      simp only [hyp, ↓reduceDIte]
      exact hy ⟨y, hyp⟩ rfl

/-- Restriction of a continuous function on a compact Hausdorff space `K` vanishing at `p` to
`C₀({x : K // x ≠ p}, ℂ)`. -/
private noncomputable def restrictZeroAt {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (p : K) (f : C(K, ℂ)) (hf : f p = 0) : C₀({x : K // x ≠ p}, ℂ) where
  toFun x := f x.1
  continuous_toFun := f.continuous.comp continuous_subtype_val
  zero_at_infty' := by
    rw [Filter.tendsto_def]
    intro U hU
    rw [Filter.mem_cocompact]
    obtain ⟨V, hVU, hV_open, h0V⟩ := mem_nhds_iff.mp hU
    have hpV : p ∈ f ⁻¹' V := by simpa [hf] using h0V
    have hK_closed : IsClosed (f ⁻¹' V)ᶜ := (hV_open.preimage f.continuous).isClosed_compl
    have hK_cpct : IsCompact (f ⁻¹' V)ᶜ := hK_closed.isCompact
    refine ⟨Subtype.val ⁻¹' (f ⁻¹' V)ᶜ, ?_, ?_⟩
    · have hsub : (f ⁻¹' V)ᶜ ⊆ Set.range (Subtype.val : {x : K // x ≠ p} → K) := by
        intro x hx
        refine ⟨⟨x, fun hxp => hx (hxp ▸ hpV)⟩, rfl⟩
      have hemb : Topology.IsInducing (Subtype.val : {x : K // x ≠ p} → K) :=
        Topology.IsInducing.subtypeVal
      rw [hemb.isCompact_iff]
      rwa [Set.image_preimage_eq_iff.mpr hsub]
    · intro x hx
      have hx' : f x.1 ∈ V := by
        by_contra h
        exact hx h
      exact hVU hx'

end NonUnitalCommutative

/-- **Theorem 2 (Commutative Gelfand–Naimark theorem, non-unital case)**: every non-unital
commutative $C^*$-algebra `A` is isometrically $*$-isomorphic to `C₀(X, ℂ)` for a locally compact
Hausdorff space `X`. -/
theorem commutative_gelfand_naimark_nonunital {A : Type u} [NonUnitalCommCStarAlgebra A] :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : LocallyCompactSpace X) (_ : T2Space X)
      (Φ : A ≃⋆ₐ[ℂ] C₀(X, ℂ)), Isometry Φ := by
  classical
  let K := WeakDual.characterSpace ℂ (Unitization ℂ A)
  let p : K := unitizationFstCharacter A
  let X := {φ : K // φ ≠ p}
  have hX_open : IsOpen {φ : K | φ ≠ p} := isClosed_singleton.isOpen_compl
  have : LocallyCompactSpace X := hX_open.locallyCompactSpace
  let toFun : A → C₀(X, ℂ) := fun a =>
    restrictZeroAt p (gelfandStarTransform (Unitization ℂ A) (Unitization.inr a)) (by
      change p (Unitization.inr a) = 0
      rw [unitizationFstCharacter_apply, Unitization.fst_inr])
  let invFun : C₀(X, ℂ) → A := fun g =>
    ((gelfandStarTransform (Unitization ℂ A)).symm (extendByZero p g)).snd
  have h_inv_fst : ∀ g : C₀(X, ℂ),
      ((gelfandStarTransform (Unitization ℂ A)).symm (extendByZero p g)).fst = 0 := by
    intro g
    have h1 := congr_arg (fun f : C(K, ℂ) => f p)
      ((gelfandStarTransform (Unitization ℂ A)).apply_symm_apply (extendByZero p g))
    change p ((gelfandStarTransform (Unitization ℂ A)).symm (extendByZero p g)) =
      extendByZero p g p at h1
    rw [unitizationFstCharacter_apply] at h1
    simpa [extendByZero] using h1
  have h_left_inv : Function.LeftInverse invFun toFun := by
    intro a
    have hext : extendByZero p (toFun a) =
        gelfandStarTransform (Unitization ℂ A) (Unitization.inr a) := by
      ext φ
      by_cases hφ : φ = p
      · subst hφ
        change (if h : p = p then (0 : ℂ) else _) = p (Unitization.inr a)
        simp only [↓reduceDIte]
        rw [unitizationFstCharacter_apply, Unitization.fst_inr]
      · simp [extendByZero, hφ, toFun, restrictZeroAt]
    dsimp only [invFun]
    rw [hext, StarAlgEquiv.symm_apply_apply]
    rfl
  have h_right_inv : Function.RightInverse invFun toFun := by
    intro g
    have hinr : Unitization.inr (invFun g) =
        (gelfandStarTransform (Unitization ℂ A)).symm (extendByZero p g) := by
      apply Unitization.ext
      · simpa [Unitization.fst_inr] using (h_inv_fst g).symm
      · rfl
    ext x
    change gelfandStarTransform (Unitization ℂ A) (Unitization.inr (invFun g)) x.1 = g x
    rw [hinr, (gelfandStarTransform (Unitization ℂ A)).apply_symm_apply]
    simp [extendByZero, x.2]
  let Φ : A ≃⋆ₐ[ℂ] C₀(X, ℂ) :=
    { toFun := toFun
      invFun := invFun
      left_inv := h_left_inv
      right_inv := h_right_inv
      map_add' := fun a b => by
        ext x
        change gelfandStarTransform (Unitization ℂ A) (Unitization.inr (a + b)) x.1 =
          gelfandStarTransform (Unitization ℂ A) (Unitization.inr a) x.1 +
          gelfandStarTransform (Unitization ℂ A) (Unitization.inr b) x.1
        rw [Unitization.inr_add, map_add, ContinuousMap.add_apply]
      map_mul' := fun a b => by
        ext x
        change gelfandStarTransform (Unitization ℂ A) (Unitization.inr (a * b)) x.1 =
          gelfandStarTransform (Unitization ℂ A) (Unitization.inr a) x.1 *
          gelfandStarTransform (Unitization ℂ A) (Unitization.inr b) x.1
        rw [Unitization.inr_mul, map_mul, ContinuousMap.mul_apply]
      map_smul' := fun c a => by
        ext x
        change gelfandStarTransform (Unitization ℂ A) (Unitization.inr (c • a)) x.1 =
          c • gelfandStarTransform (Unitization ℂ A) (Unitization.inr a) x.1
        rw [Unitization.inr_smul, map_smul, ContinuousMap.smul_apply]
      map_star' := fun a => by
        ext x
        change gelfandStarTransform (Unitization ℂ A) (Unitization.inr (star a)) x.1 =
          star (gelfandStarTransform (Unitization ℂ A) (Unitization.inr a) x.1)
        rw [Unitization.inr_star, map_star, ContinuousMap.star_apply] }
  exact ⟨X, inferInstance, inferInstance, inferInstance, Φ, StarAlgEquiv.isometry Φ⟩

/-! ### Section 3: Positive linear functionals and the GNS construction -/

/-- **Cauchy–Schwarz inequality for positive linear functionals**: for any positive linear
functional `f : A →ₚ[ℂ] ℂ` on a (possibly non-unital) $C^*$-algebra,
`‖f (star x * y)‖ ^ 2 ≤ ‖f (star x * x)‖ * ‖f (star y * y)‖`. -/
theorem positive_functional_cauchy_schwarz {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ) (x y : A) :
    ‖f (star x * y)‖ ^ 2 ≤ ‖f (star x * x)‖ * ‖f (star y * y)‖ :=
  PositiveLinearMap.norm_map_star_mul_sq_le f x y

/-- **Characterization of positive bounded linear functionals**: a bounded linear functional `f` on
a unital $C^*$-algebra is positive (`Monotone f`) if and only if `‖f‖ = f 1`. -/
theorem positive_functional_iff_norm_eq_map_one {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (f : A →L[ℂ] ℂ) :
    Monotone f ↔ (‖f‖ : ℂ) = f 1 :=
  f.monotone_iff_opNorm_eq_map_one

/-- **Existence of norm-attaining states**: for every element `a` in a nontrivial unital
$C^*$-algebra `A`, there exists a state `f : A →ₚ[ℂ] ℂ` (positive linear functional with `f 1 = 1`)
such that `f (star a * a) = ‖a‖ ^ 2`.

This is the key separation step in Gelfand–Naimark's proof of Theorem 1: apply the commutative
theory to the singly generated $C^*$-subalgebra $C^*(1, a^* a)$ to find a character attaining
`‖a^* a‖ = ‖a‖ ^ 2`, then extend it to `A` without increasing its norm via Hahn–Banach. -/
theorem exists_norm_attaining_state {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] (a : A) :
    ∃ f : A →ₚ[ℂ] ℂ, f 1 = 1 ∧ f (star a * a) = (‖a‖ ^ 2 : ℝ) := by
  let b : A := star a * a
  have hb_nonneg : 0 ≤ b := star_mul_self_nonneg a
  have hb_norm : ‖b‖ = ‖a‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
  let B : StarSubalgebra ℂ A := StarAlgebra.elemental ℂ b
  have : IsStarNormal b := (IsSelfAdjoint.star_mul_self a).isStarNormal
  have : IsClosed (B : Set A) := StarAlgebra.elemental.isClosed ℂ b
  let bB : B := ⟨b, StarAlgebra.elemental.self_mem ℂ b⟩
  have hmem_R : ‖b‖ ∈ spectrum ℝ b := CStarAlgebra.norm_mem_spectrum_of_nonneg b hb_nonneg
  have hmem_C : (‖b‖ : ℂ) ∈ spectrum ℂ b := by
    simpa using spectrum.algebraMap_mem ℂ hmem_R
  have hmem_B : (‖b‖ : ℂ) ∈ spectrum ℂ bB := by
    rwa [StarSubalgebra.spectrum_eq B]
  obtain ⟨χ, hχb⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hmem_B
  let χCLM : StrongDual ℂ B.toSubalgebra.toSubmodule :=
    { toFun := fun x => χ ⟨x.1, x.2⟩
      map_add' := fun x y => map_add χ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_smul' := fun c x => map_smul χ c ⟨x.1, x.2⟩
      cont := map_continuous χ }
  have hχ_le : ‖χCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound χCLM zero_le_one fun x => ?_
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le χ (⟨x.1, x.2⟩ : B)
  have hχ_one : χCLM ⟨1, B.one_mem⟩ = 1 := map_one χ
  have hχ_norm : ‖χCLM‖ = 1 := by
    refine le_antisymm hχ_le ?_
    have h1 := χCLM.le_opNorm ⟨1, B.one_mem⟩
    have hnorm1 : ‖(⟨1, B.one_mem⟩ : B.toSubalgebra.toSubmodule)‖ = 1 := by
      change ‖(1 : A)‖ = 1
      exact CStarRing.norm_one
    rw [hχ_one, norm_one, hnorm1, mul_one] at h1
    exact h1
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq B.toSubalgebra.toSubmodule χCLM
  have hg_one : g 1 = 1 := by
    have := hg_ext ⟨1, B.one_mem⟩
    simpa [hχ_one] using this
  have hg_norm1 : ‖g‖ = 1 := hg_norm.trans hχ_norm
  have hg_mono : Monotone g :=
    g.monotone_iff_opNorm_eq_map_one.mpr (by rw [hg_norm1, hg_one, Complex.ofReal_one])
  refine ⟨{ toLinearMap := g.toLinearMap, monotone' := hg_mono }, hg_one, ?_⟩
  have hgb := hg_ext ⟨b, StarAlgebra.elemental.self_mem ℂ b⟩
  change g b = (‖a‖ ^ 2 : ℝ)
  rw [← hb_norm]
  exact hgb.trans hχb

/-- **The GNS representation of a positive linear functional**: for every positive linear
functional `f : A →ₚ[ℂ] ℂ` on a unital $C^*$-algebra `A`, the GNS Hilbert space `f.GNS` and
unital $*$-representation `f.gnsStarAlgHom : A →⋆ₐ[ℂ] (f.GNS →L[ℂ] f.GNS)` admit a cyclic vector
`ξ : f.GNS` realizing `f` as a vector functional `⟪ξ, π a ξ⟫_ℂ = f a`. -/
theorem gns_representation {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ) :
    ∃ ξ : f.GNS,
      (∀ a : A, ⟪ξ, f.gnsStarAlgHom a ξ⟫_ℂ = f a) ∧
      (∀ a : A, (‖f.gnsStarAlgHom a ξ‖ ^ 2 : ℂ) = f (star a * a)) ∧
      (∀ a : A, ‖f.gnsStarAlgHom a‖ ≤ ‖a‖) ∧
      DenseRange (fun a : A => f.gnsStarAlgHom a ξ) := by
  let ξ : f.GNS := (f.toPreGNS 1 : f.PreGNS)
  have hact : ∀ a : A, f.gnsStarAlgHom a ξ = ((f.toPreGNS a : f.PreGNS) : f.GNS) := by
    intro a
    change f.gnsNonUnitalStarAlgHom a ((f.toPreGNS 1 : f.PreGNS) : f.GNS) = _
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
    simp [PositiveLinearMap.leftMulMapPreGNS]
  refine ⟨ξ, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [hact a]
    rw [UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]
    simp
  · intro a
    rw [hact a]
    rw [UniformSpace.Completion.norm_coe]
    have hsq := PositiveLinearMap.preGNS_norm_sq f (f.toPreGNS a)
    simpa [PositiveLinearMap.ofPreGNS_toPreGNS] using hsq
  · intro a
    exact NonUnitalStarAlgHom.norm_apply_le f.gnsStarAlgHom a
  · have heq : (fun a : A => f.gnsStarAlgHom a ξ) =
        ((↑) : f.PreGNS → f.GNS) ∘ f.toPreGNS := funext hact
    rw [heq]
    exact UniformSpace.Completion.denseRange_coe.comp f.toPreGNS.surjective.denseRange
      (UniformSpace.Completion.continuous_coe f.PreGNS)

/-! ### Section 4: Non-commutative Gelfand–Naimark Theorem (Theorem 1) -/

section HilbertDirectSum

/-- The block-diagonal bounded linear operator on the Hilbert direct sum `lp G 2` determined by a
uniformly bounded family of bounded linear operators `T i : G i →L[ℂ] G i`. -/
private noncomputable def lpDiagOp {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    (T : ∀ i, G i →L[ℂ] G i) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) :
    lp G 2 →L[ℂ] lp G 2 :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun i => T i (x i),
          ((lp.memℓp x).norm.const_mul C).mono fun i =>
            ((T i).le_opNorm (x i)).trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))⟩
      map_add' := fun x y => by ext i; exact map_add (T i) (x i) (y i)
      map_smul' := fun c x => by ext i; exact map_smul (T i) c (x i) }
    C
    (fun x => by
      have hnorm : ‖(C : ℂ) • x‖ = C * ‖x‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
      rw [← hnorm]
      refine lp.norm_mono (by norm_num) fun i => ?_
      change ‖T i (x i)‖ ≤ ‖((C : ℂ) • x) i‖
      rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
      exact ((T i).le_opNorm (x i)).trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _)))

@[simp]
private lemma lpDiagOp_apply {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    (T : ∀ i, G i →L[ℂ] G i) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C)
    (x : lp G 2) (i : ι) :
    lpDiagOp T hC hT x i = T i (x i) :=
  rfl

/-- Direct sum of a family of unital $*$-representations of a unital $C^*$-algebra `A` on Hilbert
spaces `G i`. -/
private noncomputable def directSumStarAlgHom {A : Type*} [CStarAlgebra A] {ι : Type*}
    (G : ι → Type*) [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    [∀ i, CompleteSpace (G i)] (π : ∀ i, A →⋆ₐ[ℂ] (G i →L[ℂ] G i)) :
    A →⋆ₐ[ℂ] (lp G 2 →L[ℂ] lp G 2) where
  toFun a := lpDiagOp (fun i => π i a) (norm_nonneg a)
    (fun i => NonUnitalStarAlgHom.norm_apply_le (π i) a)
  map_one' := by
    ext x i
    simp
  map_mul' a b := by
    ext x i
    simp [map_mul]
  map_zero' := by
    ext x i
    simp
  map_add' a b := by
    ext x i
    simp [map_add]
  commutes' c := by
    ext x i
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_
    simp only [lp.inner_eq_tsum, lpDiagOp_apply]
    congr 1
    ext i
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

end HilbertDirectSum

/-- **Theorem 1 (Non-commutative Gelfand–Naimark theorem, unital case)**: every unital
$C^*$-algebra `A` admits a Hilbert space `H` and an isometric unital $*$-representation
`π : A →⋆ₐ[ℂ] (H →L[ℂ] H)`. In particular, `A` is isometrically $*$-isomorphic to a norm-closed
self-adjoint subalgebra of bounded linear operators on `H`. -/
theorem noncommutative_gelfand_naimark {A : Type u} [CStarAlgebra A] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), Isometry π := by
  classical
  by_cases hA : Nontrivial A
  · let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    have hstate : ∀ a : A, ∃ f : A →ₚ[ℂ] ℂ, f 1 = 1 ∧ f (star a * a) = (‖a‖ ^ 2 : ℝ) :=
      fun a => exists_norm_attaining_state a
    choose f hf1 hfa using hstate
    let G : A → Type u := fun a => (f a).GNS
    let π : A →⋆ₐ[ℂ] (lp G 2 →L[ℂ] lp G 2) :=
      directSumStarAlgHom G (fun a => (f a).gnsStarAlgHom)
    refine ⟨lp G 2, inferInstance, inferInstance, inferInstance, π, ?_⟩
    refine AddMonoidHomClass.isometry_of_norm π fun a => le_antisymm
      (NonUnitalStarAlgHom.norm_apply_le π a) ?_
    let ξ : G a := ((f a).toPreGNS 1 : (f a).PreGNS)
    have hξ_norm : ‖ξ‖ = 1 := by
      have hsq : (‖ξ‖ ^ 2 : ℂ) = 1 := by
        rw [UniformSpace.Completion.norm_coe]
        have h1 := PositiveLinearMap.preGNS_norm_sq (f a) ((f a).toPreGNS 1)
        simpa [PositiveLinearMap.ofPreGNS_toPreGNS, hf1 a] using h1
      have hsq_real : ‖ξ‖ ^ 2 = 1 := by exact_mod_cast hsq
      nlinarith [norm_nonneg ξ]
    have hπa_ξ : ‖(f a).gnsStarAlgHom a ξ‖ = ‖a‖ := by
      have hact : (f a).gnsStarAlgHom a ξ = (((f a).toPreGNS a : (f a).PreGNS) : G a) := by
        change (f a).gnsNonUnitalStarAlgHom a (((f a).toPreGNS 1 : (f a).PreGNS) : G a) = _
        rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
        simp [PositiveLinearMap.leftMulMapPreGNS]
      have hsq : (‖(f a).gnsStarAlgHom a ξ‖ ^ 2 : ℂ) = (‖a‖ ^ 2 : ℝ) := by
        rw [hact, UniformSpace.Completion.norm_coe]
        have h1 := PositiveLinearMap.preGNS_norm_sq (f a) ((f a).toPreGNS a)
        simpa [PositiveLinearMap.ofPreGNS_toPreGNS, hfa a] using h1
      have hsq_real : ‖(f a).gnsStarAlgHom a ξ‖ ^ 2 = ‖a‖ ^ 2 := by exact_mod_cast hsq
      nlinarith [norm_nonneg ((f a).gnsStarAlgHom a ξ), norm_nonneg a]
    let v : lp G 2 := lp.single 2 a ξ
    have hv_norm : ‖v‖ = 1 := by
      rw [lp.norm_single (by norm_num), hξ_norm]
    have hπv : π a v = lp.single (E := G) 2 a ((f a).gnsStarAlgHom a ξ) := by
      ext i
      change (f i).gnsStarAlgHom a (lp.single (E := G) 2 a ξ i) =
        lp.single (E := G) 2 a ((f a).gnsStarAlgHom a ξ) i
      by_cases hi : i = a
      · subst hi
        simp
      · simp [Pi.single_eq_of_ne hi]
    have hle := (π a).le_opNorm v
    rw [hπv, lp.norm_single (by norm_num), hπa_ξ, hv_norm, mul_one] at hle
    exact hle
  · rw [not_nontrivial_iff_subsingleton] at hA
    let π₀ : A →⋆ₐ[ℂ] (PUnit.{u + 1} →L[ℂ] PUnit.{u + 1}) :=
      { toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _
        commutes' := fun _ => Subsingleton.elim _ _
        map_star' := fun _ => Subsingleton.elim _ _ }
    refine ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, π₀, ?_⟩
    exact AddMonoidHomClass.isometry_of_norm π₀ fun a => by
      simp [π₀, Subsingleton.elim a 0]

/-- **Theorem 1 (Non-commutative Gelfand–Naimark theorem, non-unital case)**: every non-unital
$C^*$-algebra `A` admits a Hilbert space `H` and an isometric non-unital $*$-representation
`π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)`. -/
theorem noncommutative_gelfand_naimark_nonunital {A : Type u} [NonUnitalCStarAlgebra A] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), Isometry π := by
  obtain ⟨H, h1, h2, h3, π, hπ⟩ := noncommutative_gelfand_naimark (A := Unitization ℂ A)
  refine ⟨H, h1, h2, h3, π.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A), ?_⟩
  exact hπ.comp Unitization.isometry_inr

end SovietLean.GelfandNaimark1943
