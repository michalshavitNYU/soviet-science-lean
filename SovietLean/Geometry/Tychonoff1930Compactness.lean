module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.UrysohnsLemma

/-!
# Tychonoff (1930), *Über die topologische Erweiterung von Räumen*

Entry: `entries/geometry/1930-tychonoff-topologische-erweiterung/`.

Andrey Nikolayevich Tychonoff's landmark 1930 paper in *Mathematische Annalen* 102 (1930),
pp. 544–561 (received 25 June 1929) introduced three foundational pillars of modern general
topology:

1. **§1, Satz I — Tychonoff's product compactness theorem:** an arbitrary Cartesian product
   (of any cardinality, finite or uncountable) of bicompact (modern compact) spaces is compact;
   in particular, every **Tychonoff cube** `[0, 1]^I` is compact. Tychonoff's original proof
   characterized compactness via complete accumulation points / centered families of closed sets
   having the finite intersection property (FIP).
2. **§2 — Completely regular (Tychonoff) spaces:** Tychonoff isolated the exact separation axiom
   needed to embed a space into a cube `[0, 1]^I` — for every closed set `F` and every point
   `x ∉ F`, there exists a continuous function `f : X → [0, 1]` with `f x = 0` and `f = 1` on `F`.
   Every normal `T₁` space (in particular every compact Hausdorff space) is completely regular by
   Urysohn's lemma; complete regularity is hereditary (preserved by subspaces / inducing maps) and
   preserved by arbitrary products; and every completely regular `T₁` space is Hausdorff.
3. **§2, Satz II — Tychonoff's embedding theorem:** every completely regular `T₁` space `X` embeds
   topologically into the Tychonoff cube `[0, 1]^{C(X, [0, 1])}` via the canonical evaluation map
   `x ↦ (f ↦ f x)`, and conversely any space admitting a topological embedding into some cube
   `[0, 1]^I` is completely regular and `T₁`.
4. **§2, Hauptsatz — Tychonoff's compactification theorem:** taking the closure of the image of
   `X` in `[0, 1]^{C(X, [0, 1])}` produces a compact Hausdorff space containing `X` as a dense
   subspace (later recognized by Stone (1937) and Čech (1937) as the Stone–Čech compactification
   `βX`, characterized by the unique continuous extension property for `[0, 1]`-valued continuous
   functions). Consequently, a topological space admits a topological embedding (equivalently, a
   dense embedding) into a compact Hausdorff space if and only if it is completely regular and `T₁`.

## Formal version

| Paper | Lean | Status |
|---|---|---|
| §1, FIP characterization of compactness | `compact_iff_fip` | proved |
| §1, Satz I — Tychonoff cube `[0, 1]^I` is compact | `tychonoff_cube_compact` | proved |
| §1, Satz I — arbitrary product of compact sets | `tychonoff_isCompact_univ_pi` | proved |
| §1, Satz I — arbitrary product of compact spaces | `tychonoff_product_compact` | proved |
| §1, Satz I — product compact ⇔ all factors compact | `tychonoff_product_compact_iff` | proved |
| §2 — completely regular space definition | `IsCompletelyRegular` | def |
| §2 — normal `T₁` space is completely regular | `normal_t1_isCompletelyRegular` | proved |
| §2 — compact Hausdorff space is completely regular | `compact_t2_isCompletelyRegular` | proved |
| §2 — complete regularity is hereditary (inducing maps) | `isCompletelyRegular_inducing` | proved |
| §2 — complete regularity of subspaces | `isCompletelyRegular_subtype` | proved |
| §2 — arbitrary products of completely regular spaces | `isCompletelyRegular_pi` | proved |
| §2 — completely regular `T₁` space is Hausdorff | `isCompletelyRegular_t1_t2` | proved |
| §2, Satz II — canonical evaluation map into cube | `tychonoffEval` | def |
| §2, Satz II — Tychonoff embedding theorem | `tychonoff_embedding` | proved |
| §2, Satz II — cube charact. | `isCompletelyRegular_t1_iff_exists_cube_embedding` | proved |
| §2, Hauptsatz — compactification space | `tychonoffCompactification` | def |
| §2, Hauptsatz — canonical map | `tychonoffCompactificationMap` | def |
| §2, Hauptsatz — compactification compact | `tychonoffCompactification_compact` | proved |
| §2, Hauptsatz — compactification T₂ | `tychonoffCompactification_t2` | proved |
| §2, Hauptsatz — dense image | `tychonoffCompactificationMap_denseRange` | proved |
| §2, Hauptsatz — canonical embedding | `tychonoffCompactificationMap_isEmbedding` | proved |
| §2, Hauptsatz — compactification exists | `tychonoff_compactification_exists` | proved |
| §2, Hauptsatz — compact T₂ embed. | `isCompletelyRegular_t1_iff_compact_t2_extension` | proved |
| §2, Hauptsatz — dense ext. | `isCompletelyRegular_t1_iff_dense_compact_t2_extension` | proved |
| §2 / Stone–Čech — unique extension | `tychonoffCompactification_extends_unique` | proved |

How the formal statements match the paper:

* **"Bikompakt"** (§1): In 1930 Alexandroff–Urysohn–Tychonoff terminology, *bikompakt* means
  modern compactness (`CompactSpace`). Tychonoff proves Satz I for arbitrary products of intervals
  `[0, 1]` (and remarks on arbitrary products of bicompact spaces); we state both
  `tychonoff_cube_compact` and the general `tychonoff_product_compact`,
  `tychonoff_isCompact_univ_pi`, and `tychonoff_product_compact_iff`.
* **Completely regular spaces** (§2): Tychonoff defines complete regularity directly in terms of
  separating a point `x` from a closed set `F ∌ x` by a continuous `[0, 1]`-valued function,
  together with the `T₁` axiom (singletons are closed, part of Hausdorff's/Alexandroff's space
  axioms). We separate the functional separation property (`IsCompletelyRegular`) from `[T1Space X]`
  so that hereditary and product stability hold without separation hypotheses, while the embedding,
  Hausdorff, and compactification theorems explicitly assume `[T1Space X]`.
* **Mathlib credits**: The product compactness theorems build on Mathlib's ultrafilter proof of
  Tychonoff's theorem (`isCompact_univ_pi` / `Pi.compactSpace` in
  `Mathlib.Topology.Compactness.Compact`, due to Johannes Hölzl, Patrick Massot, Yury Kudryashov,
  and Mathlib topology contributors). `normal_t1_isCompletelyRegular` invokes Mathlib's Urysohn's
  lemma (`exists_continuous_zero_one_of_isClosed` in `Mathlib.Topology.UrysohnsLemma`, by Yury
  Kudryashov). The unit interval `Set.Icc (0 : ℝ) 1` (`unitInterval`) infrastructure is from
  `Mathlib.Topology.UnitInterval`. The proofs of `compact_iff_fip`, hereditary/product stability of
  `IsCompletelyRegular`, Hausdorffness, the Tychonoff cube embedding `tychonoff_embedding`, the
  compactification construction `tychonoffCompactification`, the characterization equivalences, and
  the unique continuous extension property are carried out directly in this file.
-/

@[expose] public section

open Filter Set Topology

universe u

namespace SovietLean.Tychonoff1930

/-! ### §1. Finite Intersection Property and Tychonoff's Product Theorem (Satz I) -/

/-- **Finite Intersection Property (FIP) characterization of compactness (§1):**
a topological space `X` is compact if and only if every collection `𝒞` of closed subsets of `X`
whose finite subcollections all have nonempty intersection itself has nonempty intersection.
(Note that including the empty finite subcollection `ℱ = ∅` handles the empty space `X = ∅`
automatically.) -/
theorem compact_iff_fip (X : Type*) [TopologicalSpace X] :
    CompactSpace X ↔
      ∀ 𝒞 : Set (Set X),
        (∀ F ∈ 𝒞, IsClosed F) →
        (∀ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒞 → (⋂ F ∈ ℱ, F).Nonempty) →
        (⋂ F ∈ 𝒞, F).Nonempty := by
  constructor
  · intro hX 𝒞 hclosed hfip
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcover : (Set.univ : Set X) ⊆ ⋃ F ∈ 𝒞, Fᶜ := by
      intro x _
      have hx : x ∉ ⋂ F ∈ 𝒞, F := by rw [hempty]; exact Set.notMem_empty x
      simp only [Set.mem_iInter, not_forall] at hx
      obtain ⟨F, hF, hxF⟩ := hx
      exact Set.mem_biUnion hF hxF
    have hcomp : IsCompact (Set.univ : Set X) := isCompact_univ
    obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ :=
      hcomp.elim_finite_subcover_image (fun F hF => (hclosed F hF).isOpen_compl) hcover
    obtain ⟨x, hx⟩ := hfip hℱfin.toFinset (by simpa using hℱsub)
    have hx_cov : x ∈ ⋃ F ∈ ℱ, Fᶜ := hℱcov (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx_cov
    obtain ⟨F, hF, hxF⟩ := hx_cov
    have hx_inter : x ∈ F := by
      simp only [Set.mem_iInter] at hx
      exact hx F (hℱfin.mem_toFinset.mpr hF)
    exact hxF hx_inter
  · intro hfip
    refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUopen hUcov => ?_⟩
    classical
    by_contra hno
    push Not at hno
    let 𝒞 : Set (Set X) := Set.range fun i : ι => (U i)ᶜ
    have hclosed : ∀ F ∈ 𝒞, IsClosed F := by
      rintro _ ⟨i, rfl⟩
      exact (hUopen i).isClosed_compl
    have hfip_C : ∀ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒞 → (⋂ F ∈ ℱ, F).Nonempty := by
      intro ℱ hℱsub
      have hidx : ∀ F : ℱ, ∃ i : ι, (U i)ᶜ = F.1 := fun F => hℱsub F.2
      choose g hg using hidx
      let t : Finset ι := ℱ.attach.image g
      have hnot : ¬ (Set.univ : Set X) ⊆ ⋃ i ∈ t, U i := hno t
      rw [Set.not_subset] at hnot
      obtain ⟨x, -, hx⟩ := hnot
      refine ⟨x, ?_⟩
      simp only [Set.mem_iInter]
      intro F hF
      have hEq : (U (g ⟨F, hF⟩))ᶜ = F := hg ⟨F, hF⟩
      rw [← hEq]
      intro hxU
      apply hx
      exact Set.mem_biUnion (Finset.mem_image_of_mem g (Finset.mem_attach ℱ ⟨F, hF⟩)) hxU
    obtain ⟨x, hx⟩ := hfip 𝒞 hclosed hfip_C
    have hxU : x ∈ ⋃ i, U i := hUcov (Set.mem_univ x)
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxU
    have hxC : x ∈ (U i)ᶜ := by
      simp only [Set.mem_iInter] at hx
      exact hx (U i)ᶜ ⟨i, rfl⟩
    exact hxC hxi

/-- **Tychonoff's Product Theorem for Tychonoff cubes (§1, Satz I):**
for any index type `ι` of arbitrary cardinality, the Tychonoff cube `ι → [0, 1]` is compact in the
product topology. -/
theorem tychonoff_cube_compact (ι : Type*) : CompactSpace (ι → Set.Icc (0 : ℝ) 1) :=
  inferInstance

/-- **Tychonoff's Product Theorem for compact subsets (§1, Satz I):**
the Cartesian product `Set.univ.pi s` of an arbitrary family of compact subsets `s i ⊆ X i` is
compact in the product topology. -/
theorem tychonoff_isCompact_univ_pi {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {s : ∀ i, Set (X i)} (hs : ∀ i, IsCompact (s i)) :
    IsCompact (Set.univ.pi s) :=
  isCompact_univ_pi hs

/-- **Tychonoff's Product Theorem (§1, Satz I):**
an arbitrary Cartesian product of compact topological spaces is compact in the product topology. -/
theorem tychonoff_product_compact {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i, CompactSpace (X i)) :
    CompactSpace (∀ i, X i) :=
  @Pi.compactSpace ι X _ hX

/-- **Equivalence for nonempty factors (§1, Satz I):**
when every factor `X i` is nonempty, the product `∀ i, X i` is compact if and only if every factor
`X i` is compact. -/
theorem tychonoff_product_compact_iff {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, Nonempty (X i)] :
    CompactSpace (∀ i, X i) ↔ ∀ i, CompactSpace (X i) := by
  constructor
  · intro hprod i
    have hsurj : Function.Surjective (fun x : ∀ j, X j => x i) :=
      Function.surjective_eval i
    have hcomp : IsCompact (Set.range (fun x : ∀ j, X j => x i)) :=
      isCompact_range (continuous_apply i)
    rw [hsurj.range_eq] at hcomp
    exact ⟨hcomp⟩
  · exact tychonoff_product_compact

/-! ### §2. Completely Regular (Tychonoff) Spaces -/

/-- **Completely regular space (§2, Tychonoff 1930):**
a topological space `X` is completely regular if for every closed set `F ⊆ X` and every point
`x ∉ F`, there exists a continuous function `f : C(X, [0, 1])` with `f x = 0` and `f y = 1`
for all `y ∈ F`. -/
def IsCompletelyRegular (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (F : Set X) (x : X), IsClosed F → x ∉ F →
    ∃ f : C(X, Set.Icc (0 : ℝ) 1), f x = 0 ∧ ∀ y ∈ F, f y = 1

/-- Every normal `T₁` space is completely regular (by Urysohn's lemma). -/
theorem normal_t1_isCompletelyRegular (X : Type*) [TopologicalSpace X] [NormalSpace X]
    [T1Space X] : IsCompletelyRegular X := by
  intro F x hF hx
  have hdisj : Disjoint ({x} : Set X) F := Set.disjoint_singleton_left.mpr hx
  obtain ⟨f, hfx, hfF, hf01⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_singleton hF hdisj
  refine ⟨⟨fun y => ⟨f y, hf01 y⟩, f.continuous.subtype_mk hf01⟩, ?_, ?_⟩
  · ext
    exact hfx (Set.mem_singleton x)
  · intro y hy
    ext
    exact hfF hy

/-- Every compact Hausdorff space is normal and `T₁`, hence completely regular. -/
theorem compact_t2_isCompletelyRegular (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : IsCompletelyRegular X :=
  normal_t1_isCompletelyRegular X

/-- Complete regularity is hereditary: if `g : X → Y` is a topological inducing map and `Y` is
completely regular, then `X` is completely regular. -/
theorem isCompletelyRegular_inducing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} (hg : Topology.IsInducing g) (hY : IsCompletelyRegular Y) :
    IsCompletelyRegular X := by
  intro F x hF hx
  obtain ⟨F', hF'closed, rfl⟩ := hg.isClosed_iff.mp hF
  have hgx : g x ∉ F' := hx
  obtain ⟨f, hfx, hfF'⟩ := hY F' (g x) hF'closed hgx
  refine ⟨f.comp ⟨g, hg.continuous⟩, hfx, fun y hy => hfF' (g y) hy⟩

/-- Every subspace of a completely regular space is completely regular. -/
theorem isCompletelyRegular_subtype {Y : Type*} [TopologicalSpace Y] (S : Set Y)
    (hY : IsCompletelyRegular Y) : IsCompletelyRegular S :=
  isCompletelyRegular_inducing Topology.IsInducing.subtypeVal hY

/-- An arbitrary Cartesian product of completely regular spaces is completely regular. -/
theorem isCompletelyRegular_pi {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i, IsCompletelyRegular (X i)) :
    IsCompletelyRegular (∀ i, X i) := by
  intro F x hF hx
  have hopen : IsOpen Fᶜ := hF.isOpen_compl
  rw [isOpen_pi_iff] at hopen
  obtain ⟨s, U, hU, hsub⟩ := hopen x hx
  have hsep : ∀ i : s, ∃ g : C(X i.1, Set.Icc (0 : ℝ) 1),
      g (x i.1) = 0 ∧ ∀ z ∈ (U i.1)ᶜ, g z = 1 := fun i =>
    hX i.1 (U i.1)ᶜ (x i.1) (hU i.1 i.2).1.isClosed_compl (not_not.mpr (hU i.1 i.2).2)
  choose g hgx hgU using hsep
  let fval : (∀ i, X i) → Set.Icc (0 : ℝ) 1 :=
    fun y => s.attach.sup (fun i => g i (y i.1))
  have hfcont : Continuous fval := by
    have haux : ∀ t : Finset s, Continuous (fun y : ∀ i, X i => t.sup (fun i => g i (y i.1))) := by
      classical
      intro t
      induction t using Finset.induction with
      | empty =>
        simpa using continuous_const
      | @insert a t' _ ih =>
        have hstep : (fun y : ∀ i, X i => (insert a t').sup (fun i => g i (y i.1))) =
            fun y => max (g a (y a.1)) (t'.sup (fun i => g i (y i.1))) := by
          funext y
          exact Finset.sup_insert
        rw [hstep]
        exact ((g a).continuous.comp (continuous_apply a.1)).max ih
    exact haux s.attach
  refine ⟨⟨fval, hfcont⟩, ?_, ?_⟩
  · change s.attach.sup (fun i => g i (x i.1)) = 0
    have hbot : (0 : Set.Icc (0 : ℝ) 1) = ⊥ := rfl
    rw [hbot, Finset.sup_eq_bot_iff]
    intro i _
    exact hgx i
  · intro y hyF
    have hynot : y ∉ (s : Set ι).pi U := fun hyU => hsub hyU hyF
    simp only [Set.mem_pi, Finset.mem_coe, not_forall] at hynot
    obtain ⟨i, his, hyi⟩ := hynot
    have hge : (1 : Set.Icc (0 : ℝ) 1) ≤ fval y := by
      have hle : g ⟨i, his⟩ (y i) ≤ s.attach.sup (fun j => g j (y j.1)) :=
        Finset.le_sup (f := fun j : s => g j (y j.1)) (Finset.mem_attach s ⟨i, his⟩)
      rwa [hgU ⟨i, his⟩ (y i) hyi] at hle
    exact le_antisymm (Subtype.coe_le_coe.mp (fval y).2.2) hge

/-- Every completely regular `T₁` space is Hausdorff (`T2Space`). -/
theorem isCompletelyRegular_t1_t2 (X : Type*) [TopologicalSpace X] [T1Space X]
    (hX : IsCompletelyRegular X) : T2Space X := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨f, hfx, hfy⟩ := hX {y} x isClosed_singleton (Set.notMem_singleton_iff.mpr hxy)
  have hfy1 : f y = 1 := hfy y (Set.mem_singleton y)
  have h01 : (0 : Set.Icc (0 : ℝ) 1) ≠ 1 := by
    intro h
    have : (0 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at this
  obtain ⟨U, V, hU, hV, h0U, h1V, hUV⟩ := t2_separation h01
  exact ⟨f ⁻¹' U, f ⁻¹' V, hU.preimage f.continuous, hV.preimage f.continuous,
    by simpa [hfx] using h0U, by simpa [hfy1] using h1V, hUV.preimage f⟩

/-! ### §2, Satz II. Tychonoff's Embedding Theorem into a Cube `[0, 1]^I` -/

/-- **Canonical evaluation map (§2, Satz II):**
maps each point `x : X` to the point `f ↦ f x` in the Tychonoff cube
`C(X, [0, 1]) → [0, 1]`. -/
def tychonoffEval (X : Type*) [TopologicalSpace X] :
    X → (C(X, Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1) :=
  fun x f => f x

/-- **Tychonoff's Embedding Theorem (§2, Satz II):**
if `X` is a completely regular `T₁` space, then the canonical evaluation map
`tychonoffEval X : X → (C(X, [0, 1]) → [0, 1])` is a topological embedding into the Tychonoff
cube `[0, 1]^{C(X, [0, 1])}`. -/
theorem tychonoff_embedding (X : Type*) [TopologicalSpace X] [T1Space X]
    (hX : IsCompletelyRegular X) :
    Topology.IsEmbedding (tychonoffEval X) := by
  refine ⟨?_, ?_⟩
  · rw [Topology.isInducing_iff_nhds]
    intro x
    apply le_antisymm
    · have hcont : Continuous (tychonoffEval X) := continuous_pi fun f => f.continuous
      exact hcont.continuousAt.tendsto.le_comap
    · intro U hU
      rw [mem_nhds_iff] at hU
      obtain ⟨V, hVU, hVopen, hxV⟩ := hU
      obtain ⟨f, hfx, hfVc⟩ := hX Vᶜ x hVopen.isClosed_compl (not_not.mpr hxV)
      let W : Set (C(X, Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1) := {p | p f ≠ 1}
      have hWopen : IsOpen W := isClosed_singleton.isOpen_compl.preimage (continuous_apply f)
      have h01 : (0 : Set.Icc (0 : ℝ) 1) ≠ 1 := by
        intro h
        have : (0 : ℝ) = 1 := congrArg Subtype.val h
        norm_num at this
      have hxW : tychonoffEval X x ∈ W := by
        change f x ≠ 1
        rw [hfx]
        exact h01
      refine Filter.mem_comap.mpr ⟨W, hWopen.mem_nhds hxW, ?_⟩
      intro y hyW
      apply hVU
      by_contra hyV
      exact hyW (hfVc y hyV)
  · intro x y hxy
    by_contra hne
    obtain ⟨f, hfx, hfy⟩ := hX {y} x isClosed_singleton (Set.notMem_singleton_iff.mpr hne)
    have hEq : f x = f y := congrFun hxy f
    rw [hfx, hfy y (Set.mem_singleton y)] at hEq
    have : (0 : ℝ) = 1 := congrArg Subtype.val hEq
    norm_num at this

/-- **Characterization of Tychonoff spaces via cube embeddings (§2, Satz II):**
a topological space `X` is completely regular and `T₁` if and only if it admits a topological
embedding into a Tychonoff cube `ι → [0, 1]`. -/
theorem isCompletelyRegular_t1_iff_exists_cube_embedding (X : Type u) [TopologicalSpace X] :
    (IsCompletelyRegular X ∧ T1Space X) ↔
      ∃ (ι : Type u) (e : X → (ι → Set.Icc (0 : ℝ) 1)), Topology.IsEmbedding e := by
  constructor
  · rintro ⟨hCR, hT1⟩
    exact ⟨C(X, Set.Icc (0 : ℝ) 1), tychonoffEval X, tychonoff_embedding X hCR⟩
  · rintro ⟨ι, e, he⟩
    have hcube : IsCompletelyRegular (ι → Set.Icc (0 : ℝ) 1) :=
      isCompletelyRegular_pi fun _ => compact_t2_isCompletelyRegular (Set.Icc (0 : ℝ) 1)
    exact ⟨isCompletelyRegular_inducing he.isInducing hcube, he.t1Space⟩

/-! ### §2, Hauptsatz. Tychonoff's Compactification Theorem -/

/-- **Tychonoff's compactification (§2, Hauptsatz):**
the closure of the image of `X` under `tychonoffEval X` inside the Tychonoff cube
`C(X, [0, 1]) → [0, 1]`. For any completely regular `T₁` space `X`, this is a compact Hausdorff
space containing `X` as a dense subspace (and in fact satisfies the Stone–Čech universal property
for continuous maps to `[0, 1]`). -/
def tychonoffCompactification (X : Type*) [TopologicalSpace X] : Type _ :=
  ↥(closure (Set.range (tychonoffEval X)))

instance instTopologicalSpaceTychonoffCompactification (X : Type*) [TopologicalSpace X] :
    TopologicalSpace (tychonoffCompactification X) :=
  inferInstanceAs (TopologicalSpace ↥(closure (Set.range (tychonoffEval X))))

/-- Canonical map from `X` into `tychonoffCompactification X`. -/
def tychonoffCompactificationMap (X : Type*) [TopologicalSpace X] :
    X → tychonoffCompactification X :=
  fun x => ⟨tychonoffEval X x, subset_closure ⟨x, rfl⟩⟩

/-- `tychonoffCompactification X` is compact (closed subset of a compact Tychonoff cube). -/
theorem tychonoffCompactification_compact (X : Type*) [TopologicalSpace X] :
    CompactSpace (tychonoffCompactification X) := by
  change CompactSpace ↥(closure (Set.range (tychonoffEval X)))
  exact isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- `tychonoffCompactification X` is Hausdorff (subspace of a Hausdorff Tychonoff cube). -/
theorem tychonoffCompactification_t2 (X : Type*) [TopologicalSpace X] :
    T2Space (tychonoffCompactification X) :=
  inferInstanceAs (T2Space ↥(closure (Set.range (tychonoffEval X))))

/-- The image of `X` under `tychonoffCompactificationMap X` is dense in
`tychonoffCompactification X`. -/
theorem tychonoffCompactificationMap_denseRange (X : Type*) [TopologicalSpace X] :
    DenseRange (tychonoffCompactificationMap X) := by
  intro y
  rw [mem_closure_iff]
  intro U hU hyU
  obtain ⟨V, hVopen, rfl⟩ := isOpen_induced_iff.mp hU
  have hyV : y.1 ∈ V := hyU
  obtain ⟨z, hzV, ⟨x, rfl⟩⟩ := mem_closure_iff.mp y.2 V hVopen hyV
  exact ⟨tychonoffCompactificationMap X x, hzV, ⟨x, rfl⟩⟩

/-- For any completely regular `T₁` space `X`, `tychonoffCompactificationMap X` is a topological
embedding of `X` into `tychonoffCompactification X`. -/
theorem tychonoffCompactificationMap_isEmbedding (X : Type*) [TopologicalSpace X] [T1Space X]
    (hX : IsCompletelyRegular X) :
    Topology.IsEmbedding (tychonoffCompactificationMap X) := by
  have hcomp : Subtype.val ∘ tychonoffCompactificationMap X = tychonoffEval X := rfl
  have hemb : Topology.IsEmbedding (Subtype.val ∘ tychonoffCompactificationMap X) := by
    rw [hcomp]
    exact tychonoff_embedding X hX
  have hcont : Continuous (tychonoffCompactificationMap X) :=
    (tychonoff_embedding X hX).continuous.subtype_mk fun x => subset_closure (Set.mem_range_self x)
  exact hemb.of_comp hcont continuous_subtype_val

/-- **Existence of a compact Hausdorff compactification (§2, Hauptsatz):**
every completely regular `T₁` space `X` admits a dense topological embedding into a compact
Hausdorff space `K`. -/
theorem tychonoff_compactification_exists (X : Type u) [TopologicalSpace X] [T1Space X]
    (hX : IsCompletelyRegular X) :
    ∃ (K : Type u) (_ : TopologicalSpace K),
      CompactSpace K ∧ T2Space K ∧
      ∃ e : X → K, Topology.IsEmbedding e ∧ DenseRange e :=
  ⟨tychonoffCompactification X, inferInstance,
    tychonoffCompactification_compact X,
    tychonoffCompactification_t2 X,
    tychonoffCompactificationMap X,
    tychonoffCompactificationMap_isEmbedding X hX,
    tychonoffCompactificationMap_denseRange X⟩

/-- **Tychonoff's Characterization Theorem (§2, Hauptsatz — embedding form):**
a topological space `X` is completely regular and `T₁` if and only if it admits a topological
embedding into some compact Hausdorff space `K`. -/
theorem isCompletelyRegular_t1_iff_compact_t2_extension (X : Type u) [TopologicalSpace X] :
    (IsCompletelyRegular X ∧ T1Space X) ↔
      ∃ (K : Type u) (_ : TopologicalSpace K),
        CompactSpace K ∧ T2Space K ∧ ∃ e : X → K, Topology.IsEmbedding e := by
  constructor
  · rintro ⟨hCR, hT1⟩
    obtain ⟨K, tK, hcomp, hT2, e, he, -⟩ := tychonoff_compactification_exists X hCR
    exact ⟨K, tK, hcomp, hT2, e, he⟩
  · rintro ⟨K, tK, hcomp, hT2, e, he⟩
    exact ⟨isCompletelyRegular_inducing he.isInducing (compact_t2_isCompletelyRegular K),
      he.t1Space⟩

/-- **Tychonoff's Characterization Theorem (§2, Hauptsatz — dense compactification form):**
a topological space `X` is completely regular and `T₁` if and only if it admits a dense
topological embedding into some compact Hausdorff space `K`. -/
theorem isCompletelyRegular_t1_iff_dense_compact_t2_extension (X : Type u) [TopologicalSpace X] :
    (IsCompletelyRegular X ∧ T1Space X) ↔
      ∃ (K : Type u) (_ : TopologicalSpace K),
        CompactSpace K ∧ T2Space K ∧ ∃ e : X → K, Topology.IsEmbedding e ∧ DenseRange e := by
  constructor
  · rintro ⟨hCR, hT1⟩
    exact tychonoff_compactification_exists X hCR
  · rintro ⟨K, tK, hcomp, hT2, e, he, -⟩
    exact ⟨isCompletelyRegular_inducing he.isInducing (compact_t2_isCompletelyRegular K),
      he.t1Space⟩

/-- **Unique continuous extension property (Stone–Čech property for `[0, 1]`-valued maps):**
every continuous function `f : C(X, [0, 1])` extends uniquely to a continuous function
`F : C(tychonoffCompactification X, [0, 1])` along `tychonoffCompactificationMap X`. -/
theorem tychonoffCompactification_extends_unique (X : Type*) [TopologicalSpace X]
    (f : C(X, Set.Icc (0 : ℝ) 1)) :
    ∃! F : C(tychonoffCompactification X, Set.Icc (0 : ℝ) 1),
      ∀ x : X, F (tychonoffCompactificationMap X x) = f x := by
  refine ⟨⟨fun y => y.1 f, (continuous_apply f).comp continuous_subtype_val⟩,
    fun x => rfl, ?_⟩
  intro F hF
  apply ContinuousMap.ext
  intro y
  have hEq : (F : tychonoffCompactification X → Set.Icc (0 : ℝ) 1) =
      fun z => z.1 f := by
    apply (tychonoffCompactificationMap_denseRange X).equalizer F.continuous
      ((continuous_apply f).comp continuous_subtype_val)
    funext x
    exact hF x
  exact congrFun hEq y

end SovietLean.Tychonoff1930
