module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UrysohnsLemma

/-!
# Urysohn (1925), *Über die Mächtigkeit der zusammenhängenden Mengen*

Entry: `entries/analysis/1925-urysohn-maechtigkeit-zusammenhaengender-mengen/`.

Paul Urysohn's posthumous memoir (*Mathematische Annalen* 94 (1925), 262–295; finished at
Le Batz on 14 August 1924, three days before his death, and prepared for publication by
P. Alexandroff) investigates the cardinality of connected sets in general topological spaces.
In its course it introduces the hierarchy of separation axioms (`α`, `ᾱ`, `β`, `γ`, `δ`), proves
cardinality theorems for sets of positive dimension in normal and regular spaces (Kap. II),
constructs a countable connected second-countable Hausdorff space (Kap. III), and in Appendix III
(*Über ein Problem von Herrn M. Fréchet*, §§ 24–28) proves **Urysohn's Lemma** (§ 25), its
converse characterizing normality (§ 28), and the **Tietze–Urysohn Extension Theorem** (§ 28).

## Formal version

| Paper | Lean | Status |
|---|---|---|
| § 25, Satz: Urysohn's Lemma | `urysohn_lemma` | proved |
| § 28 (p. 293): `[α, β]` version of Urysohn's Lemma | `urysohn_lemma_Icc` | proved |
| § 28 (p. 295): Converse (equivalence with normality) | `normalSpace_iff_urysohn` | proved |
| § 25, Vorbemerkung: Point separation | `exists_continuous_ne_of_normal` | proved |
| § 25, Vorbemerkung: Complete regularity | `exists_continuous_zero_one_of_mem_isOpen` | proved |
| § 5: Normality (`γ`) ↔ `γ̄` | `normalSpace_iff_closure_disjoint` | proved |
| § 10, Hilfssatz 1: `F ⊆ G₀ ⊆ closure G₀ ⊆ G₁` | `hilfssatz_1` | proved |
| § 10, Hilfssatz 4 & Zusatz: Real scale `{G_t}` | `hilfssatz_4_real_scale` | proved |
| § 9, Satz I: `dim C > 0` in normal `T₁` → `𝔠 ≤ #C` | `satz_I_posDim` | proved |
| § 9, Satz I: Connected normal `T₁` → `𝔠 ≤ #X` | `continuum_le_card_of_connectedSpace` | proved |
| § 9, Cor.: Countable connected normal `T₁` | `not_countable_of_connected_normal` | proved |
| § 4, Satz: Countable separated sets in regular | `separated_countable_of_regular` | proved |
| § 4, Folg.: Countable regular → compl. normal | `completelyNormalSpace_of_countable_regular` | proved |
| § 9, Satz II: `dim C > 0` in regular `T₁` | `uncountable_of_posDim_regular` | proved |
| § 7, Satz & Folg.: Inseparable points → connected | `connectedSpace_of_inseparable` | proved |
| § 26: All pairs inseparable → continuous `f` const | `continuous_const_of_inseparable` | proved |
| § 27: Point-separating functions → `𝔠 ≤ #C` | `continuum_le_card_of_separatesPoints` | proved |
| § 28 (pp. 293–294): Tietze–Urysohn Extension Theorem | `tietze_urysohn_extension` | proved |

### How the formal statements match the paper

* **Topological spaces & separation axioms.** Following Hausdorff's *Grundzüge der Mengenlehre*
  (1914), Urysohn's "topological spaces" (*topologische Räume*) are Hausdorff (`T2Space`) by
  definition, and in particular satisfy `T1Space` (every singleton is closed). In Mathlib,
  `NormalSpace` and `RegularSpace` do **not** include `T1Space` (which is bundled in `T4Space`
  and `T3Space`). We therefore state each theorem with the exact hypotheses it genuinely needs:
  Urysohn's Lemma, its converse, Hilfssätze 1 & 4, and the Tietze–Urysohn extension theorem need
  only `[NormalSpace X]`, whereas point separation (§ 25 Vorbemerkung) and the cardinality
  theorems (Satz I & Satz II) also use `[T1Space X]` so that singletons `{x}` are closed.
* **Separated sets (`abgesondert`, Eq. (1)).** Urysohn writes `H(A, B) = A·B̄ + B·Ā = 0`; we
  define `IsSeparated A B` as `Disjoint A (closure B) ∧ Disjoint B (closure A)`.
* **Connectedness between two points (§ 7) and Dimension 0 (§ 8).** We define `ConnectedBetween`,
  `HasDimZero` (Eq. (6)), and `HasPosDim` literally from Urysohn's definitions. Note that in
  § 1 (p. 263) and Footnote 22, Urysohn excludes one-point sets when speaking of "connected sets";
  in Lean we make this explicit via `Nontrivial X` or `∃ a ∈ C, ∃ b ∈ C, a ≠ b`.
* **Cardinality of the continuum.** Urysohn writes `2 ^ ℵ₀` (*Mächtigkeit des Kontinuums*),
  which is Mathlib's `Cardinal.continuum` (`𝔠`).
* **Proof strategy & Mathlib credits.** Our proofs of `urysohn_lemma` and
  `tietze_urysohn_extension` cite Mathlib's `exists_continuous_zero_one_of_isClosed`
  (`Mathlib/Topology/UrysohnsLemma.lean`, by Yury Kudryashov) and
  `BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding'`
  (`Mathlib/Topology/TietzeExtension.lean`, by Yury Kudryashov). Following Mathlib's direction,
  we derive the real-indexed scale `hilfssatz_4_real_scale` directly from `urysohn_lemma` (whereas
  Urysohn constructs the dyadic/real scale first in § 10 and deduces Urysohn's Lemma from it in
  § 25). Our proofs of § 4 (`separated_countable_of_regular`), § 9 Satz I (`satz_I_posDim`),
  § 9 Satz II (`uncountable_of_posDim_regular`), § 7, § 26, § 27, and the converse in § 28 follow
  Urysohn's own arguments directly.
-/

@[expose] public section

open Set Filter Topology
open scoped Cardinal

namespace SovietLean.Urysohn1925

variable {X : Type*} [TopologicalSpace X]

/-! ### Basic definitions from Einleitung (§ 1) and Kapitel I (§§ 5, 7, 8) -/

/-- Two sets `A` and `B` are *separated* (*abgesondert*, § 1, Eq. (1)) if
`H(A, B) = A ∩ closure B ∪ B ∩ closure A = ∅`. -/
def IsSeparated (A B : Set X) : Prop :=
  Disjoint A (closure B) ∧ Disjoint B (closure A)

/-- Two points `a, b` are *inseparable* (*untrennbare Punkte*, § 5, Eq. (5*)) if every pair of
open neighborhoods `U ∋ a` and `V ∋ b` has closures that intersect: `closure U ∩ closure V ≠ ∅`. -/
def Inseparable (a b : X) : Prop :=
  ∀ U V : Set X, IsOpen U → IsOpen V → a ∈ U → b ∈ V → (closure U ∩ closure V).Nonempty

/-- A set `C` is *connected between `a` and `b`* (*zwischen `a` und `b` zusammenhängend*, § 7)
if `a, b ∈ C` and `C` cannot be split into two separated sets `A, B` with `a ∈ A` and `b ∈ B`. -/
def ConnectedBetween (C : Set X) (a b : X) : Prop :=
  a ∈ C ∧ b ∈ C ∧
    ∀ A B : Set X, C = A ∪ B → IsSeparated A B → a ∈ A → b ∈ B → False

/-- A nonempty set `C` has *dimension 0* (`dim C = 0`, § 8, Eq. (6)) if for every `x ∈ C` and
every open neighborhood `U` of `x`, `C` can be split as `C = A ∪ B` with `A, B` separated
(`H(A, B) = 0`) and `x ∈ A ⊆ U` (note: `B` may be empty). -/
def HasDimZero (C : Set X) : Prop :=
  C.Nonempty ∧ ∀ x ∈ C, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ A B : Set X, C = A ∪ B ∧ IsSeparated A B ∧ x ∈ A ∧ A ⊆ U

/-- A set `C` has *positive dimension* (`dim C > 0`, § 8) if `C` is nonempty and does not have
dimension 0. -/
def HasPosDim (C : Set X) : Prop :=
  C.Nonempty ∧ ¬ HasDimZero C

/-! ### Helper lemmas on `IsSeparated`, `ConnectedBetween`, and `HasPosDim` -/

lemma isSeparated_symm {A B : Set X} (h : IsSeparated A B) : IsSeparated B A :=
  ⟨h.2, h.1⟩

lemma isSeparated_disjoint {A B : Set X} (h : IsSeparated A B) : Disjoint A B :=
  h.1.mono_right subset_closure

lemma isSeparated_of_disjoint_isOpen {A B U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hAU : A ⊆ U) (hBV : B ⊆ V) (hUV : Disjoint U V) :
    IsSeparated A B := by
  refine ⟨?_, ?_⟩
  · have hcl : closure B ⊆ Uᶜ :=
      closure_minimal (hBV.trans hUV.symm.subset_compl_right) hU.isClosed_compl
    exact disjoint_left.2 fun x hxA hxB => hcl hxB (hAU hxA)
  · have hcl : closure A ⊆ Vᶜ :=
      closure_minimal (hAU.trans hUV.subset_compl_right) hV.isClosed_compl
    exact disjoint_left.2 fun x hxB hxA => hcl hxA (hBV hxB)

/-- Every connected set `C` containing `a` and `b` is connected between `a` and `b` (§ 7). -/
theorem connectedBetween_of_isConnected {C : Set X} (hC : IsConnected C)
    {a b : X} (ha : a ∈ C) (hb : b ∈ C) : ConnectedBetween C a b := by
  refine ⟨ha, hb, fun A B hCAB hsep haA hbB => ?_⟩
  have hclB : C ⊆ (closure B)ᶜ ∪ (closure A)ᶜ := by
    intro x hx
    rw [hCAB] at hx
    rcases hx with hxA | hxB
    · exact Or.inl (disjoint_left.1 hsep.1 hxA)
    · exact Or.inr (disjoint_left.1 hsep.2 hxB)
  have hneA : (C ∩ (closure B)ᶜ).Nonempty :=
    ⟨a, ha, disjoint_left.1 hsep.1 haA⟩
  have hneB : (C ∩ (closure A)ᶜ).Nonempty :=
    ⟨b, hb, disjoint_left.1 hsep.2 hbB⟩
  obtain ⟨x, hxC, hx1, hx2⟩ :=
    hC.isPreconnected _ _ isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl
      hclB hneA hneB
  rw [hCAB] at hxC
  rcases hxC with hxA | hxB
  · exact hx2 (subset_closure hxA)
  · exact hx1 (subset_closure hxB)

/-- In a `T₁` space, every set connected between two distinct points `a ≠ b` has positive
dimension (§ 8, p. 270). -/
theorem hasPosDim_of_connectedBetween [T1Space X] {C : Set X} {a b : X}
    (hab : a ≠ b) (hC : ConnectedBetween C a b) : HasPosDim C := by
  refine ⟨⟨a, hC.1⟩, fun h0 => ?_⟩
  have hopen : IsOpen ({b}ᶜ : Set X) := isClosed_singleton.isOpen_compl
  have ha_mem : a ∈ ({b}ᶜ : Set X) := hab
  obtain ⟨A, B, hCAB, hsep, haA, hAU⟩ := h0.2 a hC.1 {b}ᶜ hopen ha_mem
  have hbB : b ∈ B := by
    have hbAB : b ∈ A ∪ B := hCAB ▸ hC.2.1
    rcases hbAB with hbA | hbB
    · exact absurd rfl (hAU hbA)
    · exact hbB
  exact hC.2.2 A B hCAB hsep haA hbB

/-- In a `T₁` space, every connected set with at least two distinct points has positive
dimension (§ 8). -/
theorem hasPosDim_of_isConnected [T1Space X] {C : Set X} (hC : IsConnected C)
    {a b : X} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) : HasPosDim C :=
  hasPosDim_of_connectedBetween hab (connectedBetween_of_isConnected hC ha hb)

/-! ### Kapitel I (§§ 4, 5, 7) -/

/-- **§ 4, Satz** (attributed in Footnote 19 to P. Alexandroff for disjoint closed sets):
In a regular space, any two at most countable separated sets `A` and `B` can be separated by
disjoint open sets `G_A ⊇ A` and `G_B ⊇ B`. -/
theorem separated_countable_of_regular [RegularSpace X] {A B : Set X}
    (hAc : A.Countable) (hBc : B.Countable) (hsep : IsSeparated A B) :
    ∃ G_A G_B : Set X, IsOpen G_A ∧ IsOpen G_B ∧ A ⊆ G_A ∧ B ⊆ G_B ∧ Disjoint G_A G_B := by
  -- Handle empty cases directly so both sets can be enumerated by `ℕ`.
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, empty_disjoint _⟩
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, disjoint_empty _⟩
  obtain ⟨a, ha_range⟩ := hAc.exists_eq_range hAne
  obtain ⟨b, hb_range⟩ := hBc.exists_eq_range hBne
  have haA : ∀ n, a n ∈ A := fun n => ha_range ▸ mem_range_self n
  have hbB : ∀ n, b n ∈ B := fun n => hb_range ▸ mem_range_self n
  -- For each `a n ∉ closure B`, choose open `U n ∋ a n` with `closure (U n)` disjoint from
  -- `closure B` (using regularity); symmetrically for `b n ∉ closure A`.
  have hU_exists : ∀ n, ∃ U : Set X, IsOpen U ∧ a n ∈ U ∧ Disjoint (closure U) (closure B) := by
    intro n
    have hnot : a n ∉ closure B := disjoint_left.1 hsep.1 (haA n)
    obtain ⟨U, ⟨haU, hUopen⟩, hclU⟩ :=
      (hasBasis_opens_closure (a n)).mem_iff.1 (isClosed_closure.isOpen_compl.mem_nhds hnot)
    exact ⟨U, hUopen, haU, subset_compl_iff_disjoint_right.1 hclU⟩
  have hV_exists : ∀ n, ∃ V : Set X, IsOpen V ∧ b n ∈ V ∧ Disjoint (closure V) (closure A) := by
    intro n
    have hnot : b n ∉ closure A := disjoint_left.1 hsep.2 (hbB n)
    obtain ⟨V, ⟨hbV, hVopen⟩, hclV⟩ :=
      (hasBasis_opens_closure (b n)).mem_iff.1 (isClosed_closure.isOpen_compl.mem_nhds hnot)
    exact ⟨V, hVopen, hbV, subset_compl_iff_disjoint_right.1 hclV⟩
  choose U hUopen haU hUdisj using hU_exists
  choose V hVopen hbV hVdisj using hV_exists
  -- Shrink each `U n` by removing `⋃ k ∈ Finset.range (n + 1), closure (V k)`, and symmetrically.
  let W_A : ℕ → Set X := fun n => U n \ ⋃ k ∈ Finset.range (n + 1), closure (V k)
  let W_B : ℕ → Set X := fun n => V n \ ⋃ i ∈ Finset.range (n + 1), closure (U i)
  have hWA_open : ∀ n, IsOpen (W_A n) := fun n =>
    (hUopen n).sdiff (isClosed_biUnion_finset fun _ _ => isClosed_closure)
  have hWB_open : ∀ n, IsOpen (W_B n) := fun n =>
    (hVopen n).sdiff (isClosed_biUnion_finset fun _ _ => isClosed_closure)
  refine ⟨⋃ n, W_A n, ⋃ n, W_B n, isOpen_iUnion hWA_open, isOpen_iUnion hWB_open, ?_, ?_, ?_⟩
  · intro x hx
    rw [ha_range] at hx
    obtain ⟨n, rfl⟩ := hx
    refine mem_iUnion.2 ⟨n, haU n, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro k _ hmem
    exact disjoint_left.1 (hVdisj k) hmem (subset_closure (haA n))
  · intro x hx
    rw [hb_range] at hx
    obtain ⟨n, rfl⟩ := hx
    refine mem_iUnion.2 ⟨n, hbV n, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro i _ hmem
    exact disjoint_left.1 (hUdisj i) hmem (subset_closure (hbB n))
  · rw [disjoint_left]
    intro x hxA hxB
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxA
    obtain ⟨k, hk⟩ := mem_iUnion.1 hxB
    rcases le_total k i with hki | hik
    · exact hi.2 (mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hki),
        subset_closure hk.1⟩)
    · exact hk.2 (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hik),
        subset_closure hi.1⟩)

/-- **§ 4, Folgerung**: Every countable regular space is completely normal
(*vollständig normal*). -/
theorem completelyNormalSpace_of_countable_regular [Countable X] [RegularSpace X] :
    CompletelyNormalSpace X :=
  ⟨fun s t hst hts => by
    have hsep : IsSeparated s t := ⟨hts, hst.symm⟩
    obtain ⟨G_A, G_B, hGA, hGB, hsGA, htGB, hdisj⟩ :=
      separated_countable_of_regular (to_countable s) (to_countable t) hsep
    exact SeparatedNhds.disjoint_nhdsSet ⟨G_A, G_B, hGA, hGB, hsGA, htGB, hdisj⟩⟩

/-- **§ 5** (p. 267): The separation category `γ` (normality) is equivalent to `γ̄` (separation of
disjoint closed sets by open sets with disjoint *closures*, Eq. (5)). -/
theorem normalSpace_iff_closure_disjoint :
    NormalSpace X ↔
      ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
        ∃ G_A G_B : Set X, IsOpen G_A ∧ IsOpen G_B ∧ A ⊆ G_A ∧ B ⊆ G_B ∧
          Disjoint (closure G_A) (closure G_B) := by
  constructor
  · intro hN A B hA hB hAB
    obtain ⟨G_A, hGA_open, hAGA, hclGA⟩ :=
      normal_exists_closure_subset hA hB.isOpen_compl hAB.subset_compl_right
    obtain ⟨G_B, hGB_open, hBGB, hclGB⟩ :=
      normal_exists_closure_subset hB isClosed_closure.isOpen_compl
        (subset_compl_comm.1 hclGA)
    exact ⟨G_A, G_B, hGA_open, hGB_open, hAGA, hBGB,
      (subset_compl_iff_disjoint_left.1 hclGB)⟩
  · intro h
    refine ⟨fun A B hA hB hAB => ?_⟩
    obtain ⟨G_A, G_B, hGA, hGB, hAGA, hBGB, hcl⟩ := h A B hA hB hAB
    exact ⟨G_A, G_B, hGA, hGB, hAGA, hBGB, hcl.mono subset_closure subset_closure⟩

/-- **§ 7, Satz**: If `a, b` are inseparable points of `X`, then `X` is connected between
`a` and `b`. -/
theorem connectedBetween_of_inseparable {a b : X} (hab : Inseparable a b) :
    ConnectedBetween (univ : Set X) a b := by
  refine ⟨mem_univ a, mem_univ b, fun A B hAB hsep haA hbB => ?_⟩
  have hdisj := isSeparated_disjoint hsep
  have hA_eq : A = Bᶜ := by
    ext x
    constructor
    · exact fun hxA hxB => disjoint_left.1 hdisj hxA hxB
    · intro hx
      have hxAB : x ∈ A ∪ B := hAB ▸ mem_univ x
      exact hxAB.resolve_right hx
  have hB_eq : B = Aᶜ := by
    ext x
    constructor
    · exact fun hxB hxA => disjoint_left.1 hdisj hxA hxB
    · intro hx
      have hxAB : x ∈ A ∪ B := hAB ▸ mem_univ x
      exact hxAB.resolve_left hx
  have hA_closed : IsClosed A := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    rw [hA_eq]
    exact fun hxB => disjoint_left.1 hsep.2 hxB hx
  have hB_closed : IsClosed B := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    rw [hB_eq]
    exact fun hxA => disjoint_left.1 hsep.1 hxA hx
  have hA_open : IsOpen A := by rw [hA_eq]; exact hB_closed.isOpen_compl
  have hB_open : IsOpen B := by rw [hB_eq]; exact hA_closed.isOpen_compl
  obtain ⟨x, hxA, hxB⟩ := hab A B hA_open hB_open haA hbB
  rw [hA_closed.closure_eq] at hxA
  rw [hB_closed.closure_eq] at hxB
  exact disjoint_left.1 hdisj hxA hxB

/-- **§ 7, Folgerung**: A space in which a fixed point `a` is inseparable from every other point
is connected. -/
theorem connectedSpace_of_inseparable {a : X} (ha : ∀ b : X, Inseparable a b) :
    ConnectedSpace X := by
  refine { toNonempty := ⟨a⟩, isPreconnected_univ := ?_ }
  intro U V hU hV hUV hUne hVne
  rcases hUV (mem_univ a) with haU | haV
  · obtain ⟨b, -, hbV⟩ := hVne
    by_contra hdisj
    rw [not_nonempty_iff_eq_empty] at hdisj
    have hUV_empty : U ∩ V = ∅ := by simpa only [univ_inter] using hdisj
    have hsep : IsSeparated U V :=
      isSeparated_of_disjoint_isOpen hU hV Subset.rfl Subset.rfl
        (disjoint_iff_inter_eq_empty.2 hUV_empty)
    exact (connectedBetween_of_inseparable (ha b)).2.2 U V
      (univ_subset_iff.1 hUV).symm hsep haU hbV
  · obtain ⟨b, -, hbU⟩ := hUne
    by_contra hdisj
    rw [not_nonempty_iff_eq_empty] at hdisj
    have hUV_empty : U ∩ V = ∅ := by simpa only [univ_inter] using hdisj
    have hsep : IsSeparated V U :=
      isSeparated_of_disjoint_isOpen hV hU Subset.rfl Subset.rfl
        (disjoint_iff_inter_eq_empty.2 (inter_comm U V ▸ hUV_empty))
    exact (connectedBetween_of_inseparable (ha b)).2.2 V U
      (by rw [union_comm]; exact (univ_subset_iff.1 hUV).symm) hsep haV hbU

/-! ### Anhang III (§ 25 & § 28): Urysohn's Lemma and Characterization of Normality -/

/-- **§ 25, Satz (Urysohn's Lemma)**: Let `A` and `B` be two disjoint closed subsets of a normal
space `X`. Then there exists a continuous function `f : X → ℝ` such that `f x = 0` on `A`,
`f x = 1` on `B`, and `0 ≤ f x ≤ 1` for all `x ∈ X`.

Proved by citing Mathlib's `exists_continuous_zero_one_of_isClosed` (Yury Kudryashov). -/
theorem urysohn_lemma [NormalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x ∈ A, f x = 0) ∧ (∀ x ∈ B, f x = 1) ∧
      ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
  obtain ⟨f, hfA, hfB, hf01⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
  exact ⟨f, f.continuous, fun x hx => hfA hx, fun x hx => hfB hx, fun x => hf01 x⟩

/-- **§ 28 (p. 293), general `[α, β]` form of Urysohn's Lemma**: In the statement of § 25, the
values `0` and `1` may be replaced by any two real numbers `α ≤ β`. -/
theorem urysohn_lemma_Icc [NormalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) {α β : ℝ} (hαβ : α ≤ β) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x ∈ A, f x = α) ∧ (∀ x ∈ B, f x = β) ∧
      ∀ x, α ≤ f x ∧ f x ≤ β := by
  obtain ⟨g, hgc, hgA, hgB, hg01⟩ := urysohn_lemma hA hB hAB
  refine ⟨fun x => α + (β - α) * g x, by fun_prop, ?_, ?_, ?_⟩
  · intro x hx; simp [hgA x hx]
  · intro x hx; simp [hgB x hx]
  · intro x
    have h0 := (hg01 x).1
    have h1 := (hg01 x).2
    constructor <;> nlinarith

/-- **§ 25, Vorbemerkung (first statement)**: In a normal `T₁` space, for any two distinct points
`a ≠ b`, there exists a continuous function `f : X → ℝ` with `f a = 0`, `f b = 1` (in particular
`f a ≠ f b`), and `0 ≤ f x ≤ 1` everywhere. -/
theorem exists_continuous_ne_of_normal [NormalSpace X] [T1Space X] {a b : X} (hab : a ≠ b) :
    ∃ f : X → ℝ, Continuous f ∧ f a = 0 ∧ f b = 1 ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
  obtain ⟨f, hfc, hfA, hfB, hf01⟩ :=
    urysohn_lemma (isClosed_singleton (x := a)) (isClosed_singleton (x := b))
      (disjoint_singleton.2 hab)
  exact ⟨f, hfc, hfA a rfl, hfB b rfl, hf01⟩

/-- **§ 25, Vorbemerkung (second statement, complete regularity of normal `T₁` spaces)**:
For every point `a` and every open set `G ∋ a` in a normal `T₁` space, there exists a continuous
function `f : X → ℝ` with `f a = 0`, `f x = 1` for all `x ∉ G`, and `0 ≤ f x ≤ 1`. -/
theorem exists_continuous_zero_one_of_mem_isOpen [NormalSpace X] [T1Space X]
    {a : X} {G : Set X} (hG : IsOpen G) (haG : a ∈ G) :
    ∃ f : X → ℝ, Continuous f ∧ f a = 0 ∧ (∀ x ∉ G, f x = 1) ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
  obtain ⟨f, hfc, hfA, hfB, hf01⟩ :=
    urysohn_lemma (isClosed_singleton (x := a)) hG.isClosed_compl
      (disjoint_singleton_left.2 (notMem_compl_iff.2 haG))
  exact ⟨f, hfc, hfA a rfl, fun x hx => hfB x hx, hf01⟩

/-- **§ 28 (p. 295), Converse of Urysohn's Lemma**: A topological space is normal if and only if
any two disjoint closed sets `A, B` can be separated by a continuous real-valued function `f`
taking value `0` on `A` and `1` on `B` (even without assuming `0 ≤ f ≤ 1`). -/
theorem normalSpace_iff_urysohn :
    NormalSpace X ↔
      ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
        ∃ f : X → ℝ, Continuous f ∧ (∀ x ∈ A, f x = 0) ∧ (∀ x ∈ B, f x = 1) := by
  constructor
  · intro hN A B hA hB hAB
    obtain ⟨f, hfc, hfA, hfB, _⟩ := urysohn_lemma hA hB hAB
    exact ⟨f, hfc, hfA, hfB⟩
  · intro h
    refine ⟨fun A B hA hB hAB => ?_⟩
    obtain ⟨f, hfc, hfA, hfB⟩ := h A B hA hB hAB
    refine ⟨f ⁻¹' Iio (1 / 2 : ℝ), f ⁻¹' Ioi (1 / 2 : ℝ),
      isOpen_Iio.preimage hfc, isOpen_Ioi.preimage hfc, ?_, ?_, ?_⟩
    · intro x hx
      change f x < 1 / 2
      rw [hfA x hx]; norm_num
    · intro x hx
      change (1 / 2 : ℝ) < f x
      rw [hfB x hx]; norm_num
    · exact disjoint_left.2 fun x hx1 hx2 => not_lt_of_gt hx2 hx1

/-! ### Kapitel II (§§ 9–11): Scales of Open Sets and Cardinality Theorems -/

/-- **§ 10, Hilfssatz 1**: In a normal space, if `F` is closed, `G₁` is open, and `F ⊆ G₁`,
there exists an open set `G₀` such that `F ⊆ G₀` and `closure G₀ ⊆ G₁`. -/
theorem hilfssatz_1 [NormalSpace X] {F G₁ : Set X}
    (hF : IsClosed F) (hG₁ : IsOpen G₁) (hFG₁ : F ⊆ G₁) :
    ∃ G₀ : Set X, IsOpen G₀ ∧ F ⊆ G₀ ∧ closure G₀ ⊆ G₁ :=
  normal_exists_closure_subset hF hG₁ hFG₁

/-- **§ 10, Hilfssatz 4 & Zusatz**: In a normal space, for any closed set `F` and open set
`G₁ ⊇ F`, there exists a family `{G_t}` of open sets indexed by `t ∈ [0, 1]` such that:
1. `F ⊆ G 0` and `G 1 = G₁`;
2. `0 ≤ t₁ < t₂ ≤ 1 → closure (G t₁) ⊆ G t₂`;
3. (Zusatz) the boundaries `Φ t = closure (G t) \ G t` are pairwise disjoint for distinct
   `t₁, t₂ ∈ [0, 1]`. -/
theorem hilfssatz_4_real_scale [NormalSpace X] {F G₁ : Set X}
    (hF : IsClosed F) (hG₁ : IsOpen G₁) (hFG₁ : F ⊆ G₁) :
    ∃ G : ℝ → Set X,
      (∀ t ∈ Icc (0 : ℝ) 1, IsOpen (G t)) ∧
      F ⊆ G 0 ∧ G 1 = G₁ ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, t₁ < t₂ → closure (G t₁) ⊆ G t₂) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, t₁ ≠ t₂ →
        Disjoint (closure (G t₁) \ G t₁) (closure (G t₂) \ G t₂)) := by
  obtain ⟨f, hfc, hfF, hfG₁, _⟩ :=
    urysohn_lemma hF hG₁.isClosed_compl (disjoint_compl_right_iff_subset.2 hFG₁)
  let G : ℝ → Set X := fun t => if t < 1 then {x | f x < (t + 1) / 3} else G₁
  have hG_open : ∀ t ∈ Icc (0 : ℝ) 1, IsOpen (G t) := by
    intro t _
    dsimp only [G]
    split_ifs
    · exact isOpen_lt hfc continuous_const
    · exact hG₁
  have hF_sub : F ⊆ G 0 := by
    intro x hx
    dsimp only [G]
    rw [ite_eq_left (by norm_num : (0 : ℝ) < 1)]
    change f x < (0 + 1) / 3
    rw [hfF x hx]; norm_num
  have hG1_eq : G 1 = G₁ := by
    dsimp only [G]
    rw [ite_eq_right (lt_irrefl (1 : ℝ))]
  have hmono : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, t₁ < t₂ → closure (G t₁) ⊆ G t₂ := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have ht₁_lt : t₁ < 1 := lt_of_lt_of_le hlt ht₂.2
    have hGt₁ : G t₁ = {x | f x < (t₁ + 1) / 3} := ite_eq_left ht₁_lt
    have hcl_le : closure (G t₁) ⊆ {x | f x ≤ (t₁ + 1) / 3} := by
      rw [hGt₁]
      exact closure_minimal (fun x (hx : f x < (t₁ + 1) / 3) => hx.le)
        (isClosed_le hfc continuous_const)
    intro x hx
    have hfx : f x ≤ (t₁ + 1) / 3 := hcl_le hx
    dsimp only [G]
    split_ifs with ht₂_lt
    · change f x < (t₂ + 1) / 3
      linarith
    · by_contra hxG₁
      have hfx1 : f x = 1 := hfG₁ x hxG₁
      linarith
  have hdisj_bdry : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, t₁ ≠ t₂ →
      Disjoint (closure (G t₁) \ G t₁) (closure (G t₂) \ G t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact disjoint_left.2 fun x hx1 hx2 => hx2.2 (hmono t₁ ht₁ t₂ ht₂ hlt hx1.1)
    · exact disjoint_left.2 fun x hx1 hx2 => hx1.2 (hmono t₂ ht₂ t₁ ht₁ hgt hx2.1)
  exact ⟨G, hG_open, hF_sub, hG1_eq, hmono, hdisj_bdry⟩

/-- **§ 9, Satz I (proved in § 11)**: In a normal `T₁` space, every set `C` of positive dimension
has at least the cardinality of the continuum: `𝔠 ≤ #C`.

The proof follows Urysohn's § 11 argument verbatim: assuming `#C < 𝔠`, for any `x ∈ C` and open
neighborhood `U ∋ x`, the `𝔠` pairwise disjoint boundaries `Φ_t = closure (G_t) \ G_t`
(`0 ≤ t < 1`) cannot all meet `C`; picking `t₀ < 1` with `C ∩ Φ_{t₀} = ∅` yields a separated
splitting `C = (C ∩ G_{t₀}) ∪ (C \ G_{t₀})` with `x ∈ C ∩ G_{t₀} ⊆ U`, hence `dim C = 0`. -/
theorem satz_I_posDim [NormalSpace X] [T1Space X] {C : Set X} (hC : HasPosDim C) :
    𝔠 ≤ #C := by
  by_contra hlt
  rw [not_le] at hlt
  apply hC.2
  refine ⟨hC.1, fun x hxC U hU hxU => ?_⟩
  obtain ⟨G, hGopen, hxG0, hG1, hmono, hdisj_bdry⟩ :=
    hilfssatz_4_real_scale (isClosed_singleton (x := x)) hU (singleton_subset_iff.2 hxU)
  -- There exists `t₀ ∈ [0, 1)` such that `C` is disjoint from `Φ t₀ = closure (G t₀) \ G t₀`.
  have hex : ∃ t₀ ∈ Ico (0 : ℝ) 1, Disjoint C (closure (G t₀) \ G t₀) := by
    by_contra hall
    push Not at hall
    have hne : ∀ t : Ico (0 : ℝ) 1, (C ∩ (closure (G t.1) \ G t.1)).Nonempty := fun t =>
      not_disjoint_iff_nonempty_inter.1 (hall t.1 t.2)
    let g : Ico (0 : ℝ) 1 → C := fun t =>
      ⟨(hne t).choose, ((hne t).choose_spec).1⟩
    have hg_inj : Function.Injective g := by
      intro t₁ t₂ heq
      by_contra hne_t
      have hne_val : (t₁ : ℝ) ≠ (t₂ : ℝ) := fun h => hne_t (Subtype.ext h)
      have hm1 : (g t₁ : X) ∈ closure (G t₁.1) \ G t₁.1 := ((hne t₁).choose_spec).2
      have hm2 : (g t₂ : X) ∈ closure (G t₂.1) \ G t₂.1 := ((hne t₂).choose_spec).2
      have hval_eq : (g t₁ : X) = (g t₂ : X) := congrArg Subtype.val heq
      exact disjoint_left.1
        (hdisj_bdry t₁.1 ⟨t₁.2.1, t₁.2.2.le⟩ t₂.1 ⟨t₂.2.1, t₂.2.2.le⟩ hne_val)
        hm1 (hval_eq ▸ hm2)
    have hcard : Cardinal.lift.{_} #(Ico (0 : ℝ) 1) ≤ #C :=
      Cardinal.mk_le_of_injective (f := fun t : ULift (Ico (0 : ℝ) 1) => g t.down)
        (fun _ _ h => ULift.ext (hg_inj h))
    rw [Cardinal.mk_Ico_real zero_lt_one, Cardinal.lift_continuum] at hcard
    exact not_lt_of_ge hcard hlt
  obtain ⟨t₀, ht₀, hCΦ⟩ := hex
  have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1, ht₀.2.le⟩
  refine ⟨C ∩ G t₀, C \ (C ∩ G t₀), (union_sdiff_cancel inter_subset_left).symm, ?_, ?_, ?_⟩
  · -- `A ⊆ G t₀` and `B ⊆ (closure (G t₀))ᶜ`, which are disjoint open sets.
    refine isSeparated_of_disjoint_isOpen (hGopen t₀ ht₀_Icc) isClosed_closure.isOpen_compl
      inter_subset_right ?_ (disjoint_compl_right_iff_subset.2 subset_closure)
    intro y ⟨hyC, hy_not⟩
    have hy_notG : y ∉ G t₀ := fun h => hy_not ⟨hyC, h⟩
    exact fun hycl => disjoint_left.1 hCΦ hyC ⟨hycl, hy_notG⟩
  · refine ⟨hxC, ?_⟩
    rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
    · exact hxG0 rfl
    · exact hmono 0 ⟨le_rfl, zero_le_one⟩ t₀ ht₀_Icc ht₀_pos (subset_closure (hxG0 rfl))
  · refine inter_subset_right.trans ?_
    rw [← hG1]
    exact subset_closure.trans (hmono t₀ ht₀_Icc 1 ⟨zero_le_one, le_rfl⟩ ht₀.2)

/-- **§ 9, Satz I (for sets connected between two points)**: In a normal `T₁` space, every set `C`
connected between two distinct points `a ≠ b` has cardinality at least `𝔠`. -/
theorem continuum_le_card_of_connectedBetween [NormalSpace X] [T1Space X] {C : Set X} {a b : X}
    (hab : a ≠ b) (hC : ConnectedBetween C a b) : 𝔠 ≤ #C :=
  satz_I_posDim (hasPosDim_of_connectedBetween hab hC)

/-- **§ 9, Satz I (for connected subsets)**: In a normal `T₁` space, every connected subset `C`
with at least two points has cardinality at least `𝔠`. -/
theorem continuum_le_card_of_isConnected [NormalSpace X] [T1Space X] {C : Set X}
    (hC : IsConnected C) {a b : X} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) : 𝔠 ≤ #C :=
  satz_I_posDim (hasPosDim_of_isConnected hC ha hb hab)

/-- **Main Cardinality Theorem (Urysohn 1925, § 9, Satz I)**: Every connected normal `T₁` space
with at least two points has cardinality at least the continuum `𝔠`. -/
theorem continuum_le_card_of_connectedSpace [ConnectedSpace X] [Nontrivial X]
    [NormalSpace X] [T1Space X] : 𝔠 ≤ #X := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have h := continuum_le_card_of_isConnected isConnected_univ (mem_univ a) (mem_univ b) hab
  rwa [Cardinal.mk_univ] at h

/-- **Corollary of § 9, Satz I**: No countable nontrivial topological space can be both connected
and normal `T₁`. -/
theorem not_countable_of_connected_normal [ConnectedSpace X] [Nontrivial X]
    [NormalSpace X] [T1Space X] : ¬ Countable X := by
  intro hc
  have hle : #X ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hge : 𝔠 ≤ #X := continuum_le_card_of_connectedSpace
  exact not_le_of_gt Cardinal.aleph0_lt_continuum (hge.trans hle)

/-- **§ 9, Satz II**: In a regular `T₁` space, every set `C` of positive dimension is uncountable.

Proved directly from Satz I and § 4 (Folgerung) exactly as in Urysohn's § 9 (p. 271): if `C`
were countable, then `C` with the subspace topology would be a countable regular `T₁` space,
hence normal by § 4, so Satz I would give `𝔠 ≤ #C ≤ ℵ₀`, contradiction. -/
theorem uncountable_of_posDim_regular [RegularSpace X] [T1Space X] {C : Set X}
    (hC : HasPosDim C) : ¬ C.Countable := by
  intro hCc
  have : Countable C := hCc.to_subtype
  have : CompletelyNormalSpace C := completelyNormalSpace_of_countable_regular
  -- `univ : Set C` has positive dimension in the subspace `C`.
  have hpos_sub : HasPosDim (univ : Set C) := by
    refine ⟨⟨⟨hC.1.some, hC.1.some_mem⟩, mem_univ _⟩,
      fun h0 => hC.2 ⟨hC.1, fun x hxC U hU hxU => ?_⟩⟩
    obtain ⟨A', B', hAB', hsep', hxA', hA'U⟩ :=
      h0.2 ⟨x, hxC⟩ (mem_univ _) ((Subtype.val : C → X) ⁻¹' U)
        (hU.preimage continuous_subtype_val) hxU
    refine ⟨(↑) '' A', (↑) '' B', ?_, ?_, ⟨⟨x, hxC⟩, hxA', rfl⟩, ?_⟩
    · ext y
      constructor
      · intro hy
        rcases (hAB'.symm ▸ mem_univ (⟨y, hy⟩ : C)) with hA | hB
        · exact Or.inl ⟨⟨y, hy⟩, hA, rfl⟩
        · exact Or.inr ⟨⟨y, hy⟩, hB, rfl⟩
      · rintro (⟨⟨z, hz⟩, _, rfl⟩ | ⟨⟨z, hz⟩, _, rfl⟩) <;> exact hz
    · -- Separatedness in the subspace `C` implies separatedness in `X`.
      constructor
      · refine disjoint_left.2 fun y hyA hyB => ?_
        rcases hyA with ⟨⟨z, hzC⟩, hzA', rfl⟩
        have hz_cl : (⟨z, hzC⟩ : C) ∈ closure B' := by
          rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
          exact hyB
        exact disjoint_left.1 hsep'.1 hzA' hz_cl
      · refine disjoint_left.2 fun y hyB hyA => ?_
        rcases hyB with ⟨⟨z, hzC⟩, hzB', rfl⟩
        have hz_cl : (⟨z, hzC⟩ : C) ∈ closure A' := by
          rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
          exact hyA
        exact disjoint_left.1 hsep'.2 hzB' hz_cl
    · rintro y ⟨z, hzA', rfl⟩
      exact hA'U hzA'
  have hcard : 𝔠 ≤ #(univ : Set C) := satz_I_posDim hpos_sub
  rw [Cardinal.mk_univ] at hcard
  have hle : #C ≤ ℵ₀ := Cardinal.mk_le_aleph0
  exact not_le_of_gt Cardinal.aleph0_lt_continuum (hcard.trans hle)

/-- **§ 9, Satz II (for connected subsets)**: In a regular `T₁` space, every connected set with at
least two points is uncountable. -/
theorem uncountable_of_connected_regular [RegularSpace X] [T1Space X] {C : Set X}
    (hC : IsConnected C) {a b : X} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) : ¬ C.Countable :=
  uncountable_of_posDim_regular (hasPosDim_of_isConnected hC ha hb hab)

/-! ### Anhang III (§§ 26–28): Fréchet's Problem & Tietze–Urysohn Extension Theorem -/

/-- **§ 26 (p. 292)**: In a space where every pair of points is inseparable (such as Urysohn's
countable connected Hausdorff space `R` constructed in Chapter III), every continuous real-valued
function is constant. -/
theorem continuous_const_of_inseparable (hinsep : ∀ a b : X, Inseparable a b)
    {f : X → ℝ} (hf : Continuous f) (a b : X) : f a = f b := by
  by_contra hne
  have hε : 0 < |f b - f a| / 3 := by positivity
  let U := {x : X | |f x - f a| < |f b - f a| / 3}
  let V := {x : X | |f x - f b| < |f b - f a| / 3}
  have hUopen : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hVopen : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have haU : a ∈ U := by simpa [U] using hε
  have hbV : b ∈ V := by simpa [V] using hε
  obtain ⟨x, hxU, hxV⟩ := hinsep a b U V hUopen hVopen haU hbV
  have hfxa : |f x - f a| ≤ |f b - f a| / 3 :=
    closure_minimal (fun y (hy : |f y - f a| < _) => hy.le)
      (isClosed_le (by fun_prop) continuous_const) hxU
  have hfxb : |f x - f b| ≤ |f b - f a| / 3 :=
    closure_minimal (fun y (hy : |f y - f b| < _) => hy.le)
      (isClosed_le (by fun_prop) continuous_const) hxV
  have htri : |f b - f a| ≤ |f x - f a| + |f x - f b| := by
    have : f b - f a = (f x - f a) - (f x - f b) := by ring
    rw [this]
    exact abs_sub _ _
  linarith

/-- **§ 27 (p. 292, first observation)**: In any disconnected (nonempty) space, there exists a
non-constant continuous function `f : X → ℝ`. -/
theorem exists_nonconstant_continuous_of_not_connected [hX : Nonempty X]
    (hnc : ¬ ConnectedSpace X) :
    ∃ f : X → ℝ, Continuous f ∧ ∃ a b : X, f a ≠ f b := by
  have hnotpre : ¬ IsPreconnected (univ : Set X) := fun h =>
    hnc { isPreconnected_univ := h, toNonempty := hX }
  unfold IsPreconnected at hnotpre
  push Not at hnotpre
  obtain ⟨U, V, hU, hV, hUV, ⟨a, -, haU⟩, ⟨b, -, hbV⟩, hdisj⟩ := hnotpre
  have hUV_empty : U ∩ V = ∅ := by simpa only [univ_inter] using hdisj
  have hUV_eq : U = Vᶜ := by
    ext x
    constructor
    · intro hxU hxV
      have : x ∈ U ∩ V := ⟨hxU, hxV⟩
      rw [hUV_empty] at this
      exact this
    · intro hxV
      exact (hUV (mem_univ x)).resolve_right hxV
  have hU_clopen : IsClopen U := ⟨by rw [hUV_eq]; exact hV.isClosed_compl, hU⟩
  classical
  let f : X → ℝ := fun x => if x ∈ U then 0 else 1
  have hfc : Continuous f := by
    rw [continuous_def]
    intro s hs
    by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s
    · have : f ⁻¹' s = univ := by
        ext x; simp only [mem_preimage, mem_univ, iff_true, f]; split_ifs <;> assumption
      rw [this]; exact isOpen_univ
    · have : f ⁻¹' s = U := by
        ext x; simp only [mem_preimage, f]; split_ifs with hx <;> simp [h0, h1, hx]
      rw [this]; exact hU
    · have : f ⁻¹' s = Uᶜ := by
        ext x; simp only [mem_preimage, mem_compl_iff, f]; split_ifs with hx <;> simp [h0, h1, hx]
      rw [this]; exact hU_clopen.isClosed.isOpen_compl
    · have : f ⁻¹' s = ∅ := by
        ext x; simp only [mem_preimage, mem_empty_iff_false, iff_false, f]; split_ifs <;> assumption
      rw [this]; exact isOpen_empty
  refine ⟨f, hfc, a, b, ?_⟩
  have hbU : b ∉ U := by rw [hUV_eq]; exact notMem_compl_iff.2 hbV
  simp [f, haU, hbU]

/-- **§ 27 (p. 292–293, first theorem)**: In a space where every pair of distinct points `a ≠ b`
can be separated by a continuous function `f : X → ℝ` (`f a ≠ f b`), every set `C` connected
between two distinct points has cardinality at least `𝔠`.

Follows Urysohn's § 27 proof: assuming `f a < f b`, for every `t ∈ (f a, f b)` the level set
`C_t = {x ∈ C | f x = t}` is nonempty (otherwise `A_t = {x ∈ C | f x < t}` and
`B_t = {x ∈ C | f x > t}` form a separated splitting of `C`), giving `𝔠` pairwise disjoint
nonempty subsets of `C`. -/
theorem continuum_le_card_of_separatesPoints
    (hsep : ∀ a b : X, a ≠ b → ∃ f : X → ℝ, Continuous f ∧ f a ≠ f b)
    {C : Set X} {a b : X} (hab : a ≠ b) (hC : ConnectedBetween C a b) : 𝔠 ≤ #C := by
  obtain ⟨f, hfc, hfab⟩ := hsep a b hab
  -- Replace `f` with `-f` if necessary so that `f a < f b`.
  suffices hlt_case : ∀ g : X → ℝ, Continuous g → g a < g b → 𝔠 ≤ #C by
    rcases lt_or_gt_of_ne hfab with hlt | hgt
    · exact hlt_case f hfc hlt
    · exact hlt_case (-f) hfc.neg (neg_lt_neg hgt)
  intro g hgc hgab
  have hne : ∀ t : Ioo (g a) (g b), (C ∩ g ⁻¹' {t.1}).Nonempty := by
    intro ⟨t, ht1, ht2⟩
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    let A_t := {x ∈ C | g x < t}
    let B_t := {x ∈ C | t < g x}
    have hCAB : C = A_t ∪ B_t := by
      ext x
      constructor
      · intro hxC
        rcases lt_trichotomy (g x) t with hlt | heq | hgt
        · exact Or.inl ⟨hxC, hlt⟩
        · exfalso
          have : x ∈ C ∩ g ⁻¹' {t} := ⟨hxC, heq⟩
          rw [hempty] at this
          exact this
        · exact Or.inr ⟨hxC, hgt⟩
      · rintro (⟨hxC, _⟩ | ⟨hxC, _⟩) <;> exact hxC
    have hsep_t : IsSeparated A_t B_t :=
      isSeparated_of_disjoint_isOpen (isOpen_lt hgc continuous_const)
        (isOpen_lt continuous_const hgc) (fun _ h => h.2) (fun _ h => h.2)
        (disjoint_left.2 fun _ h1 h2 => not_lt_of_gt h2 h1)
    exact hC.2.2 A_t B_t hCAB hsep_t ⟨hC.1, ht1⟩ ⟨hC.2.1, ht2⟩
  let φ : Ioo (g a) (g b) → C := fun t => ⟨(hne t).choose, ((hne t).choose_spec).1⟩
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ heq
    have h1 : g (φ t₁) = t₁.1 := ((hne t₁).choose_spec).2
    have h2 : g (φ t₂) = t₂.1 := ((hne t₂).choose_spec).2
    exact Subtype.ext (by rw [← h1, ← h2, heq])
  have hcard : Cardinal.lift.{_} #(Ioo (g a) (g b)) ≤ #C :=
    Cardinal.mk_le_of_injective (f := fun t : ULift (Ioo (g a) (g b)) => φ t.down)
      (fun _ _ h => ULift.ext (hφ_inj h))
  rwa [Cardinal.mk_Ioo_real hgab, Cardinal.lift_continuum] at hcard

/-- **§ 28 (pp. 293–294), Tietze–Urysohn Extension Theorem**: Let `F` be a closed subset of a
normal space `X`, and let `φ : F → ℝ` be a continuous function bounded by `μ₀ ≥ 0`
(`∀ x : F, |φ x| ≤ μ₀`). Then there exists a continuous function `f : X → ℝ` extending `φ`
(`∀ x : F, f x = φ x`) and satisfying the same bound `|f x| ≤ μ₀` on all of `X`.

Proved via Mathlib's `BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding'`
(Yury Kudryashov). -/
theorem tietze_urysohn_extension [NormalSpace X] {F : Set X} (hF : IsClosed F)
    (φ : F → ℝ) (hφc : Continuous φ) {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) (hφb : ∀ x : F, |φ x| ≤ μ₀) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x : F, f x = φ x) ∧ ∀ x : X, |f x| ≤ μ₀ := by
  let φ_b : BoundedContinuousFunction F ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨φ, hφc⟩ (2 * μ₀) fun x y => by
      rw [Real.dist_eq]
      calc |φ x - φ y| ≤ |φ x| + |φ y| := abs_sub _ _
        _ ≤ μ₀ + μ₀ := add_le_add (hφb x) (hφb y)
        _ = 2 * μ₀ := by ring
  have hnorm_le : ‖φ_b‖ ≤ μ₀ :=
    (BoundedContinuousFunction.norm_le hμ₀).2 fun x => by
      simp only [Real.norm_eq_abs, φ_b, BoundedContinuousFunction.mkOfBound_coe,
        ContinuousMap.coe_mk]
      exact hφb x
  obtain ⟨g, hgnorm, hgext⟩ :=
    BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding'
      φ_b ⟨Subtype.val, continuous_subtype_val⟩ hF.isClosedEmbedding_subtypeVal
  refine ⟨g, g.continuous, ?_, ?_⟩
  · intro x
    have := congrFun (congrArg DFunLike.coe hgext) x
    simpa [φ_b] using this
  · intro x
    have hgx : |g x| ≤ ‖g‖ := by
      simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x
    exact hgx.trans (hgnorm.le.trans hnorm_le)

end SovietLean.Urysohn1925
