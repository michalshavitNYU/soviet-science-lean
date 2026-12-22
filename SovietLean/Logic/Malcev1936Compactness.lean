module

public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Skolem
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Mal'cev (1936), *Investigations in the realm of mathematical logic*

Entry: `entries/logic/1936-malcev-mathematische-logik/`.

Original: A. I. Mal'cev, "Untersuchungen aus dem Gebiete der mathematischen Logik",
*Matematicheskii Sbornik* (N.S.) 1(43) (1936), no. 3, 323–336.

English translation: B. F. Wells III (ed. & trans.), "Investigations in the realm of mathematical
logic", Chapter 1 of *The Metamathematics of Algebraic Systems: Collected Papers 1936–1967*,
Studies in Logic and the Foundations of Mathematics, Vol. 66, North-Holland, 1971.

**The paper.** In 1930 Gödel proved the completeness and compactness theorems for *countable*
first-order languages. Mal'cev (1936) removed the countability restriction altogether: he proved
the **compactness theorem for first-order theories of arbitrary (possibly uncountable)
cardinality**, deduced the **upward Löwenheim–Skolem theorem** ("generalized Skolem theorem",
§ 2) showing that any consistent theory with an infinite model (or arbitrarily large finite models)
admits models of every infinite cardinality `κ ≥ max |L| ℵ₀` — and hence no infinite first-order
structure is categorical — and inaugurated the **local method** in algebra and combinatorics, in
which a global structure on an arbitrary (uncountable) set is obtained from local structures on
finite subsets by encoding every element as a constant symbol in a first-order language of
cardinality `|V|`.

**Credits.** This formalization builds on Mathlib's `FirstOrder.Language` model theory library
(developed by Aaron Anderson, Jesse Michael Han, Floris van Doorn, and Mathlib contributors), in
particular its ultraproduct proof of compactness (`FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable`)
and Skolem hull / Löwenheim–Skolem infrastructure (`FirstOrder.Language.Theory.exists_model_card_eq`,
`FirstOrder.Language.exists_elementaryEmbedding_card_eq_of_ge`).

**Formal version.**

* **§ 1. Mal'cev's General Compactness Theorem (arbitrary cardinality):**
  - `malcev_compactness`: for any language `L : FirstOrder.Language.{u, v}` of arbitrary
    cardinality and any theory `T : L.Theory`, `T` is satisfiable iff every finite subset of `T`
    is satisfiable.
  - `malcev_consequence_compactness`: `T ⊨ᵇ φ` iff there exists a finite subset `T₀ ⊆ T` such that
    `T₀ ⊨ᵇ φ`.
* **§ 2. Arbitrarily large finite models and the Generalized Skolem Theorem (Upward
  Löwenheim–Skolem):**
  - `satisfiable_infinite_of_arbitrarily_large_finite`: proved directly from `malcev_compactness`
    by adjoining `ℕ`-many distinct constants `c_i ≠ c_j` to `L` (`L[[ℕ]]`); any theory having
    models of arbitrarily large finite cardinality has an infinite model.
  - `malcev_upward_lowenheim_skolem` and `malcev_upward_lowenheim_skolem_of_arbitrarily_large_finite`:
    any theory with an infinite model (or arbitrarily large finite models) has a model of every
    infinite cardinality `κ` with `max L.card ℵ₀ ≤ κ`.
  - `malcev_non_categorical_infinite`: no first-order theory with an infinite model is categorical
    (it admits two non-isomorphic infinite models of distinct cardinalities).
  - `exists_elementaryEmbedding_card_ge_via_compactness`: direct compactness + elementary diagram
    construction giving an elementary extension of cardinality at least `κ`.
  - `malcev_elementary_extension_card_eq` and `malcev_proper_elementary_extension`: every infinite
    `L`-structure `M` admits a proper elementary extension of any strictly larger cardinality
    `κ > #M` with `L.card ≤ κ`.
* **§ 3. Mal'cev's Local Method — local-to-global theorems via compactness:**
  - `local_graph_k_coloring` (De Bruijn–Erdős / Mal'cev local coloring theorem): for any (possibly
    uncountable) vertex type `V`, any relation `G : V → V → Prop`, and any finite `k : ℕ`, `G`
    admits a proper `k`-coloring iff every finite subset `S : Finset V` does — proved genuinely
    via `malcev_compactness` by encoding each vertex `v : V` as a constant symbol and each color
    `i : Fin k` as a unary predicate.
  - `local_strict_linear_order`: any relation `R : V → V → Prop` on an arbitrary (possibly
    uncountable) type `V` extends to a strict linear order iff its restriction to every finite
    subset `S : Finset V` does — proved genuinely via `malcev_compactness`.
  - `szpilrajn_extension` and `partialOrder_extends_to_linearOrder`: Szpilrajn's extension theorem
    (every partial order on an arbitrary set extends to a linear order), deduced as a corollary of
    `local_strict_linear_order`.
-/

@[expose] public section

namespace SovietLean.Malcev1936

open FirstOrder Language

universe u v w

/-! ### 1. Mal'cev's General Compactness Theorem (arbitrary cardinality) -/

/-- **Mal'cev's Compactness Theorem (1936)** for first-order languages of arbitrary (possibly
uncountable) cardinality: a theory `T` in any language `L : Language.{u, v}` is satisfiable if and
only if every finite subset `T₀ ⊆ T` is satisfiable. -/
theorem malcev_compactness {L : Language.{u, v}} {T : L.Theory} :
    T.IsSatisfiable ↔ ∀ T₀ ⊆ T, T₀.Finite → T₀.IsSatisfiable := by
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  constructor
  · intro h T₀ hsub hfin
    have hcoe : (hfin.toFinset : Set L.Sentence) = T₀ := hfin.coe_toFinset
    rw [← hcoe]
    exact h hfin.toFinset (hcoe.symm ▸ hsub)
  · intro h T₀ hsub
    exact h (T₀ : Set L.Sentence) hsub T₀.finite_toSet

/-- **Compactness of semantic consequence (Mal'cev 1936):** a sentence `φ` is a semantic
consequence of a theory `T` (of arbitrary cardinality) if and only if it is already a semantic
consequence of some finite subset `T₀ ⊆ T`. -/
theorem malcev_consequence_compactness {L : Language.{u, v}} {T : L.Theory} {φ : L.Sentence} :
    T ⊨ᵇ φ ↔ ∃ T₀ ⊆ T, T₀.Finite ∧ T₀ ⊨ᵇ φ := by
  rw [Theory.models_iff_not_satisfiable, malcev_compactness]
  constructor
  · intro h
    push Not at h
    rcases h with ⟨S, hSsub, hSfin, hSunsat⟩
    refine ⟨S ∩ T, Set.inter_subset_right, hSfin.inter_of_left T, ?_⟩
    rw [Theory.models_iff_not_satisfiable]
    intro hsat
    apply hSunsat
    apply hsat.mono
    intro ψ hψ
    rcases hSsub hψ with hψT | hψφ
    · exact Or.inl ⟨hψ, hψT⟩
    · exact Or.inr hψφ
  · rintro ⟨T₀, hT₀sub, hT₀fin, hT₀mod⟩ hsat
    rw [Theory.models_iff_not_satisfiable] at hT₀mod
    apply hT₀mod
    apply hsat (T₀ ∪ {∼φ})
    · exact Set.union_subset_union_left {∼φ} hT₀sub
    · exact hT₀fin.union (Set.finite_singleton _)

/-! ### 2. Distinct-constants theories and arbitrarily large finite models -/

/-- The sentence `c_a ≠ c_b` in the expanded language `L[[α]]`. -/
def distinctConstSentence (L : Language.{u, v}) {α : Type w} (a b : α) : L[[α]].Sentence :=
  ∼((L.con a).term.equal (L.con b).term)

/-- The theory asserting that all adjoined constants `{c_a | a : α}` are pairwise distinct. -/
def distinctConstsTheory (L : Language.{u, v}) (α : Type w) : L[[α]].Theory :=
  { φ | ∃ a b : α, a ≠ b ∧ φ = distinctConstSentence L a b }

lemma realize_distinctConstSentence {L : Language.{u, v}} {α : Type w}
    {M : Type*} [L[[α]].Structure M] (a b : α) :
    M ⊨ distinctConstSentence L a b ↔ (L.con a : M) ≠ (L.con b : M) := by
  simp [distinctConstSentence, Sentence.Realize, Formula.realize_not, Formula.realize_equal,
    Term.realize_constants]

lemma injective_con_of_models_distinctConstsTheory {L : Language.{u, v}} {α : Type w}
    {M : Type*} [L[[α]].Structure M] (h : M ⊨ distinctConstsTheory L α) :
    Function.Injective (fun a : α => (L.con a : M)) := by
  intro a b hab
  by_contra hne
  have hmem : distinctConstSentence L a b ∈ distinctConstsTheory L α := ⟨a, b, hne, rfl⟩
  have hreal : M ⊨ distinctConstSentence L a b :=
    Theory.realize_sentence_of_mem (distinctConstsTheory L α) hmem
  exact ((realize_distinctConstSentence a b).mp hreal) hab

/-- **Mal'cev's Arbitrarily Large Finite Models Criterion:** if a first-order theory `T` (in a
language `L` of arbitrary cardinality) has models of cardinality at least `n` for every `n : ℕ`,
then `T` has an infinite model.

Proved directly from `malcev_compactness` by adjoining `ℕ`-many distinct constants `c_i ≠ c_j` in
the expanded language `L[[ℕ]]`. -/
theorem satisfiable_infinite_of_arbitrarily_large_finite {L : Language.{u, v}} {T : L.Theory}
    (h : ∀ n : ℕ, ∃ (M : Type w) (_ : L.Structure M), M ⊨ T ∧ (n : Cardinal.{w}) ≤ Cardinal.mk M) :
    ∃ M : T.ModelType.{u, v, max u v}, Infinite M := by
  classical
  let T' : L[[ℕ]].Theory := (L.lhomWithConstants ℕ).onTheory T ∪ distinctConstsTheory L ℕ
  have hsat : T'.IsSatisfiable := by
    rw [malcev_compactness]
    intro S hSsub hSfin
    -- Collect a finite upper bound `N ≥ 1` exceeding every constant index appearing in `S`.
    let pairOf : L[[ℕ]].Sentence → Finset ℕ := fun φ =>
      if hφ : ∃ i j : ℕ, i ≠ j ∧ φ = distinctConstSentence L i j then
        let i := Classical.choose hφ
        let j := Classical.choose (Classical.choose_spec hφ)
        {i, j}
      else ∅
    let used : Finset ℕ := hSfin.toFinset.biUnion pairOf
    let N : ℕ := used.sup id + 1
    have hN_pos : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
    rcases h N with ⟨M, hStrM, hMT, hcard⟩
    let _ : L.Structure M := hStrM
    have hM_ne : Nonempty M := by
      have h1 : (1 : Cardinal.{w}) ≤ Cardinal.mk M :=
        le_trans (by exact_mod_cast hN_pos) hcard
      exact Cardinal.mk_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le zero_lt_one h1))
    -- Construct an injection `Fin N ↪ M` from `N ≤ #M`.
    have hle_fin : Cardinal.mk (ULift.{w} (Fin N)) ≤ Cardinal.mk M := by
      simpa [Cardinal.mk_uLift, Cardinal.mk_fintype] using hcard
    rcases (Cardinal.le_def _ _).mp hle_fin with ⟨e⟩
    let f : Fin N ↪ M :=
      ⟨fun i => e ⟨i⟩, fun i j hij => congrArg ULift.down (e.injective hij)⟩
    let c : ℕ → M := fun i => if hi : i < N then f ⟨i, hi⟩ else Classical.arbitrary M
    let _ : (constantsOn ℕ).Structure M := constantsOn.structure c
    let _ : L[[ℕ]].Structure M := L.withConstantsStructure ℕ
    have _ : (L.lhomWithConstants ℕ).IsExpansionOn M := L.withConstants_expansion ℕ
    have hMT' : M ⊨ (L.lhomWithConstants ℕ).onTheory T :=
      (LHom.onTheory_model (L.lhomWithConstants ℕ) T).mpr hMT
    have hMS : M ⊨ S := by
      refine ⟨fun φ hφ => ?_⟩
      rcases hSsub hφ with hφT | hφd
      · exact hMT'.realize_of_mem φ hφT
      · have hφ_ex : ∃ i j : ℕ, i ≠ j ∧ φ = distinctConstSentence L i j := hφd
        set i := Classical.choose hφ_ex
        set j := Classical.choose (Classical.choose_spec hφ_ex)
        have hij : i ≠ j ∧ φ = distinctConstSentence L i j :=
          Classical.choose_spec (Classical.choose_spec hφ_ex)
        have hmem_pair : pairOf φ = {i, j} := by simp only [pairOf, hφ_ex, ↓reduceDIte, i, j]
        have hφ_fin : φ ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr hφ
        have hi_used : i ∈ used := Finset.mem_biUnion.mpr ⟨φ, hφ_fin, by simp [hmem_pair]⟩
        have hj_used : j ∈ used := Finset.mem_biUnion.mpr ⟨φ, hφ_fin, by simp [hmem_pair]⟩
        have hi_lt : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi_used)
        have hj_lt : j < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj_used)
        rw [hij.2, realize_distinctConstSentence]
        change c i ≠ c j
        simp only [c, hi_lt, hj_lt, ↓reduceDIte]
        intro heq
        exact hij.1 (congrArg Fin.val (f.injective heq))
    exact Theory.Model.isSatisfiable M
  rcases hsat with ⟨M'⟩
  have hM'_dist : M' ⊨ distinctConstsTheory L ℕ :=
    Theory.Model.mono (show M' ⊨ T' from inferInstance) Set.subset_union_right
  have hinf : Infinite M' :=
    Infinite.of_injective _ (injective_con_of_models_distinctConstsTheory hM'_dist)
  let M : T.ModelType.{u, v, max u v} :=
    (M'.subtheoryModel Set.subset_union_left).reduct (L.lhomWithConstants ℕ)
  exact ⟨M, hinf⟩

/-! ### 3. Mal'cev's Generalized Skolem Theorem (Upward Löwenheim–Skolem, § 2) -/

/-- **Mal'cev's Generalized Skolem Theorem (Upward Löwenheim–Skolem, 1936, § 2):** if a first-order
theory `T` in a language `L` of arbitrary cardinality has an infinite model, then for every
infinite cardinal `κ` with `max L.card ℵ₀ ≤ κ`, `T` has a model of cardinality `κ`. -/
theorem malcev_upward_lowenheim_skolem {L : Language.{u, v}} {T : L.Theory}
    (h : ∃ M : T.ModelType.{u, v, max u v}, Infinite M)
    (κ : Cardinal.{max u v}) (hκ : max L.card Cardinal.aleph0 ≤ κ) :
    ∃ N : T.ModelType.{u, v, max u v}, Cardinal.mk N = κ := by
  have h_aleph : Cardinal.aleph0 ≤ κ := le_trans (le_max_right _ _) hκ
  have h_card : Cardinal.lift.{max u v, max u v} L.card ≤ Cardinal.lift.{max u v, max u v} κ := by
    simpa using le_trans (le_max_left _ _) hκ
  exact Theory.exists_model_card_eq h κ h_aleph h_card

/-- Combined Mal'cev theorem: any theory having models of arbitrarily large finite cardinality
admits a model of every infinite cardinality `κ ≥ max L.card ℵ₀`. -/
theorem malcev_upward_lowenheim_skolem_of_arbitrarily_large_finite {L : Language.{u, v}}
    {T : L.Theory}
    (h : ∀ n : ℕ, ∃ (M : Type w) (_ : L.Structure M), M ⊨ T ∧ (n : Cardinal.{w}) ≤ Cardinal.mk M)
    (κ : Cardinal.{max u v}) (hκ : max L.card Cardinal.aleph0 ≤ κ) :
    ∃ N : T.ModelType.{u, v, max u v}, Cardinal.mk N = κ :=
  malcev_upward_lowenheim_skolem (satisfiable_infinite_of_arbitrarily_large_finite h) κ hκ

/-- **Non-categoricity of infinite first-order theories (Mal'cev 1936, § 2):** no first-order
theory with an infinite model is categorical — it always admits two non-isomorphic infinite models
of distinct cardinalities. -/
theorem malcev_non_categorical_infinite {L : Language.{u, v}} {T : L.Theory}
    (h : ∃ M : T.ModelType.{u, v, max u v}, Infinite M) :
    ∃ M₁ M₂ : T.ModelType.{u, v, max u v},
      Infinite M₁ ∧ Infinite M₂ ∧ Cardinal.mk M₁ ≠ Cardinal.mk M₂ ∧ IsEmpty (M₁ ≃[L] M₂) := by
  let κ₁ : Cardinal.{max u v} := max L.card Cardinal.aleph0
  let κ₂ : Cardinal.{max u v} := Order.succ κ₁
  have hlt : κ₁ < κ₂ := Order.lt_succ κ₁
  rcases malcev_upward_lowenheim_skolem h κ₁ le_rfl with ⟨M₁, hM₁⟩
  rcases malcev_upward_lowenheim_skolem h κ₂ hlt.le with ⟨M₂, hM₂⟩
  have hinf₁ : Infinite M₁ :=
    Cardinal.aleph0_le_mk_iff.mp (hM₁.symm ▸ le_max_right L.card Cardinal.aleph0)
  have hinf₂ : Infinite M₂ :=
    Cardinal.aleph0_le_mk_iff.mp (hM₂.symm ▸ le_trans (le_max_right _ _) hlt.le)
  have hne : Cardinal.mk M₁ ≠ Cardinal.mk M₂ := by
    rw [hM₁, hM₂]
    exact ne_of_lt hlt
  refine ⟨M₁, M₂, hinf₁, hinf₂, hne, ⟨fun e => hne (Cardinal.mk_congr e.toEquiv)⟩⟩

/-- Direct compactness + elementary diagram construction: every infinite `L`-structure `M` admits
an elementary extension of cardinality at least `#α` for any type `α`. -/
theorem exists_elementaryEmbedding_card_ge_via_compactness (L : Language.{u, v})
    (M : Type w) [L.Structure M] [Infinite M] (α : Type w) :
    ∃ (N : Type (max u v w)) (_ : L.Structure N),
      Nonempty (M ↪ₑ[L] N) ∧
        Cardinal.lift.{max u v, w} (Cardinal.mk α) ≤ Cardinal.mk N := by
  classical
  let L₁ := L[[M]]
  let L₂ := L₁[[α]]
  let T : L₂.Theory := (L₁.lhomWithConstants α).onTheory (L.elementaryDiagram M) ∪
    distinctConstsTheory L₁ α
  have hsat : T.IsSatisfiable := by
    rw [malcev_compactness]
    intro S hSsub hSfin
    -- Collect the finite set of constants from `α` occurring in inequality axioms in `S`.
    let pairOf : L₂.Sentence → Finset α := fun φ =>
      if hφ : ∃ a b : α, a ≠ b ∧ φ = distinctConstSentence L₁ a b then
        let a := Classical.choose hφ
        let b := Classical.choose (Classical.choose_spec hφ)
        {a, b}
      else ∅
    let used : Finset α := hSfin.toFinset.biUnion pairOf
    -- Since `M` is infinite, embed the finite set `used` injectively into `M`.
    have hcard_le : Cardinal.mk used ≤ Cardinal.mk M :=
      le_trans (Cardinal.lt_aleph0_of_finite used).le (Cardinal.aleph0_le_mk M)
    rcases (Cardinal.le_def _ _).mp hcard_le with ⟨e⟩
    let c : α → M := fun a => if ha : a ∈ used then e ⟨a, ha⟩ else Classical.arbitrary M
    let _ : (constantsOn α).Structure M := constantsOn.structure c
    let _ : L₂.Structure M := L₁.withConstantsStructure α
    have _ : (L₁.lhomWithConstants α).IsExpansionOn M := L₁.withConstants_expansion α
    have hM_diag : M ⊨ (L₁.lhomWithConstants α).onTheory (L.elementaryDiagram M) :=
      (LHom.onTheory_model (L₁.lhomWithConstants α) (L.elementaryDiagram M)).mpr inferInstance
    have hMS : M ⊨ S := by
      refine ⟨fun φ hφ => ?_⟩
      rcases hSsub hφ with hφD | hφd
      · exact hM_diag.realize_of_mem φ hφD
      · have hφ_ex : ∃ a b : α, a ≠ b ∧ φ = distinctConstSentence L₁ a b := hφd
        set a := Classical.choose hφ_ex
        set b := Classical.choose (Classical.choose_spec hφ_ex)
        have hab : a ≠ b ∧ φ = distinctConstSentence L₁ a b :=
          Classical.choose_spec (Classical.choose_spec hφ_ex)
        have hmem_pair : pairOf φ = {a, b} := by simp only [pairOf, hφ_ex, ↓reduceDIte, a, b]
        have hφ_fin : φ ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr hφ
        have ha_used : a ∈ used := Finset.mem_biUnion.mpr ⟨φ, hφ_fin, by simp [hmem_pair]⟩
        have hb_used : b ∈ used := Finset.mem_biUnion.mpr ⟨φ, hφ_fin, by simp [hmem_pair]⟩
        rw [hab.2, realize_distinctConstSentence]
        change c a ≠ c b
        simp only [c, ha_used, hb_used, ↓reduceDIte]
        intro heq
        exact hab.1 (congrArg Subtype.val (e.injective heq))
    exact Theory.Model.isSatisfiable M
  rcases hsat with ⟨N'⟩
  -- `N'` has universe `max (max (max u w) w) v = max u v w`.
  let N : Type (max u v w) := ULift.{max u v w} N'
  let eN : N' ≃ N := Equiv.ulift.symm
  let _ : L₂.Structure N := eN.inducedStructure
  have hN_L₂ : N ⊨ T := by
    let iso : N' ≃[L₂] N := eN.inducedStructureEquiv
    exact ⟨fun φ hφ =>
      (iso.toElementaryEmbedding.map_sentence φ).mp (Theory.realize_sentence_of_mem T hφ)⟩
  let _ : L₁.Structure N := (L₁.lhomWithConstants α).reduct N
  have _ : (L₁.lhomWithConstants α).IsExpansionOn N :=
    LHom.isExpansionOn_reduct (L₁.lhomWithConstants α) N
  let _ : L.Structure N := (L.lhomWithConstants M).reduct N
  have _ : (L.lhomWithConstants M).IsExpansionOn N :=
    LHom.isExpansionOn_reduct (L.lhomWithConstants M) N
  have hN_diag : N ⊨ L.elementaryDiagram M := by
    have h1 : N ⊨ (L₁.lhomWithConstants α).onTheory (L.elementaryDiagram M) :=
      Theory.Model.mono hN_L₂ Set.subset_union_left
    exact (LHom.onTheory_model (L₁.lhomWithConstants α) (L.elementaryDiagram M)).mp h1
  have hN_dist : N ⊨ distinctConstsTheory L₁ α :=
    Theory.Model.mono hN_L₂ Set.subset_union_right
  let emb : M ↪ₑ[L] N := ElementaryEmbedding.ofModelsElementaryDiagram L M N
  have hinj : Function.Injective (fun a : α => (L₁.con a : N)) :=
    injective_con_of_models_distinctConstsTheory hN_dist
  have hcard : Cardinal.lift.{max u v, w} (Cardinal.mk α) ≤ Cardinal.mk N := by
    have h1 : Cardinal.mk (ULift.{max u v} α) ≤ Cardinal.mk N :=
      Cardinal.mk_le_of_injective (f := fun a : ULift.{max u v} α => (L₁.con a.down : N))
        (fun _ _ h => ULift.ext (hinj h))
    simpa [Cardinal.mk_uLift] using h1
  exact ⟨N, inferInstance, ⟨emb⟩, hcard⟩

/-- **Upward Löwenheim–Skolem for elementary extensions:** every infinite `L`-structure `M` admits
a proper elementary extension of any cardinality `κ` with `L.card ≤ κ` and `#M < κ`. -/
theorem malcev_elementary_extension_card_eq (L : Language.{u, v})
    (M : Type w) [L.Structure M] [Infinite M]
    (κ : Cardinal.{max u v w})
    (hL : Cardinal.lift.{w, max u v} L.card ≤ κ)
    (hM : Cardinal.lift.{max u v, w} (Cardinal.mk M) < κ) :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (f : M ↪ₑ[L] N),
      Cardinal.mk N = κ ∧ ¬ Function.Surjective f := by
  have hL' : Cardinal.lift.{max u v w, max u v} L.card ≤
      Cardinal.lift.{max u v, max u v w} κ := by
    rw [Cardinal.lift_umax.{max u v, w}, Cardinal.lift_id'.{max u v, max u v w}]
    exact hL
  have hM' : Cardinal.lift.{max u v w, w} (Cardinal.mk M) ≤
      Cardinal.lift.{w, max u v w} κ := by
    rw [Cardinal.lift_umax.{w, max u v}, Cardinal.lift_id'.{w, max u v w}]
    exact hM.le
  rcases exists_elementaryEmbedding_card_eq_of_ge L M κ hL' hM' with ⟨N, ⟨f⟩, hcard⟩
  refine ⟨N, inferInstance, f, hcard, ?_⟩
  intro hsurj
  have hle : Cardinal.mk N ≤ Cardinal.lift.{max u v, w} (Cardinal.mk M) := by
    have h1 : Cardinal.mk N ≤ Cardinal.mk (ULift.{max u v} M) :=
      Cardinal.mk_le_of_surjective (f := fun x : ULift.{max u v} M => f x.down)
        (fun y => let ⟨x, hx⟩ := hsurj y; ⟨⟨x⟩, hx⟩)
    simpa [Cardinal.mk_uLift] using h1
  exact not_lt_of_ge (hcard ▸ hle) hM

/-- **Proper Elementary Extension Theorem:** every infinite `L`-structure `M` admits a proper
elementary extension `N` of strictly larger cardinality (`#M < #N`). -/
theorem malcev_proper_elementary_extension (L : Language.{u, v})
    (M : Type w) [L.Structure M] [Infinite M] :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (f : M ↪ₑ[L] N),
      Cardinal.lift.{max u v, w} (Cardinal.mk M) < Cardinal.mk N ∧ ¬ Function.Surjective f := by
  let κ : Cardinal.{max u v w} :=
    Order.succ (max (Cardinal.lift.{w, max u v} L.card) (Cardinal.lift.{max u v, w} (Cardinal.mk M)))
  have hL : Cardinal.lift.{w, max u v} L.card ≤ κ :=
    le_trans (le_max_left _ _) (Order.le_succ _)
  have hM : Cardinal.lift.{max u v, w} (Cardinal.mk M) < κ :=
    lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _)
  rcases malcev_elementary_extension_card_eq L M κ hL hM with ⟨N, hStrN, f, hcard, hnsurj⟩
  exact ⟨N, hStrN, f, hcard ▸ hM, hnsurj⟩

/-! ### 4. Mal'cev's Local Method — Local-to-Global Applications via Compactness -/

/-! #### 4.1 De Bruijn–Erdős / Mal'cev Local Graph `k`-Coloring Theorem -/

/-- A function `c : V → Fin k` is a proper `k`-coloring of a binary adjacency relation `G` if
adjacent vertices receive distinct colors. -/
def IsProperColoring {V : Type u} (G : V → V → Prop) (k : ℕ) (c : V → Fin k) : Prop :=
  ∀ u v, G u v → c u ≠ c v

/-- First-order language for `k`-coloring an arbitrary (possibly uncountable) vertex set `V`:
constants `V` (one per vertex) and `k` unary predicates `Fin k` (one per color). -/
def colorLang (V : Type u) (k : ℕ) : Language.{u, 0} where
  Functions
    | 0 => V
    | _ + 1 => PEmpty
  Relations
    | 1 => Fin k
    | _ => PEmpty

/-- The constant term denoting vertex `v : V` in `colorLang V k`. -/
def colorConst (V : Type u) (k : ℕ) (v : V) : (colorLang V k).Term Empty :=
  Constants.term (L := colorLang V k) v

/-- The atomic sentence `P_i(c_v)` asserting that vertex `v` has color `i`. -/
def colorAtom (V : Type u) (k : ℕ) (v : V) (i : Fin k) : (colorLang V k).Sentence :=
  Relations.formula (L := colorLang V k) (n := 1) i (fun _ => colorConst V k v)

/-- The first-order coloring theory of `(V, G)` with `k` colors:
1. every vertex `v : V` has at least one color `i : Fin k`;
2. for every edge `G u v` and color `i : Fin k`, `u` and `v` do not both have color `i`. -/
def coloringTheory {V : Type u} (G : V → V → Prop) (k : ℕ) : (colorLang V k).Theory :=
  { φ | (∃ v : V, φ = Formula.iSup (fun i : Fin k => colorAtom V k v i)) ∨
        (∃ u v : V, G u v ∧ ∃ i : Fin k, φ = ∼(colorAtom V k u i ⊓ colorAtom V k v i)) }

/-- **De Bruijn–Erdős / Mal'cev Local Graph `k`-Coloring Theorem:** for any (possibly uncountable)
vertex set `V`, any relation `G : V → V → Prop`, and any finite `k : ℕ`, `G` admits a proper
`k`-coloring if and only if every finite subset `S : Finset V` admits a proper `k`-coloring.

Proved directly via Mal'cev's compactness theorem (`malcev_compactness`) in the language
`colorLang V k` of cardinality `#V + k`. -/
theorem local_graph_k_coloring {V : Type u} (G : V → V → Prop) (k : ℕ) :
    (∃ c : V → Fin k, IsProperColoring G k c) ↔
      ∀ S : Finset V, ∃ c : S → Fin k, ∀ u v : S, G u.1 v.1 → c u ≠ c v := by
  classical
  constructor
  · rintro ⟨c, hc⟩ S
    exact ⟨fun v => c v.1, fun u v huv => hc u.1 v.1 huv⟩
  · intro hfin
    have hsat : (coloringTheory G k).IsSatisfiable := by
      rw [malcev_compactness]
      intro T₀ hT₀sub hT₀fin
      -- Collect all vertices mentioned by axioms in the finite subtheory `T₀`.
      let vertsOf : (colorLang V k).Sentence → Finset V := fun φ =>
        if h1 : ∃ v : V, φ = Formula.iSup (fun i : Fin k => colorAtom V k v i) then
          {Classical.choose h1}
        else if h2 : ∃ u v : V, G u v ∧
            ∃ i : Fin k, φ = ∼(colorAtom V k u i ⊓ colorAtom V k v i) then
          let u := Classical.choose h2
          let v := Classical.choose (Classical.choose_spec h2)
          {u, v}
        else ∅
      let S : Finset V := hT₀fin.toFinset.biUnion vertsOf
      rcases hfin S with ⟨cS, hcS⟩
      -- Interpret `colorLang V k` on the always-nonempty carrier `Option V`.
      let _ : (colorLang V k).Structure (Option V) :=
        { funMap := fun {n} f _ =>
            match n, f with
            | 0, v => some v
            | _ + 1, f => PEmpty.elim f
          RelMap := fun {n} r x =>
            match n, r with
            | 1, i => ∃ (v : V) (hv : v ∈ S), x 0 = some v ∧ cS ⟨v, hv⟩ = i
            | 0, r => PEmpty.elim r
            | _ + 2, r => PEmpty.elim r }
      have hrealAtom : ∀ (v : V) (i : Fin k),
          Option V ⊨ colorAtom V k v i ↔ ∃ hv : v ∈ S, cS ⟨v, hv⟩ = i := by
        intro v i
        change (∃ (w : V) (hw : w ∈ S), some v = some w ∧ cS ⟨w, hw⟩ = i) ↔ _
        constructor
        · rintro ⟨w, hw, heq, hci⟩
          cases Option.some.inj heq
          exact ⟨hw, hci⟩
        · rintro ⟨hv, hci⟩
          exact ⟨v, hv, rfl, hci⟩
      have hMT₀ : Option V ⊨ T₀ := by
        refine ⟨fun φ hφ => ?_⟩
        have hφ_fin : φ ∈ hT₀fin.toFinset := hT₀fin.mem_toFinset.mpr hφ
        by_cases h1 : ∃ v : V, φ = Formula.iSup (fun i : Fin k => colorAtom V k v i)
        · set v := Classical.choose h1
          have hφ_eq : φ = Formula.iSup (fun i : Fin k => colorAtom V k v i) :=
            Classical.choose_spec h1
          have hv_pair : vertsOf φ = {v} := by simp only [vertsOf, h1, ↓reduceDIte, v]
          have hvS : v ∈ S := Finset.mem_biUnion.mpr ⟨φ, hφ_fin, by simp [hv_pair]⟩
          rw [hφ_eq, Sentence.Realize, Formula.realize_iSup]
          exact ⟨cS ⟨v, hvS⟩, (hrealAtom v (cS ⟨v, hvS⟩)).mpr ⟨hvS, rfl⟩⟩
        · have h2 : ∃ u v : V, G u v ∧
              ∃ i : Fin k, φ = ∼(colorAtom V k u i ⊓ colorAtom V k v i) := by
            rcases hT₀sub hφ with h1' | h2'
            · exact absurd h1' h1
            · exact h2'
          set u := Classical.choose h2
          set v := Classical.choose (Classical.choose_spec h2)
          have huv_spec := Classical.choose_spec (Classical.choose_spec h2)
          rcases huv_spec with ⟨hGuv, i, hφ_eq⟩
          have huv_pair : vertsOf φ = {u, v} := by
            simp only [vertsOf, h1, h2, ↓reduceDIte, u, v]
          have huS : u ∈ S := Finset.mem_biUnion.mpr ⟨φ, hφ_fin, by simp [huv_pair]⟩
          have hvS : v ∈ S := Finset.mem_biUnion.mpr ⟨φ, hφ_fin, by simp [huv_pair]⟩
          rw [hφ_eq, Sentence.realize_not, Sentence.realize_inf]
          rintro ⟨hu_col, hv_col⟩
          rcases (hrealAtom u i).mp hu_col with ⟨_, hcu⟩
          rcases (hrealAtom v i).mp hv_col with ⟨_, hcv⟩
          exact hcS ⟨u, huS⟩ ⟨v, hvS⟩ hGuv (hcu.trans hcv.symm)
      exact Theory.Model.isSatisfiable (Option V)
    rcases hsat with ⟨M⟩
    have hcov : ∀ v : V, ∃ i : Fin k, M ⊨ colorAtom V k v i := by
      intro v
      have hmem : Formula.iSup (fun i : Fin k => colorAtom V k v i) ∈ coloringTheory G k :=
        Or.inl ⟨v, rfl⟩
      have hreal : M ⊨ Formula.iSup (fun i : Fin k => colorAtom V k v i) :=
        Theory.realize_sentence_of_mem (coloringTheory G k) hmem
      exact (Formula.realize_iSup).mp hreal
    refine ⟨fun v => Classical.choose (hcov v), fun u v hGuv heq => ?_⟩
    set i := Classical.choose (hcov u)
    have hu : M ⊨ colorAtom V k u i := Classical.choose_spec (hcov u)
    have hv : M ⊨ colorAtom V k v i := by
      simpa [i, heq] using Classical.choose_spec (hcov v)
    have hmem : ∼(colorAtom V k u i ⊓ colorAtom V k v i) ∈ coloringTheory G k :=
      Or.inr ⟨u, v, hGuv, i, rfl⟩
    have hnot : M ⊨ ∼(colorAtom V k u i ⊓ colorAtom V k v i) :=
      Theory.realize_sentence_of_mem (coloringTheory G k) hmem
    rw [Sentence.realize_not, Sentence.realize_inf] at hnot
    exact hnot ⟨hu, hv⟩

/-! #### 4.2 Mal'cev's Local Linear Order Theorem and Szpilrajn's Extension Theorem -/

/-- A binary relation `lt` on `V` is a strict linear order if it is irreflexive, transitive, and
trichotomous (any two distinct elements are comparable). -/
def IsStrictLinearOrder {V : Type u} (lt : V → V → Prop) : Prop :=
  (∀ x, ¬ lt x x) ∧ (∀ x y z, lt x y → lt y z → lt x z) ∧ (∀ x y, x ≠ y → lt x y ∨ lt y x)

/-- First-order language for ordering an arbitrary (possibly uncountable) set `V`:
constants `V` (one per element) and a single binary relation symbol `LT`. -/
def orderLang (V : Type u) : Language.{u, 0} where
  Functions
    | 0 => V
    | _ + 1 => PEmpty
  Relations
    | 2 => Unit
    | _ => PEmpty

/-- The constant term denoting element `v : V` in `orderLang V`. -/
def orderConst (V : Type u) (v : V) : (orderLang V).Term Empty :=
  Constants.term (L := orderLang V) v

/-- The atomic sentence `LT(c_u, c_v)` asserting `u < v`. -/
def orderAtom (V : Type u) (u v : V) : (orderLang V).Sentence :=
  Relations.formula (L := orderLang V) (n := 2) () ![orderConst V u, orderConst V v]

/-- The first-order theory encoding a strict linear order on `V` extending a binary relation `R`:
extension of `R`, irreflexivity, transitivity, and trichotomy on the constant symbols `c_v`. -/
def orderTheory {V : Type u} (R : V → V → Prop) : (orderLang V).Theory :=
  { φ | (∃ u v : V, R u v ∧ φ = orderAtom V u v) ∨
        (∃ u : V, φ = ∼(orderAtom V u u)) ∨
        (∃ u v w : V, φ = (orderAtom V u v ⊓ orderAtom V v w) ⟹ orderAtom V u w) ∨
        (∃ u v : V, u ≠ v ∧ φ = orderAtom V u v ⊔ orderAtom V v u) }

/-- **Mal'cev's Local Linear Order Theorem:** a binary relation `R` on an arbitrary (possibly
uncountable) type `V` extends to a strict linear order on `V` if and only if its restriction to
every finite subset `S : Finset V` extends to a strict linear order on `S`.

Proved directly via Mal'cev's compactness theorem (`malcev_compactness`) in the language
`orderLang V` of cardinality `#V + 1`. -/
theorem local_strict_linear_order {V : Type u} (R : V → V → Prop) :
    (∃ lt : V → V → Prop, (∀ x y, R x y → lt x y) ∧ IsStrictLinearOrder lt) ↔
      ∀ S : Finset V,
        ∃ lt : S → S → Prop, (∀ x y : S, R x.1 y.1 → lt x y) ∧ IsStrictLinearOrder lt := by
  classical
  constructor
  · rintro ⟨lt, hext, hirr, htrans, htri⟩ S
    refine ⟨fun x y => lt x.1 y.1, fun x y h => hext x.1 y.1 h,
      fun x => hirr x.1, fun x y z => htrans x.1 y.1 z.1,
      fun x y hne => htri x.1 y.1 (fun h => hne (Subtype.ext h))⟩
  · intro hfin
    have hsat : (orderTheory R).IsSatisfiable := by
      rw [malcev_compactness]
      intro T₀ hT₀sub hT₀fin
      -- Collect all elements of `V` mentioned by axioms in `T₀`.
      let vertsOf : (orderLang V).Sentence → Finset V := fun φ =>
        if h1 : ∃ u v : V, R u v ∧ φ = orderAtom V u v then
          let u := Classical.choose h1
          let v := Classical.choose (Classical.choose_spec h1)
          {u, v}
        else if h2 : ∃ u : V, φ = ∼(orderAtom V u u) then
          {Classical.choose h2}
        else if h3 : ∃ u v w : V,
            φ = (orderAtom V u v ⊓ orderAtom V v w) ⟹ orderAtom V u w then
          let u := Classical.choose h3
          let v := Classical.choose (Classical.choose_spec h3)
          let w := Classical.choose (Classical.choose_spec (Classical.choose_spec h3))
          {u, v, w}
        else if h4 : ∃ u v : V, u ≠ v ∧ φ = orderAtom V u v ⊔ orderAtom V v u then
          let u := Classical.choose h4
          let v := Classical.choose (Classical.choose_spec h4)
          {u, v}
        else ∅
      let S : Finset V := hT₀fin.toFinset.biUnion vertsOf
      rcases hfin S with ⟨ltS, hextS, hirrS, htransS, htriS⟩
      -- Interpret `orderLang V` on the always-nonempty carrier `Option V`.
      let _ : (orderLang V).Structure (Option V) :=
        { funMap := fun {n} f _ =>
            match n, f with
            | 0, v => some v
            | _ + 1, f => PEmpty.elim f
          RelMap := fun {n} r x =>
            match n, r with
            | 2, () =>
                ∃ (u v : V) (hu : u ∈ S) (hv : v ∈ S),
                  x 0 = some u ∧ x 1 = some v ∧ ltS ⟨u, hu⟩ ⟨v, hv⟩
            | 0, r => PEmpty.elim r
            | 1, r => PEmpty.elim r
            | _ + 3, r => PEmpty.elim r }
      have hrealAtom : ∀ (u v : V),
          Option V ⊨ orderAtom V u v ↔
            ∃ (hu : u ∈ S) (hv : v ∈ S), ltS ⟨u, hu⟩ ⟨v, hv⟩ := by
        intro u v
        change (∃ (u' v' : V) (hu' : u' ∈ S) (hv' : v' ∈ S),
          some u = some u' ∧ some v = some v' ∧ ltS ⟨u', hu'⟩ ⟨v', hv'⟩) ↔ _
        constructor
        · rintro ⟨u', v', hu', hv', hequ, heqv, hlt⟩
          cases Option.some.inj hequ
          cases Option.some.inj heqv
          exact ⟨hu', hv', hlt⟩
        · rintro ⟨hu, hv, hlt⟩
          exact ⟨u, v, hu, hv, rfl, rfl, hlt⟩
      have hMT₀ : Option V ⊨ T₀ := by
        refine ⟨fun φ hφ => ?_⟩
        have hφ_fin : φ ∈ hT₀fin.toFinset := hT₀fin.mem_toFinset.mpr hφ
        by_cases h1 : ∃ u v : V, R u v ∧ φ = orderAtom V u v
        · set u := Classical.choose h1
          set v := Classical.choose (Classical.choose_spec h1)
          have huv := Classical.choose_spec (Classical.choose_spec h1)
          have hpair : vertsOf φ = {u, v} := by simp only [vertsOf, h1, ↓reduceDIte, u, v]
          have huS : u ∈ S := Finset.mem_biUnion.mpr ⟨φ, hφ_fin, by simp [hpair]⟩
          have hvS : v ∈ S := Finset.mem_biUnion.mpr ⟨φ, hφ_fin, by simp [hpair]⟩
          rw [huv.2, hrealAtom]
          exact ⟨huS, hvS, hextS ⟨u, huS⟩ ⟨v, hvS⟩ huv.1⟩
        · by_cases h2 : ∃ u : V, φ = ∼(orderAtom V u u)
          · set u := Classical.choose h2
            have hu_eq : φ = ∼(orderAtom V u u) := Classical.choose_spec h2
            rw [hu_eq, Sentence.realize_not, hrealAtom]
            rintro ⟨huS, _, hlt⟩
            exact hirrS ⟨u, huS⟩ hlt
          · by_cases h3 : ∃ u v w : V,
                φ = (orderAtom V u v ⊓ orderAtom V v w) ⟹ orderAtom V u w
            · set u := Classical.choose h3
              set v := Classical.choose (Classical.choose_spec h3)
              set w := Classical.choose (Classical.choose_spec (Classical.choose_spec h3))
              have hφ_eq : φ = (orderAtom V u v ⊓ orderAtom V v w) ⟹ orderAtom V u w :=
                Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h3))
              rw [hφ_eq, Sentence.realize_imp, Sentence.realize_inf,
                hrealAtom, hrealAtom, hrealAtom]
              rintro ⟨⟨huS, hvS, huv⟩, ⟨_, hwS, hvw⟩⟩
              exact ⟨huS, hwS, htransS ⟨u, huS⟩ ⟨v, hvS⟩ ⟨w, hwS⟩ huv hvw⟩
            · have h4 : ∃ u v : V, u ≠ v ∧ φ = orderAtom V u v ⊔ orderAtom V v u := by
                rcases hT₀sub hφ with h1' | h2' | h3' | h4'
                · exact absurd h1' h1
                · exact absurd h2' h2
                · exact absurd h3' h3
                · exact h4'
              set u := Classical.choose h4
              set v := Classical.choose (Classical.choose_spec h4)
              have huv := Classical.choose_spec (Classical.choose_spec h4)
              have hpair : vertsOf φ = {u, v} := by
                simp only [vertsOf, h1, h2, h3, h4, ↓reduceDIte, u, v]
              have huS : u ∈ S := Finset.mem_biUnion.mpr ⟨φ, hφ_fin, by simp [hpair]⟩
              have hvS : v ∈ S := Finset.mem_biUnion.mpr ⟨φ, hφ_fin, by simp [hpair]⟩
              rw [huv.2, Sentence.realize_sup, hrealAtom, hrealAtom]
              have hneS : (⟨u, huS⟩ : S) ≠ ⟨v, hvS⟩ := fun h => huv.1 (congrArg Subtype.val h)
              rcases htriS ⟨u, huS⟩ ⟨v, hvS⟩ hneS with hlt | hgt
              · exact Or.inl ⟨huS, hvS, hlt⟩
              · exact Or.inr ⟨hvS, huS, hgt⟩
      exact Theory.Model.isSatisfiable (Option V)
    rcases hsat with ⟨M⟩
    let lt : V → V → Prop := fun u v => M ⊨ orderAtom V u v
    refine ⟨lt, ?_, ?_, ?_, ?_⟩
    · intro u v huv
      exact Theory.realize_sentence_of_mem (orderTheory R) (Or.inl ⟨u, v, huv, rfl⟩)
    · intro u
      have h := Theory.realize_sentence_of_mem (orderTheory R) (M := M)
        (Or.inr (Or.inl ⟨u, rfl⟩))
      exact (Sentence.realize_not M).mp h
    · intro u v w huv hvw
      have h := Theory.realize_sentence_of_mem (orderTheory R) (M := M)
        (Or.inr (Or.inr (Or.inl ⟨u, v, w, rfl⟩)))
      rw [Sentence.realize_imp, Sentence.realize_inf] at h
      exact h ⟨huv, hvw⟩
    · intro u v hne
      have h := Theory.realize_sentence_of_mem (orderTheory R) (M := M)
        (Or.inr (Or.inr (Or.inr ⟨u, v, hne, rfl⟩)))
      exact (Sentence.realize_sup M).mp h

/-- Every nonempty finite strict partial order has a minimal element. -/
private lemma exists_minimal_finset {V : Type u} [DecidableEq V] (R : V → V → Prop)
    (hirr : ∀ x, ¬ R x x) (htrans : ∀ x y z, R x y → R y z → R x z) :
    ∀ S : Finset V, S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, ¬ R x m := by
  intro S
  induction S using Finset.induction_on with
  | empty => rintro ⟨x, hx⟩; exact absurd hx (Finset.notMem_empty x)
  | @insert a S ha ih =>
    intro _
    by_cases hS : S.Nonempty
    · rcases ih hS with ⟨m, hmS, hmin⟩
      by_cases hRa : R a m
      · refine ⟨a, Finset.mem_insert_self a S, fun x hx hxa => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hirr x hxa
        · exact hmin x hxS (htrans x a m hxa hRa)
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun x hx hxm => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hRa hxm
        · exact hmin x hxS hxm
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      refine ⟨a, Finset.mem_singleton_self a, fun x hx => ?_⟩
      rw [Finset.mem_singleton.mp hx]
      exact hirr _

/-- Every finite strict partial order extends to a strict linear order (proved by induction on
cardinality). -/
private lemma finite_strict_partial_order_extends {V : Type u} [DecidableEq V] (R : V → V → Prop)
    (hirr : ∀ x, ¬ R x x) (htrans : ∀ x y z, R x y → R y z → R x z) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      ∃ lt : S → S → Prop, (∀ x y : S, R x.1 y.1 → lt x y) ∧ IsStrictLinearOrder lt := by
  intro n
  induction n with
  | zero =>
    intro S hcard
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    exact ⟨fun x _ => False.elim (Finset.notMem_empty x.1 x.2),
      fun x => False.elim (Finset.notMem_empty x.1 x.2),
      fun x => False.elim (Finset.notMem_empty x.1 x.2),
      fun x => False.elim (Finset.notMem_empty x.1 x.2),
      fun x => False.elim (Finset.notMem_empty x.1 x.2)⟩
  | succ n ih =>
    intro S hcard
    have hne : S.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos n)
    rcases exists_minimal_finset R hirr htrans S hne with ⟨m, hmS, hmin⟩
    let S' : Finset V := S.erase m
    have hcard' : S'.card = n := by
      rw [Finset.card_erase_of_mem hmS, hcard]
      rfl
    rcases ih S' hcard' with ⟨lt', hext', hirr', htrans', htri'⟩
    -- Place the minimal element `m` strictly below every element of `S'`.
    let lt : S → S → Prop := fun x y =>
      (x.1 = m ∧ y.1 ≠ m) ∨
        ∃ (hx : x.1 ∈ S') (hy : y.1 ∈ S'), lt' ⟨x.1, hx⟩ ⟨y.1, hy⟩
    refine ⟨lt, ?_, ?_, ?_, ?_⟩
    · intro x y hR
      by_cases hxm : x.1 = m
      · left
        refine ⟨hxm, fun hym => ?_⟩
        rw [hxm, hym] at hR
        exact hirr m hR
      · have hym : y.1 ≠ m := fun hym => hmin x.1 x.2 (hym ▸ hR)
        right
        have hx' : x.1 ∈ S' := Finset.mem_erase.mpr ⟨hxm, x.2⟩
        have hy' : y.1 ∈ S' := Finset.mem_erase.mpr ⟨hym, y.2⟩
        exact ⟨hx', hy', hext' ⟨x.1, hx'⟩ ⟨y.1, hy'⟩ hR⟩
    · intro x hx
      rcases hx with ⟨h1, h2⟩ | ⟨hx', _, hlt⟩
      · exact h2 h1
      · exact hirr' ⟨x.1, hx'⟩ hlt
    · intro x y z hxy hyz
      rcases hxy with ⟨hxm, hym⟩ | ⟨hx', hy', hxy'⟩
      · rcases hyz with ⟨hym', _⟩ | ⟨_, hz', _⟩
        · exact absurd hym' hym
        · exact Or.inl ⟨hxm, (Finset.mem_erase.mp hz').1⟩
      · rcases hyz with ⟨hym, _⟩ | ⟨_, hz', hyz'⟩
        · exact absurd hym (Finset.mem_erase.mp hy').1
        · exact Or.inr ⟨hx', hz', htrans' ⟨x.1, hx'⟩ ⟨y.1, hy'⟩ ⟨z.1, hz'⟩ hxy' hyz'⟩
    · intro x y hne_xy
      by_cases hxm : x.1 = m
      · have hym : y.1 ≠ m := fun hym => hne_xy (Subtype.ext (hxm.trans hym.symm))
        exact Or.inl (Or.inl ⟨hxm, hym⟩)
      · by_cases hym : y.1 = m
        · exact Or.inr (Or.inl ⟨hym, hxm⟩)
        · have hx' : x.1 ∈ S' := Finset.mem_erase.mpr ⟨hxm, x.2⟩
          have hy' : y.1 ∈ S' := Finset.mem_erase.mpr ⟨hym, y.2⟩
          have hne' : (⟨x.1, hx'⟩ : S') ≠ ⟨y.1, hy'⟩ :=
            fun h => hne_xy (Subtype.ext (congrArg (Subtype.val : S' → V) h))
          rcases htri' ⟨x.1, hx'⟩ ⟨y.1, hy'⟩ hne' with hlt | hgt
          · exact Or.inl (Or.inr ⟨hx', hy', hlt⟩)
          · exact Or.inr (Or.inr ⟨hy', hx', hgt⟩)

/-- **Szpilrajn's Extension Theorem via Mal'cev Compactness:** every strict partial order
(irreflexive, transitive binary relation) on an arbitrary (possibly uncountable) type `V` extends
to a strict linear order on `V`. -/
theorem szpilrajn_extension {V : Type u} (R : V → V → Prop)
    (hirr : ∀ x, ¬ R x x) (htrans : ∀ x y z, R x y → R y z → R x z) :
    ∃ lt : V → V → Prop, (∀ x y, R x y → lt x y) ∧ IsStrictLinearOrder lt := by
  classical
  exact (local_strict_linear_order R).mpr
    (fun S => finite_strict_partial_order_extends R hirr htrans S.card S rfl)

/-- **Order-theoretic Szpilrajn Theorem:** every `PartialOrder` on an arbitrary (possibly
uncountable) type `V` extends to a `LinearOrder` on `V`, proved via Mal'cev's local compactness
method. -/
theorem partialOrder_extends_to_linearOrder {V : Type u} (po : PartialOrder V) :
    ∃ lo : LinearOrder V, ∀ x y : V, po.le x y → lo.le x y := by
  classical
  let _ : PartialOrder V := po
  rcases szpilrajn_extension (V := V) (· < ·) lt_irrefl (fun _ _ _ => lt_trans) with
    ⟨lt, hext, hirr, htrans, htri⟩
  let le : V → V → Prop := fun x y => lt x y ∨ x = y
  have hle_refl : ∀ x, le x x := fun _ => Or.inr rfl
  have hle_trans : ∀ x y z, le x y → le y z → le x z := by
    rintro x y z (hxy | rfl) (hyz | rfl)
    · exact Or.inl (htrans x y z hxy hyz)
    · exact Or.inl hxy
    · exact Or.inl hyz
    · exact Or.inr rfl
  have hle_antisymm : ∀ x y, le x y → le y x → x = y := by
    rintro x y (hxy | rfl) (hyx | h)
    · exact False.elim (hirr x (htrans x y x hxy hyx))
    · exact h.symm
    · rfl
    · rfl
  have hle_total : ∀ x y, le x y ∨ le y x := by
    intro x y
    by_cases hxy : x = y
    · exact Or.inl (Or.inr hxy)
    · rcases htri x y hxy with hlt | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inr (Or.inl hgt)
  have hlt_iff : ∀ x y, lt x y ↔ le x y ∧ ¬ le y x := by
    intro x y
    constructor
    · intro hxy
      refine ⟨Or.inl hxy, ?_⟩
      rintro (hyx | rfl)
      · exact hirr x (htrans x y x hxy hyx)
      · exact hirr y hxy
    · rintro ⟨hxy | rfl, hnyx⟩
      · exact hxy
      · exact False.elim (hnyx (Or.inr rfl))
  let lo : LinearOrder V :=
    { le := le
      lt := lt
      le_refl := hle_refl
      le_trans := hle_trans
      le_antisymm := hle_antisymm
      le_total := hle_total
      lt_iff_le_not_ge := hlt_iff
      toDecidableLE := Classical.decRel le
      toDecidableEq := Classical.decEq V
      toDecidableLT := Classical.decRel lt }
  refine ⟨lo, fun x y hxy => ?_⟩
  by_cases heq : x = y
  · exact Or.inr heq
  · exact Or.inl (hext x y (lt_of_le_of_ne hxy heq))

end SovietLean.Malcev1936
