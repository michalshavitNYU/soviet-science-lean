module

public import Mathlib.Data.Set.Image

/-!
# Kolmogorov (1925), *On the principle of tertium non datur*

Entry: `entries/logic/1925-kolmogorov-tertium-non-datur/`.

Original: А. Н. Колмогоров, «О принципе tertium non datur», Матем. сб. 32:4 (1925), 646–667.

**The paper.** Kolmogorov writes the logic of judgements with implication `A → B` and negation
`Ā` only (no conjunction, disjunction or falsum). Chapter II sets up two Hilbert-style systems,
both with the rules of substitution and modus ponens (`𝔖, 𝔖 → 𝔗 | 𝔗`):

* the four axioms of implication (1), taken from Hilbert:
  1. `A → (B → A)`,
  2. `{A → (A → B)} → (A → B)`,
  3. `{A → (B → C)} → {B → (A → C)}`,
  4. `(B → C) → {(A → B) → (A → C)}`;
* his own "principle of contradiction" (3), numbered axiom 5:
  `(A → B) → {(A → B̄) → Ā}`;
* the axiom of double negation (4), numbered axiom 6: `Ā̄ → A`.

Axioms 1–5 form the system `𝔅`, the *general* logic of judgements, valid for every judgement
(today: minimal propositional logic with a primitive negation). Adding axiom 6 gives `ℌ`,
the *special* logic of judgements; Kolmogorov shows in ch. II § 8 that
`ℌ` is equivalent to Hilbert's classical system, deriving Hilbert's axioms
`A → (Ā → B)` as his formula (18) and `(A → B) → {(Ā → B) → B}` as (26).

Chapter IV builds "pseudomathematics": to each formula `𝔖` it assigns `𝔖*`, where for an
elementary formula `𝔖* = n𝔖` (48), `n` meaning double negation, and for a compound formula
`F(𝔖₁, …, 𝔖ₖ)* = n F(𝔖₁*, …, 𝔖ₖ*)` (49). For the two connectives this reads
`(A → B)* = n(A* → B*)` and `(Ā)* = n(\overline{A*})`, as in his list (54). The main theorem
(ch. IV §§ 3–6): whatever is provable from axioms `𝔘` with the help of double negation (4) has
its `*`-translation provable from the translated axioms `𝔘*` without (4); so classical
conclusions are intuitionistically valid when every judgement is read as its "pseudotruth"
(double negation). Along the way: every negation is "of type `A·`", i.e. stable under double
negation (36): `Ā̄̄ → Ā`; and stability is preserved by implication (46)–(47).

**Formal version.**

* `Formula`: propositional formulas built from variables by `⇒` (Kolmogorov's `→`) and `∼`
  (his bar).
* `Proves S Γ A`: `A` is derivable in the system `S = .B` (axioms 1–5, Kolmogorov's `𝔅`) or
  `S = .H` (axioms 1–6, his `ℌ`) from the extra hypotheses `Γ`, with modus ponens.
  The axioms are stated as schemes, which replaces the paper's rule of substitution.
  The hypotheses `Γ` play the role of the paper's mathematical axioms `𝔘₁, …, 𝔘ₖ`; with
  `Γ = ∅` one gets the pure logic of judgements.
* `kol`: the translation `*` of (48)–(49), applied to every subformula.
* `kolmogorov`: if `Γ ⊢ A` in `ℌ` then `Γ* ⊢ A*` in `𝔅` (ch. IV § 3–§ 6, the paper's main
  theorem, propositional part). `kolmogorov_converse` and `kolmogorov_iff` add the converse
  (not stated in the paper, but immediate from the equivalence `A ↔ A*` in `ℌ`,
  `kol_equiv_H`).
  Kolmogorov checks the translated axioms (54) by proving the formulas (55) in the special
  logic, which he has shown to be valid for judgements of type `A·` (ch. III § 4); here they
  are derived directly in `𝔅`.
* `stable_kol`: `𝔅 ⊢ n(A*) → A*`, i.e. every translated formula is "of type `A·`"
  (ch. III § 3 and ch. IV § 2).
* Kolmogorov's numbered formulas proved in `𝔅`: (10), (12), (24), (34), (36), (46); and in `ℌ`
  Hilbert's axioms (18), (26). The derivations are ours (by way of a deduction theorem,
  `deduction`), not his line-by-line chains of substitutions.
* `not_B_dne`, `not_B_efq`: axiom 6 and Hilbert's axiom `A → (Ā → B)` are *not* provable in
  `𝔅`. The paper leaves the first only implicit (the underlining of formulas that need axiom 6)
  and explicitly does not exclude the second (ch. II § 4); these are modern additions, proved
  with the two-valued model in which every negation is true.

**Chapter V (first-order quantifiers, `namespace FO`).**

* `FO.FOFormula n`: well-scoped (de Bruijn) first-order formulas with `n` free variables,
  built from predicate atoms `atom r args`, implication `⇒₁`, negation `∼₁`, universal
  quantification `∀₁` (Kolmogorov's `(a)`), and existential quantification `∃₁` (his `(Ea)`).
* `FO.Proves S Γ A`: derivability in Kolmogorov's first-order general logic `𝔅₁` (`S = .B`)
  and special logic `ℌ₁` (`S = .H`), adding to axioms 1–5 (and 6 in `ℌ₁`) Kolmogorov's
  quantifier axioms I–IV (63) and his universal generalization rule (Principle P, constructor
  `FO.Proves.gen` and exported rule `FO.fo_principle_P`).
* Formulas (59)–(62) and their duals: `FO.fo_f60`, `FO.fo_f61`, `FO.fo_f62`,
  `FO.fo_all_imp_not_ex_not`, `FO.fo_ex_imp_not_all_not` are proved in `𝔅₁`; `FO.fo_f59`
  (`¬(a)A(a) → (Ea)¬A(a)`), `FO.fo_not_ex_not_imp_all`, and `FO.fo_not_all_not_imp_ex` are
  proved in `ℌ₁` using double negation.
* `FO.kol`, `FO.fo_stable_kol`, `FO.fo_kolmogorov`, `FO.fo_kol_equiv_H`,
  `FO.fo_kolmogorov_converse`, `FO.fo_kolmogorov_iff`: the first-order double-negation
  translation (translating `∀₁ A` to `∼₁∼₁(∀₁ (kol A))` and `∃₁ A` to `∼₁∼₁(∃₁ (kol A))`),
  stability of every translated formula in `𝔅₁`, and the full first-order equivalence
  `Γ ⊢_{ℌ₁} A ↔ Γ* ⊢_{𝔅₁} A*`.
* `FO.fo_not_B_f59`: unprovability of formula (59) in `𝔅₁` (and in fact in intuitionistic
  predicate logic), proved constructively via a two-world Kripke countermodel; and
  `FO.fo_not_B_not_ex_not_imp_all`, `FO.fo_not_B_not_all_not_imp_ex`, proved via a one-element
  trivial-negation model.

**Not formalized.** The paper's claim that all known axioms of mathematics are "of type `𝔎`"
(their translations are true); the applications to real numbers and transfinite induction
(ch. V §§ 5–6).
-/

@[expose] public section

namespace SovietLean.Kolmogorov1925

/-- Formulas of Kolmogorov's logic of judgements: variables `A, B, C, …`, implication `A → B`
and negation `Ā`. -/
inductive Formula : Type
  | var : ℕ → Formula
  | imp : Formula → Formula → Formula
  | neg : Formula → Formula
  deriving DecidableEq

@[inherit_doc] scoped infixr:25 " ⇒ " => Formula.imp
@[inherit_doc] scoped prefix:max "∼" => Formula.neg

open Formula

/-- The two systems of ch. II: `B` is Kolmogorov's `𝔅` (axioms 1–5, the general logic of
judgements); `H` is his `ℌ` (axioms 1–6, the special logic of judgements). -/
inductive System : Type
  | B
  | H
  deriving DecidableEq

/-- `Proves S Γ A`: `A` is derivable in the system `S` from the hypotheses `Γ`.
The axioms are Kolmogorov's 1–6 (ch. II, (1), (3), (4)), as schemes; the only rule is modus
ponens. Axiom 6 (double negation) is available only in `ℌ = H`. -/
inductive Proves (S : System) (Γ : Set Formula) : Formula → Prop
  | hyp {A : Formula} : A ∈ Γ → Proves S Γ A
  /-- Axiom 1: `A → (B → A)`. -/
  | ax1 (A B : Formula) : Proves S Γ (A ⇒ (B ⇒ A))
  /-- Axiom 2: `{A → (A → B)} → (A → B)`. -/
  | ax2 (A B : Formula) : Proves S Γ ((A ⇒ (A ⇒ B)) ⇒ (A ⇒ B))
  /-- Axiom 3: `{A → (B → C)} → {B → (A → C)}`. -/
  | ax3 (A B C : Formula) : Proves S Γ ((A ⇒ (B ⇒ C)) ⇒ (B ⇒ (A ⇒ C)))
  /-- Axiom 4: `(B → C) → {(A → B) → (A → C)}`. -/
  | ax4 (A B C : Formula) : Proves S Γ ((B ⇒ C) ⇒ ((A ⇒ B) ⇒ (A ⇒ C)))
  /-- Axiom 5, Kolmogorov's principle of contradiction (3): `(A → B) → {(A → B̄) → Ā}`. -/
  | ax5 (A B : Formula) : Proves S Γ ((A ⇒ B) ⇒ ((A ⇒ ∼B) ⇒ ∼A))
  /-- Axiom 6, double negation (4): `Ā̄ → A`; only in `ℌ`. -/
  | ax6 (A : Formula) : S = .H → Proves S Γ (∼∼A ⇒ A)
  /-- Modus ponens, the scheme `𝔖, 𝔖 → 𝔗 | 𝔗`. -/
  | mp {A B : Formula} : Proves S Γ (A ⇒ B) → Proves S Γ A → Proves S Γ B

/-- Kolmogorov's translation into "pseudomathematics", (48)–(49): put a double negation `n`
in front of every subformula. `(A → B)* = n(A* → B*)`, `(Ā)* = n(\overline{A*})`. -/
def kol : Formula → Formula
  | var p => ∼∼(var p)
  | imp A B => ∼∼(kol A ⇒ kol B)
  | neg A => ∼∼∼(kol A)

namespace Proves

variable {S : System} {Γ Δ : Set Formula} {A B C : Formula}

/-- Cut: hypotheses that are themselves derivable can be discharged. -/
theorem cut (hΓ : ∀ B ∈ Γ, Proves S Δ B) (h : Proves S Γ A) : Proves S Δ A := by
  induction h with
  | hyp hA => exact hΓ _ hA
  | ax1 => exact .ax1 _ _
  | ax2 => exact .ax2 _ _
  | ax3 => exact .ax3 _ _ _
  | ax4 => exact .ax4 _ _ _
  | ax5 => exact .ax5 _ _
  | ax6 A hS => exact .ax6 A hS
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

theorem weaken (hΓΔ : Γ ⊆ Δ) (h : Proves S Γ A) : Proves S Δ A :=
  cut (fun _ hB => .hyp (hΓΔ hB)) h

theorem weaken_insert (h : Proves S Γ A) : Proves S (insert B Γ) A :=
  weaken (Set.subset_insert _ _) h

/-- What `𝔅` proves, `ℌ` proves. -/
theorem B_to (h : Proves .B Γ A) : Proves S Γ A := by
  induction h with
  | hyp hA => exact .hyp hA
  | ax1 => exact .ax1 _ _
  | ax2 => exact .ax2 _ _
  | ax3 => exact .ax3 _ _ _
  | ax4 => exact .ax4 _ _ _
  | ax5 => exact .ax5 _ _
  | ax6 _ hS => exact absurd hS (by decide)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Formula (27): `A → A`, from axioms 1 and 2. -/
theorem imp_self : Proves S Γ (A ⇒ A) :=
  .mp (.ax2 A A) (.ax1 A A)

/-- From `A → (C → B)` and `A → C`, infer `A → B` (axioms 2–4). -/
theorem imp_mp (h₁ : Proves S Γ (A ⇒ (C ⇒ B))) (h₂ : Proves S Γ (A ⇒ C)) :
    Proves S Γ (A ⇒ B) := by
  have t₁ : Proves S Γ ((A ⇒ (C ⇒ B)) ⇒ (A ⇒ ((A ⇒ C) ⇒ (A ⇒ B)))) :=
    .mp (.ax4 A (C ⇒ B) ((A ⇒ C) ⇒ (A ⇒ B))) (.ax4 A C B)
  have t₂ := Proves.mp t₁ h₁
  have t₃ : Proves S Γ ((A ⇒ C) ⇒ (A ⇒ (A ⇒ B))) := .mp (.ax3 A (A ⇒ C) (A ⇒ B)) t₂
  exact .mp (.ax2 A B) (.mp t₃ h₂)

/-- The deduction theorem for axioms 1–4 with modus ponens. -/
theorem deduction (h : Proves S (insert A Γ) B) : Proves S Γ (A ⇒ B) := by
  induction h with
  | hyp hB =>
    rcases Set.mem_insert_iff.mp hB with rfl | hB
    · exact imp_self
    · exact .mp (.ax1 _ _) (.hyp hB)
  | ax1 => exact .mp (.ax1 _ _) (.ax1 _ _)
  | ax2 => exact .mp (.ax1 _ _) (.ax2 _ _)
  | ax3 => exact .mp (.ax1 _ _) (.ax3 _ _ _)
  | ax4 => exact .mp (.ax1 _ _) (.ax4 _ _ _)
  | ax5 => exact .mp (.ax1 _ _) (.ax5 _ _)
  | ax6 C hS => exact .mp (.ax1 _ _) (.ax6 C hS)
  | mp _ _ ih₁ ih₂ => exact imp_mp ih₁ ih₂

/-- Negation introduction, from axiom 5: if `A` yields both `B` and `B̄`, then `Ā`. -/
theorem neg_intro (h₁ : Proves S (insert A Γ) B) (h₂ : Proves S (insert A Γ) (∼B)) :
    Proves S Γ (∼A) :=
  .mp (.mp (.ax5 A B) (deduction h₁)) (deduction h₂)

/-- `A ⊢ Ā̄`, the rule form of (34). -/
theorem dni (h : Proves S Γ A) : Proves S Γ (∼∼A) :=
  neg_intro (B := A) (weaken_insert h) (.hyp (Set.mem_insert _ _))

/-- From `A` and `Ā`, any negation follows. -/
theorem absurd_neg (h₁ : Proves S Γ A) (h₂ : Proves S Γ (∼A)) : Proves S Γ (∼C) :=
  neg_intro (B := A) (weaken_insert h₁) (weaken_insert h₂)

/-- `Ā̄̄ ⊢ Ā`, the rule form of Brouwer's formula (36). -/
theorem tne (h : Proves S Γ (∼∼∼A)) : Proves S Γ (∼A) :=
  neg_intro (B := ∼∼A) (dni (.hyp (Set.mem_insert _ _))) (weaken_insert h)

/-- Modus ponens under double negation: from `n(A → B)` and `A`, infer `nB`. -/
theorem mp_dn (h : Proves S Γ (∼∼(A ⇒ B))) (hA : Proves S Γ A) : Proves S Γ (∼∼B) := by
  refine neg_intro (B := ∼(A ⇒ B)) ?_ (weaken_insert h)
  refine neg_intro (B := B) ?_ (weaken_insert (.hyp (Set.mem_insert _ _)))
  exact .mp (.hyp (Set.mem_insert _ _)) (weaken_insert (weaken_insert hA))

end Proves

open Proves

variable {Γ : Set Formula} {A B C : Formula}

/-! ### Kolmogorov's numbered formulas -/

/-- Formula (34): `A → Ā̄`, in `𝔅`. -/
theorem f34 : Proves .B Γ (A ⇒ ∼∼A) :=
  deduction (dni (.hyp (Set.mem_insert _ _)))

/-- Formula (36), Brouwer: `Ā̄̄ → Ā`, in `𝔅`. Every negation is "of type `A·`". -/
theorem f36 : Proves .B Γ (∼∼∼A ⇒ ∼A) :=
  deduction (tne (.hyp (Set.mem_insert _ _)))

/-- Formula (10), contraposition: `(A → B) → (B̄ → Ā)`, in `𝔅`. -/
theorem f10 : Proves .B Γ ((A ⇒ B) ⇒ (∼B ⇒ ∼A)) := by
  refine deduction (deduction ?_)
  refine neg_intro (B := B) ?_ (weaken_insert (.hyp (Set.mem_insert _ _)))
  exact .mp (.hyp (by simp)) (.hyp (Set.mem_insert _ _))

/-- Formula (12): `A → (Ā → B̄)`, in `𝔅`. -/
theorem f12 : Proves .B Γ (A ⇒ (∼A ⇒ ∼B)) :=
  deduction (deduction (absurd_neg (.hyp (by simp)) (.hyp (Set.mem_insert _ _))))

/-- Formula (24): `(A → B) → {(Ā → B) → B̄̄}`, in `𝔅`: if `B` follows both from `A` and from
`Ā`, then `B` cannot be false. -/
theorem f24 : Proves .B Γ ((A ⇒ B) ⇒ ((∼A ⇒ B) ⇒ ∼∼B)) := by
  refine deduction (deduction ?_)
  refine neg_intro (B := B) ?_ (.hyp (Set.mem_insert _ _))
  -- context: `B̄`, `Ā → B`, `A → B`, Γ
  have hnA : Proves .B (insert (∼B) (insert (∼A ⇒ B) (insert (A ⇒ B) Γ))) (∼A) := by
    refine neg_intro (B := B) ?_ (weaken_insert (.hyp (Set.mem_insert _ _)))
    exact .mp (.hyp (by simp)) (.hyp (Set.mem_insert _ _))
  exact .mp (.hyp (by simp)) hnA

/-- Formula (46): `n(A → B) → (A → nB)`, in `𝔅`. -/
theorem f46 : Proves .B Γ (∼∼(A ⇒ B) ⇒ (A ⇒ ∼∼B)) :=
  deduction (deduction (mp_dn (.hyp (by simp)) (.hyp (Set.mem_insert _ _))))

/-- Formula (18), Hilbert's first axiom of negation: `A → (Ā → B)`, in `ℌ`. -/
theorem f18 : Proves .H Γ (A ⇒ (∼A ⇒ B)) := by
  refine deduction (deduction ?_)
  refine .mp (.ax6 B rfl) ?_
  exact absurd_neg (A := A) (.hyp (by simp)) (.hyp (by simp))

/-- Formula (26), Hilbert's second axiom of negation (tertium non datur):
`(A → B) → {(Ā → B) → B}`, in `ℌ`. -/
theorem f26 : Proves .H Γ ((A ⇒ B) ⇒ ((∼A ⇒ B) ⇒ B)) := by
  refine deduction (deduction ?_)
  refine .mp (.ax6 B rfl) ?_
  exact .mp (.mp (B_to f24) (.hyp (by simp))) (.hyp (Set.mem_insert _ _))

/-! ### The translation -/

/-- Every translated formula is a negation. -/
theorem kol_neg (A : Formula) : ∃ X, kol A = ∼X := by
  cases A <;> exact ⟨_, rfl⟩

/-- Every translated formula is "of type `A·`" (ch. III § 3, ch. IV § 2): from `n(A*)` follows
`A*`, in `𝔅`. -/
theorem stable_kol (A : Formula) : Proves .B Γ (∼∼(kol A) ⇒ kol A) := by
  obtain ⟨X, hX⟩ := kol_neg A
  rw [hX]
  exact f36

theorem Proves.stable {Γ : Set Formula} {S : System} (h : Proves S Γ (∼∼(kol A))) :
    Proves S Γ (kol A) := by
  obtain ⟨X, hX⟩ := kol_neg A
  rw [hX] at h ⊢
  exact tne h

/-- The scheme (50): from `𝔖*` and `(𝔖 → 𝔗)*` infer `𝔗*`. -/
theorem Proves.mp_kol {Γ : Set Formula} {S : System} (h : Proves S Γ (kol (A ⇒ B)))
    (hA : Proves S Γ (kol A)) : Proves S Γ (kol B) :=
  Proves.stable (mp_dn h hA)

/-- Introduction of a translated implication. -/
theorem Proves.intro_kol {Γ : Set Formula} {S : System}
    (h : Proves S (insert (kol A) Γ) (kol B)) : Proves S Γ (kol (A ⇒ B)) :=
  dni (deduction h)

/-- **Kolmogorov's theorem** (ch. IV §§ 3–6, propositional part). If `A` is derivable in the
special (classical) logic `ℌ` from hypotheses `Γ`, then its translation `A*` is derivable in
the general logic `𝔅`, without double negation, from the translated hypotheses `Γ*`. -/
theorem kolmogorov (h : Proves .H Γ A) : Proves .B (kol '' Γ) (kol A) := by
  induction h with
  | hyp hA => exact .hyp (Set.mem_image_of_mem _ hA)
  | ax1 A B =>
    exact Proves.intro_kol (Proves.intro_kol (.hyp (by simp)))
  | ax2 A B =>
    refine Proves.intro_kol (Proves.intro_kol ?_)
    exact Proves.mp_kol (Proves.mp_kol (.hyp (by simp)) (.hyp (Set.mem_insert _ _)))
      (.hyp (Set.mem_insert _ _))
  | ax3 A B C =>
    refine Proves.intro_kol (Proves.intro_kol (Proves.intro_kol ?_))
    exact Proves.mp_kol (A := B) (B := C)
      (Proves.mp_kol (A := A) (B := B ⇒ C) (.hyp (by simp)) (.hyp (Set.mem_insert _ _)))
      (.hyp (by simp))
  | ax4 A B C =>
    refine Proves.intro_kol (Proves.intro_kol (Proves.intro_kol ?_))
    exact Proves.mp_kol (A := B) (B := C) (.hyp (by simp))
      (Proves.mp_kol (A := A) (B := B) (.hyp (by simp)) (.hyp (Set.mem_insert _ _)))
  | ax5 A B =>
    refine Proves.intro_kol (Proves.intro_kol ?_)
    refine dni (neg_intro (B := kol B) ?_ ?_)
    · exact Proves.mp_kol (.hyp (by simp)) (.hyp (Set.mem_insert _ _))
    · exact tne (Proves.mp_kol (B := ∼B) (.hyp (by simp)) (.hyp (Set.mem_insert _ _)))
  | ax6 A _ =>
    refine Proves.intro_kol ?_
    have h : Proves .B (insert (kol (∼∼A)) (kol '' Γ)) (∼∼∼(∼∼∼(kol A))) :=
      .hyp (Set.mem_insert _ _)
    exact Proves.stable (tne (A := ∼(kol A)) (tne h))
  | mp _ _ ih₁ ih₂ => exact Proves.mp_kol ih₁ ih₂

/-- In `ℌ`, every formula is equivalent to its translation. -/
theorem kol_equiv_H (A : Formula) :
    Proves .H ∅ (kol A ⇒ A) ∧ Proves .H ∅ (A ⇒ kol A) := by
  induction A with
  | var p =>
    exact ⟨.ax6 _ rfl, deduction (dni (.hyp (Set.mem_insert _ _)))⟩
  | imp A B ihA ihB =>
    refine ⟨deduction (deduction ?_), deduction (dni (deduction ?_))⟩
    · -- context: `A`, `n(A* → B*)`
      have hA' : Proves .H (insert A (insert (kol (A ⇒ B)) ∅)) (kol A) :=
        .mp (weaken (Set.empty_subset _) ihA.2) (.hyp (Set.mem_insert _ _))
      have hAB : Proves .H (insert A (insert (kol (A ⇒ B)) ∅)) (kol A ⇒ kol B) :=
        .mp (.ax6 _ rfl) (.hyp (by simp [kol]))
      exact .mp (weaken (Set.empty_subset _) ihB.1) (.mp hAB hA')
    · -- context: `A*`, `A → B`
      have hA : Proves .H (insert (kol A) (insert (A ⇒ B) ∅)) A :=
        .mp (weaken (Set.empty_subset _) ihA.1) (.hyp (Set.mem_insert _ _))
      exact .mp (weaken (Set.empty_subset _) ihB.2) (.mp (.hyp (by simp)) hA)
  | neg A ihA =>
    refine ⟨deduction ?_, deduction (dni ?_)⟩
    · -- context: `n(\overline{A*})`
      refine neg_intro (B := kol A) ?_ (weaken_insert (tne (.hyp (Set.mem_insert _ _))))
      exact .mp (weaken (Set.empty_subset _) ihA.2) (.hyp (Set.mem_insert _ _))
    · -- context: `Ā`
      refine neg_intro (B := A) ?_ (weaken_insert (.hyp (Set.mem_insert _ _)))
      exact .mp (weaken (Set.empty_subset _) ihA.1) (.hyp (Set.mem_insert _ _))

/-- Converse of `kolmogorov` (not in the paper): if `Γ* ⊢ A*` in `𝔅`, then `Γ ⊢ A` in `ℌ`. -/
theorem kolmogorov_converse (h : Proves .B (kol '' Γ) (kol A)) : Proves .H Γ A := by
  have h' : Proves .H Γ (kol A) := by
    refine cut ?_ (B_to h)
    rintro _ ⟨γ, hγ, rfl⟩
    exact .mp (weaken (Set.empty_subset _) (kol_equiv_H γ).2) (.hyp hγ)
  exact .mp (weaken (Set.empty_subset _) (kol_equiv_H A).1) h'

/-- `Γ ⊢ A` classically iff `Γ* ⊢ A*` in Kolmogorov's general logic `𝔅`. -/
theorem kolmogorov_iff : Proves .H Γ A ↔ Proves .B (kol '' Γ) (kol A) :=
  ⟨kolmogorov, kolmogorov_converse⟩

/-! ### `𝔅` is strictly weaker than `ℌ` (modern addition) -/

/-- The two-valued model in which every negation is true. All axioms 1–5 hold in it. -/
def evalTriv (v : ℕ → Prop) : Formula → Prop
  | var p => v p
  | imp A B => evalTriv v A → evalTriv v B
  | neg _ => True

theorem sound_triv (v : ℕ → Prop) (h : Proves .B Γ A) (hΓ : ∀ γ ∈ Γ, evalTriv v γ) :
    evalTriv v A := by
  induction h with
  | hyp hA => exact hΓ _ hA
  | ax1 => exact fun a _ => a
  | ax2 => exact fun f a => f a a
  | ax3 => exact fun f b a => f a b
  | ax4 => exact fun g f a => g (f a)
  | ax5 => exact fun _ _ => trivial
  | ax6 _ hS => exact absurd hS (by decide)
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

/-- Axiom 6, double negation `Ā̄ → A`, is not provable in `𝔅`. -/
theorem not_B_dne : ¬ Proves .B ∅ (∼∼(var 0) ⇒ var 0) := fun h =>
  sound_triv (fun _ => False) h (by simp) trivial

/-- Hilbert's first axiom of negation `A → (Ā → B)` (Kolmogorov's (18)) is not provable in `𝔅`. -/
theorem not_B_efq : ¬ Proves .B ∅ (var 0 ⇒ (∼(var 0) ⇒ var 1)) := fun h =>
  absurd (sound_triv (fun n => n = 0) h (by simp) rfl trivial) (by simp [evalTriv])

/-! ## Chapter V: First-order quantifiers and the predicate double-negation translation -/

namespace FO

/-- Well-scoped (de Bruijn) first-order formulas with `n` free individual variables, built from
predicate atoms `atom r args` (predicate symbol `r` applied to variables `args`), implication
`⇒₁`, negation `∼₁`, universal quantification `∀₁` (Kolmogorov's `(a)`), and existential
quantification `∃₁` (his `(Ea)`). -/
inductive FOFormula : ℕ → Type
  | atom {n : ℕ} : ℕ → List (Fin n) → FOFormula n
  | imp {n : ℕ} : FOFormula n → FOFormula n → FOFormula n
  | neg {n : ℕ} : FOFormula n → FOFormula n
  | all {n : ℕ} : FOFormula (n + 1) → FOFormula n
  | ex {n : ℕ} : FOFormula (n + 1) → FOFormula n
  deriving DecidableEq

@[inherit_doc] scoped infixr:25 " ⇒₁ " => FOFormula.imp
@[inherit_doc] scoped prefix:max "∼₁" => FOFormula.neg
@[inherit_doc] scoped prefix:max "∀₁ " => FOFormula.all
@[inherit_doc] scoped prefix:max "∃₁ " => FOFormula.ex

open FOFormula

/-- Lift a variable renaming across a quantifier binder (leaving bound variable `0` fixed). -/
def liftRen {n m : ℕ} (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ m⟩
  | ⟨k + 1, hk⟩ => (ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩).succ

/-- Renaming that instantiates bound variable `0` with `x : Fin n` and shifts remaining variables
down by one. -/
def subst0Ren {n : ℕ} (x : Fin n) : Fin (n + 1) → Fin n
  | ⟨0, _⟩ => x
  | ⟨k + 1, hk⟩ => ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem liftRen_id {n : ℕ} : liftRen (id : Fin n → Fin n) = id := by
  funext ⟨i, hi⟩
  cases i <;> rfl

theorem liftRen_comp {n m k : ℕ} (σ : Fin m → Fin k) (ρ : Fin n → Fin m) :
    liftRen σ ∘ liftRen ρ = liftRen (σ ∘ ρ) := by
  funext ⟨i, hi⟩
  cases i <;> rfl

theorem liftRen_succ {n m : ℕ} (ρ : Fin n → Fin m) :
    liftRen ρ ∘ Fin.succ = Fin.succ ∘ ρ := by
  funext ⟨i, hi⟩
  rfl

theorem subst0Ren_succ {n : ℕ} (x : Fin n) : subst0Ren x ∘ Fin.succ = id := by
  funext ⟨i, hi⟩
  rfl

theorem subst0Ren_liftRen {n m : ℕ} (ρ : Fin n → Fin m) (x : Fin n) :
    ρ ∘ subst0Ren x = subst0Ren (ρ x) ∘ liftRen ρ := by
  funext ⟨i, hi⟩
  cases i <;> rfl

theorem subst0Ren_zero_liftRen_succ {n : ℕ} :
    subst0Ren (0 : Fin (n + 1)) ∘ liftRen Fin.succ = id := by
  funext ⟨i, hi⟩
  cases i <;> rfl

/-- Capture-avoiding variable renaming on first-order formulas. -/
def rename {n m : ℕ} (ρ : Fin n → Fin m) : FOFormula n → FOFormula m
  | .atom r args => .atom r (args.map ρ)
  | .imp A B => .imp (rename ρ A) (rename ρ B)
  | .neg A => .neg (rename ρ A)
  | .all A => .all (rename (liftRen ρ) A)
  | .ex A => .ex (rename (liftRen ρ) A)

/-- Shift a formula into a context with one extra unused free variable at index `0`.
Syntactically guarantees that bound variable `0` does not occur free in `weaken1 A`. -/
def weaken1 {n : ℕ} (A : FOFormula n) : FOFormula (n + 1) :=
  rename Fin.succ A

/-- Instantiate bound variable `0` of `A : FOFormula (n + 1)` with variable `x : Fin n`. -/
def subst0 {n : ℕ} (x : Fin n) (A : FOFormula (n + 1)) : FOFormula n :=
  rename (subst0Ren x) A

theorem rename_id {n : ℕ} (A : FOFormula n) : rename id A = A := by
  induction A with
  | atom r args => simp [rename]
  | imp A B ihA ihB => simp [rename, ihA, ihB]
  | neg A ih => simp [rename, ih]
  | all A ih => simp [rename, liftRen_id, ih]
  | ex A ih => simp [rename, liftRen_id, ih]

theorem rename_comp {n m k : ℕ} (σ : Fin m → Fin k) (ρ : Fin n → Fin m) (A : FOFormula n) :
    rename σ (rename ρ A) = rename (σ ∘ ρ) A := by
  induction A generalizing m k with
  | atom r args => simp [rename, List.map_map]
  | imp A B ihA ihB => simp [rename, ihA, ihB]
  | neg A ih => simp [rename, ih]
  | all A ih => simp [rename, ih, liftRen_comp]
  | ex A ih => simp [rename, ih, liftRen_comp]

theorem rename_weaken1 {n m : ℕ} (ρ : Fin n → Fin m) (C : FOFormula n) :
    rename (liftRen ρ) (weaken1 C) = weaken1 (rename ρ C) := by
  simp [weaken1, rename_comp, liftRen_succ]

theorem rename_subst0 {n m : ℕ} (ρ : Fin n → Fin m) (x : Fin n) (A : FOFormula (n + 1)) :
    rename ρ (subst0 x A) = subst0 (ρ x) (rename (liftRen ρ) A) := by
  simp [subst0, rename_comp, subst0Ren_liftRen]

theorem subst0_zero_weaken1_binder {n : ℕ} (A : FOFormula (n + 1)) :
    subst0 (0 : Fin (n + 1)) (rename (liftRen Fin.succ) A) = A := by
  simp [subst0, rename_comp, subst0Ren_zero_liftRen_succ, rename_id]

/-- `FO.Proves S Γ A`: `A` is derivable from hypotheses `Γ` in Kolmogorov's first-order system
`𝔅₁` (`S = .B`) or `ℌ₁` (`S = .H`).

Includes Kolmogorov's propositional axioms 1–5 (and axiom 6 in `ℌ₁`), his four quantifier
axioms I–IV (ch. V, (63)), modus ponens, and his universal generalization rule (Principle P). -/
inductive Proves (S : System) : {n : ℕ} → Set (FOFormula n) → FOFormula n → Prop
  | hyp {n : ℕ} {Γ : Set (FOFormula n)} {A : FOFormula n} : A ∈ Γ → Proves S Γ A
  /-- Axiom 1: `A → (B → A)`. -/
  | ax1 {n : ℕ} {Γ : Set (FOFormula n)} (A B : FOFormula n) : Proves S Γ (A ⇒₁ (B ⇒₁ A))
  /-- Axiom 2: `{A → (A → B)} → (A → B)`. -/
  | ax2 {n : ℕ} {Γ : Set (FOFormula n)} (A B : FOFormula n) :
      Proves S Γ ((A ⇒₁ (A ⇒₁ B)) ⇒₁ (A ⇒₁ B))
  /-- Axiom 3: `{A → (B → C)} → {B → (A → C)}`. -/
  | ax3 {n : ℕ} {Γ : Set (FOFormula n)} (A B C : FOFormula n) :
      Proves S Γ ((A ⇒₁ (B ⇒₁ C)) ⇒₁ (B ⇒₁ (A ⇒₁ C)))
  /-- Axiom 4: `(B → C) → {(A → B) → (A → C)}`. -/
  | ax4 {n : ℕ} {Γ : Set (FOFormula n)} (A B C : FOFormula n) :
      Proves S Γ ((B ⇒₁ C) ⇒₁ ((A ⇒₁ B) ⇒₁ (A ⇒₁ C)))
  /-- Axiom 5, Kolmogorov's principle of contradiction (3): `(A → B) → {(A → B̄) → Ā}`. -/
  | ax5 {n : ℕ} {Γ : Set (FOFormula n)} (A B : FOFormula n) :
      Proves S Γ ((A ⇒₁ B) ⇒₁ ((A ⇒₁ ∼₁B) ⇒₁ ∼₁A))
  /-- Axiom 6, double negation (4): `Ā̄ → A`; only in `ℌ₁`. -/
  | ax6 {n : ℕ} {Γ : Set (FOFormula n)} (A : FOFormula n) :
      S = .H → Proves S Γ (∼₁∼₁A ⇒₁ A)
  /-- Quantifier Axiom I (63): `(a)A(a) → A(x)` (universal instantiation). -/
  | axI {n : ℕ} {Γ : Set (FOFormula n)} (A : FOFormula (n + 1)) (x : Fin n) :
      Proves S Γ ((∀₁ A) ⇒₁ subst0 x A)
  /-- Quantifier Axiom II (63): `A(x) → (Ea)A(a)` (existential introduction). -/
  | axII {n : ℕ} {Γ : Set (FOFormula n)} (A : FOFormula (n + 1)) (x : Fin n) :
      Proves S Γ (subst0 x A ⇒₁ ∃₁ A)
  /-- Quantifier Axiom III (63): `(a)(A(a) → C) → ((Ea)A(a) → C)` with `a` not free in `C`. -/
  | axIII {n : ℕ} {Γ : Set (FOFormula n)} (A : FOFormula (n + 1)) (C : FOFormula n) :
      Proves S Γ ((∀₁ (A ⇒₁ weaken1 C)) ⇒₁ ((∃₁ A) ⇒₁ C))
  /-- Quantifier Axiom IV (63): `(a)(C → A(a)) → (C → (a)A(a))` with `a` not free in `C`. -/
  | axIV {n : ℕ} {Γ : Set (FOFormula n)} (C : FOFormula n) (A : FOFormula (n + 1)) :
      Proves S Γ ((∀₁ (weaken1 C ⇒₁ A)) ⇒₁ (C ⇒₁ ∀₁ A))
  /-- Modus ponens: from `A → B` and `A`, infer `B`. -/
  | mp {n : ℕ} {Γ : Set (FOFormula n)} {A B : FOFormula n} :
      Proves S Γ (A ⇒₁ B) → Proves S Γ A → Proves S Γ B
  /-- Principle P (universal generalization): from `A(a)` with `a` not free in `Γ`,
  infer `(a)A(a)`. -/
  | gen {n : ℕ} {Γ : Set (FOFormula n)} {A : FOFormula (n + 1)} :
      Proves S (weaken1 '' Γ) A → Proves S Γ (∀₁ A)

/-- First-order Kolmogorov double-negation translation: prefixes `∼₁∼₁` to every subformula,
so `((a)A(a))* = n(a)(A*(a))` and `((Ea)A(a))* = n(Ea)(A*(a))`. -/
def kol {n : ℕ} : FOFormula n → FOFormula n
  | .atom r args => ∼₁∼₁(.atom r args)
  | .imp A B => ∼₁∼₁(kol A ⇒₁ kol B)
  | .neg A => ∼₁∼₁∼₁(kol A)
  | .all A => ∼₁∼₁(∀₁ (kol A))
  | .ex A => ∼₁∼₁(∃₁ (kol A))

theorem kol_rename {n m : ℕ} (ρ : Fin n → Fin m) (A : FOFormula n) :
    kol (rename ρ A) = rename ρ (kol A) := by
  induction A generalizing m with
  | atom r args => rfl
  | imp A B ihA ihB => simp [kol, rename, ihA, ihB]
  | neg A ih => simp [kol, rename, ih]
  | all A ih => simp [kol, rename, ih]
  | ex A ih => simp [kol, rename, ih]

theorem kol_weaken1 {n : ℕ} (A : FOFormula n) : kol (weaken1 A) = weaken1 (kol A) :=
  kol_rename Fin.succ A

theorem kol_subst0 {n : ℕ} (x : Fin n) (A : FOFormula (n + 1)) :
    kol (subst0 x A) = subst0 x (kol A) :=
  kol_rename (subst0Ren x) A

theorem kol_image_weaken1 {n : ℕ} (Γ : Set (FOFormula n)) :
    kol '' (weaken1 '' Γ) = weaken1 '' (kol '' Γ) := by
  ext B
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨kol A, ⟨A, hA, rfl⟩, (kol_weaken1 A).symm⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨weaken1 A, ⟨A, hA, rfl⟩, kol_weaken1 A⟩

namespace Proves

variable {S : System} {n : ℕ} {Γ Δ : Set (FOFormula n)} {A B C : FOFormula n}

/-- Functoriality of first-order derivability under variable renaming. -/
theorem rename_proves {m : ℕ} (ρ : Fin n → Fin m) (h : Proves S Γ A) :
    Proves S (rename ρ '' Γ) (rename ρ A) := by
  induction h generalizing m with
  | hyp hA => exact .hyp (Set.mem_image_of_mem _ hA)
  | ax1 A B => exact .ax1 (rename ρ A) (rename ρ B)
  | ax2 A B => exact .ax2 (rename ρ A) (rename ρ B)
  | ax3 A B C => exact .ax3 (rename ρ A) (rename ρ B) (rename ρ C)
  | ax4 A B C => exact .ax4 (rename ρ A) (rename ρ B) (rename ρ C)
  | ax5 A B => exact .ax5 (rename ρ A) (rename ρ B)
  | ax6 A hS => exact .ax6 (rename ρ A) hS
  | axI A x =>
    simpa [rename, rename_subst0] using
      (Proves.axI (S := S) (Γ := rename ρ '' _) (rename (liftRen ρ) A) (ρ x))
  | axII A x =>
    simpa [rename, rename_subst0] using
      (Proves.axII (S := S) (Γ := rename ρ '' _) (rename (liftRen ρ) A) (ρ x))
  | axIII A C =>
    simpa [rename, rename_weaken1] using
      (Proves.axIII (S := S) (Γ := rename ρ '' _) (rename (liftRen ρ) A) (rename ρ C))
  | axIV C A =>
    simpa [rename, rename_weaken1] using
      (Proves.axIV (S := S) (Γ := rename ρ '' _) (rename ρ C) (rename (liftRen ρ) A))
  | mp _ _ ih₁ ih₂ => exact .mp (ih₁ ρ) (ih₂ ρ)
  | @gen _ Γ' _ _ ih =>
    have hctx : rename (liftRen ρ) '' (weaken1 '' Γ') = weaken1 '' (rename ρ '' Γ') := by
      ext X
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
        exact ⟨rename ρ Y, ⟨Y, hY, rfl⟩, (rename_weaken1 ρ Y).symm⟩
      · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
        exact ⟨weaken1 Y, ⟨Y, hY, rfl⟩, rename_weaken1 ρ Y⟩
    refine .gen ?_
    rw [← hctx]
    exact ih (liftRen ρ)

/-- Weakening a derivation into a context with one extra free variable. -/
theorem weaken1_proves (h : Proves S Γ A) : Proves S (weaken1 '' Γ) (weaken1 A) :=
  rename_proves Fin.succ h

/-- Cut for first-order derivations. -/
theorem cut (hΓ : ∀ B ∈ Γ, Proves S Δ B) (h : Proves S Γ A) : Proves S Δ A := by
  induction h with
  | hyp hA => exact hΓ _ hA
  | ax1 A B => exact .ax1 A B
  | ax2 A B => exact .ax2 A B
  | ax3 A B C => exact .ax3 A B C
  | ax4 A B C => exact .ax4 A B C
  | ax5 A B => exact .ax5 A B
  | ax6 A hS => exact .ax6 A hS
  | axI A x => exact .axI A x
  | axII A x => exact .axII A x
  | axIII A C => exact .axIII A C
  | axIV C A => exact .axIV C A
  | mp _ _ ih₁ ih₂ => exact .mp (ih₁ hΓ) (ih₂ hΓ)
  | gen _ ih =>
    refine .gen (ih ?_)
    rintro _ ⟨B, hB, rfl⟩
    exact weaken1_proves (hΓ B hB)

theorem weaken (hΓΔ : Γ ⊆ Δ) (h : Proves S Γ A) : Proves S Δ A :=
  cut (fun _ hB => .hyp (hΓΔ hB)) h

theorem weaken_insert (h : Proves S Γ A) : Proves S (insert B Γ) A :=
  weaken (Set.subset_insert _ _) h

/-- What `𝔅₁` proves, `ℌ₁` proves. -/
theorem B_to (h : Proves .B Γ A) : Proves S Γ A := by
  induction h with
  | hyp hA => exact .hyp hA
  | ax1 A B => exact .ax1 A B
  | ax2 A B => exact .ax2 A B
  | ax3 A B C => exact .ax3 A B C
  | ax4 A B C => exact .ax4 A B C
  | ax5 A B => exact .ax5 A B
  | ax6 _ hS => exact absurd hS (by decide)
  | axI A x => exact .axI A x
  | axII A x => exact .axII A x
  | axIII A C => exact .axIII A C
  | axIV C A => exact .axIV C A
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | gen _ ih => exact .gen ih

theorem imp_self : Proves S Γ (A ⇒₁ A) :=
  .mp (.ax2 A A) (.ax1 A A)

theorem imp_mp (h₁ : Proves S Γ (A ⇒₁ (C ⇒₁ B))) (h₂ : Proves S Γ (A ⇒₁ C)) :
    Proves S Γ (A ⇒₁ B) := by
  have t₁ : Proves S Γ ((A ⇒₁ (C ⇒₁ B)) ⇒₁ (A ⇒₁ ((A ⇒₁ C) ⇒₁ (A ⇒₁ B)))) :=
    .mp (.ax4 A (C ⇒₁ B) ((A ⇒₁ C) ⇒₁ (A ⇒₁ B))) (.ax4 A C B)
  have t₂ := Proves.mp t₁ h₁
  have t₃ : Proves S Γ ((A ⇒₁ C) ⇒₁ (A ⇒₁ (A ⇒₁ B))) :=
    .mp (.ax3 A (A ⇒₁ C) (A ⇒₁ B)) t₂
  exact .mp (.ax2 A B) (.mp t₃ h₂)

private theorem image_insert_eq {α β : Type} (f : α → β) (a : α) (s : Set α) :
    f '' insert a s = insert (f a) (f '' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩

private theorem deduction_aux {m : ℕ} {Δ' : Set (FOFormula m)} {B' : FOFormula m}
    (h : Proves S Δ' B') :
    ∀ {Γ' : Set (FOFormula m)} {A' : FOFormula m}, Δ' = insert A' Γ' → Proves S Γ' (A' ⇒₁ B') := by
  induction h with
  | hyp hB =>
    intro Γ' A' hEq
    subst hEq
    rcases Set.mem_insert_iff.mp hB with rfl | hB
    · exact imp_self
    · exact .mp (.ax1 _ _) (.hyp hB)
  | ax1 => intro _ _ _; exact .mp (.ax1 _ _) (.ax1 _ _)
  | ax2 => intro _ _ _; exact .mp (.ax1 _ _) (.ax2 _ _)
  | ax3 => intro _ _ _; exact .mp (.ax1 _ _) (.ax3 _ _ _)
  | ax4 => intro _ _ _; exact .mp (.ax1 _ _) (.ax4 _ _ _)
  | ax5 => intro _ _ _; exact .mp (.ax1 _ _) (.ax5 _ _)
  | ax6 C hS => intro _ _ _; exact .mp (.ax1 _ _) (.ax6 C hS)
  | axI A x => intro _ _ _; exact .mp (.ax1 _ _) (.axI A x)
  | axII A x => intro _ _ _; exact .mp (.ax1 _ _) (.axII A x)
  | axIII A C => intro _ _ _; exact .mp (.ax1 _ _) (.axIII A C)
  | axIV C A => intro _ _ _; exact .mp (.ax1 _ _) (.axIV C A)
  | mp _ _ ih₁ ih₂ =>
    intro Γ' A' hEq
    exact imp_mp (ih₁ hEq) (ih₂ hEq)
  | gen _ ih =>
    intro Γ' A' hEq
    have hstep := ih (by rw [hEq, image_insert_eq])
    exact .mp (.axIV A' _) (.gen hstep)

/-- The first-order deduction theorem: uses axioms 1–4, Principle P, and Axiom IV. -/
theorem deduction (h : Proves S (insert A Γ) B) : Proves S Γ (A ⇒₁ B) :=
  deduction_aux h rfl

theorem neg_intro (h₁ : Proves S (insert A Γ) B) (h₂ : Proves S (insert A Γ) (∼₁B)) :
    Proves S Γ (∼₁A) :=
  .mp (.mp (.ax5 A B) (deduction h₁)) (deduction h₂)

theorem dni (h : Proves S Γ A) : Proves S Γ (∼₁∼₁A) :=
  neg_intro (B := A) (weaken_insert h) (.hyp (Set.mem_insert _ _))

theorem tne (h : Proves S Γ (∼₁∼₁∼₁A)) : Proves S Γ (∼₁A) :=
  neg_intro (B := ∼₁∼₁A) (dni (.hyp (Set.mem_insert _ _))) (weaken_insert h)

theorem contrapose (h : Proves S Γ (A ⇒₁ B)) : Proves S Γ (∼₁B ⇒₁ ∼₁A) := by
  refine deduction ?_
  refine neg_intro (B := B) ?_ (weaken_insert (.hyp (Set.mem_insert _ _)))
  exact .mp (weaken_insert (weaken_insert h)) (.hyp (Set.mem_insert _ _))

theorem dn_map (h : Proves S Γ (A ⇒₁ B)) : Proves S Γ (∼₁∼₁A ⇒₁ ∼₁∼₁B) :=
  contrapose (contrapose h)

theorem mp_dn (h : Proves S Γ (∼₁∼₁(A ⇒₁ B))) (hA : Proves S Γ A) : Proves S Γ (∼₁∼₁B) := by
  refine neg_intro (B := ∼₁(A ⇒₁ B)) ?_ (weaken_insert h)
  refine neg_intro (B := B) ?_ (weaken_insert (.hyp (Set.mem_insert _ _)))
  exact .mp (.hyp (Set.mem_insert _ _)) (weaken_insert (weaken_insert hA))

theorem dn_map2 {X Y Z : FOFormula n} (h : Proves S Γ (X ⇒₁ (Y ⇒₁ Z)))
    (hX : Proves S Γ (∼₁∼₁X)) (hY : Proves S Γ (∼₁∼₁Y)) : Proves S Γ (∼₁∼₁Z) := by
  refine neg_intro (B := ∼₁X) ?_ (weaken_insert hX)
  refine neg_intro (B := ∼₁Y) ?_ (weaken_insert (weaken_insert hY))
  have hYZ : Proves S (insert X (insert (∼₁Z) Γ)) (Y ⇒₁ Z) :=
    .mp (weaken_insert (weaken_insert h)) (.hyp (Set.mem_insert _ _))
  exact .mp (contrapose hYZ) (.hyp (by simp))

/-- Universal instantiation at the newly introduced variable `0`:
`weaken1 (∀₁ A) → A`. -/
theorem weaken1_all_imp (A : FOFormula (n + 1)) :
    Proves S (weaken1 '' Γ) (weaken1 (∀₁ A) ⇒₁ A) := by
  have h := Proves.axI (S := S) (Γ := weaken1 '' Γ) (rename (liftRen Fin.succ) A) 0
  rwa [subst0_zero_weaken1_binder] at h

/-- Existential introduction at the newly introduced variable `0`:
`A → weaken1 (∃₁ A)`. -/
theorem imp_weaken1_ex (A : FOFormula (n + 1)) :
    Proves S (weaken1 '' Γ) (A ⇒₁ weaken1 (∃₁ A)) := by
  have h := Proves.axII (S := S) (Γ := weaken1 '' Γ) (rename (liftRen Fin.succ) A) 0
  rwa [subst0_zero_weaken1_binder] at h

/-- Monotonicity of `∀₁`: from `A → B` (with variable `0` not free in `Γ`), infer `∀₁ A → ∀₁ B`. -/
theorem all_mono {A B : FOFormula (n + 1)} (h : Proves S (weaken1 '' Γ) (A ⇒₁ B)) :
    Proves S Γ ((∀₁ A) ⇒₁ ∀₁ B) := by
  refine .mp (.axIV (∀₁ A) B) (.gen (deduction ?_))
  have hA : Proves S (insert (weaken1 (∀₁ A)) (weaken1 '' Γ)) A :=
    .mp (weaken_insert (weaken1_all_imp A)) (.hyp (Set.mem_insert _ _))
  exact .mp (weaken_insert h) hA

/-- Monotonicity of `∃₁`: from `A → B` (with variable `0` not free in `Γ`), infer `∃₁ A → ∃₁ B`. -/
theorem ex_mono {A B : FOFormula (n + 1)} (h : Proves S (weaken1 '' Γ) (A ⇒₁ B)) :
    Proves S Γ ((∃₁ A) ⇒₁ ∃₁ B) := by
  refine .mp (.axIII A (∃₁ B)) (.gen (deduction ?_))
  have hB : Proves S (insert A (weaken1 '' Γ)) B :=
    .mp (weaken_insert h) (.hyp (Set.mem_insert _ _))
  exact .mp (weaken_insert (imp_weaken1_ex B)) hB

end Proves

open Proves

variable {n : ℕ} {Γ : Set (FOFormula n)}

/-! ### Chapter V: Principle P and formulas (59)–(62) -/

/-- Kolmogorov's **Principle P** (ch. V): universal generalization from a derivation whose
hypotheses do not contain the generalized variable free. -/
theorem fo_principle_P {S : System} {A : FOFormula (n + 1)} (h : Proves S (weaken1 '' Γ) A) :
    Proves S Γ (∀₁ A) :=
  .gen h

/-- Formula (60): `(Ea)Ā(a) → \overline{(a)A(a)}`, provable in `𝔅₁` without double negation. -/
theorem fo_f60 (A : FOFormula (n + 1)) : Proves .B Γ ((∃₁ (∼₁A)) ⇒₁ ∼₁(∀₁ A)) := by
  refine .mp (.axIII (∼₁A) (∼₁(∀₁ A))) (.gen ?_)
  exact contrapose (weaken1_all_imp A)

/-- Formula (61): `\overline{(Ea)A(a)} → (a)Ā(a)`, provable in `𝔅₁` without double negation. -/
theorem fo_f61 (A : FOFormula (n + 1)) : Proves .B Γ (∼₁(∃₁ A) ⇒₁ ∀₁ (∼₁A)) := by
  refine .mp (.axIV (∼₁(∃₁ A)) (∼₁A)) (.gen ?_)
  exact contrapose (imp_weaken1_ex A)

/-- Dual implication: `(Ea)A(a) → \overline{(a)Ā(a)}`, provable in `𝔅₁`. -/
theorem fo_ex_imp_not_all_not (A : FOFormula (n + 1)) :
    Proves .B Γ ((∃₁ A) ⇒₁ ∼₁(∀₁ (∼₁A))) := by
  refine .mp (.axIII A (∼₁(∀₁ (∼₁A)))) (.gen (deduction ?_))
  have h1 : Proves .B (insert A (weaken1 '' Γ)) (∼₁∼₁A ⇒₁ ∼₁(weaken1 (∀₁ (∼₁A)))) :=
    weaken_insert (contrapose (weaken1_all_imp (∼₁A)))
  exact .mp h1 (dni (.hyp (Set.mem_insert _ _)))

/-- Formula (62): `(a)Ā(a) → \overline{(Ea)A(a)}`, provable in `𝔅₁` without double negation. -/
theorem fo_f62 (A : FOFormula (n + 1)) : Proves .B Γ ((∀₁ (∼₁A)) ⇒₁ ∼₁(∃₁ A)) := by
  refine deduction ?_
  exact .mp (weaken_insert (contrapose (fo_ex_imp_not_all_not A)))
    (dni (.hyp (Set.mem_insert _ _)))

/-- Dual implication: `(a)A(a) → \overline{(Ea)Ā(a)}`, provable in `𝔅₁`. -/
theorem fo_all_imp_not_ex_not (A : FOFormula (n + 1)) :
    Proves .B Γ ((∀₁ A) ⇒₁ ∼₁(∃₁ (∼₁A))) := by
  refine deduction ?_
  exact .mp (weaken_insert (contrapose (fo_f60 A))) (dni (.hyp (Set.mem_insert _ _)))

/-- Classical dual: `\overline{(Ea)Ā(a)} → (a)A(a)`, provable in `ℌ₁` (using double negation). -/
theorem fo_not_ex_not_imp_all (A : FOFormula (n + 1)) :
    Proves .H Γ (∼₁(∃₁ (∼₁A)) ⇒₁ ∀₁ A) := by
  refine deduction ?_
  have h1 : Proves .H (insert (∼₁(∃₁ (∼₁A))) Γ) (∀₁ (∼₁∼₁A)) :=
    .mp (weaken_insert (B_to (fo_f61 (∼₁A)))) (.hyp (Set.mem_insert _ _))
  exact .mp (all_mono (.ax6 A rfl)) h1

/-- Classical dual: `\overline{(a)Ā(a)} → (Ea)A(a)`, provable in `ℌ₁` (using double negation). -/
theorem fo_not_all_not_imp_ex (A : FOFormula (n + 1)) :
    Proves .H Γ (∼₁(∀₁ (∼₁A)) ⇒₁ ∃₁ A) := by
  refine deduction ?_
  have h1 : Proves .H (insert (∼₁(∀₁ (∼₁A))) Γ) (∼₁∼₁(∃₁ A)) :=
    .mp (weaken_insert (contrapose (B_to (fo_f61 A)))) (.hyp (Set.mem_insert _ _))
  exact .mp (.ax6 (∃₁ A) rfl) h1

/-- Formula (59): `\overline{(a)A(a)} → (Ea)Ā(a)`, provable in `ℌ₁` using double negation.
As Kolmogorov emphasizes in ch. V, this is the one formula among (59)–(62) that requires
axiom 6 (double negation); see `fo_not_B_f59` for its unprovability in `𝔅₁`. -/
theorem fo_f59 (A : FOFormula (n + 1)) : Proves .H Γ (∼₁(∀₁ A) ⇒₁ ∃₁ (∼₁A)) := by
  refine deduction ?_
  have h1 : Proves .H (insert (∼₁(∀₁ A)) Γ) (∼₁∼₁(∃₁ (∼₁A))) :=
    .mp (weaken_insert (contrapose (fo_not_ex_not_imp_all A))) (.hyp (Set.mem_insert _ _))
  exact .mp (.ax6 (∃₁ (∼₁A)) rfl) h1

/-! ### First-order Kolmogorov double-negation translation -/

theorem kol_neg (A : FOFormula n) : ∃ X, kol A = ∼₁X := by
  cases A <;> exact ⟨_, rfl⟩

/-- Every translated first-order formula is "of type `A·`": `n(A*) → A*` in `𝔅₁`. -/
theorem fo_stable_kol (A : FOFormula n) : Proves .B Γ (∼₁∼₁(kol A) ⇒₁ kol A) := by
  obtain ⟨X, hX⟩ := kol_neg A
  rw [hX]
  exact deduction (tne (.hyp (Set.mem_insert _ _)))

theorem Proves.stable {S : System} {Γ : Set (FOFormula n)} {A : FOFormula n}
    (h : Proves S Γ (∼₁∼₁(kol A))) : Proves S Γ (kol A) := by
  obtain ⟨X, hX⟩ := kol_neg A
  rw [hX] at h ⊢
  exact tne h

theorem Proves.mp_kol {S : System} {Γ : Set (FOFormula n)} {A B : FOFormula n}
    (h : Proves S Γ (kol (A ⇒₁ B))) (hA : Proves S Γ (kol A)) : Proves S Γ (kol B) :=
  Proves.stable (mp_dn h hA)

theorem Proves.intro_kol {S : System} {Γ : Set (FOFormula n)} {A B : FOFormula n}
    (h : Proves S (insert (kol A) Γ) (kol B)) : Proves S Γ (kol (A ⇒₁ B)) :=
  dni (deduction h)

/-- **First-order Kolmogorov theorem** (ch. IV–V). If `Γ ⊢ A` in the classical first-order
system `ℌ₁` (axioms 1–6, quantifier axioms I–IV, modus ponens, Principle P), then `Γ* ⊢ A*`
in the minimal first-order system `𝔅₁`, without double negation. -/
theorem fo_kolmogorov {A : FOFormula n} (h : Proves .H Γ A) :
    Proves .B (kol '' Γ) (kol A) := by
  induction h with
  | hyp hA => exact .hyp (Set.mem_image_of_mem _ hA)
  | ax1 A B =>
    exact Proves.intro_kol (Proves.intro_kol (.hyp (by simp)))
  | ax2 A B =>
    refine Proves.intro_kol (Proves.intro_kol ?_)
    exact Proves.mp_kol (Proves.mp_kol (.hyp (by simp)) (.hyp (Set.mem_insert _ _)))
      (.hyp (Set.mem_insert _ _))
  | ax3 A B C =>
    refine Proves.intro_kol (Proves.intro_kol (Proves.intro_kol ?_))
    exact Proves.mp_kol (A := B) (B := C)
      (Proves.mp_kol (A := A) (B := B ⇒₁ C) (.hyp (by simp)) (.hyp (Set.mem_insert _ _)))
      (.hyp (by simp))
  | ax4 A B C =>
    refine Proves.intro_kol (Proves.intro_kol (Proves.intro_kol ?_))
    exact Proves.mp_kol (A := B) (B := C) (.hyp (by simp))
      (Proves.mp_kol (A := A) (B := B) (.hyp (by simp)) (.hyp (Set.mem_insert _ _)))
  | ax5 A B =>
    refine Proves.intro_kol (Proves.intro_kol ?_)
    refine dni (neg_intro (B := kol B) ?_ ?_)
    · exact Proves.mp_kol (.hyp (by simp)) (.hyp (Set.mem_insert _ _))
    · exact tne (Proves.mp_kol (B := ∼₁B) (.hyp (by simp)) (.hyp (Set.mem_insert _ _)))
  | @ax6 _ Γ' A _ =>
    refine Proves.intro_kol ?_
    have h : Proves .B (insert (kol (∼₁∼₁A)) (kol '' Γ')) (∼₁∼₁∼₁(∼₁∼₁∼₁(kol A))) :=
      .hyp (Set.mem_insert _ _)
    exact Proves.stable (tne (A := ∼₁(kol A)) (tne h))
  | @axI _ Γ' A x =>
    refine Proves.intro_kol ?_
    rw [kol_subst0]
    have hdn : Proves .B (insert (kol (∀₁ A)) (kol '' Γ')) (∼₁∼₁(subst0 x (kol A))) :=
      .mp (dn_map (.axI (kol A) x)) (.hyp (Set.mem_insert _ _))
    rw [← kol_subst0] at hdn ⊢
    exact Proves.stable hdn
  | @axII _ Γ' A x =>
    refine Proves.intro_kol ?_
    have h1 : Proves .B (insert (kol (subst0 x A)) (kol '' Γ')) (subst0 x (kol A)) := by
      rw [← kol_subst0]
      exact .hyp (Set.mem_insert _ _)
    exact dni (.mp (.axII (kol A) x) h1)
  | @axIII _ Γ' A C =>
    refine Proves.intro_kol (Proves.intro_kol ?_)
    have hbody : Proves .B
        (weaken1 '' (insert (kol (∃₁ A)) (insert (kol (∀₁ (A ⇒₁ weaken1 C))) (kol '' Γ'))))
        (kol (A ⇒₁ weaken1 C) ⇒₁ (kol A ⇒₁ weaken1 (kol C))) := by
      refine deduction (deduction ?_)
      rw [← kol_weaken1]
      exact Proves.stable (mp_dn (A := kol A) (B := kol (weaken1 C))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _)))
    have hall : Proves .B
        (insert (kol (∃₁ A)) (insert (kol (∀₁ (A ⇒₁ weaken1 C))) (kol '' Γ')))
        ((∀₁ (kol (A ⇒₁ weaken1 C))) ⇒₁ ((∃₁ (kol A)) ⇒₁ kol C)) := by
      refine deduction ?_
      exact .mp (.axIII (kol A) (kol C))
        (.mp (weaken_insert (all_mono hbody)) (.hyp (Set.mem_insert _ _)))
    exact Proves.stable (dn_map2 hall
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _)))
  | @axIV _ Γ' C A =>
    refine Proves.intro_kol (Proves.intro_kol ?_)
    have hbody : Proves .B
        (weaken1 '' (insert (kol C) (insert (kol (∀₁ (weaken1 C ⇒₁ A))) (kol '' Γ'))))
        (kol (weaken1 C ⇒₁ A) ⇒₁ (weaken1 (kol C) ⇒₁ kol A)) := by
      refine deduction (deduction ?_)
      have hC : Proves .B (insert (weaken1 (kol C)) (insert (kol (weaken1 C ⇒₁ A))
          (weaken1 '' (insert (kol C) (insert (kol (∀₁ (weaken1 C ⇒₁ A))) (kol '' Γ'))))))
          (kol (weaken1 C)) := by
        rw [kol_weaken1]
        exact .hyp (Set.mem_insert _ _)
      exact Proves.stable (mp_dn (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hC)
    have hall : Proves .B
        (insert (kol C) (insert (kol (∀₁ (weaken1 C ⇒₁ A))) (kol '' Γ')))
        ((∀₁ (kol (weaken1 C ⇒₁ A))) ⇒₁ ∀₁ (kol A)) := by
      refine deduction ?_
      have h1 := Proves.mp (.axIV (kol C) (kol A))
        (.mp (weaken_insert (all_mono hbody)) (.hyp (Set.mem_insert _ _)))
      exact .mp h1 (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    exact .mp (dn_map hall) (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  | mp _ _ ih₁ ih₂ => exact Proves.mp_kol ih₁ ih₂
  | gen _ ih =>
    rw [kol_image_weaken1] at ih
    exact dni (.gen ih)

/-- In `ℌ₁`, every first-order formula is equivalent to its Kolmogorov translation. -/
theorem fo_kol_equiv_H (A : FOFormula n) :
    Proves .H (∅ : Set (FOFormula n)) (kol A ⇒₁ A) ∧
      Proves .H (∅ : Set (FOFormula n)) (A ⇒₁ kol A) := by
  induction A with
  | atom r args =>
    exact ⟨.ax6 _ rfl, deduction (dni (.hyp (Set.mem_insert _ _)))⟩
  | imp A B ihA ihB =>
    refine ⟨deduction (deduction ?_), deduction (dni (deduction ?_))⟩
    · have hA' : Proves .H (insert A (insert (kol (A ⇒₁ B)) ∅)) (kol A) :=
        .mp (weaken (Set.empty_subset _) ihA.2) (.hyp (Set.mem_insert _ _))
      have hAB : Proves .H (insert A (insert (kol (A ⇒₁ B)) ∅)) (kol A ⇒₁ kol B) :=
        .mp (.ax6 _ rfl) (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      exact .mp (weaken (Set.empty_subset _) ihB.1) (.mp hAB hA')
    · have hA : Proves .H (insert (kol A) (insert (A ⇒₁ B) ∅)) A :=
        .mp (weaken (Set.empty_subset _) ihA.1) (.hyp (Set.mem_insert _ _))
      exact .mp (weaken (Set.empty_subset _) ihB.2)
        (.mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hA)
  | neg A ihA =>
    refine ⟨deduction ?_, deduction (dni ?_)⟩
    · refine neg_intro (B := kol A) ?_ (weaken_insert (tne (.hyp (Set.mem_insert _ _))))
      exact .mp (weaken (Set.empty_subset _) ihA.2) (.hyp (Set.mem_insert _ _))
    · refine neg_intro (B := A) ?_ (weaken_insert (.hyp (Set.mem_insert _ _)))
      exact .mp (weaken (Set.empty_subset _) ihA.1) (.hyp (Set.mem_insert _ _))
  | all A ih =>
    refine ⟨deduction ?_, deduction (dni ?_)⟩
    · have h1 : Proves .H (insert (kol (∀₁ A)) ∅) (∀₁ (kol A)) :=
        .mp (.ax6 _ rfl) (.hyp (Set.mem_insert _ _))
      exact .mp (weaken_insert (all_mono (weaken (Set.empty_subset _) ih.1))) h1
    · exact .mp (weaken_insert (all_mono (weaken (Set.empty_subset _) ih.2)))
        (.hyp (Set.mem_insert _ _))
  | ex A ih =>
    refine ⟨deduction ?_, deduction (dni ?_)⟩
    · have h1 : Proves .H (insert (kol (∃₁ A)) ∅) (∃₁ (kol A)) :=
        .mp (.ax6 _ rfl) (.hyp (Set.mem_insert _ _))
      exact .mp (weaken_insert (ex_mono (weaken (Set.empty_subset _) ih.1))) h1
    · exact .mp (weaken_insert (ex_mono (weaken (Set.empty_subset _) ih.2)))
        (.hyp (Set.mem_insert _ _))

/-- Converse of `fo_kolmogorov`: if `Γ* ⊢ A*` in `𝔅₁`, then `Γ ⊢ A` in `ℌ₁`. -/
theorem fo_kolmogorov_converse {A : FOFormula n} (h : Proves .B (kol '' Γ) (kol A)) :
    Proves .H Γ A := by
  have h' : Proves .H Γ (kol A) := by
    refine cut ?_ (B_to h)
    rintro _ ⟨γ, hγ, rfl⟩
    exact .mp (weaken (Set.empty_subset _) (fo_kol_equiv_H γ).2) (.hyp hγ)
  exact .mp (weaken (Set.empty_subset _) (fo_kol_equiv_H A).1) h'

/-- First-order equivalence: `Γ ⊢ A` classically in `ℌ₁` iff `Γ* ⊢ A*` in `𝔅₁`. -/
theorem fo_kolmogorov_iff {A : FOFormula n} :
    Proves .H Γ A ↔ Proves .B (kol '' Γ) (kol A) :=
  ⟨fo_kolmogorov, fo_kolmogorov_converse⟩

/-! ### Independence of formula (59) and classical quantifier duals from `𝔅₁` -/

/-- Accessibility relation on the two-world Kripke frame (`false ≤ true`). -/
def KLe (w₁ w₂ : Bool) : Prop :=
  w₁ = true → w₂ = true

theorem KLe.refl (w : Bool) : KLe w w := fun h => h

theorem KLe.trans {w₁ w₂ w₃ : Bool} (h₁ : KLe w₁ w₂) (h₂ : KLe w₂ w₃) : KLe w₁ w₃ :=
  fun h => h₂ (h₁ h)

theorem KLe.to_true (w : Bool) : KLe w true := fun _ => rfl

/-- Expanding domain of the two-world Kripke model: at `false` only `false` exists; at `true`
both `false` and `true` exist. -/
def InDom : Bool → Bool → Prop
  | false, d => d = false
  | true, _ => True

theorem InDom.mono {w₁ w₂ d : Bool} (hw : KLe w₁ w₂) (hd : InDom w₁ d) : InDom w₂ d := by
  cases w₁ <;> cases w₂
  · exact hd
  · trivial
  · exact absurd (hw rfl) Bool.false_ne_true
  · trivial

/-- Extend a variable assignment `ρ : Fin n → Bool` by assigning `d` to index `0`. -/
def consEnv {n : ℕ} (d : Bool) (ρ : Fin n → Bool) : Fin (n + 1) → Bool
  | ⟨0, _⟩ => d
  | ⟨k + 1, hk⟩ => ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem consEnv_inDom {n : ℕ} {w d : Bool} {ρ : Fin n → Bool}
    (hd : InDom w d) (hρ : ∀ i, InDom w (ρ i)) : ∀ i, InDom w (consEnv d ρ i)
  | ⟨0, _⟩ => hd
  | ⟨k + 1, hk⟩ => hρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem consEnv_liftRen {n m : ℕ} (d : Bool) (ρ : Fin m → Bool) (σ : Fin n → Fin m) :
    consEnv d ρ ∘ liftRen σ = consEnv d (ρ ∘ σ) := by
  funext ⟨i, hi⟩
  cases i <;> rfl

theorem consEnv_succ {n : ℕ} (d : Bool) (ρ : Fin n → Bool) :
    consEnv d ρ ∘ Fin.succ = ρ := by
  funext ⟨i, hi⟩
  rfl

theorem env_subst0Ren {n : ℕ} (ρ : Fin n → Bool) (x : Fin n) :
    ρ ∘ subst0Ren x = consEnv (ρ x) ρ := by
  funext ⟨i, hi⟩
  cases i <;> rfl

/-- Kripke forcing on the two-world expanding-domain model where unary atoms hold for `false`
and fail for `true`. -/
def forces {n : ℕ} (w : Bool) (ρ : Fin n → Bool) : FOFormula n → Prop
  | .atom _ [i] => ρ i = false
  | .atom _ _ => True
  | .imp A B => ∀ w', KLe w w' → forces w' ρ A → forces w' ρ B
  | .neg A => ∀ w', KLe w w' → ¬ forces w' ρ A
  | .all A => ∀ w', KLe w w' → ∀ d, InDom w' d → forces w' (consEnv d ρ) A
  | .ex A => ∃ d, InDom w d ∧ forces w (consEnv d ρ) A

theorem forces_mono {n : ℕ} {w₁ w₂ : Bool} {ρ : Fin n → Bool} {A : FOFormula n}
    (hw : KLe w₁ w₂) (h : forces w₁ ρ A) : forces w₂ ρ A := by
  induction A generalizing w₁ w₂ with
  | atom r args =>
    cases args with
    | nil => exact h
    | cons i rest =>
      cases rest with
      | nil => exact h
      | cons _ _ => exact h
  | imp A B _ _ => exact fun w₃ h₂₃ hA => h w₃ (hw.trans h₂₃) hA
  | neg A _ => exact fun w₃ h₂₃ hA => h w₃ (hw.trans h₂₃) hA
  | all A _ => exact fun w₃ h₂₃ d hd => h w₃ (hw.trans h₂₃) d hd
  | ex A ih =>
    rcases h with ⟨d, hd, hA⟩
    exact ⟨d, hd.mono hw, ih hw hA⟩

theorem forces_rename {n m : ℕ} (σ : Fin n → Fin m) (w : Bool) (ρ : Fin m → Bool)
    (A : FOFormula n) : forces w ρ (rename σ A) ↔ forces w (ρ ∘ σ) A := by
  induction A generalizing m w with
  | atom r args =>
    cases args with
    | nil => rfl
    | cons i rest =>
      cases rest with
      | nil => rfl
      | cons _ _ => rfl
  | imp A B ihA ihB =>
    exact ⟨fun h w' hw hA => (ihB σ w' ρ).mp (h w' hw ((ihA σ w' ρ).mpr hA)),
           fun h w' hw hA => (ihB σ w' ρ).mpr (h w' hw ((ihA σ w' ρ).mp hA))⟩
  | neg A ih =>
    exact ⟨fun h w' hw hA => h w' hw ((ih σ w' ρ).mpr hA),
           fun h w' hw hA => h w' hw ((ih σ w' ρ).mp hA)⟩
  | all A ih =>
    constructor
    · intro h w' hw d hd
      have := (ih (liftRen σ) w' (consEnv d ρ)).mp (h w' hw d hd)
      rwa [consEnv_liftRen] at this
    · intro h w' hw d hd
      have := h w' hw d hd
      rw [← consEnv_liftRen] at this
      exact (ih (liftRen σ) w' (consEnv d ρ)).mpr this
  | ex A ih =>
    constructor
    · rintro ⟨d, hd, hA⟩
      have := (ih (liftRen σ) w (consEnv d ρ)).mp hA
      rw [consEnv_liftRen] at this
      exact ⟨d, hd, this⟩
    · rintro ⟨d, hd, hA⟩
      rw [← consEnv_liftRen] at hA
      exact ⟨d, hd, (ih (liftRen σ) w (consEnv d ρ)).mpr hA⟩

theorem forces_weaken1 {n : ℕ} (w d : Bool) (ρ : Fin n → Bool) (C : FOFormula n) :
    forces w (consEnv d ρ) (weaken1 C) ↔ forces w ρ C := by
  rw [weaken1, forces_rename, consEnv_succ]

theorem forces_subst0 {n : ℕ} (w : Bool) (ρ : Fin n → Bool) (x : Fin n) (A : FOFormula (n + 1)) :
    forces w ρ (subst0 x A) ↔ forces w (consEnv (ρ x) ρ) A := by
  rw [subst0, forces_rename, env_subst0Ren]

/-- Soundness of `𝔅₁` in the two-world Kripke model. -/
theorem sound_kripke {n : ℕ} {Γ : Set (FOFormula n)} {A : FOFormula n} (h : Proves .B Γ A) :
    ∀ (w : Bool) (ρ : Fin n → Bool), (∀ i, InDom w (ρ i)) →
      (∀ γ ∈ Γ, forces w ρ γ) → forces w ρ A := by
  induction h with
  | hyp hA => intro w ρ _ hΓ; exact hΓ _ hA
  | ax1 => intro w ρ _ _ w₁ _ hA w₂ h₂ _; exact forces_mono h₂ hA
  | ax2 => intro w ρ _ _ w₁ _ hAAB w₂ h₂ hA; exact hAAB w₂ h₂ hA w₂ (KLe.refl w₂) hA
  | ax3 =>
    intro w ρ _ _ w₁ _ hABC w₂ h₂ hB w₃ h₃ hA
    exact hABC w₃ (h₂.trans h₃) hA w₃ (KLe.refl w₃) (forces_mono h₃ hB)
  | ax4 =>
    intro w ρ _ _ w₁ _ hBC w₂ h₂ hAB w₃ h₃ hA
    exact hBC w₃ (h₂.trans h₃) (hAB w₃ h₃ hA)
  | ax5 =>
    intro w ρ _ _ w₁ _ hAB w₂ h₂ hAnB w₃ h₃ hA
    exact hAnB w₃ h₃ hA w₃ (KLe.refl w₃) (hAB w₃ (h₂.trans h₃) hA)
  | ax6 _ hS => exact absurd hS (by decide)
  | axI A x =>
    intro w ρ hρ _ w₁ h₁ hall
    exact (forces_subst0 w₁ ρ x A).mpr (hall w₁ (KLe.refl w₁) (ρ x) ((hρ x).mono h₁))
  | axII A x =>
    intro w ρ hρ _ w₁ h₁ hAx
    exact ⟨ρ x, (hρ x).mono h₁, (forces_subst0 w₁ ρ x A).mp hAx⟩
  | axIII A C =>
    intro w ρ _ _ w₁ _ hall w₂ h₂ hEx
    rcases hEx with ⟨d, hd, hAd⟩
    exact (forces_weaken1 w₂ d ρ C).mp (hall w₂ h₂ d hd w₂ (KLe.refl w₂) hAd)
  | axIV C A =>
    intro w ρ _ _ w₁ _ hall w₂ h₂ hC w₃ h₃ d hd
    exact hall w₃ (h₂.trans h₃) d hd w₃ (KLe.refl w₃)
      ((forces_weaken1 w₃ d ρ C).mpr (forces_mono h₃ hC))
  | mp _ _ ih₁ ih₂ =>
    intro w ρ hρ hΓ
    exact ih₁ w ρ hρ hΓ w (KLe.refl w) (ih₂ w ρ hρ hΓ)
  | gen _ ih =>
    intro w ρ hρ hΓ w' hw' d hd
    refine ih w' (consEnv d ρ) (consEnv_inDom hd (fun i => (hρ i).mono hw')) ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact (forces_weaken1 w' d ρ γ).mpr (forces_mono hw' (hΓ γ hγ))

/-- Formula (59), `\overline{(a)A(a)} → (Ea)Ā(a)`, is **not** provable in `𝔅₁` (nor even in
intuitionistic first-order logic). -/
theorem fo_not_B_f59 :
    ¬ Proves .B (∅ : Set (FOFormula 0)) (∼₁(∀₁ (atom 0 [0])) ⇒₁ ∃₁ (∼₁(atom 0 [0]))) := by
  intro h
  have hmain := sound_kripke h false Fin.elim0 (fun i => Fin.elim0 i) (by simp)
  have hprem : forces false Fin.elim0 (∼₁(∀₁ (atom 0 [0]))) := by
    intro w₁ _ hall
    have hcontra : true = false := hall true (KLe.to_true w₁) true trivial
    exact Bool.noConfusion hcontra
  rcases hmain false (KLe.refl false) hprem with ⟨d, hd, hnd⟩
  exact hnd false (KLe.refl false) hd

/-- One-element trivial-negation model for `𝔅₁`: every atom is `False`, every negation is
`True`, and quantifiers collapse over the singleton domain. -/
def evalTrivFO {n : ℕ} : FOFormula n → Prop
  | .atom _ _ => False
  | .imp A B => evalTrivFO A → evalTrivFO B
  | .neg _ => True
  | .all A => evalTrivFO A
  | .ex A => evalTrivFO A

theorem evalTrivFO_rename {n m : ℕ} (ρ : Fin n → Fin m) (A : FOFormula n) :
    evalTrivFO (rename ρ A) = evalTrivFO A := by
  induction A generalizing m with
  | atom _ _ => rfl
  | imp A B ihA ihB => simp [evalTrivFO, rename, ihA, ihB]
  | neg _ => rfl
  | all A ih => exact ih (liftRen ρ)
  | ex A ih => exact ih (liftRen ρ)

theorem sound_trivFO {n : ℕ} {Γ : Set (FOFormula n)} {A : FOFormula n} (h : Proves .B Γ A)
    (hΓ : ∀ γ ∈ Γ, evalTrivFO γ) : evalTrivFO A := by
  induction h with
  | hyp hA => exact hΓ _ hA
  | ax1 => exact fun a _ => a
  | ax2 => exact fun f a => f a a
  | ax3 => exact fun f b a => f a b
  | ax4 => exact fun g f a => g (f a)
  | ax5 => exact fun _ _ => trivial
  | ax6 _ hS => exact absurd hS (by decide)
  | axI A x =>
    simp only [evalTrivFO, subst0, evalTrivFO_rename]
    exact id
  | axII A x =>
    simp only [evalTrivFO, subst0, evalTrivFO_rename]
    exact id
  | axIII A C =>
    simp only [evalTrivFO, weaken1, evalTrivFO_rename]
    exact id
  | axIV C A =>
    simp only [evalTrivFO, weaken1, evalTrivFO_rename]
    exact id
  | mp _ _ ih₁ ih₂ => exact ih₁ hΓ (ih₂ hΓ)
  | gen _ ih =>
    refine ih ?_
    rintro _ ⟨γ, hγ, rfl⟩
    rw [weaken1, evalTrivFO_rename]
    exact hΓ γ hγ

/-- `\overline{(Ea)Ā(a)} → (a)A(a)` is not provable in `𝔅₁`. -/
theorem fo_not_B_not_ex_not_imp_all :
    ¬ Proves .B (∅ : Set (FOFormula 0)) (∼₁(∃₁ (∼₁(atom 0 [0]))) ⇒₁ ∀₁ (atom 0 [0])) :=
  fun h => sound_trivFO h (by simp) trivial

/-- `\overline{(a)Ā(a)} → (Ea)A(a)` is not provable in `𝔅₁`. -/
theorem fo_not_B_not_all_not_imp_ex :
    ¬ Proves .B (∅ : Set (FOFormula 0)) (∼₁(∀₁ (∼₁(atom 0 [0]))) ⇒₁ ∃₁ (atom 0 [0])) :=
  fun h => sound_trivFO h (by simp) trivial

end FO

end SovietLean.Kolmogorov1925
