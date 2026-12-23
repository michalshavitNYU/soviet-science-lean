module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Computability.Halting
public import Mathlib.Computability.TuringMachine.ToPartrec
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation

/-!
# Markov (1947), *On the impossibility of certain algorithms in the theory of associative systems*

Entry: `entries/logic/1947-markov-word-problem-semigroups/`.

Original: А. А. Марков, «О невозможности некоторых алгорифмов в теории ассоциативных систем»,
*Доклады Академии наук СССР* **55** (1947), № 7, 587–590; simultaneous English publication:
A. Markov, "On the impossibility of certain algorithms in the theory of associative systems",
*Comptes Rendus (Doklady) de l'Académie des Sciences de l'URSS* **55** (1947), no. 7, 583–586.

**The paper.** Independently and simultaneously with Emil Post (1947), A. A. Markov Jr. solved
Axel Thue's 1914 word problem for finitely presented semigroups ("associative systems") in the
negative: there exists a finite alphabet `α` and a finite list of defining relations `uᵢ ↔ vᵢ`
such that no algorithm decides whether two words over `α` represent the same element of the
resulting associative system. This was the first undecidability result in classical algebra,
paving the way for Novikov (1955) and Boone (1958) on the word problem for groups and for
Markov's own Adyan–Rabin-style metatheorem for Markov properties of semigroups (1951).

**Formal version.**

* **§ 1 (Semi-Thue systems, Thue systems, and finitely presented monoids).**
  `Rule`, `SemiThueSystem`, `Step`, `Reaches`, `SymStep`, `ThueEquiv`, `thueEquiv_equivalence`,
  `thueEquiv_congruence`, `PresentedMonoid`, `presentedMonoid_mk_eq_iff`,
  `presentedMonoid_lift`, `presentedMonoid_lift_of`, `presentedMonoid_lift_unique`, and
  `presentedMonoid_liftEquiv`.
* **Key bridge (Post–Markov Symmetrization Lemma).**
  `deterministic_symmetrize_reaches_iff_eqvGen`: for any deterministic relation `R` and terminal
  element `h`, directed reachability to `h` coincides with undirected equivalence to `h`.
  `semiThue_symmetrize_halt`: specialized to a Semi-Thue system `S` that is deterministic on a
  forward- and backward-invariant set `Valid` with terminal word `haltWord`, giving
  `Reaches S w haltWord ↔ ThueEquiv S w haltWord`.
* **§ 2 (Encoding finite single-tape Turing machines into finite Thue systems).**
  For any finite-alphabet, finite-state deterministic `Turing.TM0.Machine Γ Λ`, we construct the
  explicit finite Thue system `tmToThue M` over `TMAlpha Γ Λ`, prove bi-invariance of `ValidWord`
  (`tmToThue_step_valid_iff`), determinism on `ValidWord` (`tmToThue_deterministic`), terminality
  of `haltWord` (`tmToThue_haltWord_terminal`), exact halting simulation
  (`tmToThue_simulation`), and Markov's reduction theorem (`tm_halts_iff_thueEquiv`,
  `tm_halts_iff_presentedMonoid_eq`).
* **Main theorem (Markov's 1947 Undecidability Theorem).**
  Compiling an undecidable halting predicate through Mathlib's `ToPartrec.Code` → `PartrecToTM2`
  → `TM2to1` → `TM1to0` chain and restricting to its finite support yields a concrete finite
  `TM0.Machine` with undecidable halting problem (`exists_undecidable_finite_tm0`), from which we
  derive both the fixed-target undecidability theorem
  (`markov_word_problem_fixed_target_undecidable`) and the full word problem undecidability
  theorem for finitely presented associative systems (`markov_word_problem_undecidable`,
  `markov_presentedMonoid_word_problem_undecidable`).
-/

@[expose] public section

namespace SovietLean.Markov1947

open scoped Classical

/-! ### 1. Semi-Thue Systems, Thue Systems, and Finitely Presented Monoids (1947, § 1) -/

/-- A rewriting rule `lhs → rhs` (or defining relation `lhs ↔ rhs`) over an alphabet `α`. -/
structure Rule (α : Type*) where
  lhs : List α
  rhs : List α
  deriving DecidableEq, Repr

/-- A finite Semi-Thue (or Thue) system: a finite list of rewriting rules over `α`. -/
abbrev SemiThueSystem (α : Type*) := List (Rule α)

/-- A single directed Semi-Thue rewriting step `u ++ r.lhs ++ v ⟶ u ++ r.rhs ++ v`. -/
def Step {α : Type*} (S : SemiThueSystem α) (w₁ w₂ : List α) : Prop :=
  ∃ r ∈ S, ∃ u v : List α, w₁ = u ++ r.lhs ++ v ∧ w₂ = u ++ r.rhs ++ v

/-- Directed multi-step reachability in a Semi-Thue system. -/
def Reaches {α : Type*} (S : SemiThueSystem α) : List α → List α → Prop :=
  Relation.ReflTransGen (Step S)

/-- A single undirected (symmetric) Thue step: applying a rule either forward or backward. -/
def SymStep {α : Type*} (S : SemiThueSystem α) (w₁ w₂ : List α) : Prop :=
  Step S w₁ w₂ ∨ Step S w₂ w₁

/-- Thue / associative-system equivalence: reflexive-transitive closure of `SymStep S`. -/
def ThueEquiv {α : Type*} (S : SemiThueSystem α) : List α → List α → Prop :=
  Relation.ReflTransGen (SymStep S)

lemma symStep_symm {α : Type*} {S : SemiThueSystem α} {w₁ w₂ : List α}
    (h : SymStep S w₁ w₂) : SymStep S w₂ w₁ :=
  h.elim Or.inr Or.inl

private lemma thueEquiv_symm {α : Type*} {S : SemiThueSystem α} {w₁ w₂ : List α}
    (h : ThueEquiv S w₁ w₂) : ThueEquiv S w₂ w₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (symStep_symm hstep) ih

theorem thueEquiv_iff_eqvGen {α : Type*} (S : SemiThueSystem α) (w₁ w₂ : List α) :
    ThueEquiv S w₁ w₂ ↔ Relation.EqvGen (Step S) w₁ w₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hstep ih =>
      rcases hstep with hf | hb
      · exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hf)
      · exact Relation.EqvGen.trans _ _ _ ih
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hb))
  · intro h
    induction h with
    | rel _ _ hstep => exact Relation.ReflTransGen.single (Or.inl hstep)
    | refl _ => exact Relation.ReflTransGen.refl
    | symm _ _ _ ih => exact thueEquiv_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.ReflTransGen.trans ih₁ ih₂

theorem thueEquiv_equivalence {α : Type*} (S : SemiThueSystem α) :
    Equivalence (ThueEquiv S) where
  refl _ := Relation.ReflTransGen.refl
  symm h := thueEquiv_symm h
  trans h₁ h₂ := Relation.ReflTransGen.trans h₁ h₂

/-- The `Setoid` on `List α` induced by Thue equivalence `ThueEquiv S`. -/
def thueSetoid {α : Type*} (S : SemiThueSystem α) : Setoid (List α) where
  r := ThueEquiv S
  iseqv := thueEquiv_equivalence S

lemma step_append_left {α : Type*} {S : SemiThueSystem α} (p : List α) {w₁ w₂ : List α}
    (h : Step S w₁ w₂) : Step S (p ++ w₁) (p ++ w₂) := by
  rcases h with ⟨r, hr, u, v, rfl, rfl⟩
  refine ⟨r, hr, p ++ u, v, ?_, ?_⟩ <;> simp [List.append_assoc]

lemma step_append_right {α : Type*} {S : SemiThueSystem α} {w₁ w₂ : List α} (q : List α)
    (h : Step S w₁ w₂) : Step S (w₁ ++ q) (w₂ ++ q) := by
  rcases h with ⟨r, hr, u, v, rfl, rfl⟩
  refine ⟨r, hr, u, v ++ q, ?_, ?_⟩ <;> simp [List.append_assoc]

lemma step_context {α : Type*} {S : SemiThueSystem α} (p q : List α) {w₁ w₂ : List α}
    (h : Step S w₁ w₂) : Step S (p ++ w₁ ++ q) (p ++ w₂ ++ q) :=
  step_append_right q (step_append_left p h)

lemma reaches_append_left {α : Type*} {S : SemiThueSystem α} (p : List α) {w₁ w₂ : List α}
    (h : Reaches S w₁ w₂) : Reaches S (p ++ w₁) (p ++ w₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (step_append_left p hs)

lemma reaches_append_right {α : Type*} {S : SemiThueSystem α} {w₁ w₂ : List α} (q : List α)
    (h : Reaches S w₁ w₂) : Reaches S (w₁ ++ q) (w₂ ++ q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (step_append_right q hs)

lemma reaches_context {α : Type*} {S : SemiThueSystem α} (p q : List α) {w₁ w₂ : List α}
    (h : Reaches S w₁ w₂) : Reaches S (p ++ w₁ ++ q) (p ++ w₂ ++ q) :=
  reaches_append_right q (reaches_append_left p h)

lemma symStep_append_left {α : Type*} {S : SemiThueSystem α} (p : List α) {w₁ w₂ : List α}
    (h : SymStep S w₁ w₂) : SymStep S (p ++ w₁) (p ++ w₂) :=
  h.elim (fun hs => Or.inl (step_append_left p hs)) (fun hs => Or.inr (step_append_left p hs))

lemma symStep_append_right {α : Type*} {S : SemiThueSystem α} {w₁ w₂ : List α} (q : List α)
    (h : SymStep S w₁ w₂) : SymStep S (w₁ ++ q) (w₂ ++ q) :=
  h.elim (fun hs => Or.inl (step_append_right q hs)) (fun hs => Or.inr (step_append_right q hs))

lemma thueEquiv_append_left {α : Type*} {S : SemiThueSystem α} (p : List α) {w₁ w₂ : List α}
    (h : ThueEquiv S w₁ w₂) : ThueEquiv S (p ++ w₁) (p ++ w₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (symStep_append_left p hs)

lemma thueEquiv_append_right {α : Type*} {S : SemiThueSystem α} {w₁ w₂ : List α}
    (q : List α) (h : ThueEquiv S w₁ w₂) : ThueEquiv S (w₁ ++ q) (w₂ ++ q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (symStep_append_right q hs)

/-- `ThueEquiv S` is a two-sided monoid congruence on words over `α`. -/
theorem thueEquiv_congruence {α : Type*} {S : SemiThueSystem α} {u₁ u₂ v₁ v₂ : List α}
    (hu : ThueEquiv S u₁ u₂) (hv : ThueEquiv S v₁ v₂) :
    ThueEquiv S (u₁ ++ v₁) (u₂ ++ v₂) :=
  Relation.ReflTransGen.trans (thueEquiv_append_right v₁ hu) (thueEquiv_append_left u₂ hv)

/-- The finitely presented monoid (associative system) defined by a Thue system `S`. -/
def PresentedMonoid {α : Type*} (S : SemiThueSystem α) : Type _ :=
  Quotient (thueSetoid S)

/-- Canonical quotient map from words over `α` to `PresentedMonoid S`. -/
def PresentedMonoid.mk {α : Type*} (S : SemiThueSystem α) (w : List α) : PresentedMonoid S :=
  Quotient.mk (thueSetoid S) w

/-- Canonical generator embedding `α → PresentedMonoid S`. -/
def PresentedMonoid.of {α : Type*} (S : SemiThueSystem α) (a : α) : PresentedMonoid S :=
  PresentedMonoid.mk S [a]

instance {α : Type*} (S : SemiThueSystem α) : Monoid (PresentedMonoid S) where
  one := PresentedMonoid.mk S []
  mul := Quotient.lift₂ (fun u v => PresentedMonoid.mk S (u ++ v)) (fun _ _ _ _ hu hv =>
    Quotient.sound (thueEquiv_congruence hu hv))
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun u v w => ?_)
    change PresentedMonoid.mk S ((u ++ v) ++ w) = PresentedMonoid.mk S (u ++ (v ++ w))
    rw [List.append_assoc]
  one_mul a := by
    refine Quotient.inductionOn a (fun u => ?_)
    change PresentedMonoid.mk S ([] ++ u) = PresentedMonoid.mk S u
    simp
  mul_one a := by
    refine Quotient.inductionOn a (fun u => ?_)
    change PresentedMonoid.mk S (u ++ []) = PresentedMonoid.mk S u
    simp

theorem presentedMonoid_mk_eq_iff {α : Type*} (S : SemiThueSystem α) (u v : List α) :
    PresentedMonoid.mk S u = PresentedMonoid.mk S v ↔ ThueEquiv S u v :=
  Quotient.eq (r := thueSetoid S)

theorem presentedMonoid_mk_append {α : Type*} (S : SemiThueSystem α) (u v : List α) :
    PresentedMonoid.mk S (u ++ v) = PresentedMonoid.mk S u * PresentedMonoid.mk S v :=
  rfl

theorem presentedMonoid_mk_nil {α : Type*} (S : SemiThueSystem α) :
    PresentedMonoid.mk S [] = 1 :=
  rfl

theorem presentedMonoid_mk_map_prod {α : Type*} (S : SemiThueSystem α) (w : List α) :
    (w.map (PresentedMonoid.of S)).prod = PresentedMonoid.mk S w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih]
    change PresentedMonoid.mk S ([a] ++ t) = PresentedMonoid.mk S (a :: t)
    rfl

theorem presentedMonoid_rule_eq {α : Type*} (S : SemiThueSystem α) {r : Rule α} (hr : r ∈ S) :
    PresentedMonoid.mk S r.lhs = PresentedMonoid.mk S r.rhs := by
  rw [presentedMonoid_mk_eq_iff]
  refine Relation.ReflTransGen.single (Or.inl ⟨r, hr, [], [], ?_, ?_⟩) <;> simp

lemma map_prod_eq_of_thueEquiv {α M : Type*} [Monoid M] {S : SemiThueSystem α}
    (f : α → M) (hf : ∀ r ∈ S, (r.lhs.map f).prod = (r.rhs.map f).prod)
    {u v : List α} (h : ThueEquiv S u v) :
    (u.map f).prod = (v.map f).prod := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rw [ih]
    rcases hstep with ⟨r, hr, p, q, rfl, rfl⟩ | ⟨r, hr, p, q, rfl, rfl⟩
    · simp [List.map_append, List.prod_append, hf r hr]
    · simp [List.map_append, List.prod_append, hf r hr]

/-- Universal property of `PresentedMonoid S`: any map `f : α → M` respecting the relations of
`S` lifts to a monoid homomorphism `PresentedMonoid S →* M`. -/
def presentedMonoid_lift {α M : Type*} [Monoid M] (S : SemiThueSystem α)
    (f : α → M) (hf : ∀ r ∈ S, (r.lhs.map f).prod = (r.rhs.map f).prod) :
    PresentedMonoid S →* M where
  toFun := Quotient.lift (fun w => (w.map f).prod) (fun _ _ h =>
    map_prod_eq_of_thueEquiv f hf h)
  map_one' := by
    change (([] : List α).map f).prod = 1
    simp
  map_mul' a b := by
    refine Quotient.inductionOn₂ a b (fun u v => ?_)
    change ((u ++ v).map f).prod = (u.map f).prod * (v.map f).prod
    simp [List.map_append, List.prod_append]

theorem presentedMonoid_lift_mk {α M : Type*} [Monoid M] (S : SemiThueSystem α)
    (f : α → M) (hf : ∀ r ∈ S, (r.lhs.map f).prod = (r.rhs.map f).prod) (w : List α) :
    presentedMonoid_lift S f hf (PresentedMonoid.mk S w) = (w.map f).prod :=
  rfl

theorem presentedMonoid_lift_of {α M : Type*} [Monoid M] (S : SemiThueSystem α)
    (f : α → M) (hf : ∀ r ∈ S, (r.lhs.map f).prod = (r.rhs.map f).prod) (a : α) :
    presentedMonoid_lift S f hf (PresentedMonoid.of S a) = f a := by
  change ([a].map f).prod = f a
  simp

theorem presentedMonoid_lift_unique {α M : Type*} [Monoid M] (S : SemiThueSystem α)
    (f : α → M) (hf : ∀ r ∈ S, (r.lhs.map f).prod = (r.rhs.map f).prod)
    (g : PresentedMonoid S →* M) (hg : ∀ a, g (PresentedMonoid.of S a) = f a) :
    g = presentedMonoid_lift S f hf := by
  ext x
  refine Quotient.inductionOn x (fun w => ?_)
  change g (PresentedMonoid.mk S w) = (w.map f).prod
  rw [← presentedMonoid_mk_map_prod, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left (fun a _ => hg a)

/-- Bijective universal property of `PresentedMonoid S`: monoid homomorphisms out of
`PresentedMonoid S` correspond bijectively to relation-respecting generator maps `α → M`. -/
def presentedMonoid_liftEquiv {α M : Type*} [Monoid M] (S : SemiThueSystem α) :
    (PresentedMonoid S →* M) ≃
      {f : α → M // ∀ r ∈ S, (r.lhs.map f).prod = (r.rhs.map f).prod} where
  toFun g :=
    ⟨fun a => g (PresentedMonoid.of S a), fun r hr => by
      have h1 : (r.lhs.map (fun a => g (PresentedMonoid.of S a))).prod =
          g (PresentedMonoid.mk S r.lhs) := by
        rw [← presentedMonoid_mk_map_prod, map_list_prod, List.map_map]; rfl
      have h2 : (r.rhs.map (fun a => g (PresentedMonoid.of S a))).prod =
          g (PresentedMonoid.mk S r.rhs) := by
        rw [← presentedMonoid_mk_map_prod, map_list_prod, List.map_map]; rfl
      rw [h1, h2, presentedMonoid_rule_eq S hr]⟩
  invFun f := presentedMonoid_lift S f.1 f.2
  left_inv g := (presentedMonoid_lift_unique S _ _ g (fun _ => rfl)).symm
  right_inv f := by
    ext a
    exact presentedMonoid_lift_of S f.1 f.2 a

/-! ### 2. Post–Markov Symmetrization Lemma (1947, Key Bridge) -/

/-- **General Deterministic Symmetrization Lemma.**
If `R : β → β → Prop` is deterministic (`∀ x y z, R x y → R x z → y = z`) and `h` is terminal
(`∀ y, ¬ R h y`), then directed reachability to `h` coincides with undirected equivalence. -/
theorem deterministic_symmetrize_reaches_iff_eqvGen {β : Type*} (R : β → β → Prop)
    (hdet : ∀ x y z, R x y → R x z → y = z)
    (h : β) (hterm : ∀ y, ¬ R h y) (x : β) :
    Relation.ReflTransGen R x h ↔ Relation.EqvGen R x h := by
  constructor
  · intro hx
    clear hterm
    induction hx with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)
  · intro heqv
    have hiff : ∀ a b, Relation.EqvGen R a b →
        (Relation.ReflTransGen R a h ↔ Relation.ReflTransGen R b h) := by
      intro a b hab
      induction hab with
      | rel u v huv =>
        constructor
        · intro hu
          cases Relation.ReflTransGen.cases_head hu with
          | inl heq => subst heq; exact (hterm v huv).elim
          | inr hstep =>
            rcases hstep with ⟨z, huz, hzh⟩
            rw [hdet u v z huv huz]
            exact hzh
        · intro hv
          exact Relation.ReflTransGen.head huv hv
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (hiff x h heqv).mpr Relation.ReflTransGen.refl

/-- **Post–Markov Symmetrization Lemma for Semi-Thue Systems.**
If `Valid` is both forward- and backward-invariant under `Step S`, `Step S` is deterministic on
`Valid`, and `haltWord` is terminal, then for every `w ∈ Valid`, directed reachability to
`haltWord` is equivalent to undirected Thue equivalence to `haltWord`. -/
theorem semiThue_symmetrize_halt {α : Type*} (S : SemiThueSystem α)
    (Valid : List α → Prop) (haltWord : List α)
    (hinv : ∀ u v, Step S u v → (Valid u ↔ Valid v))
    (hdet : ∀ u, Valid u → ∀ v₁ v₂, Step S u v₁ → Step S u v₂ → v₁ = v₂)
    (hterm : ∀ v, ¬ Step S haltWord v)
    {w : List α} (hw : Valid w) :
    Reaches S w haltWord ↔ ThueEquiv S w haltWord := by
  rw [thueEquiv_iff_eqvGen]
  constructor
  · intro hr
    clear hterm
    induction hr with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)
  · intro heqv
    have hiff : ∀ a b, Relation.EqvGen (Step S) a b →
        (Valid a ↔ Valid b) ∧
          (Valid a → (Reaches S a haltWord ↔ Reaches S b haltWord)) := by
      intro a b hab
      induction hab with
      | rel u v huv =>
        refine ⟨hinv u v huv, fun hu => ?_⟩
        constructor
        · intro hru
          cases Relation.ReflTransGen.cases_head hru with
          | inl heq => subst heq; exact (hterm v huv).elim
          | inr hstep =>
            rcases hstep with ⟨z, huz, hzh⟩
            rw [hdet u hu v z huv huz]
            exact hzh
        · intro hrv
          exact Relation.ReflTransGen.head huv hrv
      | refl _ => exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
      | symm _ _ _ ih =>
        exact ⟨ih.1.symm, fun hb => (ih.2 (ih.1.mpr hb)).symm⟩
      | trans _ _ _ _ _ ih₁ ih₂ =>
        exact ⟨ih₁.1.trans ih₂.1, fun ha => (ih₁.2 ha).trans (ih₂.2 (ih₁.1.mp ha))⟩
    exact ((hiff w haltWord heqv).2 hw).mpr Relation.ReflTransGen.refl

/-! ### 3. Encoding Single-Tape Turing Machines (`Turing.TM0`) into Finite Thue Systems (§ 2) -/

/-- Control states in the Post–Markov Thue system simulating a `Turing.TM0.Machine Γ Λ`:
`run q` simulates TM state `q`; `eraseL` and `eraseR` clean up the tape upon halting so every
halting configuration collapses to the single canonical word `[⊢, eraseR, ⊣]`. -/
inductive Control (Λ : Type*) where
  | run (q : Λ)
  | eraseL
  | eraseR
  deriving DecidableEq, Repr

/-- The extended finite alphabet `TMAlpha Γ Λ` of the simulating Thue system:
tape symbols `sym a`, control symbols `ctrl c`, and left/right boundary markers `⊢, ⊣`. -/
inductive TMAlpha (Γ Λ : Type*) where
  | sym (a : Γ)
  | ctrl (c : Control Λ)
  | leftEnd
  | rightEnd
  deriving DecidableEq, Repr

/-- Equivalence `Control Λ ≃ Λ ⊕ Bool`, giving `Fintype` and `Primcodable` instances. -/
def controlEquiv (Λ : Type*) : Control Λ ≃ Λ ⊕ Bool where
  toFun
    | .run q => Sum.inl q
    | .eraseL => Sum.inr false
    | .eraseR => Sum.inr true
  invFun
    | Sum.inl q => .run q
    | Sum.inr false => .eraseL
    | Sum.inr true => .eraseR
  left_inv c := by cases c <;> rfl
  right_inv x := by
    rcases x with q | b
    · rfl
    · cases b <;> rfl

/-- Equivalence `TMAlpha Γ Λ ≃ (Γ ⊕ Control Λ) ⊕ Bool`, giving `Fintype` and `Primcodable`. -/
def tmAlphaEquiv (Γ Λ : Type*) : TMAlpha Γ Λ ≃ (Γ ⊕ Control Λ) ⊕ Bool where
  toFun
    | .sym a => Sum.inl (Sum.inl a)
    | .ctrl c => Sum.inl (Sum.inr c)
    | .leftEnd => Sum.inr false
    | .rightEnd => Sum.inr true
  invFun
    | Sum.inl (Sum.inl a) => .sym a
    | Sum.inl (Sum.inr c) => .ctrl c
    | Sum.inr false => .leftEnd
    | Sum.inr true => .rightEnd
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (a | c) | b
    · rfl
    · rfl
    · cases b <;> rfl

instance {Λ : Type*} [Fintype Λ] : Fintype (Control Λ) :=
  Fintype.ofEquiv (Λ ⊕ Bool) (controlEquiv Λ).symm

instance {Γ Λ : Type*} [Fintype Γ] [Fintype Λ] : Fintype (TMAlpha Γ Λ) :=
  Fintype.ofEquiv ((Γ ⊕ Control Λ) ⊕ Bool) (tmAlphaEquiv Γ Λ).symm

instance {Λ : Type*} [Primcodable Λ] : Primcodable (Control Λ) :=
  Primcodable.ofEquiv (Λ ⊕ Bool) (controlEquiv Λ)

instance {Γ Λ : Type*} [Primcodable Γ] [Primcodable Λ] : Primcodable (TMAlpha Γ Λ) :=
  Primcodable.ofEquiv ((Γ ⊕ Control Λ) ⊕ Bool) (tmAlphaEquiv Γ Λ)

/-- Predicate testing whether a letter is a tape symbol `.sym a`. -/
def isTapeSym {Γ Λ : Type*} : TMAlpha Γ Λ → Prop
  | .sym _ => True
  | _ => False

/-- A word is valid iff it has the form `[⊢] ++ L ++ [ctrl c] ++ R ++ [⊣]` where every letter
in `L` and `R` is a tape symbol `.sym a`. -/
def ValidWord {Γ Λ : Type*} (w : List (TMAlpha Γ Λ)) : Prop :=
  ∃ (L R : List Γ) (c : Control Λ),
    w = [.leftEnd] ++ L.map .sym ++ [.ctrl c] ++ R.map .sym ++ [.rightEnd]

/-- Canonical halting word `[⊢, eraseR, ⊣]` to which every halting computation collapses. -/
def haltWord (Γ Λ : Type*) : List (TMAlpha Γ Λ) :=
  [.leftEnd, .ctrl .eraseR, .rightEnd]

/-- Encode a concrete TM0 tape presentation `(q, L, a, R)` (where `L` is the left tape nearest
the head first, `a` is the scanned symbol, and `R` is the right tape) as a word. -/
def encodeRaw {Γ Λ : Type*} (q : Λ) (L : List Γ) (a : Γ) (R : List Γ) :
    List (TMAlpha Γ Λ) :=
  [.leftEnd] ++ L.reverse.map .sym ++ [.ctrl (.run q), .sym a] ++ R.map .sym ++ [.rightEnd]

/-- Encode an initial input word `l : List Γ` for `Turing.TM0.init l`. -/
def encodeInit {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] (l : List Γ) : List (TMAlpha Γ Λ) :=
  encodeRaw default [] l.headI l.tail

/-- Decode a concrete tuple `(q, L, a, R)` to the corresponding `Turing.TM0.Cfg Γ Λ`. -/
def decodeCfg {Γ Λ : Type*} [Inhabited Γ] (q : Λ) (L : List Γ) (a : Γ) (R : List Γ) :
    Turing.TM0.Cfg Γ Λ :=
  ⟨q, ⟨a, Turing.ListBlank.mk L, Turing.ListBlank.mk R⟩⟩

lemma validWord_encodeRaw {Γ Λ : Type*} (q : Λ) (L : List Γ) (a : Γ) (R : List Γ) :
    ValidWord (encodeRaw q L a R) := by
  refine ⟨L.reverse, a :: R, .run q, ?_⟩
  simp [encodeRaw, List.append_assoc]

lemma validWord_encodeInit {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] (l : List Γ) :
    ValidWord (encodeInit (Λ := Λ) l) :=
  validWord_encodeRaw default [] l.headI l.tail

lemma validWord_haltWord (Γ Λ : Type*) : ValidWord (haltWord Γ Λ) :=
  ⟨[], [], .eraseR, by simp [haltWord]⟩

lemma decodeCfg_init {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] (l : List Γ) :
    decodeCfg (Λ := Λ) default [] l.headI l.tail = Turing.TM0.init l := by
  cases l with
  | nil =>
    change (⟨default, ⟨default, Turing.ListBlank.mk [], Turing.ListBlank.mk []⟩⟩ :
      Turing.TM0.Cfg Γ Λ) = ⟨default, Turing.Tape.mk₁ []⟩
    rfl
  | cons a t =>
    change (⟨default, ⟨a, Turing.ListBlank.mk [], Turing.ListBlank.mk t⟩⟩ :
      Turing.TM0.Cfg Γ Λ) = ⟨default, Turing.Tape.mk₁ (a :: t)⟩
    rfl

/-- Rules generated for a single `(q, a)` entry of `M : Turing.TM0.Machine Γ Λ`. -/
noncomputable def tmRulesFor {Γ Λ : Type*} [Fintype Γ] [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (q : Λ) (a : Γ) : List (Rule (TMAlpha Γ Λ)) :=
  match M q a with
  | none =>
    [⟨[.ctrl (.run q), .sym a], [.ctrl .eraseL]⟩]
  | some (q', .write b) =>
    [⟨[.ctrl (.run q), .sym a], [.ctrl (.run q'), .sym b]⟩]
  | some (q', .move .right) =>
    ((Finset.univ : Finset Γ).toList.map fun c =>
      ⟨[.ctrl (.run q), .sym a, .sym c], [.sym a, .ctrl (.run q'), .sym c]⟩) ++
    [⟨[.ctrl (.run q), .sym a, .rightEnd],
      [.sym a, .ctrl (.run q'), .sym default, .rightEnd]⟩]
  | some (q', .move .left) =>
    ((Finset.univ : Finset Γ).toList.map fun c =>
      ⟨[.sym c, .ctrl (.run q), .sym a], [.ctrl (.run q'), .sym c, .sym a]⟩) ++
    [⟨[.leftEnd, .ctrl (.run q), .sym a],
      [.leftEnd, .ctrl (.run q'), .sym default, .sym a]⟩]

/-- Cleanup rules erasing all tape symbols to the left and then to the right after halting. -/
noncomputable def cleanupRules (Γ Λ : Type*) [Fintype Γ] : List (Rule (TMAlpha Γ Λ)) :=
  ((Finset.univ : Finset Γ).toList.map fun c =>
    ⟨[.sym c, .ctrl .eraseL], [.ctrl .eraseL]⟩) ++
  [⟨[.leftEnd, .ctrl .eraseL], [.leftEnd, .ctrl .eraseR]⟩] ++
  ((Finset.univ : Finset Γ).toList.map fun c =>
    ⟨[.ctrl .eraseR, .sym c], [.ctrl .eraseR]⟩)

/-- **Post–Markov Finite Thue System `tmToThue M`** simulating a finite `Turing.TM0.Machine`. -/
noncomputable def tmToThue {Γ Λ : Type*} [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) : SemiThueSystem (TMAlpha Γ Λ) :=
  ((Finset.univ : Finset (Λ × Γ)).toList.flatMap fun p => tmRulesFor M p.1 p.2) ++
  cleanupRules Γ Λ

/-- Predicate characterizing the exact shape of every rule in `tmToThue M`, used to prove
both forward/backward `ValidWord` invariance and determinism cleanly. -/
private inductive IsTMRule {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) : Rule (TMAlpha Γ Λ) → Prop
  | halt (q : Λ) (a : Γ) (h : M q a = none) :
      IsTMRule M ⟨[.ctrl (.run q), .sym a], [.ctrl .eraseL]⟩
  | write (q q' : Λ) (a b : Γ) (h : M q a = some (q', .write b)) :
      IsTMRule M ⟨[.ctrl (.run q), .sym a], [.ctrl (.run q'), .sym b]⟩
  | moveRightSym (q q' : Λ) (a c : Γ) (h : M q a = some (q', .move .right)) :
      IsTMRule M ⟨[.ctrl (.run q), .sym a, .sym c], [.sym a, .ctrl (.run q'), .sym c]⟩
  | moveRightEnd (q q' : Λ) (a : Γ) (h : M q a = some (q', .move .right)) :
      IsTMRule M ⟨[.ctrl (.run q), .sym a, .rightEnd],
        [.sym a, .ctrl (.run q'), .sym default, .rightEnd]⟩
  | moveLeftSym (q q' : Λ) (a c : Γ) (h : M q a = some (q', .move .left)) :
      IsTMRule M ⟨[.sym c, .ctrl (.run q), .sym a], [.ctrl (.run q'), .sym c, .sym a]⟩
  | moveLeftEnd (q q' : Λ) (a : Γ) (h : M q a = some (q', .move .left)) :
      IsTMRule M ⟨[.leftEnd, .ctrl (.run q), .sym a],
        [.leftEnd, .ctrl (.run q'), .sym default, .sym a]⟩
  | eraseLSym (c : Γ) :
      IsTMRule M ⟨[.sym c, .ctrl .eraseL], [.ctrl .eraseL]⟩
  | eraseLEnd :
      IsTMRule M ⟨[.leftEnd, .ctrl .eraseL], [.leftEnd, .ctrl .eraseR]⟩
  | eraseRSym (c : Γ) :
      IsTMRule M ⟨[.ctrl .eraseR, .sym c], [.ctrl .eraseR]⟩

private lemma mem_tmToThue_iff {Γ Λ : Type*} [Fintype Γ] [Fintype Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) (r : Rule (TMAlpha Γ Λ)) :
    r ∈ tmToThue M ↔ IsTMRule M r := by
  constructor
  · intro hr
    simp only [tmToThue, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      true_and, Prod.exists] at hr
    rcases hr with ⟨q, a, hqa⟩ | hclean
    · unfold tmRulesFor at hqa
      cases hM : M q a with
      | none =>
        rw [hM] at hqa
        simp only [List.mem_singleton] at hqa
        subst hqa
        exact IsTMRule.halt q a hM
      | some val =>
        rcases val with ⟨q', stmt⟩
        cases stmt with
        | write b =>
          rw [hM] at hqa
          simp only [List.mem_singleton] at hqa
          subst hqa
          exact IsTMRule.write q q' a b hM
        | move d =>
          cases d with
          | right =>
            rw [hM] at hqa
            simp only [List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
              true_and, List.mem_singleton] at hqa
            rcases hqa with ⟨c, rfl⟩ | rfl
            · exact IsTMRule.moveRightSym q q' a c hM
            · exact IsTMRule.moveRightEnd q q' a hM
          | left =>
            rw [hM] at hqa
            simp only [List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
              true_and, List.mem_singleton] at hqa
            rcases hqa with ⟨c, rfl⟩ | rfl
            · exact IsTMRule.moveLeftSym q q' a c hM
            · exact IsTMRule.moveLeftEnd q q' a hM
    · simp only [cleanupRules, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and, List.mem_singleton] at hclean
      rcases hclean with (⟨c, rfl⟩ | rfl) | ⟨c, rfl⟩
      · exact IsTMRule.eraseLSym c
      · exact IsTMRule.eraseLEnd
      · exact IsTMRule.eraseRSym c
  · intro hr
    simp only [tmToThue, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      true_and, Prod.exists, cleanupRules, List.mem_map, List.mem_singleton]
    cases hr with
    | halt q a h =>
      left; exact ⟨q, a, by simp [tmRulesFor, h]⟩
    | write q q' a b h =>
      left; exact ⟨q, a, by simp [tmRulesFor, h]⟩
    | moveRightSym q q' a c h =>
      left; exact ⟨q, a, by simp [tmRulesFor, h]⟩
    | moveRightEnd q q' a h =>
      left; exact ⟨q, a, by simp [tmRulesFor, h]⟩
    | moveLeftSym q q' a c h =>
      left; exact ⟨q, a, by simp [tmRulesFor, h]⟩
    | moveLeftEnd q q' a h =>
      left; exact ⟨q, a, by simp [tmRulesFor, h]⟩
    | eraseLSym c =>
      right; left; left; exact ⟨c, rfl⟩
    | eraseLEnd =>
      right; left; right; rfl
    | eraseRSym c =>
      right; right; exact ⟨c, rfl⟩

/-! #### Structural helpers for splitting `ValidWord` decompositions -/

private lemma sym_map_inj {Γ Λ : Type*} : Function.Injective (@TMAlpha.sym Γ Λ) := by
  intro a b h; cases h; rfl

private lemma not_mem_map_sym_ctrl {Γ Λ : Type*} (L : List Γ) (c : Control Λ) :
    TMAlpha.ctrl c ∉ L.map .sym := by
  simp

private lemma not_mem_map_sym_leftEnd {Γ Λ : Type*} (L : List Γ) :
    (TMAlpha.leftEnd : TMAlpha Γ Λ) ∉ L.map .sym := by
  simp

private lemma not_mem_map_sym_rightEnd {Γ Λ : Type*} (L : List Γ) :
    (TMAlpha.rightEnd : TMAlpha Γ Λ) ∉ L.map .sym := by
  simp

/-- Uniqueness of splitting a list around a marker that does not occur in either prefix. -/
private lemma list_split_unique {α : Type*} {x : α} {a₁ b₁ a₂ b₂ : List α}
    (h : a₁ ++ x :: b₁ = a₂ ++ x :: b₂) (hx₁ : x ∉ a₁) (hx₂ : x ∉ a₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.2⟩
    | cons y t₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact (hx₂ (h.1 ▸ List.mem_cons_self)).elim
  | cons y t₁ ih =>
    cases a₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact (hx₁ (h.1.symm ▸ List.mem_cons_self)).elim
    | cons z t₂ =>
      simp only [List.cons_append, List.cons.injEq] at h
      have ⟨ht, hb⟩ := ih h.2 (fun hm => hx₁ (List.mem_cons_of_mem _ hm))
        (fun hm => hx₂ (List.mem_cons_of_mem _ hm))
      exact ⟨by rw [h.1, ht], hb⟩

/-- Uniqueness of the unique control symbol position in a `ValidWord`. -/
private lemma validWord_ctrl_split {Γ Λ : Type*} {L R : List Γ} {c c' : Control Λ}
    {p q : List (TMAlpha Γ Λ)}
    (h : p ++ .ctrl c' :: q = [.leftEnd] ++ L.map .sym ++ [.ctrl c] ++ R.map .sym ++ [.rightEnd])
    (hp : ∀ d, .ctrl d ∉ p) :
    p = [.leftEnd] ++ L.map .sym ∧ c' = c ∧ q = R.map .sym ++ [.rightEnd] := by
  have h1 : p ++ .ctrl c' :: q =
      ([.leftEnd] ++ L.map .sym) ++ .ctrl c :: (R.map .sym ++ [.rightEnd]) := by
    simpa [List.append_assoc] using h
  -- First show `c' = c` by membership in the RHS
  have hmem : (TMAlpha.ctrl c' : TMAlpha Γ Λ) ∈
      ([TMAlpha.leftEnd] ++ L.map TMAlpha.sym) ++
        TMAlpha.ctrl c :: (R.map TMAlpha.sym ++ [TMAlpha.rightEnd]) := by
    rw [← h1]; simp
  have hceq : c' = c := by
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      reduceCtorEq, false_or, or_false, and_false, exists_false, TMAlpha.ctrl.injEq] at hmem
    exact hmem
  subst hceq
  have hnot : (TMAlpha.ctrl c' : TMAlpha Γ Λ) ∉
      ([TMAlpha.leftEnd] ++ L.map TMAlpha.sym : List (TMAlpha Γ Λ)) := by simp
  have ⟨hp', hq'⟩ := list_split_unique h1 (hp c') hnot
  exact ⟨hp', rfl, hq'⟩

/-- If `a ++ b = L.map .sym`, then `a` and `b` are themselves maps of `.sym`. -/
private lemma eq_map_sym_of_append {Γ Λ : Type*} {a b : List (TMAlpha Γ Λ)} {L : List Γ}
    (h : a ++ b = L.map .sym) :
    ∃ A B : List Γ, a = A.map .sym ∧ b = B.map .sym ∧ L = A ++ B := by
  induction a generalizing L with
  | nil => exact ⟨[], L, rfl, by simpa using h, rfl⟩
  | cons x t ih =>
    cases L with
    | nil => simp at h
    | cons g L' =>
      simp only [List.cons_append, List.map_cons, List.cons.injEq] at h
      rcases ih h.2 with ⟨A, B, rfl, rfl, rfl⟩
      exact ⟨g :: A, B, by simp [h.1], rfl, rfl⟩

/-- Decomposition lemma when a subword `[.ctrl c']` occurs inside a `ValidWord`. -/
private lemma validWord_match_ctrl {Γ Λ : Type*} {L R : List Γ} {c c' : Control Λ}
    {u pre post v : List (TMAlpha Γ Λ)}
    (h : u ++ (pre ++ [.ctrl c'] ++ post) ++ v =
      [.leftEnd] ++ L.map .sym ++ [.ctrl c] ++ R.map .sym ++ [.rightEnd])
    (hu_ctrl : ∀ d, .ctrl d ∉ u) (hpre_ctrl : ∀ d, .ctrl d ∉ pre) :
    u ++ pre = [.leftEnd] ++ L.map .sym ∧ c' = c ∧ post ++ v = R.map .sym ++ [.rightEnd] := by
  have h1 : (u ++ pre) ++ .ctrl c' :: (post ++ v) =
      [.leftEnd] ++ L.map .sym ++ [.ctrl c] ++ R.map .sym ++ [.rightEnd] := by
    simpa [List.append_assoc] using h
  refine validWord_ctrl_split h1 (fun d hm => ?_)
  rcases List.mem_append.mp hm with hmu | hmp
  · exact hu_ctrl d hmu
  · exact hpre_ctrl d hmp

private lemma list_append_eq_of_eq_valid_left_nil {Γ Λ : Type*} {u : List (TMAlpha Γ Λ)}
    {L : List Γ} (h : u = [.leftEnd] ++ L.map .sym) :
    ∃ L' : List Γ, u = [.leftEnd] ++ L'.map .sym := ⟨L, h⟩

private lemma split_left_sym {Γ Λ : Type*} {u : List (TMAlpha Γ Λ)} {a : Γ} {L : List Γ}
    (h : u ++ [.sym a] = [.leftEnd] ++ L.map .sym) :
    ∃ L' : List Γ, u = [.leftEnd] ++ L'.map .sym ∧ L = L' ++ [a] := by
  cases u with
  | nil =>
    simp at h
  | cons x t =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    rcases eq_map_sym_of_append h.2 with ⟨A, B, rfl, hB, rfl⟩
    cases B with
    | nil => simp at hB
    | cons b B' =>
      simp only [List.map_cons, List.cons.injEq, TMAlpha.sym.injEq] at hB
      rcases hB with ⟨rfl, hB'⟩
      have hB'' : B' = [] := by simpa using hB'.symm
      subst hB''
      exact ⟨A, by simp [h.1], rfl⟩

private lemma split_left_end {Γ Λ : Type*} {u : List (TMAlpha Γ Λ)} {L : List Γ}
    (h : u ++ [.leftEnd] = [.leftEnd] ++ L.map .sym) :
    u = [] ∧ L = [] := by
  cases u with
  | nil =>
    simp only [List.nil_append, List.singleton_append, List.cons.injEq, true_and] at h
    have : L.map (@TMAlpha.sym Γ Λ) = [] := h.symm
    exact ⟨rfl, by simpa using this⟩
  | cons x t =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    have hmem : (TMAlpha.leftEnd : TMAlpha Γ Λ) ∈ L.map .sym := by
      rw [← h.2]; simp
    exact (not_mem_map_sym_leftEnd L hmem).elim

private lemma split_right_sym {Γ Λ : Type*} {v : List (TMAlpha Γ Λ)} {a : Γ} {R : List Γ}
    (h : [.sym a] ++ v = R.map .sym ++ [.rightEnd]) :
    ∃ R' : List Γ, v = R'.map .sym ++ [.rightEnd] ∧ R = a :: R' := by
  cases R with
  | nil => simp at h
  | cons r R' =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq, TMAlpha.sym.injEq] at h
    exact ⟨R', h.2, by rw [h.1]⟩

private lemma split_right_sym2 {Γ Λ : Type*} {v : List (TMAlpha Γ Λ)} {a c : Γ} {R : List Γ}
    (h : [.sym a, .sym c] ++ v = R.map .sym ++ [.rightEnd]) :
    ∃ R' : List Γ, v = R'.map .sym ++ [.rightEnd] ∧ R = a :: c :: R' := by
  have h1 : [.sym a] ++ ([.sym c] ++ v) = R.map .sym ++ [.rightEnd] := by
    simpa [List.append_assoc] using h
  rcases split_right_sym h1 with ⟨R₁, hR₁, rfl⟩
  rcases split_right_sym hR₁ with ⟨R₂, hR₂, rfl⟩
  exact ⟨R₂, hR₂, rfl⟩

private lemma split_right_sym_end {Γ Λ : Type*} {v : List (TMAlpha Γ Λ)} {a : Γ} {R : List Γ}
    (h : [.sym a, .rightEnd] ++ v = R.map .sym ++ [.rightEnd]) :
    v = [] ∧ R = [a] := by
  have h1 : [.sym a] ++ ([.rightEnd] ++ v) = R.map .sym ++ [.rightEnd] := by
    simpa [List.append_assoc] using h
  rcases split_right_sym h1 with ⟨R₁, hR₁, rfl⟩
  cases R₁ with
  | nil =>
    simp only [List.singleton_append, List.map_nil, List.nil_append, List.cons.injEq,
      true_and] at hR₁
    exact ⟨hR₁, rfl⟩
  | cons r R₂ =>
    simp at hR₁

/-- A word `u ++ r.lhs ++ v` equals a `ValidWord` implies `u` has no control symbols. -/
private lemma no_ctrl_of_valid_subword {Γ Λ : Type*} {u lhs v : List (TMAlpha Γ Λ)}
    {L R : List Γ} {c c' : Control Λ}
    (h : u ++ lhs ++ v = [.leftEnd] ++ L.map .sym ++ [.ctrl c] ++ R.map .sym ++ [.rightEnd])
    (hlhs : .ctrl c' ∈ lhs) :
    (∀ d, .ctrl d ∉ u) ∧ (∀ d, .ctrl d ∉ v) := by
  let isCtrl : TMAlpha Γ Λ → Bool := fun x => match x with | .ctrl _ => true | _ => false
  have hcount := congrArg (List.countP isCtrl) h
  simp only [List.countP_append, List.countP_cons, List.countP_nil, List.countP_map] at hcount
  have hL : List.countP (isCtrl ∘ @TMAlpha.sym Γ Λ) L = 0 := by
    rw [List.countP_eq_zero]; intro a _; simp [isCtrl]
  have hR : List.countP (isCtrl ∘ @TMAlpha.sym Γ Λ) R = 0 := by
    rw [List.countP_eq_zero]; intro a _; simp [isCtrl]
  have hleft : isCtrl (.leftEnd : TMAlpha Γ Λ) = false := rfl
  have hright : isCtrl (.rightEnd : TMAlpha Γ Λ) = false := rfl
  have hctrl : isCtrl (.ctrl c : TMAlpha Γ Λ) = true := rfl
  have hlhs_pos : 1 ≤ List.countP isCtrl lhs := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, List.countP_eq_zero]
    push Not
    exact ⟨.ctrl c', hlhs, rfl⟩
  simp only [hL, hR, hleft, hright, hctrl, Bool.false_eq_true, ↓reduceIte, add_zero,
    zero_add] at hcount
  have hu0 : List.countP isCtrl u = 0 := by omega
  have hv0 : List.countP isCtrl v = 0 := by omega
  constructor
  · intro d hd
    have := (List.countP_eq_zero.mp hu0) (.ctrl d) hd
    simp [isCtrl] at this
  · intro d hd
    have := (List.countP_eq_zero.mp hv0) (.ctrl d) hd
    simp [isCtrl] at this

private lemma isTMRule_has_ctrl_lhs {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    {M : Turing.TM0.Machine Γ Λ} {r : Rule (TMAlpha Γ Λ)} (hr : IsTMRule M r) :
    ∃ c : Control Λ, .ctrl c ∈ r.lhs := by
  cases hr with
  | halt q _ _ | write q _ _ _ _ | moveRightSym q _ _ _ _ | moveRightEnd q _ _ _
  | moveLeftSym q _ _ _ _ | moveLeftEnd q _ _ _ =>
    exact ⟨.run q, by simp⟩
  | eraseLSym _ | eraseLEnd => exact ⟨.eraseL, by simp⟩
  | eraseRSym _ => exact ⟨.eraseR, by simp⟩

private lemma isTMRule_has_ctrl_rhs {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    {M : Turing.TM0.Machine Γ Λ} {r : Rule (TMAlpha Γ Λ)} (hr : IsTMRule M r) :
    ∃ c : Control Λ, .ctrl c ∈ r.rhs := by
  cases hr with
  | write _ q' _ _ _ | moveRightSym _ q' _ _ _ | moveRightEnd _ q' _ _
  | moveLeftSym _ q' _ _ _ | moveLeftEnd _ q' _ _ =>
    exact ⟨.run q', by simp⟩
  | halt _ _ _ | eraseLSym _ => exact ⟨.eraseL, by simp⟩
  | eraseLEnd | eraseRSym _ => exact ⟨.eraseR, by simp⟩

/-- Every rule of `tmToThue M` preserves `ValidWord` forward. -/
private lemma isTMRule_preserves_valid_fwd {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    {M : Turing.TM0.Machine Γ Λ} {r : Rule (TMAlpha Γ Λ)} (hr : IsTMRule M r)
    {u v : List (TMAlpha Γ Λ)} (h : ValidWord (u ++ r.lhs ++ v)) :
    ValidWord (u ++ r.rhs ++ v) := by
  rcases h with ⟨L, R, c, hEq⟩
  rcases isTMRule_has_ctrl_lhs hr with ⟨c', hc'⟩
  have ⟨hu_ctrl, _⟩ := no_ctrl_of_valid_subword hEq hc'
  cases hr with
  | halt q a _ =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q)
      (u := u) (v := v) (pre := []) (post := [.sym a])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    rcases split_right_sym hv with ⟨R', hR', _⟩
    refine ⟨L, R', .eraseL, ?_⟩
    simp only [List.append_nil] at hu
    rw [hu, hR']; simp [List.append_assoc]
  | write q q' a b _ =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q)
      (u := u) (v := v) (pre := []) (post := [.sym a])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    rcases split_right_sym hv with ⟨R', hR', _⟩
    refine ⟨L, b :: R', .run q', ?_⟩
    simp only [List.append_nil] at hu
    rw [hu, hR']; simp [List.append_assoc]
  | moveRightSym q q' a sym_c _ =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q)
      (u := u) (v := v) (pre := []) (post := [.sym a, .sym sym_c])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    rcases split_right_sym2 hv with ⟨R', hR', _⟩
    refine ⟨L ++ [a], sym_c :: R', .run q', ?_⟩
    simp only [List.append_nil] at hu
    rw [hu, hR']; simp [List.append_assoc]
  | moveRightEnd q q' a _ =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q)
      (u := u) (v := v) (pre := []) (post := [.sym a, .rightEnd])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    rcases split_right_sym_end hv with ⟨rfl, _⟩
    refine ⟨L ++ [a], [default], .run q', ?_⟩
    simp only [List.append_nil] at hu
    rw [hu]; simp [List.append_assoc]
  | moveLeftSym q q' a sym_c _ =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q)
      (u := u) (v := v) (pre := [.sym sym_c]) (post := [.sym a])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    rcases split_left_sym hu with ⟨L', hL', _⟩
    rcases split_right_sym hv with ⟨R', hR', _⟩
    refine ⟨L', sym_c :: a :: R', .run q', ?_⟩
    rw [hL', hR']; simp [List.append_assoc]
  | moveLeftEnd q q' a _ =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q)
      (u := u) (v := v) (pre := [.leftEnd]) (post := [.sym a])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    rcases split_left_end hu with ⟨rfl, _⟩
    rcases split_right_sym hv with ⟨R', hR', _⟩
    refine ⟨[], default :: a :: R', .run q', ?_⟩
    rw [hR']; simp
  | eraseLSym sym_c =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .eraseL)
      (u := u) (v := v) (pre := [.sym sym_c]) (post := [])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    rcases split_left_sym hu with ⟨L', hL', _⟩
    refine ⟨L', R, .eraseL, ?_⟩
    simp only [List.nil_append] at hv
    rw [hL', hv]; simp [List.append_assoc]
  | eraseLEnd =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .eraseL)
      (u := u) (v := v) (pre := [.leftEnd]) (post := [])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    rcases split_left_end hu with ⟨rfl, _⟩
    refine ⟨[], R, .eraseR, ?_⟩
    simp only [List.nil_append] at hv
    rw [hv]; simp
  | eraseRSym sym_c =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .eraseR)
      (u := u) (v := v) (pre := []) (post := [.sym sym_c])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    rcases split_right_sym hv with ⟨R', hR', _⟩
    refine ⟨L, R', .eraseR, ?_⟩
    simp only [List.append_nil] at hu
    rw [hu, hR']; simp [List.append_assoc]

/-- Every rule of `tmToThue M` also preserves `ValidWord` backward. -/
private lemma isTMRule_preserves_valid_bwd {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    {M : Turing.TM0.Machine Γ Λ} {r : Rule (TMAlpha Γ Λ)} (hr : IsTMRule M r)
    {u v : List (TMAlpha Γ Λ)} (h : ValidWord (u ++ r.rhs ++ v)) :
    ValidWord (u ++ r.lhs ++ v) := by
  rcases h with ⟨L, R, c, hEq⟩
  rcases isTMRule_has_ctrl_rhs hr with ⟨c', hc'⟩
  have ⟨hu_ctrl, _⟩ := no_ctrl_of_valid_subword hEq hc'
  cases hr with
  | halt q a _ =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .eraseL)
      (u := u) (v := v) (pre := []) (post := [])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    refine ⟨L, a :: R, .run q, ?_⟩
    simp only [List.append_nil] at hu; simp only [List.nil_append] at hv
    rw [hu, hv]; simp [List.append_assoc]
  | write q q' a b _ =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q')
      (u := u) (v := v) (pre := []) (post := [.sym b])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    rcases split_right_sym hv with ⟨R', hR', _⟩
    refine ⟨L, a :: R', .run q, ?_⟩
    simp only [List.append_nil] at hu
    rw [hu, hR']; simp [List.append_assoc]
  | moveRightSym q q' a sym_c _ =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q')
      (u := u) (v := v) (pre := [.sym a]) (post := [.sym sym_c])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    rcases split_left_sym hu with ⟨L', hL', _⟩
    rcases split_right_sym hv with ⟨R', hR', _⟩
    refine ⟨L', a :: sym_c :: R', .run q, ?_⟩
    rw [hL', hR']; simp [List.append_assoc]
  | moveRightEnd q q' a _ =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q')
      (u := u) (v := v) (pre := [.sym a]) (post := [.sym default, .rightEnd])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    rcases split_left_sym hu with ⟨L', hL', _⟩
    rcases split_right_sym_end hv with ⟨rfl, _⟩
    refine ⟨L', [a], .run q, ?_⟩
    rw [hL']; simp [List.append_assoc]
  | moveLeftSym q q' a sym_c _ =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q')
      (u := u) (v := v) (pre := []) (post := [.sym sym_c, .sym a])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    rcases split_right_sym2 hv with ⟨R', hR', _⟩
    refine ⟨L ++ [sym_c], a :: R', .run q, ?_⟩
    simp only [List.append_nil] at hu
    rw [hu, hR']; simp [List.append_assoc]
  | moveLeftEnd q q' a _ =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q')
      (u := u) (v := v) (pre := [.leftEnd]) (post := [.sym default, .sym a])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    rcases split_left_end hu with ⟨rfl, _⟩
    rcases split_right_sym2 hv with ⟨R', hR', _⟩
    refine ⟨[], a :: R', .run q, ?_⟩
    rw [hR']; simp
  | eraseLSym sym_c =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .eraseL)
      (u := u) (v := v) (pre := []) (post := [])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    refine ⟨L ++ [sym_c], R, .eraseL, ?_⟩
    simp only [List.append_nil] at hu; simp only [List.nil_append] at hv
    rw [hu, hv]; simp [List.append_assoc]
  | eraseLEnd =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .eraseR)
      (u := u) (v := v) (pre := [.leftEnd]) (post := [])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    rcases split_left_end hu with ⟨rfl, _⟩
    refine ⟨[], R, .eraseL, ?_⟩
    simp only [List.nil_append] at hv
    rw [hv]; simp
  | eraseRSym sym_c =>
    have ⟨hu, _, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .eraseR)
      (u := u) (v := v) (pre := []) (post := [])
      (by simpa [List.append_assoc] using hEq) hu_ctrl (by simp)
    refine ⟨L, sym_c :: R, .eraseR, ?_⟩
    simp only [List.append_nil] at hu; simp only [List.nil_append] at hv
    rw [hu, hv]; simp [List.append_assoc]

/-- **Bi-invariance of `ValidWord`:** every step of `tmToThue M` preserves `ValidWord` in both
directions (forward and backward). -/
theorem tmToThue_step_valid_iff {Γ Λ : Type*} [Fintype Γ] [Fintype Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) (w₁ w₂ : List (TMAlpha Γ Λ))
    (h : Step (tmToThue M) w₁ w₂) :
    ValidWord w₁ ↔ ValidWord w₂ := by
  rcases h with ⟨r, hr, u, v, rfl, rfl⟩
  rw [mem_tmToThue_iff] at hr
  exact ⟨isTMRule_preserves_valid_fwd hr, isTMRule_preserves_valid_bwd hr⟩

/-- Compute the unique next word (if any) of a `ValidWord` tuple `(L, c, R)` under `tmToThue M`. -/
private def validNext {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (L : List Γ) (c : Control Λ) (R : List Γ) :
    Option (List (TMAlpha Γ Λ)) :=
  match c with
  | .run q =>
    match R with
    | [] => none
    | a :: R' =>
      match M q a with
      | none =>
        some ([.leftEnd] ++ L.map .sym ++ [.ctrl .eraseL] ++ R'.map .sym ++ [.rightEnd])
      | some (q', .write b) =>
        some ([.leftEnd] ++ L.map .sym ++ [.ctrl (.run q'), .sym b] ++ R'.map .sym ++ [.rightEnd])
      | some (q', .move .right) =>
        match R' with
        | [] =>
          some ([.leftEnd] ++ L.map .sym ++ [.sym a, .ctrl (.run q'), .sym default, .rightEnd])
        | d :: R'' =>
          some ([.leftEnd] ++ L.map .sym ++ [.sym a, .ctrl (.run q'), .sym d] ++
            R''.map .sym ++ [.rightEnd])
      | some (q', .move .left) =>
        match L.reverse with
        | [] =>
          some ([.leftEnd, .ctrl (.run q'), .sym default, .sym a] ++ R'.map .sym ++ [.rightEnd])
        | d :: Lr =>
          some ([.leftEnd] ++ Lr.reverse.map .sym ++ [.ctrl (.run q'), .sym d, .sym a] ++
            R'.map .sym ++ [.rightEnd])
  | .eraseL =>
    match L.reverse with
    | [] =>
      some ([.leftEnd, .ctrl .eraseR] ++ R.map .sym ++ [.rightEnd])
    | _ :: Lr =>
      some ([.leftEnd] ++ Lr.reverse.map .sym ++ [.ctrl .eraseL] ++ R.map .sym ++ [.rightEnd])
  | .eraseR =>
    match R with
    | [] => none
    | _ :: R' =>
      some ([.leftEnd] ++ L.map .sym ++ [.ctrl .eraseR] ++ R'.map .sym ++ [.rightEnd])

/-- Any `Step (tmToThue M)` from a `ValidWord` must produce `validNext M L c R`. -/
private lemma step_tmToThue_eq_validNext {Γ Λ : Type*} [Fintype Γ] [Fintype Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ)
    (L R : List Γ) (c : Control Λ) (w₂ : List (TMAlpha Γ Λ))
    (h : Step (tmToThue M)
      ([.leftEnd] ++ L.map .sym ++ [.ctrl c] ++ R.map .sym ++ [.rightEnd]) w₂) :
    validNext M L c R = some w₂ := by
  rcases h with ⟨r, hr, u, v, hEq, rfl⟩
  rw [mem_tmToThue_iff] at hr
  rcases isTMRule_has_ctrl_lhs hr with ⟨c', hc'⟩
  have ⟨hu_ctrl, _⟩ := no_ctrl_of_valid_subword hEq.symm hc'
  cases hr with
  | halt q a hM =>
    have ⟨hu, hc, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q)
      (u := u) (v := v) (pre := []) (post := [.sym a])
      (by simpa [List.append_assoc] using hEq.symm) hu_ctrl (by simp)
    rcases split_right_sym hv with ⟨R', hR', rfl⟩
    subst hc
    simp only [List.append_nil] at hu
    rw [hu, hR']
    simp [validNext, hM, List.append_assoc]
  | write q q' a b hM =>
    have ⟨hu, hc, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q)
      (u := u) (v := v) (pre := []) (post := [.sym a])
      (by simpa [List.append_assoc] using hEq.symm) hu_ctrl (by simp)
    rcases split_right_sym hv with ⟨R', hR', rfl⟩
    subst hc
    simp only [List.append_nil] at hu
    rw [hu, hR']
    simp [validNext, hM, List.append_assoc]
  | moveRightSym q q' a d hM =>
    have ⟨hu, hc, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q)
      (u := u) (v := v) (pre := []) (post := [.sym a, .sym d])
      (by simpa [List.append_assoc] using hEq.symm) hu_ctrl (by simp)
    rcases split_right_sym2 hv with ⟨R', hR', rfl⟩
    subst hc
    simp only [List.append_nil] at hu
    rw [hu, hR']
    simp [validNext, hM, List.append_assoc]
  | moveRightEnd q q' a hM =>
    have ⟨hu, hc, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q)
      (u := u) (v := v) (pre := []) (post := [.sym a, .rightEnd])
      (by simpa [List.append_assoc] using hEq.symm) hu_ctrl (by simp)
    rcases split_right_sym_end hv with ⟨rfl, rfl⟩
    subst hc
    simp only [List.append_nil] at hu
    rw [hu]
    simp [validNext, hM]
  | moveLeftSym q q' a d hM =>
    have ⟨hu, hc, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q)
      (u := u) (v := v) (pre := [.sym d]) (post := [.sym a])
      (by simpa [List.append_assoc] using hEq.symm) hu_ctrl (by simp)
    rcases split_left_sym hu with ⟨L', hL', rfl⟩
    rcases split_right_sym hv with ⟨R', hR', rfl⟩
    subst hc
    rw [hL', hR']
    simp [validNext, hM, List.append_assoc]
  | moveLeftEnd q q' a hM =>
    have ⟨hu, hc, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .run q)
      (u := u) (v := v) (pre := [.leftEnd]) (post := [.sym a])
      (by simpa [List.append_assoc] using hEq.symm) hu_ctrl (by simp)
    rcases split_left_end hu with ⟨rfl, rfl⟩
    rcases split_right_sym hv with ⟨R', hR', rfl⟩
    subst hc
    rw [hR']
    simp [validNext, hM]
  | eraseLSym d =>
    have ⟨hu, hc, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .eraseL)
      (u := u) (v := v) (pre := [.sym d]) (post := [])
      (by simpa [List.append_assoc] using hEq.symm) hu_ctrl (by simp)
    rcases split_left_sym hu with ⟨L', hL', rfl⟩
    subst hc
    simp only [List.nil_append] at hv
    rw [hL', hv]
    simp [validNext, List.append_assoc]
  | eraseLEnd =>
    have ⟨hu, hc, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .eraseL)
      (u := u) (v := v) (pre := [.leftEnd]) (post := [])
      (by simpa [List.append_assoc] using hEq.symm) hu_ctrl (by simp)
    rcases split_left_end hu with ⟨rfl, rfl⟩
    subst hc
    simp only [List.nil_append] at hv
    rw [hv]
    simp [validNext]
  | eraseRSym d =>
    have ⟨hu, hc, hv⟩ := validWord_match_ctrl (L := L) (R := R) (c := c) (c' := .eraseR)
      (u := u) (v := v) (pre := []) (post := [.sym d])
      (by simpa [List.append_assoc] using hEq.symm) hu_ctrl (by simp)
    rcases split_right_sym hv with ⟨R', hR', rfl⟩
    subst hc
    simp only [List.append_nil] at hu
    rw [hu, hR']
    simp [validNext, List.append_assoc]

/-- **Determinism on valid configurations:** every `ValidWord` has at most one outgoing step in
`tmToThue M`. -/
theorem tmToThue_deterministic {Γ Λ : Type*} [Fintype Γ] [Fintype Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ)
    (w : List (TMAlpha Γ Λ)) (hw : ValidWord w) (v₁ v₂ : List (TMAlpha Γ Λ))
    (h₁ : Step (tmToThue M) w v₁) (h₂ : Step (tmToThue M) w v₂) :
    v₁ = v₂ := by
  rcases hw with ⟨L, R, c, rfl⟩
  have e₁ := step_tmToThue_eq_validNext M L R c v₁ h₁
  have e₂ := step_tmToThue_eq_validNext M L R c v₂ h₂
  exact Option.some.inj (e₁.symm.trans e₂)

/-- The canonical halting word `[⊢, eraseR, ⊣]` has no outgoing step in `tmToThue M`. -/
theorem tmToThue_haltWord_terminal {Γ Λ : Type*} [Fintype Γ] [Fintype Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) (v : List (TMAlpha Γ Λ)) :
    ¬ Step (tmToThue M) (haltWord Γ Λ) v := by
  intro h
  have := step_tmToThue_eq_validNext M [] [] .eraseR v (by simpa [haltWord] using h)
  simp [validNext] at this

/-! #### Exact step-by-step simulation of `Turing.TM0` by `tmToThue M` -/

private lemma reaches_eraseR {Γ Λ : Type*} [Fintype Γ] [Fintype Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) (R : List Γ) :
    Reaches (tmToThue M) ([.leftEnd, .ctrl .eraseR] ++ R.map .sym ++ [.rightEnd])
      (haltWord Γ Λ) := by
  induction R with
  | nil => exact Relation.ReflTransGen.refl
  | cons a R' ih =>
    refine Relation.ReflTransGen.head ?_ ih
    refine ⟨⟨[.ctrl .eraseR, .sym a], [.ctrl .eraseR]⟩,
      (mem_tmToThue_iff M _).mpr (IsTMRule.eraseRSym a),
      [.leftEnd], R'.map .sym ++ [.rightEnd], ?_, ?_⟩ <;> simp

private lemma reaches_eraseL {Γ Λ : Type*} [Fintype Γ] [Fintype Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) (L R : List Γ) :
    Reaches (tmToThue M)
      ([.leftEnd] ++ L.reverse.map .sym ++ [.ctrl .eraseL] ++ R.map .sym ++ [.rightEnd])
      ([.leftEnd, .ctrl .eraseL] ++ R.map .sym ++ [.rightEnd]) := by
  induction L with
  | nil => exact Relation.ReflTransGen.refl
  | cons a L' ih =>
    refine Relation.ReflTransGen.head ?_ ih
    refine ⟨⟨[.sym a, .ctrl .eraseL], [.ctrl .eraseL]⟩,
      (mem_tmToThue_iff M _).mpr (IsTMRule.eraseLSym a),
      [.leftEnd] ++ L'.reverse.map .sym, R.map .sym ++ [.rightEnd], ?_, ?_⟩ <;>
      simp [List.append_assoc]

private lemma reaches_halt_of_none {Γ Λ : Type*} [Fintype Γ] [Fintype Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ)
    (q : Λ) (L : List Γ) (a : Γ) (R : List Γ) (hM : M q a = none) :
    Reaches (tmToThue M) (encodeRaw q L a R) (haltWord Γ Λ) := by
  have h1 : Step (tmToThue M) (encodeRaw q L a R)
      ([.leftEnd] ++ L.reverse.map .sym ++ [.ctrl .eraseL] ++ R.map .sym ++ [.rightEnd]) := by
    refine ⟨⟨[.ctrl (.run q), .sym a], [.ctrl .eraseL]⟩,
      (mem_tmToThue_iff M _).mpr (IsTMRule.halt q a hM),
      [.leftEnd] ++ L.reverse.map .sym, R.map .sym ++ [.rightEnd], ?_, ?_⟩ <;>
      simp [encodeRaw, List.append_assoc]
  have h2 := reaches_eraseL M L R
  have h3 : Step (tmToThue M)
      ([.leftEnd, .ctrl .eraseL] ++ R.map .sym ++ [.rightEnd])
      ([.leftEnd, .ctrl .eraseR] ++ R.map .sym ++ [.rightEnd]) := by
    refine ⟨⟨[.leftEnd, .ctrl .eraseL], [.leftEnd, .ctrl .eraseR]⟩,
      (mem_tmToThue_iff M _).mpr IsTMRule.eraseLEnd,
      [], R.map .sym ++ [.rightEnd], ?_, ?_⟩ <;> simp
  exact Relation.ReflTransGen.head h1
    (Relation.ReflTransGen.trans h2 (Relation.ReflTransGen.head h3 (reaches_eraseR M R)))

/-- Every non-halting `TM0.step` is matched by a single `Step (tmToThue M)` between raw
encodings whose decoded configurations agree identically. -/
private lemma step_sim_of_some {Γ Λ : Type*} [Fintype Γ] [Fintype Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ)
    (q : Λ) (L : List Γ) (a : Γ) (R : List Γ) (q' : Λ) (stmt : Turing.TM0.Stmt Γ)
    (hM : M q a = some (q', stmt)) :
    ∃ (L' : List Γ) (a' : Γ) (R' : List Γ),
      Step (tmToThue M) (encodeRaw q L a R) (encodeRaw q' L' a' R') ∧
      Turing.TM0.step M (decodeCfg q L a R) = some (decodeCfg q' L' a' R') := by
  cases stmt with
  | write b =>
    refine ⟨L, b, R, ?_, ?_⟩
    · refine ⟨⟨[.ctrl (.run q), .sym a], [.ctrl (.run q'), .sym b]⟩,
        (mem_tmToThue_iff M _).mpr (IsTMRule.write q q' a b hM),
        [.leftEnd] ++ L.reverse.map .sym, R.map .sym ++ [.rightEnd], ?_, ?_⟩ <;>
        simp [encodeRaw, List.append_assoc]
    · simp [Turing.TM0.step, decodeCfg, hM, Turing.Tape.write]
  | move d =>
    cases d with
    | right =>
      cases R with
      | nil =>
        refine ⟨a :: L, default, [], ?_, ?_⟩
        · refine ⟨⟨[.ctrl (.run q), .sym a, .rightEnd],
            [.sym a, .ctrl (.run q'), .sym default, .rightEnd]⟩,
            (mem_tmToThue_iff M _).mpr (IsTMRule.moveRightEnd q q' a hM),
            [.leftEnd] ++ L.reverse.map .sym, [], ?_, ?_⟩ <;>
            simp [encodeRaw, List.append_assoc]
        · simp [Turing.TM0.step, decodeCfg, hM, Turing.Tape.move]
      | cons c R' =>
        refine ⟨a :: L, c, R', ?_, ?_⟩
        · refine ⟨⟨[.ctrl (.run q), .sym a, .sym c], [.sym a, .ctrl (.run q'), .sym c]⟩,
            (mem_tmToThue_iff M _).mpr (IsTMRule.moveRightSym q q' a c hM),
            [.leftEnd] ++ L.reverse.map .sym, R'.map .sym ++ [.rightEnd], ?_, ?_⟩ <;>
            simp [encodeRaw, List.append_assoc]
        · simp [Turing.TM0.step, decodeCfg, hM, Turing.Tape.move]
    | left =>
      cases L with
      | nil =>
        refine ⟨[], default, a :: R, ?_, ?_⟩
        · refine ⟨⟨[.leftEnd, .ctrl (.run q), .sym a],
            [.leftEnd, .ctrl (.run q'), .sym default, .sym a]⟩,
            (mem_tmToThue_iff M _).mpr (IsTMRule.moveLeftEnd q q' a hM),
            [], R.map .sym ++ [.rightEnd], ?_, ?_⟩ <;>
            simp [encodeRaw]
        · simp [Turing.TM0.step, decodeCfg, hM, Turing.Tape.move]
      | cons c L' =>
        refine ⟨L', c, a :: R, ?_, ?_⟩
        · refine ⟨⟨[.sym c, .ctrl (.run q), .sym a], [.ctrl (.run q'), .sym c, .sym a]⟩,
            (mem_tmToThue_iff M _).mpr (IsTMRule.moveLeftSym q q' a c hM),
            [.leftEnd] ++ L'.reverse.map .sym, R.map .sym ++ [.rightEnd], ?_, ?_⟩ <;>
            simp [encodeRaw, List.append_assoc]
        · simp [Turing.TM0.step, decodeCfg, hM, Turing.Tape.move]

private lemma eval_dom_of_step_some {σ : Type*} {f : σ → Option σ} {a b : σ}
    (hstep : f a = some b) (hdom : (StateTransition.eval f b).Dom) :
    (StateTransition.eval f a).Dom := by
  rw [Part.dom_iff_mem] at hdom ⊢
  rcases hdom with ⟨y, hy⟩
  rw [StateTransition.mem_eval] at hy
  exact ⟨y, (StateTransition.mem_eval).mpr
    ⟨Relation.ReflTransGen.head hstep hy.1, hy.2⟩⟩

private lemma reaches_halt_of_tm_reaches {Γ Λ : Type*} [Fintype Γ] [Fintype Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ)
    {c₁ c₂ : Turing.TM0.Cfg Γ Λ}
    (hr : StateTransition.Reaches (Turing.TM0.step M) c₁ c₂)
    (hstop : Turing.TM0.step M c₂ = none) :
    ∀ q L a R, decodeCfg q L a R = c₁ →
      Reaches (tmToThue M) (encodeRaw q L a R) (haltWord Γ Λ) := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro q L a R hdec
    subst hdec
    have hM : M q a = none := by
      cases hqa : M q a with
      | none => rfl
      | some val => simp [Turing.TM0.step, decodeCfg, hqa] at hstop
    exact reaches_halt_of_none M q L a R hM
  | head hstep _ ih =>
    intro q L a R hdec
    subst hdec
    cases hqa : M q a with
    | none => simp [Turing.TM0.step, decodeCfg, hqa] at hstep
    | some val =>
      rcases val with ⟨q', stmt⟩
      rcases step_sim_of_some M q L a R q' stmt hqa with ⟨L', a', R', hst, htm⟩
      have heq : decodeCfg q' L' a' R' = _ := Option.some.inj (htm.symm.trans hstep)
      exact Relation.ReflTransGen.head hst (ih q' L' a' R' heq)

private lemma tm_dom_of_reaches_halt {Γ Λ : Type*} [Fintype Γ] [Fintype Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ)
    {w : List (TMAlpha Γ Λ)} (hr : Reaches (tmToThue M) w (haltWord Γ Λ)) :
    ∀ q L a R, w = encodeRaw q L a R →
      (StateTransition.eval (Turing.TM0.step M) (decodeCfg q L a R)).Dom := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro q L a R hEq
    have hmem : TMAlpha.ctrl (.run q) ∈ haltWord Γ Λ := by
      rw [hEq]; simp [encodeRaw]
    simp [haltWord] at hmem
  | head hstep _ ih =>
    intro q L a R hEq
    subst hEq
    cases hqa : M q a with
    | none =>
      rw [Part.dom_iff_mem]
      refine ⟨decodeCfg q L a R, (StateTransition.mem_eval).mpr
        ⟨Relation.ReflTransGen.refl, ?_⟩⟩
      simp [Turing.TM0.step, decodeCfg, hqa]
    | some val =>
      rcases val with ⟨q', stmt⟩
      rcases step_sim_of_some M q L a R q' stmt hqa with ⟨L', a', R', hst, htm⟩
      have hw' : _ = encodeRaw q' L' a' R' :=
        tmToThue_deterministic M (encodeRaw q L a R) (validWord_encodeRaw q L a R) _ _ hstep hst
      exact eval_dom_of_step_some htm (ih q' L' a' R' hw')

/-- **Directed Simulation Theorem:** `M` halts on input `l` iff `tmToThue M` reaches `haltWord`
from `encodeInit l`. -/
theorem tmToThue_simulation {Γ Λ : Type*} [Fintype Γ] [Fintype Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) (l : List Γ) :
    (Turing.TM0.eval M l).Dom ↔
      Reaches (tmToThue M) (encodeInit (Λ := Λ) l) (haltWord Γ Λ) := by
  change (Part.map (fun c : Turing.TM0.Cfg Γ Λ => c.Tape.right₀)
    (StateTransition.eval (Turing.TM0.step M) (Turing.TM0.init l))).Dom ↔ _
  simp only [Part.dom_iff_mem, Part.mem_map_iff]
  constructor
  · rintro ⟨_, c₂, hc₂, rfl⟩
    rw [StateTransition.mem_eval] at hc₂
    exact reaches_halt_of_tm_reaches M hc₂.1 hc₂.2 default [] l.headI l.tail (decodeCfg_init l)
  · intro hr
    have hdom : (StateTransition.eval (Turing.TM0.step M) (Turing.TM0.init l)).Dom := by
      rw [← decodeCfg_init (Λ := Λ) l]
      exact tm_dom_of_reaches_halt M hr default [] l.headI l.tail rfl
    rcases Part.dom_iff_mem.mp hdom with ⟨c₂, hc₂⟩
    exact ⟨c₂.Tape.right₀, c₂, hc₂, rfl⟩

/-- **Markov's Reduction Theorem (1947, § 2):**
A finite deterministic Turing machine `M` halts on input `l` if and only if `encodeInit l` is
Thue-equivalent to the canonical halting word `haltWord` in the finite Thue system `tmToThue M`. -/
theorem tm_halts_iff_thueEquiv {Γ Λ : Type*} [Fintype Γ] [Fintype Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) (l : List Γ) :
    (Turing.TM0.eval M l).Dom ↔
      ThueEquiv (tmToThue M) (encodeInit (Λ := Λ) l) (haltWord Γ Λ) :=
  (tmToThue_simulation M l).trans
    (semiThue_symmetrize_halt (tmToThue M) ValidWord (haltWord Γ Λ)
      (tmToThue_step_valid_iff M) (tmToThue_deterministic M)
      (tmToThue_haltWord_terminal M) (validWord_encodeInit l))

/-- Equivalent algebraic formulation in `PresentedMonoid (tmToThue M)`:
`M` halts on `l` iff `encodeInit l` and `haltWord` represent the same monoid element. -/
theorem tm_halts_iff_presentedMonoid_eq {Γ Λ : Type*} [Fintype Γ] [Fintype Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) (l : List Γ) :
    (Turing.TM0.eval M l).Dom ↔
      PresentedMonoid.mk (tmToThue M) (encodeInit (Λ := Λ) l) =
      PresentedMonoid.mk (tmToThue M) (haltWord Γ Λ) :=
  (tm_halts_iff_thueEquiv M l).trans (presentedMonoid_mk_eq_iff _ _ _).symm

/-! ### 4. Markov's 1947 Undecidability Theorem -/

/-- Restrict a `TM0.Machine Γ Λ` to a finite invariant support `S : Finset Λ`. -/
private def restrictTM0 {Γ Λ : Type*} [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (S : Finset Λ) (hS : Turing.TM0.Supports M (S : Set Λ)) :
    @Turing.TM0.Machine Γ {q // q ∈ S} ⟨⟨default, hS.1⟩⟩ :=
  fun q a =>
    match h : M q.1 a with
    | none => none
    | some (q', stmt) => some (⟨q', hS.2 (by rw [h]; rfl) q.2⟩, stmt)

private lemma restrictTM0_eval_dom {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (S : Finset Λ) (hS : Turing.TM0.Supports M (S : Set Λ))
    (l : List Γ) :
    (@Turing.TM0.eval Γ {q // q ∈ S} ⟨⟨default, hS.1⟩⟩ _ (restrictTM0 M S hS) l).Dom ↔
      (Turing.TM0.eval M l).Dom := by
  let _ : Inhabited {q // q ∈ S} := ⟨⟨default, hS.1⟩⟩
  change (Part.map _ (StateTransition.eval (Turing.TM0.step (restrictTM0 M S hS))
    (Turing.TM0.init l))).Dom ↔
    (Part.map _ (StateTransition.eval (Turing.TM0.step M) (Turing.TM0.init l))).Dom
  simp only [Part.dom_iff_mem, Part.mem_map_iff]
  let liftCfg : Turing.TM0.Cfg Γ {q // q ∈ S} → Turing.TM0.Cfg Γ Λ :=
    fun c => ⟨c.q.1, c.Tape⟩
  have hstep_lift : ∀ c : Turing.TM0.Cfg Γ {q // q ∈ S},
      (Turing.TM0.step (restrictTM0 M S hS) c).map liftCfg = Turing.TM0.step M (liftCfg c) := by
    intro ⟨⟨q, hq⟩, T⟩
    simp only [Turing.TM0.step, restrictTM0, liftCfg]
    split <;> rename_i h <;> simp [h]
  constructor
  · rintro ⟨_, c₂, hc₂, rfl⟩
    rw [StateTransition.mem_eval] at hc₂
    refine ⟨(liftCfg c₂).Tape.right₀, liftCfg c₂,
      (StateTransition.mem_eval).mpr ⟨?_, ?_⟩, rfl⟩
    · have : ∀ c₁ c₂,
          StateTransition.Reaches (Turing.TM0.step (restrictTM0 M S hS)) c₁ c₂ →
          StateTransition.Reaches (Turing.TM0.step M) (liftCfg c₁) (liftCfg c₂) := by
        intro c₁ c₂ hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih =>
          refine Relation.ReflTransGen.tail ih ?_
          rw [← hstep_lift, hs]; rfl
      exact this _ _ hc₂.1
    · rw [← hstep_lift, hc₂.2]; rfl
  · rintro ⟨_, c₂, hc₂, rfl⟩
    rw [StateTransition.mem_eval] at hc₂
    have : ∀ c₁ c₂,
        StateTransition.Reaches (Turing.TM0.step M) c₁ c₂ →
        Turing.TM0.step M c₂ = none →
        ∀ c₁' : Turing.TM0.Cfg Γ {q // q ∈ S}, liftCfg c₁' = c₁ →
        ∃ c₂', StateTransition.Reaches (Turing.TM0.step (restrictTM0 M S hS)) c₁' c₂' ∧
          Turing.TM0.step (restrictTM0 M S hS) c₂' = none := by
      intro c₁ c₂ hr hstop
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro c₁' hc₁'
        refine ⟨c₁', Relation.ReflTransGen.refl, ?_⟩
        have h1 := hstep_lift c₁'
        rw [hc₁', hstop] at h1
        exact Option.map_eq_none_iff.mp h1
      | head hs _ ih =>
        intro c₁' hc₁'
        have h1 := hstep_lift c₁'
        rw [hc₁', hs] at h1
        cases hr' : Turing.TM0.step (restrictTM0 M S hS) c₁' with
        | none => rw [hr'] at h1; simp at h1
        | some c_next =>
          rw [hr'] at h1
          have hlift := Option.some.inj h1
          rcases ih c_next hlift with ⟨c₂', hr₂, hs₂⟩
          exact ⟨c₂', Relation.ReflTransGen.head hr' hr₂, hs₂⟩
    rcases this _ _ hc₂.1 hc₂.2 (Turing.TM0.init l) rfl with ⟨c₂', hr', hs'⟩
    exact ⟨c₂'.Tape.right₀, c₂', (StateTransition.mem_eval).mpr ⟨hr', hs'⟩, rfl⟩

/-! #### Computability of the Turing input encoding `ℕ → List Γ → List (TMAlpha Γ Λ)` -/

private def k'Equiv : Turing.PartrecToTM2.K' ≃ Fin 4 where
  toFun
    | .main => 0
    | .rev => 1
    | .aux => 2
    | .stack => 3
  invFun
    | ⟨0, _⟩ => .main
    | ⟨1, _⟩ => .rev
    | ⟨2, _⟩ => .aux
    | ⟨3, _⟩ => .stack
  left_inv k := by cases k <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega

private def γ'Equiv : Turing.PartrecToTM2.Γ' ≃ Fin 4 where
  toFun
    | .consₗ => 0
    | .cons => 1
    | .bit0 => 2
    | .bit1 => 3
  invFun
    | ⟨0, _⟩ => .consₗ
    | ⟨1, _⟩ => .cons
    | ⟨2, _⟩ => .bit0
    | ⟨3, _⟩ => .bit1
  left_inv g := by cases g <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega

private abbrev TM0Gamma :=
  Turing.TM2to1.Γ' Turing.PartrecToTM2.K' (fun _ => Turing.PartrecToTM2.Γ')

private def tm0GammaEquiv :
    TM0Gamma ≃
      Bool × (Option (Fin 4) × Option (Fin 4) × Option (Fin 4) × Option (Fin 4)) where
  toFun x :=
    (x.1,
      (x.2 .main).map γ'Equiv,
      (x.2 .rev).map γ'Equiv,
      (x.2 .aux).map γ'Equiv,
      (x.2 .stack).map γ'Equiv)
  invFun y :=
    (y.1, fun k =>
      match k with
      | .main => y.2.1.map γ'Equiv.symm
      | .rev => y.2.2.1.map γ'Equiv.symm
      | .aux => y.2.2.2.1.map γ'Equiv.symm
      | .stack => y.2.2.2.2.map γ'Equiv.symm)
  left_inv x := by
    rcases x with ⟨b, f⟩
    refine Prod.ext rfl (funext fun k => ?_)
    cases k <;> simp
  right_inv y := by
    rcases y with ⟨b, o₁, o₂, o₃, o₄⟩
    ext <;> simp

private instance : Fintype Turing.PartrecToTM2.K' :=
  Fintype.ofEquiv (Fin 4) k'Equiv.symm

private instance : Primcodable Turing.PartrecToTM2.Γ' :=
  Primcodable.ofEquiv (Fin 4) γ'Equiv

private instance : Primcodable TM0Gamma :=
  Primcodable.ofEquiv _ tm0GammaEquiv

private lemma posNum_add_self (q : PosNum) : PosNum.add q q = q.bit0 := by
  induction q with
  | one => rfl
  | bit0 r ihr =>
    change PosNum.bit0 (PosNum.add r r) = PosNum.bit0 r.bit0
    rw [ihr]
  | bit1 r ihr =>
    change PosNum.bit0 (PosNum.succ (PosNum.add r r)) = PosNum.bit0 r.bit1
    rw [ihr]; rfl

private lemma natCast_posNum_toNum (p : PosNum) : ((p : ℕ) : Num) = Num.pos p := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    rw [PosNum.cast_bit0, Nat.cast_add, ih]
    change Num.pos (PosNum.add q q) = Num.pos q.bit0
    rw [posNum_add_self]
  | bit1 q ih =>
    rw [PosNum.cast_bit1, Nat.cast_add, Nat.cast_add, Nat.cast_one, ih]
    have hadd : Num.pos q + Num.pos q = Num.pos q.bit0 := by
      change Num.pos (PosNum.add q q) = Num.pos q.bit0
      rw [posNum_add_self]
    rw [hadd]
    rfl

private lemma trNat_step (n : ℕ) (hn : n ≠ 0) :
    Turing.PartrecToTM2.trNat n =
      (if n.bodd then Turing.PartrecToTM2.Γ'.bit1 else Turing.PartrecToTM2.Γ'.bit0) ::
        Turing.PartrecToTM2.trNat n.div2 := by
  have hpos : ∃ p : PosNum, (n : Num) = Num.pos p := by
    cases h : (n : Num) with
    | zero =>
      have : n = 0 := by
        have := congrArg (fun x : Num => (x : ℕ)) h
        simpa using this
      exact (hn this).elim
    | pos p => exact ⟨p, rfl⟩
  rcases hpos with ⟨p, hp⟩
  have hnp : n = (p : ℕ) := by
    have := congrArg (fun x : Num => (x : ℕ)) hp
    simpa using this
  subst hnp
  cases p with
  | one => rfl
  | bit0 q =>
    have hb : (PosNum.bit0 q : ℕ).bodd = false := by
      rw [PosNum.cast_bit0, ← two_mul, Nat.bodd_mul]
      rfl
    have hd : (PosNum.bit0 q : ℕ).div2 = (q : ℕ) := by
      rw [PosNum.cast_bit0, Nat.div2_val]; omega
    rw [hb, hd]
    unfold Turing.PartrecToTM2.trNat
    rw [natCast_posNum_toNum (PosNum.bit0 q), natCast_posNum_toNum q]
    rfl
  | bit1 q =>
    have hb : (PosNum.bit1 q : ℕ).bodd = true := by
      rw [PosNum.cast_bit1, ← two_mul, Nat.bodd_add, Nat.bodd_mul]
      rfl
    have hd : (PosNum.bit1 q : ℕ).div2 = (q : ℕ) := by
      rw [PosNum.cast_bit1, Nat.div2_val]; omega
    rw [hb, hd]
    unfold Turing.PartrecToTM2.trNat
    rw [natCast_posNum_toNum (PosNum.bit1 q), natCast_posNum_toNum q]
    rfl

private lemma primrec_trNat : Primrec Turing.PartrecToTM2.trNat := by
  have h2 : Primrec₂ (fun (_ : Unit) (n : ℕ) => Turing.PartrecToTM2.trNat n) := by
    let g : Unit → List (List Turing.PartrecToTM2.Γ') →
        Option (List Turing.PartrecToTM2.Γ') :=
      fun _ L =>
        if L.length = 0 then some []
        else (L[L.length.div2]?).map fun tail =>
          (if L.length.bodd then Turing.PartrecToTM2.Γ'.bit1
           else Turing.PartrecToTM2.Γ'.bit0) :: tail
    refine Primrec.nat_strong_rec (fun _ n => Turing.PartrecToTM2.trNat n) (g := g) ?_ ?_
    · have hlen : Primrec (fun p : Unit × List (List Turing.PartrecToTM2.Γ') => p.2.length) :=
        Primrec.list_length.comp Primrec.snd
      have hcond : PrimrecPred (fun p : Unit × List (List Turing.PartrecToTM2.Γ') =>
          p.2.length = 0) :=
        Primrec.eq.comp hlen (Primrec.const 0)
      have hget : Primrec (fun p : Unit × List (List Turing.PartrecToTM2.Γ') =>
          p.2[p.2.length.div2]?) :=
        Primrec.list_getElem?.comp Primrec.snd (Primrec.nat_div2.comp hlen)
      have hbit : Primrec (fun p : Unit × List (List Turing.PartrecToTM2.Γ') =>
          if p.2.length.bodd then Turing.PartrecToTM2.Γ'.bit1
          else Turing.PartrecToTM2.Γ'.bit0) :=
        Primrec.ite (Primrec.eq.comp (Primrec.nat_bodd.comp hlen) (Primrec.const true))
          (Primrec.const _) (Primrec.const _)
      have hcons : Primrec₂ (fun (p : Unit × List (List Turing.PartrecToTM2.Γ'))
          (tail : List Turing.PartrecToTM2.Γ') =>
          some ((if p.2.length.bodd then Turing.PartrecToTM2.Γ'.bit1
            else Turing.PartrecToTM2.Γ'.bit0) :: tail)) :=
        Primrec.option_some.comp (Primrec.list_cons.comp (hbit.comp Primrec.fst) Primrec.snd)
      have hsome : Primrec (fun p : Unit × List (List Turing.PartrecToTM2.Γ') =>
          (p.2[p.2.length.div2]?).map fun tail =>
            (if p.2.length.bodd then Turing.PartrecToTM2.Γ'.bit1
             else Turing.PartrecToTM2.Γ'.bit0) :: tail) :=
        Primrec.of_eq (Primrec.option_bind hget hcons)
          (fun p => by cases p.2[p.2.length.div2]? <;> rfl)
      exact Primrec.ite hcond (Primrec.const (some [])) hsome
    · intro _ n
      cases n with
      | zero => simp [g, Turing.PartrecToTM2.trNat_zero]
      | succ k =>
        have hlt : (k + 1).div2 < k + 1 := by rw [Nat.div2_val]; omega
        simp only [g, List.length_map, List.length_range, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte]
        rw [List.getElem?_eq_getElem (by simpa using hlt)]
        simp [trNat_step (k + 1) (Nat.succ_ne_zero k)]
  exact h2.comp (Primrec.const ()) Primrec.id

private lemma primrec_trList_singleton :
    Primrec (fun n : ℕ => Turing.PartrecToTM2.trList [n]) := by
  have heq : (fun n : ℕ => Turing.PartrecToTM2.trList [n]) =
      fun n => Turing.PartrecToTM2.trNat n ++ [Turing.PartrecToTM2.Γ'.cons] := by
    funext n; rfl
  rw [heq]
  exact Primrec.list_append.comp primrec_trNat (Primrec.const [Turing.PartrecToTM2.Γ'.cons])

private lemma primrec_option_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} (hf : Primrec f) (d : β) :
    Primrec (fun a => (f a).getD d) := by
  have h : Primrec (fun a => Option.casesOn (motive := fun _ => β) (f a) d id) :=
    Primrec.option_casesOn hf (Primrec.const d) (Primrec₂.right (α := α) (β := β))
  exact Primrec.of_eq h (fun a => by cases f a <;> rfl)

private lemma primrec_trInit_main :
    Primrec (fun L : List Turing.PartrecToTM2.Γ' =>
      (Turing.TM2to1.trInit (Γ := fun _ => Turing.PartrecToTM2.Γ')
        Turing.PartrecToTM2.K'.main L : List TM0Gamma)) := by
  let cellFn : Turing.PartrecToTM2.Γ' → TM0Gamma := fun a =>
    tm0GammaEquiv.symm (false, (some (γ'Equiv a), none, none, none))
  have hcell : Primrec cellFn :=
    (Primrec.of_equiv_symm (e := tm0GammaEquiv)).comp
      (Primrec.pair (Primrec.const false)
        (Primrec.pair (Primrec.option_some.comp (Primrec.of_equiv (e := γ'Equiv)))
          (Primrec.const (none, none, none))))
  let mapRev : List Turing.PartrecToTM2.Γ' → List TM0Gamma :=
    fun L => L.reverse.map cellFn
  have hmapRev : Primrec mapRev :=
    Primrec.list_map Primrec.list_reverse (hcell.comp Primrec.snd)
  have hheadI : Primrec (fun L : List TM0Gamma => L.headI) :=
    Primrec.of_eq (primrec_option_getD Primrec.list_head? (default : TM0Gamma))
      (fun L => by cases L <;> rfl)
  let setTrue : TM0Gamma → TM0Gamma := fun x =>
    tm0GammaEquiv.symm (true, (tm0GammaEquiv x).2)
  have hsetTrue : Primrec setTrue :=
    (Primrec.of_equiv_symm (e := tm0GammaEquiv)).comp
      (Primrec.pair (Primrec.const true)
        (Primrec.snd.comp (Primrec.of_equiv (e := tm0GammaEquiv))))
  have hfinal : Primrec (fun L : List Turing.PartrecToTM2.Γ' =>
      setTrue (mapRev L).headI :: (mapRev L).tail) :=
    Primrec.list_cons.comp (hsetTrue.comp (hheadI.comp hmapRev))
      (Primrec.list_tail.comp hmapRev)
  refine Primrec.of_eq hfinal (fun L => ?_)
  have hcell_eq : ∀ a : Turing.PartrecToTM2.Γ',
      cellFn a = (false, Function.update (fun _ : Turing.PartrecToTM2.K' => none)
        Turing.PartrecToTM2.K'.main (some a)) := by
    intro a
    refine Prod.ext rfl (funext fun k => ?_)
    cases k
    · change Option.map γ'Equiv.symm (some (γ'Equiv a)) = some a; simp
    · rfl
    · rfl
    · rfl
  have hset_eq : ∀ x : TM0Gamma, setTrue x = (true, x.2) := by
    intro ⟨b, f⟩
    refine Prod.ext rfl (funext fun k => ?_)
    cases k <;>
      (change Option.map γ'Equiv.symm (Option.map γ'Equiv (f _)) = f _; simp)
  have hmap_eq : mapRev L =
      List.map (fun a => (false, Function.update (fun _ : Turing.PartrecToTM2.K' => none)
        Turing.PartrecToTM2.K'.main (some a))) L.reverse :=
    List.map_congr_left (fun a _ => hcell_eq a)
  change setTrue (mapRev L).headI :: (mapRev L).tail = _
  rw [hset_eq, hmap_eq]
  rfl

private lemma primrec_encodeInit {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    [Primcodable Γ] [Primcodable Λ] :
    Primrec (encodeInit (Γ := Γ) (Λ := Λ)) := by
  have hsym : Primrec (@TMAlpha.sym Γ Λ) :=
    (Primrec.of_equiv_symm (e := tmAlphaEquiv Γ Λ)).comp
      (Primrec.sumInl.comp Primrec.sumInl)
  have hhead : Primrec (fun l : List Γ => l.headI) :=
    Primrec.of_eq (primrec_option_getD Primrec.list_head? (default : Γ))
      (fun l => by cases l <;> rfl)
  have hmapTail : Primrec (fun l : List Γ => l.tail.map (@TMAlpha.sym Γ Λ)) :=
    Primrec.list_map Primrec.list_tail (hsym.comp Primrec.snd)
  have hbody : Primrec (fun l : List Γ =>
      [TMAlpha.leftEnd, TMAlpha.ctrl (.run (default : Λ)), TMAlpha.sym l.headI] ++
        l.tail.map (@TMAlpha.sym Γ Λ) ++ [TMAlpha.rightEnd]) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_cons.comp (Primrec.const (TMAlpha.leftEnd : TMAlpha Γ Λ))
          (Primrec.list_cons.comp (Primrec.const (TMAlpha.ctrl (.run (default : Λ))))
            (Primrec.list_cons.comp (hsym.comp hhead) (Primrec.const []))))
        hmapTail)
      (Primrec.const [TMAlpha.rightEnd])
  exact Primrec.of_eq hbody (fun l => by simp [encodeInit, encodeRaw])

/-- **Existence of a Finite Single-Tape Turing Machine with Undecidable Halting Problem.**
Compiled directly from Mathlib's undecidable halting problem for `Nat.Partrec.Code` through
`ToPartrec.Code` → `PartrecToTM2` → `TM2to1` → `TM1to0`, restricted to its finite support. -/
theorem exists_undecidable_finite_tm0 :
    ∃ (Γ Λ : Type) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Inhabited Γ) (_ : Primcodable Γ)
      (_ : Fintype Λ) (_ : DecidableEq Λ) (_ : Inhabited Λ) (_ : Primcodable Λ)
      (M : Turing.TM0.Machine Γ Λ) (enc : ℕ → List Γ),
      Computable enc ∧ ¬ ComputablePred (fun n : ℕ => (Turing.TM0.eval M (enc n)).Dom) := by
  -- 1. Partial recursive diagonal halting function on 1-vectors
  let f : List.Vector ℕ 1 →. ℕ :=
    fun v => ((Encodable.decode (α := Nat.Partrec.Code) v.head).getD Nat.Partrec.Code.zero).eval 0
  have hf_partrec : Partrec f := by
    have hcode : Primrec (fun v : List.Vector ℕ 1 =>
        (Encodable.decode (α := Nat.Partrec.Code) v.head).getD Nat.Partrec.Code.zero) :=
      primrec_option_getD (Primrec.decode.comp Primrec.vector_head) Nat.Partrec.Code.zero
    exact Nat.Partrec.Code.eval_part.comp hcode.to_comp (Computable.const 0)
  have hf_partrec' : Nat.Partrec' f := Nat.Partrec'.of_part hf_partrec
  -- 2. Compile `f` to a `Turing.ToPartrec.Code`
  rcases Turing.ToPartrec.Code.exists_code hf_partrec' with ⟨code, hcode⟩
  -- 3. Compile `code` through PartrecToTM2 → TM2to1 → TM1to0 with finite support
  let inhΛ2 : Inhabited Turing.PartrecToTM2.Λ' :=
    ⟨Turing.PartrecToTM2.trNormal code .halt⟩
  let S2 : Finset Turing.PartrecToTM2.Λ' :=
    Turing.PartrecToTM2.codeSupp code .halt
  have hS2 : @Turing.TM2.Supports _ _ _ _ inhΛ2 Turing.PartrecToTM2.tr S2 :=
    ⟨Turing.PartrecToTM2.codeSupp_self code .halt
      (Turing.PartrecToTM2.trStmts₁_self (Turing.PartrecToTM2.trNormal code .halt)),
      fun x hx => Turing.PartrecToTM2.codeSupp_supports (Finset.Subset.refl S2) x hx⟩
  let M1 := Turing.TM2to1.tr Turing.PartrecToTM2.tr
  let S1 := Turing.TM2to1.trSupp Turing.PartrecToTM2.tr S2
  let inhΛ1 : Inhabited (Turing.TM2to1.Λ' Turing.PartrecToTM2.K'
      (fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.Λ'
      (Option Turing.PartrecToTM2.Γ')) :=
    @Turing.TM2to1.Λ'.inhabited _ _ _ _ inhΛ2
  have hS1 : @Turing.TM1.Supports _ _ _ inhΛ1 M1 S1 :=
    @Turing.TM2to1.tr_supports _ _ _ _ _ Turing.PartrecToTM2.tr inhΛ2 S2 hS2
  let M0 := @Turing.TM1to0.tr _ _ inhΛ1 _ _ M1
  let S0 := Turing.TM1to0.trStmts M1 S1
  have hS0 : @Turing.TM0.Supports _ _ _ M0 (S0 : Set _) :=
    @Turing.TM1to0.tr_supports _ _ inhΛ1 _ _ M1 _ S1 hS1
  -- 4. Restrict `M0` to the finite support subtype `Λ₀ := {q // q ∈ S0}`
  let Λ₀ := {q // q ∈ S0}
  let inhΛ0 : Inhabited Λ₀ := ⟨⟨default, hS0.1⟩⟩
  let primΛ0 : Primcodable Λ₀ :=
    Primcodable.ofEquiv (Fin (Fintype.card Λ₀)) (Fintype.equivFin Λ₀)
  let Mfin : @Turing.TM0.Machine TM0Gamma Λ₀ inhΛ0 := restrictTM0 M0 S0 hS0
  let enc : ℕ → List TM0Gamma :=
    fun n => Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList [n])
  have henc_comp : Computable enc :=
    (primrec_trInit_main.comp primrec_trList_singleton).to_comp
  -- 5. Show `(TM0.eval Mfin (enc n)).Dom ↔ (f ⟨[n], rfl⟩).Dom`
  have hdom_iff : ∀ n : ℕ,
      (@Turing.TM0.eval TM0Gamma Λ₀ inhΛ0 _ Mfin (enc n)).Dom ↔ (f ⟨[n], rfl⟩).Dom := by
    intro n
    rw [restrictTM0_eval_dom M0 S0 hS0 (enc n)]
    rw [@Turing.TM1to0.tr_eval _ _ inhΛ1 _ _ M1 _ (enc n)]
    rw [@Turing.TM2to1.tr_eval_dom _ _ _ _ _ Turing.PartrecToTM2.tr inhΛ2 _
      Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList [n])]
    have hinit : @Turing.TM2.init _ _ _ _ inhΛ2 _ _ Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList [n]) =
        Turing.PartrecToTM2.init code [n] := by
      simp only [Turing.TM2.init, Turing.PartrecToTM2.init]
      congr 1
      funext k
      cases k <;> rfl
    change (Part.map _ (StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
      (@Turing.TM2.init _ _ _ _ inhΛ2 _ _ Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList [n])))).Dom ↔ _
    rw [hinit, Turing.PartrecToTM2.tr_eval code [n]]
    have hc : code.eval [n] = pure <$> f ⟨[n], rfl⟩ := hcode ⟨[n], rfl⟩
    rw [hc]
    rfl
  -- 6. Contradict `ComputablePred.halting_problem 0`
  refine ⟨TM0Gamma, Λ₀, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inhΛ0, primΛ0, Mfin, enc, henc_comp, ?_⟩
  intro hpred
  rcases hpred with ⟨instDec, hcomp⟩
  have hhalt : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    let _ : DecidablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := Classical.decPred _
    refine ⟨inferInstance, ?_⟩
    have hcomp' : Computable (fun c : Nat.Partrec.Code =>
        @decide ((@Turing.TM0.eval TM0Gamma Λ₀ inhΛ0 _ Mfin (enc (Encodable.encode c))).Dom)
          (instDec _)) :=
      hcomp.comp Primrec.encode.to_comp
    refine Computable.of_eq hcomp' (fun c => ?_)
    have heq : (@Turing.TM0.eval TM0Gamma Λ₀ inhΛ0 _ Mfin (enc (Encodable.encode c))).Dom ↔
        (c.eval 0).Dom := by
      rw [hdom_iff (Encodable.encode c)]
      have hvec : List.Vector.head (⟨[Encodable.encode c], rfl⟩ : List.Vector ℕ 1) =
          Encodable.encode c := rfl
      simp [f, hvec, Denumerable.ofNat_encode]
    by_cases hc : (c.eval 0).Dom
    · simp [heq.mpr hc, hc]
    · simp [mt heq.mp hc, hc]
  exact ComputablePred.halting_problem 0 hhalt

/-- **Markov's 1947 Undecidability Theorem (Fixed-Target Form):**
There exists a finite alphabet `α`, a finite Thue system `S` over `α`, and a fixed target word
`w₀ : List α` such that the predicate `fun w => ThueEquiv S w w₀` is not computable. -/
theorem markov_word_problem_fixed_target_undecidable :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Primcodable α)
      (S : SemiThueSystem α) (w₀ : List α),
      ¬ ComputablePred (fun w : List α => ThueEquiv S w w₀) := by
  rcases exists_undecidable_finite_tm0 with
    ⟨Γ, Λ, _, _, _, _, _, _, _, _, M, enc, henc, hundec⟩
  refine ⟨TMAlpha Γ Λ, inferInstance, inferInstance, inferInstance,
    tmToThue M, haltWord Γ Λ, ?_⟩
  intro hpred
  rcases hpred with ⟨instDec, hcomp⟩
  apply hundec
  let _ : DecidablePred (fun n : ℕ => (Turing.TM0.eval M (enc n)).Dom) := Classical.decPred _
  refine ⟨inferInstance, ?_⟩
  have hcomp' : Computable (fun n : ℕ =>
      @decide (ThueEquiv (tmToThue M) (encodeInit (Λ := Λ) (enc n)) (haltWord Γ Λ))
        (instDec _)) :=
    hcomp.comp (primrec_encodeInit.to_comp.comp henc)
  refine Computable.of_eq hcomp' (fun n => ?_)
  have heq := tm_halts_iff_thueEquiv M (enc n)
  by_cases hn : (Turing.TM0.eval M (enc n)).Dom
  · simp [heq.mp hn, hn]
  · simp [mt heq.mpr hn, hn]

/-- **Markov's 1947 Undecidability Theorem (Word Problem for Associative Systems):**
There exists a finite alphabet `α` and a finite Thue system `S` over `α` such that no computable
predicate decides `ThueEquiv S p.1 p.2` on pairs of words `(p.1, p.2) : List α × List α`. -/
theorem markov_word_problem_undecidable :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Primcodable α)
      (S : SemiThueSystem α),
      ¬ ComputablePred (fun p : List α × List α => ThueEquiv S p.1 p.2) := by
  rcases markov_word_problem_fixed_target_undecidable with
    ⟨α, _, _, _, S, w₀, hfixed⟩
  refine ⟨α, inferInstance, inferInstance, inferInstance, S, ?_⟩
  intro hpred
  rcases hpred with ⟨instDec, hcomp⟩
  apply hfixed
  let _ : DecidablePred (fun w : List α => ThueEquiv S w w₀) := Classical.decPred _
  refine ⟨inferInstance, ?_⟩
  have hpair : Computable (fun w : List α => (w, w₀)) :=
    Computable.pair Computable.id (Computable.const w₀)
  refine Computable.of_eq (hcomp.comp hpair) (fun w => ?_)
  by_cases hw : ThueEquiv S w w₀ <;> simp [hw]

/-- **Algebraic Corollary (Word Problem in `PresentedMonoid S`):**
There exists a finitely presented monoid (associative system) `PresentedMonoid S` over a finite
alphabet `α` with undecidable word equality `PresentedMonoid.mk S p.1 = PresentedMonoid.mk S p.2`.
-/
theorem markov_presentedMonoid_word_problem_undecidable :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Primcodable α)
      (S : SemiThueSystem α),
      ¬ ComputablePred (fun p : List α × List α =>
        PresentedMonoid.mk S p.1 = PresentedMonoid.mk S p.2) := by
  rcases markov_word_problem_undecidable with ⟨α, _, _, _, S, hundec⟩
  refine ⟨α, inferInstance, inferInstance, inferInstance, S, ?_⟩
  intro hpred
  rcases hpred with ⟨instDec, hcomp⟩
  apply hundec
  let _ : DecidablePred (fun p : List α × List α => ThueEquiv S p.1 p.2) := Classical.decPred _
  refine ⟨inferInstance, ?_⟩
  refine Computable.of_eq hcomp (fun p => ?_)
  have heq := presentedMonoid_mk_eq_iff S p.1 p.2
  by_cases hp : ThueEquiv S p.1 p.2
  · simp [heq.mpr hp, hp]
  · simp [mt heq.mp hp, hp]

/-! ### 5. Concrete Worked Example: Commutative Two-Generator Monoid `⟨a, b | ab = ba⟩` -/

/-- A simple concrete Thue system on `Bool`: the single commutation relation
`[false, true] ↔ [true, false]`. -/
def commSystem : SemiThueSystem Bool :=
  [⟨[false, true], [true, false]⟩]

/-- In `PresentedMonoid commSystem`, the two generators `of false` and `of true` commute. -/
theorem commSystem_comm :
    PresentedMonoid.of commSystem false * PresentedMonoid.of commSystem true =
    PresentedMonoid.of commSystem true * PresentedMonoid.of commSystem false :=
  presentedMonoid_rule_eq commSystem (List.mem_cons_self)

end SovietLean.Markov1947
