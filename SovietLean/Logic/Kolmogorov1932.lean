module

public import Mathlib.Order.Heyting.Basic
public import SovietLean.Logic.Kolmogorov1925

/-!
# Kolmogorov (1932), *On the interpretation of intuitionistic logic*

Entry: `entries/logic/1932-kolmogorov-deutung-intuitionistische-logik/`.

Original: A. N. Kolmogorov, "Zur Deutung der intuitionistischen Logik",
*Mathematische Zeitschrift* 35 (1932), 58–65.

**The paper.** Kolmogorov proposes a semantic interpretation of Brouwer–Heyting intuitionistic
logic that requires no intuitionistic metaphysics: read formulas not as theoretical propositions
with truth values, but as *problems* (*Aufgaben*) to be solved. Alongside logic proper, he sets
out a **calculus of problems** (*Aufgabenrechnung*) where:

* `a ∧ b` is the problem: solve both `a` and `b`;
* `a ∨ b` is the problem: solve at least one of `a` and `b` (and exhibit which);
* `a ⊃ b` is the problem: reduce the solution of `b` to the solution of `a` (given any solution
  of `a`, produce a solution of `b`);
* `¬a` is the problem: assuming a solution of `a` is given, obtain a contradiction.

In § 1 Kolmogorov takes Arend Heyting's 1930 axiomatization of intuitionistic propositional
logic (axioms `2.1`, `2.11`–`2.15`, `3.1`–`3.12`, `4.1`, `4.11` with modus ponens) and verifies
that every axiom admits a *general solution* valid for arbitrary problems `a, b, c`, and that
modus ponens preserves general solvability. Thus Heyting's formal calculus is sound for the
calculus of problems. This is the historical origin of the Brouwer–Heyting–Kolmogorov (BHK)
interpretation and of the Curry–Howard "propositions as types" correspondence.

In § 2 Kolmogorov compares this calculus with classical logic and with his own 1925 paper
(`SovietLean.Logic.Kolmogorov1925`). Classical principles such as the law of excluded middle
`a ∨ ¬a` and double negation elimination `¬¬a ⊃ a` have no general constructive solution (a
solution of `¬¬a` only shows that `a` cannot be refuted, without producing a solution of `a`),
whereas for negative problems `¬a` double negation does collapse (`¬¬¬a ⊃ ¬a`). He also
discusses the special role of Heyting's axiom `4.1` (*ex falso quodlibet*, `¬a ⊃ (a ⊃ b)`),
which relies on interpreting the contradiction problem as unsolvable and was absent from his
1925 minimal system `𝔅`.

**Formal version.**

* `Form`: propositional formulas built from atomic variables `var n`, the contradiction problem
  `bot`, conjunction `⋏` (`and`), disjunction `⋎` (`or`), and implication `⇒` (`imp`), with
  negation defined by `∼a := a ⇒ .bot`.
* `LogicSystem` and `Proof S φ`: Type-valued Hilbert derivations in three nested systems:
  - `.minimal`: Heyting's axioms `2.1`–`3.12` and `4.11` (all except `4.1`), plus modus ponens;
  - `.heyting`: Heyting's full 1930 propositional calculus (`2.1`–`4.11` plus modus ponens);
  - `.classical`: Heyting's calculus plus double negation elimination `∼∼a ⇒ a`.
  `MinimalProves`, `HeytingProves`, and `ClassicalProves` are the corresponding `Prop`-valued
  provability predicates (`Nonempty (Proof S φ)`). Axiom schemes replace the substitution rule,
  and Heyting's adjunction rule `1.2` (`a, b ⊢ a ∧ b`) is derived from `2.1`, `2.11`, `2.12`,
  `2.14` and modus ponens (`and_intro_rule`).
* `eval ρ φ : Type`: Kolmogorov's calculus of problems in Lean's type theory. Each variable `n`
  is assigned a `Type` `ρ n` of its solutions; `bot` is `PEmpty`, `⋏` is `×`, `⋎` is `⊕`, and
  `⇒` is `→` (so `∼a` is `eval ρ a → PEmpty`).
* `solve` and `soundness` (§ 1 main theorem): every derivation `HeytingProof φ` compiles
  constructively into a uniform solution `∀ ρ, eval ρ φ`, hence `HeytingProves φ → ∀ ρ,
  Nonempty (eval ρ φ)`.
* `H3`, `sound_H3`, `not_heyting_lem`, `not_heyting_dne`, `not_heyting_peirce` (§ 2): the
  3-element Heyting algebra refutes excluded middle `a ⋎ ∼a`, double negation elimination
  `∼∼a ⇒ a`, and Peirce's law in Heyting's calculus.
* `heyting_sound_bool`, `classical_lem`, and `glivenko` (§ 2): every Heyting theorem is
  classically valid, adding DNE yields LEM, and Glivenko's theorem gives
  `ClassicalProves φ ↔ HeytingProves (∼∼φ)`.
* `evalRel`, `solveMinimal`, `soundness_minimal`, `not_minimal_efq`, `not_minimal_glivenko`,
  `kolmogorov1925_B_to_minimal`, `kolmogorov1925_H_to_classical` (§ 2): replacing `PEmpty` by
  an arbitrary fixed problem `c : Type` validates minimal logic while refuting `4.1` (take
  `c = PUnit`). The 3-element Heyting algebra with falsum interpreted as the middle element
  refutes `∼∼(∼∼a ⇒ a)` in minimal logic, showing why Glivenko's theorem requires `4.1` whereas
  Kolmogorov's 1925 subformula translation works already in `𝔅`. Finally, Kolmogorov's 1925
  systems `𝔅` and `ℌ` embed into `MinimalProves` and `ClassicalProves` respectively.

* `evalHeyting`, `heyting_sound_heytingAlgebra`, `Lindenbaum`, `heyting_complete_heytingAlgebra`,
  `heyting_iff_heytingAlgebra`: algebraic soundness and completeness of Heyting's propositional
  calculus with respect to arbitrary Heyting algebras via the Lindenbaum–Tarski quotient algebra.
* `QForm`, `QProof`, `QHeytingProves`, `evalQ`, `solveQ`, `soundnessQ`,
  `qheyting_ex_imp_iff_all_imp`, `qheyting_not_ex_iff_all_not`, `qheyting_ex_not_imp_not_all`,
  `KripkeModel`, `sound_kripke`, `not_qheyting_not_all_to_ex_not` (§ 1–§ 2): Kolmogorov's
  interpretation of quantified problems (universal problems as dependent products `(x : D) → P x`,
  existential problems as dependent sums `Σ x : D, P x`), constructive soundness of intuitionistic
  predicate logic, core intuitionistic quantifier equivalences, and a Kripke countermodel refuting
  the classical De Morgan / drinker principle `¬(∀ x, P x) ⊃ ∃ x, ¬P x`.

**Not formalized.** Kolmogorov's informal philosophical discussion of Brouwer's intuitionism.
-/

@[expose] public section

namespace SovietLean.Kolmogorov1932

/-! ### 1. Syntax and Heyting's 1930 propositional calculus -/

/-- Propositional formulas (problem schemes) in Heyting's calculus: atomic problems `var n`,
the contradiction problem `bot`, conjunction `and`, disjunction `or`, and implication `imp`. -/
inductive Form : Type
  | var : ℕ → Form
  | bot : Form
  | and : Form → Form → Form
  | or : Form → Form → Form
  | imp : Form → Form → Form
  deriving DecidableEq

/-- Negation `¬a` defined as `a ⊃ ⊥`: reducing a contradiction to a solution of `a`. -/
def Form.neg (a : Form) : Form :=
  Form.imp a Form.bot

@[inherit_doc] scoped infixl:35 " ⋏ " => Form.and
@[inherit_doc] scoped infixl:30 " ⋎ " => Form.or
@[inherit_doc] scoped infixr:25 " ⇒ " => Form.imp
@[inherit_doc] scoped prefix:max "∼" => Form.neg

/-- The three propositional systems compared in Kolmogorov (1932):
* `minimal`: Heyting's axioms without `4.1` (ex falso quodlibet), matching Kolmogorov's 1925 `𝔅`;
* `heyting`: Heyting's 1930 intuitionistic propositional calculus (`2.1`–`4.11`);
* `classical`: Heyting's calculus plus double negation elimination `∼∼a ⇒ a`. -/
inductive LogicSystem : Type
  | minimal
  | heyting
  | classical
  deriving DecidableEq

/-- Type-valued Hilbert derivations in `S`, using Heyting's 1930 axiom schemes `2.1`–`4.11`
and modus ponens. Keeping derivations in `Type` lets `solve` extract constructive problem
solutions directly by structural recursion. -/
inductive Proof (S : LogicSystem) : Form → Type
  /-- Heyting 2.1: `a ⊃ (a ∧ a)`. -/
  | ax2_1 (a : Form) : Proof S (a ⇒ (a ⋏ a))
  /-- Heyting 2.11: `(a ∧ b) ⊃ (b ∧ a)`. -/
  | ax2_11 (a b : Form) : Proof S ((a ⋏ b) ⇒ (b ⋏ a))
  /-- Heyting 2.12: `(a ⊃ b) ⊃ ((a ∧ c) ⊃ (b ∧ c))`. -/
  | ax2_12 (a b c : Form) : Proof S ((a ⇒ b) ⇒ ((a ⋏ c) ⇒ (b ⋏ c)))
  /-- Heyting 2.13: `((a ⊃ b) ∧ (b ⊃ c)) ⊃ (a ⊃ c)`. -/
  | ax2_13 (a b c : Form) : Proof S (((a ⇒ b) ⋏ (b ⇒ c)) ⇒ (a ⇒ c))
  /-- Heyting 2.14: `b ⊃ (a ⊃ b)`. -/
  | ax2_14 (a b : Form) : Proof S (b ⇒ (a ⇒ b))
  /-- Heyting 2.15: `(a ∧ (a ⊃ b)) ⊃ b`. -/
  | ax2_15 (a b : Form) : Proof S ((a ⋏ (a ⇒ b)) ⇒ b)
  /-- Heyting 3.1: `a ⊃ (a ∨ b)`. -/
  | ax3_1 (a b : Form) : Proof S (a ⇒ (a ⋎ b))
  /-- Heyting 3.11: `(a ∨ b) ⊃ (b ∨ a)`. -/
  | ax3_11 (a b : Form) : Proof S ((a ⋎ b) ⇒ (b ⋎ a))
  /-- Heyting 3.12: `((a ⊃ c) ∧ (b ⊃ c)) ⊃ ((a ∨ b) ⊃ c)`. -/
  | ax3_12 (a b c : Form) : Proof S (((a ⇒ c) ⋏ (b ⇒ c)) ⇒ ((a ⋎ b) ⇒ c))
  /-- Heyting 4.1 (*ex falso quodlibet*): `¬a ⊃ (a ⊃ b)`, absent in minimal logic. -/
  | ax4_1 (a b : Form) : S ≠ .minimal → Proof S (∼a ⇒ (a ⇒ b))
  /-- Heyting 4.11 (reductio ad absurdum): `((a ⊃ b) ∧ (a ⊃ ¬b)) ⊃ ¬a`. -/
  | ax4_11 (a b : Form) : Proof S (((a ⇒ b) ⋏ (a ⇒ ∼b)) ⇒ ∼a)
  /-- Double negation elimination `¬¬a ⊃ a`, available only in classical logic. -/
  | dne (a : Form) : S = .classical → Proof S (∼∼a ⇒ a)
  /-- Modus ponens: from `a ⊃ b` and `a`, infer `b`. -/
  | mp {a b : Form} : Proof S (a ⇒ b) → Proof S a → Proof S b

/-- Derivations in Heyting's 1930 intuitionistic propositional calculus. -/
abbrev HeytingProof : Form → Type := Proof .heyting

/-- Provability in minimal propositional logic (Heyting without `4.1`). -/
def MinimalProves (φ : Form) : Prop := Nonempty (Proof .minimal φ)

/-- Provability in Heyting's 1930 intuitionistic propositional calculus. -/
def HeytingProves (φ : Form) : Prop := Nonempty (Proof .heyting φ)

/-- Provability in classical propositional calculus (Heyting plus `∼∼a ⇒ a`). -/
def ClassicalProves (φ : Form) : Prop := Nonempty (Proof .classical φ)

/-! ### 2. Kolmogorov's calculus of problems (§ 1) -/

/-- Kolmogorov's 1932 calculus of problems (*Aufgabenrechnung*), with atomic variables
interpreted as types of solutions `ρ n : Type` and `bot` as the unsolvable problem `PEmpty`. -/
def eval (ρ : ℕ → Type) : Form → Type
  | .var n => ρ n
  | .bot => PEmpty
  | .and a b => eval ρ a × eval ρ b
  | .or a b => eval ρ a ⊕ eval ρ b
  | .imp a b => eval ρ a → eval ρ b

/-- **Kolmogorov's constructive interpretation (§ 1):** every derivation in Heyting's
propositional calculus yields a uniform constructive solution in the calculus of problems. -/
def solve {φ : Form} (d : HeytingProof φ) (ρ : ℕ → Type) : eval ρ φ :=
  match d with
  | .ax2_1 _ => fun x => (x, x)
  | .ax2_11 _ _ => fun ⟨x, y⟩ => (y, x)
  | .ax2_12 _ _ _ => fun f ⟨x, z⟩ => (f x, z)
  | .ax2_13 _ _ _ => fun ⟨f, g⟩ x => g (f x)
  | .ax2_14 _ _ => fun y _ => y
  | .ax2_15 _ _ => fun ⟨x, f⟩ => f x
  | .ax3_1 _ _ => Sum.inl
  | .ax3_11 _ _ => fun s => s.elim Sum.inr Sum.inl
  | .ax3_12 _ _ _ => fun ⟨f, g⟩ s => s.elim f g
  | .ax4_1 _ _ _ => fun hna ha => PEmpty.elim (hna ha)
  | .ax4_11 _ _ => fun ⟨f, g⟩ ha => g ha (f ha)
  | .dne _ h => nomatch h
  | .mp d₁ d₂ => solve d₁ ρ (solve d₂ ρ)

/-- **Soundness of Heyting's calculus for the calculus of problems (§ 1 main theorem):**
every theorem of Heyting's propositional calculus is solvable for every assignment of problems
to atomic variables. -/
theorem soundness {φ : Form} (h : HeytingProves φ) (ρ : ℕ → Type) :
    Nonempty (eval ρ φ) :=
  h.elim fun d => ⟨solve d ρ⟩

/-! ### 3. Relative problem semantics and minimal logic (§ 2) -/

/-- Generalized problem semantics where the contradiction constant `bot` is interpreted as an
arbitrary fixed problem `c : Type`. Setting `c = PEmpty` recovers `eval`. -/
def evalRel (ρ : ℕ → Type) (c : Type) : Form → Type
  | .var n => ρ n
  | .bot => c
  | .and a b => evalRel ρ c a × evalRel ρ c b
  | .or a b => evalRel ρ c a ⊕ evalRel ρ c b
  | .imp a b => evalRel ρ c a → evalRel ρ c b

/-- When the target problem `c` is the unsolvable problem `PEmpty`, `evalRel` coincides with
Kolmogorov's standard problem interpretation `eval`. -/
theorem evalRel_pempty (ρ : ℕ → Type) (φ : Form) : evalRel ρ PEmpty φ = eval ρ φ := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | and _ _ iha ihb => simp [evalRel, eval, iha, ihb]
  | or _ _ iha ihb => simp [evalRel, eval, iha, ihb]
  | imp _ _ iha ihb => simp [evalRel, eval, iha, ihb]

/-- Every derivation in minimal logic (Heyting without `4.1`) yields a uniform solution for any
choice of target problem `c : Type`. -/
def solveMinimal {φ : Form} (d : Proof .minimal φ) (ρ : ℕ → Type) (c : Type) :
    evalRel ρ c φ :=
  match d with
  | .ax2_1 _ => fun x => (x, x)
  | .ax2_11 _ _ => fun ⟨x, y⟩ => (y, x)
  | .ax2_12 _ _ _ => fun f ⟨x, z⟩ => (f x, z)
  | .ax2_13 _ _ _ => fun ⟨f, g⟩ x => g (f x)
  | .ax2_14 _ _ => fun y _ => y
  | .ax2_15 _ _ => fun ⟨x, f⟩ => f x
  | .ax3_1 _ _ => Sum.inl
  | .ax3_11 _ _ => fun s => s.elim Sum.inr Sum.inl
  | .ax3_12 _ _ _ => fun ⟨f, g⟩ s => s.elim f g
  | .ax4_1 _ _ h => absurd rfl h
  | .ax4_11 _ _ => fun ⟨f, g⟩ ha => g ha (f ha)
  | .dne _ h => nomatch h
  | .mp d₁ d₂ => solveMinimal d₁ ρ c (solveMinimal d₂ ρ c)

/-- Soundness of minimal logic with respect to an arbitrary target problem `c : Type`. -/
theorem soundness_minimal {φ : Form} (h : MinimalProves φ) (ρ : ℕ → Type) (c : Type) :
    Nonempty (evalRel ρ c φ) :=
  h.elim fun d => ⟨solveMinimal d ρ c⟩

/-- Heyting's axiom `4.1` (`¬a ⊃ (a ⊃ b)`) is **not** provable in minimal logic: taking `c` to
be the trivially solvable problem `PUnit`, `var 0 = PUnit`, and `var 1 = PEmpty` gives an
unsolvable problem. -/
theorem not_minimal_efq : ¬ MinimalProves (∼(Form.var 0) ⇒ (Form.var 0 ⇒ Form.var 1)) := by
  intro h
  obtain ⟨f⟩ := soundness_minimal h (fun n => if n = 0 then PUnit else PEmpty) PUnit
  exact PEmpty.elim (f (fun _ => PUnit.unit) PUnit.unit)

/-! ### 4. Proof theory of Heyting's 1930 calculus and the deduction theorem -/

namespace Proof

variable {S : LogicSystem}

/-- Embedding of minimal derivations into any of the three systems. -/
def ofMinimal {φ : Form} : Proof .minimal φ → Proof S φ
  | .ax2_1 a => .ax2_1 a
  | .ax2_11 a b => .ax2_11 a b
  | .ax2_12 a b c => .ax2_12 a b c
  | .ax2_13 a b c => .ax2_13 a b c
  | .ax2_14 a b => .ax2_14 a b
  | .ax2_15 a b => .ax2_15 a b
  | .ax3_1 a b => .ax3_1 a b
  | .ax3_11 a b => .ax3_11 a b
  | .ax3_12 a b c => .ax3_12 a b c
  | .ax4_1 _ _ h => absurd rfl h
  | .ax4_11 a b => .ax4_11 a b
  | .dne _ h => nomatch h
  | .mp d₁ d₂ => .mp (ofMinimal d₁) (ofMinimal d₂)

/-- Embedding of Heyting derivations into classical logic. -/
def toClassical {φ : Form} : Proof .heyting φ → Proof .classical φ
  | .ax2_1 a => .ax2_1 a
  | .ax2_11 a b => .ax2_11 a b
  | .ax2_12 a b c => .ax2_12 a b c
  | .ax2_13 a b c => .ax2_13 a b c
  | .ax2_14 a b => .ax2_14 a b
  | .ax2_15 a b => .ax2_15 a b
  | .ax3_1 a b => .ax3_1 a b
  | .ax3_11 a b => .ax3_11 a b
  | .ax3_12 a b c => .ax3_12 a b c
  | .ax4_1 a b _ => .ax4_1 a b (by decide)
  | .ax4_11 a b => .ax4_11 a b
  | .dne _ h => nomatch h
  | .mp d₁ d₂ => .mp (toClassical d₁) (toClassical d₂)

/-- Heyting's adjunction rule `1.2` derived from `2.1`, `2.11`, `2.12`, `2.14` and modus ponens:
from `⊢ a` and `⊢ b`, infer `⊢ a ∧ b`. -/
def andIntro {a b : Form} (ha : Proof S a) (hb : Proof S b) : Proof S (a ⋏ b) :=
  .mp (.ax2_11 b a)
    (.mp (.mp (.ax2_12 a b a) (.mp (.ax2_14 a b) hb)) (.mp (.ax2_1 a) ha))

/-- Transitivity of implication as a derived rule, via adjunction and `2.13`. -/
def impTrans {a b c : Form} (hab : Proof S (a ⇒ b)) (hbc : Proof S (b ⇒ c)) : Proof S (a ⇒ c) :=
  .mp (.ax2_13 a b c) (andIntro hab hbc)

/-- Right conjunction elimination: `(a ∧ b) ⊃ b`. -/
def andElimRight (a b : Form) : Proof S ((a ⋏ b) ⇒ b) :=
  impTrans (.ax2_11 a b)
    (impTrans (.mp (.ax2_12 b (a ⇒ b) a) (.ax2_14 a b))
      (impTrans (.ax2_11 (a ⇒ b) a) (.ax2_15 a b)))

/-- Left conjunction elimination: `(a ∧ b) ⊃ a`. -/
def andElimLeft (a b : Form) : Proof S ((a ⋏ b) ⇒ a) :=
  impTrans (.ax2_11 a b) (andElimRight b a)

/-- Reflexivity of implication: `a ⊃ a`. -/
def impSelf (a : Form) : Proof S (a ⇒ a) :=
  impTrans (.ax2_1 a) (andElimLeft a a)

/-- Pairing under an antecedent: from `c ⊃ a` and `c ⊃ b`, infer `c ⊃ (a ∧ b)`. -/
def andPair {c a b : Form} (ha : Proof S (c ⇒ a)) (hb : Proof S (c ⇒ b)) : Proof S (c ⇒ (a ⋏ b)) :=
  impTrans (.ax2_1 c)
    (impTrans (.mp (.ax2_12 c a c) ha)
      (impTrans (.ax2_11 a c)
        (impTrans (.mp (.ax2_12 c b a) hb) (.ax2_11 b a))))

/-- Curried pairing: `a ⊃ (b ⊃ (a ∧ b))`. -/
def curryPair (a b : Form) : Proof S (a ⇒ (b ⇒ (a ⋏ b))) :=
  impTrans
    (andPair
      (.mp (.ax2_14 a (b ⇒ (b ⋏ b))) (.ax2_1 b))
      (impTrans (.ax2_14 b a) (.ax2_12 b a b)))
    (.ax2_13 b (b ⋏ b) (a ⋏ b))

/-- Exportation (currying): from `(a ∧ b) ⊃ c`, infer `a ⊃ (b ⊃ c)`. -/
def exportation {a b c : Form} (h : Proof S ((a ⋏ b) ⇒ c)) : Proof S (a ⇒ (b ⇒ c)) :=
  impTrans (andPair (curryPair a b) (.mp (.ax2_14 a ((a ⋏ b) ⇒ c)) h))
    (.ax2_13 b (a ⋏ b) c)

/-- The S combinator `(a ⊃ (b ⊃ c)) ⊃ ((a ⊃ b) ⊃ (a ⊃ c))`, derived from Heyting's axioms. -/
def sComb (a b c : Form) : Proof S ((a ⇒ (b ⇒ c)) ⇒ ((a ⇒ b) ⇒ (a ⇒ c))) :=
  exportation (exportation (by
    let Γ := ((a ⇒ (b ⇒ c)) ⋏ (a ⇒ b)) ⋏ a
    have h₁ : Proof S (Γ ⇒ (a ⇒ (b ⇒ c))) :=
      impTrans (andElimLeft _ a) (andElimLeft (a ⇒ (b ⇒ c)) (a ⇒ b))
    have h₂ : Proof S (Γ ⇒ (a ⇒ b)) :=
      impTrans (andElimLeft _ a) (andElimRight (a ⇒ (b ⇒ c)) (a ⇒ b))
    have h₃ : Proof S (Γ ⇒ a) := andElimRight _ a
    have hbc : Proof S (Γ ⇒ (b ⇒ c)) := impTrans (andPair h₃ h₁) (.ax2_15 a (b ⇒ c))
    have hb : Proof S (Γ ⇒ b) := impTrans (andPair h₃ h₂) (.ax2_15 a b)
    exact impTrans (andPair hb hbc) (.ax2_15 b c)))

end Proof

/-- Heyting's adjunction rule `1.2` as a derived theorem of `HeytingProves`. -/
theorem and_intro_rule {a b : Form} (ha : HeytingProves a) (hb : HeytingProves b) :
    HeytingProves (a ⋏ b) :=
  ha.elim fun da => hb.elim fun db => ⟨Proof.andIntro da db⟩

/-- Helper context-based Hilbert derivations used to run the deduction theorem cleanly. -/
inductive Derives (S : LogicSystem) (Γ : List Form) : Form → Type
  | hyp {a : Form} : a ∈ Γ → Derives S Γ a
  | ax {a : Form} : Proof S a → Derives S Γ a
  | mp {a b : Form} : Derives S Γ (a ⇒ b) → Derives S Γ a → Derives S Γ b

namespace Derives

variable {S : LogicSystem} {Γ Δ : List Form}

/-- Empty-context derivations are pure `Proof S` derivations. -/
def toProof {a : Form} : Derives S [] a → Proof S a
  | .hyp h => nomatch h
  | .ax d => d
  | .mp d₁ d₂ => .mp (toProof d₁) (toProof d₂)

/-- Weakening of the context list. -/
def weaken {a : Form} (hsub : ∀ x, x ∈ Γ → x ∈ Δ) : Derives S Γ a → Derives S Δ a
  | .hyp h => .hyp (hsub _ h)
  | .ax d => .ax d
  | .mp d₁ d₂ => .mp (weaken hsub d₁) (weaken hsub d₂)

/-- The deduction theorem for `minimal`, `heyting`, and `classical`. -/
def deduction {a b : Form} : Derives S (a :: Γ) b → Derives S Γ (a ⇒ b)
  | .hyp h =>
    if hba : b = a then
      hba.symm ▸ .ax (Proof.impSelf a)
    else
      .mp (.ax (.ax2_14 a b)) (.hyp (by
        rcases List.mem_cons.mp h with rfl | h'
        · exact absurd rfl hba
        · exact h'))
  | .ax d => .mp (.ax (.ax2_14 a _)) (.ax d)
  | .mp d₁ d₂ => .mp (.mp (.ax (Proof.sComb a _ _)) (deduction d₁)) (deduction d₂)

/-- Conjunction introduction in context. -/
def andIntro {a b : Form} (ha : Derives S Γ a) (hb : Derives S Γ b) : Derives S Γ (a ⋏ b) :=
  .mp (.mp (.ax (Proof.curryPair a b)) ha) hb

/-- Negation introduction in context, from Heyting's axiom `4.11`. -/
def negIntro {a b : Form} (hb : Derives S (a :: Γ) b) (hnb : Derives S (a :: Γ) (∼b)) :
    Derives S Γ (∼a) :=
  .mp (.ax (.ax4_11 a b)) (andIntro (deduction hb) (deduction hnb))

/-- Disjunction elimination in context, from Heyting's axiom `3.12`. -/
def orElim {a b c : Form} (hab : Derives S Γ (a ⋎ b))
    (hac : Derives S (a :: Γ) c) (hbc : Derives S (b :: Γ) c) : Derives S Γ c :=
  .mp (.mp (.ax (.ax3_12 a b c)) (andIntro (deduction hac) (deduction hbc))) hab

/-- Ex falso quodlibet in context (for `heyting` and `classical`). -/
def efq {a b : Form} (hS : S ≠ .minimal) (ha : Derives S Γ a) (hna : Derives S Γ (∼a)) :
    Derives S Γ b :=
  .mp (.mp (.ax (.ax4_1 a b hS)) hna) ha

end Derives

/-! ### 5. Key intuitionistic theorems (Kolmogorov 1932 § 2) -/

/-- Double negation introduction `a ⊃ ¬¬a` (even in minimal logic). -/
def Proof.dni (S : LogicSystem) (a : Form) : Proof S (a ⇒ ∼∼a) :=
  Derives.toProof <| Derives.deduction <|
    Derives.negIntro (b := a)
      (.hyp (by simp))
      (.hyp (by simp))

/-- Double negation introduction `a ⊃ ¬¬a` in Heyting's calculus. -/
theorem dni_heyting (a : Form) : HeytingProves (a ⇒ ∼∼a) :=
  ⟨Proof.dni .heyting a⟩

/-- Brouwer's triple negation law `¬¬¬a ⊃ ¬a`: on negative problems, double negation collapses
(cf. `SovietLean.Kolmogorov1925.f36`). -/
theorem tne_heyting (a : Form) : HeytingProves (∼∼∼a ⇒ ∼a) :=
  ⟨Derives.toProof <| Derives.deduction <|
    Derives.negIntro (b := ∼∼a)
      (.mp (.ax (Proof.dni .heyting a)) (.hyp (by simp)))
      (.hyp (by simp))⟩

/-- The double negation of the law of excluded middle `¬¬(a ∨ ¬a)` IS provable in Heyting's
calculus (Kolmogorov 1932 § 2). -/
theorem lem_dn_heyting (a : Form) : HeytingProves (∼∼(a ⋎ ∼a)) :=
  ⟨Derives.toProof <|
    Derives.negIntro (b := a ⋎ ∼a)
      (.mp (.ax (.ax3_11 (∼a) a)) (.mp (.ax (.ax3_1 (∼a) a))
        (Derives.negIntro (b := a ⋎ ∼a)
          (.mp (.ax (.ax3_1 a (∼a))) (.hyp (by simp)))
          (.hyp (by simp)))))
      (.hyp (by simp))⟩

/-- The double negation of double negation elimination `¬¬(¬¬a ⊃ a)` is provable in Heyting's
calculus (using axiom `4.1`). -/
def Proof.dneDn (a : Form) : Proof .heyting (∼∼(∼∼a ⇒ a)) :=
  Derives.toProof <|
    Derives.negIntro (b := ∼∼a ⇒ a)
      (Derives.deduction <|
        Derives.efq (a := ∼a) (by decide)
          (Derives.negIntro (b := ∼∼a ⇒ a)
            (Derives.deduction (.hyp (by simp)))
            (.hyp (by simp)))
          (.hyp (by simp)))
      (.hyp (by simp))

/-- `¬¬(¬¬a ⊃ a)` is provable in Heyting's calculus. -/
theorem dne_dn_heyting (a : Form) : HeytingProves (∼∼(∼∼a ⇒ a)) :=
  ⟨Proof.dneDn a⟩

/-- Modus ponens under double negation: `¬¬(a ⊃ b) ⊃ (¬¬a ⊃ ¬¬b)` (even in minimal logic). -/
def Proof.mpDn (S : LogicSystem) (a b : Form) : Proof S (∼∼(a ⇒ b) ⇒ (∼∼a ⇒ ∼∼b)) :=
  Derives.toProof <| Derives.deduction <| Derives.deduction <|
    Derives.negIntro (b := ∼(a ⇒ b))
      (Derives.negIntro (b := ∼a)
        (Derives.negIntro (b := b)
          (.mp (a := a) (.hyp (by simp)) (.hyp (by simp)))
          (.hyp (by simp)))
        (.hyp (by simp)))
      (.hyp (by simp))

/-! ### 6. Unprovability of LEM, DNE, and Peirce's law via the 3-element Heyting algebra (§ 2) -/

/-- The 3-element Heyting algebra `bot < mid < top` (equivalently, the 2-world linear Kripke
model), used to refute classical principles in Heyting's calculus and Glivenko's theorem in
minimal logic. -/
inductive H3 : Type
  | bot
  | mid
  | top
  deriving DecidableEq

/-- Conjunction (meet) on `H3`. -/
def H3.and : H3 → H3 → H3
  | .bot, _ => .bot
  | _, .bot => .bot
  | .mid, _ => .mid
  | _, .mid => .mid
  | .top, .top => .top

/-- Disjunction (join) on `H3`. -/
def H3.or : H3 → H3 → H3
  | .top, _ => .top
  | _, .top => .top
  | .mid, _ => .mid
  | _, .mid => .mid
  | .bot, .bot => .bot

/-- Heyting implication on `H3`: `x ⇒ y = top` if `x ≤ y`, and `y` otherwise. -/
def H3.imp : H3 → H3 → H3
  | .bot, _ => .top
  | .mid, .bot => .bot
  | .mid, _ => .top
  | .top, y => y

/-- Evaluation of formulas in `H3` with an arbitrary distinguished falsum element `c : H3`. -/
def evalH3Rel (v : ℕ → H3) (c : H3) : Form → H3
  | .var n => v n
  | .bot => c
  | .and a b => H3.and (evalH3Rel v c a) (evalH3Rel v c b)
  | .or a b => H3.or (evalH3Rel v c a) (evalH3Rel v c b)
  | .imp a b => H3.imp (evalH3Rel v c a) (evalH3Rel v c b)

/-- Standard evaluation in `H3` (with `bot` interpreted as `H3.bot`). -/
def evalH3 (v : ℕ → H3) (φ : Form) : H3 :=
  evalH3Rel v .bot φ

/-- Soundness of minimal logic in `H3` for any choice of falsum element `c : H3`. -/
theorem sound_H3_minimal {φ : Form} (h : MinimalProves φ) (v : ℕ → H3) (c : H3) :
    evalH3Rel v c φ = .top := by
  obtain ⟨d⟩ := h
  induction d with
  | ax2_1 a =>
    simp only [evalH3Rel]
    cases evalH3Rel v c a <;> rfl
  | ax2_11 a b =>
    simp only [evalH3Rel]
    cases evalH3Rel v c a <;> cases evalH3Rel v c b <;> rfl
  | ax2_12 a b d =>
    simp only [evalH3Rel]
    cases evalH3Rel v c a <;> cases evalH3Rel v c b <;> cases evalH3Rel v c d <;> rfl
  | ax2_13 a b d =>
    simp only [evalH3Rel]
    cases evalH3Rel v c a <;> cases evalH3Rel v c b <;> cases evalH3Rel v c d <;> rfl
  | ax2_14 a b =>
    simp only [evalH3Rel]
    cases evalH3Rel v c a <;> cases evalH3Rel v c b <;> rfl
  | ax2_15 a b =>
    simp only [evalH3Rel]
    cases evalH3Rel v c a <;> cases evalH3Rel v c b <;> rfl
  | ax3_1 a b =>
    simp only [evalH3Rel]
    cases evalH3Rel v c a <;> cases evalH3Rel v c b <;> rfl
  | ax3_11 a b =>
    simp only [evalH3Rel]
    cases evalH3Rel v c a <;> cases evalH3Rel v c b <;> rfl
  | ax3_12 a b d =>
    simp only [evalH3Rel]
    cases evalH3Rel v c a <;> cases evalH3Rel v c b <;> cases evalH3Rel v c d <;> rfl
  | ax4_1 _ _ hne => exact absurd rfl hne
  | ax4_11 a b =>
    simp only [evalH3Rel, Form.neg]
    cases evalH3Rel v c a <;> cases evalH3Rel v c b <;> cases c <;> rfl
  | dne _ hcl => exact nomatch hcl
  | mp _ _ ih₁ ih₂ =>
    simp only [evalH3Rel] at ih₁
    rw [ih₂] at ih₁
    exact ih₁

/-- Soundness of Heyting's calculus in the 3-element Heyting algebra `H3`. -/
theorem sound_H3 {φ : Form} (h : HeytingProves φ) (v : ℕ → H3) :
    evalH3 v φ = .top := by
  obtain ⟨d⟩ := h
  induction d with
  | ax2_1 a =>
    simp only [evalH3, evalH3Rel]
    cases evalH3Rel v .bot a <;> rfl
  | ax2_11 a b =>
    simp only [evalH3, evalH3Rel]
    cases evalH3Rel v .bot a <;> cases evalH3Rel v .bot b <;> rfl
  | ax2_12 a b d =>
    simp only [evalH3, evalH3Rel]
    cases evalH3Rel v .bot a <;> cases evalH3Rel v .bot b <;> cases evalH3Rel v .bot d <;> rfl
  | ax2_13 a b d =>
    simp only [evalH3, evalH3Rel]
    cases evalH3Rel v .bot a <;> cases evalH3Rel v .bot b <;> cases evalH3Rel v .bot d <;> rfl
  | ax2_14 a b =>
    simp only [evalH3, evalH3Rel]
    cases evalH3Rel v .bot a <;> cases evalH3Rel v .bot b <;> rfl
  | ax2_15 a b =>
    simp only [evalH3, evalH3Rel]
    cases evalH3Rel v .bot a <;> cases evalH3Rel v .bot b <;> rfl
  | ax3_1 a b =>
    simp only [evalH3, evalH3Rel]
    cases evalH3Rel v .bot a <;> cases evalH3Rel v .bot b <;> rfl
  | ax3_11 a b =>
    simp only [evalH3, evalH3Rel]
    cases evalH3Rel v .bot a <;> cases evalH3Rel v .bot b <;> rfl
  | ax3_12 a b d =>
    simp only [evalH3, evalH3Rel]
    cases evalH3Rel v .bot a <;> cases evalH3Rel v .bot b <;> cases evalH3Rel v .bot d <;> rfl
  | ax4_1 a b _ =>
    simp only [evalH3, evalH3Rel, Form.neg]
    cases evalH3Rel v .bot a <;> cases evalH3Rel v .bot b <;> rfl
  | ax4_11 a b =>
    simp only [evalH3, evalH3Rel, Form.neg]
    cases evalH3Rel v .bot a <;> cases evalH3Rel v .bot b <;> rfl
  | dne _ hcl => exact nomatch hcl
  | mp _ _ ih₁ ih₂ =>
    simp only [evalH3, evalH3Rel] at ih₁
    change evalH3Rel v .bot _ = .top at ih₂
    rw [ih₂] at ih₁
    exact ih₁

/-- **Failure of the law of excluded middle (§ 2):** `a ∨ ¬a` is not provable in Heyting's
calculus. -/
theorem not_heyting_lem : ¬ HeytingProves (Form.var 0 ⋎ ∼(Form.var 0)) := by
  intro h
  have hv := sound_H3 h (fun _ => .mid)
  exact nomatch hv

/-- **Failure of double negation elimination (§ 2):** `¬¬a ⊃ a` is not provable in Heyting's
calculus. -/
theorem not_heyting_dne : ¬ HeytingProves (∼∼(Form.var 0) ⇒ Form.var 0) := by
  intro h
  have hv := sound_H3 h (fun _ => .mid)
  exact nomatch hv

/-- Peirce's law `((a ⊃ b) ⊃ a) ⊃ a` is not provable in Heyting's calculus. -/
theorem not_heyting_peirce :
    ¬ HeytingProves (((Form.var 0 ⇒ Form.var 1) ⇒ Form.var 0) ⇒ Form.var 0) := by
  intro h
  have hv := sound_H3 h (fun n => if n = 0 then .mid else .bot)
  exact nomatch hv

/-- Glivenko's theorem fails in minimal logic: `¬¬(¬¬a ⊃ a)` is not provable without Heyting's
axiom `4.1` (evaluated in `H3` with falsum `c = .mid` and `var 0 = .bot`). This explains why
Kolmogorov (1925) needed a subformula-by-subformula double-negation translation in `𝔅`. -/
theorem not_minimal_glivenko : ¬ MinimalProves (∼∼(∼∼(Form.var 0) ⇒ Form.var 0)) := by
  intro h
  have hv := sound_H3_minimal h (fun _ => .bot) .mid
  exact nomatch hv

/-! ### 7. Classical validity and Glivenko's theorem (§ 2) -/

/-- Classical Boolean evaluation of formulas. -/
def evalBool (v : ℕ → Bool) : Form → Bool
  | .var n => v n
  | .bot => false
  | .and a b => evalBool v a && evalBool v b
  | .or a b => evalBool v a || evalBool v b
  | .imp a b => !evalBool v a || evalBool v b

/-- Every theorem of classical propositional calculus is a Boolean tautology. -/
theorem sound_classical {φ : Form} (h : ClassicalProves φ) (v : ℕ → Bool) :
    evalBool v φ = true := by
  obtain ⟨d⟩ := h
  induction d with
  | ax2_1 a =>
    simp only [evalBool]
    cases evalBool v a <;> rfl
  | ax2_11 a b =>
    simp only [evalBool]
    cases evalBool v a <;> cases evalBool v b <;> rfl
  | ax2_12 a b d =>
    simp only [evalBool]
    cases evalBool v a <;> cases evalBool v b <;> cases evalBool v d <;> rfl
  | ax2_13 a b d =>
    simp only [evalBool]
    cases evalBool v a <;> cases evalBool v b <;> cases evalBool v d <;> rfl
  | ax2_14 a b =>
    simp only [evalBool]
    cases evalBool v a <;> cases evalBool v b <;> rfl
  | ax2_15 a b =>
    simp only [evalBool]
    cases evalBool v a <;> cases evalBool v b <;> rfl
  | ax3_1 a b =>
    simp only [evalBool]
    cases evalBool v a <;> cases evalBool v b <;> rfl
  | ax3_11 a b =>
    simp only [evalBool]
    cases evalBool v a <;> cases evalBool v b <;> rfl
  | ax3_12 a b d =>
    simp only [evalBool]
    cases evalBool v a <;> cases evalBool v b <;> cases evalBool v d <;> rfl
  | ax4_1 a b _ =>
    simp only [evalBool, Form.neg]
    cases evalBool v a <;> cases evalBool v b <;> rfl
  | ax4_11 a b =>
    simp only [evalBool, Form.neg]
    cases evalBool v a <;> cases evalBool v b <;> rfl
  | dne a _ =>
    simp only [evalBool, Form.neg]
    cases evalBool v a <;> rfl
  | mp _ _ ih₁ ih₂ =>
    simp only [evalBool] at ih₁
    rw [ih₂] at ih₁
    exact ih₁

/-- Every theorem of Heyting's calculus is classically valid. -/
theorem heyting_sound_bool {φ : Form} (h : HeytingProves φ) (v : ℕ → Bool) :
    evalBool v φ = true :=
  sound_classical (h.elim fun d => ⟨Proof.toClassical d⟩) v

/-- Adding double negation elimination to Heyting's calculus derives the law of excluded middle
`a ∨ ¬a`. -/
theorem classical_lem (a : Form) : ClassicalProves (a ⋎ ∼a) :=
  (lem_dn_heyting a).elim fun d => ⟨.mp (.dne (a ⋎ ∼a) rfl) (Proof.toClassical d)⟩

/-- Constructive direction of Glivenko's theorem: every classical derivation of `φ` compiles into
a Heyting derivation of `¬¬φ`. -/
def glivenkoProof {φ : Form} : Proof .classical φ → Proof .heyting (∼∼φ)
  | .ax2_1 a => .mp (Proof.dni .heyting _) (.ax2_1 a)
  | .ax2_11 a b => .mp (Proof.dni .heyting _) (.ax2_11 a b)
  | .ax2_12 a b c => .mp (Proof.dni .heyting _) (.ax2_12 a b c)
  | .ax2_13 a b c => .mp (Proof.dni .heyting _) (.ax2_13 a b c)
  | .ax2_14 a b => .mp (Proof.dni .heyting _) (.ax2_14 a b)
  | .ax2_15 a b => .mp (Proof.dni .heyting _) (.ax2_15 a b)
  | .ax3_1 a b => .mp (Proof.dni .heyting _) (.ax3_1 a b)
  | .ax3_11 a b => .mp (Proof.dni .heyting _) (.ax3_11 a b)
  | .ax3_12 a b c => .mp (Proof.dni .heyting _) (.ax3_12 a b c)
  | .ax4_1 a b _ => .mp (Proof.dni .heyting _) (.ax4_1 a b (by decide))
  | .ax4_11 a b => .mp (Proof.dni .heyting _) (.ax4_11 a b)
  | .dne a _ => Proof.dneDn a
  | .mp d₁ d₂ => .mp (.mp (Proof.mpDn .heyting _ _) (glivenkoProof d₁)) (glivenkoProof d₂)

/-- **Glivenko's theorem (1929), linking classical logic and Heyting's calculus (§ 2):** a
propositional formula `φ` is classically provable if and only if its double negation `¬¬φ` is
provable in Heyting's calculus. -/
theorem glivenko (φ : Form) : ClassicalProves φ ↔ HeytingProves (∼∼φ) :=
  ⟨fun h => h.elim fun d => ⟨glivenkoProof d⟩,
   fun h => h.elim fun d => ⟨.mp (.dne φ rfl) (Proof.toClassical d)⟩⟩

/-! ### 8. Embedding Kolmogorov's 1925 systems `𝔅` and `ℌ` -/

/-- Embedding of formulas from Kolmogorov's 1925 paper (`⇒`, `∼`) into Heyting's language. -/
def embed1925 : Kolmogorov1925.Formula → Form
  | .var n => .var n
  | .imp a b => embed1925 a ⇒ embed1925 b
  | .neg a => ∼(embed1925 a)

/-- Kolmogorov's 1925 general logic `𝔅` (minimal logic of implication and negation) embeds into
`MinimalProves` (Heyting's calculus without `4.1`). -/
theorem kolmogorov1925_B_to_minimal {A : Kolmogorov1925.Formula}
    (h : Kolmogorov1925.Proves .B ∅ A) : MinimalProves (embed1925 A) := by
  induction h with
  | hyp hA => exact nomatch hA
  | ax1 a b => exact ⟨.ax2_14 (embed1925 b) (embed1925 a)⟩
  | ax2 a b =>
    exact ⟨Derives.toProof <| Derives.deduction <| Derives.deduction <|
      .mp (a := embed1925 a)
        (.mp (a := embed1925 a) (.hyp (by simp [embed1925])) (.hyp (by simp [embed1925])))
        (.hyp (by simp [embed1925]))⟩
  | ax3 a b c =>
    exact ⟨Derives.toProof <| Derives.deduction <| Derives.deduction <| Derives.deduction <|
      .mp (a := embed1925 b)
        (.mp (a := embed1925 a) (.hyp (by simp [embed1925])) (.hyp (by simp [embed1925])))
        (.hyp (by simp [embed1925]))⟩
  | ax4 a b c =>
    exact ⟨Derives.toProof <| Derives.deduction <| Derives.deduction <| Derives.deduction <|
      .mp (a := embed1925 b) (.hyp (by simp [embed1925]))
        (.mp (a := embed1925 a) (.hyp (by simp [embed1925])) (.hyp (by simp [embed1925])))⟩
  | ax5 a b =>
    exact ⟨Proof.exportation (.ax4_11 (embed1925 a) (embed1925 b))⟩
  | ax6 _ hS => exact absurd hS (by decide)
  | mp _ _ ih₁ ih₂ => exact ih₁.elim fun d₁ => ih₂.elim fun d₂ => ⟨.mp d₁ d₂⟩

/-- Kolmogorov's 1925 special (classical) logic `ℌ` embeds into `ClassicalProves`. -/
theorem kolmogorov1925_H_to_classical {A : Kolmogorov1925.Formula}
    (h : Kolmogorov1925.Proves .H ∅ A) : ClassicalProves (embed1925 A) := by
  induction h with
  | hyp hA => exact nomatch hA
  | ax1 a b => exact ⟨.ax2_14 (embed1925 b) (embed1925 a)⟩
  | ax2 a b =>
    exact ⟨Derives.toProof <| Derives.deduction <| Derives.deduction <|
      .mp (a := embed1925 a)
        (.mp (a := embed1925 a) (.hyp (by simp [embed1925])) (.hyp (by simp [embed1925])))
        (.hyp (by simp [embed1925]))⟩
  | ax3 a b c =>
    exact ⟨Derives.toProof <| Derives.deduction <| Derives.deduction <| Derives.deduction <|
      .mp (a := embed1925 b)
        (.mp (a := embed1925 a) (.hyp (by simp [embed1925])) (.hyp (by simp [embed1925])))
        (.hyp (by simp [embed1925]))⟩
  | ax4 a b c =>
    exact ⟨Derives.toProof <| Derives.deduction <| Derives.deduction <| Derives.deduction <|
      .mp (a := embed1925 b) (.hyp (by simp [embed1925]))
        (.mp (a := embed1925 a) (.hyp (by simp [embed1925])) (.hyp (by simp [embed1925])))⟩
  | ax5 a b =>
    exact ⟨Proof.exportation (.ax4_11 (embed1925 a) (embed1925 b))⟩
  | ax6 a _ => exact ⟨.dne (embed1925 a) rfl⟩
  | mp _ _ ih₁ ih₂ => exact ih₁.elim fun d₁ => ih₂.elim fun d₂ => ⟨.mp d₁ d₂⟩

/-! ### 9. Soundness and completeness for Heyting algebras -/

/-- Evaluation of propositional formulas in an arbitrary Heyting algebra `H`. -/
def evalHeyting {H : Type} [HeytingAlgebra H] (v : ℕ → H) : Form → H
  | .var n => v n
  | .bot => ⊥
  | .and a b => evalHeyting v a ⊓ evalHeyting v b
  | .or a b => evalHeyting v a ⊔ evalHeyting v b
  | .imp a b => evalHeyting v a ⇨ evalHeyting v b

/-- **Algebraic soundness of Heyting's calculus:** every theorem of `HeytingProves` evaluates to
`⊤` under every valuation in every Heyting algebra. -/
theorem heyting_sound_heytingAlgebra {φ : Form} (h : HeytingProves φ)
    (H : Type) [HeytingAlgebra H] (v : ℕ → H) :
    evalHeyting v φ = ⊤ := by
  obtain ⟨d⟩ := h
  induction d with
  | ax2_1 a =>
    simp only [evalHeyting, himp_eq_top_iff]
    exact le_inf le_rfl le_rfl
  | ax2_11 a b =>
    simp only [evalHeyting, himp_eq_top_iff]
    exact le_of_eq (inf_comm _ _)
  | ax2_12 a b c =>
    simp only [evalHeyting, himp_eq_top_iff, le_himp_iff]
    exact le_inf
      (le_trans (inf_le_inf_left _ inf_le_left) himp_inf_le)
      (le_trans inf_le_right inf_le_right)
  | ax2_13 a b c =>
    simp only [evalHeyting, himp_eq_top_iff, le_himp_iff]
    have hb : ((evalHeyting v a ⇨ evalHeyting v b) ⊓ (evalHeyting v b ⇨ evalHeyting v c)) ⊓
        evalHeyting v a ≤ evalHeyting v b :=
      le_trans (inf_le_inf_right _ inf_le_left) himp_inf_le
    have hbc : ((evalHeyting v a ⇨ evalHeyting v b) ⊓ (evalHeyting v b ⇨ evalHeyting v c)) ⊓
        evalHeyting v a ≤ evalHeyting v b ⇨ evalHeyting v c :=
      le_trans inf_le_left inf_le_right
    exact le_trans (le_inf hbc hb) himp_inf_le
  | ax2_14 a b =>
    simp only [evalHeyting, himp_eq_top_iff, le_himp_iff]
    exact inf_le_left
  | ax2_15 a b =>
    simp only [evalHeyting, himp_eq_top_iff]
    exact inf_himp_le
  | ax3_1 a b =>
    simp only [evalHeyting, himp_eq_top_iff]
    exact le_sup_left
  | ax3_11 a b =>
    simp only [evalHeyting, himp_eq_top_iff]
    exact le_of_eq (sup_comm _ _)
  | ax3_12 a b c =>
    simp only [evalHeyting, himp_eq_top_iff, le_himp_iff]
    rw [inf_comm, ← le_himp_iff]
    refine sup_le ?_ ?_
    · rw [le_himp_iff, inf_comm]
      exact le_trans (inf_le_inf_right _ inf_le_left) himp_inf_le
    · rw [le_himp_iff, inf_comm]
      exact le_trans (inf_le_inf_right _ inf_le_right) himp_inf_le
  | ax4_1 a b _ =>
    simp only [evalHeyting, Form.neg, himp_eq_top_iff, le_himp_iff]
    exact le_trans himp_inf_le bot_le
  | ax4_11 a b =>
    simp only [evalHeyting, Form.neg, himp_eq_top_iff, le_himp_iff]
    have hb : ((evalHeyting v a ⇨ evalHeyting v b) ⊓ (evalHeyting v a ⇨ evalHeyting v b ⇨ ⊥)) ⊓
        evalHeyting v a ≤ evalHeyting v b :=
      le_trans (inf_le_inf_right _ inf_le_left) himp_inf_le
    have hnb : ((evalHeyting v a ⇨ evalHeyting v b) ⊓ (evalHeyting v a ⇨ evalHeyting v b ⇨ ⊥)) ⊓
        evalHeyting v a ≤ evalHeyting v b ⇨ ⊥ :=
      le_trans (inf_le_inf_right _ inf_le_right) himp_inf_le
    exact le_trans (le_inf hnb hb) himp_inf_le
  | dne _ hcl => exact nomatch hcl
  | mp _ _ ih₁ ih₂ =>
    simp only [evalHeyting, himp_eq_top_iff] at ih₁
    rw [ih₂] at ih₁
    exact top_le_iff.mp ih₁

/-- Provable equivalence in Heyting's calculus: `a ≃ b` iff `⊢ a ⊃ b` and `⊢ b ⊃ a`. -/
def HeytingEquiv (a b : Form) : Prop :=
  HeytingProves (a ⇒ b) ∧ HeytingProves (b ⇒ a)

/-- The setoid of propositional formulas modulo provable equivalence in Heyting's calculus. -/
def heytingSetoid : Setoid Form where
  r := HeytingEquiv
  iseqv :=
    { refl := fun a => ⟨⟨Proof.impSelf a⟩, ⟨Proof.impSelf a⟩⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h₁ h₂ =>
        ⟨h₁.1.elim fun d₁ => h₂.1.elim fun d₂ => ⟨Proof.impTrans d₁ d₂⟩,
         h₂.2.elim fun d₂ => h₁.2.elim fun d₁ => ⟨Proof.impTrans d₂ d₁⟩⟩ }

/-- The **Lindenbaum–Tarski algebra** of Heyting's propositional calculus: formulas modulo
provable equivalence. -/
def Lindenbaum : Type := Quotient heytingSetoid

/-- Canonical projection from formulas into the Lindenbaum–Tarski algebra. -/
def Lindenbaum.mk (φ : Form) : Lindenbaum := Quotient.mk heytingSetoid φ

theorem heytingProves_bot_imp (a : Form) : HeytingProves (Form.bot ⇒ a) :=
  ⟨.mp (.ax4_1 .bot a (by decide)) (Proof.impSelf .bot)⟩

theorem heytingProves_imp_top (a : Form) : HeytingProves (a ⇒ (Form.bot ⇒ Form.bot)) :=
  ⟨.mp (.ax2_14 a (.bot ⇒ .bot)) (Proof.impSelf .bot)⟩

theorem heytingProves_importation {a b c : Form}
    (h : HeytingProves (a ⇒ (b ⇒ c))) : HeytingProves ((a ⋏ b) ⇒ c) :=
  h.elim fun d =>
    ⟨Derives.toProof <| Derives.deduction <|
      .mp (a := b)
        (.mp (a := a) (.ax d) (.mp (.ax (Proof.andElimLeft a b)) (.hyp (by simp))))
        (.mp (.ax (Proof.andElimRight a b)) (.hyp (by simp)))⟩

theorem heytingProves_and_congr {a₁ a₂ b₁ b₂ : Form}
    (ha : HeytingProves (a₁ ⇒ a₂)) (hb : HeytingProves (b₁ ⇒ b₂)) :
    HeytingProves ((a₁ ⋏ b₁) ⇒ (a₂ ⋏ b₂)) :=
  ha.elim fun da => hb.elim fun db =>
    ⟨Proof.andPair (Proof.impTrans (Proof.andElimLeft a₁ b₁) da)
      (Proof.impTrans (Proof.andElimRight a₁ b₁) db)⟩

theorem heytingProves_or_congr {a₁ a₂ b₁ b₂ : Form}
    (ha : HeytingProves (a₁ ⇒ a₂)) (hb : HeytingProves (b₁ ⇒ b₂)) :
    HeytingProves ((a₁ ⋎ b₁) ⇒ (a₂ ⋎ b₂)) :=
  ha.elim fun da => hb.elim fun db =>
    ⟨.mp (.ax3_12 a₁ b₁ (a₂ ⋎ b₂))
      (Proof.andIntro
        (Proof.impTrans da (.ax3_1 a₂ b₂))
        (Proof.impTrans db (Proof.impTrans (.ax3_1 b₂ a₂) (.ax3_11 b₂ a₂))))⟩

theorem heytingProves_imp_congr {a₁ a₂ b₁ b₂ : Form}
    (ha : HeytingProves (a₂ ⇒ a₁)) (hb : HeytingProves (b₁ ⇒ b₂)) :
    HeytingProves ((a₁ ⇒ b₁) ⇒ (a₂ ⇒ b₂)) :=
  ha.elim fun da => hb.elim fun db =>
    ⟨Derives.toProof <| Derives.deduction <| Derives.deduction <|
      .mp (.ax db) (.mp (a := a₁) (.hyp (by simp)) (.mp (.ax da) (.hyp (by simp))))⟩

/-- The Lindenbaum–Tarski algebra `Lindenbaum` carries a genuine Mathlib `HeytingAlgebra`
structure, with `≤` given by provable implication, `⊓` by `⋏`, `⊔` by `⋎`, `⇨` by `⇒`, `⊥` by
`bot`, `⊤` by `bot ⇒ bot`, and `ᶜ` by `∼`. -/
instance : HeytingAlgebra Lindenbaum where
  le := Quotient.lift₂ (fun a b => HeytingProves (a ⇒ b)) fun a₁ b₁ a₂ b₂ ha hb =>
    propext
      ⟨fun h => ha.2.elim fun d₁ => h.elim fun d₂ => hb.1.elim fun d₃ =>
          ⟨Proof.impTrans d₁ (Proof.impTrans d₂ d₃)⟩,
       fun h => ha.1.elim fun d₁ => h.elim fun d₂ => hb.2.elim fun d₃ =>
          ⟨Proof.impTrans d₁ (Proof.impTrans d₂ d₃)⟩⟩
  le_refl := Quotient.ind fun a => ⟨Proof.impSelf a⟩
  le_trans := Quotient.ind fun _ => Quotient.ind fun _ => Quotient.ind fun _ h₁ h₂ =>
    h₁.elim fun d₁ => h₂.elim fun d₂ => ⟨Proof.impTrans d₁ d₂⟩
  le_antisymm := Quotient.ind fun _ => Quotient.ind fun _ h₁ h₂ =>
    Quotient.sound ⟨h₁, h₂⟩
  sup := Quotient.lift₂ (fun a b => Lindenbaum.mk (a ⋎ b)) fun _ _ _ _ ha hb =>
    Quotient.sound ⟨heytingProves_or_congr ha.1 hb.1, heytingProves_or_congr ha.2 hb.2⟩
  le_sup_left := Quotient.ind fun a => Quotient.ind fun b => ⟨.ax3_1 a b⟩
  le_sup_right := Quotient.ind fun a => Quotient.ind fun b =>
    ⟨Proof.impTrans (.ax3_1 b a) (.ax3_11 b a)⟩
  sup_le := Quotient.ind fun a => Quotient.ind fun b => Quotient.ind fun c hac hbc =>
    hac.elim fun dac => hbc.elim fun dbc => ⟨.mp (.ax3_12 a b c) (Proof.andIntro dac dbc)⟩
  inf := Quotient.lift₂ (fun a b => Lindenbaum.mk (a ⋏ b)) fun _ _ _ _ ha hb =>
    Quotient.sound ⟨heytingProves_and_congr ha.1 hb.1, heytingProves_and_congr ha.2 hb.2⟩
  inf_le_left := Quotient.ind fun a => Quotient.ind fun b => ⟨Proof.andElimLeft a b⟩
  inf_le_right := Quotient.ind fun a => Quotient.ind fun b => ⟨Proof.andElimRight a b⟩
  le_inf := Quotient.ind fun _ => Quotient.ind fun _ => Quotient.ind fun _ ha hb =>
    ha.elim fun da => hb.elim fun db => ⟨Proof.andPair da db⟩
  top := Lindenbaum.mk (Form.bot ⇒ Form.bot)
  le_top := Quotient.ind fun a => heytingProves_imp_top a
  himp := Quotient.lift₂ (fun a b => Lindenbaum.mk (a ⇒ b)) fun _ _ _ _ ha hb =>
    Quotient.sound ⟨heytingProves_imp_congr ha.2 hb.1, heytingProves_imp_congr ha.1 hb.2⟩
  le_himp_iff := Quotient.ind fun _ => Quotient.ind fun _ => Quotient.ind fun _ =>
    ⟨heytingProves_importation, fun h => h.elim fun d => ⟨Proof.exportation d⟩⟩
  bot := Lindenbaum.mk Form.bot
  bot_le := Quotient.ind fun a => heytingProves_bot_imp a
  compl := Quotient.lift (fun a => Lindenbaum.mk (∼a)) fun _ _ ha =>
    Quotient.sound
      ⟨heytingProves_imp_congr ha.2 ⟨Proof.impSelf .bot⟩,
       heytingProves_imp_congr ha.1 ⟨Proof.impSelf .bot⟩⟩
  himp_bot := Quotient.ind fun _ => rfl

/-- Evaluating any formula in the Lindenbaum–Tarski algebra under the canonical variable
assignment `n ↦ ⟦var n⟧` recovers its own equivalence class `⟦φ⟧`. -/
theorem evalHeyting_lindenbaum (φ : Form) :
    evalHeyting (fun n => Lindenbaum.mk (Form.var n)) φ = Lindenbaum.mk φ := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | and _ _ iha ihb => simp only [evalHeyting, iha, ihb]; rfl
  | or _ _ iha ihb => simp only [evalHeyting, iha, ihb]; rfl
  | imp _ _ iha ihb => simp only [evalHeyting, iha, ihb]; rfl

/-- **Algebraic completeness of Heyting's calculus:** if a propositional formula evaluates to `⊤`
under every valuation in every Heyting algebra, then it is provable in Heyting's calculus. -/
theorem heyting_complete_heytingAlgebra {φ : Form}
    (h : ∀ (H : Type) [HeytingAlgebra H] (v : ℕ → H), evalHeyting v φ = ⊤) :
    HeytingProves φ := by
  have hv := h Lindenbaum (fun n => Lindenbaum.mk (Form.var n))
  rw [evalHeyting_lindenbaum] at hv
  have heq : HeytingEquiv φ (Form.bot ⇒ Form.bot) := Quotient.exact hv
  exact heq.2.elim fun d => ⟨.mp d (Proof.impSelf .bot)⟩

/-- **Algebraic soundness and completeness theorem:** a propositional formula is provable in
Heyting's 1930 calculus if and only if it evaluates to `⊤` in every Heyting algebra. -/
theorem heyting_iff_heytingAlgebra (φ : Form) :
    HeytingProves φ ↔ ∀ (H : Type) [HeytingAlgebra H] (v : ℕ → H), evalHeyting v φ = ⊤ :=
  ⟨fun h => heyting_sound_heytingAlgebra h, heyting_complete_heytingAlgebra⟩

/-! ### 10. Quantified problems: intuitionistic predicate logic and BHK semantics (§ 1–§ 2) -/

/-- First-order quantified problem schemes with `n` free individual variables (de Bruijn
indexed): `m`-ary predicate variables `pred k m args`, the contradiction problem `bot`,
conjunction, disjunction, implication, universal quantification `all`, and existential
quantification `ex`. -/
inductive QForm : ℕ → Type
  | pred {n : ℕ} (k m : ℕ) (args : Fin m → Fin n) : QForm n
  | bot {n : ℕ} : QForm n
  | and {n : ℕ} : QForm n → QForm n → QForm n
  | or {n : ℕ} : QForm n → QForm n → QForm n
  | imp {n : ℕ} : QForm n → QForm n → QForm n
  | all {n : ℕ} : QForm (n + 1) → QForm n
  | ex {n : ℕ} : QForm (n + 1) → QForm n

/-- Negation `¬a` on quantified problem schemes, defined as `a ⊃ ⊥`. -/
def QForm.neg {n : ℕ} (a : QForm n) : QForm n :=
  QForm.imp a QForm.bot

/-- Biconditional `a ↔ b` on quantified problem schemes, defined as `(a ⊃ b) ∧ (b ⊃ a)`. -/
def QForm.iff {n : ℕ} (a b : QForm n) : QForm n :=
  QForm.and (QForm.imp a b) (QForm.imp b a)

/-- Nullary atomic proposition `Q_k` (independent of individual variables). -/
def QForm.prop {n : ℕ} (k : ℕ) : QForm n :=
  QForm.pred k 0 Fin.elim0

/-- Unary atomic predicate `P_k(x_i)`. -/
def QForm.unary {n : ℕ} (k : ℕ) (i : Fin n) : QForm n :=
  QForm.pred k 1 (fun _ => i)

/-- Lift a variable renaming under a quantifier binder (`0 ↦ 0`, `i + 1 ↦ (f i) + 1`). -/
def liftRen {n m : ℕ} (f : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i => (f i).succ)

/-- Rename the free individual variables of a quantified problem scheme. -/
def QForm.rename {n m : ℕ} (f : Fin n → Fin m) : QForm n → QForm m
  | .pred k ar args => .pred k ar (f ∘ args)
  | .bot => .bot
  | .and a b => .and (a.rename f) (b.rename f)
  | .or a b => .or (a.rename f) (b.rename f)
  | .imp a b => .imp (a.rename f) (b.rename f)
  | .all a => .all (a.rename (liftRen f))
  | .ex a => .ex (a.rename (liftRen f))

/-- Weaken a quantified problem scheme from `n` to `n + 1` free variables (variable `0` is not
free in the weakened formula). -/
def QForm.weaken {n : ℕ} (φ : QForm n) : QForm (n + 1) :=
  φ.rename Fin.succ

/-- Instantiate the bound variable `0` of `φ : QForm (n + 1)` with the free variable `t : Fin n`. -/
def QForm.subst0 {n : ℕ} (t : Fin n) (φ : QForm (n + 1)) : QForm n :=
  φ.rename (Fin.cases t id)

/-- Prepend a domain element `x` to a variable assignment `env : Fin n → D`. -/
def envCons {D : Type} {n : ℕ} (x : D) (env : Fin n → D) : Fin (n + 1) → D :=
  Fin.cases x env

theorem liftRen_id (n : ℕ) : liftRen (id : Fin n → Fin n) = id := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

theorem liftRen_comp {n m k : ℕ} (f : Fin n → Fin m) (g : Fin m → Fin k) :
    liftRen g ∘ liftRen f = liftRen (g ∘ f) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

theorem QForm.rename_id {n : ℕ} (φ : QForm n) : φ.rename id = φ := by
  induction φ with
  | pred _ _ _ => rfl
  | bot => rfl
  | and _ _ iha ihb => simp only [QForm.rename, iha, ihb]
  | or _ _ iha ihb => simp only [QForm.rename, iha, ihb]
  | imp _ _ iha ihb => simp only [QForm.rename, iha, ihb]
  | all _ ih => simp only [QForm.rename, liftRen_id, ih]
  | ex _ ih => simp only [QForm.rename, liftRen_id, ih]

theorem QForm.rename_comp {n m k : ℕ} (f : Fin n → Fin m) (g : Fin m → Fin k)
    (φ : QForm n) : (φ.rename f).rename g = φ.rename (g ∘ f) := by
  induction φ generalizing m k with
  | pred _ _ _ => rfl
  | bot => rfl
  | and _ _ iha ihb => simp only [QForm.rename, iha, ihb]
  | or _ _ iha ihb => simp only [QForm.rename, iha, ihb]
  | imp _ _ iha ihb => simp only [QForm.rename, iha, ihb]
  | all _ ih => simp only [QForm.rename, ih, liftRen_comp]
  | ex _ ih => simp only [QForm.rename, ih, liftRen_comp]

theorem QForm.subst0_zero_lift_succ {n : ℕ} (φ : QForm (n + 1)) :
    (φ.rename (liftRen Fin.succ)).subst0 (0 : Fin (n + 1)) = φ := by
  unfold QForm.subst0
  rw [QForm.rename_comp]
  have h : Fin.cases (0 : Fin (n + 1)) id ∘ liftRen Fin.succ = id := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl
  rw [h, QForm.rename_id]

theorem cons_comp_liftRen {D : Type} {n m : ℕ} (x : D) (env : Fin m → D)
    (f : Fin n → Fin m) :
    envCons x env ∘ liftRen f = envCons x (env ∘ f) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

theorem comp_cases_id {D : Type} {n : ℕ} (env : Fin n → D) (t : Fin n) :
    env ∘ Fin.cases t id = envCons (env t) env := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

/-- Type-valued Hilbert derivations in intuitionistic predicate logic: Heyting's propositional
axioms `2.1`–`4.11` with modus ponens, extended by the Bernays–Heyting quantifier axioms and
rules for `∀` and `∃`. -/
inductive QProof : ∀ {n : ℕ}, QForm n → Type
  /-- Heyting 2.1: `a ⊃ (a ∧ a)`. -/
  | ax2_1 {n : ℕ} (a : QForm n) : QProof (a.imp (a.and a))
  /-- Heyting 2.11: `(a ∧ b) ⊃ (b ∧ a)`. -/
  | ax2_11 {n : ℕ} (a b : QForm n) : QProof ((a.and b).imp (b.and a))
  /-- Heyting 2.12: `(a ⊃ b) ⊃ ((a ∧ c) ⊃ (b ∧ c))`. -/
  | ax2_12 {n : ℕ} (a b c : QForm n) : QProof ((a.imp b).imp ((a.and c).imp (b.and c)))
  /-- Heyting 2.13: `((a ⊃ b) ∧ (b ⊃ c)) ⊃ (a ⊃ c)`. -/
  | ax2_13 {n : ℕ} (a b c : QForm n) : QProof (((a.imp b).and (b.imp c)).imp (a.imp c))
  /-- Heyting 2.14: `b ⊃ (a ⊃ b)`. -/
  | ax2_14 {n : ℕ} (a b : QForm n) : QProof (b.imp (a.imp b))
  /-- Heyting 2.15: `(a ∧ (a ⊃ b)) ⊃ b`. -/
  | ax2_15 {n : ℕ} (a b : QForm n) : QProof ((a.and (a.imp b)).imp b)
  /-- Heyting 3.1: `a ⊃ (a ∨ b)`. -/
  | ax3_1 {n : ℕ} (a b : QForm n) : QProof (a.imp (a.or b))
  /-- Heyting 3.11: `(a ∨ b) ⊃ (b ∨ a)`. -/
  | ax3_11 {n : ℕ} (a b : QForm n) : QProof ((a.or b).imp (b.or a))
  /-- Heyting 3.12: `((a ⊃ c) ∧ (b ⊃ c)) ⊃ ((a ∨ b) ⊃ c)`. -/
  | ax3_12 {n : ℕ} (a b c : QForm n) : QProof (((a.imp c).and (b.imp c)).imp ((a.or b).imp c))
  /-- Heyting 4.1: `¬a ⊃ (a ⊃ b)`. -/
  | ax4_1 {n : ℕ} (a b : QForm n) : QProof (a.neg.imp (a.imp b))
  /-- Heyting 4.11: `((a ⊃ b) ∧ (a ⊃ ¬b)) ⊃ ¬a`. -/
  | ax4_11 {n : ℕ} (a b : QForm n) : QProof (((a.imp b).and (a.imp b.neg)).imp a.neg)
  /-- Modus ponens: from `a ⊃ b` and `a`, infer `b`. -/
  | mp {n : ℕ} {a b : QForm n} : QProof (a.imp b) → QProof a → QProof b
  /-- Universal instantiation: `(∀ x, φ(x)) ⊃ φ(t)`. -/
  | allElim {n : ℕ} (φ : QForm (n + 1)) (t : Fin n) : QProof (φ.all.imp (φ.subst0 t))
  /-- Universal generalization (Bernays rule): from `ψ ⊃ φ(x)` with `x` not free in `ψ`,
  infer `ψ ⊃ ∀ x, φ(x)`. -/
  | allIntro {n : ℕ} {ψ : QForm n} {φ : QForm (n + 1)} :
      QProof (ψ.weaken.imp φ) → QProof (ψ.imp φ.all)
  /-- Existential introduction: `φ(t) ⊃ ∃ x, φ(x)`. -/
  | exIntro {n : ℕ} (φ : QForm (n + 1)) (t : Fin n) : QProof ((φ.subst0 t).imp φ.ex)
  /-- Existential elimination (Bernays rule): from `φ(x) ⊃ ψ` with `x` not free in `ψ`,
  infer `(∃ x, φ(x)) ⊃ ψ`. -/
  | exElim {n : ℕ} {φ : QForm (n + 1)} {ψ : QForm n} :
      QProof (φ.imp ψ.weaken) → QProof (φ.ex.imp ψ)

/-- Provability in intuitionistic predicate logic. -/
def QHeytingProves {n : ℕ} (φ : QForm n) : Prop := Nonempty (QProof φ)

/-- **Kolmogorov's constructive BHK interpretation of quantified problems (§ 1–§ 2):** over a
domain `D : Type`, a universal problem `∀ x, φ(x)` is the dependent product `(x : D) → evalQ ...`
(a uniform method solving `φ(x)` for every `x : D`), and an existential problem `∃ x, φ(x)` is
the dependent sum `Σ x : D, evalQ ...` (a witness `x : D` paired with a solution of `φ(x)`). -/
def evalQ {D : Type} (I : (k m : ℕ) → (Fin m → D) → Type) :
    ∀ {n : ℕ}, (Fin n → D) → QForm n → Type
  | _, env, .pred k m args => I k m (env ∘ args)
  | _, _, .bot => PEmpty
  | _, env, .and a b => evalQ I env a × evalQ I env b
  | _, env, .or a b => evalQ I env a ⊕ evalQ I env b
  | _, env, .imp a b => evalQ I env a → evalQ I env b
  | _, env, .all a => (x : D) → evalQ I (envCons x env) a
  | _, env, .ex a => Σ x : D, evalQ I (envCons x env) a

theorem evalQ_rename {D : Type} (I : (k m : ℕ) → (Fin m → D) → Type)
    {n m : ℕ} (f : Fin n → Fin m) (env : Fin m → D) (φ : QForm n) :
    evalQ I env (φ.rename f) = evalQ I (env ∘ f) φ := by
  induction φ generalizing m with
  | pred _ _ _ => rfl
  | bot => rfl
  | and _ _ iha ihb => simp only [QForm.rename, evalQ, iha, ihb]
  | or _ _ iha ihb => simp only [QForm.rename, evalQ, iha, ihb]
  | imp _ _ iha ihb => simp only [QForm.rename, evalQ, iha, ihb]
  | all _ ih =>
    simp only [QForm.rename, evalQ]
    exact congrArg (fun P : D → Type => (x : D) → P x)
      (funext fun x => by rw [ih, cons_comp_liftRen])
  | ex _ ih =>
    simp only [QForm.rename, evalQ]
    congr 1
    funext x
    rw [ih, cons_comp_liftRen]

theorem evalQ_weaken {D : Type} (I : (k m : ℕ) → (Fin m → D) → Type)
    {n : ℕ} (env : Fin n → D) (x : D) (φ : QForm n) :
    evalQ I (envCons x env) φ.weaken = evalQ I env φ := by
  unfold QForm.weaken
  rw [evalQ_rename]
  rfl

theorem evalQ_subst0 {D : Type} (I : (k m : ℕ) → (Fin m → D) → Type)
    {n : ℕ} (env : Fin n → D) (t : Fin n) (φ : QForm (n + 1)) :
    evalQ I env (φ.subst0 t) = evalQ I (envCons (env t) env) φ := by
  unfold QForm.subst0
  rw [evalQ_rename, comp_cases_id]

/-- **Constructive BHK solution extractor for quantified problems:** every derivation in
intuitionistic predicate logic compiles into a uniform dependent solution in `evalQ`. -/
def solveQ {D : Type} (I : (k m : ℕ) → (Fin m → D) → Type)
    {n : ℕ} {φ : QForm n} (d : QProof φ) (env : Fin n → D) : evalQ I env φ :=
  match d with
  | .ax2_1 _ => fun x => (x, x)
  | .ax2_11 _ _ => fun ⟨x, y⟩ => (y, x)
  | .ax2_12 _ _ _ => fun f ⟨x, z⟩ => (f x, z)
  | .ax2_13 _ _ _ => fun ⟨f, g⟩ x => g (f x)
  | .ax2_14 _ _ => fun y _ => y
  | .ax2_15 _ _ => fun ⟨x, f⟩ => f x
  | .ax3_1 _ _ => Sum.inl
  | .ax3_11 _ _ => fun s => s.elim Sum.inr Sum.inl
  | .ax3_12 _ _ _ => fun ⟨f, g⟩ s => s.elim f g
  | .ax4_1 _ _ => fun hna ha => PEmpty.elim (hna ha)
  | .ax4_11 _ _ => fun ⟨f, g⟩ ha => g ha (f ha)
  | .mp d₁ d₂ => solveQ I d₁ env (solveQ I d₂ env)
  | .allElim φ t => fun h => (evalQ_subst0 I env t φ).symm ▸ h (env t)
  | .allIntro d => fun hψ x => solveQ I d (envCons x env) ((evalQ_weaken I env x _).symm ▸ hψ)
  | .exIntro φ t => fun h => ⟨env t, (evalQ_subst0 I env t φ) ▸ h⟩
  | .exElim d => fun ⟨x, hx⟩ => (evalQ_weaken I env x _) ▸ solveQ I d (envCons x env) hx

/-- **Soundness of intuitionistic predicate logic for Kolmogorov's quantified problem semantics:**
every theorem of `QHeytingProves` is uniformly solvable over every domain `D : Type` and predicate
interpretation `I`. -/
theorem soundnessQ {n : ℕ} {φ : QForm n} (h : QHeytingProves φ)
    {D : Type} (I : (k m : ℕ) → (Fin m → D) → Type) (env : Fin n → D) :
    Nonempty (evalQ I env φ) :=
  h.elim fun d => ⟨solveQ I d env⟩

namespace QProof

/-- Adjunction rule for `QProof`. -/
def andIntro {n : ℕ} {a b : QForm n} (ha : QProof a) (hb : QProof b) : QProof (a.and b) :=
  .mp (.ax2_11 b a)
    (.mp (.mp (.ax2_12 a b a) (.mp (.ax2_14 a b) hb)) (.mp (.ax2_1 a) ha))

/-- Transitivity of implication for `QProof`. -/
def impTrans {n : ℕ} {a b c : QForm n} (hab : QProof (a.imp b)) (hbc : QProof (b.imp c)) :
    QProof (a.imp c) :=
  .mp (.ax2_13 a b c) (andIntro hab hbc)

/-- Right conjunction elimination for `QProof`. -/
def andElimRight {n : ℕ} (a b : QForm n) : QProof ((a.and b).imp b) :=
  impTrans (.ax2_11 a b)
    (impTrans (.mp (.ax2_12 b (a.imp b) a) (.ax2_14 a b))
      (impTrans (.ax2_11 (a.imp b) a) (.ax2_15 a b)))

/-- Left conjunction elimination for `QProof`. -/
def andElimLeft {n : ℕ} (a b : QForm n) : QProof ((a.and b).imp a) :=
  impTrans (.ax2_11 a b) (andElimRight b a)

/-- Pairing under an antecedent for `QProof`. -/
def andPair {n : ℕ} {c a b : QForm n} (ha : QProof (c.imp a)) (hb : QProof (c.imp b)) :
    QProof (c.imp (a.and b)) :=
  impTrans (.ax2_1 c)
    (impTrans (.mp (.ax2_12 c a c) ha)
      (impTrans (.ax2_11 a c)
        (impTrans (.mp (.ax2_12 c b a) hb) (.ax2_11 b a))))

/-- Curried pairing for `QProof`. -/
def curryPair {n : ℕ} (a b : QForm n) : QProof (a.imp (b.imp (a.and b))) :=
  impTrans
    (andPair
      (.mp (.ax2_14 a (b.imp (b.and b))) (.ax2_1 b))
      (impTrans (.ax2_14 b a) (.ax2_12 b a b)))
    (.ax2_13 b (b.and b) (a.and b))

/-- Exportation (currying) for `QProof`. -/
def exportation {n : ℕ} {a b c : QForm n} (h : QProof ((a.and b).imp c)) :
    QProof (a.imp (b.imp c)) :=
  impTrans (andPair (curryPair a b) (.mp (.ax2_14 a ((a.and b).imp c)) h))
    (.ax2_13 b (a.and b) c)

/-- Swapping the two antecedents of a curried implication: `(a ⊃ (b ⊃ c)) → (b ⊃ (a ⊃ c))`. -/
def impSwap {n : ℕ} {a b c : QForm n} (h : QProof (a.imp (b.imp c))) :
    QProof (b.imp (a.imp c)) :=
  exportation
    (impTrans
      (andPair (andElimLeft b a) (impTrans (andElimRight b a) h))
      (.ax2_15 b c))

/-- Instantiating a weakened universal quantifier with the fresh variable `0`:
`weaken (∀ x, φ) ⊃ φ`. -/
def weakenAllElim {n : ℕ} (φ : QForm (n + 1)) : QProof (φ.all.weaken.imp φ) :=
  cast (congrArg (fun ψ => QProof (φ.all.weaken.imp ψ)) (QForm.subst0_zero_lift_succ φ))
    (.allElim (φ.rename (liftRen Fin.succ)) (0 : Fin (n + 1)))

/-- Introducing a weakened existential quantifier from the fresh variable `0`:
`φ ⊃ weaken (∃ x, φ)`. -/
def weakenExIntro {n : ℕ} (φ : QForm (n + 1)) : QProof (φ.imp φ.ex.weaken) :=
  cast (congrArg (fun ψ => QProof (ψ.imp φ.ex.weaken)) (QForm.subst0_zero_lift_succ φ))
    (.exIntro (φ.rename (liftRen Fin.succ)) (0 : Fin (n + 1)))

end QProof

/-- **Currying law for existential problems:** `((∃ x, P x) ⊃ Q) ↔ (∀ x, P x ⊃ Q)` (for `x` not
free in `Q`) is provable in intuitionistic predicate logic. -/
theorem qheyting_ex_imp_iff_all_imp {n : ℕ} (φ : QForm (n + 1)) (ψ : QForm n) :
    QHeytingProves ((φ.ex.imp ψ).iff (φ.imp ψ.weaken).all) := by
  refine ⟨QProof.andIntro ?_ ?_⟩
  · refine .allIntro (QProof.impSwap ?_)
    have h₁ : QProof (φ.imp φ.ex.weaken) := QProof.weakenExIntro φ
    have h₂ : QProof ((φ.ex.weaken.imp ψ.weaken).imp (φ.imp ψ.weaken)) :=
      QProof.impSwap
        (QProof.exportation
          (QProof.impTrans
            (QProof.andPair
              (QProof.impTrans (QProof.andElimLeft φ (φ.ex.weaken.imp ψ.weaken)) h₁)
              (QProof.andElimRight φ (φ.ex.weaken.imp ψ.weaken)))
            (.ax2_15 φ.ex.weaken ψ.weaken)))
    exact QProof.impSwap h₂
  · refine QProof.impSwap (.exElim (QProof.impSwap ?_))
    exact QProof.weakenAllElim (φ.imp ψ.weaken)

/-- **Intuitionistic De Morgan law for existential problems:** `¬(∃ x, P x) ↔ ∀ x, ¬P x` is
provable in intuitionistic predicate logic. -/
theorem qheyting_not_ex_iff_all_not {n : ℕ} (φ : QForm (n + 1)) :
    QHeytingProves (φ.ex.neg.iff φ.neg.all) :=
  qheyting_ex_imp_iff_all_imp φ .bot

/-- **Constructive counterexample law:** `(∃ x, ¬P x) ⊃ ¬(∀ x, P x)` is provable in
intuitionistic predicate logic. -/
theorem qheyting_ex_not_imp_not_all {n : ℕ} (φ : QForm (n + 1)) :
    QHeytingProves (φ.neg.ex.imp φ.all.neg) := by
  refine ⟨.exElim ?_⟩
  have h₁ : QProof (φ.all.weaken.imp φ) := QProof.weakenAllElim φ
  exact QProof.exportation
    (QProof.impTrans
      (QProof.andPair
        (QProof.impTrans (QProof.andElimRight φ.neg φ.all.weaken) h₁)
        (QProof.andElimLeft φ.neg φ.all.weaken))
      (.ax2_15 φ .bot))

/-- Constant-domain Kripke model for intuitionistic predicate logic: a preordered set of worlds
`W`, a domain `D`, and a monotone predicate interpretation `val`. -/
structure KripkeModel : Type 1 where
  W : Type
  D : Type
  le : W → W → Prop
  le_refl : ∀ w, le w w
  le_trans : ∀ w₁ w₂ w₃, le w₁ w₂ → le w₂ w₃ → le w₁ w₃
  val : W → (k m : ℕ) → (Fin m → D) → Prop
  val_mono : ∀ {w w' k m args}, le w w' → val w k m args → val w' k m args

/-- Kripke forcing relation `w ⊩ φ[env]` for quantified problem schemes. -/
def forces (M : KripkeModel) (w : M.W) : ∀ {n : ℕ}, (Fin n → M.D) → QForm n → Prop
  | _, env, .pred k m args => M.val w k m (env ∘ args)
  | _, _, .bot => False
  | _, env, .and a b => forces M w env a ∧ forces M w env b
  | _, env, .or a b => forces M w env a ∨ forces M w env b
  | _, env, .imp a b => ∀ w', M.le w w' → forces M w' env a → forces M w' env b
  | _, env, .all a => ∀ x : M.D, forces M w (envCons x env) a
  | _, env, .ex a => ∃ x : M.D, forces M w (envCons x env) a

theorem forces_mono (M : KripkeModel) {w w' : M.W} (hle : M.le w w')
    {n : ℕ} (env : Fin n → M.D) (φ : QForm n) (h : forces M w env φ) :
    forces M w' env φ := by
  induction φ generalizing w w' with
  | pred _ _ _ => exact M.val_mono hle h
  | bot => exact h
  | and _ _ iha ihb => exact ⟨iha hle env h.1, ihb hle env h.2⟩
  | or _ _ iha ihb => exact h.elim (fun ha => Or.inl (iha hle env ha)) (fun hb => Or.inr (ihb hle env hb))
  | imp _ _ _ _ => exact fun w'' hle' ha => h w'' (M.le_trans w w' w'' hle hle') ha
  | all _ ih => exact fun x => ih hle (envCons x env) (h x)
  | ex _ ih => exact h.elim fun x hx => ⟨x, ih hle (envCons x env) hx⟩

theorem forces_rename (M : KripkeModel) (w : M.W)
    {n m : ℕ} (f : Fin n → Fin m) (env : Fin m → M.D) (φ : QForm n) :
    forces M w env (φ.rename f) ↔ forces M w (env ∘ f) φ := by
  induction φ generalizing w m with
  | pred _ _ _ => exact Iff.rfl
  | bot => exact Iff.rfl
  | and _ _ iha ihb => exact and_congr (iha w f env) (ihb w f env)
  | or _ _ iha ihb => exact or_congr (iha w f env) (ihb w f env)
  | imp _ _ iha ihb =>
    exact forall_congr' fun w' => imp_congr_right fun _ =>
      imp_congr (iha w' f env) (ihb w' f env)
  | all _ ih =>
    refine forall_congr' fun x => ?_
    rw [ih, cons_comp_liftRen]
  | ex _ ih =>
    refine exists_congr fun x => ?_
    rw [ih, cons_comp_liftRen]

/-- **Kripke soundness of intuitionistic predicate logic:** every theorem of `QHeytingProves` is
forced at every world and environment of every Kripke model. -/
theorem sound_kripke {n : ℕ} {φ : QForm n} (h : QHeytingProves φ)
    (M : KripkeModel) (w : M.W) (env : Fin n → M.D) :
    forces M w env φ := by
  obtain ⟨d⟩ := h
  induction d generalizing w with
  | ax2_1 _ => exact fun _ _ ha => ⟨ha, ha⟩
  | ax2_11 _ _ => exact fun _ _ hab => ⟨hab.2, hab.1⟩
  | ax2_12 _ _ _ =>
    exact fun w₁ _ hab w₂ hle₂ hac => ⟨hab w₂ hle₂ hac.1, hac.2⟩
  | ax2_13 _ _ _ =>
    exact fun w₁ _ h w₂ hle₂ ha => h.2 w₂ hle₂ (h.1 w₂ hle₂ ha)
  | ax2_14 _ _ =>
    exact fun w₁ _ hb w₂ hle₂ _ => forces_mono M hle₂ env _ hb
  | ax2_15 _ _ =>
    exact fun w₁ _ h => h.2 w₁ (M.le_refl w₁) h.1
  | ax3_1 _ _ => exact fun _ _ ha => Or.inl ha
  | ax3_11 _ _ => exact fun _ _ h => h.elim Or.inr Or.inl
  | ax3_12 _ _ _ =>
    exact fun w₁ _ h w₂ hle₂ hab =>
      hab.elim (fun ha => h.1 w₂ hle₂ ha) (fun hb => h.2 w₂ hle₂ hb)
  | ax4_1 _ _ =>
    exact fun w₁ _ hna w₂ hle₂ ha => False.elim (hna w₂ hle₂ ha)
  | ax4_11 _ _ =>
    exact fun w₁ _ h w₂ hle₂ ha => h.2 w₂ hle₂ ha w₂ (M.le_refl w₂) (h.1 w₂ hle₂ ha)
  | mp _ _ ih₁ ih₂ =>
    exact ih₁ w env w (M.le_refl w) (ih₂ w env)
  | allElim φ t =>
    intro w₁ _ hall
    rw [QForm.subst0, forces_rename, comp_cases_id]
    exact hall (env t)
  | allIntro _ ih =>
    intro w₁ _ hψ x
    have hψ' : forces M w₁ (envCons x env) (QForm.weaken _) :=
      (forces_rename M w₁ Fin.succ (envCons x env) _).mpr hψ
    exact ih w₁ (envCons x env) w₁ (M.le_refl w₁) hψ'
  | exIntro φ t =>
    intro w₁ _ h
    rw [QForm.subst0, forces_rename, comp_cases_id] at h
    exact ⟨env t, h⟩
  | exElim _ ih =>
    intro w₁ _ hex
    obtain ⟨x, hx⟩ := hex
    have hψ' := ih w₁ (envCons x env) w₁ (M.le_refl w₁) hx
    exact (forces_rename M w₁ Fin.succ (envCons x env) _).mp hψ'

/-- **Failure of the classical De Morgan / drinker quantifier principle in intuitionistic
predicate logic:** `¬(∀ x, P x) ⊃ ∃ x, ¬P x` is **not** provable in `QHeytingProves`.
Refuted by the Kripke model over worlds `Option ℕ` (`none ≤ some n`) and domain `ℕ` where
`P(k)` is forced at `some n` iff `k ≠ n` (and never at `none`). -/
theorem not_qheyting_not_all_to_ex_not :
    ¬ QHeytingProves ((QForm.unary (n := 1) 0 0).all.neg.imp (QForm.unary (n := 1) 0 0).neg.ex) := by
  intro h
  let M : KripkeModel :=
    { W := Option ℕ
      D := ℕ
      le := fun w₁ w₂ => w₁ = none ∨ w₁ = w₂
      le_refl := fun _ => Or.inr rfl
      le_trans := fun _ _ _ h₁ h₂ => by
        rcases h₁ with rfl | rfl
        · exact Or.inl rfl
        · exact h₂
      val := fun w k m args =>
        match w, k, m with
        | some n, 0, 1 => args ⟨0, by decide⟩ ≠ n
        | _, _, _ => False
      val_mono := fun {w w' k m args} hle hv => by
        cases w with
        | none => cases hv
        | some n =>
          rcases hle with hnone | rfl
          · cases hnone
          · exact hv }
  have hf := sound_kripke h M none Fin.elim0
  have hnotall : forces M none Fin.elim0 (QForm.unary (n := 1) 0 0).all.neg := by
    intro w' _ hall
    cases w' with
    | none => exact hall 0
    | some n => exact hall n rfl
  obtain ⟨k, hk⟩ := hf none (Or.inl rfl) hnotall
  exact hk (some (k + 1)) (Or.inl rfl) (Nat.ne_of_lt (Nat.lt_succ_self k))

end SovietLean.Kolmogorov1932
