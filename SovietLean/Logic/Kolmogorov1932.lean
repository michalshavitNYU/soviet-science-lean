module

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

**Not formalized.** Kolmogorov's remarks in § 1–§ 2 on quantified problems (universal and
existential problems over a domain) and his informal philosophical discussion of Brouwer's
intuitionism.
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

end SovietLean.Kolmogorov1932
