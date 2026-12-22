## Background

In 1930 Arend Heyting published the first full formal axiomatization of Brouwer's intuitionistic
logic (*Die formalen Regeln der intuitionistischen Logik*). To mathematicians who did not share
Brouwer's philosophical rejection of the law of excluded middle, Heyting's calculus could look
like an arbitrary truncation of classical logic.

Two years later, Kolmogorov wrote this short German paper in *Mathematische Zeitschrift* to give
Heyting's formalism an independent, completely concrete meaning that any mathematician —
intuitionist or classical — can accept. Instead of reading formulas as theoretical propositions
that are "true" or "false", Kolmogorov reads them as **problems** (*Aufgaben*) to be solved.
This seven-page article is the historical origin of the Brouwer–Heyting–Kolmogorov (BHK)
interpretation and of the Curry–Howard "propositions as types" paradigm on which proof
assistants such as Lean are built.

## What the paper does

### § 1. The calculus of problems (*Aufgabenrechnung*)

Let $a, b, c, \ldots$ denote mathematical problems. Kolmogorov forms compound problems with four
operations:

- $a \land b$: solve both $a$ and $b$;
- $a \lor b$: solve at least one of $a$ and $b$ (exhibiting which one is solved);
- $a \supset b$: reduce the solution of $b$ to the solution of $a$ — i.e., given any solution of
  $a$, produce a solution of $b$;
- $\neg a$: assuming a solution of $a$ is given, obtain a contradiction.

A formula built from problem variables is *generally solvable* if one can exhibit a single
general method that solves it for arbitrary problems $a, b, c, \ldots$. Kolmogorov takes
Heyting's 1930 propositional axioms:

- **2.1** $a \supset (a \land a)$,
- **2.11** $(a \land b) \supset (b \land a)$,
- **2.12** $(a \supset b) \supset ((a \land c) \supset (b \land c))$,
- **2.13** $((a \supset b) \land (b \supset c)) \supset (a \supset c)$,
- **2.14** $b \supset (a \supset b)$,
- **2.15** $(a \land (a \supset b)) \supset b$,
- **3.1** $a \supset (a \lor b)$,
- **3.11** $(a \lor b) \supset (b \lor a)$,
- **3.12** $((a \supset c) \land (b \supset c)) \supset ((a \lor b) \supset c)$,
- **4.1** $\neg a \supset (a \supset b)$,
- **4.11** $((a \supset b) \land (a \supset \neg b)) \supset \neg a$,

together with modus ponens, and observes that every axiom admits a general solution and that
modus ponens preserves general solvability. Thus Heyting's propositional calculus is sound for
the calculus of problems.

### § 2. Classical principles, double negation, and *ex falso quodlibet*

Kolmogorov then explains why classical laws fail as general problem schemes:

- **Excluded middle** $a \lor \neg a$ would demand a universal method that, for *every*
  mathematical problem $a$, either solves $a$ or proves that $a$ leads to a contradiction — an
  omniscient decision procedure.
- **Double negation elimination** $\neg\neg a \supset a$ fails because solving $\neg\neg a$ only
  shows that assuming $a$ to be unsolvable leads to a contradiction; it does not produce a
  solution of $a$.
- By contrast, the **double negation** $\neg\neg(a \lor \neg a)$ *is* generally solvable, and
  for negative problems $\neg a$ double negation does collapse ($\neg\neg\neg a \supset \neg a$,
  Brouwer's law). By Glivenko's theorem (1929), a propositional formula $\varphi$ is classically
  provable if and only if $\neg\neg\varphi$ is provable in Heyting's calculus.
- **Heyting's axiom 4.1** ($\neg a \supset (a \supset b)$, *ex falso quodlibet*) holds in the
  calculus of problems only by convention on the unsolvable contradiction problem: once a
  solution of $a$ is known to yield a contradiction, the conditional requirement "given a
  solution of $a$, solve $b$" is satisfied vacuously. Kolmogorov notes that his earlier 1925
  system $\mathfrak{B}$ (minimal logic; see `1925-kolmogorov-tertium-non-datur`) omitted this
  axiom.

## What the Lean file proves

The Lean file `SovietLean/Logic/Kolmogorov1932.lean` formalizes Heyting's 1930 propositional
calculus, Kolmogorov's problem interpretation directly inside Lean's type theory, the
unprovability of classical principles, Glivenko's theorem, the exact comparison with minimal
logic and Kolmogorov (1925), algebraic soundness and completeness of Heyting's propositional
calculus with respect to Heyting algebras (via the Lindenbaum–Tarski quotient algebra), and
Kolmogorov's remarks on quantified problems (intuitionistic predicate logic with dependent-type
BHK semantics, core intuitionistic quantifier laws, and a Kripke countermodel refuting the
classical principle $\neg(\forall x\, P(x)) \supset \exists x\, \neg P(x)$). Every listed result
is proved constructively (using neither `sorry` nor `Classical.choice`).

| Paper | Lean | Status |
|---|---|---|
| § 1: constructive solution for every Heyting derivation (`2.1`–`4.11` + MP) | `solve` | proved |
| § 1: soundness of Heyting's propositional calculus for the calculus of problems | `soundness` | proved |
| § 1: Heyting's adjunction rule `1.2` (`a, b ⊢ a ∧ b`) derived from `2.1`–`2.14` + MP | `and_intro_rule` | proved |
| § 2: double negation introduction $a \supset \neg\neg a$ | `dni_heyting` | proved |
| § 2: Brouwer's law $\neg\neg\neg a \supset \neg a$ | `tne_heyting` | proved |
| § 2: double negation of excluded middle $\neg\neg(a \lor \neg a)$ | `lem_dn_heyting` | proved |
| § 2: excluded middle $a \lor \neg a$ is not provable in Heyting's calculus | `not_heyting_lem` | proved |
| § 2: double negation elimination $\neg\neg a \supset a$ is not provable in Heyting's calculus | `not_heyting_dne` | proved |
| Peirce's law $((a \supset b) \supset a) \supset a$ is not provable in Heyting's calculus | `not_heyting_peirce` | proved |
| § 2: every Heyting theorem is classically valid | `heyting_sound_bool` | proved |
| § 2: Glivenko's theorem ($\vdash_{\text{Cl}} \varphi \iff \vdash_{\text{H}} \neg\neg\varphi$) | `glivenko` | proved |
| § 2: minimal logic (Heyting without `4.1`) is sound for any target problem $c$ | `solveMinimal`, `soundness_minimal` | proved |
| § 2: Heyting's axiom `4.1` ($\neg a \supset (a \supset b)$) is independent of minimal logic | `not_minimal_efq` | proved |
| Glivenko's theorem fails in minimal logic ($\neg\neg(\neg\neg a \supset a)$ requires `4.1`) | `not_minimal_glivenko` | proved |
| Kolmogorov's 1925 minimal logic $\mathfrak{B}$ embeds into Heyting without `4.1` | `kolmogorov1925_B_to_minimal` | proved |
| Kolmogorov's 1925 classical logic $\mathfrak{H}$ embeds into classical propositional calculus | `kolmogorov1925_H_to_classical` | proved |
| Algebraic soundness and completeness for Heyting algebras (via Lindenbaum–Tarski algebra) | `heyting_sound_heytingAlgebra`, `heyting_complete_heytingAlgebra`, `heyting_iff_heytingAlgebra` | proved |
| § 1–§ 2: constructive BHK solution extractor & soundness for quantified problems ($\forall$ as $\Pi$, $\exists$ as $\Sigma$) | `solveQ`, `soundnessQ` | proved |
| Intuitionistic quantifier laws ($(\exists x\,P x \supset Q) \leftrightarrow \forall x\,(P x \supset Q)$, $\neg\exists x\,P x \leftrightarrow \forall x\,\neg P x$, $\exists x\,\neg P x \supset \neg\forall x\,P x$) | `qheyting_ex_imp_iff_all_imp`, `qheyting_not_ex_iff_all_not`, `qheyting_ex_not_imp_not_all` | proved |
| Kripke soundness and unprovability of $\neg(\forall x\, P x) \supset \exists x\, \neg P x$ | `sound_kripke`, `not_qheyting_not_all_to_ex_not` | proved |

How the formal statements match the paper:

- **Syntax and systems.** `Form` has atomic variables `var n`, the contradiction problem `bot`,
  conjunction `⋏`, disjunction `⋎`, and implication `⇒`, with negation defined as
  `∼a := a ⇒ .bot`. `Proof S φ` is a `Type`-valued Hilbert derivation in one of three nested
  systems: `.minimal` (Heyting's axioms without `4.1`), `.heyting` (all 11 axioms `2.1`–`4.11`),
  and `.classical` (adding `∼∼a ⇒ a`). As in `Kolmogorov1925.lean`, axiom schemes replace the
  substitution rule. Heyting's adjunction rule `1.2` (`a, b ⊢ a ∧ b`) is not assumed as a
  primitive rule because it is derived from `2.1`, `2.11`, `2.12`, `2.14` and modus ponens
  (`and_intro_rule`).
- **Calculus of problems as types.** `eval ρ : Form → Type` interprets each variable $n$ as the
  type `ρ n : Type` of its solutions, `bot` as `PEmpty`, `⋏` as `×`, `⋎` as `⊕`, and `⇒` as `→`
  (so `∼a` is `eval ρ a → PEmpty`). Because `HeytingProof` lives in `Type`, `solve` compiles any
  formal derivation directly into a constructive term of `eval ρ φ` by structural recursion —
  the Curry–Howard correspondence in action — and `soundness` states the corresponding
  `Nonempty (eval ρ φ)` theorem for `HeytingProves`.
- **Refuting classical axioms.** In Lean's classical meta-logic, `Nonempty (eval ρ (a ⋎ ∼a))`
  holds pointwise for any fixed `ρ` by classical excluded middle, which reflects Kolmogorov's
  point that `a ∨ ¬a` fails as a *general constructive method*, not for individual classically
  decided instances. To prove formally that `a ⋎ ∼a`, `∼∼a ⇒ a`, and Peirce's law are
  unprovable in Heyting's calculus, we evaluate formulas in the 3-element Heyting algebra `H3`
  (`bot < mid < top`, equivalently the 2-world linear Kripke model), where every Heyting theorem
  takes value `top` (`sound_H3`) while all three classical principles take value `mid`.
- **Role of axiom `4.1` and connection to Kolmogorov (1925).** Replacing `PEmpty` by an
  arbitrary fixed problem `c : Type` gives `evalRel ρ c`, for which all axioms of minimal logic
  remain uniformly solvable (`solveMinimal`), while `4.1` fails for `c = PUnit`
  (`not_minimal_efq`). In `H3`, interpreting `bot` as `mid` similarly validates minimal logic
  (`sound_H3_minimal`) while refuting `∼∼(∼∼a ⇒ a)` (`not_minimal_glivenko`). This explains the
  structural contrast between Kolmogorov's 1925 and 1932 papers: Glivenko's single outer double
  negation requires `4.1`, whereas Kolmogorov's 1925 subformula-by-subformula translation
  (`SovietLean.Kolmogorov1925.kolmogorov`) works already in minimal logic $\mathfrak{B}$.
  Finally, `kolmogorov1925_B_to_minimal` and `kolmogorov1925_H_to_classical` formally embed the
  systems $\mathfrak{B}$ and $\mathfrak{H}$ of `SovietLean.Logic.Kolmogorov1925` into
  `MinimalProves` and `ClassicalProves`.
- **Algebraic soundness and completeness for Heyting algebras.** `evalHeyting` evaluates
  propositional formulas in any Mathlib `HeytingAlgebra H` (`bot ↦ ⊥`, `⋏ ↦ ⊓`, `⋎ ↦ ⊔`, `⇒ ↦ ⇨`),
  and `heyting_sound_heytingAlgebra` proves that every theorem of `HeytingProves` evaluates to `⊤`.
  Conversely, `Lindenbaum` quotients `Form` by provable equivalence
  (`HeytingProves (a ⇒ b) ∧ HeytingProves (b ⇒ a)`) and equips the quotient with a genuine
  `HeytingAlgebra Lindenbaum` instance. Evaluating any formula under the canonical valuation
  `n ↦ ⟦var n⟧` yields its own equivalence class (`evalHeyting_lindenbaum`), giving completeness
  (`heyting_complete_heytingAlgebra`) and the full equivalence `heyting_iff_heytingAlgebra`.
- **Quantified problems and intuitionistic predicate logic.** `QForm n` represents first-order
  problem schemes with `n` de Bruijn–indexed free individual variables, arbitrary-arity predicate
  variables `pred k m args`, propositional connectives, and quantifiers `all` and `ex`.
  `QProof` extends Heyting's 11 propositional axioms and modus ponens with the Bernays–Heyting
  quantifier axioms and rules (`allElim`, `allIntro`, `exIntro`, `exElim`). Over any domain
  `D : Type` and predicate interpretation `I`, `evalQ` interprets `all` as the dependent product
  `(x : D) → evalQ ...` (a uniform method solving `P x` for every `x`) and `ex` as the dependent
  sum `Σ x : D, evalQ ...` (a witness `x : D` paired with a solution of `P x`). `solveQ`
  constructively compiles every `QProof` into a uniform dependent solution (`soundnessQ`). We
  derive the core intuitionistic quantifier laws (`qheyting_ex_imp_iff_all_imp`,
  `qheyting_not_ex_iff_all_not`, `qheyting_ex_not_imp_not_all`), prove soundness for constant-domain
  Kripke models (`sound_kripke`), and refute the classical De Morgan / drinker principle
  $\neg(\forall x\, P x) \supset \exists x\, \neg P x$ (`not_qheyting_not_all_to_ex_not`) using the
  Kripke model over worlds `Option ℕ` (`none ≤ some n`) and domain `ℕ` where `P(k)` holds at
  `some n` iff `k ≠ n`.

## Legacy

Kolmogorov's *Aufgabenrechnung* converged with Heyting's proof-interpretation into the
Brouwer–Heyting–Kolmogorov (BHK) semantics of intuitionistic logic. It directly inspired
Kleene's recursive realizability (1945), Medvedev's lattice of mass problems (1955), and — via
Curry (1934), Howard (1969), de Bruijn, and Martin-Löf — the propositions-as-types paradigm
underlying dependent type theory and proof assistants such as Rocq, Agda, and Lean.

## To check

- Verify against a scan of *Mathematische Zeitschrift* 35 (1932), 58–65:
  - the exact numbering of Heyting's negation axioms (`4.1` vs. `4.11`) as printed in
    Kolmogorov's § 1 list and cited in § 2 (secondary literature occasionally swaps `4.1` and
    `4.11`);
  - the exact boundary between § 1 and § 2 and which remarks on double negation and *ex falso*
    appear in each section;
  - whether Kolmogorov uses Heyting's adjunction rule `1.2` explicitly alongside modus ponens.
- Verify the translator and page range of the English translation in P. Mancosu (ed.), *From
  Brouwer to Hilbert* (Oxford University Press, 1998).
