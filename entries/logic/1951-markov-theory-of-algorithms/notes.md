## Background

By the late 1930s, effective computability had been formalized through $\lambda$-calculus
(Church), Turing machines (Turing), general recursive functions (Gödel–Herbrand–Kleene), and
canonical systems (Post). Working on the word problem for finitely presented semigroups (where
he independently proved undecidability in 1947, simultaneously with Post), Andrei Andreevich
Markov Jr. (1903–1979) needed a completely elementary, purely symbolic notion of algorithm
operating directly on words in a finite alphabet — with no tapes, heads, or external control
states.

In this 1951 paper in *Trudy MIAN* 38 (*Teoriya algorifmov*, using the older Russian spelling
*алгорифм* rather than *алгоритм*), Markov introduced **normal algorithms** (*нормальные
алгорифмы*) and proved their fundamental closure property: the **Composition Theorem**. Three
years later he expanded this short foundational article into his landmark 1954 monograph (*Trudy
MIAN* 42), launching the Soviet school of constructive mathematics.

## What the paper does

### §§ 1–2. Alphabets, words, and normal algorithms

Fix a finite alphabet $A$. A *word* in $A$ is any finite sequence of letters from $A$ (including
the empty word $\Lambda$). A **normal algorithm** $\mathfrak{A}$ in $A$ is specified by a finite
ordered list — its *scheme* — of substitution formulas of two kinds:

- **ordinary formulas** $P \to Q$,
- **concluding (final) formulas** $P \to\cdot\; Q$,

where $P$ and $Q$ are words in $A$.

Given an input word $w$ in $A$, one step of $\mathfrak{A}$ proceeds as follows:

1. Scan the scheme from top to bottom for the **first** formula whose left-hand side $P$ occurs
   as a contiguous subword of $w$.
2. If no formula applies, the algorithm **halts** and returns $w$.
3. Otherwise, replace the **leftmost** occurrence of $P$ in $w$ by $Q$ to obtain $w'$. By
   Markov's convention, the empty word $\Lambda$ occurs in every word $w$ at the very beginning
   ($w = \Lambda \cdot \Lambda \cdot w$), so $\Lambda \to Q$ or $\Lambda \to\cdot\; Q$ prepends
   $Q$ to $w$.
4. If the applied formula is concluding ($P \to\cdot\; Q$), the algorithm **halts** and returns
   $w'$; if it is ordinary ($P \to Q$), the process repeats on $w'$.

Because every step is deterministic, a normal algorithm defines a partial function on words in
$A$, and extending the alphabet $A \subseteq B$ leaves the behavior of an $A$-algorithm on
$A$-words completely unchanged.

### § 3. The Composition Theorem

A central obstacle in string rewriting without an explicit control register is combining two
algorithms sequentially: simply concatenating the rule lists of $\mathfrak{A}$ and
$\mathfrak{B}$ fails because $\mathfrak{A}$'s rules may fire again after $\mathfrak{B}$ begins,
concluding rules of $\mathfrak{A}$ would prematurely halt the whole computation, and empty-LHS
rules $\Lambda \to Q$ fire unconditionally.

Markov's main theorem in § 3 resolves this completely: for any two normal algorithms
$\mathfrak{A}$ and $\mathfrak{B}$ in a finite alphabet $A$, there exists a single normal
algorithm $\mathfrak{C}$ in an extension of $A$ (adding auxiliary markers and phase-separated
letter copies) such that for every word $w$ in $A$,
$$
\mathfrak{C}(w) \simeq \mathfrak{B}(\mathfrak{A}(w)),
$$
meaning that $\mathfrak{C}$ terminates on $w$ if and only if $\mathfrak{A}$ terminates on $w$
with some word $u$ and $\mathfrak{B}$ terminates on $u$ with some word $v$, in which case
$\mathfrak{C}$ outputs $v$.

## What the Lean file proves

The Lean file `SovietLean/Logic/Markov1951Algorithms.lean` formalizes Markov's normal
algorithms, their structural properties, the full bidirectional Composition Theorem (1951, § 3),
Markov's Branching and Iteration combination theorems (1954, Ch. III), Markov's Universal Normal
Algorithm Theorem (1954, Ch. IV, Theorem 1), and several canonical examples. Every definition is
computable and every theorem is proved with zero `sorry` and only standard Lean axioms.

| Paper | Lean | Status |
|---|---|---|
| §§ 1–2: substitution formulas (`P → Q`, `P →· Q`) and algorithm schemes | `Rule`, `NormalAlgorithm` | defined |
| §§ 1–2: leftmost subword replacement and exact minimality spec | `applyRuleFirst`, `applyRuleFirst_leftmost`, `applyRuleFirst_none_iff` | proved |
| §§ 1–2: empty-LHS prefix convention (`[] → Q` prepends `Q`) | `applyRuleFirst_empty_lhs` | proved |
| §§ 1–2: single-step, multi-step, and bounded interpreter semantics | `step`, `runSteps`, `EvaluatesTo`, `Computes` | defined |
| §§ 1–2: determinism and uniqueness of step count and output | `evaluatesTo_deterministic`, `computes_unique` | proved |
| §§ 1–2: equivalence of `Computes` with fuel-bounded `runSteps` | `computes_iff_exists_runSteps` | proved |
| § 2: invariance under alphabet extension `α ↪ α ⊕ β` | `liftAlg`, `alphabet_extension_invariance` | proved |
| § 3: composition algorithm construction over extended alphabet | `CompAux`, `composeAlg` | defined |
| § 3: Composition Theorem (forward correctness) | `composeAlg_correct` | proved |
| § 3: Composition Theorem (strong equivalence `C(w) ≃ B(A(w))`) | `composeAlg_iff`, `composeAlg_iff_of_complete` | proved |
| Canonical example: identity normal algorithm | `idAlg`, `idAlg_computes` | proved |
| Canonical example: constant normal algorithm over finite alphabet | `constAlg`, `constAlg_computes` | proved |
| Canonical example: unary addition (`|^m + |^n ↦ |^(m + n)`) | `unaryAddAlg`, `unaryAddAlg_computes` | proved |
| Canonical example: unary doubling (`|^n ↦ |^(2n)` in `n + 2` steps) | `unaryDoubleAlg`, `unaryDoubleAlg_evaluatesTo`, `unaryDoubleAlg_computes` | proved |
| Composition example: unary quadrupling (`composeAlg` of doubling) | `unaryQuadAlg`, `unaryQuadAlg_computes` | proved |
| 1954 Ch. III: branching / conditional combination (`C(w) = [] → A(w)`, else `B(w)`) | `BranchAux`, `branchAlg`, `branchAlg_iff`, `branchAlg_true_iff`, `branchAlg_false_iff`, `branchAlg_diverges_of_test`, `branchAlg_iff_of_complete` | proved |
| 1954 Ch. III: iteration / while-loop combination (`while C(w) ≠ [] do w := A(w)`) | `IterComputes`, `iterComputes_unique`, `IterAux`, `iterAlg`, `iterAlg_iff_any`, `iterAlg_iff`, `iterAlg_iff_of_complete` | proved |
| 1954 Ch. IV, Thm. 1: canonical transcription & universal normal algorithm | `UnivCtrl`, `UnivAlpha`, `encodeAlg`, `encodeInput`, `universalAlg`, `universalAlg_iff_any`, `universalAlg_iff`, `universalAlg_iff_of_complete` | proved |
| Equivalence with Turing machines or partial recursive functions (1954 Ch. V–VI) | — | open |

How the formal statements match the paper:

- **Leftmost occurrence replacement.** `replaceFirst p q w` scans `w` from left to right using
  `stripPrefix? p`. When `p = []`, `stripPrefix? [] w = some w` immediately returns
  `some (q ++ w)`, capturing Markov's empty-word convention (`applyRuleFirst_empty_lhs`).
  `applyRuleFirst_leftmost` proves that `applyRuleFirst r w = some w'` if and only if
  `w = u ++ r.lhs ++ v`, `w' = u ++ r.rhs ++ v`, and `u.length ≤ u'.length` for every
  decomposition `w = u' ++ r.lhs ++ v'`.
- **Relational and functional execution.** `EvaluatesTo A w n out` inductively tracks the exact
  number `n ≥ 1` of `step` evaluations until `.stop out`, and `Computes A w out := ∃ n,
  EvaluatesTo A w n out`. `evaluatesTo_deterministic` and `computes_unique` prove determinism,
  and `computes_iff_exists_runSteps` shows exact agreement with the computable fuel-bounded
  interpreter `runSteps`.
- **Composition construction (`composeAlg`).** To handle *every* pair of normal algorithms `A`
  and `B` over a finite alphabet `alph : List α` — including empty left-hand sides `[] → Q` /
  `[] →· Q`, empty words `[]`, and both ordinary and concluding halts — `CompAux α` provides two
  disjoint internal letter copies (`aLetter a` for Phase A, `bLetter a` for Phase B) together
  with left-end sentinels (`runA`, `runB`), left-sweeping halt markers (`toB`, `toOut`), and
  right-sweeping conversion cursors (`convA`, `convB`, `convOut`). The scheme `composeAlg`
  consists of six priority-ordered rule groups:
  1. `compGroup1`: sweeps `toOut` left to `runB`, then sweeps `convOut` right converting
     `bLetter a ↦ inl a` and halting via the sole concluding rule `[convOut] →· []`.
  2. `compGroup2`: sweeps `toB` left to `runA` (converting `[runA, toB] → [runB, convB]`), then
     sweeps `convB` right converting `aLetter a ↦ bLetter a` and erasing `convB`.
  3. `compGroup3`: sweeps `convA` right converting input `inl a ↦ aLetter a` and erasing `convA`.
  4. `compGroup4`: runs `B` on `[runB] ++ compB u` (rewriting empty-LHS rules of `B` via
     `[runB]`, turning concluding rules of `B` into ordinary rules emitting `toOut`, and catching
     ordinary halts of `B` with `[runB] → [convOut]`).
  5. `compGroup5`: runs `A` on `[runA] ++ compA w` symmetrically, transitioning directly to
     `[runB, convB]` on ordinary halt or via `toB` on concluding halt.
  6. `compGroup6`: `[ ] → [runA, convA]`, which fires only on the pure input word `w.map Sum.inl`
     since every rule in Groups 1–5 requires at least one auxiliary symbol.
  Both directions of the strong equivalence $\mathfrak{C}(w) \simeq \mathfrak{B}(\mathfrak{A}(w))$
  follow cleanly by structural simulation and strong induction on the step count (`composeAlg_iff`).
- **Branching and iteration combinations (`branchAlg`, `iterAlg`).** Both constructions duplicate
  the input word `w.map Sum.inl` into a preserved copy (`saveLetter`) and a working copy for the
  test algorithm `C` (`cLetter`) using left-moving letter couriers (`carry a`), simulate `C`
  framed next to the saved copy via the general framing lemma `stepApply?_encAlg_frame`, and
  inspect whether `C`'s output is empty via `checkC`. In `branchAlg`, empty output sweeps `toA`
  across `saveLetter` to run `A`, while nonempty output erases the remaining `cLetter`s via
  `eraseB` and sweeps `toB` to run `B`; `branchAlg_iff`, `branchAlg_true_iff`,
  `branchAlg_false_iff`, and `branchAlg_diverges_of_test` establish the full bidirectional
  equivalence including divergence preservation. In `iterAlg`, empty output converts `saveLetter`
  back to `Sum.inl` and halts via `[toOut] →· []`, whereas nonempty output runs `A` and then
  sweeps `reInit` back to `w'.map Sum.inl` so the lowest-priority rule re-enters the loop;
  `iterAlg_iff` proves exact equivalence with the inductive while-loop relation `IterComputes`.
- **Universal normal algorithm (`universalAlg`).** Over the fixed extended alphabet `UnivAlpha α`
  (independent of the simulated algorithm `A`), `encodeAlg A` transcribes every rule `r` of `A`
  into `[encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd]`,
  and `encodeInput A w := encodeAlg A ++ [.progSep] ++ w.map .letter`. Every runtime configuration
  contains at most one active control head `UnivAlpha.ctrl c` (`c : UnivCtrl α`), enabling a
  single uniform dispatch lemma (`step_universalAlg_ctrl`) across all 29 control blocks. The
  single fixed algorithm `universalAlg alph` scans rules top-to-bottom (`univ_stepApply`), scans
  `w` left-to-right for leftmost occurrences (`univ_replaceFirst`), checks pattern prefixes
  character-by-character (`univ_stripPrefix`), splices in the replacement (`univ_onMatch`), and
  either rewinds to rule 1 (ordinary formula) or erases the encoded program and halts (concluding
  formula or no applicable rule). `universalAlg_iff` proves bidirectional simulation for every
  `AlgOver alph A` and `WordOver alph w`.

## Legacy

Normal algorithms became the standard foundation of the Russian/Soviet school of constructive
mathematics led by Markov Jr., N. A. Shanin, G. S. Tseitin, I. D. Zaslavskii, and B. A.
Kushner. Markov's *Normalization Principle* (Markov's version of the Church–Turing thesis: every
effective word transformation is realized by a normal algorithm) and the companion *Markov's
Principle* in constructive logic remain central concepts in computability theory, constructive
analysis, and string-rewriting theory.

## To check

- Verify section numbering (§ 1–§ 3) and exact notation for ordinary vs. concluding formulas
  ($P \to Q$ and $P \to\cdot\; Q$) against a scan of *Trudy MIAN* 38 (1951), 176–189, and the
  AMS Translations Ser. 2, Vol. 15 (1960), 1–14 translation.
- Check whether the 1951 paper states the composition theorem with a single alphabet-doubling
  pass or via auxiliary marker sweeping as formalized here (both realize the same theorem in an
  extended alphabet).
