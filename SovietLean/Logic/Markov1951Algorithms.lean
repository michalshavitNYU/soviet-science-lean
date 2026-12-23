module

public import Mathlib.Data.List.Basic

/-!
# Markov (1951), *Theory of algorithms*

Entry: `entries/logic/1951-markov-theory-of-algorithms/`.

Original: А. А. Марков, «Теория алгорифмов», *Труды Математического института имени
В. А. Стеклова* 38 (1951), 176–189.

**The paper.** A. A. Markov Jr. introduces **normal algorithms** (also called Markov algorithms),
a string-rewriting model of effective computability over finite alphabets that became the
foundation of the Soviet constructive mathematics school.

* **§§ 1–2 (Alphabets, words, and normal algorithms).** Fix a finite alphabet `A`. A normal
  algorithm in `A` is specified by a finite ordered list (scheme) of substitution formulas of two
  kinds: ordinary formulas `P → Q` and concluding (final) formulas `P →· Q`, where `P, Q` are
  words in `A`. Given an input word `w`, one scans the scheme from top to bottom for the first
  formula whose left-hand side `P` occurs in `w`, and replaces the **leftmost** occurrence of `P`
  in `w` by `Q` (with the convention that the empty word occurs at the very beginning of `w`).
  If the applied formula is ordinary, the process repeats on the new word; if it is concluding
  (final), or if no formula applies, the algorithm halts and returns the resulting word.
* **§ 3 (Composition theorem).** Given any two normal algorithms `A` and `B` in an alphabet `alph`,
  Markov constructs a single normal algorithm `C` over an extension of `alph` such that for every
  word `w` in `alph`, `C(w) ≃ B(A(w))`: `C` terminates on `w` if and only if `A` terminates on `w`
  with some word `u` and `B` terminates on `u` with some word `v`, in which case `C` outputs `v`.

**Formal version.**

* `Rule`, `NormalAlgorithm`, `applyRuleFirst`, `StepResult`, `step`, `runSteps`, `EvaluatesTo`,
  `Computes` (§§ 1–2): exact operational semantics of Markov normal algorithms, including both
  ordinary (`isFinal = false`) and concluding (`isFinal = true`) formulas and Markov's empty-LHS
  prefix convention (`applyRuleFirst_empty_lhs`).
* `applyRuleFirst_leftmost` and `applyRuleFirst_none_iff`: exact characterization of leftmost
  subword replacement and non-occurrence.
* `evaluatesTo_deterministic`, `computes_unique`, `computes_iff_exists_runSteps`: determinism,
  uniqueness of step counts and outputs, and equivalence with the fuel-bounded interpreter.
* `liftAlg` and `alphabet_extension_invariance`: lifting a normal algorithm to an extended
  alphabet `α ⊕ β` preserves every step and every computation on `α`-words.
* `CompAux`, `composeAlg`, `composeAlg_correct`, `composeAlg_iff`, `composeAlg_iff_of_complete`
  (§ 3): full constructive proof of Markov's Composition Theorem, handling arbitrary rules
  (including empty left-hand sides, empty words, and both ordinary and final halts) and proving
  both directions of the strong equivalence `C(w) ≃ B(A(w))`.
* Concrete normal algorithms with full halting and correctness proofs: identity (`idAlg`),
  constant (`constAlg`), unary addition (`unaryAddAlg`), unary doubling (`unaryDoubleAlg`),
  and unary quadrupling via composition (`unaryQuadAlg`).
* `BranchAux`, `branchAlg`, `branchAlg_iff`, `branchAlg_true_iff`, `branchAlg_false_iff`,
  `branchAlg_diverges_of_test`, `branchAlg_iff_of_complete` (Markov 1954, Ch. III):
  full constructive proof of Markov's Branching / Conditional Combination Theorem, testing a
  predicate algorithm `C` on a duplicated copy of `w` while preserving `w`, then dispatching to
  `A` when `C(w) = []`, to `B` when `C(w) ≠ []`, and preserving divergence when `C` diverges.
* `IterComputes`, `iterComputes_unique`, `IterAux`, `iterAlg`, `iterAlg_iff_any`, `iterAlg_iff`,
  `iterAlg_iff_of_complete` (Markov 1954, Ch. III): full constructive proof of Markov's
  Iteration / While-Loop Combination Theorem (`while C(w) ≠ [] do w := A(w)`).
* `UnivCtrl`, `UnivAlpha`, `encodeRule`, `encodeAlg`, `encodeInput`, `universalAlg`,
  `universalAlg_iff_any`, `universalAlg_iff`, `universalAlg_iff_of_complete`
  (Markov 1954, Ch. IV, Theorem 1): canonical transcription of arbitrary normal algorithms into
  a fixed extended alphabet `UnivAlpha α` and a single fixed universal normal algorithm
  `universalAlg alph` (independent of `A`) simulating every normal algorithm `A` over `alph`
  with exact bidirectional equivalence `Computes (universalAlg alph) (encodeInput A w)
  (out.map UnivAlpha.letter) ↔ Computes A w out`.

**Not formalized.** Equivalence of normal algorithms with partial recursive functions and
Turing machines (Markov 1954, Ch. V–VI).
-/

@[expose] public section

namespace SovietLean.Markov1951

/-! ### 1. Exact Definition of Markov Normal Algorithms (1951, §§ 1–2) -/

/-- A substitution formula of a Markov normal algorithm over alphabet `α`:
* `isFinal = false`: ordinary formula `lhs → rhs`;
* `isFinal = true`: concluding (final) formula `lhs →· rhs`. -/
structure Rule (α : Type*) where
  lhs : List α
  rhs : List α
  isFinal : Bool := false
  deriving DecidableEq, Repr

/-- Convenience constructor for an ordinary substitution formula `P → Q`. -/
def Rule.ordinary {α : Type*} (p q : List α) : Rule α :=
  ⟨p, q, false⟩

/-- Convenience constructor for a concluding (final) substitution formula `P →· Q`. -/
def Rule.final {α : Type*} (p q : List α) : Rule α :=
  ⟨p, q, true⟩

/-- A Markov normal algorithm over alphabet `α` is a finite ordered scheme of substitution
formulas. -/
abbrev NormalAlgorithm (α : Type*) := List (Rule α)

/-- If `p` is a prefix of `w`, return the remainder `v` such that `w = p ++ v`. -/
def stripPrefix? {α : Type*} [DecidableEq α] : List α → List α → Option (List α)
  | [], w => some w
  | _ :: _, [] => none
  | a :: p, b :: w => if a = b then stripPrefix? p w else none

theorem stripPrefix?_eq_some_iff {α : Type*} [DecidableEq α] {p w v : List α} :
    stripPrefix? p w = some v ↔ w = p ++ v := by
  induction p generalizing w with
  | nil =>
    simp [stripPrefix?]
  | cons a p ih =>
    cases w with
    | nil =>
      simp [stripPrefix?]
    | cons b w =>
      simp only [stripPrefix?, List.cons_append]
      by_cases hab : a = b
      · subst hab
        simp [ih]
      · simp [hab, Ne.symm hab]

theorem stripPrefix?_eq_none_iff {α : Type*} [DecidableEq α] {p w : List α} :
    stripPrefix? p w = none ↔ ∀ v, w ≠ p ++ v := by
  constructor
  · intro h v hv
    have := stripPrefix?_eq_some_iff.mpr hv
    rw [h] at this
    cases this
  · intro h
    cases hsp : stripPrefix? p w with
    | none => rfl
    | some v => exact absurd (stripPrefix?_eq_some_iff.mp hsp) (h v)

theorem stripPrefix?_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (p w : List α) :
    stripPrefix? (p.map f) (w.map f) = (stripPrefix? p w).map (List.map f) := by
  induction p generalizing w with
  | nil => simp [stripPrefix?]
  | cons a p ih =>
    cases w with
    | nil => simp [stripPrefix?]
    | cons b w =>
      simp only [List.map_cons, stripPrefix?]
      by_cases hab : a = b
      · subst hab
        simp [ih]
      · have hfab : f a ≠ f b := fun h => hab (hf h)
        simp [hab, hfab]

/-- Replace the leftmost occurrence of `p` in `w` by `q`. When `p = []`, the leftmost occurrence
is at the very front of `w`, returning `some (q ++ w)`. -/
def replaceFirst {α : Type*} [DecidableEq α] (p q : List α) : List α → Option (List α)
  | [] =>
    match stripPrefix? p [] with
    | some v => some (q ++ v)
    | none => none
  | c :: w' =>
    match stripPrefix? p (c :: w') with
    | some v => some (q ++ v)
    | none => (replaceFirst p q w').map (c :: ·)

theorem replaceFirst_nil_lhs {α : Type*} [DecidableEq α] (q w : List α) :
    replaceFirst [] q w = some (q ++ w) := by
  cases w <;> simp [replaceFirst, stripPrefix?]

theorem replaceFirst_eq_some_iff {α : Type*} [DecidableEq α] {p q w w' : List α} :
    replaceFirst p q w = some w' ↔
      ∃ u v, w = u ++ p ++ v ∧ w' = u ++ q ++ v ∧
        ∀ u' v', w = u' ++ p ++ v' → u.length ≤ u'.length := by
  induction w generalizing w' with
  | nil =>
    cases p with
    | nil =>
      simp only [replaceFirst, stripPrefix?, Option.some.injEq, List.append_nil]
      constructor
      · intro h
        refine ⟨[], [], rfl, by simpa using h.symm, fun _ _ _ => Nat.zero_le _⟩
      · rintro ⟨u, v, huv, hw', _⟩
        have hu : u = [] := by
          cases u with
          | nil => rfl
          | cons _ _ => simp at huv
        subst hu
        simp only [List.nil_append] at huv hw'
        subst huv
        simpa using hw'.symm
    | cons a p' =>
      simp only [replaceFirst, stripPrefix?, reduceCtorEq, false_iff]
      rintro ⟨u, v, huv, _, _⟩
      have hlen := congrArg List.length huv
      simp at hlen
  | cons c w₀ ih =>
    unfold replaceFirst
    cases hsp : stripPrefix? p (c :: w₀) with
    | some v =>
      have hw : c :: w₀ = p ++ v := stripPrefix?_eq_some_iff.mp hsp
      simp only [Option.some.injEq]
      constructor
      · intro h
        refine ⟨[], v, ?_, ?_, fun _ _ _ => Nat.zero_le _⟩
        · simpa using hw
        · simpa using h.symm
      · rintro ⟨u, v₀, huv, hw', hmin⟩
        have hle : u.length ≤ 0 := hmin [] v (by simpa using hw)
        have hu : u = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
        subst hu
        simp only [List.nil_append] at huv hw'
        have hv : v = v₀ := List.append_cancel_left (hw.symm.trans huv)
        subst hv
        exact hw'.symm
    | none =>
      have hno : ∀ v, c :: w₀ ≠ p ++ v := stripPrefix?_eq_none_iff.mp hsp
      simp only [Option.map_eq_some_iff]
      constructor
      · rintro ⟨w₀', hr, rfl⟩
        obtain ⟨u₀, v, hw₀, hw₀', hmin⟩ := ih.mp hr
        refine ⟨c :: u₀, v, ?_, ?_, ?_⟩
        · simp [hw₀]
        · simp [hw₀']
        · intro u' v' hu'
          cases u' with
          | nil =>
            simp only [List.nil_append] at hu'
            exact absurd hu' (hno v')
          | cons c' u₀' =>
            simp only [List.cons_append, List.cons.injEq] at hu'
            have hle := hmin u₀' v' hu'.2
            simp [hle]
      · rintro ⟨u, v, huv, hw', hmin⟩
        cases u with
        | nil =>
          simp only [List.nil_append] at huv
          exact absurd huv (hno v)
        | cons c' u₀ =>
          simp only [List.cons_append, List.cons.injEq] at huv
          rcases huv with ⟨rfl, hw₀⟩
          refine ⟨u₀ ++ q ++ v, ih.mpr ⟨u₀, v, hw₀, rfl, ?_⟩, ?_⟩
          · intro u₀' v' hu₀'
            have hle := hmin (c :: u₀') v' (by simp [hu₀'])
            simp only [List.length_cons] at hle
            omega
          · simpa using hw'.symm

theorem replaceFirst_eq_none_iff {α : Type*} [DecidableEq α] {p q w : List α} :
    replaceFirst p q w = none ↔ ∀ u v, w ≠ u ++ p ++ v := by
  constructor
  · intro h u v hw
    induction w generalizing u with
    | nil =>
      cases p with
      | nil => simp [replaceFirst, stripPrefix?] at h
      | cons a p' =>
        have hlen := congrArg List.length hw
        simp at hlen
    | cons c w₀ ih =>
      unfold replaceFirst at h
      cases hsp : stripPrefix? p (c :: w₀) with
      | some v' =>
        rw [hsp] at h
        cases h
      | none =>
        rw [hsp] at h
        have hno := stripPrefix?_eq_none_iff.mp hsp
        cases u with
        | nil =>
          simp only [List.nil_append] at hw
          exact hno v hw
        | cons c' u₀ =>
          simp only [List.cons_append, List.cons.injEq] at hw
          have hnone : replaceFirst p q w₀ = none := by
            cases hr : replaceFirst p q w₀ with
            | none => rfl
            | some x => simp [hr] at h
          exact ih hnone u₀ hw.2
  · intro h
    cases hr : replaceFirst p q w with
    | none => rfl
    | some w' =>
      obtain ⟨u, v, hw, _, _⟩ := replaceFirst_eq_some_iff.mp hr
      exact absurd hw (h u v)

theorem replaceFirst_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (p q w : List α) :
    replaceFirst (p.map f) (q.map f) (w.map f) = (replaceFirst p q w).map (List.map f) := by
  induction w with
  | nil =>
    cases p with
    | nil => simp [replaceFirst, stripPrefix?]
    | cons a p' => simp [replaceFirst, stripPrefix?]
  | cons c w₀ ih =>
    simp only [List.map_cons]
    unfold replaceFirst
    rw [show f c :: w₀.map f = (c :: w₀).map f from rfl, stripPrefix?_map_injective hf]
    cases hsp : stripPrefix? p (c :: w₀) with
    | some v =>
      simp [List.map_append]
    | none =>
      simp [ih, Option.map_map, Function.comp_def]

/-- Apply substitution formula `r` to the leftmost occurrence of `r.lhs` in `w`. -/
def applyRuleFirst {α : Type*} [DecidableEq α] (r : Rule α) (w : List α) : Option (List α) :=
  replaceFirst r.lhs r.rhs w

/-- Exact characterization of Markov's leftmost-occurrence replacement rule. -/
theorem applyRuleFirst_leftmost {α : Type*} [DecidableEq α] (r : Rule α) (w w' : List α) :
    applyRuleFirst r w = some w' ↔
      ∃ u v, w = u ++ r.lhs ++ v ∧ w' = u ++ r.rhs ++ v ∧
        ∀ u' v', w = u' ++ r.lhs ++ v' → u.length ≤ u'.length :=
  replaceFirst_eq_some_iff

/-- A rule does not apply to `w` iff its left-hand side does not occur in `w`. -/
theorem applyRuleFirst_none_iff {α : Type*} [DecidableEq α] (r : Rule α) (w : List α) :
    applyRuleFirst r w = none ↔ ∀ u v, w ≠ u ++ r.lhs ++ v :=
  replaceFirst_eq_none_iff

/-- Markov's empty-LHS convention: a formula `[] → Q` or `[] →· Q` always applies at the
very beginning of `w`, prepending `Q` to `w`. -/
theorem applyRuleFirst_empty_lhs {α : Type*} [DecidableEq α] {r : Rule α}
    (h : r.lhs = []) (w : List α) :
    applyRuleFirst r w = some (r.rhs ++ w) := by
  unfold applyRuleFirst
  rw [h, replaceFirst_nil_lhs]

/-- Result of a single step of a Markov normal algorithm:
* `cont w'`: an ordinary formula applied, producing `w'` and continuing;
* `stop w'`: either a final formula applied producing `w'`, or no formula applied (`w' = w`). -/
inductive StepResult (α : Type*) where
  | cont (w : List α)
  | stop (w : List α)
  deriving DecidableEq, Repr

/-- Map a function over the word carried by a `StepResult`. -/
def StepResult.map {α β : Type*} (f : List α → List β) : StepResult α → StepResult β
  | .cont w => .cont (f w)
  | .stop w => .stop (f w)

/-- Try rules in order, returning `some res` for the first applicable rule or `none` if none
applies. -/
def stepApply? {α : Type*} [DecidableEq α] :
    NormalAlgorithm α → List α → Option (StepResult α)
  | [], _ => none
  | r :: rs, w =>
    match applyRuleFirst r w with
    | some w' => some (if r.isFinal then .stop w' else .cont w')
    | none => stepApply? rs w

/-- Execute one step of a Markov normal algorithm `A` on word `w`. -/
def step {α : Type*} [DecidableEq α] (A : NormalAlgorithm α) (w : List α) : StepResult α :=
  (stepApply? A w).getD (.stop w)

@[simp] theorem step_nil {α : Type*} [DecidableEq α] (w : List α) :
    step ([] : NormalAlgorithm α) w = .stop w := rfl

theorem step_cons {α : Type*} [DecidableEq α] (r : Rule α) (rs : NormalAlgorithm α) (w : List α) :
    step (r :: rs) w =
      match applyRuleFirst r w with
      | some w' => if r.isFinal then .stop w' else .cont w'
      | none => step rs w := by
  unfold step
  rw [stepApply?]
  cases applyRuleFirst r w <;> rfl

theorem stepApply?_eq_none_iff {α : Type*} [DecidableEq α] {A : NormalAlgorithm α} {w : List α} :
    stepApply? A w = none ↔ ∀ r ∈ A, applyRuleFirst r w = none := by
  induction A with
  | nil => simp [stepApply?]
  | cons r rs ih =>
    simp only [stepApply?, List.mem_cons, forall_eq_or_imp]
    cases hr : applyRuleFirst r w with
    | none => simp [ih]
    | some w' => simp

theorem stepApply?_append {α : Type*} [DecidableEq α] (A₁ A₂ : NormalAlgorithm α) (w : List α) :
    stepApply? (A₁ ++ A₂) w =
      match stepApply? A₁ w with
      | some res => some res
      | none => stepApply? A₂ w := by
  induction A₁ with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, stepApply?]
    cases applyRuleFirst r w with
    | some w' => rfl
    | none => exact ih

theorem step_append_of_some {α : Type*} [DecidableEq α] {A₁ A₂ : NormalAlgorithm α} {w : List α}
    {res : StepResult α} (h : stepApply? A₁ w = some res) :
    step (A₁ ++ A₂) w = res := by
  simp [step, stepApply?_append, h]

theorem step_append_of_none {α : Type*} [DecidableEq α] {A₁ A₂ : NormalAlgorithm α} {w : List α}
    (h : ∀ r ∈ A₁, applyRuleFirst r w = none) :
    step (A₁ ++ A₂) w = step A₂ w := by
  have h1 : stepApply? A₁ w = none := stepApply?_eq_none_iff.mpr h
  simp [step, stepApply?_append, h1]

/-- Fuel-bounded interpreter: runs at most `n` steps of `A` starting from `w`, returning `some out`
if `A` halts within `n` steps and `none` otherwise. -/
def runSteps {α : Type*} [DecidableEq α] (A : NormalAlgorithm α) :
    ℕ → List α → Option (List α)
  | 0, _ => none
  | n + 1, w =>
    match step A w with
    | .stop out => some out
    | .cont w' => runSteps A n w'

/-- `EvaluatesTo A w n out` means algorithm `A` started on `w` halts in exactly `n` steps with
output `out` (the first `n - 1` steps are `.cont` and the `n`-th step is `.stop out`). -/
inductive EvaluatesTo {α : Type*} [DecidableEq α] (A : NormalAlgorithm α) :
    List α → ℕ → List α → Prop where
  | stop {w out : List α} : step A w = .stop out → EvaluatesTo A w 1 out
  | cont {w w' out : List α} {n : ℕ} :
      step A w = .cont w' → EvaluatesTo A w' n out → EvaluatesTo A w (n + 1) out

/-- `Computes A w out` means algorithm `A` terminates on input `w` with output `out`. -/
def Computes {α : Type*} [DecidableEq α] (A : NormalAlgorithm α) (w out : List α) : Prop :=
  ∃ n, EvaluatesTo A w n out

/-! ### 2. Fundamental Structural Theorems -/

theorem evaluatesTo_pos {α : Type*} [DecidableEq α] {A : NormalAlgorithm α}
    {w out : List α} {n : ℕ} (h : EvaluatesTo A w n out) : 0 < n := by
  cases h <;> omega

/-- Determinism: halting step count and final output of a Markov normal algorithm are uniquely
determined by the input word. -/
theorem evaluatesTo_deterministic {α : Type*} [DecidableEq α] {A : NormalAlgorithm α}
    {w u v : List α} {n₁ n₂ : ℕ}
    (h₁ : EvaluatesTo A w n₁ u) (h₂ : EvaluatesTo A w n₂ v) :
    n₁ = n₂ ∧ u = v := by
  induction h₁ generalizing n₂ v with
  | stop hstop =>
    cases h₂ with
    | stop hstop₂ =>
      rw [hstop] at hstop₂
      cases hstop₂
      exact ⟨rfl, rfl⟩
    | cont hcont _ =>
      rw [hstop] at hcont
      cases hcont
  | cont hcont hrest ih =>
    cases h₂ with
    | stop hstop₂ =>
      rw [hcont] at hstop₂
      cases hstop₂
    | cont hcont₂ hrest₂ =>
      rw [hcont] at hcont₂
      cases hcont₂
      obtain ⟨hn, hv⟩ := ih hrest₂
      exact ⟨congrArg (· + 1) hn, hv⟩

/-- Uniqueness of the computed output of a Markov normal algorithm. -/
theorem computes_unique {α : Type*} [DecidableEq α] {A : NormalAlgorithm α}
    {w u v : List α} (hu : Computes A w u) (hv : Computes A w v) : u = v := by
  obtain ⟨n₁, h₁⟩ := hu
  obtain ⟨n₂, h₂⟩ := hv
  exact (evaluatesTo_deterministic h₁ h₂).2

theorem runSteps_of_evaluatesTo {α : Type*} [DecidableEq α] {A : NormalAlgorithm α}
    {w out : List α} {n : ℕ} (h : EvaluatesTo A w n out) :
    ∀ m, n ≤ m → runSteps A m w = some out := by
  induction h with
  | stop hstop =>
    intro m hm
    cases m with
    | zero => omega
    | succ m' => simp [runSteps, hstop]
  | cont hcont _ ih =>
    intro m hm
    cases m with
    | zero => omega
    | succ m' =>
      simp only [runSteps, hcont]
      exact ih m' (by omega)

theorem runSteps_lt_of_evaluatesTo {α : Type*} [DecidableEq α] {A : NormalAlgorithm α}
    {w out : List α} {n : ℕ} (h : EvaluatesTo A w n out) :
    ∀ m, m < n → runSteps A m w = none := by
  induction h with
  | stop _ =>
    intro m hm
    have : m = 0 := by omega
    subst this
    rfl
  | cont hcont _ ih =>
    intro m hm
    cases m with
    | zero => rfl
    | succ m' =>
      simp only [runSteps, hcont]
      exact ih m' (by omega)

theorem evaluatesTo_of_runSteps {α : Type*} [DecidableEq α] {A : NormalAlgorithm α}
    {w out : List α} {n : ℕ} (h : runSteps A n w = some out) :
    ∃ k, k ≤ n ∧ EvaluatesTo A w k out := by
  induction n generalizing w with
  | zero => simp [runSteps] at h
  | succ n ih =>
    simp only [runSteps] at h
    cases hs : step A w with
    | stop u =>
      rw [hs] at h
      cases h
      exact ⟨1, by omega, .stop hs⟩
    | cont w' =>
      rw [hs] at h
      obtain ⟨k, hkn, hk⟩ := ih h
      exact ⟨k + 1, by omega, .cont hs hk⟩

/-- Equivalence between the relational semantics `Computes` and the fuel-bounded interpreter
`runSteps`. -/
theorem computes_iff_exists_runSteps {α : Type*} [DecidableEq α]
    (A : NormalAlgorithm α) (w out : List α) :
    Computes A w out ↔ ∃ n, runSteps A n w = some out := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, runSteps_of_evaluatesTo hn n (Nat.le_refl _)⟩
  · rintro ⟨n, hn⟩
    obtain ⟨k, _, hk⟩ := evaluatesTo_of_runSteps hn
    exact ⟨k, hk⟩

/-- Multi-step non-halting execution: `StepMulti A w₁ k w₂` means `A` takes `k` consecutive
`.cont` steps from `w₁` to `w₂`. -/
inductive StepMulti {α : Type*} [DecidableEq α] (A : NormalAlgorithm α) :
    List α → ℕ → List α → Prop where
  | refl (w : List α) : StepMulti A w 0 w
  | cons {w w₁ w₂ : List α} {k : ℕ} :
      step A w = .cont w₁ → StepMulti A w₁ k w₂ → StepMulti A w (k + 1) w₂

theorem StepMulti.single {α : Type*} [DecidableEq α] {A : NormalAlgorithm α} {w w' : List α}
    (h : step A w = .cont w') : StepMulti A w 1 w' :=
  .cons h (.refl w')

theorem StepMulti.trans {α : Type*} [DecidableEq α] {A : NormalAlgorithm α}
    {w₁ w₂ w₃ : List α} {k₁ k₂ : ℕ}
    (h₁ : StepMulti A w₁ k₁ w₂) (h₂ : StepMulti A w₂ k₂ w₃) :
    StepMulti A w₁ (k₁ + k₂) w₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | cons hs _ ih =>
    rw [Nat.succ_add]
    exact .cons hs (ih h₂)

theorem evaluatesTo_of_stepMulti {α : Type*} [DecidableEq α] {A : NormalAlgorithm α}
    {w₁ w₂ out : List α} {k n : ℕ}
    (hm : StepMulti A w₁ k w₂) (he : EvaluatesTo A w₂ n out) :
    EvaluatesTo A w₁ (k + n) out := by
  induction hm with
  | refl => simpa using he
  | cons hs _ ih =>
    rw [Nat.succ_add]
    exact .cont hs (ih he)

theorem evaluatesTo_of_stepMulti_inv {α : Type*} [DecidableEq α] {A : NormalAlgorithm α}
    {w₁ w₂ out : List α} {k m : ℕ}
    (hm : StepMulti A w₁ k w₂) (he : EvaluatesTo A w₁ m out) :
    k ≤ m ∧ EvaluatesTo A w₂ (m - k) out := by
  induction hm generalizing m with
  | refl =>
    exact ⟨Nat.zero_le _, by simpa using he⟩
  | cons hs _ ih =>
    cases he with
    | stop hstop =>
      rw [hs] at hstop
      cases hstop
    | cont hcont hrest =>
      rw [hs] at hcont
      cases hcont
      obtain ⟨hle, he'⟩ := ih hrest
      exact ⟨Nat.succ_le_succ hle, by simpa [Nat.succ_sub_succ] using he'⟩

theorem computes_iff_of_stepMulti {α : Type*} [DecidableEq α] {A : NormalAlgorithm α}
    {w₁ w₂ out : List α} {k : ℕ} (hm : StepMulti A w₁ k w₂) :
    Computes A w₁ out ↔ Computes A w₂ out := by
  constructor
  · rintro ⟨m, he⟩
    obtain ⟨_, he'⟩ := evaluatesTo_of_stepMulti_inv hm he
    exact ⟨_, he'⟩
  · rintro ⟨n, he⟩
    exact ⟨k + n, evaluatesTo_of_stepMulti hm he⟩

/-! #### Alphabet extension invariance -/

/-- Lift a substitution rule from alphabet `α` to the extended alphabet `α ⊕ β`. -/
def liftRule {α β : Type*} (r : Rule α) : Rule (α ⊕ β) :=
  ⟨r.lhs.map Sum.inl, r.rhs.map Sum.inl, r.isFinal⟩

/-- Lift a normal algorithm from alphabet `α` to the extended alphabet `α ⊕ β`. -/
def liftAlg {α β : Type*} (A : NormalAlgorithm α) : NormalAlgorithm (α ⊕ β) :=
  A.map liftRule

private lemma sum_inl_injective {α β : Type*} : Function.Injective (Sum.inl : α → α ⊕ β) :=
  fun _ _ h => Sum.inl.inj h

theorem stepApply?_liftAlg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : NormalAlgorithm α) (w : List α) :
    stepApply? (liftAlg (β := β) A) (w.map Sum.inl) =
      (stepApply? A w).map (StepResult.map (List.map Sum.inl)) := by
  induction A with
  | nil => rfl
  | cons r rs ih =>
    simp only [liftAlg, List.map_cons, stepApply?, applyRuleFirst, liftRule]
    rw [replaceFirst_map_injective sum_inl_injective]
    cases replaceFirst r.lhs r.rhs w with
    | none => exact ih
    | some w' =>
      cases r.isFinal <;> rfl

theorem step_liftAlg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : NormalAlgorithm α) (w : List α) :
    step (liftAlg (β := β) A) (w.map Sum.inl) =
      (step A w).map (List.map Sum.inl) := by
  unfold step
  rw [stepApply?_liftAlg]
  cases stepApply? A w <;> rfl

theorem evaluatesTo_liftAlg_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : NormalAlgorithm α) (w u : List α) (n : ℕ) :
    EvaluatesTo A w n u ↔ EvaluatesTo (liftAlg (β := β) A) (w.map Sum.inl) n (u.map Sum.inl) := by
  constructor
  · intro h
    induction h with
    | stop hstop =>
      refine .stop ?_
      rw [step_liftAlg, hstop]
      rfl
    | cont hcont _ ih =>
      refine .cont ?_ ih
      rw [step_liftAlg, hcont]
      rfl
  · intro h
    induction n generalizing w with
    | zero => exact absurd (evaluatesTo_pos h) (Nat.lt_irrefl 0)
    | succ n ih =>
      cases hs : step A w with
      | stop u' =>
        have hsl : step (liftAlg (β := β) A) (w.map Sum.inl) = .stop (u'.map Sum.inl) := by
          rw [step_liftAlg, hs]; rfl
        cases h with
        | stop hstop =>
          rw [hsl] at hstop
          have hmap : u'.map Sum.inl = u.map Sum.inl := StepResult.stop.inj hstop
          have hu : u' = u := List.map_injective_iff.mpr sum_inl_injective hmap
          subst hu
          exact .stop hs
        | cont hcont _ =>
          rw [hsl] at hcont
          cases hcont
      | cont w' =>
        have hsl : step (liftAlg (β := β) A) (w.map Sum.inl) = .cont (w'.map Sum.inl) := by
          rw [step_liftAlg, hs]; rfl
        cases h with
        | stop hstop =>
          rw [hsl] at hstop
          cases hstop
        | cont hcont hrest =>
          rw [hsl] at hcont
          cases hcont
          exact .cont hs (ih w' hrest)

/-- Alphabet extension invariance: lifting a normal algorithm from `α` to `α ⊕ β` preserves
all computations on `α`-words verbatim. -/
theorem alphabet_extension_invariance {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : NormalAlgorithm α) (w u : List α) :
    Computes A w u ↔ Computes (liftAlg (β := β) A) (w.map Sum.inl) (u.map Sum.inl) := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (evaluatesTo_liftAlg_iff A w u n).mp hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (evaluatesTo_liftAlg_iff A w u n).mpr hn⟩

/-! ### 3. Markov's Composition Theorem (1951, § 3) -/

/-- `WordOver alph w` states that every letter of `w` belongs to the finite alphabet `alph`. -/
def WordOver {α : Type*} (alph : List α) (w : List α) : Prop :=
  ∀ a ∈ w, a ∈ alph

/-- `AlgOver alph A` states that every rule of `A` uses only letters from `alph`. -/
def AlgOver {α : Type*} (alph : List α) (A : NormalAlgorithm α) : Prop :=
  ∀ r ∈ A, WordOver alph r.lhs ∧ WordOver alph r.rhs

private lemma wordOver_nil {α : Type*} (alph : List α) : WordOver alph [] := by
  intro a ha; cases ha

private lemma wordOver_append {α : Type*} {alph u v : List α} :
    WordOver alph (u ++ v) ↔ WordOver alph u ∧ WordOver alph v := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append_left v ha),
           fun a ha => h a (List.mem_append_right u ha)⟩
  · rintro ⟨hu, hv⟩ a ha
    rcases List.mem_append.mp ha with h | h
    · exact hu a h
    · exact hv a h

private lemma wordOver_of_applyRuleFirst {α : Type*} [DecidableEq α] {alph : List α}
    {r : Rule α} {w w' : List α}
    (hw : WordOver alph w) (hr : WordOver alph r.rhs) (h : applyRuleFirst r w = some w') :
    WordOver alph w' := by
  obtain ⟨u, v, rfl, rfl, _⟩ := (applyRuleFirst_leftmost r w w').mp h
  rw [wordOver_append, wordOver_append] at hw ⊢
  exact ⟨⟨hw.1.1, hr⟩, hw.2⟩

private lemma wordOver_of_stepApply? {α : Type*} [DecidableEq α] {alph : List α}
    {A : NormalAlgorithm α} {w : List α} (hA : AlgOver alph A) (hw : WordOver alph w) :
    ∀ res, stepApply? A w = some res →
      match res with
      | .cont w' => WordOver alph w'
      | .stop u => WordOver alph u := by
  induction A with
  | nil => intro res h; simp [stepApply?] at h
  | cons r rs ih =>
    intro res h
    have hr : WordOver alph r.rhs := (hA r (List.mem_cons_self ..)).2
    have hrs : AlgOver alph rs := fun r' hr' => hA r' (List.mem_cons_of_mem r hr')
    simp only [stepApply?] at h
    cases happ : applyRuleFirst r w with
    | none =>
      rw [happ] at h
      exact ih hrs res h
    | some w' =>
      rw [happ] at h
      cases h
      have hw' := wordOver_of_applyRuleFirst hw hr happ
      cases r.isFinal <;> exact hw'

private lemma wordOver_of_step_cont {α : Type*} [DecidableEq α] {alph : List α}
    {A : NormalAlgorithm α} {w w' : List α}
    (hA : AlgOver alph A) (hw : WordOver alph w) (hs : step A w = .cont w') :
    WordOver alph w' := by
  unfold step at hs
  cases h : stepApply? A w with
  | none => simp [h] at hs
  | some res =>
    rw [h] at hs
    cases hs
    exact wordOver_of_stepApply? hA hw (.cont w') h

private lemma wordOver_of_step_stop {α : Type*} [DecidableEq α] {alph : List α}
    {A : NormalAlgorithm α} {w u : List α}
    (hA : AlgOver alph A) (hw : WordOver alph w) (hs : step A w = .stop u) :
    WordOver alph u := by
  unfold step at hs
  cases h : stepApply? A w with
  | none =>
    simp [h] at hs
    exact hs ▸ hw
  | some res =>
    rw [h] at hs
    cases hs
    exact wordOver_of_stepApply? hA hw (.stop u) h

private lemma wordOver_of_computes {α : Type*} [DecidableEq α] {alph : List α}
    {A : NormalAlgorithm α} {w u : List α}
    (hA : AlgOver alph A) (hw : WordOver alph w) (hc : Computes A w u) :
    WordOver alph u := by
  obtain ⟨n, hn⟩ := hc
  induction hn with
  | stop hstop => exact wordOver_of_step_stop hA hw hstop
  | cont hcont _ ih => exact ih (wordOver_of_step_cont hA hw hcont)

/-! #### Unique-marker rewriting lemmas -/

private lemma eq_of_unique_mem_left {α : Type*} {m : α} {u₁ v₁ u₂ v₂ : List α}
    (hu₁ : m ∉ u₁) (hv₁ : m ∉ v₁) (h : u₁ ++ m :: v₁ = u₂ ++ m :: v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.2⟩
    | cons a u₂' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hm : m ∈ v₁ := h.2 ▸ List.mem_append_right u₂' (List.mem_cons_self ..)
      exact absurd hm hv₁
  | cons a u₁' ih =>
    cases u₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self ..) hu₁
    | cons b u₂' =>
      simp only [List.cons_append, List.cons.injEq] at h
      have hu₁' : m ∉ u₁' := fun hm => hu₁ (List.mem_cons_of_mem a hm)
      obtain ⟨hu, hv⟩ := ih hu₁' h.2
      exact ⟨by rw [h.1, hu], hv⟩

private lemma applyRuleFirst_none_of_mem_not_mem {α : Type*} [DecidableEq α]
    {r : Rule α} {w : List α} {m : α} (hmr : m ∈ r.lhs) (hmw : m ∉ w) :
    applyRuleFirst r w = none := by
  rw [applyRuleFirst_none_iff]
  intro u v hw
  have : m ∈ w := hw ▸ List.mem_append_left v (List.mem_append_right u hmr)
  exact hmw this

private lemma replaceFirst_cons_of_not_mem {α : Type*} [DecidableEq α]
    {p q w : List α} {x : α} (hp : p ≠ []) (hx : x ∉ p) :
    replaceFirst p q (x :: w) = (replaceFirst p q w).map (x :: ·) := by
  conv_lhs => unfold replaceFirst
  have hsp : stripPrefix? p (x :: w) = none := by
    rw [stripPrefix?_eq_none_iff]
    intro v hv
    cases p with
    | nil => exact hp rfl
    | cons a p' =>
      simp only [List.cons_append, List.cons.injEq] at hv
      exact hx (hv.1 ▸ List.mem_cons_self ..)
  rw [hsp]

private lemma replaceFirst_singleton_unique {α : Type*} [DecidableEq α]
    {m : α} {q u v : List α} (hu : m ∉ u) (hv : m ∉ v) :
    replaceFirst [m] q (u ++ [m] ++ v) = some (u ++ q ++ v) := by
  rw [replaceFirst_eq_some_iff]
  refine ⟨u, v, rfl, rfl, ?_⟩
  intro u' v' h
  have h' : u ++ m :: v = u' ++ m :: v' := by simpa [List.append_assoc] using h
  obtain ⟨rfl, _⟩ := eq_of_unique_mem_left hu hv h'
  exact Nat.le_refl _

private lemma replaceFirst_pair_right_eq {α : Type*} [DecidableEq α]
    {x m : α} {q u v : List α} (hxm : m ≠ x) (hu : m ∉ u) (hv : m ∉ v) :
    replaceFirst [x, m] q (u ++ [x, m] ++ v) = some (u ++ q ++ v) := by
  rw [replaceFirst_eq_some_iff]
  refine ⟨u, v, rfl, rfl, ?_⟩
  intro u' v' h
  have h' : (u ++ [x]) ++ m :: v = (u' ++ [x]) ++ m :: v' := by
    simpa [List.append_assoc] using h
  have hux : m ∉ u ++ [x] := by simp [hu, hxm]
  obtain ⟨heq, _⟩ := eq_of_unique_mem_left hux hv h'
  have : u = u' := (List.append_cancel_right heq)
  rw [this]
  exact Nat.le_refl _

private lemma replaceFirst_pair_right_ne {α : Type*} [DecidableEq α]
    {x y m : α} {q u v : List α} (hxy : x ≠ y) (hym : m ≠ y) (hu : m ∉ u) (hv : m ∉ v) :
    replaceFirst [x, m] q (u ++ [y, m] ++ v) = none := by
  rw [replaceFirst_eq_none_iff]
  intro u' v' h
  have h' : (u ++ [y]) ++ m :: v = (u' ++ [x]) ++ m :: v' := by
    simpa [List.append_assoc] using h
  have huy : m ∉ u ++ [y] := by simp [hu, hym]
  obtain ⟨heq, _⟩ := eq_of_unique_mem_left huy hv h'
  have hlast : (u ++ [y]).getLast? = (u' ++ [x]).getLast? := congrArg List.getLast? heq
  simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
    Option.some.injEq] at hlast
  exact hxy hlast.symm

private lemma replaceFirst_pair_right_head {α : Type*} [DecidableEq α]
    {x m : α} {q v : List α} (hv : m ∉ v) :
    replaceFirst [x, m] q (m :: v) = none := by
  rw [replaceFirst_eq_none_iff]
  intro u' v' h
  have h' : [] ++ m :: v = (u' ++ [x]) ++ m :: v' := by
    simpa [List.append_assoc] using h
  obtain ⟨heq, _⟩ := eq_of_unique_mem_left (by simp) hv h'
  have hlen := congrArg List.length heq
  simp at hlen

private lemma replaceFirst_pair_left_eq {α : Type*} [DecidableEq α]
    {m x : α} {q u v : List α} (hxm : m ≠ x) (hu : m ∉ u) (hv : m ∉ v) :
    replaceFirst [m, x] q (u ++ [m, x] ++ v) = some (u ++ q ++ v) := by
  rw [replaceFirst_eq_some_iff]
  refine ⟨u, v, rfl, rfl, ?_⟩
  intro u' v' h
  have h' : u ++ m :: (x :: v) = u' ++ m :: (x :: v') := by
    simpa [List.append_assoc] using h
  have hxv : m ∉ x :: v := by simp [hxm, hv]
  obtain ⟨rfl, _⟩ := eq_of_unique_mem_left hu hxv h'
  exact Nat.le_refl _

private lemma replaceFirst_pair_left_ne {α : Type*} [DecidableEq α]
    {m x y : α} {q u v : List α} (hxy : x ≠ y) (hym : m ≠ y) (hu : m ∉ u) (hv : m ∉ v) :
    replaceFirst [m, x] q (u ++ [m, y] ++ v) = none := by
  rw [replaceFirst_eq_none_iff]
  intro u' v' h
  have h' : u ++ m :: (y :: v) = u' ++ m :: (x :: v') := by
    simpa [List.append_assoc] using h
  have hyv : m ∉ y :: v := by simp [hym, hv]
  obtain ⟨_, heq⟩ := eq_of_unique_mem_left hu hyv h'
  simp only [List.cons.injEq] at heq
  exact hxy heq.1.symm

private lemma replaceFirst_pair_left_end {α : Type*} [DecidableEq α]
    {m x : α} {q u : List α} (hu : m ∉ u) :
    replaceFirst [m, x] q (u ++ [m]) = none := by
  rw [replaceFirst_eq_none_iff]
  intro u' v' h
  have h' : u ++ m :: [] = u' ++ m :: (x :: v') := by
    simpa [List.append_assoc] using h
  obtain ⟨_, heq⟩ := eq_of_unique_mem_left hu (by simp) h'
  cases heq

private lemma stepApply?_swapLeft {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {m : β} (hm : ∀ a, m ≠ f a)
    {alph : List α} {x : α} (hx : x ∈ alph) {u v : List β} (hu : m ∉ u) (hv : m ∉ v) :
    stepApply? (alph.map fun a => Rule.ordinary [f a, m] [m, f a]) (u ++ [f x, m] ++ v) =
      some (.cont (u ++ [m, f x] ++ v)) := by
  induction alph with
  | nil => cases hx
  | cons a alph' ih =>
    simp only [List.map_cons, stepApply?, applyRuleFirst, Rule.ordinary]
    by_cases hax : a = x
    · subst hax
      rw [replaceFirst_pair_right_eq (hm a) hu hv]
      rfl
    · have hfax : f a ≠ f x := fun h => hax (hf h)
      rw [replaceFirst_pair_right_ne hfax (hm x) hu hv]
      exact ih (by rcases List.mem_cons.mp hx with rfl | h' <;> [exact absurd rfl hax; exact h'])

private lemma stepApply?_convRight {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f g : α → β} (hf : Function.Injective f) {m : β} (hm : ∀ a, m ≠ f a)
    {alph : List α} {x : α} (hx : x ∈ alph) {u v : List β} (hu : m ∉ u) (hv : m ∉ v) :
    stepApply? (alph.map fun a => Rule.ordinary [m, f a] [g a, m]) (u ++ [m, f x] ++ v) =
      some (.cont (u ++ [g x, m] ++ v)) := by
  induction alph with
  | nil => cases hx
  | cons a alph' ih =>
    simp only [List.map_cons, stepApply?, applyRuleFirst, Rule.ordinary]
    by_cases hax : a = x
    · subst hax
      rw [replaceFirst_pair_left_eq (hm a) hu hv]
      rfl
    · have hfax : f a ≠ f x := fun h => hax (hf h)
      rw [replaceFirst_pair_left_ne hfax (hm x) hu hv]
      exact ih (by rcases List.mem_cons.mp hx with rfl | h' <;> [exact absurd rfl hax; exact h'])

/-! #### Parameterized phase-encoded algorithm -/

/-- Encode a rule `r` of an algorithm over `α` to run inside a phase whose letters are `enc a`,
whose left-end sentinel is `runM`, and whose final-halt marker is `haltM`. Every encoded rule is
ordinary; final rules of the original algorithm emit `haltM` to trigger the phase transition. -/
def encRule {α β : Type*} (enc : α → β) (runM haltM : β) (r : Rule α) : Rule β :=
  if r.lhs.isEmpty then
    if r.isFinal then
      Rule.ordinary [runM] (runM :: r.rhs.map enc ++ [haltM])
    else
      Rule.ordinary [runM] (runM :: r.rhs.map enc)
  else
    if r.isFinal then
      Rule.ordinary (r.lhs.map enc) (r.rhs.map enc ++ [haltM])
    else
      Rule.ordinary (r.lhs.map enc) (r.rhs.map enc)

private lemma replaceFirst_map_with_suffix {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {p q w w' : List α} {suf : List β}
    (h : replaceFirst p q w = some w') :
    ∃ u v, w = u ++ p ++ v ∧ w' = u ++ q ++ v ∧
      replaceFirst (p.map f) (q.map f ++ suf) (w.map f) =
        some ((u ++ q).map f ++ suf ++ v.map f) := by
  obtain ⟨u, v, hw, hw', hmin⟩ := replaceFirst_eq_some_iff.mp h
  refine ⟨u, v, hw, hw', ?_⟩
  rw [replaceFirst_eq_some_iff]
  refine ⟨u.map f, v.map f, ?_, ?_, ?_⟩
  · simp [hw, List.map_append, List.append_assoc]
  · simp [List.map_append, List.append_assoc]
  · intro u' v' huv
    have hlen : u'.length + p.length + v'.length = w.length := by
      have := congrArg List.length huv
      simp at this
      omega
    have hu'le : u'.length ≤ w.length := by omega
    have h1 : (w.take u'.length).map f = u' := by
      have := congrArg (List.take u'.length) huv
      rw [← List.map_take] at this
      simpa [List.append_assoc, List.take_left] using this
    have hdrop : (w.drop u'.length).map f = p.map f ++ v' := by
      have := congrArg (List.drop u'.length) huv
      rw [← List.map_drop] at this
      simpa [List.append_assoc] using this
    have h2 : ((w.drop u'.length).take p.length).map f = p.map f := by
      have := congrArg (List.take p.length) hdrop
      rw [← List.map_take] at this
      simpa [List.take_left] using this
    have hp_eq : (w.drop u'.length).take p.length = p :=
      List.map_injective_iff.mpr hf h2
    have hw_decomp : w = w.take u'.length ++ p ++ (w.drop u'.length).drop p.length := by
      conv_lhs => rw [← List.take_append_drop u'.length w]
      conv_lhs => rw [← List.take_append_drop p.length (w.drop u'.length)]
      rw [hp_eq, List.append_assoc]
    have hle := hmin (w.take u'.length) ((w.drop u'.length).drop p.length) hw_decomp
    rw [List.length_take, Nat.min_eq_left hu'le] at hle
    simpa using hle

private lemma stepApply?_encAlg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {enc : α → β} (henc : Function.Injective enc)
    {runM haltM : β} (hrun : ∀ a, runM ≠ enc a)
    (A : NormalAlgorithm α) (w : List α) :
    match stepApply? A w with
    | none =>
      stepApply? (A.map (encRule enc runM haltM)) (runM :: w.map enc) = none
    | some (.cont w') =>
      stepApply? (A.map (encRule enc runM haltM)) (runM :: w.map enc) =
        some (.cont (runM :: w'.map enc))
    | some (.stop u) =>
      ∃ u₁ u₂, u = u₁ ++ u₂ ∧
        stepApply? (A.map (encRule enc runM haltM)) (runM :: w.map enc) =
          some (.cont (runM :: u₁.map enc ++ [haltM] ++ u₂.map enc)) := by
  induction A with
  | nil => simp [stepApply?]
  | cons r rs ih =>
    simp only [List.map_cons, stepApply?]
    cases hr : applyRuleFirst r w with
    | none =>
      have hrun_not_mem : runM ∉ w.map enc := by
        intro hmem
        obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
        exact hrun a ha.symm
      have hr_ne : r.lhs ≠ [] := by
        intro hnil
        have := applyRuleFirst_empty_lhs hnil w
        rw [hr] at this
        cases this
      have h_enc_none : applyRuleFirst (encRule enc runM haltM r) (runM :: w.map enc) = none := by
        have hise : r.lhs.isEmpty = false := by cases h : r.lhs with | nil => exact absurd h hr_ne | cons _ _ => rfl
        have hrun_not_lhs : runM ∉ r.lhs.map enc := by
          intro hmem
          obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
          exact hrun a ha.symm
        have hmap_ne : r.lhs.map enc ≠ [] := by simp [hr_ne]
        unfold encRule
        rw [hise]
        simp only [Bool.false_eq_true, ↓reduceIte, applyRuleFirst]
        cases r.isFinal with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Rule.ordinary]
          rw [replaceFirst_cons_of_not_mem hmap_ne hrun_not_lhs,
              replaceFirst_map_injective henc]
          change Option.map (runM :: ·) ((applyRuleFirst r w).map (List.map enc)) = none
          rw [hr]; rfl
        | true =>
          simp only [↓reduceIte, Rule.ordinary]
          rw [replaceFirst_cons_of_not_mem hmap_ne hrun_not_lhs]
          have hnone : replaceFirst (r.lhs.map enc) (r.rhs.map enc ++ [haltM]) (w.map enc) = none := by
            rw [replaceFirst_eq_none_iff]
            intro u' v' huv
            have h1 : replaceFirst (r.lhs.map enc) (r.rhs.map enc) (w.map enc) = none := by
              rw [replaceFirst_map_injective henc]
              change (applyRuleFirst r w).map (List.map enc) = none
              rw [hr]; rfl
            exact (replaceFirst_eq_none_iff.mp h1) u' v' huv
          rw [hnone]; rfl
      rw [h_enc_none]
      exact ih
    | some w' =>
      cases hne : r.lhs with
      | nil =>
        have hw' : w' = r.rhs ++ w := by
          have := applyRuleFirst_empty_lhs hne w
          rw [hr] at this
          exact Option.some.inj this
        subst hw'
        have hrun_not_mem : runM ∉ w.map enc := by
          intro hmem
          obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
          exact hrun a ha.symm
        unfold encRule
        simp only [hne, List.isEmpty_nil, ↓reduceIte]
        cases hfin : r.isFinal with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, applyRuleFirst, Rule.ordinary]
          have hrep : replaceFirst [runM] (runM :: r.rhs.map enc) (runM :: w.map enc) =
              some (runM :: (r.rhs ++ w).map enc) := by
            have := replaceFirst_singleton_unique (m := runM) (q := runM :: r.rhs.map enc)
              (u := []) (v := w.map enc) (by simp) hrun_not_mem
            simpa [List.map_append] using this
          rw [hrep]
        | true =>
          simp only [↓reduceIte, applyRuleFirst, Rule.ordinary]
          refine ⟨r.rhs, w, rfl, ?_⟩
          have hrep : replaceFirst [runM] (runM :: r.rhs.map enc ++ [haltM]) (runM :: w.map enc) =
              some (runM :: r.rhs.map enc ++ [haltM] ++ w.map enc) := by
            have := replaceFirst_singleton_unique (m := runM)
              (q := runM :: r.rhs.map enc ++ [haltM])
              (u := []) (v := w.map enc) (by simp) hrun_not_mem
            simpa [List.append_assoc] using this
          rw [hrep]; rfl
      | cons a p' =>
        have hrun_not_lhs : runM ∉ (a :: p').map enc := by
          intro hmem
          obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem
          exact hrun x hx.symm
        have hmap_ne : (a :: p').map enc ≠ [] := by simp
        unfold encRule
        simp only [hne, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        cases hfin : r.isFinal with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, applyRuleFirst, Rule.ordinary]
          rw [replaceFirst_cons_of_not_mem hmap_ne hrun_not_lhs,
              replaceFirst_map_injective henc]
          have hrf : replaceFirst (a :: p') r.rhs w = some w' := by
            simpa [applyRuleFirst, hne] using hr
          rw [hrf]; rfl
        | true =>
          simp only [↓reduceIte, applyRuleFirst, Rule.ordinary]
          have hrf : replaceFirst (a :: p') r.rhs w = some w' := by
            simpa [applyRuleFirst, hne] using hr
          obtain ⟨u, v, _, hw', hrep⟩ :=
            replaceFirst_map_with_suffix henc (suf := [haltM]) hrf
          refine ⟨u ++ r.rhs, v, by simpa [List.append_assoc] using hw', ?_⟩
          rw [replaceFirst_cons_of_not_mem hmap_ne hrun_not_lhs, hrep]
          simp [List.append_assoc]

/-! #### Auxiliary alphabet and construction of `composeAlg` -/

/-- Auxiliary symbols used in Markov's composition algorithm `composeAlg alph A B`:
* `aLetter a`: Phase-A internal copy of letter `a : α`;
* `bLetter a`: Phase-B internal copy of letter `a : α`;
* `convA`: right-sweeping cursor converting input `inl a` into `aLetter a`;
* `runA`: left-end sentinel active while simulating `A`;
* `toB`: left-sweeping marker emitted when `A` halts via a final rule;
* `convB`: right-sweeping cursor converting `aLetter a` into `bLetter a`;
* `runB`: left-end sentinel active while simulating `B`;
* `toOut`: left-sweeping marker emitted when `B` halts via a final rule;
* `convOut`: right-sweeping cursor converting `bLetter a` back into `inl a` and halting. -/
inductive CompAux (α : Type*) : Type _ where
  | aLetter (a : α)
  | bLetter (a : α)
  | convA
  | runA
  | toB
  | convB
  | runB
  | toOut
  | convOut
  deriving DecidableEq, Repr

/-- Encode a word `w` into the Phase-A internal alphabet. -/
def compA {α : Type*} (w : List α) : List (α ⊕ CompAux α) :=
  w.map fun a => Sum.inr (.aLetter a)

/-- Encode a word `w` into the Phase-B internal alphabet. -/
def compB {α : Type*} (w : List α) : List (α ⊕ CompAux α) :=
  w.map fun a => Sum.inr (.bLetter a)

def compGroup1 {α : Type*} (alph : List α) : NormalAlgorithm (α ⊕ CompAux α) :=
  [Rule.ordinary [Sum.inr .runB, Sum.inr .toOut] [Sum.inr .convOut]]
  ++ (alph.map fun a => Rule.ordinary [Sum.inr (.bLetter a), Sum.inr .toOut]
                                   [Sum.inr .toOut, Sum.inr (.bLetter a)])
  ++ (alph.map fun a => Rule.ordinary [Sum.inr .convOut, Sum.inr (.bLetter a)]
                                   [Sum.inl a, Sum.inr .convOut])
  ++ [Rule.final [Sum.inr .convOut] []]

def compGroup2 {α : Type*} (alph : List α) : NormalAlgorithm (α ⊕ CompAux α) :=
  [Rule.ordinary [Sum.inr .runA, Sum.inr .toB] [Sum.inr .runB, Sum.inr .convB]]
  ++ (alph.map fun a => Rule.ordinary [Sum.inr (.aLetter a), Sum.inr .toB]
                                   [Sum.inr .toB, Sum.inr (.aLetter a)])
  ++ (alph.map fun a => Rule.ordinary [Sum.inr .convB, Sum.inr (.aLetter a)]
                                   [Sum.inr (.bLetter a), Sum.inr .convB])
  ++ [Rule.ordinary [Sum.inr .convB] []]

def compGroup3 {α : Type*} (alph : List α) : NormalAlgorithm (α ⊕ CompAux α) :=
  (alph.map fun a => Rule.ordinary [Sum.inr .convA, Sum.inl a]
                                [Sum.inr (.aLetter a), Sum.inr .convA])
  ++ [Rule.ordinary [Sum.inr .convA] []]

def compGroup4 {α : Type*} (B : NormalAlgorithm α) : NormalAlgorithm (α ⊕ CompAux α) :=
  B.map (encRule (fun a => Sum.inr (.bLetter a)) (Sum.inr .runB) (Sum.inr .toOut))
  ++ [Rule.ordinary [Sum.inr .runB] [Sum.inr .convOut]]

def compGroup5 {α : Type*} (A : NormalAlgorithm α) : NormalAlgorithm (α ⊕ CompAux α) :=
  A.map (encRule (fun a => Sum.inr (.aLetter a)) (Sum.inr .runA) (Sum.inr .toB))
  ++ [Rule.ordinary [Sum.inr .runA] [Sum.inr .runB, Sum.inr .convB]]

def compGroup6 {α : Type*} : NormalAlgorithm (α ⊕ CompAux α) :=
  [Rule.ordinary [] [Sum.inr .runA, Sum.inr .convA]]

/-- Markov's composition algorithm (§ 3 of Markov 1951): given a finite alphabet `alph` and two
normal algorithms `A, B` over `alph`, `composeAlg alph A B` computes `w ↦ B(A(w))` on all words over
`alph` embedded via `Sum.inl`. -/
def composeAlg {α : Type*} (alph : List α) (A B : NormalAlgorithm α) :
    NormalAlgorithm (α ⊕ CompAux α) :=
  compGroup1 alph ++ compGroup2 alph ++ compGroup3 alph ++ compGroup4 B ++ compGroup5 A ++ compGroup6

/-! #### Non-interference helpers for the 6 rule groups -/

private lemma compGroup1_none {α : Type*} [DecidableEq α] {alph : List α}
    {w : List (α ⊕ CompAux α)}
    (h1 : Sum.inr .toOut ∉ w) (h2 : Sum.inr .convOut ∉ w) :
    ∀ r ∈ compGroup1 alph, applyRuleFirst r w = none := by
  intro r hr
  simp only [compGroup1, List.mem_append, List.mem_singleton, List.mem_map] at hr
  rcases hr with (((rfl | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩) | rfl)
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h2
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.final]) h2

private lemma compGroup2_none {α : Type*} [DecidableEq α] {alph : List α}
    {w : List (α ⊕ CompAux α)}
    (h1 : Sum.inr .toB ∉ w) (h2 : Sum.inr .convB ∉ w) :
    ∀ r ∈ compGroup2 alph, applyRuleFirst r w = none := by
  intro r hr
  simp only [compGroup2, List.mem_append, List.mem_singleton, List.mem_map] at hr
  rcases hr with (((rfl | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩) | rfl)
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h2
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h2

private lemma compGroup3_none {α : Type*} [DecidableEq α] {alph : List α}
    {w : List (α ⊕ CompAux α)} (h : Sum.inr .convA ∉ w) :
    ∀ r ∈ compGroup3 alph, applyRuleFirst r w = none := by
  intro r hr
  simp only [compGroup3, List.mem_append, List.mem_singleton, List.mem_map] at hr
  rcases hr with ⟨a, _, rfl⟩ | rfl
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h

private lemma compGroup4_none {α : Type*} [DecidableEq α] {B : NormalAlgorithm α}
    {w : List (α ⊕ CompAux α)}
    (h1 : Sum.inr .runB ∉ w) (h2 : ∀ a, Sum.inr (.bLetter a) ∉ w) :
    ∀ r ∈ compGroup4 B, applyRuleFirst r w = none := by
  intro r hr
  simp only [compGroup4, List.mem_append, List.mem_singleton, List.mem_map] at hr
  rcases hr with ⟨r₀, _, rfl⟩ | rfl
  · unfold encRule
    cases hl : r₀.lhs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      cases r₀.isFinal <;> exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1
    | cons a p =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases r₀.isFinal <;>
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) (h2 a)
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1

private lemma compGroup5_none {α : Type*} [DecidableEq α] {A : NormalAlgorithm α}
    {w : List (α ⊕ CompAux α)}
    (h1 : Sum.inr .runA ∉ w) (h2 : ∀ a, Sum.inr (.aLetter a) ∉ w) :
    ∀ r ∈ compGroup5 A, applyRuleFirst r w = none := by
  intro r hr
  simp only [compGroup5, List.mem_append, List.mem_singleton, List.mem_map] at hr
  rcases hr with ⟨r₀, _, rfl⟩ | rfl
  · unfold encRule
    cases hl : r₀.lhs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      cases r₀.isFinal <;> exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1
    | cons a p =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases r₀.isFinal <;>
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) (h2 a)
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1

private lemma mem_compA_iff {α : Type*} {x : α ⊕ CompAux α} {w : List α} :
    x ∈ compA w ↔ ∃ a ∈ w, Sum.inr (.aLetter a) = x := by
  simp [compA]

private lemma mem_compB_iff {α : Type*} {x : α ⊕ CompAux α} {w : List α} :
    x ∈ compB w ↔ ∃ a ∈ w, Sum.inr (.bLetter a) = x := by
  simp [compB]

private lemma not_mem_map_inl {α : Type*} (m : CompAux α) (w : List α) :
    Sum.inr m ∉ w.map Sum.inl := by
  simp

private lemma not_mem_compA_of_ne {α : Type*} {m : CompAux α}
    (hm : ∀ a, CompAux.aLetter a ≠ m) (w : List α) :
    Sum.inr m ∉ compA w := by
  simp only [mem_compA_iff, Sum.inr.injEq, not_exists, not_and]
  intro a _ h
  exact hm a h

private lemma not_mem_compB_of_ne {α : Type*} {m : CompAux α}
    (hm : ∀ a, CompAux.bLetter a ≠ m) (w : List α) :
    Sum.inr m ∉ compB w := by
  simp only [mem_compB_iff, Sum.inr.injEq, not_exists, not_and]
  intro a _ h
  exact hm a h

/-! #### Phase transition lemmas for `composeAlg` -/

private lemma composeAlg_phase0_step {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) (w : List α) :
    step (composeAlg alph A B) (w.map Sum.inl) =
      .cont ([Sum.inr .runA, Sum.inr .convA] ++ w.map Sum.inl) := by
  unfold composeAlg
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
  rw [step_append_of_none (compGroup1_none (not_mem_map_inl _ _) (not_mem_map_inl _ _))]
  rw [step_append_of_none (compGroup2_none (not_mem_map_inl _ _) (not_mem_map_inl _ _))]
  rw [step_append_of_none (compGroup3_none (not_mem_map_inl _ _))]
  rw [step_append_of_none (compGroup4_none (not_mem_map_inl _ _) (fun _ => not_mem_map_inl _ _))]
  rw [step_append_of_none (compGroup5_none (not_mem_map_inl _ _) (fun _ => not_mem_map_inl _ _))]
  simp [compGroup6, step_cons, applyRuleFirst, Rule.ordinary, replaceFirst_nil_lhs]

private lemma composeAlg_phase1_loop {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) :
    ∀ (w₁ w₂ : List α), WordOver alph w₂ →
      StepMulti (composeAlg alph A B)
        (Sum.inr .runA :: compA w₁ ++ [Sum.inr .convA] ++ w₂.map Sum.inl)
        (w₂.length + 1)
        (Sum.inr .runA :: compA (w₁ ++ w₂)) := by
  intro w₁ w₂
  induction w₂ generalizing w₁ with
  | nil =>
    intro _
    refine .single ?_
    let s := Sum.inr .runA :: compA w₁ ++ [Sum.inr .convA] ++ ([] : List α).map Sum.inl
    have hs1 : Sum.inr .toOut ∉ s := by
      simp [s, not_mem_compA_of_ne]
    have hs2 : Sum.inr .convOut ∉ s := by
      simp [s, not_mem_compA_of_ne]
    have hs3 : Sum.inr .toB ∉ s := by
      simp [s, not_mem_compA_of_ne]
    have hs4 : Sum.inr .convB ∉ s := by
      simp [s, not_mem_compA_of_ne]
    unfold composeAlg
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    rw [step_append_of_none (compGroup1_none hs1 hs2)]
    rw [step_append_of_none (compGroup2_none hs3 hs4)]
    have hpre : Sum.inr .convA ∉ Sum.inr .runA :: compA w₁ := by
      simp [not_mem_compA_of_ne]
    have hg3 : stepApply? (compGroup3 alph) s = some (.cont (Sum.inr .runA :: compA w₁)) := by
      unfold compGroup3
      rw [stepApply?_append]
      have hnone : stepApply? (alph.map fun a => Rule.ordinary [Sum.inr .convA, Sum.inl a]
          [Sum.inr (.aLetter a), Sum.inr .convA]) s = none := by
        rw [stepApply?_eq_none_iff]
        intro r hr
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, List.map_nil, List.append_nil]
        exact replaceFirst_pair_left_end hpre
      rw [hnone]
      simp only [stepApply?, applyRuleFirst, Rule.ordinary, s, List.map_nil, List.append_nil]
      have hrep := replaceFirst_singleton_unique (m := Sum.inr .convA) (q := [])
        (u := Sum.inr .runA :: compA w₁) (v := []) hpre (by simp)
      simp only [List.append_nil] at hrep
      rw [hrep]
      rfl
    simpa [List.append_nil] using step_append_of_some hg3
  | cons a w₂' ih =>
    intro hw₂
    have ha : a ∈ alph := hw₂ a (List.mem_cons_self ..)
    have hw₂' : WordOver alph w₂' := fun x hx => hw₂ x (List.mem_cons_of_mem a hx)
    let s := Sum.inr .runA :: compA w₁ ++ [Sum.inr .convA] ++ (a :: w₂').map Sum.inl
    have hs1 : Sum.inr .toOut ∉ s := by simp [s, not_mem_compA_of_ne, not_mem_map_inl]
    have hs2 : Sum.inr .convOut ∉ s := by simp [s, not_mem_compA_of_ne, not_mem_map_inl]
    have hs3 : Sum.inr .toB ∉ s := by simp [s, not_mem_compA_of_ne, not_mem_map_inl]
    have hs4 : Sum.inr .convB ∉ s := by simp [s, not_mem_compA_of_ne, not_mem_map_inl]
    have hstep : step (composeAlg alph A B) s =
        .cont (Sum.inr .runA :: compA (w₁ ++ [a]) ++ [Sum.inr .convA] ++ w₂'.map Sum.inl) := by
      unfold composeAlg
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
      rw [step_append_of_none (compGroup1_none hs1 hs2)]
      rw [step_append_of_none (compGroup2_none hs3 hs4)]
      have hg3 : stepApply? (compGroup3 alph) s =
          some (.cont (Sum.inr .runA :: compA (w₁ ++ [a]) ++ [Sum.inr .convA] ++ w₂'.map Sum.inl)) := by
        unfold compGroup3
        rw [stepApply?_append]
        have hpre : (Sum.inr CompAux.convA : α ⊕ CompAux α) ∉ Sum.inr .runA :: compA w₁ := by
          simp [not_mem_compA_of_ne]
        have hsuf : (Sum.inr CompAux.convA : α ⊕ CompAux α) ∉ w₂'.map Sum.inl := not_mem_map_inl _ _
        have hconv := stepApply?_convRight (f := Sum.inl)
          (g := fun x => (Sum.inr (CompAux.aLetter x) : α ⊕ CompAux α))
          sum_inl_injective (m := Sum.inr CompAux.convA) (fun _ => by simp) ha hpre hsuf
        have hs_eq : s = (Sum.inr .runA :: compA w₁) ++ [Sum.inr .convA, Sum.inl a] ++ w₂'.map Sum.inl := by
          simp [s, List.append_assoc]
        rw [hs_eq, hconv]
        simp [compA, List.map_append, List.append_assoc]
      exact step_append_of_some hg3
    have hrest := ih (w₁ ++ [a]) hw₂'
    have hrest' : StepMulti (composeAlg alph A B)
        (Sum.inr .runA :: compA (w₁ ++ [a]) ++ [Sum.inr .convA] ++ w₂'.map Sum.inl)
        (w₂'.length + 1) (Sum.inr .runA :: compA (w₁ ++ a :: w₂')) := by
      simpa [List.append_assoc] using hrest
    exact StepMulti.cons hstep hrest'

private lemma composeAlg_phase0_to_phase2 {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) {w : List α} (hw : WordOver alph w) :
    StepMulti (composeAlg alph A B) (w.map Sum.inl) (w.length + 2) (Sum.inr .runA :: compA w) := by
  have h0 := StepMulti.single (composeAlg_phase0_step alph A B w)
  have h1 := composeAlg_phase1_loop alph A B [] w hw
  have h1' : StepMulti (composeAlg alph A B) ([Sum.inr .runA, Sum.inr .convA] ++ w.map Sum.inl)
      (w.length + 1) (Sum.inr .runA :: compA w) := by
    simpa [compA] using h1
  have htot := h0.trans h1'
  rwa [show 1 + (w.length + 1) = w.length + 2 by omega] at htot

private lemma list_rev_ind {α : Type*} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ l a, P l → P (l ++ [a])) : ∀ l, P l := by
  intro l
  have hrev : ∀ r : List α, P r.reverse := by
    intro r
    induction r with
    | nil => exact hnil
    | cons a r ih =>
      rw [List.reverse_cons]
      exact hsnoc r.reverse a ih
  simpa using hrev l.reverse

private lemma composeAlg_phase3_to_phase4 {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) :
    ∀ (u₁ u₂ : List α), WordOver alph u₁ →
      StepMulti (composeAlg alph A B)
        (Sum.inr .runA :: compA u₁ ++ [Sum.inr .toB] ++ compA u₂)
        (u₁.length + 1)
        ([Sum.inr .runB, Sum.inr .convB] ++ compA (u₁ ++ u₂)) := by
  intro u₁
  induction u₁ using list_rev_ind with
  | hnil =>
    intro u₂ _
    refine .single ?_
    let s := Sum.inr .runA :: compA [] ++ [Sum.inr .toB] ++ compA u₂
    have hs1 : Sum.inr .toOut ∉ s := by simp [s, compA]
    have hs2 : Sum.inr .convOut ∉ s := by simp [s, compA]
    unfold composeAlg
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    rw [step_append_of_none (compGroup1_none hs1 hs2)]
    have hg2 : stepApply? (compGroup2 alph) s =
        some (.cont ([Sum.inr .runB, Sum.inr .convB] ++ compA u₂)) := by
      unfold compGroup2
      simp only [List.append_assoc, List.cons_append, List.nil_append, stepApply?, applyRuleFirst,
        Rule.ordinary, s, compA, List.map_nil]
      have hrep := replaceFirst_pair_right_eq (x := (Sum.inr CompAux.runA : α ⊕ CompAux α))
        (m := Sum.inr CompAux.toB) (q := [Sum.inr .runB, Sum.inr .convB]) (u := []) (v := compA u₂)
        (by simp) (by simp) (not_mem_compA_of_ne (fun _ => by simp) u₂)
      simp only [List.nil_append, List.cons_append, compA] at hrep
      rw [hrep]
      rfl
    simpa [s, List.nil_append] using step_append_of_some hg2
  | hsnoc u₁' a ih =>
    intro u₂ hu₁
    have hu₁' : WordOver alph u₁' := fun x hx => hu₁ x (List.mem_append_left [a] hx)
    have ha : a ∈ alph := hu₁ a (List.mem_append_right u₁' (List.mem_singleton_self a))
    let s := Sum.inr .runA :: compA (u₁' ++ [a]) ++ [Sum.inr .toB] ++ compA u₂
    have hs1 : Sum.inr .toOut ∉ s := by simp [s, not_mem_compA_of_ne]
    have hs2 : Sum.inr .convOut ∉ s := by simp [s, not_mem_compA_of_ne]
    have hstep : step (composeAlg alph A B) s =
        .cont (Sum.inr .runA :: compA u₁' ++ [Sum.inr .toB] ++ compA (a :: u₂)) := by
      unfold composeAlg
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
      rw [step_append_of_none (compGroup1_none hs1 hs2)]
      have hpre : Sum.inr .toB ∉ Sum.inr .runA :: compA u₁' := by simp [not_mem_compA_of_ne]
      have hsuf : Sum.inr .toB ∉ compA u₂ := not_mem_compA_of_ne (fun _ => by simp) u₂
      have hs_eq : s = (Sum.inr .runA :: compA u₁') ++ [Sum.inr (.aLetter a), Sum.inr .toB] ++ compA u₂ := by
        simp [s, compA, List.map_append, List.append_assoc]
      have hg2 : stepApply? (compGroup2 alph) s =
          some (.cont (Sum.inr .runA :: compA u₁' ++ [Sum.inr .toB] ++ compA (a :: u₂))) := by
        unfold compGroup2
        rw [List.append_assoc, List.append_assoc, List.cons_append, List.nil_append, stepApply?]
        have hfirst : applyRuleFirst (Rule.ordinary [Sum.inr .runA, Sum.inr .toB]
            [Sum.inr .runB, Sum.inr .convB]) s = none := by
          rw [hs_eq]
          exact replaceFirst_pair_right_ne (by simp) (by simp) hpre hsuf
        rw [hfirst, stepApply?_append]
        have hswap := stepApply?_swapLeft (f := fun x => (Sum.inr (CompAux.aLetter x) : α ⊕ CompAux α))
          (fun _ _ h => by cases h; rfl) (m := Sum.inr CompAux.toB) (fun _ => by simp) ha hpre hsuf
        rw [hs_eq, hswap]
        simp [compA, List.append_assoc]
      exact step_append_of_some hg2
    have hrest := ih (a :: u₂) hu₁'
    have hrest' : StepMulti (composeAlg alph A B)
        (Sum.inr .runA :: compA u₁' ++ [Sum.inr .toB] ++ compA (a :: u₂))
        (u₁'.length + 1)
        ([Sum.inr .runB, Sum.inr .convB] ++ compA ((u₁' ++ [a]) ++ u₂)) := by
      simpa [List.append_assoc] using hrest
    have hlen : (u₁' ++ [a]).length + 1 = (u₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep hrest'

private lemma composeAlg_phase4_loop {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) :
    ∀ (u₁ u₂ : List α), WordOver alph u₂ →
      StepMulti (composeAlg alph A B)
        (Sum.inr .runB :: compB u₁ ++ [Sum.inr .convB] ++ compA u₂)
        (u₂.length + 1)
        (Sum.inr .runB :: compB (u₁ ++ u₂)) := by
  intro u₁ u₂
  induction u₂ generalizing u₁ with
  | nil =>
    intro _
    refine .single ?_
    let s := Sum.inr .runB :: compB u₁ ++ [Sum.inr .convB] ++ compA []
    have hs1 : Sum.inr .toOut ∉ s := by simp [s, compA, not_mem_compB_of_ne]
    have hs2 : Sum.inr .convOut ∉ s := by simp [s, compA, not_mem_compB_of_ne]
    have hpre : Sum.inr .convB ∉ Sum.inr .runB :: compB u₁ := by simp [not_mem_compB_of_ne]
    have hnotB : Sum.inr .toB ∉ s := by simp [s, compA, not_mem_compB_of_ne]
    unfold composeAlg
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    rw [step_append_of_none (compGroup1_none hs1 hs2)]
    have hg2 : stepApply? (compGroup2 alph) s = some (.cont (Sum.inr .runB :: compB u₁)) := by
      unfold compGroup2
      rw [stepApply?_append, stepApply?_append, stepApply?_append]
      have hn1 : stepApply? [Rule.ordinary [Sum.inr .runA, Sum.inr .toB] [Sum.inr .runB, Sum.inr .convB]] s = none := by
        rw [stepApply?_eq_none_iff]
        intro r hr
        simp only [List.mem_singleton] at hr; subst hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnotB
      have hn2 : stepApply? (alph.map fun a => Rule.ordinary [Sum.inr (.aLetter a), Sum.inr .toB]
          [Sum.inr .toB, Sum.inr (.aLetter a)]) s = none := by
        rw [stepApply?_eq_none_iff]
        intro r hr
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnotB
      have hn3 : stepApply? (alph.map fun a => Rule.ordinary [Sum.inr .convB, Sum.inr (.aLetter a)]
          [Sum.inr (.bLetter a), Sum.inr .convB]) s = none := by
        rw [stepApply?_eq_none_iff]
        intro r hr
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, compA, List.map_nil, List.append_nil]
        exact replaceFirst_pair_left_end hpre
      rw [hn1, hn2, hn3]
      simp only [stepApply?, applyRuleFirst, Rule.ordinary, s, compA, List.map_nil, List.append_nil]
      have hrep := replaceFirst_singleton_unique (m := Sum.inr .convB) (q := [])
        (u := Sum.inr .runB :: compB u₁) (v := []) hpre (by simp)
      simp only [List.append_nil] at hrep
      rw [hrep]
      rfl
    simpa [List.append_nil] using step_append_of_some hg2
  | cons a u₂' ih =>
    intro hu₂
    have ha : a ∈ alph := hu₂ a (List.mem_cons_self ..)
    have hu₂' : WordOver alph u₂' := fun x hx => hu₂ x (List.mem_cons_of_mem a hx)
    let s := Sum.inr .runB :: compB u₁ ++ [Sum.inr .convB] ++ compA (a :: u₂')
    have hs1 : Sum.inr .toOut ∉ s := by simp [s, not_mem_compB_of_ne, not_mem_compA_of_ne]
    have hs2 : Sum.inr .convOut ∉ s := by simp [s, not_mem_compB_of_ne, not_mem_compA_of_ne]
    have hnotB : Sum.inr .toB ∉ s := by simp [s, not_mem_compB_of_ne, not_mem_compA_of_ne]
    have hstep : step (composeAlg alph A B) s =
        .cont (Sum.inr .runB :: compB (u₁ ++ [a]) ++ [Sum.inr .convB] ++ compA u₂') := by
      unfold composeAlg
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
      rw [step_append_of_none (compGroup1_none hs1 hs2)]
      have hg2 : stepApply? (compGroup2 alph) s =
          some (.cont (Sum.inr .runB :: compB (u₁ ++ [a]) ++ [Sum.inr .convB] ++ compA u₂')) := by
        unfold compGroup2
        rw [stepApply?_append, stepApply?_append, stepApply?_append]
        have hn1 : stepApply? [Rule.ordinary [Sum.inr .runA, Sum.inr .toB] [Sum.inr .runB, Sum.inr .convB]] s = none := by
          rw [stepApply?_eq_none_iff]
          intro r hr
          simp only [List.mem_singleton] at hr; subst hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnotB
        have hn2 : stepApply? (alph.map fun x => Rule.ordinary [Sum.inr (.aLetter x), Sum.inr .toB]
            [Sum.inr .toB, Sum.inr (.aLetter x)]) s = none := by
          rw [stepApply?_eq_none_iff]
          intro r hr
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnotB
        rw [hn1, hn2]
        have hpre : Sum.inr .convB ∉ Sum.inr .runB :: compB u₁ := by simp [not_mem_compB_of_ne]
        have hsuf : Sum.inr .convB ∉ compA u₂' := not_mem_compA_of_ne (fun _ => by simp) u₂'
        have hconv := stepApply?_convRight (f := fun x => (Sum.inr (CompAux.aLetter x) : α ⊕ CompAux α))
          (g := fun x => (Sum.inr (CompAux.bLetter x) : α ⊕ CompAux α)) (fun _ _ h => by cases h; rfl)
          (m := Sum.inr CompAux.convB) (fun _ => by simp) ha hpre hsuf
        have hs_eq : s = (Sum.inr .runB :: compB u₁) ++ [Sum.inr .convB, Sum.inr (.aLetter a)] ++ compA u₂' := by
          simp [s, compA, List.append_assoc]
        rw [hs_eq, hconv]
        simp [compB, List.map_append, List.append_assoc]
      exact step_append_of_some hg2
    have hrest := ih (u₁ ++ [a]) hu₂'
    have hrest' : StepMulti (composeAlg alph A B)
        (Sum.inr .runB :: compB (u₁ ++ [a]) ++ [Sum.inr .convB] ++ compA u₂')
        (u₂'.length + 1) (Sum.inr .runB :: compB (u₁ ++ a :: u₂')) := by
      simpa [List.append_assoc] using hrest
    exact StepMulti.cons hstep hrest'

private lemma composeAlg_phase4_to_phase5 {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) {u : List α} (hu : WordOver alph u) :
    StepMulti (composeAlg alph A B)
      ([Sum.inr .runB, Sum.inr .convB] ++ compA u)
      (u.length + 1)
      (Sum.inr .runB :: compB u) := by
  simpa [compB] using composeAlg_phase4_loop alph A B [] u hu

private lemma composeAlg_phase6_to_phase7 {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) :
    ∀ (v₁ v₂ : List α), WordOver alph v₁ →
      StepMulti (composeAlg alph A B)
        (Sum.inr .runB :: compB v₁ ++ [Sum.inr .toOut] ++ compB v₂)
        (v₁.length + 1)
        (Sum.inr .convOut :: compB (v₁ ++ v₂)) := by
  intro v₁
  induction v₁ using list_rev_ind with
  | hnil =>
    intro v₂ _
    refine .single ?_
    let s := Sum.inr .runB :: compB [] ++ [Sum.inr .toOut] ++ compB v₂
    unfold composeAlg
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    have hg1 : stepApply? (compGroup1 alph) s =
        some (.cont (Sum.inr .convOut :: compB v₂)) := by
      unfold compGroup1
      simp only [List.append_assoc, List.cons_append, List.nil_append, stepApply?, applyRuleFirst,
        Rule.ordinary, s, compB, List.map_nil]
      have hrep := replaceFirst_pair_right_eq (x := (Sum.inr CompAux.runB : α ⊕ CompAux α))
        (m := Sum.inr CompAux.toOut) (q := [Sum.inr .convOut]) (u := []) (v := compB v₂)
        (by simp) (by simp) (not_mem_compB_of_ne (fun _ => by simp) v₂)
      simp only [List.nil_append, List.cons_append, compB] at hrep
      rw [hrep]
      rfl
    simpa [s, List.nil_append] using step_append_of_some hg1
  | hsnoc v₁' a ih =>
    intro v₂ hv₁
    have hv₁' : WordOver alph v₁' := fun x hx => hv₁ x (List.mem_append_left [a] hx)
    have ha : a ∈ alph := hv₁ a (List.mem_append_right v₁' (List.mem_singleton_self a))
    let s := Sum.inr .runB :: compB (v₁' ++ [a]) ++ [Sum.inr .toOut] ++ compB v₂
    have hstep : step (composeAlg alph A B) s =
        .cont (Sum.inr .runB :: compB v₁' ++ [Sum.inr .toOut] ++ compB (a :: v₂)) := by
      unfold composeAlg
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
      have hpre : Sum.inr .toOut ∉ Sum.inr .runB :: compB v₁' := by simp [not_mem_compB_of_ne]
      have hsuf : Sum.inr .toOut ∉ compB v₂ := not_mem_compB_of_ne (fun _ => by simp) v₂
      have hs_eq : s = (Sum.inr .runB :: compB v₁') ++ [Sum.inr (.bLetter a), Sum.inr .toOut] ++ compB v₂ := by
        simp [s, compB, List.map_append, List.append_assoc]
      have hg1 : stepApply? (compGroup1 alph) s =
          some (.cont (Sum.inr .runB :: compB v₁' ++ [Sum.inr .toOut] ++ compB (a :: v₂))) := by
        unfold compGroup1
        rw [List.append_assoc, List.append_assoc, List.cons_append, List.nil_append, stepApply?]
        have hfirst : applyRuleFirst (Rule.ordinary [Sum.inr .runB, Sum.inr .toOut]
            [Sum.inr .convOut]) s = none := by
          rw [hs_eq]
          exact replaceFirst_pair_right_ne (by simp) (by simp) hpre hsuf
        rw [hfirst, stepApply?_append]
        have hswap := stepApply?_swapLeft (f := fun x => (Sum.inr (CompAux.bLetter x) : α ⊕ CompAux α))
          (fun _ _ h => by cases h; rfl) (m := Sum.inr CompAux.toOut) (fun _ => by simp) ha hpre hsuf
        rw [hs_eq, hswap]
        simp [compB, List.append_assoc]
      exact step_append_of_some hg1
    have hrest := ih (a :: v₂) hv₁'
    have hrest' : StepMulti (composeAlg alph A B)
        (Sum.inr .runB :: compB v₁' ++ [Sum.inr .toOut] ++ compB (a :: v₂))
        (v₁'.length + 1)
        (Sum.inr .convOut :: compB ((v₁' ++ [a]) ++ v₂)) := by
      simpa [List.append_assoc] using hrest
    have hlen : (v₁' ++ [a]).length + 1 = (v₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep hrest'

private lemma composeAlg_phase7_loop {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) :
    ∀ (v₁ v₂ : List α), WordOver alph v₂ →
      EvaluatesTo (composeAlg alph A B)
        (v₁.map Sum.inl ++ [Sum.inr .convOut] ++ compB v₂)
        (v₂.length + 1)
        ((v₁ ++ v₂).map Sum.inl) := by
  intro v₁ v₂
  induction v₂ generalizing v₁ with
  | nil =>
    intro _
    refine .stop ?_
    let s := v₁.map Sum.inl ++ [Sum.inr .convOut] ++ compB []
    have hnotOut : Sum.inr .toOut ∉ s := by simp [s, compB, not_mem_map_inl]
    have hpre : (Sum.inr CompAux.convOut : α ⊕ CompAux α) ∉ v₁.map Sum.inl := not_mem_map_inl _ _
    unfold composeAlg
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    have hg1 : stepApply? (compGroup1 alph) s = some (.stop (v₁.map Sum.inl)) := by
      unfold compGroup1
      rw [stepApply?_append, stepApply?_append, stepApply?_append]
      have hn1 : stepApply? [Rule.ordinary [Sum.inr .runB, Sum.inr .toOut] [Sum.inr .convOut]] s = none := by
        rw [stepApply?_eq_none_iff]
        intro r hr
        simp only [List.mem_singleton] at hr; subst hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnotOut
      have hn2 : stepApply? (alph.map fun a => Rule.ordinary [Sum.inr (.bLetter a), Sum.inr .toOut]
          [Sum.inr .toOut, Sum.inr (.bLetter a)]) s = none := by
        rw [stepApply?_eq_none_iff]
        intro r hr
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnotOut
      have hn3 : stepApply? (alph.map fun a => Rule.ordinary [Sum.inr .convOut, Sum.inr (.bLetter a)]
          [Sum.inl a, Sum.inr .convOut]) s = none := by
        rw [stepApply?_eq_none_iff]
        intro r hr
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, compB, List.map_nil, List.append_nil]
        exact replaceFirst_pair_left_end hpre
      rw [hn1, hn2, hn3]
      simp only [stepApply?, applyRuleFirst, Rule.final, s, compB, List.map_nil, List.append_nil]
      have hrep := replaceFirst_singleton_unique (m := (Sum.inr CompAux.convOut : α ⊕ CompAux α))
        (q := []) (u := v₁.map Sum.inl) (v := []) hpre (by simp)
      simp only [List.append_nil] at hrep
      rw [hrep]
      rfl
    simpa [s, List.append_nil] using step_append_of_some hg1
  | cons a v₂' ih =>
    intro hv₂
    have ha : a ∈ alph := hv₂ a (List.mem_cons_self ..)
    have hv₂' : WordOver alph v₂' := fun x hx => hv₂ x (List.mem_cons_of_mem a hx)
    let s := v₁.map Sum.inl ++ [Sum.inr .convOut] ++ compB (a :: v₂')
    have hnotOut : Sum.inr .toOut ∉ s := by simp [s, not_mem_map_inl, not_mem_compB_of_ne]
    have hstep : step (composeAlg alph A B) s =
        .cont ((v₁ ++ [a]).map Sum.inl ++ [Sum.inr .convOut] ++ compB v₂') := by
      unfold composeAlg
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
      have hg1 : stepApply? (compGroup1 alph) s =
          some (.cont ((v₁ ++ [a]).map Sum.inl ++ [Sum.inr .convOut] ++ compB v₂')) := by
        unfold compGroup1
        rw [stepApply?_append, stepApply?_append, stepApply?_append]
        have hn1 : stepApply? [Rule.ordinary [Sum.inr .runB, Sum.inr .toOut] [Sum.inr .convOut]] s = none := by
          rw [stepApply?_eq_none_iff]
          intro r hr
          simp only [List.mem_singleton] at hr; subst hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnotOut
        have hn2 : stepApply? (alph.map fun x => Rule.ordinary [Sum.inr (.bLetter x), Sum.inr .toOut]
            [Sum.inr .toOut, Sum.inr (.bLetter x)]) s = none := by
          rw [stepApply?_eq_none_iff]
          intro r hr
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnotOut
        rw [hn1, hn2]
        have hpre : (Sum.inr CompAux.convOut : α ⊕ CompAux α) ∉ v₁.map Sum.inl := not_mem_map_inl _ _
        have hsuf : (Sum.inr CompAux.convOut : α ⊕ CompAux α) ∉ compB v₂' :=
          not_mem_compB_of_ne (fun _ => by simp) v₂'
        have hconv := stepApply?_convRight (f := fun x => (Sum.inr (CompAux.bLetter x) : α ⊕ CompAux α))
          (g := Sum.inl) (fun _ _ h => by cases h; rfl)
          (m := Sum.inr CompAux.convOut) (fun _ => by simp) ha hpre hsuf
        have hs_eq : s = v₁.map Sum.inl ++ [Sum.inr .convOut, Sum.inr (.bLetter a)] ++ compB v₂' := by
          simp [s, compB, List.append_assoc]
        rw [hs_eq, hconv]
        simp [List.map_append, List.append_assoc]
      exact step_append_of_some hg1
    have hrest := ih (v₁ ++ [a]) hv₂'
    have hrest' : EvaluatesTo (composeAlg alph A B)
        ((v₁ ++ [a]).map Sum.inl ++ [Sum.inr .convOut] ++ compB v₂')
        (v₂'.length + 1) ((v₁ ++ a :: v₂').map Sum.inl) := by
      simpa [List.append_assoc] using hrest
    exact EvaluatesTo.cont hstep hrest'

private lemma composeAlg_phase7_halts {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) {v : List α} (hv : WordOver alph v) :
    EvaluatesTo (composeAlg alph A B)
      (Sum.inr .convOut :: compB v) (v.length + 1) (v.map Sum.inl) := by
  simpa using composeAlg_phase7_loop alph A B [] v hv

/-! #### Simulation of Phase A and Phase B inside `composeAlg` -/

private lemma composeAlg_phaseA_step_cont {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) {w w' : List α}
    (hs : step A w = .cont w') :
    step (composeAlg alph A B) (Sum.inr .runA :: compA w) = .cont (Sum.inr .runA :: compA w') := by
  have happ : stepApply? A w = some (.cont w') := by
    unfold step at hs
    cases h : stepApply? A w with
    | none => simp [h] at hs
    | some res => rw [h] at hs; cases hs; rfl
  let s := Sum.inr .runA :: compA w
  have hs1 : Sum.inr .toOut ∉ s := by simp [s, not_mem_compA_of_ne]
  have hs2 : Sum.inr .convOut ∉ s := by simp [s, not_mem_compA_of_ne]
  have hs3 : Sum.inr .toB ∉ s := by simp [s, not_mem_compA_of_ne]
  have hs4 : Sum.inr .convB ∉ s := by simp [s, not_mem_compA_of_ne]
  have hs5 : Sum.inr .convA ∉ s := by simp [s, not_mem_compA_of_ne]
  have hs6 : Sum.inr .runB ∉ s := by simp [s, not_mem_compA_of_ne]
  have hs7 : ∀ a, Sum.inr (.bLetter a) ∉ s := fun _ => by simp [s, not_mem_compA_of_ne]
  unfold composeAlg
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
  rw [step_append_of_none (compGroup1_none hs1 hs2)]
  rw [step_append_of_none (compGroup2_none hs3 hs4)]
  rw [step_append_of_none (compGroup3_none hs5)]
  rw [step_append_of_none (compGroup4_none hs6 hs7)]
  have h5 := stepApply?_encAlg (enc := fun a => (Sum.inr (CompAux.aLetter a) : α ⊕ CompAux α))
    (fun _ _ h => by cases h; rfl) (runM := Sum.inr CompAux.runA) (haltM := Sum.inr CompAux.toB)
    (fun _ => by simp) A w
  rw [happ] at h5
  dsimp only at h5
  have hg5 : stepApply? (compGroup5 A) s = some (.cont (Sum.inr .runA :: compA w')) := by
    unfold compGroup5
    rw [stepApply?_append]
    dsimp only [s, compA]
    rw [h5]
  exact step_append_of_some hg5

private lemma composeAlg_phaseA_stop_to_phaseB {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) (hA : AlgOver alph A) {w u : List α}
    (hw : WordOver alph w) (hs : step A w = .stop u) :
    ∃ k, 0 < k ∧ StepMulti (composeAlg alph A B) (Sum.inr .runA :: compA w) k
      (Sum.inr .runB :: compB u) := by
  have hu : WordOver alph u := wordOver_of_step_stop hA hw hs
  let s := Sum.inr .runA :: compA w
  have hs1 : Sum.inr .toOut ∉ s := by simp [s, not_mem_compA_of_ne]
  have hs2 : Sum.inr .convOut ∉ s := by simp [s, not_mem_compA_of_ne]
  have hs3 : Sum.inr .toB ∉ s := by simp [s, not_mem_compA_of_ne]
  have hs4 : Sum.inr .convB ∉ s := by simp [s, not_mem_compA_of_ne]
  have hs5 : Sum.inr .convA ∉ s := by simp [s, not_mem_compA_of_ne]
  have hs6 : Sum.inr .runB ∉ s := by simp [s, not_mem_compA_of_ne]
  have hs7 : ∀ a, Sum.inr (.bLetter a) ∉ s := fun _ => by simp [s, not_mem_compA_of_ne]
  have h5 := stepApply?_encAlg (enc := fun a => (Sum.inr (CompAux.aLetter a) : α ⊕ CompAux α))
    (fun _ _ h => by cases h; rfl) (runM := Sum.inr CompAux.runA) (haltM := Sum.inr CompAux.toB)
    (fun _ => by simp) A w
  unfold step at hs
  cases happ : stepApply? A w with
  | none =>
    simp only [happ, Option.getD_none, StepResult.stop.injEq] at hs
    subst hs
    rw [happ] at h5
    dsimp only at h5
    have hstep : step (composeAlg alph A B) s =
        .cont ([Sum.inr .runB, Sum.inr .convB] ++ compA w) := by
      unfold composeAlg
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
      rw [step_append_of_none (compGroup1_none hs1 hs2)]
      rw [step_append_of_none (compGroup2_none hs3 hs4)]
      rw [step_append_of_none (compGroup3_none hs5)]
      rw [step_append_of_none (compGroup4_none hs6 hs7)]
      have hg5 : stepApply? (compGroup5 A) s =
          some (.cont ([Sum.inr .runB, Sum.inr .convB] ++ compA w)) := by
        unfold compGroup5
        rw [stepApply?_append]
        dsimp only [s, compA]
        rw [h5]
        simp only [stepApply?, applyRuleFirst, Rule.ordinary]
        have hrep := replaceFirst_singleton_unique (m := (Sum.inr CompAux.runA : α ⊕ CompAux α))
          (q := [Sum.inr .runB, Sum.inr .convB]) (u := []) (v := compA w)
          (by simp) (not_mem_compA_of_ne (fun _ => by simp) w)
        simp only [List.nil_append, List.cons_append, compA] at hrep
        rw [hrep]
        rfl
      exact step_append_of_some hg5
    exact ⟨1 + (w.length + 1), by omega,
      (StepMulti.single hstep).trans (composeAlg_phase4_to_phase5 alph A B hw)⟩
  | some res =>
    rw [happ] at hs
    cases hs
    rw [happ] at h5
    obtain ⟨u₁, u₂, hu_eq, h5_eq⟩ := h5
    have hu₁ : WordOver alph u₁ := (wordOver_append.mp (hu_eq ▸ hu)).1
    have hstep : step (composeAlg alph A B) s =
        .cont (Sum.inr .runA :: compA u₁ ++ [Sum.inr .toB] ++ compA u₂) := by
      unfold composeAlg
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
      rw [step_append_of_none (compGroup1_none hs1 hs2)]
      rw [step_append_of_none (compGroup2_none hs3 hs4)]
      rw [step_append_of_none (compGroup3_none hs5)]
      rw [step_append_of_none (compGroup4_none hs6 hs7)]
      have hg5 : stepApply? (compGroup5 A) s =
          some (.cont (Sum.inr .runA :: compA u₁ ++ [Sum.inr .toB] ++ compA u₂)) := by
        unfold compGroup5
        rw [stepApply?_append]
        dsimp only [s, compA]
        rw [h5_eq]
      exact step_append_of_some hg5
    have h34 := composeAlg_phase3_to_phase4 alph A B u₁ u₂ hu₁
    rw [← hu_eq] at h34
    have h45 := composeAlg_phase4_to_phase5 alph A B hu
    exact ⟨_, by omega, ((StepMulti.single hstep).trans h34).trans h45⟩

private lemma composeAlg_phaseB_step_cont {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) {u u' : List α}
    (hs : step B u = .cont u') :
    step (composeAlg alph A B) (Sum.inr .runB :: compB u) = .cont (Sum.inr .runB :: compB u') := by
  have happ : stepApply? B u = some (.cont u') := by
    unfold step at hs
    cases h : stepApply? B u with
    | none => simp [h] at hs
    | some res => rw [h] at hs; cases hs; rfl
  let s := Sum.inr .runB :: compB u
  have hs1 : Sum.inr .toOut ∉ s := by simp [s, not_mem_compB_of_ne]
  have hs2 : Sum.inr .convOut ∉ s := by simp [s, not_mem_compB_of_ne]
  have hs3 : Sum.inr .toB ∉ s := by simp [s, not_mem_compB_of_ne]
  have hs4 : Sum.inr .convB ∉ s := by simp [s, not_mem_compB_of_ne]
  have hs5 : Sum.inr .convA ∉ s := by simp [s, not_mem_compB_of_ne]
  unfold composeAlg
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
  rw [step_append_of_none (compGroup1_none hs1 hs2)]
  rw [step_append_of_none (compGroup2_none hs3 hs4)]
  rw [step_append_of_none (compGroup3_none hs5)]
  have h4 := stepApply?_encAlg (enc := fun a => (Sum.inr (CompAux.bLetter a) : α ⊕ CompAux α))
    (fun _ _ h => by cases h; rfl) (runM := Sum.inr CompAux.runB) (haltM := Sum.inr CompAux.toOut)
    (fun _ => by simp) B u
  rw [happ] at h4
  dsimp only at h4
  have hg4 : stepApply? (compGroup4 B) s = some (.cont (Sum.inr .runB :: compB u')) := by
    unfold compGroup4
    rw [stepApply?_append]
    dsimp only [s, compB]
    rw [h4]
  exact step_append_of_some hg4

private lemma composeAlg_phaseB_stop_halts {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) (hB : AlgOver alph B) {u v : List α}
    (hu : WordOver alph u) (hs : step B u = .stop v) :
    ∃ k, EvaluatesTo (composeAlg alph A B) (Sum.inr .runB :: compB u) k (v.map Sum.inl) := by
  have hv : WordOver alph v := wordOver_of_step_stop hB hu hs
  let s := Sum.inr .runB :: compB u
  have hs1 : Sum.inr .toOut ∉ s := by simp [s, not_mem_compB_of_ne]
  have hs2 : Sum.inr .convOut ∉ s := by simp [s, not_mem_compB_of_ne]
  have hs3 : Sum.inr .toB ∉ s := by simp [s, not_mem_compB_of_ne]
  have hs4 : Sum.inr .convB ∉ s := by simp [s, not_mem_compB_of_ne]
  have hs5 : Sum.inr .convA ∉ s := by simp [s, not_mem_compB_of_ne]
  have h4 := stepApply?_encAlg (enc := fun a => (Sum.inr (CompAux.bLetter a) : α ⊕ CompAux α))
    (fun _ _ h => by cases h; rfl) (runM := Sum.inr CompAux.runB) (haltM := Sum.inr CompAux.toOut)
    (fun _ => by simp) B u
  unfold step at hs
  cases happ : stepApply? B u with
  | none =>
    simp only [happ, Option.getD_none, StepResult.stop.injEq] at hs
    subst hs
    rw [happ] at h4
    dsimp only at h4
    have hstep : step (composeAlg alph A B) s = .cont (Sum.inr .convOut :: compB u) := by
      unfold composeAlg
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
      rw [step_append_of_none (compGroup1_none hs1 hs2)]
      rw [step_append_of_none (compGroup2_none hs3 hs4)]
      rw [step_append_of_none (compGroup3_none hs5)]
      have hg4 : stepApply? (compGroup4 B) s = some (.cont (Sum.inr .convOut :: compB u)) := by
        unfold compGroup4
        rw [stepApply?_append]
        dsimp only [s, compB]
        rw [h4]
        simp only [stepApply?, applyRuleFirst, Rule.ordinary]
        have hrep := replaceFirst_singleton_unique (m := (Sum.inr CompAux.runB : α ⊕ CompAux α))
          (q := [Sum.inr .convOut]) (u := []) (v := compB u)
          (by simp) (not_mem_compB_of_ne (fun _ => by simp) u)
        simp only [List.nil_append, List.cons_append, compB] at hrep
        rw [hrep]
        rfl
      exact step_append_of_some hg4
    exact ⟨_, .cont hstep (composeAlg_phase7_halts alph A B hu)⟩
  | some res =>
    rw [happ] at hs
    cases hs
    rw [happ] at h4
    obtain ⟨v₁, v₂, hv_eq, h4_eq⟩ := h4
    have hv₁ : WordOver alph v₁ := (wordOver_append.mp (hv_eq ▸ hv)).1
    have hstep : step (composeAlg alph A B) s =
        .cont (Sum.inr .runB :: compB v₁ ++ [Sum.inr .toOut] ++ compB v₂) := by
      unfold composeAlg
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
      rw [step_append_of_none (compGroup1_none hs1 hs2)]
      rw [step_append_of_none (compGroup2_none hs3 hs4)]
      rw [step_append_of_none (compGroup3_none hs5)]
      have hg4 : stepApply? (compGroup4 B) s =
          some (.cont (Sum.inr .runB :: compB v₁ ++ [Sum.inr .toOut] ++ compB v₂)) := by
        unfold compGroup4
        rw [stepApply?_append]
        dsimp only [s, compB]
        rw [h4_eq]
      exact step_append_of_some hg4
    have h67 := composeAlg_phase6_to_phase7 alph A B v₁ v₂ hv₁
    rw [← hv_eq] at h67
    have h7 := composeAlg_phase7_halts alph A B hv
    exact ⟨_, evaluatesTo_of_stepMulti ((StepMulti.single hstep).trans h67) h7⟩

private lemma composeAlg_simA_forward {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) (hA : AlgOver alph A)
    {w u : List α} {n : ℕ} (hw : WordOver alph w) (he : EvaluatesTo A w n u) :
    ∃ k, StepMulti (composeAlg alph A B) (Sum.inr .runA :: compA w) k
      (Sum.inr .runB :: compB u) := by
  induction he with
  | stop hstop =>
    obtain ⟨k, _, hm⟩ := composeAlg_phaseA_stop_to_phaseB alph A B hA hw hstop
    exact ⟨k, hm⟩
  | cont hcont _ ih =>
    have hw' := wordOver_of_step_cont hA hw hcont
    obtain ⟨k, hm⟩ := ih hw'
    exact ⟨k + 1, .cons (composeAlg_phaseA_step_cont alph A B hcont) hm⟩

private lemma composeAlg_simB_forward {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) (hB : AlgOver alph B)
    {u v : List α} {n : ℕ} (hu : WordOver alph u) (he : EvaluatesTo B u n v) :
    Computes (composeAlg alph A B) (Sum.inr .runB :: compB u) (v.map Sum.inl) := by
  induction he with
  | stop hstop =>
    exact composeAlg_phaseB_stop_halts alph A B hB hu hstop
  | cont hcont _ ih =>
    have hu' := wordOver_of_step_cont hB hu hcont
    obtain ⟨k, hk⟩ := ih hu'
    exact ⟨k + 1, .cont (composeAlg_phaseB_step_cont alph A B hcont) hk⟩

private lemma composeAlg_simB_backward {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) (hB : AlgOver alph B)
    (m : ℕ) :
    ∀ {u : List α} {out : List (α ⊕ CompAux α)}, WordOver alph u →
      EvaluatesTo (composeAlg alph A B) (Sum.inr .runB :: compB u) m out →
      ∃ v, out = v.map Sum.inl ∧ Computes B u v := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u out hu he
    cases hs : step B u with
    | stop v =>
      obtain ⟨k, hk⟩ := composeAlg_phaseB_stop_halts alph A B hB hu hs
      have hout : out = v.map Sum.inl := (evaluatesTo_deterministic he hk).2
      exact ⟨v, hout, ⟨1, .stop hs⟩⟩
    | cont u' =>
      have hstep := composeAlg_phaseB_step_cont alph A B hs
      cases he with
      | stop hstop =>
        rw [hstep] at hstop
        cases hstop
      | cont hcont hrest =>
        rw [hstep] at hcont
        cases hcont
        have hu' := wordOver_of_step_cont hB hu hs
        obtain ⟨v, hout, n, hn⟩ := ih _ (Nat.lt_succ_self _) hu' hrest
        exact ⟨v, hout, ⟨n + 1, .cont hs hn⟩⟩

private lemma composeAlg_simA_backward {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α) (hA : AlgOver alph A) (hB : AlgOver alph B)
    (m : ℕ) :
    ∀ {w : List α} {out : List (α ⊕ CompAux α)}, WordOver alph w →
      EvaluatesTo (composeAlg alph A B) (Sum.inr .runA :: compA w) m out →
      ∃ u v, out = v.map Sum.inl ∧ Computes A w u ∧ Computes B u v := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro w out hw he
    cases hs : step A w with
    | stop u =>
      have hu := wordOver_of_step_stop hA hw hs
      obtain ⟨k, _, hm⟩ := composeAlg_phaseA_stop_to_phaseB alph A B hA hw hs
      obtain ⟨_, heB⟩ := evaluatesTo_of_stepMulti_inv hm he
      obtain ⟨v, hout, hcB⟩ := composeAlg_simB_backward alph A B hB _ hu heB
      exact ⟨u, v, hout, ⟨1, .stop hs⟩, hcB⟩
    | cont w' =>
      have hstep := composeAlg_phaseA_step_cont alph A B hs
      cases he with
      | stop hstop =>
        rw [hstep] at hstop
        cases hstop
      | cont hcont hrest =>
        rw [hstep] at hcont
        cases hcont
        have hw' := wordOver_of_step_cont hA hw hs
        obtain ⟨u, v, hout, ⟨n, hn⟩, hcB⟩ := ih _ (Nat.lt_succ_self _) hw' hrest
        exact ⟨u, v, hout, ⟨n + 1, .cont hs hn⟩, hcB⟩

/-- **Markov's Composition Theorem (1951, § 3), forward direction:**
if `A` computes `w ↦ u` and `B` computes `u ↦ v` over the finite alphabet `alph`, then
`composeAlg alph A B` computes `w ↦ v` (on `Sum.inl`-embedded words). -/
theorem composeAlg_correct {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α)
    (hA_alg : AlgOver alph A) (hB_alg : AlgOver alph B)
    {w u v : List α} (hw : WordOver alph w)
    (hA : Computes A w u) (hB : Computes B u v) :
    Computes (composeAlg alph A B) (w.map Sum.inl) (v.map Sum.inl) := by
  have hu : WordOver alph u := wordOver_of_computes hA_alg hw hA
  obtain ⟨nA, heA⟩ := hA
  obtain ⟨nB, heB⟩ := hB
  have h02 := composeAlg_phase0_to_phase2 alph A B hw
  obtain ⟨kA, hkA⟩ := composeAlg_simA_forward alph A B hA_alg hw heA
  have hB_comp := composeAlg_simB_forward alph A B hB_alg hu heB
  exact (computes_iff_of_stepMulti (h02.trans hkA)).mpr hB_comp

/-- **Markov's Composition Theorem (1951, § 3), full strong equivalence `C(w) ≃ B(A(w))`:**
for every word `w` over `alph`, `composeAlg alph A B` halts on `w.map Sum.inl` with output `out` if
and only if `A` halts on `w` with some `u`, `B` halts on `u` with some `v`, and
`out = v.map Sum.inl`. In particular, non-termination is preserved in both directions. -/
theorem composeAlg_iff {α : Type*} [DecidableEq α]
    (alph : List α) (A B : NormalAlgorithm α)
    (hA_alg : AlgOver alph A) (hB_alg : AlgOver alph B)
    {w : List α} (hw : WordOver alph w) (out : List (α ⊕ CompAux α)) :
    Computes (composeAlg alph A B) (w.map Sum.inl) out ↔
      ∃ u v, out = v.map Sum.inl ∧ Computes A w u ∧ Computes B u v := by
  constructor
  · intro hc
    have h02 := composeAlg_phase0_to_phase2 alph A B hw
    obtain ⟨m, he⟩ := (computes_iff_of_stepMulti h02).mp hc
    exact composeAlg_simA_backward alph A B hA_alg hB_alg m hw he
  · rintro ⟨u, v, rfl, hA, hB⟩
    exact composeAlg_correct alph A B hA_alg hB_alg hw hA hB

/-- Corollary of Markov's Composition Theorem when `alph` enumerates the entire alphabet `α`. -/
theorem composeAlg_iff_of_complete {α : Type*} [DecidableEq α]
    (alph : List α) (halph : ∀ a : α, a ∈ alph)
    (A B : NormalAlgorithm α) (w : List α) (out : List (α ⊕ CompAux α)) :
    Computes (composeAlg alph A B) (w.map Sum.inl) out ↔
      ∃ u v, out = v.map Sum.inl ∧ Computes A w u ∧ Computes B u v :=
  composeAlg_iff alph A B
    (fun _ _ => ⟨fun a _ => halph a, fun a _ => halph a⟩)
    (fun _ _ => ⟨fun a _ => halph a, fun a _ => halph a⟩)
    (fun a _ => halph a) out

/-! ### 4. Canonical Examples of Markov Normal Algorithms -/

/-- The identity normal algorithm (empty scheme): halts immediately leaving any word unchanged. -/
def idAlg {α : Type*} : NormalAlgorithm α := []

theorem idAlg_evaluatesTo {α : Type*} [DecidableEq α] (w : List α) :
    EvaluatesTo (idAlg (α := α)) w 1 w :=
  .stop rfl

theorem idAlg_computes {α : Type*} [DecidableEq α] (w : List α) :
    Computes (idAlg (α := α)) w w :=
  ⟨1, idAlg_evaluatesTo w⟩

/-- The constant normal algorithm over alphabet `alph` with constant output `c`:
erases every letter of `alph` one by one via ordinary rules `[a] → []`, and once the word is empty
produces `c` via the concluding rule `[] →· c`. -/
def constAlg {α : Type*} (alph : List α) (c : List α) : NormalAlgorithm α :=
  (alph.map fun a => Rule.ordinary [a] []) ++ [Rule.final [] c]

private lemma mem_split_constructive {α : Type*} {a : α} :
    ∀ {w : List α}, a ∈ w → ∃ u v, w = u ++ a :: v
  | [], h => nomatch h
  | x :: xs, h => by
    cases h with
    | head => exact ⟨[], xs, rfl⟩
    | tail _ h' =>
      obtain ⟨u, v, rfl⟩ := mem_split_constructive h'
      exact ⟨x :: u, v, rfl⟩

private lemma constAlg_erase_step {α : Type*} [DecidableEq α]
    {alph : List α} {w : List α} (hw : WordOver alph w) (hne : w ≠ []) :
    ∃ w', stepApply? (alph.map fun a => Rule.ordinary [a] []) w = some (.cont w') ∧
      w'.length + 1 = w.length ∧ WordOver alph w' := by
  induction alph with
  | nil =>
    cases w with
    | nil => exact absurd rfl hne
    | cons a _ => exact absurd (hw a (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons a alph' ih =>
    simp only [List.map_cons, stepApply?, applyRuleFirst, Rule.ordinary]
    cases hr : replaceFirst [a] [] w with
    | some w' =>
      obtain ⟨u, v, hw_eq, hw'_eq, _⟩ := replaceFirst_eq_some_iff.mp hr
      refine ⟨w', rfl, ?_, ?_⟩
      · have h1 := congrArg List.length hw_eq
        have h2 := congrArg List.length hw'_eq
        simp at h1 h2
        omega
      · subst hw_eq hw'_eq
        intro x hx
        rcases List.mem_append.mp (by simpa using hx) with hxu | hxv
        · exact hw x (List.mem_append_left v (List.mem_append_left [a] hxu))
        · exact hw x (List.mem_append_right (u ++ [a]) hxv)
    | none =>
      have hna : a ∉ w := by
        intro ha
        obtain ⟨u, v, rfl⟩ := mem_split_constructive ha
        exact (replaceFirst_eq_none_iff.mp hr) u v (by simp)
      have hw' : WordOver alph' w := by
        intro x hx
        rcases List.mem_cons.mp (hw x hx) with rfl | h
        · exact absurd hx hna
        · exact h
      obtain ⟨w', hstep, hlen, hwo⟩ := ih hw'
      exact ⟨w', hstep, hlen, fun x hx => List.mem_cons_of_mem a (hwo x hx)⟩

theorem constAlg_evaluatesTo {α : Type*} [DecidableEq α]
    (alph : List α) (c : List α) {w : List α} (hw : WordOver alph w) :
    EvaluatesTo (constAlg alph c) w (w.length + 1) c := by
  generalize hk : w.length = k
  induction k generalizing w with
  | zero =>
    have hnil : w = [] := List.eq_nil_of_length_eq_zero hk
    subst hnil
    refine .stop ?_
    unfold constAlg
    rw [step_append_of_none]
    · simp [step_cons, applyRuleFirst, Rule.final, replaceFirst_nil_lhs]
    · intro r hr
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
      simp [applyRuleFirst, Rule.ordinary, replaceFirst, stripPrefix?]
  | succ k ih =>
    have hne : w ≠ [] := by intro h; subst h; simp at hk
    obtain ⟨w', hstep, hlen, hw'⟩ := constAlg_erase_step hw hne
    have hs : step (constAlg alph c) w = .cont w' := step_append_of_some hstep
    have hlen' : w'.length = k := by omega
    exact .cont hs (ih hw' hlen')

theorem constAlg_computes {α : Type*} [DecidableEq α]
    (alph : List α) (c : List α) {w : List α} (hw : WordOver alph w) :
    Computes (constAlg alph c) w c :=
  ⟨w.length + 1, constAlg_evaluatesTo alph c hw⟩

/-! #### Unary addition -/

/-- Alphabet for unary addition: tally stroke `|` (`stroke`) and separator `+` (`plus`). -/
inductive UnarySym : Type where
  | stroke
  | plus
  deriving DecidableEq, Repr

/-- Unary addition algorithm: deletes the `+` separator separating two unary numerals `|^m + |^n`,
yielding `|^(m + n)`. -/
def unaryAddAlg : NormalAlgorithm UnarySym :=
  [Rule.ordinary [.plus] []]

theorem unaryAddAlg_evaluatesTo (m n : ℕ) :
    EvaluatesTo unaryAddAlg
      (List.replicate m .stroke ++ [.plus] ++ List.replicate n .stroke)
      2
      (List.replicate (m + n) .stroke) := by
  have hnotm : UnarySym.plus ∉ List.replicate m .stroke := by simp
  have hnotn : UnarySym.plus ∉ List.replicate n .stroke := by simp
  have h1 : step unaryAddAlg (List.replicate m .stroke ++ [.plus] ++ List.replicate n .stroke) =
      .cont (List.replicate (m + n) .stroke) := by
    simp only [unaryAddAlg, step_cons, applyRuleFirst, Rule.ordinary]
    rw [replaceFirst_singleton_unique hnotm hnotn]
    simp
  have h2 : step unaryAddAlg (List.replicate (m + n) .stroke) =
      .stop (List.replicate (m + n) .stroke) := by
    simp only [unaryAddAlg, step_cons, step_nil]
    have hnone : applyRuleFirst (Rule.ordinary [UnarySym.plus] [])
        (List.replicate (m + n) UnarySym.stroke) = none :=
      applyRuleFirst_none_of_mem_not_mem (m := UnarySym.plus) (by simp [Rule.ordinary]) (by simp)
    rw [hnone]
  exact .cont h1 (.stop h2)

theorem unaryAddAlg_computes (m n : ℕ) :
    Computes unaryAddAlg
      (List.replicate m .stroke ++ [.plus] ++ List.replicate n .stroke)
      (List.replicate (m + n) .stroke) :=
  ⟨2, unaryAddAlg_evaluatesTo m n⟩

/-! #### Unary doubling and composed quadrupling -/

/-- Alphabet for unary doubling: tally stroke `|` (`stroke`) and right-sweeping cursor (`cur`). -/
inductive DoubleSym : Type where
  | stroke
  | cur
  deriving DecidableEq, Repr

/-- Markov normal algorithm doubling a unary numeral `|^n ↦ |^(2n)` in `n + 2` steps:
1. `[cur, stroke] → [stroke, stroke, cur]` (sweep cursor right, doubling each stroke);
2. `[cur] →· []` (when cursor reaches the right end, erase it and halt);
3. `[] → [cur]` (spawn cursor at the left end to begin). -/
def unaryDoubleAlg : NormalAlgorithm DoubleSym :=
  [ Rule.ordinary [.cur, .stroke] [.stroke, .stroke, .cur]
  , Rule.final [.cur] []
  , Rule.ordinary [] [.cur] ]

private lemma unaryDoubleAlg_loop :
    ∀ (k n : ℕ),
      EvaluatesTo unaryDoubleAlg
        (List.replicate k .stroke ++ [.cur] ++ List.replicate n .stroke)
        (n + 1)
        (List.replicate (k + 2 * n) .stroke) := by
  intro k n
  induction n generalizing k with
  | zero =>
    refine .stop ?_
    simp only [unaryDoubleAlg, step_cons, List.replicate_zero, List.append_nil,
      applyRuleFirst, Rule.ordinary, Rule.final]
    have hnotk : DoubleSym.cur ∉ List.replicate k .stroke := by simp
    rw [replaceFirst_pair_left_end hnotk]
    have hrep := replaceFirst_singleton_unique (m := DoubleSym.cur) (q := [])
      (u := List.replicate k .stroke) (v := []) hnotk (by simp)
    simp only [List.append_nil] at hrep
    rw [hrep]
    simp
  | succ n ih =>
    have hnotk : DoubleSym.cur ∉ List.replicate k .stroke := by simp
    have hnotn : DoubleSym.cur ∉ List.replicate n .stroke := by simp
    have hstep : step unaryDoubleAlg
        (List.replicate k .stroke ++ [.cur] ++ List.replicate (n + 1) .stroke) =
        .cont (List.replicate (k + 2) .stroke ++ [.cur] ++ List.replicate n .stroke) := by
      simp only [unaryDoubleAlg, step_cons, applyRuleFirst, Rule.ordinary]
      have hsrc : List.replicate k DoubleSym.stroke ++ [DoubleSym.cur] ++
            List.replicate (n + 1) DoubleSym.stroke =
          List.replicate k DoubleSym.stroke ++ [DoubleSym.cur, DoubleSym.stroke] ++
            List.replicate n DoubleSym.stroke := by
        simp [List.replicate_succ, List.append_assoc]
      rw [hsrc, replaceFirst_pair_left_eq (by simp) hnotk hnotn]
      rw [show List.replicate (k + 2) DoubleSym.stroke =
          List.replicate k DoubleSym.stroke ++ [DoubleSym.stroke, DoubleSym.stroke] from by
        rw [List.replicate_add]; rfl]
      simp [List.append_assoc]
    have hrest := ih (k + 2)
    have harith : k + 2 + 2 * n = k + 2 * (n + 1) := by omega
    rw [harith] at hrest
    exact .cont hstep hrest

theorem unaryDoubleAlg_evaluatesTo (n : ℕ) :
    EvaluatesTo unaryDoubleAlg (List.replicate n .stroke) (n + 2)
      (List.replicate (2 * n) .stroke) := by
  have hnotn : DoubleSym.cur ∉ List.replicate n .stroke := by simp
  have h0 : step unaryDoubleAlg (List.replicate n .stroke) =
      .cont ([.cur] ++ List.replicate n .stroke) := by
    simp only [unaryDoubleAlg, step_cons]
    have h1 : applyRuleFirst (Rule.ordinary [DoubleSym.cur, DoubleSym.stroke]
          [DoubleSym.stroke, DoubleSym.stroke, DoubleSym.cur])
        (List.replicate n DoubleSym.stroke) = none :=
      applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnotn
    have h2 : applyRuleFirst (Rule.final [DoubleSym.cur] [])
        (List.replicate n DoubleSym.stroke) = none :=
      applyRuleFirst_none_of_mem_not_mem (by simp [Rule.final]) hnotn
    rw [h1, h2]
    simp [applyRuleFirst, Rule.ordinary, replaceFirst_nil_lhs]
  have hloop := unaryDoubleAlg_loop 0 n
  simp only [List.replicate_zero, List.nil_append, Nat.zero_add] at hloop
  exact .cont h0 hloop

theorem unaryDoubleAlg_computes (n : ℕ) :
    Computes unaryDoubleAlg (List.replicate n .stroke) (List.replicate (2 * n) .stroke) :=
  ⟨n + 2, unaryDoubleAlg_evaluatesTo n⟩

/-- Unary quadrupling obtained directly by applying Markov's composition construction to
`unaryDoubleAlg` with itself. -/
def unaryQuadAlg : NormalAlgorithm (DoubleSym ⊕ CompAux DoubleSym) :=
  composeAlg [.stroke, .cur] unaryDoubleAlg unaryDoubleAlg

theorem unaryQuadAlg_computes (n : ℕ) :
    Computes unaryQuadAlg
      ((List.replicate n .stroke).map Sum.inl)
      ((List.replicate (4 * n) .stroke).map Sum.inl) := by
  have hcomp := (composeAlg_iff_of_complete [.stroke, .cur]
    (fun a => by cases a <;> simp)
    unaryDoubleAlg unaryDoubleAlg
    (List.replicate n .stroke)
    ((List.replicate (4 * n) .stroke).map Sum.inl)).mpr
  refine hcomp ⟨List.replicate (2 * n) .stroke, List.replicate (4 * n) .stroke, rfl,
    unaryDoubleAlg_computes n, ?_⟩
  have h4 : 2 * (2 * n) = 4 * n := by omega
  rw [← h4]
  exact unaryDoubleAlg_computes (2 * n)

/-! ### 5. Generic Framing, Sweeping, and Dispatch Helpers -/

private lemma StepMulti.trans_eq {α : Type*} [DecidableEq α] {A : NormalAlgorithm α}
    {w₁ w₂ w₂' w₃ : List α} {k₁ k₂ : ℕ}
    (h₁ : StepMulti A w₁ k₁ w₂) (heq : w₂ = w₂') (h₂ : StepMulti A w₂' k₂ w₃) :
    StepMulti A w₁ (k₁ + k₂) w₃ := by
  subst heq; exact h₁.trans h₂

private lemma replaceFirst_append_left_of_not_mem {α : Type*} [DecidableEq α]
    {p q pref rest : List α} (hp : p ≠ []) (hpref : ∀ x ∈ p, x ∉ pref) :
    replaceFirst p q (pref ++ rest) = (replaceFirst p q rest).map (pref ++ ·) := by
  induction pref with
  | nil => simp
  | cons c pref' ih =>
    have hc : c ∉ p := fun hcp => hpref c hcp (List.mem_cons_self ..)
    have hpref' : ∀ x ∈ p, x ∉ pref' := fun x hxp hxm => hpref x hxp (List.mem_cons_of_mem c hxm)
    rw [List.cons_append, replaceFirst_cons_of_not_mem hp hc, ih hpref', Option.map_map]
    rfl

private lemma replaceFirst_append_right_of_not_mem {α : Type*} [DecidableEq α]
    {p q mid suff : List α} (hp : p ≠ []) (hsuff : ∀ x ∈ p, x ∉ suff) :
    replaceFirst p q (mid ++ suff) = (replaceFirst p q mid).map (· ++ suff) := by
  cases h : replaceFirst p q mid with
  | some mid' =>
    obtain ⟨u, v, hmid, hmid', hmin⟩ := replaceFirst_eq_some_iff.mp h
    simp only [Option.map_some]
    rw [replaceFirst_eq_some_iff]
    refine ⟨u, v ++ suff, by simp [hmid, List.append_assoc], by simp [hmid', List.append_assoc], ?_⟩
    intro u' v' huv
    have hle : u'.length + p.length ≤ mid.length := by
      by_contra hgt
      have hgt' : mid.length < u'.length + p.length := Nat.lt_of_not_ge hgt
      obtain ⟨p₀, last, rfl⟩ : ∃ p₀ last, p = p₀ ++ [last] := by
        cases hrev : p.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hp
        | cons last r =>
          exact ⟨r.reverse, last, by rw [← List.reverse_cons, ← hrev, List.reverse_reverse]⟩
      have hidx : u'.length + p₀.length ≥ mid.length := by
        simp only [List.length_append, List.length_singleton] at hgt'
        omega
      have hdrop := congrArg (List.drop mid.length) huv
      rw [List.drop_left] at hdrop
      have hmem : last ∈ (u' ++ (p₀ ++ [last]) ++ v').drop mid.length := by
        have hlen1 : (u' ++ p₀).length = u'.length + p₀.length := List.length_append
        have hrew : u' ++ (p₀ ++ [last]) ++ v' = (u' ++ p₀) ++ (last :: v') := by
          simp [List.append_assoc]
        rw [hrew, List.drop_append_of_le_length (by omega)]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      rw [← hdrop] at hmem
      exact hsuff last (by simp) hmem
    have htake := congrArg (List.take mid.length) huv
    rw [List.take_left] at htake
    have hmid_eq : mid = u' ++ p ++ (v'.take (mid.length - (u'.length + p.length))) := by
      have hrew : u' ++ p ++ v' = (u' ++ p) ++ v' := rfl
      rw [hrew, List.take_append, List.take_of_length_le (by simpa [List.length_append] using hle)]
        at htake
      simpa [List.length_append, List.append_assoc] using htake
    exact hmin u' _ hmid_eq
  | none =>
    simp only [Option.map_none]
    rw [replaceFirst_eq_none_iff]
    intro u' v' huv
    have hle : u'.length + p.length ≤ mid.length := by
      by_contra hgt
      have hgt' : mid.length < u'.length + p.length := Nat.lt_of_not_ge hgt
      obtain ⟨p₀, last, rfl⟩ : ∃ p₀ last, p = p₀ ++ [last] := by
        cases hrev : p.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hp
        | cons last r =>
          exact ⟨r.reverse, last, by rw [← List.reverse_cons, ← hrev, List.reverse_reverse]⟩
      have hidx : u'.length + p₀.length ≥ mid.length := by
        simp only [List.length_append, List.length_singleton] at hgt'
        omega
      have hdrop := congrArg (List.drop mid.length) huv
      rw [List.drop_left] at hdrop
      have hmem : last ∈ (u' ++ (p₀ ++ [last]) ++ v').drop mid.length := by
        have hrew : u' ++ (p₀ ++ [last]) ++ v' = (u' ++ p₀) ++ (last :: v') := by
          simp [List.append_assoc]
        rw [hrew, List.drop_append_of_le_length (by simp [List.length_append]; omega)]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      rw [← hdrop] at hmem
      exact hsuff last (by simp) hmem
    have htake := congrArg (List.take mid.length) huv
    rw [List.take_left] at htake
    have hmid_eq : mid = u' ++ p ++ (v'.take (mid.length - (u'.length + p.length))) := by
      have hrew : u' ++ p ++ v' = (u' ++ p) ++ v' := rfl
      rw [hrew, List.take_append, List.take_of_length_le (by simpa [List.length_append] using hle)]
        at htake
      simpa [List.length_append, List.append_assoc] using htake
    exact (replaceFirst_eq_none_iff.mp h) u' _ hmid_eq

private lemma stepApply?_frame {α : Type*} [DecidableEq α]
    {L : NormalAlgorithm α} {pref mid suff : List α}
    (hL : ∀ r ∈ L, r.lhs ≠ [] ∧ (∀ x ∈ r.lhs, x ∉ pref) ∧ (∀ x ∈ r.lhs, x ∉ suff)) :
    stepApply? L (pref ++ mid ++ suff) =
      (stepApply? L mid).map (StepResult.map fun m' => pref ++ m' ++ suff) := by
  induction L with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hne, hpref, hsuff⟩ := hL r (List.mem_cons_self ..)
    have hrs := ih (fun r' hr' => hL r' (List.mem_cons_of_mem r hr'))
    simp only [stepApply?]
    have happ : applyRuleFirst r (pref ++ mid ++ suff) =
        (applyRuleFirst r mid).map (fun m' => pref ++ m' ++ suff) := by
      unfold applyRuleFirst
      rw [List.append_assoc, replaceFirst_append_left_of_not_mem hne hpref,
          replaceFirst_append_right_of_not_mem hne hsuff, Option.map_map]
      simp [Function.comp_def, List.append_assoc]
    rw [happ]
    cases applyRuleFirst r mid with
    | none => exact hrs
    | some m' =>
      cases r.isFinal <;> rfl

private lemma stepApply?_encAlg_frame {α β : Type*} [DecidableEq α] [DecidableEq β]
    {enc : α → β} (henc : Function.Injective enc)
    {runM haltM : β} (hrun : ∀ a, runM ≠ enc a)
    {pref suff : List β}
    (hp1 : runM ∉ pref) (hp2 : ∀ a, enc a ∉ pref)
    (hs1 : runM ∉ suff) (hs2 : ∀ a, enc a ∉ suff)
    (A : NormalAlgorithm α) (w : List α) :
    match stepApply? A w with
    | none =>
      stepApply? (A.map (encRule enc runM haltM)) (pref ++ (runM :: w.map enc) ++ suff) = none
    | some (.cont w') =>
      stepApply? (A.map (encRule enc runM haltM)) (pref ++ (runM :: w.map enc) ++ suff) =
        some (.cont (pref ++ (runM :: w'.map enc) ++ suff))
    | some (.stop u) =>
      ∃ u₁ u₂, u = u₁ ++ u₂ ∧
        stepApply? (A.map (encRule enc runM haltM)) (pref ++ (runM :: w.map enc) ++ suff) =
          some (.cont (pref ++ (runM :: u₁.map enc ++ [haltM] ++ u₂.map enc) ++ suff)) := by
  have hframe := stepApply?_frame (L := A.map (encRule enc runM haltM))
    (pref := pref) (mid := runM :: w.map enc) (suff := suff) (by
      intro r hr
      obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hr
      unfold encRule
      cases hl : r₀.lhs with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte]
        cases r₀.isFinal <;> exact ⟨by simp [Rule.ordinary],
          fun x hx => by simp [Rule.ordinary] at hx; subst hx; exact hp1,
          fun x hx => by simp [Rule.ordinary] at hx; subst hx; exact hs1⟩
      | cons a p =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        cases r₀.isFinal <;> refine ⟨by simp [Rule.ordinary], ?_, ?_⟩
        · intro x hx
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp (show x ∈ (a :: p).map enc from hx)
          exact hp2 y
        · intro x hx
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp (show x ∈ (a :: p).map enc from hx)
          exact hs2 y
        · intro x hx
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp (show x ∈ (a :: p).map enc from hx)
          exact hp2 y
        · intro x hx
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp (show x ∈ (a :: p).map enc from hx)
          exact hs2 y)
  have hbase := stepApply?_encAlg henc (haltM := haltM) hrun A w
  rw [hframe]
  cases hA : stepApply? A w with
  | none =>
    rw [hA] at hbase; dsimp only at hbase; rw [hbase]; rfl
  | some res =>
    rw [hA] at hbase
    cases res with
    | cont w' =>
      dsimp only at hbase; rw [hbase]; rfl
    | stop u =>
      obtain ⟨u₁, u₂, hu, heq⟩ := hbase
      exact ⟨u₁, u₂, hu, by rw [heq]; rfl⟩

private lemma stepApply?_flatMap_unique {γ β : Type*} [DecidableEq β]
    {L : List γ} {f : γ → NormalAlgorithm β} {c : γ} {w : List β} {res : StepResult β}
    (hc : c ∈ L)
    (hnone : ∀ c' ∈ L, c' ≠ c → ∀ r ∈ f c', applyRuleFirst r w = none)
    (hsome : stepApply? (f c) w = some res) :
    stepApply? (L.flatMap f) w = some res := by
  induction L with
  | nil => cases hc
  | cons x L' ih =>
    rw [List.flatMap_cons, stepApply?_append]
    by_cases hxc : x = c
    · subst hxc
      rw [hsome]
    · have hxn : stepApply? (f x) w = none :=
        stepApply?_eq_none_iff.mpr (hnone x (List.mem_cons_self ..) hxc)
      rw [hxn]
      have hc' : c ∈ L' := by
        rcases List.mem_cons.mp hc with rfl | h
        · exact absurd rfl hxc
        · exact h
      exact ih hc' (fun c' hc'L => hnone c' (List.mem_cons_of_mem x hc'L))

private lemma stepApply?_convLeft {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f g : α → β} (hf : Function.Injective f) {m : β} (hm : ∀ a, m ≠ f a)
    {alph : List α} {x : α} (hx : x ∈ alph) {u v : List β} (hu : m ∉ u) (hv : m ∉ v) :
    stepApply? (alph.map fun a => Rule.ordinary [f a, m] [m, g a]) (u ++ [f x, m] ++ v) =
      some (.cont (u ++ [m, g x] ++ v)) := by
  induction alph with
  | nil => cases hx
  | cons a alph' ih =>
    simp only [List.map_cons, stepApply?, applyRuleFirst, Rule.ordinary]
    by_cases hax : a = x
    · subst hax
      rw [replaceFirst_pair_right_eq (hm a) hu hv]
      rfl
    · have hfax : f a ≠ f x := fun h => hax (hf h)
      rw [replaceFirst_pair_right_ne hfax (hm x) hu hv]
      exact ih (by rcases List.mem_cons.mp hx with rfl | h' <;> [exact absurd rfl hax; exact h'])

private lemma stepApply?_eraseRight {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {m : β} (hm : ∀ a, m ≠ f a)
    {alph : List α} {x : α} (hx : x ∈ alph) {u v : List β} (hu : m ∉ u) (hv : m ∉ v) :
    stepApply? (alph.map fun a => Rule.ordinary [m, f a] [m]) (u ++ [m, f x] ++ v) =
      some (.cont (u ++ [m] ++ v)) := by
  induction alph with
  | nil => cases hx
  | cons a alph' ih =>
    simp only [List.map_cons, stepApply?, applyRuleFirst, Rule.ordinary]
    by_cases hax : a = x
    · subst hax
      rw [replaceFirst_pair_left_eq (hm a) hu hv]
      rfl
    · have hfax : f a ≠ f x := fun h => hax (hf h)
      rw [replaceFirst_pair_left_ne hfax (hm x) hu hv]
      exact ih (by rcases List.mem_cons.mp hx with rfl | h' <;> [exact absurd rfl hax; exact h'])

private lemma stepApply?_eraseLeft {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {m : β} (hm : ∀ a, m ≠ f a)
    {alph : List α} {x : α} (hx : x ∈ alph) {u v : List β} (hu : m ∉ u) (hv : m ∉ v) :
    stepApply? (alph.map fun a => Rule.ordinary [f a, m] [m]) (u ++ [f x, m] ++ v) =
      some (.cont (u ++ [m] ++ v)) := by
  induction alph with
  | nil => cases hx
  | cons a alph' ih =>
    simp only [List.map_cons, stepApply?, applyRuleFirst, Rule.ordinary]
    by_cases hax : a = x
    · subst hax
      rw [replaceFirst_pair_right_eq (hm a) hu hv]
      rfl
    · have hfax : f a ≠ f x := fun h => hax (hf h)
      rw [replaceFirst_pair_right_ne hfax (hm x) hu hv]
      exact ih (by rcases List.mem_cons.mp hx with rfl | h' <;> [exact absurd rfl hax; exact h'])

private lemma stepApply?_leftAct {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {m : β} (hm : ∀ a, m ≠ f a)
    (rhs : α → List β) {alph : List α} {x : α} (hx : x ∈ alph)
    {u v : List β} (hu : m ∉ u) (hv : m ∉ v) :
    stepApply? (alph.map fun a => Rule.ordinary [m, f a] (rhs a)) (u ++ [m, f x] ++ v) =
      some (.cont (u ++ rhs x ++ v)) := by
  induction alph with
  | nil => cases hx
  | cons a alph' ih =>
    simp only [List.map_cons, stepApply?, applyRuleFirst, Rule.ordinary]
    by_cases hax : a = x
    · subst hax
      rw [replaceFirst_pair_left_eq (hm a) hu hv]
      rfl
    · have hfax : f a ≠ f x := fun h => hax (hf h)
      rw [replaceFirst_pair_left_ne hfax (hm x) hu hv]
      exact ih (by rcases List.mem_cons.mp hx with rfl | h' <;> [exact absurd rfl hax; exact h'])

private lemma stepApply?_swapRight_list {β : Type*} [DecidableEq β]
    {pass : List β} {m x : β} (hmp : m ∉ pass) (hx : x ∈ pass)
    {u v : List β} (hu : m ∉ u) (hv : m ∉ v) :
    stepApply? (pass.map fun s => Rule.ordinary [m, s] [s, m]) (u ++ [m, x] ++ v) =
      some (.cont (u ++ [x, m] ++ v)) := by
  induction pass with
  | nil => cases hx
  | cons s pass' ih =>
    have hms : m ≠ s := fun h => hmp (h ▸ List.mem_cons_self ..)
    have hmp' : m ∉ pass' := fun h => hmp (List.mem_cons_of_mem s h)
    have hmx : m ≠ x := fun h => hmp (h ▸ hx)
    simp only [List.map_cons, stepApply?, applyRuleFirst, Rule.ordinary]
    by_cases hsx : s = x
    · subst hsx
      rw [replaceFirst_pair_left_eq hms hu hv]
      rfl
    · rw [replaceFirst_pair_left_ne hsx hmx hu hv]
      exact ih hmp' (by rcases List.mem_cons.mp hx with rfl | h' <;> [exact absurd rfl hsx; exact h'])

private lemma stepApply?_swapLeft_list {β : Type*} [DecidableEq β]
    {pass : List β} {m x : β} (hmp : m ∉ pass) (hx : x ∈ pass)
    {u v : List β} (hu : m ∉ u) (hv : m ∉ v) :
    stepApply? (pass.map fun s => Rule.ordinary [s, m] [m, s]) (u ++ [x, m] ++ v) =
      some (.cont (u ++ [m, x] ++ v)) := by
  induction pass with
  | nil => cases hx
  | cons s pass' ih =>
    have hms : m ≠ s := fun h => hmp (h ▸ List.mem_cons_self ..)
    have hmp' : m ∉ pass' := fun h => hmp (List.mem_cons_of_mem s h)
    have hmx : m ≠ x := fun h => hmp (h ▸ hx)
    simp only [List.map_cons, stepApply?, applyRuleFirst, Rule.ordinary]
    by_cases hsx : s = x
    · subst hsx
      rw [replaceFirst_pair_right_eq hms hu hv]
      rfl
    · rw [replaceFirst_pair_right_ne hsx hmx hu hv]
      exact ih hmp' (by rcases List.mem_cons.mp hx with rfl | h' <;> [exact absurd rfl hsx; exact h'])

private lemma stepApply?_eraseLeft_list {β : Type*} [DecidableEq β]
    {pass : List β} {m x : β} (hmp : m ∉ pass) (hx : x ∈ pass)
    {u v : List β} (hu : m ∉ u) (hv : m ∉ v) :
    stepApply? (pass.map fun s => Rule.ordinary [s, m] [m]) (u ++ [x, m] ++ v) =
      some (.cont (u ++ [m] ++ v)) := by
  induction pass with
  | nil => cases hx
  | cons s pass' ih =>
    have hms : m ≠ s := fun h => hmp (h ▸ List.mem_cons_self ..)
    have hmp' : m ∉ pass' := fun h => hmp (List.mem_cons_of_mem s h)
    have hmx : m ≠ x := fun h => hmp (h ▸ hx)
    simp only [List.map_cons, stepApply?, applyRuleFirst, Rule.ordinary]
    by_cases hsx : s = x
    · subst hsx
      rw [replaceFirst_pair_right_eq hms hu hv]
      rfl
    · rw [replaceFirst_pair_right_ne hsx hmx hu hv]
      exact ih hmp' (by rcases List.mem_cons.mp hx with rfl | h' <;> [exact absurd rfl hsx; exact h'])

private lemma replaceFirst_triple_unique {α : Type*} [DecidableEq α]
    {m y z : α} {q u v : List α} (hmy : m ≠ y) (hmz : m ≠ z) (hu : m ∉ u) (hv : m ∉ v) :
    replaceFirst [m, y, z] q (u ++ [m, y, z] ++ v) = some (u ++ q ++ v) := by
  rw [replaceFirst_eq_some_iff]
  refine ⟨u, v, rfl, rfl, ?_⟩
  intro u' v' h
  have h' : u ++ m :: (y :: z :: v) = u' ++ m :: (y :: z :: v') := by
    simpa [List.append_assoc] using h
  have hyzv : m ∉ y :: z :: v := by simp [hmy, hmz, hv]
  obtain ⟨rfl, _⟩ := eq_of_unique_mem_left hu hyzv h'
  exact Nat.le_refl _

private lemma replaceFirst_triple_ne_third {α : Type*} [DecidableEq α]
    {m y z z' : α} {q u v : List α} (hzz' : z ≠ z') (hmy : m ≠ y) (hmz' : m ≠ z')
    (hu : m ∉ u) (hv : m ∉ v) :
    replaceFirst [m, y, z] q (u ++ [m, y, z'] ++ v) = none := by
  rw [replaceFirst_eq_none_iff]
  intro u' v' h
  have h' : u ++ m :: (y :: z' :: v) = u' ++ m :: (y :: z :: v') := by
    simpa [List.append_assoc] using h
  have hyzv : m ∉ y :: z' :: v := by simp [hmy, hmz', hv]
  obtain ⟨_, heq⟩ := eq_of_unique_mem_left hu hyzv h'
  simp only [List.cons.injEq] at heq
  exact hzz' heq.2.1.symm

private lemma replaceFirst_triple_end2 {α : Type*} [DecidableEq α]
    {m y z : α} {q u : List α} (hmy : m ≠ y) (hu : m ∉ u) :
    replaceFirst [m, y, z] q (u ++ [m, y]) = none := by
  rw [replaceFirst_eq_none_iff]
  intro u' v' h
  have h' : u ++ m :: [y] = u' ++ m :: (y :: z :: v') := by
    simpa [List.append_assoc] using h
  obtain ⟨_, heq⟩ := eq_of_unique_mem_left hu (by simp [hmy]) h'
  simp only [List.cons.injEq] at heq
  cases heq.2

private lemma replaceFirst_triple_ne_second {α : Type*} [DecidableEq α]
    {m y y' z : α} {q u v : List α} (hyy' : y ≠ y') (hmy' : m ≠ y')
    (hu : m ∉ u) (hv : m ∉ v) :
    replaceFirst [m, y, z] q (u ++ [m, y'] ++ v) = none := by
  rw [replaceFirst_eq_none_iff]
  intro u' v' h
  have h' : u ++ m :: (y' :: v) = u' ++ m :: (y :: z :: v') := by
    simpa [List.append_assoc] using h
  obtain ⟨_, heq⟩ := eq_of_unique_mem_left hu (by simp [hmy', hv]) h'
  simp only [List.cons.injEq] at heq
  exact hyy' heq.1.symm

/-! ### 6. Markov's Branching / Conditional Combination Theorem (Markov 1954, Ch. III) -/

/-- Auxiliary symbols for Markov's branching normal algorithm `branchAlg alph C A B`:
* `saveLetter a`: preserved copy of the input word `w` while testing `C`;
* `cLetter a`, `aLetter a`, `bLetter a`: phase-separated copies for `C`, `A`, and `B`;
* `carry a`, `dup`: initial duplication machinery;
* `runC`, `haltC`, `checkC`, `eraseB`: simulation of `C` and empty/nonempty dispatch;
* `toA`, `toB`: left-sweeping converters from `saveLetter` to `aLetter`/`bLetter`;
* `runA`, `haltA`, `runB`, `haltB`, `convOut`: simulation of `A`/`B` and output conversion. -/
inductive BranchAux (α : Type*) : Type _ where
  | saveLetter (a : α)
  | cLetter (a : α)
  | aLetter (a : α)
  | bLetter (a : α)
  | carry (a : α)
  | dup
  | runC
  | haltC
  | checkC
  | eraseB
  | toA
  | toB
  | runA
  | haltA
  | runB
  | haltB
  | convOut
  deriving DecidableEq, Repr

/-- Encode a word into the saved input copy for `branchAlg`. -/
def brSave {α : Type*} (w : List α) : List (α ⊕ BranchAux α) :=
  w.map fun a => Sum.inr (.saveLetter a)

/-- Encode a word into the Phase-C copy for `branchAlg`. -/
def brC {α : Type*} (w : List α) : List (α ⊕ BranchAux α) :=
  w.map fun a => Sum.inr (.cLetter a)

/-- Encode a word into the Phase-A copy for `branchAlg`. -/
def brA {α : Type*} (w : List α) : List (α ⊕ BranchAux α) :=
  w.map fun a => Sum.inr (.aLetter a)

/-- Encode a word into the Phase-B copy for `branchAlg`. -/
def brB {α : Type*} (w : List α) : List (α ⊕ BranchAux α) :=
  w.map fun a => Sum.inr (.bLetter a)

def branchGroupOut {α : Type*} (alph : List α) : NormalAlgorithm (α ⊕ BranchAux α) :=
  [Rule.ordinary [Sum.inr .runA, Sum.inr .haltA] [Sum.inr .convOut]]
  ++ (alph.map fun a => Rule.ordinary [Sum.inr (.aLetter a), Sum.inr .haltA]
                                   [Sum.inr .haltA, Sum.inr (.aLetter a)])
  ++ [Rule.ordinary [Sum.inr .runB, Sum.inr .haltB] [Sum.inr .convOut]]
  ++ (alph.map fun a => Rule.ordinary [Sum.inr (.bLetter a), Sum.inr .haltB]
                                   [Sum.inr .haltB, Sum.inr (.bLetter a)])
  ++ (alph.map fun a => Rule.ordinary [Sum.inr .convOut, Sum.inr (.aLetter a)]
                                   [Sum.inl a, Sum.inr .convOut])
  ++ (alph.map fun a => Rule.ordinary [Sum.inr .convOut, Sum.inr (.bLetter a)]
                                   [Sum.inl a, Sum.inr .convOut])
  ++ [Rule.final [Sum.inr .convOut] []]

def branchGroupSwitch {α : Type*} (alph : List α) : NormalAlgorithm (α ⊕ BranchAux α) :=
  [Rule.ordinary [Sum.inr .runC, Sum.inr .haltC] [Sum.inr .checkC]]
  ++ (alph.map fun a => Rule.ordinary [Sum.inr (.cLetter a), Sum.inr .haltC]
                                   [Sum.inr .haltC, Sum.inr (.cLetter a)])
  ++ (alph.map fun a => Rule.ordinary [Sum.inr .checkC, Sum.inr (.cLetter a)] [Sum.inr .eraseB])
  ++ [Rule.ordinary [Sum.inr .checkC] [Sum.inr .toA]]
  ++ (alph.map fun a => Rule.ordinary [Sum.inr .eraseB, Sum.inr (.cLetter a)] [Sum.inr .eraseB])
  ++ [Rule.ordinary [Sum.inr .eraseB] [Sum.inr .toB]]
  ++ (alph.map fun a => Rule.ordinary [Sum.inr (.saveLetter a), Sum.inr .toA]
                                   [Sum.inr .toA, Sum.inr (.aLetter a)])
  ++ [Rule.ordinary [Sum.inr .toA] [Sum.inr .runA]]
  ++ (alph.map fun a => Rule.ordinary [Sum.inr (.saveLetter a), Sum.inr .toB]
                                   [Sum.inr .toB, Sum.inr (.bLetter a)])
  ++ [Rule.ordinary [Sum.inr .toB] [Sum.inr .runB]]

def branchCarryRules {α : Type*} (alph : List α) : NormalAlgorithm (α ⊕ BranchAux α) :=
  alph.flatMap fun a =>
    Rule.ordinary [Sum.inr .runC, Sum.inr (.carry a)] [Sum.inr (.saveLetter a), Sum.inr .runC] ::
    (alph.map fun b =>
      Rule.ordinary [Sum.inr (.cLetter b), Sum.inr (.carry a)]
                    [Sum.inr (.carry a), Sum.inr (.cLetter b)])

def branchGroupDup {α : Type*} (alph : List α) : NormalAlgorithm (α ⊕ BranchAux α) :=
  branchCarryRules alph
  ++ (alph.map fun a => Rule.ordinary [Sum.inr .dup, Sum.inl a]
                                   [Sum.inr (.carry a), Sum.inr (.cLetter a), Sum.inr .dup])
  ++ [Rule.ordinary [Sum.inr .dup] []]

def branchGroupA {α : Type*} (A : NormalAlgorithm α) : NormalAlgorithm (α ⊕ BranchAux α) :=
  A.map (encRule (fun a => Sum.inr (.aLetter a)) (Sum.inr .runA) (Sum.inr .haltA))
  ++ [Rule.ordinary [Sum.inr .runA] [Sum.inr .convOut]]

def branchGroupB {α : Type*} (B : NormalAlgorithm α) : NormalAlgorithm (α ⊕ BranchAux α) :=
  B.map (encRule (fun a => Sum.inr (.bLetter a)) (Sum.inr .runB) (Sum.inr .haltB))
  ++ [Rule.ordinary [Sum.inr .runB] [Sum.inr .convOut]]

def branchGroupC {α : Type*} (C : NormalAlgorithm α) : NormalAlgorithm (α ⊕ BranchAux α) :=
  C.map (encRule (fun a => Sum.inr (.cLetter a)) (Sum.inr .runC) (Sum.inr .haltC))
  ++ [Rule.ordinary [Sum.inr .runC] [Sum.inr .checkC]]

def branchGroupInit {α : Type*} : NormalAlgorithm (α ⊕ BranchAux α) :=
  [Rule.ordinary [] [Sum.inr .runC, Sum.inr .dup]]

/-- **Markov's branching / conditional combination algorithm** (Markov 1954, Ch. III):
given a finite alphabet `alph`, test algorithm `C`, and branch algorithms `A, B`,
`branchAlg alph C A B` tests `C(w)`:
* if `C` halts on `w` with `[]`, it runs `A` on `w`;
* if `C` halts on `w` with a nonempty word, it runs `B` on `w`;
* if `C` does not halt on `w`, it does not halt. -/
def branchAlg {α : Type*} (alph : List α) (C A B : NormalAlgorithm α) :
    NormalAlgorithm (α ⊕ BranchAux α) :=
  branchGroupOut alph ++ (branchGroupSwitch alph ++ (branchGroupDup alph
    ++ (branchGroupA A ++ (branchGroupB B ++ (branchGroupC C ++ branchGroupInit)))))

/-! #### Non-interference helpers for `branchAlg` -/

private lemma not_mem_brSave_of_ne {α : Type*} {m : BranchAux α}
    (hm : ∀ a, BranchAux.saveLetter a ≠ m) (w : List α) : Sum.inr m ∉ brSave w := by
  simp only [brSave, List.mem_map, Sum.inr.injEq, not_exists, not_and]
  intro a _ h; exact hm a h

private lemma not_mem_brC_of_ne {α : Type*} {m : BranchAux α}
    (hm : ∀ a, BranchAux.cLetter a ≠ m) (w : List α) : Sum.inr m ∉ brC w := by
  simp only [brC, List.mem_map, Sum.inr.injEq, not_exists, not_and]
  intro a _ h; exact hm a h

private lemma not_mem_brA_of_ne {α : Type*} {m : BranchAux α}
    (hm : ∀ a, BranchAux.aLetter a ≠ m) (w : List α) : Sum.inr m ∉ brA w := by
  simp only [brA, List.mem_map, Sum.inr.injEq, not_exists, not_and]
  intro a _ h; exact hm a h

private lemma not_mem_brB_of_ne {α : Type*} {m : BranchAux α}
    (hm : ∀ a, BranchAux.bLetter a ≠ m) (w : List α) : Sum.inr m ∉ brB w := by
  simp only [brB, List.mem_map, Sum.inr.injEq, not_exists, not_and]
  intro a _ h; exact hm a h

private lemma not_mem_map_inl_br {α : Type*} (m : BranchAux α) (w : List α) :
    Sum.inr m ∉ w.map Sum.inl := by simp

private lemma branchGroupOut_none {α : Type*} [DecidableEq α] {alph : List α}
    {w : List (α ⊕ BranchAux α)}
    (h1 : Sum.inr .haltA ∉ w) (h2 : Sum.inr .haltB ∉ w) (h3 : Sum.inr .convOut ∉ w) :
    ∀ r ∈ branchGroupOut alph, applyRuleFirst r w = none := by
  intro r hr
  simp only [branchGroupOut, List.mem_append, List.mem_singleton, List.mem_map] at hr
  rcases hr with ((((((rfl | ⟨a, _, rfl⟩) | rfl) | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩) | rfl)
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h2
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h2
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h3
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h3
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.final]) h3

private lemma branchGroupSwitch_none {α : Type*} [DecidableEq α] {alph : List α}
    {w : List (α ⊕ BranchAux α)}
    (h1 : Sum.inr .haltC ∉ w) (h2 : Sum.inr .checkC ∉ w) (h3 : Sum.inr .eraseB ∉ w)
    (h4 : Sum.inr .toA ∉ w) (h5 : Sum.inr .toB ∉ w) :
    ∀ r ∈ branchGroupSwitch alph, applyRuleFirst r w = none := by
  intro r hr
  simp only [branchGroupSwitch, List.mem_append, List.mem_singleton, List.mem_map] at hr
  rcases hr with (((((((((rfl | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩) | rfl) | ⟨a, _, rfl⟩) | rfl) |
    ⟨a, _, rfl⟩) | rfl) | ⟨a, _, rfl⟩) | rfl)
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h2
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h2
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h3
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h3
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h4
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h4
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h5
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h5

private lemma branchCarryRules_none {α : Type*} [DecidableEq α] {alph : List α}
    {w : List (α ⊕ BranchAux α)} (h : ∀ a, Sum.inr (.carry a) ∉ w) :
    ∀ r ∈ branchCarryRules alph, applyRuleFirst r w = none := by
  intro r hr
  simp only [branchCarryRules, List.mem_flatMap, List.mem_cons, List.mem_map] at hr
  rcases hr with ⟨a, _, rfl | ⟨b, _, rfl⟩⟩
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) (h a)
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) (h a)

private lemma branchGroupDup_none {α : Type*} [DecidableEq α] {alph : List α}
    {w : List (α ⊕ BranchAux α)}
    (h1 : ∀ a, Sum.inr (.carry a) ∉ w) (h2 : Sum.inr .dup ∉ w) :
    ∀ r ∈ branchGroupDup alph, applyRuleFirst r w = none := by
  intro r hr
  simp only [branchGroupDup, List.mem_append, List.mem_singleton, List.mem_map] at hr
  rcases hr with (h | ⟨a, _, rfl⟩) | rfl
  · exact branchCarryRules_none h1 r h
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h2
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h2

private lemma encGroup_none {α β : Type*} [DecidableEq α] [DecidableEq β]
    {enc : α → β} {runM haltM : β} {A : NormalAlgorithm α} {w : List β}
    (h1 : runM ∉ w) (h2 : ∀ a, enc a ∉ w) (next : List β) :
    ∀ r ∈ A.map (encRule enc runM haltM) ++ [Rule.ordinary [runM] next],
      applyRuleFirst r w = none := by
  intro r hr
  simp only [List.mem_append, List.mem_singleton, List.mem_map] at hr
  rcases hr with ⟨r₀, _, rfl⟩ | rfl
  · unfold encRule
    cases hl : r₀.lhs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      cases r₀.isFinal <;> exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1
    | cons a p =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases r₀.isFinal <;> exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) (h2 a)
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1

private lemma branchGroupA_none {α : Type*} [DecidableEq α] {A : NormalAlgorithm α}
    {w : List (α ⊕ BranchAux α)}
    (h1 : Sum.inr .runA ∉ w) (h2 : ∀ a, Sum.inr (.aLetter a) ∉ w) :
    ∀ r ∈ branchGroupA A, applyRuleFirst r w = none :=
  encGroup_none h1 h2 _

private lemma branchGroupB_none {α : Type*} [DecidableEq α] {B : NormalAlgorithm α}
    {w : List (α ⊕ BranchAux α)}
    (h1 : Sum.inr .runB ∉ w) (h2 : ∀ a, Sum.inr (.bLetter a) ∉ w) :
    ∀ r ∈ branchGroupB B, applyRuleFirst r w = none :=
  encGroup_none h1 h2 _

private lemma branchGroupC_none {α : Type*} [DecidableEq α] {C : NormalAlgorithm α}
    {w : List (α ⊕ BranchAux α)}
    (h1 : Sum.inr .runC ∉ w) (h2 : ∀ a, Sum.inr (.cLetter a) ∉ w) :
    ∀ r ∈ branchGroupC C, applyRuleFirst r w = none :=
  encGroup_none h1 h2 _

/-! #### Phase lemmas for `branchAlg` -/

private lemma branchAlg_init_step {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) (w : List α) :
    step (branchAlg alph C A B) (w.map Sum.inl) =
      .cont ([Sum.inr .runC, Sum.inr .dup] ++ w.map Sum.inl) := by
  unfold branchAlg
  rw [step_append_of_none (branchGroupOut_none (not_mem_map_inl_br _ _) (not_mem_map_inl_br _ _)
        (not_mem_map_inl_br _ _))]
  rw [step_append_of_none (branchGroupSwitch_none (not_mem_map_inl_br _ _) (not_mem_map_inl_br _ _)
        (not_mem_map_inl_br _ _) (not_mem_map_inl_br _ _) (not_mem_map_inl_br _ _))]
  rw [step_append_of_none (branchGroupDup_none (fun _ => not_mem_map_inl_br _ _)
        (not_mem_map_inl_br _ _))]
  rw [step_append_of_none (branchGroupA_none (not_mem_map_inl_br _ _)
        (fun _ => not_mem_map_inl_br _ _))]
  rw [step_append_of_none (branchGroupB_none (not_mem_map_inl_br _ _)
        (fun _ => not_mem_map_inl_br _ _))]
  rw [step_append_of_none (branchGroupC_none (not_mem_map_inl_br _ _)
        (fun _ => not_mem_map_inl_br _ _))]
  simp [branchGroupInit, step_cons, applyRuleFirst, Rule.ordinary, replaceFirst_nil_lhs]

private lemma branchAlg_carry_loop {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) {a : α} (ha : a ∈ alph) (s₀ : List α) :
    ∀ (u₁ u₂ : List α) (v : List α), WordOver alph u₁ →
      StepMulti (branchAlg alph C A B)
        (brSave s₀ ++ [Sum.inr .runC] ++ brC u₁ ++ [Sum.inr (.carry a)] ++
          brC u₂ ++ [Sum.inr .dup] ++ v.map Sum.inl)
        (u₁.length + 1)
        (brSave (s₀ ++ [a]) ++ [Sum.inr .runC] ++ brC (u₁ ++ u₂) ++
          [Sum.inr .dup] ++ v.map Sum.inl) := by
  intro u₁
  induction u₁ using list_rev_ind with
  | hnil =>
    intro u₂ v _
    refine .single ?_
    let s := brSave s₀ ++ [Sum.inr .runC] ++ brC [] ++ [Sum.inr (.carry a)] ++
      brC u₂ ++ [Sum.inr .dup] ++ v.map Sum.inl
    have hout : ∀ r ∈ branchGroupOut alph, applyRuleFirst r s = none :=
      branchGroupOut_none
        (by simp [s, brC, not_mem_brSave_of_ne, not_mem_map_inl_br])
        (by simp [s, brC, not_mem_brSave_of_ne, not_mem_map_inl_br])
        (by simp [s, brC, not_mem_brSave_of_ne, not_mem_map_inl_br])
    have hsw : ∀ r ∈ branchGroupSwitch alph, applyRuleFirst r s = none :=
      branchGroupSwitch_none
        (by simp [s, brC, not_mem_brSave_of_ne, not_mem_map_inl_br])
        (by simp [s, brC, not_mem_brSave_of_ne, not_mem_map_inl_br])
        (by simp [s, brC, not_mem_brSave_of_ne, not_mem_map_inl_br])
        (by simp [s, brC, not_mem_brSave_of_ne, not_mem_map_inl_br])
        (by simp [s, brC, not_mem_brSave_of_ne, not_mem_map_inl_br])
    unfold branchAlg
    rw [step_append_of_none hout, step_append_of_none hsw]
    have hdup : stepApply? (branchGroupDup alph) s =
        some (.cont (brSave (s₀ ++ [a]) ++ [Sum.inr .runC] ++ brC u₂ ++
          [Sum.inr .dup] ++ v.map Sum.inl)) := by
      unfold branchGroupDup; rw [stepApply?_append, stepApply?_append]
      have hcarry : stepApply? (branchCarryRules alph) s =
          some (.cont (brSave (s₀ ++ [a]) ++ [Sum.inr .runC] ++ brC u₂ ++
            [Sum.inr .dup] ++ v.map Sum.inl)) := by
        unfold branchCarryRules
        refine stepApply?_flatMap_unique ha ?_ ?_
        · intro a' _ hne r hr
          simp only [List.mem_cons, List.mem_map] at hr
          have hna' : Sum.inr (.carry a') ∉ s := by
            simp [s, brC, hne, not_mem_brSave_of_ne, not_mem_map_inl_br]
          rcases hr with rfl | ⟨b, _, rfl⟩
          · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hna'
          · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hna'
        · simp only [stepApply?, applyRuleFirst, Rule.ordinary]
          have hs_eq : s = brSave s₀ ++ [Sum.inr .runC, Sum.inr (.carry a)] ++
              (brC u₂ ++ [Sum.inr .dup] ++ v.map Sum.inl) := by
            simp [s, brC, List.append_assoc]
          rw [hs_eq, replaceFirst_pair_right_eq (by simp)
            (not_mem_brSave_of_ne (fun _ => by simp) s₀)
            (by simp [not_mem_brC_of_ne, not_mem_map_inl_br])]
          simp [brSave, List.map_append, List.append_assoc]
      rw [hcarry]
    simpa [s] using step_append_of_some hdup
  | hsnoc u₁' b ih =>
    intro u₂ v hu₁
    have hu₁' : WordOver alph u₁' := fun x hx => hu₁ x (List.mem_append_left [b] hx)
    have hb : b ∈ alph := hu₁ b (List.mem_append_right u₁' (List.mem_singleton_self b))
    let s := brSave s₀ ++ [Sum.inr .runC] ++ brC (u₁' ++ [b]) ++ [Sum.inr (.carry a)] ++
      brC u₂ ++ [Sum.inr .dup] ++ v.map Sum.inl
    have hstep : step (branchAlg alph C A B) s =
        .cont (brSave s₀ ++ [Sum.inr .runC] ++ brC u₁' ++ [Sum.inr (.carry a)] ++
          brC (b :: u₂) ++ [Sum.inr .dup] ++ v.map Sum.inl) := by
      have hout : ∀ r ∈ branchGroupOut alph, applyRuleFirst r s = none :=
        branchGroupOut_none
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
      have hsw : ∀ r ∈ branchGroupSwitch alph, applyRuleFirst r s = none :=
        branchGroupSwitch_none
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
      unfold branchAlg
      rw [step_append_of_none hout, step_append_of_none hsw]
      have hdup : stepApply? (branchGroupDup alph) s =
          some (.cont (brSave s₀ ++ [Sum.inr .runC] ++ brC u₁' ++ [Sum.inr (.carry a)] ++
            brC (b :: u₂) ++ [Sum.inr .dup] ++ v.map Sum.inl)) := by
        unfold branchGroupDup; rw [stepApply?_append, stepApply?_append]
        have hcarry : stepApply? (branchCarryRules alph) s =
            some (.cont (brSave s₀ ++ [Sum.inr .runC] ++ brC u₁' ++ [Sum.inr (.carry a)] ++
              brC (b :: u₂) ++ [Sum.inr .dup] ++ v.map Sum.inl)) := by
          unfold branchCarryRules
          refine stepApply?_flatMap_unique ha ?_ ?_
          · intro a' _ hne r hr
            simp only [List.mem_cons, List.mem_map] at hr
            have hna' : Sum.inr (.carry a') ∉ s := by
              simp [s, hne, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br]
            rcases hr with rfl | ⟨c, _, rfl⟩
            · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hna'
            · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hna'
          · simp only [stepApply?]
            have hpre : Sum.inr (.carry a) ∉ brSave s₀ ++ [Sum.inr .runC] ++ brC u₁' := by
              simp [not_mem_brSave_of_ne, not_mem_brC_of_ne]
            have hsuf : Sum.inr (.carry a) ∉ brC u₂ ++ [Sum.inr .dup] ++ v.map Sum.inl := by
              simp [not_mem_brC_of_ne, not_mem_map_inl_br]
            have hs_eq : s = (brSave s₀ ++ [Sum.inr .runC] ++ brC u₁') ++
                [Sum.inr (.cLetter b), Sum.inr (.carry a)] ++
                (brC u₂ ++ [Sum.inr .dup] ++ v.map Sum.inl) := by
              simp [s, brC, List.map_append, List.append_assoc]
            have hfirst : applyRuleFirst (Rule.ordinary [Sum.inr .runC, Sum.inr (.carry a)]
                [Sum.inr (.saveLetter a), Sum.inr .runC]) s = none := by
              rw [hs_eq]
              exact replaceFirst_pair_right_ne (by simp) (by simp) hpre hsuf
            rw [hfirst]
            have hswap := stepApply?_swapLeft
              (f := fun x => (Sum.inr (BranchAux.cLetter x) : α ⊕ BranchAux α))
              (fun _ _ h => by cases h; rfl) (m := Sum.inr (.carry a)) (fun _ => by simp)
              hb hpre hsuf
            rw [hs_eq, hswap]
            simp [brC, List.append_assoc]
        rw [hcarry]
      exact step_append_of_some hdup
    have hrest := ih (b :: u₂) v hu₁'
    have hlen : (u₁' ++ [b]).length + 1 = (u₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using hrest)

private lemma branchAlg_dup_loop {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) :
    ∀ (u v : List α), WordOver alph u → WordOver alph v →
      ∃ k, 0 < k ∧ StepMulti (branchAlg alph C A B)
        (brSave u ++ [Sum.inr .runC] ++ brC u ++ [Sum.inr .dup] ++ v.map Sum.inl)
        k
        (brSave (u ++ v) ++ [Sum.inr .runC] ++ brC (u ++ v)) := by
  intro u v
  induction v generalizing u with
  | nil =>
    intro _ _
    refine ⟨1, by omega, .single ?_⟩
    let s := brSave u ++ [Sum.inr .runC] ++ brC u ++ [Sum.inr .dup] ++ ([] : List α).map Sum.inl
    have hout : ∀ r ∈ branchGroupOut alph, applyRuleFirst r s = none :=
      branchGroupOut_none
        (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
        (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
        (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
    have hsw : ∀ r ∈ branchGroupSwitch alph, applyRuleFirst r s = none :=
      branchGroupSwitch_none
        (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
        (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
        (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
        (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
        (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
    unfold branchAlg
    rw [step_append_of_none hout, step_append_of_none hsw]
    have hdup : stepApply? (branchGroupDup alph) s =
        some (.cont (brSave u ++ [Sum.inr .runC] ++ brC u)) := by
      unfold branchGroupDup; rw [stepApply?_append, stepApply?_append]
      have hn1 : stepApply? (branchCarryRules alph) s = none :=
        stepApply?_eq_none_iff.mpr (branchCarryRules_none fun a => by
          simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
      have hpre : Sum.inr .dup ∉ brSave u ++ [Sum.inr .runC] ++ brC u := by
        simp [not_mem_brSave_of_ne, not_mem_brC_of_ne]
      have hn2 : stepApply? (alph.map fun a => Rule.ordinary [Sum.inr .dup, Sum.inl a]
          [Sum.inr (.carry a), Sum.inr (.cLetter a), Sum.inr .dup]) s = none := by
        rw [stepApply?_eq_none_iff]; intro r hr
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, List.map_nil, List.append_nil]
        exact replaceFirst_pair_left_end hpre
      rw [hn1, hn2]
      simp only [stepApply?, applyRuleFirst, Rule.ordinary, s, List.map_nil, List.append_nil]
      have hrep := replaceFirst_singleton_unique (m := (Sum.inr BranchAux.dup : α ⊕ BranchAux α))
        (q := []) (u := brSave u ++ [Sum.inr .runC] ++ brC u) (v := []) hpre (by simp)
      simp only [List.append_nil] at hrep
      rw [hrep]; rfl
    simpa [List.append_nil] using step_append_of_some hdup
  | cons a v' ih =>
    intro hu hv
    have ha : a ∈ alph := hv a (List.mem_cons_self ..)
    have hv' : WordOver alph v' := fun x hx => hv x (List.mem_cons_of_mem a hx)
    have hua : WordOver alph (u ++ [a]) := wordOver_append.mpr ⟨hu, fun x hx => by
      simp at hx; subst hx; exact ha⟩
    let s := brSave u ++ [Sum.inr .runC] ++ brC u ++ [Sum.inr .dup] ++ (a :: v').map Sum.inl
    have hstep : step (branchAlg alph C A B) s =
        .cont (brSave u ++ [Sum.inr .runC] ++ brC u ++ [Sum.inr (.carry a)] ++
          brC [a] ++ [Sum.inr .dup] ++ v'.map Sum.inl) := by
      have hout : ∀ r ∈ branchGroupOut alph, applyRuleFirst r s = none :=
        branchGroupOut_none
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
      have hsw : ∀ r ∈ branchGroupSwitch alph, applyRuleFirst r s = none :=
        branchGroupSwitch_none
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
      unfold branchAlg
      rw [step_append_of_none hout, step_append_of_none hsw]
      have hdup : stepApply? (branchGroupDup alph) s =
          some (.cont (brSave u ++ [Sum.inr .runC] ++ brC u ++ [Sum.inr (.carry a)] ++
            brC [a] ++ [Sum.inr .dup] ++ v'.map Sum.inl)) := by
        unfold branchGroupDup; rw [stepApply?_append, stepApply?_append]
        have hn1 : stepApply? (branchCarryRules alph) s = none :=
          stepApply?_eq_none_iff.mpr (branchCarryRules_none fun x => by
            simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne, not_mem_map_inl_br])
        rw [hn1]
        have hpre : Sum.inr .dup ∉ brSave u ++ [Sum.inr .runC] ++ brC u := by
          simp [not_mem_brSave_of_ne, not_mem_brC_of_ne]
        have hsuf : (Sum.inr BranchAux.dup : α ⊕ BranchAux α) ∉ v'.map Sum.inl :=
          not_mem_map_inl_br _ _
        have hact := stepApply?_leftAct (f := Sum.inl) sum_inl_injective
          (m := (Sum.inr BranchAux.dup : α ⊕ BranchAux α)) (fun _ => by simp)
          (fun x => [Sum.inr (.carry x), Sum.inr (.cLetter x), Sum.inr .dup]) ha hpre hsuf
        have hs_eq : s = (brSave u ++ [Sum.inr .runC] ++ brC u) ++
            [Sum.inr .dup, Sum.inl a] ++ v'.map Sum.inl := by
          simp [s, List.append_assoc]
        rw [hs_eq, hact]
        simp [brC, List.append_assoc]
      exact step_append_of_some hdup
    have hcarry := branchAlg_carry_loop alph C A B ha u u [a] v' hu
    obtain ⟨k, _, hrest⟩ := ih (u ++ [a]) hua hv'
    exact ⟨_, by omega, ((StepMulti.single hstep).trans hcarry).trans
      (by simpa [List.append_assoc] using hrest)⟩

private lemma branchAlg_phase0_to_C {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) {w : List α} (hw : WordOver alph w) :
    ∃ k, 0 < k ∧ StepMulti (branchAlg alph C A B) (w.map Sum.inl) k
      (brSave w ++ [Sum.inr .runC] ++ brC w) := by
  have h0 := StepMulti.single (branchAlg_init_step alph C A B w)
  obtain ⟨k, _, hdup⟩ := branchAlg_dup_loop alph C A B [] w (wordOver_nil alph) hw
  exact ⟨1 + k, by omega, h0.trans (by simpa [brSave, brC] using hdup)⟩

private lemma branchAlg_haltC_sweep {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) (w : List α) :
    ∀ (r₁ r₂ : List α), WordOver alph r₁ →
      StepMulti (branchAlg alph C A B)
        (brSave w ++ [Sum.inr .runC] ++ brC r₁ ++ [Sum.inr .haltC] ++ brC r₂)
        (r₁.length + 1)
        (brSave w ++ [Sum.inr .checkC] ++ brC (r₁ ++ r₂)) := by
  intro r₁
  induction r₁ using list_rev_ind with
  | hnil =>
    intro r₂ _
    refine .single ?_
    let s := brSave w ++ [Sum.inr .runC] ++ brC [] ++ [Sum.inr .haltC] ++ brC r₂
    have hout : ∀ r ∈ branchGroupOut alph, applyRuleFirst r s = none :=
      branchGroupOut_none
        (by simp [s, brC, not_mem_brSave_of_ne])
        (by simp [s, brC, not_mem_brSave_of_ne])
        (by simp [s, brC, not_mem_brSave_of_ne])
    unfold branchAlg
    rw [step_append_of_none hout]
    have hsw : stepApply? (branchGroupSwitch alph) s =
        some (.cont (brSave w ++ [Sum.inr .checkC] ++ brC r₂)) := by
      unfold branchGroupSwitch
      simp only [List.append_assoc, List.cons_append, List.nil_append, stepApply?,
        applyRuleFirst, Rule.ordinary]
      have hs_eq : s = brSave w ++ [Sum.inr .runC, Sum.inr .haltC] ++ brC r₂ := by
        simp [s, brC, List.append_assoc]
      rw [hs_eq, replaceFirst_pair_right_eq (by simp)
        (not_mem_brSave_of_ne (fun _ => by simp) w) (not_mem_brC_of_ne (fun _ => by simp) r₂)]
      simp [List.append_assoc]
    simpa [s] using step_append_of_some hsw
  | hsnoc r₁' a ih =>
    intro r₂ hr₁
    have hr₁' : WordOver alph r₁' := fun x hx => hr₁ x (List.mem_append_left [a] hx)
    have ha : a ∈ alph := hr₁ a (List.mem_append_right r₁' (List.mem_singleton_self a))
    let s := brSave w ++ [Sum.inr .runC] ++ brC (r₁' ++ [a]) ++ [Sum.inr .haltC] ++ brC r₂
    have hstep : step (branchAlg alph C A B) s =
        .cont (brSave w ++ [Sum.inr .runC] ++ brC r₁' ++ [Sum.inr .haltC] ++ brC (a :: r₂)) := by
      have hout : ∀ r ∈ branchGroupOut alph, applyRuleFirst r s = none :=
        branchGroupOut_none
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
      unfold branchAlg
      rw [step_append_of_none hout]
      have hsw : stepApply? (branchGroupSwitch alph) s =
          some (.cont (brSave w ++ [Sum.inr .runC] ++ brC r₁' ++
            [Sum.inr .haltC] ++ brC (a :: r₂))) := by
        unfold branchGroupSwitch
        simp only [List.append_assoc, List.cons_append, List.nil_append, stepApply?]
        have hpre : Sum.inr .haltC ∉ brSave w ++ [Sum.inr .runC] ++ brC r₁' := by
          simp [not_mem_brSave_of_ne, not_mem_brC_of_ne]
        have hsuf : Sum.inr .haltC ∉ brC r₂ := not_mem_brC_of_ne (fun _ => by simp) r₂
        have hs_eq : s = (brSave w ++ [Sum.inr .runC] ++ brC r₁') ++
            [Sum.inr (.cLetter a), Sum.inr .haltC] ++ brC r₂ := by
          simp [s, brC, List.map_append, List.append_assoc]
        have hfirst : applyRuleFirst (Rule.ordinary [Sum.inr .runC, Sum.inr .haltC]
            [Sum.inr .checkC]) s = none := by
          rw [hs_eq]
          exact replaceFirst_pair_right_ne (by simp) (by simp) hpre hsuf
        rw [hfirst, stepApply?_append]
        have hswap := stepApply?_swapLeft
          (f := fun x => (Sum.inr (BranchAux.cLetter x) : α ⊕ BranchAux α))
          (fun _ _ h => by cases h; rfl) (m := Sum.inr .haltC) (fun _ => by simp) ha hpre hsuf
        rw [hs_eq, hswap]
        simp [brC, List.append_assoc]
      exact step_append_of_some hsw
    have hrest := ih (a :: r₂) hr₁'
    have hlen : (r₁' ++ [a]).length + 1 = (r₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using hrest)

private lemma branchAlg_checkC_nil {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) (w : List α) :
    step (branchAlg alph C A B) (brSave w ++ [Sum.inr .checkC]) =
      .cont (brSave w ++ [Sum.inr .toA]) := by
  let s := brSave w ++ [Sum.inr .checkC]
  have hout : ∀ r ∈ branchGroupOut alph, applyRuleFirst r s = none :=
    branchGroupOut_none (by simp [s, not_mem_brSave_of_ne])
      (by simp [s, not_mem_brSave_of_ne]) (by simp [s, not_mem_brSave_of_ne])
  unfold branchAlg
  rw [step_append_of_none hout]
  have hsw : stepApply? (branchGroupSwitch alph) s = some (.cont (brSave w ++ [Sum.inr .toA])) := by
    unfold branchGroupSwitch
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hnh : Sum.inr .haltC ∉ s := by simp [s, not_mem_brSave_of_ne]
    rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh]
    rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
      exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh)]
    have hpre : Sum.inr .checkC ∉ brSave w := not_mem_brSave_of_ne (fun _ => by simp) w
    rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
      exact replaceFirst_pair_left_end hpre)]
    simp only [stepApply?, applyRuleFirst, Rule.ordinary, s]
    have hrep := replaceFirst_singleton_unique (m := (Sum.inr BranchAux.checkC : α ⊕ BranchAux α))
      (q := [Sum.inr .toA]) (u := brSave w) (v := []) hpre (by simp)
    simp only [List.append_nil] at hrep
    rw [hrep]; rfl
  exact step_append_of_some hsw

private lemma branchAlg_checkC_cons {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) (w : List α) {a : α} (ha : a ∈ alph)
    (r' : List α) :
    step (branchAlg alph C A B) (brSave w ++ [Sum.inr .checkC] ++ brC (a :: r')) =
      .cont (brSave w ++ [Sum.inr .eraseB] ++ brC r') := by
  let s := brSave w ++ [Sum.inr .checkC] ++ brC (a :: r')
  have hout : ∀ r ∈ branchGroupOut alph, applyRuleFirst r s = none :=
    branchGroupOut_none
      (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
      (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
      (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
  unfold branchAlg
  rw [step_append_of_none hout]
  have hsw : stepApply? (branchGroupSwitch alph) s =
      some (.cont (brSave w ++ [Sum.inr .eraseB] ++ brC r')) := by
    unfold branchGroupSwitch
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hnh : Sum.inr .haltC ∉ s := by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne]
    rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh]
    rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
      exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh)]
    rw [stepApply?_append]
    have hpre : Sum.inr .checkC ∉ brSave w := not_mem_brSave_of_ne (fun _ => by simp) w
    have hsuf : Sum.inr .checkC ∉ brC r' := not_mem_brC_of_ne (fun _ => by simp) r'
    have hact := stepApply?_leftAct
      (f := fun x => (Sum.inr (BranchAux.cLetter x) : α ⊕ BranchAux α))
      (fun _ _ h => by cases h; rfl) (m := Sum.inr .checkC) (fun _ => by simp)
      (fun _ => [Sum.inr .eraseB]) ha hpre hsuf
    have hs_eq : s = brSave w ++ [Sum.inr .checkC, Sum.inr (.cLetter a)] ++ brC r' := by
      simp [s, brC, List.append_assoc]
    rw [hs_eq, hact]
    simp [List.append_assoc]
  exact step_append_of_some hsw

private lemma branchAlg_eraseB_loop {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) (w : List α) :
    ∀ (r : List α), WordOver alph r →
      StepMulti (branchAlg alph C A B)
        (brSave w ++ [Sum.inr .eraseB] ++ brC r)
        (r.length + 1)
        (brSave w ++ [Sum.inr .toB]) := by
  intro r
  induction r with
  | nil =>
    intro _
    refine .single ?_
    let s := brSave w ++ [Sum.inr .eraseB] ++ brC []
    have hout : ∀ r ∈ branchGroupOut alph, applyRuleFirst r s = none :=
      branchGroupOut_none (by simp [s, brC, not_mem_brSave_of_ne])
        (by simp [s, brC, not_mem_brSave_of_ne]) (by simp [s, brC, not_mem_brSave_of_ne])
    unfold branchAlg
    rw [step_append_of_none hout]
    have hsw : stepApply? (branchGroupSwitch alph) s =
        some (.cont (brSave w ++ [Sum.inr .toB])) := by
      unfold branchGroupSwitch
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hnh : Sum.inr .haltC ∉ s := by simp [s, brC, not_mem_brSave_of_ne]
      have hnc : Sum.inr .checkC ∉ s := by simp [s, brC, not_mem_brSave_of_ne]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh)]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnc)]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnc]
      have hpre : Sum.inr .eraseB ∉ brSave w := not_mem_brSave_of_ne (fun _ => by simp) w
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, brC, List.map_nil, List.append_nil]
        exact replaceFirst_pair_left_end hpre)]
      simp only [stepApply?, applyRuleFirst, Rule.ordinary, s, brC, List.map_nil, List.append_nil]
      have hrep := replaceFirst_singleton_unique (m := (Sum.inr BranchAux.eraseB : α ⊕ BranchAux α))
        (q := [Sum.inr .toB]) (u := brSave w) (v := []) hpre (by simp)
      simp only [List.append_nil] at hrep
      rw [hrep]; rfl
    simpa [s] using step_append_of_some hsw
  | cons a r' ih =>
    intro hr
    have ha : a ∈ alph := hr a (List.mem_cons_self ..)
    have hr' : WordOver alph r' := fun x hx => hr x (List.mem_cons_of_mem a hx)
    let s := brSave w ++ [Sum.inr .eraseB] ++ brC (a :: r')
    have hstep : step (branchAlg alph C A B) s =
        .cont (brSave w ++ [Sum.inr .eraseB] ++ brC r') := by
      have hout : ∀ r ∈ branchGroupOut alph, applyRuleFirst r s = none :=
        branchGroupOut_none
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
      unfold branchAlg
      rw [step_append_of_none hout]
      have hsw : stepApply? (branchGroupSwitch alph) s =
          some (.cont (brSave w ++ [Sum.inr .eraseB] ++ brC r')) := by
        unfold branchGroupSwitch
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hnh : Sum.inr .haltC ∉ s := by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne]
        have hnc : Sum.inr .checkC ∉ s := by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh)]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnc)]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnc]
        rw [stepApply?_append]
        have hpre : Sum.inr .eraseB ∉ brSave w := not_mem_brSave_of_ne (fun _ => by simp) w
        have hsuf : Sum.inr .eraseB ∉ brC r' := not_mem_brC_of_ne (fun _ => by simp) r'
        have her := stepApply?_eraseRight
          (f := fun x => (Sum.inr (BranchAux.cLetter x) : α ⊕ BranchAux α))
          (fun _ _ h => by cases h; rfl) (m := Sum.inr .eraseB) (fun _ => by simp) ha hpre hsuf
        have hs_eq : s = brSave w ++ [Sum.inr .eraseB, Sum.inr (.cLetter a)] ++ brC r' := by
          simp [s, brC, List.append_assoc]
        rw [hs_eq, her]
        simp [List.append_assoc]
      exact step_append_of_some hsw
    exact StepMulti.cons hstep (ih hr')

private lemma branchAlg_toA_loop {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) :
    ∀ (u₁ u₂ : List α), WordOver alph u₁ →
      StepMulti (branchAlg alph C A B)
        (brSave u₁ ++ [Sum.inr .toA] ++ brA u₂)
        (u₁.length + 1)
        (Sum.inr .runA :: brA (u₁ ++ u₂)) := by
  intro u₁
  induction u₁ using list_rev_ind with
  | hnil =>
    intro u₂ _
    refine .single ?_
    let s := brSave [] ++ [Sum.inr .toA] ++ brA u₂
    have hout : ∀ r ∈ branchGroupOut alph, applyRuleFirst r s = none :=
      branchGroupOut_none (by simp [s, brSave, not_mem_brA_of_ne])
        (by simp [s, brSave, not_mem_brA_of_ne]) (by simp [s, brSave, not_mem_brA_of_ne])
    unfold branchAlg
    rw [step_append_of_none hout]
    have hsw : stepApply? (branchGroupSwitch alph) s =
        some (.cont (Sum.inr .runA :: brA u₂)) := by
      unfold branchGroupSwitch
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hn1 : Sum.inr .haltC ∉ s := by simp [s, brSave, not_mem_brA_of_ne]
      have hn2 : Sum.inr .checkC ∉ s := by simp [s, brSave, not_mem_brA_of_ne]
      have hn3 : Sum.inr .eraseB ∉ s := by simp [s, brSave, not_mem_brA_of_ne]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn1]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn1)]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn2)]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn2]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn3)]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn3]
      have hsuf : Sum.inr .toA ∉ brA u₂ := not_mem_brA_of_ne (fun _ => by simp) u₂
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, brSave, List.map_nil, List.nil_append,
          List.cons_append]
        exact replaceFirst_pair_right_head hsuf)]
      simp only [stepApply?, applyRuleFirst, Rule.ordinary, s, brSave, List.map_nil,
        List.nil_append, List.cons_append]
      have hrep := replaceFirst_singleton_unique (m := (Sum.inr BranchAux.toA : α ⊕ BranchAux α))
        (q := [Sum.inr .runA]) (u := []) (v := brA u₂) (by simp) hsuf
      simp only [List.nil_append, List.cons_append] at hrep
      rw [hrep]; rfl
    simpa [s] using step_append_of_some hsw
  | hsnoc u₁' a ih =>
    intro u₂ hu₁
    have hu₁' : WordOver alph u₁' := fun x hx => hu₁ x (List.mem_append_left [a] hx)
    have ha : a ∈ alph := hu₁ a (List.mem_append_right u₁' (List.mem_singleton_self a))
    let s := brSave (u₁' ++ [a]) ++ [Sum.inr .toA] ++ brA u₂
    have hstep : step (branchAlg alph C A B) s =
        .cont (brSave u₁' ++ [Sum.inr .toA] ++ brA (a :: u₂)) := by
      have hout : ∀ r ∈ branchGroupOut alph, applyRuleFirst r s = none :=
        branchGroupOut_none
          (by simp [s, not_mem_brSave_of_ne, not_mem_brA_of_ne])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brA_of_ne])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brA_of_ne])
      unfold branchAlg
      rw [step_append_of_none hout]
      have hsw : stepApply? (branchGroupSwitch alph) s =
          some (.cont (brSave u₁' ++ [Sum.inr .toA] ++ brA (a :: u₂))) := by
        unfold branchGroupSwitch
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hn1 : Sum.inr .haltC ∉ s := by simp [s, not_mem_brSave_of_ne, not_mem_brA_of_ne]
        have hn2 : Sum.inr .checkC ∉ s := by simp [s, not_mem_brSave_of_ne, not_mem_brA_of_ne]
        have hn3 : Sum.inr .eraseB ∉ s := by simp [s, not_mem_brSave_of_ne, not_mem_brA_of_ne]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn1]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn1)]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn2)]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn2]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn3)]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn3]
        rw [stepApply?_append]
        have hpre : Sum.inr .toA ∉ brSave u₁' := not_mem_brSave_of_ne (fun _ => by simp) u₁'
        have hsuf : Sum.inr .toA ∉ brA u₂ := not_mem_brA_of_ne (fun _ => by simp) u₂
        have hconv := stepApply?_convLeft
          (f := fun x => (Sum.inr (BranchAux.saveLetter x) : α ⊕ BranchAux α))
          (g := fun x => (Sum.inr (BranchAux.aLetter x) : α ⊕ BranchAux α))
          (fun _ _ h => by cases h; rfl) (m := Sum.inr .toA) (fun _ => by simp) ha hpre hsuf
        have hs_eq : s = brSave u₁' ++ [Sum.inr (.saveLetter a), Sum.inr .toA] ++ brA u₂ := by
          simp [s, brSave, List.map_append, List.append_assoc]
        rw [hs_eq, hconv]
        simp [brA, List.append_assoc]
      exact step_append_of_some hsw
    have hrest := ih (a :: u₂) hu₁'
    have hlen : (u₁' ++ [a]).length + 1 = (u₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using hrest)

private lemma branchAlg_toB_loop {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) :
    ∀ (u₁ u₂ : List α), WordOver alph u₁ →
      StepMulti (branchAlg alph C A B)
        (brSave u₁ ++ [Sum.inr .toB] ++ brB u₂)
        (u₁.length + 1)
        (Sum.inr .runB :: brB (u₁ ++ u₂)) := by
  intro u₁
  induction u₁ using list_rev_ind with
  | hnil =>
    intro u₂ _
    refine .single ?_
    let s := brSave [] ++ [Sum.inr .toB] ++ brB u₂
    have hout : ∀ r ∈ branchGroupOut alph, applyRuleFirst r s = none :=
      branchGroupOut_none (by simp [s, brSave, not_mem_brB_of_ne])
        (by simp [s, brSave, not_mem_brB_of_ne]) (by simp [s, brSave, not_mem_brB_of_ne])
    unfold branchAlg
    rw [step_append_of_none hout]
    have hsw : stepApply? (branchGroupSwitch alph) s =
        some (.cont (Sum.inr .runB :: brB u₂)) := by
      unfold branchGroupSwitch
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hn1 : Sum.inr .haltC ∉ s := by simp [s, brSave, not_mem_brB_of_ne]
      have hn2 : Sum.inr .checkC ∉ s := by simp [s, brSave, not_mem_brB_of_ne]
      have hn3 : Sum.inr .eraseB ∉ s := by simp [s, brSave, not_mem_brB_of_ne]
      have hn4 : Sum.inr .toA ∉ s := by simp [s, brSave, not_mem_brB_of_ne]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn1]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn1)]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn2)]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn2]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn3)]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn3]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn4)]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn4]
      have hsuf : Sum.inr .toB ∉ brB u₂ := not_mem_brB_of_ne (fun _ => by simp) u₂
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, brSave, List.map_nil, List.nil_append,
          List.cons_append]
        exact replaceFirst_pair_right_head hsuf)]
      simp only [stepApply?, applyRuleFirst, Rule.ordinary, s, brSave, List.map_nil,
        List.nil_append, List.cons_append]
      have hrep := replaceFirst_singleton_unique (m := (Sum.inr BranchAux.toB : α ⊕ BranchAux α))
        (q := [Sum.inr .runB]) (u := []) (v := brB u₂) (by simp) hsuf
      simp only [List.nil_append, List.cons_append] at hrep
      rw [hrep]; rfl
    simpa [s] using step_append_of_some hsw
  | hsnoc u₁' a ih =>
    intro u₂ hu₁
    have hu₁' : WordOver alph u₁' := fun x hx => hu₁ x (List.mem_append_left [a] hx)
    have ha : a ∈ alph := hu₁ a (List.mem_append_right u₁' (List.mem_singleton_self a))
    let s := brSave (u₁' ++ [a]) ++ [Sum.inr .toB] ++ brB u₂
    have hstep : step (branchAlg alph C A B) s =
        .cont (brSave u₁' ++ [Sum.inr .toB] ++ brB (a :: u₂)) := by
      have hout : ∀ r ∈ branchGroupOut alph, applyRuleFirst r s = none :=
        branchGroupOut_none
          (by simp [s, not_mem_brSave_of_ne, not_mem_brB_of_ne])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brB_of_ne])
          (by simp [s, not_mem_brSave_of_ne, not_mem_brB_of_ne])
      unfold branchAlg
      rw [step_append_of_none hout]
      have hsw : stepApply? (branchGroupSwitch alph) s =
          some (.cont (brSave u₁' ++ [Sum.inr .toB] ++ brB (a :: u₂))) := by
        unfold branchGroupSwitch
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hn1 : Sum.inr .haltC ∉ s := by simp [s, not_mem_brSave_of_ne, not_mem_brB_of_ne]
        have hn2 : Sum.inr .checkC ∉ s := by simp [s, not_mem_brSave_of_ne, not_mem_brB_of_ne]
        have hn3 : Sum.inr .eraseB ∉ s := by simp [s, not_mem_brSave_of_ne, not_mem_brB_of_ne]
        have hn4 : Sum.inr .toA ∉ s := by simp [s, not_mem_brSave_of_ne, not_mem_brB_of_ne]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn1]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn1)]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn2)]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn2]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn3)]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn3]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn4)]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn4]
        rw [stepApply?_append]
        have hpre : Sum.inr .toB ∉ brSave u₁' := not_mem_brSave_of_ne (fun _ => by simp) u₁'
        have hsuf : Sum.inr .toB ∉ brB u₂ := not_mem_brB_of_ne (fun _ => by simp) u₂
        have hconv := stepApply?_convLeft
          (f := fun x => (Sum.inr (BranchAux.saveLetter x) : α ⊕ BranchAux α))
          (g := fun x => (Sum.inr (BranchAux.bLetter x) : α ⊕ BranchAux α))
          (fun _ _ h => by cases h; rfl) (m := Sum.inr .toB) (fun _ => by simp) ha hpre hsuf
        have hs_eq : s = brSave u₁' ++ [Sum.inr (.saveLetter a), Sum.inr .toB] ++ brB u₂ := by
          simp [s, brSave, List.map_append, List.append_assoc]
        rw [hs_eq, hconv]
        simp [brB, List.append_assoc]
      exact step_append_of_some hsw
    have hrest := ih (a :: u₂) hu₁'
    have hlen : (u₁' ++ [a]).length + 1 = (u₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using hrest)

private lemma branchAlg_haltA_sweep {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) :
    ∀ (v₁ v₂ : List α), WordOver alph v₁ →
      StepMulti (branchAlg alph C A B)
        (Sum.inr .runA :: brA v₁ ++ [Sum.inr .haltA] ++ brA v₂)
        (v₁.length + 1)
        (Sum.inr .convOut :: brA (v₁ ++ v₂)) := by
  intro v₁
  induction v₁ using list_rev_ind with
  | hnil =>
    intro v₂ _
    refine .single ?_
    let s := Sum.inr .runA :: brA [] ++ [Sum.inr .haltA] ++ brA v₂
    unfold branchAlg
    have hout : stepApply? (branchGroupOut alph) s =
        some (.cont (Sum.inr .convOut :: brA v₂)) := by
      unfold branchGroupOut
      simp only [List.append_assoc, List.cons_append, List.nil_append, stepApply?,
        applyRuleFirst, Rule.ordinary, s, brA, List.map_nil]
      have hrep := replaceFirst_pair_right_eq (x := (Sum.inr BranchAux.runA : α ⊕ BranchAux α))
        (m := Sum.inr .haltA) (q := [Sum.inr .convOut]) (u := []) (v := brA v₂)
        (by simp) (by simp) (not_mem_brA_of_ne (fun _ => by simp) v₂)
      simp only [List.nil_append, List.cons_append, brA] at hrep
      rw [hrep]; rfl
    simpa [s] using step_append_of_some hout
  | hsnoc v₁' a ih =>
    intro v₂ hv₁
    have hv₁' : WordOver alph v₁' := fun x hx => hv₁ x (List.mem_append_left [a] hx)
    have ha : a ∈ alph := hv₁ a (List.mem_append_right v₁' (List.mem_singleton_self a))
    let s := Sum.inr .runA :: brA (v₁' ++ [a]) ++ [Sum.inr .haltA] ++ brA v₂
    have hstep : step (branchAlg alph C A B) s =
        .cont (Sum.inr .runA :: brA v₁' ++ [Sum.inr .haltA] ++ brA (a :: v₂)) := by
      unfold branchAlg
      have hout : stepApply? (branchGroupOut alph) s =
          some (.cont (Sum.inr .runA :: brA v₁' ++ [Sum.inr .haltA] ++ brA (a :: v₂))) := by
        unfold branchGroupOut
        simp only [List.append_assoc, List.cons_append, List.nil_append, stepApply?]
        have hpre : Sum.inr .haltA ∉ Sum.inr .runA :: brA v₁' := by simp [not_mem_brA_of_ne]
        have hsuf : Sum.inr .haltA ∉ brA v₂ := not_mem_brA_of_ne (fun _ => by simp) v₂
        have hs_eq : s = (Sum.inr .runA :: brA v₁') ++
            [Sum.inr (.aLetter a), Sum.inr .haltA] ++ brA v₂ := by
          simp [s, brA, List.map_append, List.append_assoc]
        have hfirst : applyRuleFirst (Rule.ordinary [Sum.inr .runA, Sum.inr .haltA]
            [Sum.inr .convOut]) s = none := by
          rw [hs_eq]; exact replaceFirst_pair_right_ne (by simp) (by simp) hpre hsuf
        rw [hfirst, stepApply?_append]
        have hswap := stepApply?_swapLeft
          (f := fun x => (Sum.inr (BranchAux.aLetter x) : α ⊕ BranchAux α))
          (fun _ _ h => by cases h; rfl) (m := Sum.inr .haltA) (fun _ => by simp) ha hpre hsuf
        rw [hs_eq, hswap]
        simp [brA, List.append_assoc]
      exact step_append_of_some hout
    have hrest := ih (a :: v₂) hv₁'
    have hlen : (v₁' ++ [a]).length + 1 = (v₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using hrest)

private lemma branchAlg_haltB_sweep {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) :
    ∀ (v₁ v₂ : List α), WordOver alph v₁ →
      StepMulti (branchAlg alph C A B)
        (Sum.inr .runB :: brB v₁ ++ [Sum.inr .haltB] ++ brB v₂)
        (v₁.length + 1)
        (Sum.inr .convOut :: brB (v₁ ++ v₂)) := by
  intro v₁
  induction v₁ using list_rev_ind with
  | hnil =>
    intro v₂ _
    refine .single ?_
    let s := Sum.inr .runB :: brB [] ++ [Sum.inr .haltB] ++ brB v₂
    unfold branchAlg
    have hout : stepApply? (branchGroupOut alph) s =
        some (.cont (Sum.inr .convOut :: brB v₂)) := by
      unfold branchGroupOut
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hnA : Sum.inr .haltA ∉ s := by simp [s, brB]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA)]
      simp only [stepApply?, applyRuleFirst, Rule.ordinary, s, brB, List.map_nil]
      have hrep := replaceFirst_pair_right_eq (x := (Sum.inr BranchAux.runB : α ⊕ BranchAux α))
        (m := Sum.inr .haltB) (q := [Sum.inr .convOut]) (u := []) (v := brB v₂)
        (by simp) (by simp) (not_mem_brB_of_ne (fun _ => by simp) v₂)
      simp only [List.nil_append, brB] at hrep
      simp only [List.cons_append, List.nil_append] at hrep ⊢
      rw [hrep]; rfl
    simpa [s] using step_append_of_some hout
  | hsnoc v₁' a ih =>
    intro v₂ hv₁
    have hv₁' : WordOver alph v₁' := fun x hx => hv₁ x (List.mem_append_left [a] hx)
    have ha : a ∈ alph := hv₁ a (List.mem_append_right v₁' (List.mem_singleton_self a))
    let s := Sum.inr .runB :: brB (v₁' ++ [a]) ++ [Sum.inr .haltB] ++ brB v₂
    have hstep : step (branchAlg alph C A B) s =
        .cont (Sum.inr .runB :: brB v₁' ++ [Sum.inr .haltB] ++ brB (a :: v₂)) := by
      unfold branchAlg
      have hout : stepApply? (branchGroupOut alph) s =
          some (.cont (Sum.inr .runB :: brB v₁' ++ [Sum.inr .haltB] ++ brB (a :: v₂))) := by
        unfold branchGroupOut
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hnA : Sum.inr .haltA ∉ s := by simp [s, not_mem_brB_of_ne]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA)]
        rw [stepApply?]
        have hpre : Sum.inr .haltB ∉ Sum.inr .runB :: brB v₁' := by simp [not_mem_brB_of_ne]
        have hsuf : Sum.inr .haltB ∉ brB v₂ := not_mem_brB_of_ne (fun _ => by simp) v₂
        have hs_eq : s = (Sum.inr .runB :: brB v₁') ++
            [Sum.inr (.bLetter a), Sum.inr .haltB] ++ brB v₂ := by
          simp [s, brB, List.map_append, List.append_assoc]
        have hfirst : applyRuleFirst (Rule.ordinary [Sum.inr .runB, Sum.inr .haltB]
            [Sum.inr .convOut]) s = none := by
          rw [hs_eq]; exact replaceFirst_pair_right_ne (by simp) (by simp) hpre hsuf
        rw [hfirst, stepApply?_append]
        have hswap := stepApply?_swapLeft
          (f := fun x => (Sum.inr (BranchAux.bLetter x) : α ⊕ BranchAux α))
          (fun _ _ h => by cases h; rfl) (m := Sum.inr .haltB) (fun _ => by simp) ha hpre hsuf
        rw [hs_eq, hswap]
        simp [brB, List.append_assoc]
      exact step_append_of_some hout
    have hrest := ih (a :: v₂) hv₁'
    have hlen : (v₁' ++ [a]).length + 1 = (v₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using hrest)

private lemma branchAlg_convOutA_loop {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) :
    ∀ (v₁ v₂ : List α), WordOver alph v₂ →
      EvaluatesTo (branchAlg alph C A B)
        (v₁.map Sum.inl ++ [Sum.inr .convOut] ++ brA v₂)
        (v₂.length + 1)
        ((v₁ ++ v₂).map Sum.inl) := by
  intro v₁ v₂
  induction v₂ generalizing v₁ with
  | nil =>
    intro _
    refine .stop ?_
    let s := v₁.map Sum.inl ++ [Sum.inr .convOut] ++ brA []
    unfold branchAlg
    have hout : stepApply? (branchGroupOut alph) s = some (.stop (v₁.map Sum.inl)) := by
      unfold branchGroupOut
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hnA : Sum.inr .haltA ∉ s := by simp [s, brA, not_mem_map_inl_br]
      have hnB : Sum.inr .haltB ∉ s := by simp [s, brA, not_mem_map_inl_br]
      have hpre : (Sum.inr BranchAux.convOut : α ⊕ BranchAux α) ∉ v₁.map Sum.inl := not_mem_map_inl_br _ _
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA)]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnB]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnB)]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, brA, List.map_nil, List.append_nil]
        exact replaceFirst_pair_left_end hpre)]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, brA, List.map_nil, List.append_nil]
        exact replaceFirst_pair_left_end hpre)]
      simp only [stepApply?, applyRuleFirst, Rule.final, s, brA, List.map_nil, List.append_nil]
      have hrep := replaceFirst_singleton_unique (m := (Sum.inr BranchAux.convOut : α ⊕ BranchAux α))
        (q := []) (u := v₁.map Sum.inl) (v := []) hpre (by simp)
      simp only [List.append_nil] at hrep
      rw [hrep]; rfl
    simpa [s, List.append_nil] using step_append_of_some hout
  | cons a v₂' ih =>
    intro hv₂
    have ha : a ∈ alph := hv₂ a (List.mem_cons_self ..)
    have hv₂' : WordOver alph v₂' := fun x hx => hv₂ x (List.mem_cons_of_mem a hx)
    let s := v₁.map Sum.inl ++ [Sum.inr .convOut] ++ brA (a :: v₂')
    have hstep : step (branchAlg alph C A B) s =
        .cont ((v₁ ++ [a]).map Sum.inl ++ [Sum.inr .convOut] ++ brA v₂') := by
      unfold branchAlg
      have hout : stepApply? (branchGroupOut alph) s =
          some (.cont ((v₁ ++ [a]).map Sum.inl ++ [Sum.inr .convOut] ++ brA v₂')) := by
        unfold branchGroupOut
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hnA : Sum.inr .haltA ∉ s := by simp [s, not_mem_map_inl_br, not_mem_brA_of_ne]
        have hnB : Sum.inr .haltB ∉ s := by simp [s, not_mem_map_inl_br, not_mem_brA_of_ne]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA)]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnB]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnB)]
        rw [stepApply?_append]
        have hpre : (Sum.inr BranchAux.convOut : α ⊕ BranchAux α) ∉ v₁.map Sum.inl := not_mem_map_inl_br _ _
        have hsuf : Sum.inr .convOut ∉ brA v₂' := not_mem_brA_of_ne (fun _ => by simp) v₂'
        have hconv := stepApply?_convRight
          (f := fun x => (Sum.inr (BranchAux.aLetter x) : α ⊕ BranchAux α))
          (g := Sum.inl) (fun _ _ h => by cases h; rfl) (m := Sum.inr .convOut)
          (fun _ => by simp) ha hpre hsuf
        have hs_eq : s = v₁.map Sum.inl ++ [Sum.inr .convOut, Sum.inr (.aLetter a)] ++ brA v₂' := by
          simp [s, brA, List.append_assoc]
        rw [hs_eq, hconv]
        simp [List.map_append, List.append_assoc]
      exact step_append_of_some hout
    exact EvaluatesTo.cont hstep (by simpa [List.append_assoc] using ih (v₁ ++ [a]) hv₂')

private lemma branchAlg_convOutB_loop {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) :
    ∀ (v₁ v₂ : List α), WordOver alph v₂ →
      EvaluatesTo (branchAlg alph C A B)
        (v₁.map Sum.inl ++ [Sum.inr .convOut] ++ brB v₂)
        (v₂.length + 1)
        ((v₁ ++ v₂).map Sum.inl) := by
  intro v₁ v₂
  induction v₂ generalizing v₁ with
  | nil =>
    intro _
    refine .stop ?_
    let s := v₁.map Sum.inl ++ [Sum.inr .convOut] ++ brB []
    unfold branchAlg
    have hout : stepApply? (branchGroupOut alph) s = some (.stop (v₁.map Sum.inl)) := by
      unfold branchGroupOut
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hnA : Sum.inr .haltA ∉ s := by simp [s, brB, not_mem_map_inl_br]
      have hnB : Sum.inr .haltB ∉ s := by simp [s, brB, not_mem_map_inl_br]
      have hpre : (Sum.inr BranchAux.convOut : α ⊕ BranchAux α) ∉ v₁.map Sum.inl := not_mem_map_inl_br _ _
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA)]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnB]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnB)]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, brB, List.map_nil, List.append_nil]
        exact replaceFirst_pair_left_end hpre)]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, brB, List.map_nil, List.append_nil]
        exact replaceFirst_pair_left_end hpre)]
      simp only [stepApply?, applyRuleFirst, Rule.final, s, brB, List.map_nil, List.append_nil]
      have hrep := replaceFirst_singleton_unique (m := (Sum.inr BranchAux.convOut : α ⊕ BranchAux α))
        (q := []) (u := v₁.map Sum.inl) (v := []) hpre (by simp)
      simp only [List.append_nil] at hrep
      rw [hrep]; rfl
    simpa [s, List.append_nil] using step_append_of_some hout
  | cons a v₂' ih =>
    intro hv₂
    have ha : a ∈ alph := hv₂ a (List.mem_cons_self ..)
    have hv₂' : WordOver alph v₂' := fun x hx => hv₂ x (List.mem_cons_of_mem a hx)
    let s := v₁.map Sum.inl ++ [Sum.inr .convOut] ++ brB (a :: v₂')
    have hstep : step (branchAlg alph C A B) s =
        .cont ((v₁ ++ [a]).map Sum.inl ++ [Sum.inr .convOut] ++ brB v₂') := by
      unfold branchAlg
      have hout : stepApply? (branchGroupOut alph) s =
          some (.cont ((v₁ ++ [a]).map Sum.inl ++ [Sum.inr .convOut] ++ brB v₂')) := by
        unfold branchGroupOut
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hnA : Sum.inr .haltA ∉ s := by simp [s, not_mem_map_inl_br, not_mem_brB_of_ne]
        have hnB : Sum.inr .haltB ∉ s := by simp [s, not_mem_map_inl_br, not_mem_brB_of_ne]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA)]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnB]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnB)]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (m := Sum.inr (.aLetter x))
            (by simp [Rule.ordinary]) (by simp [s, not_mem_map_inl_br, not_mem_brB_of_ne]))]
        rw [stepApply?_append]
        have hpre : (Sum.inr BranchAux.convOut : α ⊕ BranchAux α) ∉ v₁.map Sum.inl := not_mem_map_inl_br _ _
        have hsuf : Sum.inr .convOut ∉ brB v₂' := not_mem_brB_of_ne (fun _ => by simp) v₂'
        have hconv := stepApply?_convRight
          (f := fun x => (Sum.inr (BranchAux.bLetter x) : α ⊕ BranchAux α))
          (g := Sum.inl) (fun _ _ h => by cases h; rfl) (m := Sum.inr .convOut)
          (fun _ => by simp) ha hpre hsuf
        have hs_eq : s = v₁.map Sum.inl ++ [Sum.inr .convOut, Sum.inr (.bLetter a)] ++ brB v₂' := by
          simp [s, brB, List.append_assoc]
        rw [hs_eq, hconv]
        simp [List.map_append, List.append_assoc]
      exact step_append_of_some hout
    exact EvaluatesTo.cont hstep (by simpa [List.append_assoc] using ih (v₁ ++ [a]) hv₂')

/-! #### Simulation of `A`, `B`, and `C` inside `branchAlg` -/

private lemma branchAlg_simA_step_cont {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) {u u' : List α} (hs : step A u = .cont u') :
    step (branchAlg alph C A B) (Sum.inr .runA :: brA u) = .cont (Sum.inr .runA :: brA u') := by
  have happ : stepApply? A u = some (.cont u') := by
    unfold step at hs; cases h : stepApply? A u with
    | none => simp [h] at hs
    | some _ => rw [h] at hs; cases hs; rfl
  let s := Sum.inr .runA :: brA u
  unfold branchAlg
  rw [step_append_of_none (branchGroupOut_none (by simp [not_mem_brA_of_ne])
        (by simp [not_mem_brA_of_ne]) (by simp [not_mem_brA_of_ne]))]
  rw [step_append_of_none (branchGroupSwitch_none (by simp [not_mem_brA_of_ne])
        (by simp [not_mem_brA_of_ne]) (by simp [not_mem_brA_of_ne])
        (by simp [not_mem_brA_of_ne]) (by simp [not_mem_brA_of_ne]))]
  rw [step_append_of_none (branchGroupDup_none (fun _ => by simp [not_mem_brA_of_ne])
        (by simp [not_mem_brA_of_ne]))]
  have hA := stepApply?_encAlg (enc := fun a => (Sum.inr (BranchAux.aLetter a) : α ⊕ BranchAux α))
    (fun _ _ h => by cases h; rfl) (runM := Sum.inr .runA) (haltM := Sum.inr .haltA)
    (fun _ => by simp) A u
  rw [happ] at hA; dsimp only at hA
  have hg : stepApply? (branchGroupA A) s = some (.cont (Sum.inr .runA :: brA u')) := by
    unfold branchGroupA; rw [stepApply?_append]; dsimp only [s, brA]; rw [hA]
  exact step_append_of_some hg

private lemma branchAlg_simA_stop_halts {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) (hA_alg : AlgOver alph A)
    {u v : List α} (hu : WordOver alph u) (hs : step A u = .stop v) :
    ∃ k, EvaluatesTo (branchAlg alph C A B) (Sum.inr .runA :: brA u) k (v.map Sum.inl) := by
  have hv := wordOver_of_step_stop hA_alg hu hs
  let s := Sum.inr .runA :: brA u
  have hA := stepApply?_encAlg (enc := fun a => (Sum.inr (BranchAux.aLetter a) : α ⊕ BranchAux α))
    (fun _ _ h => by cases h; rfl) (runM := Sum.inr .runA) (haltM := Sum.inr .haltA)
    (fun _ => by simp) A u
  unfold step at hs
  cases happ : stepApply? A u with
  | none =>
    simp only [happ, Option.getD_none, StepResult.stop.injEq] at hs; subst hs
    rw [happ] at hA; dsimp only at hA
    have hstep : step (branchAlg alph C A B) s = .cont (Sum.inr .convOut :: brA u) := by
      unfold branchAlg
      rw [step_append_of_none (branchGroupOut_none (by simp [s, not_mem_brA_of_ne])
            (by simp [s, not_mem_brA_of_ne]) (by simp [s, not_mem_brA_of_ne]))]
      rw [step_append_of_none (branchGroupSwitch_none (by simp [s, not_mem_brA_of_ne])
            (by simp [s, not_mem_brA_of_ne]) (by simp [s, not_mem_brA_of_ne])
            (by simp [s, not_mem_brA_of_ne]) (by simp [s, not_mem_brA_of_ne]))]
      rw [step_append_of_none (branchGroupDup_none (fun _ => by simp [s, not_mem_brA_of_ne])
            (by simp [s, not_mem_brA_of_ne]))]
      have hg : stepApply? (branchGroupA A) s = some (.cont (Sum.inr .convOut :: brA u)) := by
        unfold branchGroupA; rw [stepApply?_append]; dsimp only [s, brA]; rw [hA]
        simp only [stepApply?, applyRuleFirst, Rule.ordinary]
        have hrep := replaceFirst_singleton_unique (m := (Sum.inr BranchAux.runA : α ⊕ BranchAux α))
          (q := [Sum.inr .convOut]) (u := []) (v := brA u) (by simp)
          (not_mem_brA_of_ne (fun _ => by simp) u)
        simp only [List.nil_append, List.cons_append, brA] at hrep
        rw [hrep]; rfl
      exact step_append_of_some hg
    exact ⟨_, .cont hstep (by simpa using branchAlg_convOutA_loop alph C A B [] u hu)⟩
  | some res =>
    rw [happ] at hs; cases hs; rw [happ] at hA
    obtain ⟨v₁, v₂, hv_eq, hA_eq⟩ := hA
    have hv₁ := (wordOver_append.mp (hv_eq ▸ hv)).1
    have hstep : step (branchAlg alph C A B) s =
        .cont (Sum.inr .runA :: brA v₁ ++ [Sum.inr .haltA] ++ brA v₂) := by
      unfold branchAlg
      rw [step_append_of_none (branchGroupOut_none (by simp [s, not_mem_brA_of_ne])
            (by simp [s, not_mem_brA_of_ne]) (by simp [s, not_mem_brA_of_ne]))]
      rw [step_append_of_none (branchGroupSwitch_none (by simp [s, not_mem_brA_of_ne])
            (by simp [s, not_mem_brA_of_ne]) (by simp [s, not_mem_brA_of_ne])
            (by simp [s, not_mem_brA_of_ne]) (by simp [s, not_mem_brA_of_ne]))]
      rw [step_append_of_none (branchGroupDup_none (fun _ => by simp [s, not_mem_brA_of_ne])
            (by simp [s, not_mem_brA_of_ne]))]
      have hg : stepApply? (branchGroupA A) s =
          some (.cont (Sum.inr .runA :: brA v₁ ++ [Sum.inr .haltA] ++ brA v₂)) := by
        unfold branchGroupA; rw [stepApply?_append]; dsimp only [s, brA]; rw [hA_eq]
      exact step_append_of_some hg
    have hsw := branchAlg_haltA_sweep alph C A B v₁ v₂ hv₁
    rw [← hv_eq] at hsw
    have hout : EvaluatesTo (branchAlg alph C A B) (Sum.inr .convOut :: brA v)
        (v.length + 1) (v.map Sum.inl) := by
      simpa using branchAlg_convOutA_loop alph C A B [] v hv
    exact ⟨_, evaluatesTo_of_stepMulti ((StepMulti.single hstep).trans hsw) hout⟩

private lemma branchAlg_simB_step_cont {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) {u u' : List α} (hs : step B u = .cont u') :
    step (branchAlg alph C A B) (Sum.inr .runB :: brB u) = .cont (Sum.inr .runB :: brB u') := by
  have happ : stepApply? B u = some (.cont u') := by
    unfold step at hs; cases h : stepApply? B u with
    | none => simp [h] at hs
    | some _ => rw [h] at hs; cases hs; rfl
  let s := Sum.inr .runB :: brB u
  unfold branchAlg
  rw [step_append_of_none (branchGroupOut_none (by simp [not_mem_brB_of_ne])
        (by simp [not_mem_brB_of_ne]) (by simp [not_mem_brB_of_ne]))]
  rw [step_append_of_none (branchGroupSwitch_none (by simp [not_mem_brB_of_ne])
        (by simp [not_mem_brB_of_ne]) (by simp [not_mem_brB_of_ne])
        (by simp [not_mem_brB_of_ne]) (by simp [not_mem_brB_of_ne]))]
  rw [step_append_of_none (branchGroupDup_none (fun _ => by simp [not_mem_brB_of_ne])
        (by simp [not_mem_brB_of_ne]))]
  rw [step_append_of_none (branchGroupA_none (by simp [not_mem_brB_of_ne])
        (fun _ => by simp [not_mem_brB_of_ne]))]
  have hB := stepApply?_encAlg (enc := fun a => (Sum.inr (BranchAux.bLetter a) : α ⊕ BranchAux α))
    (fun _ _ h => by cases h; rfl) (runM := Sum.inr .runB) (haltM := Sum.inr .haltB)
    (fun _ => by simp) B u
  rw [happ] at hB; dsimp only at hB
  have hg : stepApply? (branchGroupB B) s = some (.cont (Sum.inr .runB :: brB u')) := by
    unfold branchGroupB; rw [stepApply?_append]; dsimp only [s, brB]; rw [hB]
  exact step_append_of_some hg

private lemma branchAlg_simB_stop_halts {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) (hB_alg : AlgOver alph B)
    {u v : List α} (hu : WordOver alph u) (hs : step B u = .stop v) :
    ∃ k, EvaluatesTo (branchAlg alph C A B) (Sum.inr .runB :: brB u) k (v.map Sum.inl) := by
  have hv := wordOver_of_step_stop hB_alg hu hs
  let s := Sum.inr .runB :: brB u
  have hB := stepApply?_encAlg (enc := fun a => (Sum.inr (BranchAux.bLetter a) : α ⊕ BranchAux α))
    (fun _ _ h => by cases h; rfl) (runM := Sum.inr .runB) (haltM := Sum.inr .haltB)
    (fun _ => by simp) B u
  unfold step at hs
  cases happ : stepApply? B u with
  | none =>
    simp only [happ, Option.getD_none, StepResult.stop.injEq] at hs; subst hs
    rw [happ] at hB; dsimp only at hB
    have hstep : step (branchAlg alph C A B) s = .cont (Sum.inr .convOut :: brB u) := by
      unfold branchAlg
      rw [step_append_of_none (branchGroupOut_none (by simp [s, not_mem_brB_of_ne])
            (by simp [s, not_mem_brB_of_ne]) (by simp [s, not_mem_brB_of_ne]))]
      rw [step_append_of_none (branchGroupSwitch_none (by simp [s, not_mem_brB_of_ne])
            (by simp [s, not_mem_brB_of_ne]) (by simp [s, not_mem_brB_of_ne])
            (by simp [s, not_mem_brB_of_ne]) (by simp [s, not_mem_brB_of_ne]))]
      rw [step_append_of_none (branchGroupDup_none (fun _ => by simp [s, not_mem_brB_of_ne])
            (by simp [s, not_mem_brB_of_ne]))]
      rw [step_append_of_none (branchGroupA_none (by simp [s, not_mem_brB_of_ne])
            (fun _ => by simp [s, not_mem_brB_of_ne]))]
      have hg : stepApply? (branchGroupB B) s = some (.cont (Sum.inr .convOut :: brB u)) := by
        unfold branchGroupB; rw [stepApply?_append]; dsimp only [s, brB]; rw [hB]
        simp only [stepApply?, applyRuleFirst, Rule.ordinary]
        have hrep := replaceFirst_singleton_unique (m := (Sum.inr BranchAux.runB : α ⊕ BranchAux α))
          (q := [Sum.inr .convOut]) (u := []) (v := brB u) (by simp)
          (not_mem_brB_of_ne (fun _ => by simp) u)
        simp only [List.nil_append, List.cons_append, brB] at hrep
        rw [hrep]; rfl
      exact step_append_of_some hg
    exact ⟨_, .cont hstep (by simpa using branchAlg_convOutB_loop alph C A B [] u hu)⟩
  | some res =>
    rw [happ] at hs; cases hs; rw [happ] at hB
    obtain ⟨v₁, v₂, hv_eq, hB_eq⟩ := hB
    have hv₁ := (wordOver_append.mp (hv_eq ▸ hv)).1
    have hstep : step (branchAlg alph C A B) s =
        .cont (Sum.inr .runB :: brB v₁ ++ [Sum.inr .haltB] ++ brB v₂) := by
      unfold branchAlg
      rw [step_append_of_none (branchGroupOut_none (by simp [s, not_mem_brB_of_ne])
            (by simp [s, not_mem_brB_of_ne]) (by simp [s, not_mem_brB_of_ne]))]
      rw [step_append_of_none (branchGroupSwitch_none (by simp [s, not_mem_brB_of_ne])
            (by simp [s, not_mem_brB_of_ne]) (by simp [s, not_mem_brB_of_ne])
            (by simp [s, not_mem_brB_of_ne]) (by simp [s, not_mem_brB_of_ne]))]
      rw [step_append_of_none (branchGroupDup_none (fun _ => by simp [s, not_mem_brB_of_ne])
            (by simp [s, not_mem_brB_of_ne]))]
      rw [step_append_of_none (branchGroupA_none (by simp [s, not_mem_brB_of_ne])
            (fun _ => by simp [s, not_mem_brB_of_ne]))]
      have hg : stepApply? (branchGroupB B) s =
          some (.cont (Sum.inr .runB :: brB v₁ ++ [Sum.inr .haltB] ++ brB v₂)) := by
        unfold branchGroupB; rw [stepApply?_append]; dsimp only [s, brB]; rw [hB_eq]
      exact step_append_of_some hg
    have hsw := branchAlg_haltB_sweep alph C A B v₁ v₂ hv₁
    rw [← hv_eq] at hsw
    have hout : EvaluatesTo (branchAlg alph C A B) (Sum.inr .convOut :: brB v)
        (v.length + 1) (v.map Sum.inl) := by
      simpa using branchAlg_convOutB_loop alph C A B [] v hv
    exact ⟨_, evaluatesTo_of_stepMulti ((StepMulti.single hstep).trans hsw) hout⟩

private lemma branchAlg_simC_step_cont {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) (w : List α) {u u' : List α}
    (hs : step C u = .cont u') :
    step (branchAlg alph C A B) (brSave w ++ [Sum.inr .runC] ++ brC u) =
      .cont (brSave w ++ [Sum.inr .runC] ++ brC u') := by
  have happ : stepApply? C u = some (.cont u') := by
    unfold step at hs; cases h : stepApply? C u with
    | none => simp [h] at hs
    | some _ => rw [h] at hs; cases hs; rfl
  let s := brSave w ++ [Sum.inr .runC] ++ brC u
  unfold branchAlg
  rw [step_append_of_none (branchGroupOut_none
        (by simp [not_mem_brSave_of_ne, not_mem_brC_of_ne])
        (by simp [not_mem_brSave_of_ne, not_mem_brC_of_ne])
        (by simp [not_mem_brSave_of_ne, not_mem_brC_of_ne]))]
  rw [step_append_of_none (branchGroupSwitch_none
        (by simp [not_mem_brSave_of_ne, not_mem_brC_of_ne])
        (by simp [not_mem_brSave_of_ne, not_mem_brC_of_ne])
        (by simp [not_mem_brSave_of_ne, not_mem_brC_of_ne])
        (by simp [not_mem_brSave_of_ne, not_mem_brC_of_ne])
        (by simp [not_mem_brSave_of_ne, not_mem_brC_of_ne]))]
  rw [step_append_of_none (branchGroupDup_none
        (fun _ => by simp [not_mem_brSave_of_ne, not_mem_brC_of_ne])
        (by simp [not_mem_brSave_of_ne, not_mem_brC_of_ne]))]
  rw [step_append_of_none (branchGroupA_none
        (by simp [not_mem_brSave_of_ne, not_mem_brC_of_ne])
        (fun _ => by simp [not_mem_brSave_of_ne, not_mem_brC_of_ne]))]
  rw [step_append_of_none (branchGroupB_none
        (by simp [not_mem_brSave_of_ne, not_mem_brC_of_ne])
        (fun _ => by simp [not_mem_brSave_of_ne, not_mem_brC_of_ne]))]
  have hC := stepApply?_encAlg_frame
    (enc := fun a => (Sum.inr (BranchAux.cLetter a) : α ⊕ BranchAux α))
    (fun _ _ h => by cases h; rfl) (runM := Sum.inr .runC) (haltM := Sum.inr .haltC)
    (fun _ => by simp) (pref := brSave w) (suff := [])
    (not_mem_brSave_of_ne (fun _ => by simp) w) (fun _ => not_mem_brSave_of_ne (fun _ => by simp) w)
    (by simp) (fun _ => by simp) C u
  rw [happ] at hC; dsimp only at hC
  have hg : stepApply? (branchGroupC C) s =
      some (.cont (brSave w ++ [Sum.inr .runC] ++ brC u')) := by
    unfold branchGroupC; rw [stepApply?_append]
    have hs_eq : s = brSave w ++ (Sum.inr .runC :: brC u) ++ [] := by simp [s, List.append_assoc]
    rw [hs_eq]; dsimp only [brC] at hC ⊢; rw [hC]
    simp [List.append_assoc]
  exact step_append_of_some hg

private lemma branchAlg_simC_stop_to_checkC {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) (hC_alg : AlgOver alph C)
    (w : List α) {u r : List α} (hu : WordOver alph u) (hs : step C u = .stop r) :
    ∃ k, 0 < k ∧ StepMulti (branchAlg alph C A B)
      (brSave w ++ [Sum.inr .runC] ++ brC u) k
      (brSave w ++ [Sum.inr .checkC] ++ brC r) := by
  have hr := wordOver_of_step_stop hC_alg hu hs
  let s := brSave w ++ [Sum.inr .runC] ++ brC u
  have hC := stepApply?_encAlg_frame
    (enc := fun a => (Sum.inr (BranchAux.cLetter a) : α ⊕ BranchAux α))
    (fun _ _ h => by cases h; rfl) (runM := Sum.inr .runC) (haltM := Sum.inr .haltC)
    (fun _ => by simp) (pref := brSave w) (suff := [])
    (not_mem_brSave_of_ne (fun _ => by simp) w) (fun _ => not_mem_brSave_of_ne (fun _ => by simp) w)
    (by simp) (fun _ => by simp) C u
  unfold step at hs
  cases happ : stepApply? C u with
  | none =>
    simp only [happ, Option.getD_none, StepResult.stop.injEq] at hs; subst hs
    rw [happ] at hC; dsimp only at hC
    have hstep : step (branchAlg alph C A B) s = .cont (brSave w ++ [Sum.inr .checkC] ++ brC u) := by
      unfold branchAlg
      rw [step_append_of_none (branchGroupOut_none
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne]))]
      rw [step_append_of_none (branchGroupSwitch_none
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne]))]
      rw [step_append_of_none (branchGroupDup_none
            (fun _ => by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne]))]
      rw [step_append_of_none (branchGroupA_none
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (fun _ => by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne]))]
      rw [step_append_of_none (branchGroupB_none
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (fun _ => by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne]))]
      have hg : stepApply? (branchGroupC C) s =
          some (.cont (brSave w ++ [Sum.inr .checkC] ++ brC u)) := by
        unfold branchGroupC; rw [stepApply?_append]
        have hs_eq : s = brSave w ++ (Sum.inr .runC :: brC u) ++ [] := by
          simp [s, List.append_assoc]
        rw [hs_eq]; dsimp only [brC] at hC ⊢; rw [hC]
        simp only [stepApply?, applyRuleFirst, Rule.ordinary, List.append_nil]
        have hrep := replaceFirst_singleton_unique (m := (Sum.inr BranchAux.runC : α ⊕ BranchAux α))
          (q := [Sum.inr .checkC]) (u := brSave w) (v := brC u)
          (not_mem_brSave_of_ne (fun _ => by simp) w) (not_mem_brC_of_ne (fun _ => by simp) u)
        simp only [List.append_assoc, List.cons_append, List.nil_append, brC] at hrep ⊢
        rw [hrep]; rfl
      exact step_append_of_some hg
    exact ⟨1, by omega, StepMulti.single hstep⟩
  | some res =>
    rw [happ] at hs; cases hs; rw [happ] at hC
    obtain ⟨r₁, r₂, hr_eq, hC_eq⟩ := hC
    have hr₁ := (wordOver_append.mp (hr_eq ▸ hr)).1
    have hstep : step (branchAlg alph C A B) s =
        .cont (brSave w ++ [Sum.inr .runC] ++ brC r₁ ++ [Sum.inr .haltC] ++ brC r₂) := by
      unfold branchAlg
      rw [step_append_of_none (branchGroupOut_none
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne]))]
      rw [step_append_of_none (branchGroupSwitch_none
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne]))]
      rw [step_append_of_none (branchGroupDup_none
            (fun _ => by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne]))]
      rw [step_append_of_none (branchGroupA_none
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (fun _ => by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne]))]
      rw [step_append_of_none (branchGroupB_none
            (by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne])
            (fun _ => by simp [s, not_mem_brSave_of_ne, not_mem_brC_of_ne]))]
      have hg : stepApply? (branchGroupC C) s =
          some (.cont (brSave w ++ [Sum.inr .runC] ++ brC r₁ ++ [Sum.inr .haltC] ++ brC r₂)) := by
        unfold branchGroupC; rw [stepApply?_append]
        have hs_eq : s = brSave w ++ (Sum.inr .runC :: brC u) ++ [] := by
          simp [s, List.append_assoc]
        rw [hs_eq]; dsimp only [brC] at hC_eq ⊢; rw [hC_eq]
        simp [List.append_assoc]
      exact step_append_of_some hg
    have hsw := branchAlg_haltC_sweep alph C A B w r₁ r₂ hr₁
    rw [← hr_eq] at hsw
    exact ⟨_, by omega, (StepMulti.single hstep).trans hsw⟩

private lemma branchAlg_simA_forward {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) (hA_alg : AlgOver alph A)
    {u v : List α} {n : ℕ} (hu : WordOver alph u) (he : EvaluatesTo A u n v) :
    Computes (branchAlg alph C A B) (Sum.inr .runA :: brA u) (v.map Sum.inl) := by
  induction he with
  | stop hs => exact branchAlg_simA_stop_halts alph C A B hA_alg hu hs
  | cont hs _ ih =>
    obtain ⟨k, hk⟩ := ih (wordOver_of_step_cont hA_alg hu hs)
    exact ⟨k + 1, .cont (branchAlg_simA_step_cont alph C A B hs) hk⟩

private lemma branchAlg_simB_forward {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) (hB_alg : AlgOver alph B)
    {u v : List α} {n : ℕ} (hu : WordOver alph u) (he : EvaluatesTo B u n v) :
    Computes (branchAlg alph C A B) (Sum.inr .runB :: brB u) (v.map Sum.inl) := by
  induction he with
  | stop hs => exact branchAlg_simB_stop_halts alph C A B hB_alg hu hs
  | cont hs _ ih =>
    obtain ⟨k, hk⟩ := ih (wordOver_of_step_cont hB_alg hu hs)
    exact ⟨k + 1, .cont (branchAlg_simB_step_cont alph C A B hs) hk⟩

private lemma branchAlg_simC_forward {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) (hC_alg : AlgOver alph C) (w : List α)
    {u r : List α} {n : ℕ} (hu : WordOver alph u) (he : EvaluatesTo C u n r) :
    ∃ k, StepMulti (branchAlg alph C A B)
      (brSave w ++ [Sum.inr .runC] ++ brC u) k
      (brSave w ++ [Sum.inr .checkC] ++ brC r) := by
  induction he with
  | stop hs =>
    obtain ⟨k, _, hm⟩ := branchAlg_simC_stop_to_checkC alph C A B hC_alg w hu hs
    exact ⟨k, hm⟩
  | cont hs _ ih =>
    obtain ⟨k, hm⟩ := ih (wordOver_of_step_cont hC_alg hu hs)
    exact ⟨k + 1, .cons (branchAlg_simC_step_cont alph C A B w hs) hm⟩

private lemma branchAlg_simA_backward {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) (hA_alg : AlgOver alph A) (m : ℕ) :
    ∀ {u : List α} {out : List (α ⊕ BranchAux α)}, WordOver alph u →
      EvaluatesTo (branchAlg alph C A B) (Sum.inr .runA :: brA u) m out →
      ∃ v, out = v.map Sum.inl ∧ Computes A u v := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u out hu he
    cases hs : step A u with
    | stop v =>
      obtain ⟨k, hk⟩ := branchAlg_simA_stop_halts alph C A B hA_alg hu hs
      exact ⟨v, (evaluatesTo_deterministic he hk).2, ⟨1, .stop hs⟩⟩
    | cont u' =>
      have hstep := branchAlg_simA_step_cont alph C A B hs
      cases he with
      | stop hstop => rw [hstep] at hstop; cases hstop
      | cont hcont hrest =>
        rw [hstep] at hcont; cases hcont
        obtain ⟨v, hout, n, hn⟩ := ih _ (Nat.lt_succ_self _) (wordOver_of_step_cont hA_alg hu hs) hrest
        exact ⟨v, hout, ⟨n + 1, .cont hs hn⟩⟩

private lemma branchAlg_simB_backward {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α) (hB_alg : AlgOver alph B) (m : ℕ) :
    ∀ {u : List α} {out : List (α ⊕ BranchAux α)}, WordOver alph u →
      EvaluatesTo (branchAlg alph C A B) (Sum.inr .runB :: brB u) m out →
      ∃ v, out = v.map Sum.inl ∧ Computes B u v := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u out hu he
    cases hs : step B u with
    | stop v =>
      obtain ⟨k, hk⟩ := branchAlg_simB_stop_halts alph C A B hB_alg hu hs
      exact ⟨v, (evaluatesTo_deterministic he hk).2, ⟨1, .stop hs⟩⟩
    | cont u' =>
      have hstep := branchAlg_simB_step_cont alph C A B hs
      cases he with
      | stop hstop => rw [hstep] at hstop; cases hstop
      | cont hcont hrest =>
        rw [hstep] at hcont; cases hcont
        obtain ⟨v, hout, n, hn⟩ := ih _ (Nat.lt_succ_self _) (wordOver_of_step_cont hB_alg hu hs) hrest
        exact ⟨v, hout, ⟨n + 1, .cont hs hn⟩⟩

private lemma branchAlg_simC_backward {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α)
    (hC_alg : AlgOver alph C) (hA_alg : AlgOver alph A) (hB_alg : AlgOver alph B)
    {w : List α} (hw : WordOver alph w) (m : ℕ) :
    ∀ {u : List α} {out : List (α ⊕ BranchAux α)}, WordOver alph u →
      EvaluatesTo (branchAlg alph C A B) (brSave w ++ [Sum.inr .runC] ++ brC u) m out →
      ∃ v, out = v.map Sum.inl ∧
        ((Computes C u [] ∧ Computes A w v) ∨
         (∃ r, r ≠ [] ∧ Computes C u r ∧ Computes B w v)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u out hu he
    cases hs : step C u with
    | stop r =>
      have hr := wordOver_of_step_stop hC_alg hu hs
      obtain ⟨k, _, hm⟩ := branchAlg_simC_stop_to_checkC alph C A B hC_alg w hu hs
      obtain ⟨_, he_chk⟩ := evaluatesTo_of_stepMulti_inv hm he
      cases r with
      | nil =>
        have h1 := StepMulti.single (branchAlg_checkC_nil alph C A B w)
        have h2 : StepMulti (branchAlg alph C A B) (brSave w ++ [Sum.inr .toA]) (w.length + 1)
            (Sum.inr .runA :: brA w) := by
          simpa [brA] using branchAlg_toA_loop alph C A B w [] hw
        have he_chk' : EvaluatesTo (branchAlg alph C A B)
            (brSave w ++ [Sum.inr .checkC]) (m - k) out := by simpa [brC] using he_chk
        obtain ⟨_, heA⟩ := evaluatesTo_of_stepMulti_inv (h1.trans h2) he_chk'
        obtain ⟨v, hout, hcA⟩ := branchAlg_simA_backward alph C A B hA_alg _ hw heA
        exact ⟨v, hout, Or.inl ⟨⟨1, .stop hs⟩, hcA⟩⟩
      | cons a r' =>
        have ha : a ∈ alph := hr a (List.mem_cons_self ..)
        have hr' : WordOver alph r' := fun x hx => hr x (List.mem_cons_of_mem a hx)
        have h1 := StepMulti.single (branchAlg_checkC_cons alph C A B w ha r')
        have h2 := branchAlg_eraseB_loop alph C A B w r' hr'
        have h3 : StepMulti (branchAlg alph C A B) (brSave w ++ [Sum.inr .toB]) (w.length + 1)
            (Sum.inr .runB :: brB w) := by
          simpa [brB] using branchAlg_toB_loop alph C A B w [] hw
        obtain ⟨_, heB⟩ := evaluatesTo_of_stepMulti_inv ((h1.trans h2).trans h3) he_chk
        obtain ⟨v, hout, hcB⟩ := branchAlg_simB_backward alph C A B hB_alg _ hw heB
        exact ⟨v, hout, Or.inr ⟨a :: r', List.cons_ne_nil a r', ⟨1, .stop hs⟩, hcB⟩⟩
    | cont u' =>
      have hstep := branchAlg_simC_step_cont alph C A B w hs
      cases he with
      | stop hstop => rw [hstep] at hstop; cases hstop
      | cont hcont hrest =>
        rw [hstep] at hcont; cases hcont
        obtain ⟨v, hout, hres⟩ := ih _ (Nat.lt_succ_self _) (wordOver_of_step_cont hC_alg hu hs) hrest
        rcases hres with ⟨⟨n, hn⟩, hcA⟩ | ⟨r, hrne, ⟨n, hn⟩, hcB⟩
        · exact ⟨v, hout, Or.inl ⟨⟨n + 1, .cont hs hn⟩, hcA⟩⟩
        · exact ⟨v, hout, Or.inr ⟨r, hrne, ⟨n + 1, .cont hs hn⟩, hcB⟩⟩

/-- **Markov's Branching / Conditional Combination Theorem (strong equivalence):**
for every word `w` over `alph`, `branchAlg alph C A B` halts on `w.map Sum.inl` with `out` iff
`out = v.map Sum.inl` and either `C(w) = []` with `A(w) = v`, or `C(w) = r ≠ []` with `B(w) = v`. -/
theorem branchAlg_iff {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α)
    (hC_alg : AlgOver alph C) (hA_alg : AlgOver alph A) (hB_alg : AlgOver alph B)
    {w : List α} (hw : WordOver alph w) (out : List (α ⊕ BranchAux α)) :
    Computes (branchAlg alph C A B) (w.map Sum.inl) out ↔
      ∃ v, out = v.map Sum.inl ∧
        ((Computes C w [] ∧ Computes A w v) ∨
         (∃ r, r ≠ [] ∧ Computes C w r ∧ Computes B w v)) := by
  constructor
  · intro hc
    obtain ⟨k0, _, hm0⟩ := branchAlg_phase0_to_C alph C A B hw
    obtain ⟨m, he⟩ := (computes_iff_of_stepMulti hm0).mp hc
    exact branchAlg_simC_backward alph C A B hC_alg hA_alg hB_alg hw m hw he
  · rintro ⟨v, rfl, ⟨⟨nC, heC⟩, ⟨nA, heA⟩⟩ | ⟨r, hrne, ⟨nC, heC⟩, ⟨nB, heB⟩⟩⟩
    · obtain ⟨k0, _, hm0⟩ := branchAlg_phase0_to_C alph C A B hw
      obtain ⟨kC, hmC⟩ := branchAlg_simC_forward alph C A B hC_alg w hw heC
      have h1 := StepMulti.single (branchAlg_checkC_nil alph C A B w)
      have h2 : StepMulti (branchAlg alph C A B) (brSave w ++ [Sum.inr .toA]) (w.length + 1)
          (Sum.inr .runA :: brA w) := by
        simpa [brA] using branchAlg_toA_loop alph C A B w [] hw
      have hA := branchAlg_simA_forward alph C A B hA_alg hw heA
      have hmC' : StepMulti (branchAlg alph C A B) (brSave w ++ [Sum.inr .runC] ++ brC w) kC
          (brSave w ++ [Sum.inr .checkC]) := by simpa [brC] using hmC
      exact (computes_iff_of_stepMulti (((hm0.trans hmC').trans h1).trans h2)).mpr hA
    · have hr := wordOver_of_computes hC_alg hw ⟨nC, heC⟩
      cases r with
      | nil => exact absurd rfl hrne
      | cons a r' =>
        have ha : a ∈ alph := hr a (List.mem_cons_self ..)
        have hr' : WordOver alph r' := fun x hx => hr x (List.mem_cons_of_mem a hx)
        obtain ⟨k0, _, hm0⟩ := branchAlg_phase0_to_C alph C A B hw
        obtain ⟨kC, hmC⟩ := branchAlg_simC_forward alph C A B hC_alg w hw heC
        have h1 := StepMulti.single (branchAlg_checkC_cons alph C A B w ha r')
        have h2 := branchAlg_eraseB_loop alph C A B w r' hr'
        have h3 : StepMulti (branchAlg alph C A B) (brSave w ++ [Sum.inr .toB]) (w.length + 1)
            (Sum.inr .runB :: brB w) := by
          simpa [brB] using branchAlg_toB_loop alph C A B w [] hw
        have hB := branchAlg_simB_forward alph C A B hB_alg hw heB
        exact (computes_iff_of_stepMulti ((((hm0.trans hmC).trans h1).trans h2).trans h3)).mpr hB

/-- True-branch equivalence of `branchAlg`: if `Computes C w []`, then `branchAlg alph C A B`
computes the exact same partial function as `A` on `w`. -/
theorem branchAlg_true_iff {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α)
    (hC_alg : AlgOver alph C) (hA_alg : AlgOver alph A) (hB_alg : AlgOver alph B)
    {w : List α} (hw : WordOver alph w) (hC : Computes C w []) (out : List α) :
    Computes (branchAlg alph C A B) (w.map Sum.inl) (out.map Sum.inl) ↔ Computes A w out := by
  rw [branchAlg_iff alph C A B hC_alg hA_alg hB_alg hw]
  constructor
  · rintro ⟨v, hv, ⟨_, hA⟩ | ⟨r, hrne, hCr, _⟩⟩
    · have hveq : out = v := List.map_injective_iff.mpr sum_inl_injective hv
      exact hveq ▸ hA
    · exact absurd (computes_unique hCr hC) hrne
  · intro hA
    exact ⟨out, rfl, Or.inl ⟨hC, hA⟩⟩

/-- False-branch equivalence of `branchAlg`: if `Computes C w r` with `r ≠ []`, then
`branchAlg alph C A B` computes the exact same partial function as `B` on `w`. -/
theorem branchAlg_false_iff {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α)
    (hC_alg : AlgOver alph C) (hA_alg : AlgOver alph A) (hB_alg : AlgOver alph B)
    {w r : List α} (hw : WordOver alph w) (hC : Computes C w r) (hr : r ≠ []) (out : List α) :
    Computes (branchAlg alph C A B) (w.map Sum.inl) (out.map Sum.inl) ↔ Computes B w out := by
  rw [branchAlg_iff alph C A B hC_alg hA_alg hB_alg hw]
  constructor
  · rintro ⟨v, hv, ⟨hCnil, _⟩ | ⟨_, _, _, hB⟩⟩
    · exact absurd (computes_unique hC hCnil) hr
    · have hveq : out = v := List.map_injective_iff.mpr sum_inl_injective hv
      exact hveq ▸ hB
  · intro hB
    exact ⟨out, rfl, Or.inr ⟨r, hr, hC, hB⟩⟩

/-- Divergence preservation of `branchAlg`: if `C` does not halt on `w`, then
`branchAlg alph C A B` does not halt on `w.map Sum.inl`. -/
theorem branchAlg_diverges_of_test {α : Type*} [DecidableEq α]
    (alph : List α) (C A B : NormalAlgorithm α)
    (hC_alg : AlgOver alph C) (hA_alg : AlgOver alph A) (hB_alg : AlgOver alph B)
    {w : List α} (hw : WordOver alph w) (hC : ∀ r, ¬ Computes C w r)
    (out : List (α ⊕ BranchAux α)) :
    ¬ Computes (branchAlg alph C A B) (w.map Sum.inl) out := by
  intro hc
  rw [branchAlg_iff alph C A B hC_alg hA_alg hB_alg hw] at hc
  rcases hc with ⟨_, _, ⟨hCnil, _⟩ | ⟨r, _, hCr, _⟩⟩
  · exact hC [] hCnil
  · exact hC r hCr

/-- Corollary of Markov's Branching Theorem when `alph` enumerates the entire alphabet `α`. -/
theorem branchAlg_iff_of_complete {α : Type*} [DecidableEq α]
    (alph : List α) (halph : ∀ a : α, a ∈ alph)
    (C A B : NormalAlgorithm α) (w : List α) (out : List (α ⊕ BranchAux α)) :
    Computes (branchAlg alph C A B) (w.map Sum.inl) out ↔
      ∃ v, out = v.map Sum.inl ∧
        ((Computes C w [] ∧ Computes A w v) ∨
         (∃ r, r ≠ [] ∧ Computes C w r ∧ Computes B w v)) :=
  branchAlg_iff alph C A B
    (fun _ _ => ⟨fun a _ => halph a, fun a _ => halph a⟩)
    (fun _ _ => ⟨fun a _ => halph a, fun a _ => halph a⟩)
    (fun _ _ => ⟨fun a _ => halph a, fun a _ => halph a⟩)
    (fun a _ => halph a) out

/-! ### 7. Markov's Iteration / While-Loop Combination Theorem (Markov 1954, Ch. III) -/

/-- Semantic while-loop iteration of normal algorithm `A` governed by test algorithm `C`:
while `C(w)` halts with a nonempty word `r ≠ []`, replace `w` by `A(w)` and repeat;
when `C(w)` halts with `[]`, return `w`. -/
inductive IterComputes {α : Type*} [DecidableEq α]
    (C A : NormalAlgorithm α) : List α → List α → Prop where
  | done {w : List α} :
      Computes C w [] → IterComputes C A w w
  | step {w r w' out : List α} :
      Computes C w r → r ≠ [] → Computes A w w' →
      IterComputes C A w' out → IterComputes C A w out

/-- Uniqueness of the result of `IterComputes`. -/
theorem iterComputes_unique {α : Type*} [DecidableEq α] {C A : NormalAlgorithm α}
    {w u v : List α} (hu : IterComputes C A w u) (hv : IterComputes C A w v) : u = v := by
  induction hu with
  | done hC =>
    cases hv with
    | done _ => rfl
    | step hCr hrne _ _ => exact absurd (computes_unique hCr hC) hrne
  | step hCr hrne hA _ ih =>
    cases hv with
    | done hCnil => exact absurd (computes_unique hCr hCnil) hrne
    | step _ _ hA₂ hrest₂ =>
      have hw' := computes_unique hA hA₂
      subst hw'
      exact ih hrest₂

/-- Auxiliary symbols for Markov's iteration normal algorithm `iterAlg alph C A`. -/
inductive IterAux (α : Type*) : Type _ where
  | saveLetter (a : α)
  | cLetter (a : α)
  | aLetter (a : α)
  | carry (a : α)
  | dup
  | runC
  | haltC
  | checkC
  | eraseC
  | toOut
  | toA
  | runA
  | haltA
  | reInit
  deriving DecidableEq, Repr

/-- Encode a word into the saved copy for `iterAlg`. -/
def itSave {α : Type*} (w : List α) : List (α ⊕ IterAux α) :=
  w.map fun a => Sum.inr (.saveLetter a)

/-- Encode a word into the Phase-C copy for `iterAlg`. -/
def itC {α : Type*} (w : List α) : List (α ⊕ IterAux α) :=
  w.map fun a => Sum.inr (.cLetter a)

/-- Encode a word into the Phase-A copy for `iterAlg`. -/
def itA {α : Type*} (w : List α) : List (α ⊕ IterAux α) :=
  w.map fun a => Sum.inr (.aLetter a)

def iterGroupOut {α : Type*} (alph : List α) : NormalAlgorithm (α ⊕ IterAux α) :=
  (alph.map fun a => Rule.ordinary [Sum.inr (.saveLetter a), Sum.inr .toOut]
                                   [Sum.inr .toOut, Sum.inl a])
  ++ [Rule.final [Sum.inr .toOut] []]
  ++ [Rule.ordinary [Sum.inr .runA, Sum.inr .haltA] [Sum.inr .reInit]]
  ++ (alph.map fun a => Rule.ordinary [Sum.inr (.aLetter a), Sum.inr .haltA]
                                   [Sum.inr .haltA, Sum.inr (.aLetter a)])
  ++ (alph.map fun a => Rule.ordinary [Sum.inr .reInit, Sum.inr (.aLetter a)]
                                   [Sum.inl a, Sum.inr .reInit])
  ++ [Rule.ordinary [Sum.inr .reInit] []]

def iterGroupSwitch {α : Type*} (alph : List α) : NormalAlgorithm (α ⊕ IterAux α) :=
  [Rule.ordinary [Sum.inr .runC, Sum.inr .haltC] [Sum.inr .checkC]]
  ++ (alph.map fun a => Rule.ordinary [Sum.inr (.cLetter a), Sum.inr .haltC]
                                   [Sum.inr .haltC, Sum.inr (.cLetter a)])
  ++ (alph.map fun a => Rule.ordinary [Sum.inr .checkC, Sum.inr (.cLetter a)] [Sum.inr .eraseC])
  ++ [Rule.ordinary [Sum.inr .checkC] [Sum.inr .toOut]]
  ++ (alph.map fun a => Rule.ordinary [Sum.inr .eraseC, Sum.inr (.cLetter a)] [Sum.inr .eraseC])
  ++ [Rule.ordinary [Sum.inr .eraseC] [Sum.inr .toA]]
  ++ (alph.map fun a => Rule.ordinary [Sum.inr (.saveLetter a), Sum.inr .toA]
                                   [Sum.inr .toA, Sum.inr (.aLetter a)])
  ++ [Rule.ordinary [Sum.inr .toA] [Sum.inr .runA]]

def iterCarryRules {α : Type*} (alph : List α) : NormalAlgorithm (α ⊕ IterAux α) :=
  alph.flatMap fun a =>
    Rule.ordinary [Sum.inr .runC, Sum.inr (.carry a)] [Sum.inr (.saveLetter a), Sum.inr .runC] ::
    (alph.map fun b =>
      Rule.ordinary [Sum.inr (.cLetter b), Sum.inr (.carry a)]
                    [Sum.inr (.carry a), Sum.inr (.cLetter b)])

def iterGroupDup {α : Type*} (alph : List α) : NormalAlgorithm (α ⊕ IterAux α) :=
  iterCarryRules alph
  ++ (alph.map fun a => Rule.ordinary [Sum.inr .dup, Sum.inl a]
                                   [Sum.inr (.carry a), Sum.inr (.cLetter a), Sum.inr .dup])
  ++ [Rule.ordinary [Sum.inr .dup] []]

def iterGroupA {α : Type*} (A : NormalAlgorithm α) : NormalAlgorithm (α ⊕ IterAux α) :=
  A.map (encRule (fun a => Sum.inr (.aLetter a)) (Sum.inr .runA) (Sum.inr .haltA))
  ++ [Rule.ordinary [Sum.inr .runA] [Sum.inr .reInit]]

def iterGroupC {α : Type*} (C : NormalAlgorithm α) : NormalAlgorithm (α ⊕ IterAux α) :=
  C.map (encRule (fun a => Sum.inr (.cLetter a)) (Sum.inr .runC) (Sum.inr .haltC))
  ++ [Rule.ordinary [Sum.inr .runC] [Sum.inr .checkC]]

def iterGroupInit {α : Type*} : NormalAlgorithm (α ⊕ IterAux α) :=
  [Rule.ordinary [] [Sum.inr .runC, Sum.inr .dup]]

/-- **Markov's iteration / while-loop combination algorithm** (Markov 1954, Ch. III):
given a finite alphabet `alph`, test algorithm `C`, and body algorithm `A`, `iterAlg alph C A`
repeatedly executes `w := A(w)` while `C(w) ≠ []`, and halts returning `w` once `C(w) = []`. -/
def iterAlg {α : Type*} (alph : List α) (C A : NormalAlgorithm α) :
    NormalAlgorithm (α ⊕ IterAux α) :=
  iterGroupOut alph ++ (iterGroupSwitch alph ++ (iterGroupDup alph
    ++ (iterGroupA A ++ (iterGroupC C ++ iterGroupInit))))

/-! #### Non-interference helpers for `iterAlg` -/

private lemma not_mem_itSave_of_ne {α : Type*} {m : IterAux α}
    (hm : ∀ a, IterAux.saveLetter a ≠ m) (w : List α) : Sum.inr m ∉ itSave w := by
  simp only [itSave, List.mem_map, Sum.inr.injEq, not_exists, not_and]
  intro a _ h; exact hm a h

private lemma not_mem_itC_of_ne {α : Type*} {m : IterAux α}
    (hm : ∀ a, IterAux.cLetter a ≠ m) (w : List α) : Sum.inr m ∉ itC w := by
  simp only [itC, List.mem_map, Sum.inr.injEq, not_exists, not_and]
  intro a _ h; exact hm a h

private lemma not_mem_itA_of_ne {α : Type*} {m : IterAux α}
    (hm : ∀ a, IterAux.aLetter a ≠ m) (w : List α) : Sum.inr m ∉ itA w := by
  simp only [itA, List.mem_map, Sum.inr.injEq, not_exists, not_and]
  intro a _ h; exact hm a h

private lemma not_mem_map_inl_it {α : Type*} (m : IterAux α) (w : List α) :
    Sum.inr m ∉ w.map Sum.inl := by simp

private lemma iterGroupOut_none {α : Type*} [DecidableEq α] {alph : List α}
    {w : List (α ⊕ IterAux α)}
    (h1 : Sum.inr .toOut ∉ w) (h2 : Sum.inr .haltA ∉ w) (h3 : Sum.inr .reInit ∉ w) :
    ∀ r ∈ iterGroupOut alph, applyRuleFirst r w = none := by
  intro r hr
  simp only [iterGroupOut, List.mem_append, List.mem_singleton, List.mem_map] at hr
  rcases hr with (((((⟨a, _, rfl⟩ | rfl) | rfl) | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩) | rfl)
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.final]) h1
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h2
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h2
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h3
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h3

private lemma iterGroupSwitch_none {α : Type*} [DecidableEq α] {alph : List α}
    {w : List (α ⊕ IterAux α)}
    (h1 : Sum.inr .haltC ∉ w) (h2 : Sum.inr .checkC ∉ w)
    (h3 : Sum.inr .eraseC ∉ w) (h4 : Sum.inr .toA ∉ w) :
    ∀ r ∈ iterGroupSwitch alph, applyRuleFirst r w = none := by
  intro r hr
  simp only [iterGroupSwitch, List.mem_append, List.mem_singleton, List.mem_map] at hr
  rcases hr with (((((((rfl | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩) | rfl) | ⟨a, _, rfl⟩) | rfl) |
    ⟨a, _, rfl⟩) | rfl)
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h1
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h2
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h2
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h3
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h3
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h4
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h4

private lemma iterCarryRules_none {α : Type*} [DecidableEq α] {alph : List α}
    {w : List (α ⊕ IterAux α)} (h : ∀ a, Sum.inr (.carry a) ∉ w) :
    ∀ r ∈ iterCarryRules alph, applyRuleFirst r w = none := by
  intro r hr
  simp only [iterCarryRules, List.mem_flatMap, List.mem_cons, List.mem_map] at hr
  rcases hr with ⟨a, _, rfl | ⟨b, _, rfl⟩⟩
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) (h a)
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) (h a)

private lemma iterGroupDup_none {α : Type*} [DecidableEq α] {alph : List α}
    {w : List (α ⊕ IterAux α)}
    (h1 : ∀ a, Sum.inr (.carry a) ∉ w) (h2 : Sum.inr .dup ∉ w) :
    ∀ r ∈ iterGroupDup alph, applyRuleFirst r w = none := by
  intro r hr
  simp only [iterGroupDup, List.mem_append, List.mem_singleton, List.mem_map] at hr
  rcases hr with (h | ⟨a, _, rfl⟩) | rfl
  · exact iterCarryRules_none h1 r h
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h2
  · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) h2

private lemma iterGroupA_none {α : Type*} [DecidableEq α] {A : NormalAlgorithm α}
    {w : List (α ⊕ IterAux α)}
    (h1 : Sum.inr .runA ∉ w) (h2 : ∀ a, Sum.inr (.aLetter a) ∉ w) :
    ∀ r ∈ iterGroupA A, applyRuleFirst r w = none :=
  encGroup_none h1 h2 _

private lemma iterGroupC_none {α : Type*} [DecidableEq α] {C : NormalAlgorithm α}
    {w : List (α ⊕ IterAux α)}
    (h1 : Sum.inr .runC ∉ w) (h2 : ∀ a, Sum.inr (.cLetter a) ∉ w) :
    ∀ r ∈ iterGroupC C, applyRuleFirst r w = none :=
  encGroup_none h1 h2 _

/-! #### Phase lemmas for `iterAlg` -/

private lemma iterAlg_init_step {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) (w : List α) :
    step (iterAlg alph C A) (w.map Sum.inl) =
      .cont ([Sum.inr .runC, Sum.inr .dup] ++ w.map Sum.inl) := by
  unfold iterAlg
  rw [step_append_of_none (iterGroupOut_none (not_mem_map_inl_it _ _) (not_mem_map_inl_it _ _)
        (not_mem_map_inl_it _ _))]
  rw [step_append_of_none (iterGroupSwitch_none (not_mem_map_inl_it _ _) (not_mem_map_inl_it _ _)
        (not_mem_map_inl_it _ _) (not_mem_map_inl_it _ _))]
  rw [step_append_of_none (iterGroupDup_none (fun _ => not_mem_map_inl_it _ _)
        (not_mem_map_inl_it _ _))]
  rw [step_append_of_none (iterGroupA_none (not_mem_map_inl_it _ _)
        (fun _ => not_mem_map_inl_it _ _))]
  rw [step_append_of_none (iterGroupC_none (not_mem_map_inl_it _ _)
        (fun _ => not_mem_map_inl_it _ _))]
  simp [iterGroupInit, step_cons, applyRuleFirst, Rule.ordinary, replaceFirst_nil_lhs]

private lemma iterAlg_carry_loop {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) {a : α} (ha : a ∈ alph) (s₀ : List α) :
    ∀ (u₁ u₂ v : List α), WordOver alph u₁ →
      StepMulti (iterAlg alph C A)
        (itSave s₀ ++ [Sum.inr .runC] ++ itC u₁ ++ [Sum.inr (.carry a)] ++
          itC u₂ ++ [Sum.inr .dup] ++ v.map Sum.inl)
        (u₁.length + 1)
        (itSave (s₀ ++ [a]) ++ [Sum.inr .runC] ++ itC (u₁ ++ u₂) ++
          [Sum.inr .dup] ++ v.map Sum.inl) := by
  intro u₁
  induction u₁ using list_rev_ind with
  | hnil =>
    intro u₂ v _
    refine .single ?_
    let s := itSave s₀ ++ [Sum.inr .runC] ++ itC [] ++ [Sum.inr (.carry a)] ++
      itC u₂ ++ [Sum.inr .dup] ++ v.map Sum.inl
    unfold iterAlg
    rw [step_append_of_none (iterGroupOut_none
          (by simp [itC, not_mem_itSave_of_ne, not_mem_map_inl_it])
          (by simp [itC, not_mem_itSave_of_ne, not_mem_map_inl_it])
          (by simp [itC, not_mem_itSave_of_ne, not_mem_map_inl_it]))]
    rw [step_append_of_none (iterGroupSwitch_none
          (by simp [itC, not_mem_itSave_of_ne, not_mem_map_inl_it])
          (by simp [itC, not_mem_itSave_of_ne, not_mem_map_inl_it])
          (by simp [itC, not_mem_itSave_of_ne, not_mem_map_inl_it])
          (by simp [itC, not_mem_itSave_of_ne, not_mem_map_inl_it]))]
    have hdup : stepApply? (iterGroupDup alph) s =
        some (.cont (itSave (s₀ ++ [a]) ++ [Sum.inr .runC] ++ itC u₂ ++
          [Sum.inr .dup] ++ v.map Sum.inl)) := by
      unfold iterGroupDup; rw [stepApply?_append, stepApply?_append]
      have hcarry : stepApply? (iterCarryRules alph) s =
          some (.cont (itSave (s₀ ++ [a]) ++ [Sum.inr .runC] ++ itC u₂ ++
            [Sum.inr .dup] ++ v.map Sum.inl)) := by
        unfold iterCarryRules
        refine stepApply?_flatMap_unique ha ?_ ?_
        · intro a' _ hne r hr
          simp only [List.mem_cons, List.mem_map] at hr
          have hna' : Sum.inr (.carry a') ∉ s := by
            simp [s, itC, hne, not_mem_itSave_of_ne, not_mem_map_inl_it]
          rcases hr with rfl | ⟨b, _, rfl⟩
          · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hna'
          · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hna'
        · simp only [stepApply?, applyRuleFirst, Rule.ordinary]
          have hs_eq : s = itSave s₀ ++ [Sum.inr .runC, Sum.inr (.carry a)] ++
              (itC u₂ ++ [Sum.inr .dup] ++ v.map Sum.inl) := by
            simp [s, itC, List.append_assoc]
          rw [hs_eq, replaceFirst_pair_right_eq (by simp)
            (not_mem_itSave_of_ne (fun _ => by simp) s₀)
            (by simp [not_mem_itC_of_ne, not_mem_map_inl_it])]
          simp [itSave, List.map_append, List.append_assoc]
      rw [hcarry]
    simpa [s] using step_append_of_some hdup
  | hsnoc u₁' b ih =>
    intro u₂ v hu₁
    have hu₁' : WordOver alph u₁' := fun x hx => hu₁ x (List.mem_append_left [b] hx)
    have hb : b ∈ alph := hu₁ b (List.mem_append_right u₁' (List.mem_singleton_self b))
    let s := itSave s₀ ++ [Sum.inr .runC] ++ itC (u₁' ++ [b]) ++ [Sum.inr (.carry a)] ++
      itC u₂ ++ [Sum.inr .dup] ++ v.map Sum.inl
    have hstep : step (iterAlg alph C A) s =
        .cont (itSave s₀ ++ [Sum.inr .runC] ++ itC u₁' ++ [Sum.inr (.carry a)] ++
          itC (b :: u₂) ++ [Sum.inr .dup] ++ v.map Sum.inl) := by
      unfold iterAlg
      rw [step_append_of_none (iterGroupOut_none
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it]))]
      rw [step_append_of_none (iterGroupSwitch_none
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it]))]
      have hdup : stepApply? (iterGroupDup alph) s =
          some (.cont (itSave s₀ ++ [Sum.inr .runC] ++ itC u₁' ++ [Sum.inr (.carry a)] ++
            itC (b :: u₂) ++ [Sum.inr .dup] ++ v.map Sum.inl)) := by
        unfold iterGroupDup; rw [stepApply?_append, stepApply?_append]
        have hcarry : stepApply? (iterCarryRules alph) s =
            some (.cont (itSave s₀ ++ [Sum.inr .runC] ++ itC u₁' ++ [Sum.inr (.carry a)] ++
              itC (b :: u₂) ++ [Sum.inr .dup] ++ v.map Sum.inl)) := by
          unfold iterCarryRules
          refine stepApply?_flatMap_unique ha ?_ ?_
          · intro a' _ hne r hr
            simp only [List.mem_cons, List.mem_map] at hr
            have hna' : Sum.inr (.carry a') ∉ s := by
              simp [s, hne, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it]
            rcases hr with rfl | ⟨c, _, rfl⟩
            · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hna'
            · exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hna'
          · simp only [stepApply?]
            have hpre : Sum.inr (.carry a) ∉ itSave s₀ ++ [Sum.inr .runC] ++ itC u₁' := by
              simp [not_mem_itSave_of_ne, not_mem_itC_of_ne]
            have hsuf : Sum.inr (.carry a) ∉ itC u₂ ++ [Sum.inr .dup] ++ v.map Sum.inl := by
              simp [not_mem_itC_of_ne, not_mem_map_inl_it]
            have hs_eq : s = (itSave s₀ ++ [Sum.inr .runC] ++ itC u₁') ++
                [Sum.inr (.cLetter b), Sum.inr (.carry a)] ++
                (itC u₂ ++ [Sum.inr .dup] ++ v.map Sum.inl) := by
              simp [s, itC, List.map_append, List.append_assoc]
            have hfirst : applyRuleFirst (Rule.ordinary [Sum.inr .runC, Sum.inr (.carry a)]
                [Sum.inr (.saveLetter a), Sum.inr .runC]) s = none := by
              rw [hs_eq]; exact replaceFirst_pair_right_ne (by simp) (by simp) hpre hsuf
            rw [hfirst]
            have hswap := stepApply?_swapLeft
              (f := fun x => (Sum.inr (IterAux.cLetter x) : α ⊕ IterAux α))
              (fun _ _ h => by cases h; rfl) (m := Sum.inr (.carry a)) (fun _ => by simp)
              hb hpre hsuf
            rw [hs_eq, hswap]
            simp [itC, List.append_assoc]
        rw [hcarry]
      exact step_append_of_some hdup
    have hrest := ih (b :: u₂) v hu₁'
    have hlen : (u₁' ++ [b]).length + 1 = (u₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using hrest)

private lemma iterAlg_dup_loop {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) :
    ∀ (u v : List α), WordOver alph u → WordOver alph v →
      ∃ k, 0 < k ∧ StepMulti (iterAlg alph C A)
        (itSave u ++ [Sum.inr .runC] ++ itC u ++ [Sum.inr .dup] ++ v.map Sum.inl)
        k
        (itSave (u ++ v) ++ [Sum.inr .runC] ++ itC (u ++ v)) := by
  intro u v
  induction v generalizing u with
  | nil =>
    intro _ _
    refine ⟨1, by omega, .single ?_⟩
    let s := itSave u ++ [Sum.inr .runC] ++ itC u ++ [Sum.inr .dup] ++ ([] : List α).map Sum.inl
    unfold iterAlg
    rw [step_append_of_none (iterGroupOut_none
          (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne])
          (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne])
          (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
    rw [step_append_of_none (iterGroupSwitch_none
          (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne])
          (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne])
          (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne])
          (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
    have hdup : stepApply? (iterGroupDup alph) s =
        some (.cont (itSave u ++ [Sum.inr .runC] ++ itC u)) := by
      unfold iterGroupDup; rw [stepApply?_append, stepApply?_append]
      have hn1 : stepApply? (iterCarryRules alph) s = none :=
        stepApply?_eq_none_iff.mpr (iterCarryRules_none fun a => by
          simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
      have hpre : Sum.inr .dup ∉ itSave u ++ [Sum.inr .runC] ++ itC u := by
        simp [not_mem_itSave_of_ne, not_mem_itC_of_ne]
      have hn2 : stepApply? (alph.map fun a => Rule.ordinary [Sum.inr .dup, Sum.inl a]
          [Sum.inr (.carry a), Sum.inr (.cLetter a), Sum.inr .dup]) s = none := by
        rw [stepApply?_eq_none_iff]; intro r hr
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, List.map_nil, List.append_nil]
        exact replaceFirst_pair_left_end hpre
      rw [hn1, hn2]
      simp only [stepApply?, applyRuleFirst, Rule.ordinary, s, List.map_nil, List.append_nil]
      have hrep := replaceFirst_singleton_unique (m := (Sum.inr IterAux.dup : α ⊕ IterAux α))
        (q := []) (u := itSave u ++ [Sum.inr .runC] ++ itC u) (v := []) hpre (by simp)
      simp only [List.append_nil] at hrep
      rw [hrep]; rfl
    simpa [s, List.append_nil] using step_append_of_some hdup
  | cons a v' ih =>
    intro hu hv
    have ha : a ∈ alph := hv a (List.mem_cons_self ..)
    have hv' : WordOver alph v' := fun x hx => hv x (List.mem_cons_of_mem a hx)
    have hua : WordOver alph (u ++ [a]) := wordOver_append.mpr ⟨hu, fun x hx => by
      simp at hx; subst hx; exact ha⟩
    let s := itSave u ++ [Sum.inr .runC] ++ itC u ++ [Sum.inr .dup] ++ (a :: v').map Sum.inl
    have hstep : step (iterAlg alph C A) s =
        .cont (itSave u ++ [Sum.inr .runC] ++ itC u ++ [Sum.inr (.carry a)] ++
          itC [a] ++ [Sum.inr .dup] ++ v'.map Sum.inl) := by
      unfold iterAlg
      rw [step_append_of_none (iterGroupOut_none
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it]))]
      rw [step_append_of_none (iterGroupSwitch_none
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it]))]
      have hdup : stepApply? (iterGroupDup alph) s =
          some (.cont (itSave u ++ [Sum.inr .runC] ++ itC u ++ [Sum.inr (.carry a)] ++
            itC [a] ++ [Sum.inr .dup] ++ v'.map Sum.inl)) := by
        unfold iterGroupDup; rw [stepApply?_append, stepApply?_append]
        have hn1 : stepApply? (iterCarryRules alph) s = none :=
          stepApply?_eq_none_iff.mpr (iterCarryRules_none fun x => by
            simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne, not_mem_map_inl_it])
        rw [hn1]
        have hpre : Sum.inr .dup ∉ itSave u ++ [Sum.inr .runC] ++ itC u := by
          simp [not_mem_itSave_of_ne, not_mem_itC_of_ne]
        have hsuf : (Sum.inr IterAux.dup : α ⊕ IterAux α) ∉ v'.map Sum.inl :=
          not_mem_map_inl_it _ _
        have hact := stepApply?_leftAct (f := Sum.inl) sum_inl_injective
          (m := (Sum.inr IterAux.dup : α ⊕ IterAux α)) (fun _ => by simp)
          (fun x => [Sum.inr (.carry x), Sum.inr (.cLetter x), Sum.inr .dup]) ha hpre hsuf
        have hs_eq : s = (itSave u ++ [Sum.inr .runC] ++ itC u) ++
            [Sum.inr .dup, Sum.inl a] ++ v'.map Sum.inl := by
          simp [s, List.append_assoc]
        rw [hs_eq, hact]
        simp [itC, List.append_assoc]
      exact step_append_of_some hdup
    have hcarry := iterAlg_carry_loop alph C A ha u u [a] v' hu
    obtain ⟨k, _, hrest⟩ := ih (u ++ [a]) hua hv'
    exact ⟨_, by omega, ((StepMulti.single hstep).trans hcarry).trans
      (by simpa [List.append_assoc] using hrest)⟩

private lemma iterAlg_phase0_to_C {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) {w : List α} (hw : WordOver alph w) :
    ∃ k, 0 < k ∧ StepMulti (iterAlg alph C A) (w.map Sum.inl) k
      (itSave w ++ [Sum.inr .runC] ++ itC w) := by
  have h0 := StepMulti.single (iterAlg_init_step alph C A w)
  obtain ⟨k, _, hdup⟩ := iterAlg_dup_loop alph C A [] w (wordOver_nil alph) hw
  exact ⟨1 + k, by omega, h0.trans (by simpa [itSave, itC] using hdup)⟩

private lemma iterAlg_haltC_sweep {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) (w : List α) :
    ∀ (r₁ r₂ : List α), WordOver alph r₁ →
      StepMulti (iterAlg alph C A)
        (itSave w ++ [Sum.inr .runC] ++ itC r₁ ++ [Sum.inr .haltC] ++ itC r₂)
        (r₁.length + 1)
        (itSave w ++ [Sum.inr .checkC] ++ itC (r₁ ++ r₂)) := by
  intro r₁
  induction r₁ using list_rev_ind with
  | hnil =>
    intro r₂ _
    refine .single ?_
    let s := itSave w ++ [Sum.inr .runC] ++ itC [] ++ [Sum.inr .haltC] ++ itC r₂
    unfold iterAlg
    rw [step_append_of_none (iterGroupOut_none
          (by simp [itC, not_mem_itSave_of_ne])
          (by simp [itC, not_mem_itSave_of_ne])
          (by simp [itC, not_mem_itSave_of_ne]))]
    have hsw : stepApply? (iterGroupSwitch alph) s =
        some (.cont (itSave w ++ [Sum.inr .checkC] ++ itC r₂)) := by
      unfold iterGroupSwitch
      simp only [List.append_assoc, List.cons_append, List.nil_append, stepApply?,
        applyRuleFirst, Rule.ordinary]
      have hs_eq : s = itSave w ++ [Sum.inr .runC, Sum.inr .haltC] ++ itC r₂ := by
        simp [s, itC, List.append_assoc]
      rw [hs_eq, replaceFirst_pair_right_eq (by simp)
        (not_mem_itSave_of_ne (fun _ => by simp) w) (not_mem_itC_of_ne (fun _ => by simp) r₂)]
      simp [List.append_assoc]
    simpa [s] using step_append_of_some hsw
  | hsnoc r₁' a ih =>
    intro r₂ hr₁
    have hr₁' : WordOver alph r₁' := fun x hx => hr₁ x (List.mem_append_left [a] hx)
    have ha : a ∈ alph := hr₁ a (List.mem_append_right r₁' (List.mem_singleton_self a))
    let s := itSave w ++ [Sum.inr .runC] ++ itC (r₁' ++ [a]) ++ [Sum.inr .haltC] ++ itC r₂
    have hstep : step (iterAlg alph C A) s =
        .cont (itSave w ++ [Sum.inr .runC] ++ itC r₁' ++ [Sum.inr .haltC] ++ itC (a :: r₂)) := by
      unfold iterAlg
      rw [step_append_of_none (iterGroupOut_none
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
      have hsw : stepApply? (iterGroupSwitch alph) s =
          some (.cont (itSave w ++ [Sum.inr .runC] ++ itC r₁' ++
            [Sum.inr .haltC] ++ itC (a :: r₂))) := by
        unfold iterGroupSwitch
        simp only [List.append_assoc, List.cons_append, List.nil_append, stepApply?]
        have hpre : Sum.inr .haltC ∉ itSave w ++ [Sum.inr .runC] ++ itC r₁' := by
          simp [not_mem_itSave_of_ne, not_mem_itC_of_ne]
        have hsuf : Sum.inr .haltC ∉ itC r₂ := not_mem_itC_of_ne (fun _ => by simp) r₂
        have hs_eq : s = (itSave w ++ [Sum.inr .runC] ++ itC r₁') ++
            [Sum.inr (.cLetter a), Sum.inr .haltC] ++ itC r₂ := by
          simp [s, itC, List.map_append, List.append_assoc]
        have hfirst : applyRuleFirst (Rule.ordinary [Sum.inr .runC, Sum.inr .haltC]
            [Sum.inr .checkC]) s = none := by
          rw [hs_eq]; exact replaceFirst_pair_right_ne (by simp) (by simp) hpre hsuf
        rw [hfirst, stepApply?_append]
        have hswap := stepApply?_swapLeft
          (f := fun x => (Sum.inr (IterAux.cLetter x) : α ⊕ IterAux α))
          (fun _ _ h => by cases h; rfl) (m := Sum.inr .haltC) (fun _ => by simp) ha hpre hsuf
        rw [hs_eq, hswap]
        simp [itC, List.append_assoc]
      exact step_append_of_some hsw
    have hrest := ih (a :: r₂) hr₁'
    have hlen : (r₁' ++ [a]).length + 1 = (r₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using hrest)

private lemma iterAlg_checkC_nil {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) (w : List α) :
    step (iterAlg alph C A) (itSave w ++ [Sum.inr .checkC]) =
      .cont (itSave w ++ [Sum.inr .toOut]) := by
  let s := itSave w ++ [Sum.inr .checkC]
  unfold iterAlg
  rw [step_append_of_none (iterGroupOut_none (by simp [not_mem_itSave_of_ne])
        (by simp [not_mem_itSave_of_ne]) (by simp [not_mem_itSave_of_ne]))]
  have hsw : stepApply? (iterGroupSwitch alph) s = some (.cont (itSave w ++ [Sum.inr .toOut])) := by
    unfold iterGroupSwitch
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hnh : Sum.inr .haltC ∉ s := by simp [s, not_mem_itSave_of_ne]
    rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh]
    rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
      exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh)]
    have hpre : Sum.inr .checkC ∉ itSave w := not_mem_itSave_of_ne (fun _ => by simp) w
    rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
      exact replaceFirst_pair_left_end hpre)]
    simp only [stepApply?, applyRuleFirst, Rule.ordinary, s]
    have hrep := replaceFirst_singleton_unique (m := (Sum.inr IterAux.checkC : α ⊕ IterAux α))
      (q := [Sum.inr .toOut]) (u := itSave w) (v := []) hpre (by simp)
    simp only [List.append_nil] at hrep
    rw [hrep]; rfl
  exact step_append_of_some hsw

private lemma iterAlg_checkC_cons {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) (w : List α) {a : α} (ha : a ∈ alph) (r' : List α) :
    step (iterAlg alph C A) (itSave w ++ [Sum.inr .checkC] ++ itC (a :: r')) =
      .cont (itSave w ++ [Sum.inr .eraseC] ++ itC r') := by
  let s := itSave w ++ [Sum.inr .checkC] ++ itC (a :: r')
  unfold iterAlg
  rw [step_append_of_none (iterGroupOut_none
        (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne])
        (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne])
        (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
  have hsw : stepApply? (iterGroupSwitch alph) s =
      some (.cont (itSave w ++ [Sum.inr .eraseC] ++ itC r')) := by
    unfold iterGroupSwitch
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hnh : Sum.inr .haltC ∉ s := by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne]
    rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh]
    rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
      exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh)]
    rw [stepApply?_append]
    have hpre : Sum.inr .checkC ∉ itSave w := not_mem_itSave_of_ne (fun _ => by simp) w
    have hsuf : Sum.inr .checkC ∉ itC r' := not_mem_itC_of_ne (fun _ => by simp) r'
    have hact := stepApply?_leftAct
      (f := fun x => (Sum.inr (IterAux.cLetter x) : α ⊕ IterAux α))
      (fun _ _ h => by cases h; rfl) (m := Sum.inr .checkC) (fun _ => by simp)
      (fun _ => [Sum.inr .eraseC]) ha hpre hsuf
    have hs_eq : s = itSave w ++ [Sum.inr .checkC, Sum.inr (.cLetter a)] ++ itC r' := by
      simp [s, itC, List.append_assoc]
    rw [hs_eq, hact]
    simp [List.append_assoc]
  exact step_append_of_some hsw

private lemma iterAlg_eraseC_loop {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) (w : List α) :
    ∀ (r : List α), WordOver alph r →
      StepMulti (iterAlg alph C A)
        (itSave w ++ [Sum.inr .eraseC] ++ itC r)
        (r.length + 1)
        (itSave w ++ [Sum.inr .toA]) := by
  intro r
  induction r with
  | nil =>
    intro _
    refine .single ?_
    let s := itSave w ++ [Sum.inr .eraseC] ++ itC []
    unfold iterAlg
    rw [step_append_of_none (iterGroupOut_none (by simp [itC, not_mem_itSave_of_ne])
          (by simp [itC, not_mem_itSave_of_ne]) (by simp [itC, not_mem_itSave_of_ne]))]
    have hsw : stepApply? (iterGroupSwitch alph) s = some (.cont (itSave w ++ [Sum.inr .toA])) := by
      unfold iterGroupSwitch
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hnh : Sum.inr .haltC ∉ s := by simp [s, itC, not_mem_itSave_of_ne]
      have hnc : Sum.inr .checkC ∉ s := by simp [s, itC, not_mem_itSave_of_ne]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh)]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnc)]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnc]
      have hpre : Sum.inr .eraseC ∉ itSave w := not_mem_itSave_of_ne (fun _ => by simp) w
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, itC, List.map_nil, List.append_nil]
        exact replaceFirst_pair_left_end hpre)]
      simp only [stepApply?, applyRuleFirst, Rule.ordinary, s, itC, List.map_nil, List.append_nil]
      have hrep := replaceFirst_singleton_unique (m := (Sum.inr IterAux.eraseC : α ⊕ IterAux α))
        (q := [Sum.inr .toA]) (u := itSave w) (v := []) hpre (by simp)
      simp only [List.append_nil] at hrep
      rw [hrep]; rfl
    simpa [s] using step_append_of_some hsw
  | cons a r' ih =>
    intro hr
    have ha : a ∈ alph := hr a (List.mem_cons_self ..)
    have hr' : WordOver alph r' := fun x hx => hr x (List.mem_cons_of_mem a hx)
    let s := itSave w ++ [Sum.inr .eraseC] ++ itC (a :: r')
    have hstep : step (iterAlg alph C A) s = .cont (itSave w ++ [Sum.inr .eraseC] ++ itC r') := by
      unfold iterAlg
      rw [step_append_of_none (iterGroupOut_none
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
      have hsw : stepApply? (iterGroupSwitch alph) s =
          some (.cont (itSave w ++ [Sum.inr .eraseC] ++ itC r')) := by
        unfold iterGroupSwitch
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hnh : Sum.inr .haltC ∉ s := by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne]
        have hnc : Sum.inr .checkC ∉ s := by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnh)]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnc)]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnc]
        rw [stepApply?_append]
        have hpre : Sum.inr .eraseC ∉ itSave w := not_mem_itSave_of_ne (fun _ => by simp) w
        have hsuf : Sum.inr .eraseC ∉ itC r' := not_mem_itC_of_ne (fun _ => by simp) r'
        have her := stepApply?_eraseRight
          (f := fun x => (Sum.inr (IterAux.cLetter x) : α ⊕ IterAux α))
          (fun _ _ h => by cases h; rfl) (m := Sum.inr .eraseC) (fun _ => by simp) ha hpre hsuf
        have hs_eq : s = itSave w ++ [Sum.inr .eraseC, Sum.inr (.cLetter a)] ++ itC r' := by
          simp [s, itC, List.append_assoc]
        rw [hs_eq, her]
        simp [List.append_assoc]
      exact step_append_of_some hsw
    exact StepMulti.cons hstep (ih hr')

private lemma iterAlg_toA_loop {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) :
    ∀ (u₁ u₂ : List α), WordOver alph u₁ →
      StepMulti (iterAlg alph C A)
        (itSave u₁ ++ [Sum.inr .toA] ++ itA u₂)
        (u₁.length + 1)
        (Sum.inr .runA :: itA (u₁ ++ u₂)) := by
  intro u₁
  induction u₁ using list_rev_ind with
  | hnil =>
    intro u₂ _
    refine .single ?_
    let s := itSave [] ++ [Sum.inr .toA] ++ itA u₂
    unfold iterAlg
    rw [step_append_of_none (iterGroupOut_none (by simp [itSave, not_mem_itA_of_ne])
          (by simp [itSave, not_mem_itA_of_ne]) (by simp [itSave, not_mem_itA_of_ne]))]
    have hsw : stepApply? (iterGroupSwitch alph) s = some (.cont (Sum.inr .runA :: itA u₂)) := by
      unfold iterGroupSwitch
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hn1 : Sum.inr .haltC ∉ s := by simp [s, itSave, not_mem_itA_of_ne]
      have hn2 : Sum.inr .checkC ∉ s := by simp [s, itSave, not_mem_itA_of_ne]
      have hn3 : Sum.inr .eraseC ∉ s := by simp [s, itSave, not_mem_itA_of_ne]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn1]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn1)]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn2)]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn2]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn3)]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn3]
      have hsuf : Sum.inr .toA ∉ itA u₂ := not_mem_itA_of_ne (fun _ => by simp) u₂
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, itSave, List.map_nil, List.nil_append,
          List.cons_append]
        exact replaceFirst_pair_right_head hsuf)]
      simp only [stepApply?, applyRuleFirst, Rule.ordinary, s, itSave, List.map_nil,
        List.nil_append, List.cons_append]
      have hrep := replaceFirst_singleton_unique (m := (Sum.inr IterAux.toA : α ⊕ IterAux α))
        (q := [Sum.inr .runA]) (u := []) (v := itA u₂) (by simp) hsuf
      simp only [List.nil_append, List.cons_append] at hrep
      rw [hrep]; rfl
    simpa [s] using step_append_of_some hsw
  | hsnoc u₁' a ih =>
    intro u₂ hu₁
    have hu₁' : WordOver alph u₁' := fun x hx => hu₁ x (List.mem_append_left [a] hx)
    have ha : a ∈ alph := hu₁ a (List.mem_append_right u₁' (List.mem_singleton_self a))
    let s := itSave (u₁' ++ [a]) ++ [Sum.inr .toA] ++ itA u₂
    have hstep : step (iterAlg alph C A) s = .cont (itSave u₁' ++ [Sum.inr .toA] ++ itA (a :: u₂)) := by
      unfold iterAlg
      rw [step_append_of_none (iterGroupOut_none
            (by simp [s, not_mem_itSave_of_ne, not_mem_itA_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itA_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itA_of_ne]))]
      have hsw : stepApply? (iterGroupSwitch alph) s =
          some (.cont (itSave u₁' ++ [Sum.inr .toA] ++ itA (a :: u₂))) := by
        unfold iterGroupSwitch
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hn1 : Sum.inr .haltC ∉ s := by simp [s, not_mem_itSave_of_ne, not_mem_itA_of_ne]
        have hn2 : Sum.inr .checkC ∉ s := by simp [s, not_mem_itSave_of_ne, not_mem_itA_of_ne]
        have hn3 : Sum.inr .eraseC ∉ s := by simp [s, not_mem_itSave_of_ne, not_mem_itA_of_ne]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn1]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn1)]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn2)]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn2]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn3)]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hn3]
        rw [stepApply?_append]
        have hpre : Sum.inr .toA ∉ itSave u₁' := not_mem_itSave_of_ne (fun _ => by simp) u₁'
        have hsuf : Sum.inr .toA ∉ itA u₂ := not_mem_itA_of_ne (fun _ => by simp) u₂
        have hconv := stepApply?_convLeft
          (f := fun x => (Sum.inr (IterAux.saveLetter x) : α ⊕ IterAux α))
          (g := fun x => (Sum.inr (IterAux.aLetter x) : α ⊕ IterAux α))
          (fun _ _ h => by cases h; rfl) (m := Sum.inr .toA) (fun _ => by simp) ha hpre hsuf
        have hs_eq : s = itSave u₁' ++ [Sum.inr (.saveLetter a), Sum.inr .toA] ++ itA u₂ := by
          simp [s, itSave, List.map_append, List.append_assoc]
        rw [hs_eq, hconv]
        simp [itA, List.append_assoc]
      exact step_append_of_some hsw
    have hrest := ih (a :: u₂) hu₁'
    have hlen : (u₁' ++ [a]).length + 1 = (u₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using hrest)

private lemma iterAlg_toOut_loop {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) :
    ∀ (u₁ u₂ : List α), WordOver alph u₁ →
      EvaluatesTo (iterAlg alph C A)
        (itSave u₁ ++ [Sum.inr .toOut] ++ u₂.map Sum.inl)
        (u₁.length + 1)
        ((u₁ ++ u₂).map Sum.inl) := by
  intro u₁
  induction u₁ using list_rev_ind with
  | hnil =>
    intro u₂ _
    refine .stop ?_
    let s := itSave [] ++ [Sum.inr .toOut] ++ u₂.map Sum.inl
    unfold iterAlg
    have hout : stepApply? (iterGroupOut alph) s = some (.stop (u₂.map Sum.inl)) := by
      unfold iterGroupOut
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hsuf : (Sum.inr IterAux.toOut : α ⊕ IterAux α) ∉ u₂.map Sum.inl := not_mem_map_inl_it _ _
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, itSave, List.map_nil, List.nil_append,
          List.cons_append]
        exact replaceFirst_pair_right_head hsuf)]
      simp only [stepApply?, applyRuleFirst, Rule.final, s, itSave, List.map_nil,
        List.nil_append, List.cons_append]
      have hrep := replaceFirst_singleton_unique (m := (Sum.inr IterAux.toOut : α ⊕ IterAux α))
        (q := []) (u := []) (v := u₂.map Sum.inl) (by simp) hsuf
      simp only [List.nil_append, List.cons_append] at hrep
      rw [hrep]; rfl
    simpa [s] using step_append_of_some hout
  | hsnoc u₁' a ih =>
    intro u₂ hu₁
    have hu₁' : WordOver alph u₁' := fun x hx => hu₁ x (List.mem_append_left [a] hx)
    have ha : a ∈ alph := hu₁ a (List.mem_append_right u₁' (List.mem_singleton_self a))
    let s := itSave (u₁' ++ [a]) ++ [Sum.inr .toOut] ++ u₂.map Sum.inl
    have hstep : step (iterAlg alph C A) s =
        .cont (itSave u₁' ++ [Sum.inr .toOut] ++ (a :: u₂).map Sum.inl) := by
      unfold iterAlg
      have hout : stepApply? (iterGroupOut alph) s =
          some (.cont (itSave u₁' ++ [Sum.inr .toOut] ++ (a :: u₂).map Sum.inl)) := by
        unfold iterGroupOut
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [stepApply?_append]
        have hpre : Sum.inr .toOut ∉ itSave u₁' := not_mem_itSave_of_ne (fun _ => by simp) u₁'
        have hsuf : (Sum.inr IterAux.toOut : α ⊕ IterAux α) ∉ u₂.map Sum.inl := not_mem_map_inl_it _ _
        have hconv := stepApply?_convLeft
          (f := fun x => (Sum.inr (IterAux.saveLetter x) : α ⊕ IterAux α))
          (g := Sum.inl) (fun _ _ h => by cases h; rfl) (m := Sum.inr .toOut)
          (fun _ => by simp) ha hpre hsuf
        have hs_eq : s = itSave u₁' ++ [Sum.inr (.saveLetter a), Sum.inr .toOut] ++
            u₂.map Sum.inl := by
          simp [s, itSave, List.map_append, List.append_assoc]
        rw [hs_eq, hconv]
        simp [List.append_assoc]
      exact step_append_of_some hout
    have hrest := ih (a :: u₂) hu₁'
    have hlen : (u₁' ++ [a]).length + 1 = (u₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact EvaluatesTo.cont hstep (by simpa [List.append_assoc] using hrest)

private lemma iterAlg_haltA_sweep {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) :
    ∀ (v₁ v₂ : List α), WordOver alph v₁ →
      StepMulti (iterAlg alph C A)
        (Sum.inr .runA :: itA v₁ ++ [Sum.inr .haltA] ++ itA v₂)
        (v₁.length + 1)
        (Sum.inr .reInit :: itA (v₁ ++ v₂)) := by
  intro v₁
  induction v₁ using list_rev_ind with
  | hnil =>
    intro v₂ _
    refine .single ?_
    let s := Sum.inr .runA :: itA [] ++ [Sum.inr .haltA] ++ itA v₂
    unfold iterAlg
    have hout : stepApply? (iterGroupOut alph) s = some (.cont (Sum.inr .reInit :: itA v₂)) := by
      unfold iterGroupOut
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hnO : Sum.inr .toOut ∉ s := by simp [s, itA]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnO)]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.final]) hnO]
      simp only [stepApply?, applyRuleFirst, Rule.ordinary, s, itA, List.map_nil]
      have hrep := replaceFirst_pair_right_eq (x := (Sum.inr IterAux.runA : α ⊕ IterAux α))
        (m := Sum.inr .haltA) (q := [Sum.inr .reInit]) (u := []) (v := itA v₂)
        (by simp) (by simp) (not_mem_itA_of_ne (fun _ => by simp) v₂)
      simp only [List.nil_append, List.cons_append, itA] at hrep ⊢
      rw [hrep]; rfl
    simpa [s] using step_append_of_some hout
  | hsnoc v₁' a ih =>
    intro v₂ hv₁
    have hv₁' : WordOver alph v₁' := fun x hx => hv₁ x (List.mem_append_left [a] hx)
    have ha : a ∈ alph := hv₁ a (List.mem_append_right v₁' (List.mem_singleton_self a))
    let s := Sum.inr .runA :: itA (v₁' ++ [a]) ++ [Sum.inr .haltA] ++ itA v₂
    have hstep : step (iterAlg alph C A) s =
        .cont (Sum.inr .runA :: itA v₁' ++ [Sum.inr .haltA] ++ itA (a :: v₂)) := by
      unfold iterAlg
      have hout : stepApply? (iterGroupOut alph) s =
          some (.cont (Sum.inr .runA :: itA v₁' ++ [Sum.inr .haltA] ++ itA (a :: v₂))) := by
        unfold iterGroupOut
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hnO : Sum.inr .toOut ∉ s := by simp [s, not_mem_itA_of_ne]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnO)]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.final]) hnO]
        rw [stepApply?]
        have hpre : Sum.inr .haltA ∉ Sum.inr .runA :: itA v₁' := by simp [not_mem_itA_of_ne]
        have hsuf : Sum.inr .haltA ∉ itA v₂ := not_mem_itA_of_ne (fun _ => by simp) v₂
        have hs_eq : s = (Sum.inr .runA :: itA v₁') ++
            [Sum.inr (.aLetter a), Sum.inr .haltA] ++ itA v₂ := by
          simp [s, itA, List.map_append, List.append_assoc]
        have hfirst : applyRuleFirst (Rule.ordinary [Sum.inr .runA, Sum.inr .haltA]
            [Sum.inr .reInit]) s = none := by
          rw [hs_eq]; exact replaceFirst_pair_right_ne (by simp) (by simp) hpre hsuf
        rw [hfirst, stepApply?_append]
        have hswap := stepApply?_swapLeft
          (f := fun x => (Sum.inr (IterAux.aLetter x) : α ⊕ IterAux α))
          (fun _ _ h => by cases h; rfl) (m := Sum.inr .haltA) (fun _ => by simp) ha hpre hsuf
        rw [hs_eq, hswap]
        simp [itA, List.append_assoc]
      exact step_append_of_some hout
    have hrest := ih (a :: v₂) hv₁'
    have hlen : (v₁' ++ [a]).length + 1 = (v₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using hrest)

private lemma iterAlg_reInit_loop {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) :
    ∀ (v₁ v₂ : List α), WordOver alph v₂ →
      StepMulti (iterAlg alph C A)
        (v₁.map Sum.inl ++ [Sum.inr .reInit] ++ itA v₂)
        (v₂.length + 1)
        ((v₁ ++ v₂).map Sum.inl) := by
  intro v₁ v₂
  induction v₂ generalizing v₁ with
  | nil =>
    intro _
    refine .single ?_
    let s := v₁.map Sum.inl ++ [Sum.inr .reInit] ++ itA []
    unfold iterAlg
    have hout : stepApply? (iterGroupOut alph) s = some (.cont (v₁.map Sum.inl)) := by
      unfold iterGroupOut
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hnO : Sum.inr .toOut ∉ s := by simp [s, itA, not_mem_map_inl_it]
      have hnA : Sum.inr .haltA ∉ s := by simp [s, itA, not_mem_map_inl_it]
      have hpre : (Sum.inr IterAux.reInit : α ⊕ IterAux α) ∉ v₁.map Sum.inl := not_mem_map_inl_it _ _
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnO)]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.final]) hnO]
      rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA)]
      rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        simp only [applyRuleFirst, Rule.ordinary, s, itA, List.map_nil, List.append_nil]
        exact replaceFirst_pair_left_end hpre)]
      simp only [stepApply?, applyRuleFirst, Rule.ordinary, s, itA, List.map_nil, List.append_nil]
      have hrep := replaceFirst_singleton_unique (m := (Sum.inr IterAux.reInit : α ⊕ IterAux α))
        (q := []) (u := v₁.map Sum.inl) (v := []) hpre (by simp)
      simp only [List.append_nil] at hrep
      rw [hrep]; rfl
    simpa [s, List.append_nil] using step_append_of_some hout
  | cons a v₂' ih =>
    intro hv₂
    have ha : a ∈ alph := hv₂ a (List.mem_cons_self ..)
    have hv₂' : WordOver alph v₂' := fun x hx => hv₂ x (List.mem_cons_of_mem a hx)
    let s := v₁.map Sum.inl ++ [Sum.inr .reInit] ++ itA (a :: v₂')
    have hstep : step (iterAlg alph C A) s =
        .cont ((v₁ ++ [a]).map Sum.inl ++ [Sum.inr .reInit] ++ itA v₂') := by
      unfold iterAlg
      have hout : stepApply? (iterGroupOut alph) s =
          some (.cont ((v₁ ++ [a]).map Sum.inl ++ [Sum.inr .reInit] ++ itA v₂')) := by
        unfold iterGroupOut
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hnO : Sum.inr .toOut ∉ s := by simp [s, not_mem_map_inl_it, not_mem_itA_of_ne]
        have hnA : Sum.inr .haltA ∉ s := by simp [s, not_mem_map_inl_it, not_mem_itA_of_ne]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnO)]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.final]) hnO]
        rw [stepApply?, applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA]
        rw [stepApply?_append, stepApply?_eq_none_iff.mpr (fun r hr => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnA)]
        rw [stepApply?_append]
        have hpre : (Sum.inr IterAux.reInit : α ⊕ IterAux α) ∉ v₁.map Sum.inl := not_mem_map_inl_it _ _
        have hsuf : Sum.inr .reInit ∉ itA v₂' := not_mem_itA_of_ne (fun _ => by simp) v₂'
        have hconv := stepApply?_convRight
          (f := fun x => (Sum.inr (IterAux.aLetter x) : α ⊕ IterAux α))
          (g := Sum.inl) (fun _ _ h => by cases h; rfl) (m := Sum.inr .reInit)
          (fun _ => by simp) ha hpre hsuf
        have hs_eq : s = v₁.map Sum.inl ++ [Sum.inr .reInit, Sum.inr (.aLetter a)] ++ itA v₂' := by
          simp [s, itA, List.append_assoc]
        rw [hs_eq, hconv]
        simp [List.map_append, List.append_assoc]
      exact step_append_of_some hout
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using ih (v₁ ++ [a]) hv₂')

/-! #### Simulation of `C` and `A` inside `iterAlg` -/

private lemma iterAlg_simA_step_cont {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) {u u' : List α} (hs : step A u = .cont u') :
    step (iterAlg alph C A) (Sum.inr .runA :: itA u) = .cont (Sum.inr .runA :: itA u') := by
  have happ : stepApply? A u = some (.cont u') := by
    unfold step at hs; cases h : stepApply? A u with
    | none => simp [h] at hs
    | some _ => rw [h] at hs; cases hs; rfl
  let s := Sum.inr .runA :: itA u
  unfold iterAlg
  rw [step_append_of_none (iterGroupOut_none (by simp [not_mem_itA_of_ne])
        (by simp [not_mem_itA_of_ne]) (by simp [not_mem_itA_of_ne]))]
  rw [step_append_of_none (iterGroupSwitch_none (by simp [not_mem_itA_of_ne])
        (by simp [not_mem_itA_of_ne]) (by simp [not_mem_itA_of_ne])
        (by simp [not_mem_itA_of_ne]))]
  rw [step_append_of_none (iterGroupDup_none (fun _ => by simp [not_mem_itA_of_ne])
        (by simp [not_mem_itA_of_ne]))]
  have hA := stepApply?_encAlg (enc := fun a => (Sum.inr (IterAux.aLetter a) : α ⊕ IterAux α))
    (fun _ _ h => by cases h; rfl) (runM := Sum.inr .runA) (haltM := Sum.inr .haltA)
    (fun _ => by simp) A u
  rw [happ] at hA; dsimp only at hA
  have hg : stepApply? (iterGroupA A) s = some (.cont (Sum.inr .runA :: itA u')) := by
    unfold iterGroupA; rw [stepApply?_append]; dsimp only [s, itA]; rw [hA]
  exact step_append_of_some hg

private lemma iterAlg_simA_stop_to_loop {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) (hA_alg : AlgOver alph A)
    {u v : List α} (hu : WordOver alph u) (hs : step A u = .stop v) :
    ∃ k, 0 < k ∧ StepMulti (iterAlg alph C A) (Sum.inr .runA :: itA u) k (v.map Sum.inl) := by
  have hv := wordOver_of_step_stop hA_alg hu hs
  let s := Sum.inr .runA :: itA u
  have hA := stepApply?_encAlg (enc := fun a => (Sum.inr (IterAux.aLetter a) : α ⊕ IterAux α))
    (fun _ _ h => by cases h; rfl) (runM := Sum.inr .runA) (haltM := Sum.inr .haltA)
    (fun _ => by simp) A u
  unfold step at hs
  cases happ : stepApply? A u with
  | none =>
    simp only [happ, Option.getD_none, StepResult.stop.injEq] at hs; subst hs
    rw [happ] at hA; dsimp only at hA
    have hstep : step (iterAlg alph C A) s = .cont (Sum.inr .reInit :: itA u) := by
      unfold iterAlg
      rw [step_append_of_none (iterGroupOut_none (by simp [s, not_mem_itA_of_ne])
            (by simp [s, not_mem_itA_of_ne]) (by simp [s, not_mem_itA_of_ne]))]
      rw [step_append_of_none (iterGroupSwitch_none (by simp [s, not_mem_itA_of_ne])
            (by simp [s, not_mem_itA_of_ne]) (by simp [s, not_mem_itA_of_ne])
            (by simp [s, not_mem_itA_of_ne]))]
      rw [step_append_of_none (iterGroupDup_none (fun _ => by simp [s, not_mem_itA_of_ne])
            (by simp [s, not_mem_itA_of_ne]))]
      have hg : stepApply? (iterGroupA A) s = some (.cont (Sum.inr .reInit :: itA u)) := by
        unfold iterGroupA; rw [stepApply?_append]; dsimp only [s, itA]; rw [hA]
        simp only [stepApply?, applyRuleFirst, Rule.ordinary]
        have hrep := replaceFirst_singleton_unique (m := (Sum.inr IterAux.runA : α ⊕ IterAux α))
          (q := [Sum.inr .reInit]) (u := []) (v := itA u) (by simp)
          (not_mem_itA_of_ne (fun _ => by simp) u)
        simp only [List.nil_append, List.cons_append, itA] at hrep
        rw [hrep]; rfl
      exact step_append_of_some hg
    have hre : StepMulti (iterAlg alph C A) (Sum.inr .reInit :: itA u) (u.length + 1)
        (u.map Sum.inl) := by simpa using iterAlg_reInit_loop alph C A [] u hu
    exact ⟨_, by omega, (StepMulti.single hstep).trans hre⟩
  | some res =>
    rw [happ] at hs; cases hs; rw [happ] at hA
    obtain ⟨v₁, v₂, hv_eq, hA_eq⟩ := hA
    have hv₁ := (wordOver_append.mp (hv_eq ▸ hv)).1
    have hstep : step (iterAlg alph C A) s =
        .cont (Sum.inr .runA :: itA v₁ ++ [Sum.inr .haltA] ++ itA v₂) := by
      unfold iterAlg
      rw [step_append_of_none (iterGroupOut_none (by simp [s, not_mem_itA_of_ne])
            (by simp [s, not_mem_itA_of_ne]) (by simp [s, not_mem_itA_of_ne]))]
      rw [step_append_of_none (iterGroupSwitch_none (by simp [s, not_mem_itA_of_ne])
            (by simp [s, not_mem_itA_of_ne]) (by simp [s, not_mem_itA_of_ne])
            (by simp [s, not_mem_itA_of_ne]))]
      rw [step_append_of_none (iterGroupDup_none (fun _ => by simp [s, not_mem_itA_of_ne])
            (by simp [s, not_mem_itA_of_ne]))]
      have hg : stepApply? (iterGroupA A) s =
          some (.cont (Sum.inr .runA :: itA v₁ ++ [Sum.inr .haltA] ++ itA v₂)) := by
        unfold iterGroupA; rw [stepApply?_append]; dsimp only [s, itA]; rw [hA_eq]
      exact step_append_of_some hg
    have hsw := iterAlg_haltA_sweep alph C A v₁ v₂ hv₁
    rw [← hv_eq] at hsw
    have hre : StepMulti (iterAlg alph C A) (Sum.inr .reInit :: itA v) (v.length + 1)
        (v.map Sum.inl) := by simpa using iterAlg_reInit_loop alph C A [] v hv
    exact ⟨_, by omega, ((StepMulti.single hstep).trans hsw).trans hre⟩

private lemma iterAlg_simC_step_cont {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) (w : List α) {u u' : List α}
    (hs : step C u = .cont u') :
    step (iterAlg alph C A) (itSave w ++ [Sum.inr .runC] ++ itC u) =
      .cont (itSave w ++ [Sum.inr .runC] ++ itC u') := by
  have happ : stepApply? C u = some (.cont u') := by
    unfold step at hs; cases h : stepApply? C u with
    | none => simp [h] at hs
    | some _ => rw [h] at hs; cases hs; rfl
  let s := itSave w ++ [Sum.inr .runC] ++ itC u
  unfold iterAlg
  rw [step_append_of_none (iterGroupOut_none
        (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne])
        (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne])
        (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
  rw [step_append_of_none (iterGroupSwitch_none
        (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne])
        (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne])
        (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne])
        (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
  rw [step_append_of_none (iterGroupDup_none
        (fun _ => by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne])
        (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
  rw [step_append_of_none (iterGroupA_none
        (by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne])
        (fun _ => by simp [not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
  have hC := stepApply?_encAlg_frame
    (enc := fun a => (Sum.inr (IterAux.cLetter a) : α ⊕ IterAux α))
    (fun _ _ h => by cases h; rfl) (runM := Sum.inr .runC) (haltM := Sum.inr .haltC)
    (fun _ => by simp) (pref := itSave w) (suff := [])
    (not_mem_itSave_of_ne (fun _ => by simp) w) (fun _ => not_mem_itSave_of_ne (fun _ => by simp) w)
    (by simp) (fun _ => by simp) C u
  rw [happ] at hC; dsimp only at hC
  have hg : stepApply? (iterGroupC C) s =
      some (.cont (itSave w ++ [Sum.inr .runC] ++ itC u')) := by
    unfold iterGroupC; rw [stepApply?_append]
    have hs_eq : s = itSave w ++ (Sum.inr .runC :: itC u) ++ [] := by simp [s, List.append_assoc]
    rw [hs_eq]; dsimp only [itC] at hC ⊢; rw [hC]
    simp [List.append_assoc]
  exact step_append_of_some hg

private lemma iterAlg_simC_stop_to_checkC {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) (hC_alg : AlgOver alph C)
    (w : List α) {u r : List α} (hu : WordOver alph u) (hs : step C u = .stop r) :
    ∃ k, 0 < k ∧ StepMulti (iterAlg alph C A)
      (itSave w ++ [Sum.inr .runC] ++ itC u) k
      (itSave w ++ [Sum.inr .checkC] ++ itC r) := by
  have hr := wordOver_of_step_stop hC_alg hu hs
  let s := itSave w ++ [Sum.inr .runC] ++ itC u
  have hC := stepApply?_encAlg_frame
    (enc := fun a => (Sum.inr (IterAux.cLetter a) : α ⊕ IterAux α))
    (fun _ _ h => by cases h; rfl) (runM := Sum.inr .runC) (haltM := Sum.inr .haltC)
    (fun _ => by simp) (pref := itSave w) (suff := [])
    (not_mem_itSave_of_ne (fun _ => by simp) w) (fun _ => not_mem_itSave_of_ne (fun _ => by simp) w)
    (by simp) (fun _ => by simp) C u
  unfold step at hs
  cases happ : stepApply? C u with
  | none =>
    simp only [happ, Option.getD_none, StepResult.stop.injEq] at hs; subst hs
    rw [happ] at hC; dsimp only at hC
    have hstep : step (iterAlg alph C A) s = .cont (itSave w ++ [Sum.inr .checkC] ++ itC u) := by
      unfold iterAlg
      rw [step_append_of_none (iterGroupOut_none
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
      rw [step_append_of_none (iterGroupSwitch_none
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
      rw [step_append_of_none (iterGroupDup_none
            (fun _ => by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
      rw [step_append_of_none (iterGroupA_none
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (fun _ => by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
      have hg : stepApply? (iterGroupC C) s =
          some (.cont (itSave w ++ [Sum.inr .checkC] ++ itC u)) := by
        unfold iterGroupC; rw [stepApply?_append]
        have hs_eq : s = itSave w ++ (Sum.inr .runC :: itC u) ++ [] := by simp [s, List.append_assoc]
        rw [hs_eq]; dsimp only [itC] at hC ⊢; rw [hC]
        simp only [stepApply?, applyRuleFirst, Rule.ordinary, List.append_nil]
        have hrep := replaceFirst_singleton_unique (m := (Sum.inr IterAux.runC : α ⊕ IterAux α))
          (q := [Sum.inr .checkC]) (u := itSave w) (v := itC u)
          (not_mem_itSave_of_ne (fun _ => by simp) w) (not_mem_itC_of_ne (fun _ => by simp) u)
        simp only [List.append_assoc, List.cons_append, List.nil_append, itC] at hrep ⊢
        rw [hrep]; rfl
      exact step_append_of_some hg
    exact ⟨1, by omega, StepMulti.single hstep⟩
  | some res =>
    rw [happ] at hs; cases hs; rw [happ] at hC
    obtain ⟨r₁, r₂, hr_eq, hC_eq⟩ := hC
    have hr₁ := (wordOver_append.mp (hr_eq ▸ hr)).1
    have hstep : step (iterAlg alph C A) s =
        .cont (itSave w ++ [Sum.inr .runC] ++ itC r₁ ++ [Sum.inr .haltC] ++ itC r₂) := by
      unfold iterAlg
      rw [step_append_of_none (iterGroupOut_none
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
      rw [step_append_of_none (iterGroupSwitch_none
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
      rw [step_append_of_none (iterGroupDup_none
            (fun _ => by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
      rw [step_append_of_none (iterGroupA_none
            (by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne])
            (fun _ => by simp [s, not_mem_itSave_of_ne, not_mem_itC_of_ne]))]
      have hg : stepApply? (iterGroupC C) s =
          some (.cont (itSave w ++ [Sum.inr .runC] ++ itC r₁ ++ [Sum.inr .haltC] ++ itC r₂)) := by
        unfold iterGroupC; rw [stepApply?_append]
        have hs_eq : s = itSave w ++ (Sum.inr .runC :: itC u) ++ [] := by simp [s, List.append_assoc]
        rw [hs_eq]; dsimp only [itC] at hC_eq ⊢; rw [hC_eq]
        simp [List.append_assoc]
      exact step_append_of_some hg
    have hsw := iterAlg_haltC_sweep alph C A w r₁ r₂ hr₁
    rw [← hr_eq] at hsw
    exact ⟨_, by omega, (StepMulti.single hstep).trans hsw⟩

private lemma iterAlg_simC_forward {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) (hC_alg : AlgOver alph C) (w : List α)
    {u r : List α} {n : ℕ} (hu : WordOver alph u) (he : EvaluatesTo C u n r) :
    ∃ k, StepMulti (iterAlg alph C A)
      (itSave w ++ [Sum.inr .runC] ++ itC u) k
      (itSave w ++ [Sum.inr .checkC] ++ itC r) := by
  induction he with
  | stop hs =>
    obtain ⟨k, _, hm⟩ := iterAlg_simC_stop_to_checkC alph C A hC_alg w hu hs
    exact ⟨k, hm⟩
  | cont hs _ ih =>
    obtain ⟨k, hm⟩ := ih (wordOver_of_step_cont hC_alg hu hs)
    exact ⟨k + 1, .cons (iterAlg_simC_step_cont alph C A w hs) hm⟩

private lemma iterAlg_simA_forward {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) (hA_alg : AlgOver alph A)
    {u v : List α} {n : ℕ} (hu : WordOver alph u) (he : EvaluatesTo A u n v) :
    ∃ k, StepMulti (iterAlg alph C A) (Sum.inr .runA :: itA u) k (v.map Sum.inl) := by
  induction he with
  | stop hs =>
    obtain ⟨k, _, hm⟩ := iterAlg_simA_stop_to_loop alph C A hA_alg hu hs
    exact ⟨k, hm⟩
  | cont hs _ ih =>
    obtain ⟨k, hm⟩ := ih (wordOver_of_step_cont hA_alg hu hs)
    exact ⟨k + 1, .cons (iterAlg_simA_step_cont alph C A hs) hm⟩

private lemma iterAlg_simC_backward {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) (hC_alg : AlgOver alph C) (w : List α) (m : ℕ) :
    ∀ {u : List α} {out : List (α ⊕ IterAux α)}, WordOver alph u →
      EvaluatesTo (iterAlg alph C A) (itSave w ++ [Sum.inr .runC] ++ itC u) m out →
      ∃ r m', m' < m ∧ Computes C u r ∧
        EvaluatesTo (iterAlg alph C A) (itSave w ++ [Sum.inr .checkC] ++ itC r) m' out := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u out hu he
    cases hs : step C u with
    | stop r =>
      obtain ⟨k, hkpos, hm⟩ := iterAlg_simC_stop_to_checkC alph C A hC_alg w hu hs
      obtain ⟨hkm, he'⟩ := evaluatesTo_of_stepMulti_inv hm he
      have hmpos := evaluatesTo_pos he
      exact ⟨r, m - k, by omega, ⟨1, .stop hs⟩, he'⟩
    | cont u' =>
      have hstep := iterAlg_simC_step_cont alph C A w hs
      cases he with
      | stop hstop => rw [hstep] at hstop; cases hstop
      | cont hcont hrest =>
        rw [hstep] at hcont; cases hcont
        obtain ⟨r, m', hm'lt, ⟨n, hn⟩, he'⟩ :=
          ih _ (Nat.lt_succ_self _) (wordOver_of_step_cont hC_alg hu hs) hrest
        exact ⟨r, m', by omega, ⟨n + 1, .cont hs hn⟩, he'⟩

private lemma iterAlg_simA_backward {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α) (hA_alg : AlgOver alph A) (m : ℕ) :
    ∀ {u : List α} {out : List (α ⊕ IterAux α)}, WordOver alph u →
      EvaluatesTo (iterAlg alph C A) (Sum.inr .runA :: itA u) m out →
      ∃ v m', m' < m ∧ Computes A u v ∧
        EvaluatesTo (iterAlg alph C A) (v.map Sum.inl) m' out := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u out hu he
    cases hs : step A u with
    | stop v =>
      obtain ⟨k, hkpos, hm⟩ := iterAlg_simA_stop_to_loop alph C A hA_alg hu hs
      obtain ⟨hkm, he'⟩ := evaluatesTo_of_stepMulti_inv hm he
      have hmpos := evaluatesTo_pos he
      exact ⟨v, m - k, by omega, ⟨1, .stop hs⟩, he'⟩
    | cont u' =>
      have hstep := iterAlg_simA_step_cont alph C A hs
      cases he with
      | stop hstop => rw [hstep] at hstop; cases hstop
      | cont hcont hrest =>
        rw [hstep] at hcont; cases hcont
        obtain ⟨v, m', hm'lt, ⟨n, hn⟩, he'⟩ :=
          ih _ (Nat.lt_succ_self _) (wordOver_of_step_cont hA_alg hu hs) hrest
        exact ⟨v, m', by omega, ⟨n + 1, .cont hs hn⟩, he'⟩

private lemma iterAlg_backward {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α)
    (hC_alg : AlgOver alph C) (hA_alg : AlgOver alph A) (m : ℕ) :
    ∀ {w : List α} {out : List (α ⊕ IterAux α)}, WordOver alph w →
      EvaluatesTo (iterAlg alph C A) (w.map Sum.inl) m out →
      ∃ v, out = v.map Sum.inl ∧ IterComputes C A w v := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro w out hw he
    obtain ⟨k0, hk0pos, hm0⟩ := iterAlg_phase0_to_C alph C A hw
    obtain ⟨hk0m, heC⟩ := evaluatesTo_of_stepMulti_inv hm0 he
    obtain ⟨r, m1, hm1lt, hCr, he_chk⟩ := iterAlg_simC_backward alph C A hC_alg w (m - k0) hw heC
    have hr := wordOver_of_computes hC_alg hw hCr
    cases r with
    | nil =>
      have h1 := StepMulti.single (iterAlg_checkC_nil alph C A w)
      have h2 : EvaluatesTo (iterAlg alph C A) (itSave w ++ [Sum.inr .toOut])
          (w.length + 1) (w.map Sum.inl) := by
        simpa using iterAlg_toOut_loop alph C A w [] hw
      have he_chk' : EvaluatesTo (iterAlg alph C A) (itSave w ++ [Sum.inr .checkC]) m1 out := by
        simpa [itC] using he_chk
      have he_res := evaluatesTo_of_stepMulti h1 h2
      exact ⟨w, (evaluatesTo_deterministic he_chk' he_res).2, .done hCr⟩
    | cons a r' =>
      have ha : a ∈ alph := hr a (List.mem_cons_self ..)
      have hr' : WordOver alph r' := fun x hx => hr x (List.mem_cons_of_mem a hx)
      have h1 := StepMulti.single (iterAlg_checkC_cons alph C A w ha r')
      have h2 := iterAlg_eraseC_loop alph C A w r' hr'
      have h3 : StepMulti (iterAlg alph C A) (itSave w ++ [Sum.inr .toA]) (w.length + 1)
          (Sum.inr .runA :: itA w) := by
        simpa [itA] using iterAlg_toA_loop alph C A w [] hw
      obtain ⟨_, heA⟩ := evaluatesTo_of_stepMulti_inv ((h1.trans h2).trans h3) he_chk
      obtain ⟨w', m2, hm2lt, hAw', he_next⟩ :=
        iterAlg_simA_backward alph C A hA_alg _ hw heA
      have hw' := wordOver_of_computes hA_alg hw hAw'
      have hm2_lt_m : m2 < m := by omega
      obtain ⟨v, hout, hiter⟩ := ih m2 hm2_lt_m hw' he_next
      exact ⟨v, hout, .step hCr (List.cons_ne_nil a r') hAw' hiter⟩

private lemma iterAlg_forward {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α)
    (hC_alg : AlgOver alph C) (hA_alg : AlgOver alph A)
    {w out : List α} (hw : WordOver alph w) (hiter : IterComputes C A w out) :
    Computes (iterAlg alph C A) (w.map Sum.inl) (out.map Sum.inl) := by
  induction hiter with
  | done hC =>
    rename_i w₀
    obtain ⟨nC, heC⟩ := hC
    obtain ⟨k0, _, hm0⟩ := iterAlg_phase0_to_C alph C A hw
    obtain ⟨kC, hmC⟩ := iterAlg_simC_forward alph C A hC_alg w₀ hw heC
    have hmC' : StepMulti (iterAlg alph C A) (itSave w₀ ++ [Sum.inr .runC] ++ itC w₀) kC
        (itSave w₀ ++ [Sum.inr .checkC]) := by simpa [itC] using hmC
    have h1 := StepMulti.single (iterAlg_checkC_nil alph C A w₀)
    have h2 : EvaluatesTo (iterAlg alph C A) (itSave w₀ ++ [Sum.inr .toOut])
        (w₀.length + 1) (w₀.map Sum.inl) := by
      simpa using iterAlg_toOut_loop alph C A w₀ [] hw
    exact (computes_iff_of_stepMulti ((hm0.trans hmC').trans h1)).mpr ⟨_, h2⟩
  | @step w₀ r w' out₀ hCr hrne hAw' _ ih =>
    have hr := wordOver_of_computes hC_alg hw hCr
    have hw' := wordOver_of_computes hA_alg hw hAw'
    obtain ⟨nC, heC⟩ := hCr
    obtain ⟨nA, heA⟩ := hAw'
    cases r with
    | nil => exact absurd rfl hrne
    | cons a r' =>
      have ha : a ∈ alph := hr a (List.mem_cons_self ..)
      have hr' : WordOver alph r' := fun x hx => hr x (List.mem_cons_of_mem a hx)
      obtain ⟨k0, _, hm0⟩ := iterAlg_phase0_to_C alph C A hw
      obtain ⟨kC, hmC⟩ := iterAlg_simC_forward alph C A hC_alg w₀ hw heC
      have h1 := StepMulti.single (iterAlg_checkC_cons alph C A w₀ ha r')
      have h2 := iterAlg_eraseC_loop alph C A w₀ r' hr'
      have h3 : StepMulti (iterAlg alph C A) (itSave w₀ ++ [Sum.inr .toA]) (w₀.length + 1)
          (Sum.inr .runA :: itA w₀) := by
        simpa [itA] using iterAlg_toA_loop alph C A w₀ [] hw
      obtain ⟨kA, hmA⟩ := iterAlg_simA_forward alph C A hA_alg hw heA
      exact (computes_iff_of_stepMulti (((((hm0.trans hmC).trans h1).trans h2).trans h3).trans hmA)).mpr
        (ih hw')

/-- **Markov's Iteration / While-Loop Combination Theorem (full output characterization):**
for every word `w` over `alph`, `iterAlg alph C A` halts on `w.map Sum.inl` with `out` iff
`out = v.map Sum.inl` and `IterComputes C A w v`. -/
theorem iterAlg_iff_any {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α)
    (hC_alg : AlgOver alph C) (hA_alg : AlgOver alph A)
    {w : List α} (hw : WordOver alph w) (out : List (α ⊕ IterAux α)) :
    Computes (iterAlg alph C A) (w.map Sum.inl) out ↔
      ∃ v, out = v.map Sum.inl ∧ IterComputes C A w v := by
  constructor
  · rintro ⟨m, he⟩
    exact iterAlg_backward alph C A hC_alg hA_alg m hw he
  · rintro ⟨v, rfl, hiter⟩
    exact iterAlg_forward alph C A hC_alg hA_alg hw hiter

/-- **Markov's Iteration / While-Loop Combination Theorem:**
`iterAlg alph C A` computes `w ↦ out` (on `Sum.inl`-embedded words) iff `IterComputes C A w out`. -/
theorem iterAlg_iff {α : Type*} [DecidableEq α]
    (alph : List α) (C A : NormalAlgorithm α)
    (hC_alg : AlgOver alph C) (hA_alg : AlgOver alph A)
    {w : List α} (hw : WordOver alph w) (out : List α) :
    Computes (iterAlg alph C A) (w.map Sum.inl) (out.map Sum.inl) ↔ IterComputes C A w out := by
  rw [iterAlg_iff_any alph C A hC_alg hA_alg hw]
  constructor
  · rintro ⟨v, hv, hiter⟩
    have hveq : out = v := List.map_injective_iff.mpr sum_inl_injective hv
    exact hveq ▸ hiter
  · intro hiter
    exact ⟨out, rfl, hiter⟩

/-- Corollary of Markov's Iteration Theorem when `alph` enumerates the entire alphabet `α`. -/
theorem iterAlg_iff_of_complete {α : Type*} [DecidableEq α]
    (alph : List α) (halph : ∀ a : α, a ∈ alph)
    (C A : NormalAlgorithm α) (w out : List α) :
    Computes (iterAlg alph C A) (w.map Sum.inl) (out.map Sum.inl) ↔ IterComputes C A w out :=
  iterAlg_iff alph C A
    (fun _ _ => ⟨fun a _ => halph a, fun a _ => halph a⟩)
    (fun _ _ => ⟨fun a _ => halph a, fun a _ => halph a⟩)
    (fun a _ => halph a) out

/-! ### 8. Markov's Universal Normal Algorithm Theorem (Markov 1954, Ch. IV, Theorem 1) -/

/-- Active control heads for Markov's universal normal algorithm `universalAlg alph`.
At every runtime configuration, at most one `UnivAlpha.ctrl c` occurs on the tape, so all
other control blocks are automatically non-interfering. -/
inductive UnivCtrl (α : Type*) : Type _ where
  | initConv
  | initBack
  | progRewind
  | ruleStart
  | pCur
  | ask (a : α)
  | ok
  | wUndo
  | wAdv
  | wRewind
  | pReset
  | pRewind
  | pNext
  | pRewindNext
  | pSkip
  | pRestore
  | goDel
  | wDel
  | goQ
  | qCur
  | put (a : α)
  | qRestore
  | checkTag
  | goResetOrd
  | wClean
  | goHalt
  | wCleanHalt
  | haltErase
  | outConv
  deriving DecidableEq, Repr

/-- Fixed extended alphabet for Markov's universal normal algorithm over base alphabet `α`.
Independent of the simulated algorithm `A`. -/
inductive UnivAlpha (α : Type*) : Type _ where
  | letter (a : α)
  | ordTag
  | finTag
  | pLet (a : α)
  | arrow
  | qLet (a : α)
  | ruleEnd
  | progSep
  | sep
  | wLet (a : α)
  | wDone (a : α)
  | wMatched (a : α)
  | pMatched (a : α)
  | qDone (a : α)
  | pWait
  | qWait
  | wCur
  | wInsert
  | ctrl (c : UnivCtrl α)
  deriving DecidableEq, Repr

/-- Tag symbol encoding whether a substitution formula is ordinary (`ordTag`) or concluding
(`finTag`). -/
def encodeTag {α : Type*} (isFinal : Bool) : UnivAlpha α :=
  if isFinal then .finTag else .ordTag

/-- Canonical transcription of a single substitution formula `r` into `UnivAlpha α`. -/
def encodeRule {α : Type*} (r : Rule α) : List (UnivAlpha α) :=
  [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd]

/-- Canonical transcription (encoding) of an arbitrary normal algorithm `A` over `α` as a single
word over the fixed extended alphabet `UnivAlpha α`. -/
def encodeAlg {α : Type*} (A : NormalAlgorithm α) : List (UnivAlpha α) :=
  A.flatMap encodeRule

/-- Encoded input pair `(A, w)` fed to the universal normal algorithm `universalAlg alph`. -/
def encodeInput {α : Type*} (A : NormalAlgorithm α) (w : List α) : List (UnivAlpha α) :=
  encodeAlg A ++ [.progSep] ++ w.map .letter

/-- Finite list of all symbols that can occur in `encodeAlg A` for `AlgOver alph A`. -/
def univProgSyms {α : Type*} (alph : List α) : List (UnivAlpha α) :=
  [.ordTag, .finTag, .arrow, .ruleEnd] ++ alph.map .pLet ++ alph.map .qLet

/-- Symbols a rightward messenger may cross before reaching `.wCur` or `.wInsert`. -/
def univRightPass {α : Type*} (alph : List α) : List (UnivAlpha α) :=
  univProgSyms alph ++ [.sep, .qWait]
    ++ alph.map .pMatched ++ alph.map .qDone ++ alph.map .wDone ++ alph.map .wMatched

/-- Symbols a leftward messenger may cross before reaching `.pWait` or `.qWait`. -/
def univLeftPass {α : Type*} (alph : List α) : List (UnivAlpha α) :=
  univProgSyms alph ++ [.sep, .wCur]
    ++ alph.map .pMatched ++ alph.map .qDone ++ alph.map .wDone ++ alph.map .wMatched
    ++ alph.map .wLet

/-- Symbols appearing inside the body `P → Q` of a single encoded rule before `.ruleEnd`. -/
def univRuleBody {α : Type*} (alph : List α) : List (UnivAlpha α) :=
  [.arrow] ++ alph.map .pLet ++ alph.map .qLet

/-- Rule block for each active control head `c : UnivCtrl α` of `universalAlg alph`.
Every rule in `univCtrlBlock alph c` contains `.ctrl c` on its left-hand side. -/
def univCtrlBlock {α : Type*} (alph : List α) : UnivCtrl α → NormalAlgorithm (UnivAlpha α)
  | .initConv =>
      (alph.map fun a => Rule.ordinary [.ctrl .initConv, .letter a] [.wLet a, .ctrl .initConv])
      ++ [Rule.ordinary [.ctrl .initConv] [.ctrl .initBack]]
  | .initBack =>
      [Rule.ordinary [.sep, .ctrl .initBack] [.ctrl .progRewind, .sep, .wCur]]
      ++ (alph.map fun a => Rule.ordinary [.wLet a, .ctrl .initBack] [.ctrl .initBack, .wLet a])
  | .progRewind =>
      ((univProgSyms alph).map fun s =>
        Rule.ordinary [s, .ctrl .progRewind] [.ctrl .progRewind, s])
      ++ [Rule.ordinary [.ctrl .progRewind] [.ctrl .ruleStart]]
  | .ruleStart =>
      [ Rule.ordinary [.ctrl .ruleStart, .ordTag] [.ordTag, .ctrl .pCur]
      , Rule.ordinary [.ctrl .ruleStart, .finTag] [.finTag, .ctrl .pCur]
      , Rule.ordinary [.ctrl .ruleStart, .sep, .wCur] [.ctrl .haltErase] ]
  | .pCur =>
      [Rule.ordinary [.ctrl .pCur, .arrow] [.ctrl .pRestore, .arrow, .qWait]]
      ++ (alph.map fun a =>
            Rule.ordinary [.ctrl .pCur, .pLet a] [.pMatched a, .pWait, .ctrl (.ask a)])
  | .ask a =>
      [ Rule.ordinary [.ctrl (.ask a), .wCur, .wLet a] [.ctrl .ok, .wMatched a, .wCur]
      , Rule.ordinary [.ctrl (.ask a), .wCur] [.ctrl .wUndo] ]
      ++ ((univRightPass alph).map fun s =>
            Rule.ordinary [.ctrl (.ask a), s] [s, .ctrl (.ask a)])
  | .ok =>
      [Rule.ordinary [.pWait, .ctrl .ok] [.ctrl .pCur]]
      ++ ((univLeftPass alph).map fun s => Rule.ordinary [s, .ctrl .ok] [.ctrl .ok, s])
  | .wUndo =>
      (alph.map fun a => Rule.ordinary [.wMatched a, .ctrl .wUndo] [.ctrl .wUndo, .wLet a])
      ++ [Rule.ordinary [.ctrl .wUndo] [.ctrl .wAdv]]
  | .wAdv =>
      (alph.map fun a => Rule.ordinary [.ctrl .wAdv, .wLet a] [.ctrl .pReset, .wDone a, .wCur])
      ++ [Rule.ordinary [.ctrl .wAdv] [.ctrl .wRewind]]
  | .wRewind =>
      [Rule.ordinary [.sep, .ctrl .wRewind] [.ctrl .pNext, .sep, .wCur]]
      ++ (alph.map fun a => Rule.ordinary [.wDone a, .ctrl .wRewind] [.ctrl .wRewind, .wLet a])
  | .pReset =>
      [Rule.ordinary [.pWait, .ctrl .pReset] [.ctrl .pRewind]]
      ++ ((univLeftPass alph).map fun s =>
            Rule.ordinary [s, .ctrl .pReset] [.ctrl .pReset, s])
  | .pRewind =>
      [ Rule.ordinary [.ordTag, .ctrl .pRewind] [.ordTag, .ctrl .pCur]
      , Rule.ordinary [.finTag, .ctrl .pRewind] [.finTag, .ctrl .pCur] ]
      ++ (alph.map fun a =>
            Rule.ordinary [.pMatched a, .ctrl .pRewind] [.ctrl .pRewind, .pLet a])
  | .pNext =>
      [Rule.ordinary [.pWait, .ctrl .pNext] [.ctrl .pRewindNext]]
      ++ ((univLeftPass alph).map fun s => Rule.ordinary [s, .ctrl .pNext] [.ctrl .pNext, s])
  | .pRewindNext =>
      [ Rule.ordinary [.ordTag, .ctrl .pRewindNext] [.ordTag, .ctrl .pSkip]
      , Rule.ordinary [.finTag, .ctrl .pRewindNext] [.finTag, .ctrl .pSkip] ]
      ++ (alph.map fun a =>
            Rule.ordinary [.pMatched a, .ctrl .pRewindNext] [.ctrl .pRewindNext, .pLet a])
  | .pSkip =>
      [Rule.ordinary [.ctrl .pSkip, .ruleEnd] [.ruleEnd, .ctrl .ruleStart]]
      ++ ((univRuleBody alph).map fun s => Rule.ordinary [.ctrl .pSkip, s] [s, .ctrl .pSkip])
  | .pRestore =>
      [ Rule.ordinary [.ordTag, .ctrl .pRestore] [.ordTag, .ctrl .goDel]
      , Rule.ordinary [.finTag, .ctrl .pRestore] [.finTag, .ctrl .goDel] ]
      ++ (alph.map fun a =>
            Rule.ordinary [.pMatched a, .ctrl .pRestore] [.ctrl .pRestore, .pLet a])
  | .goDel =>
      [Rule.ordinary [.ctrl .goDel, .wCur] [.ctrl .wDel]]
      ++ ((univRightPass alph).map fun s => Rule.ordinary [.ctrl .goDel, s] [s, .ctrl .goDel])
  | .wDel =>
      (alph.map fun a => Rule.ordinary [.wMatched a, .ctrl .wDel] [.ctrl .wDel])
      ++ [Rule.ordinary [.ctrl .wDel] [.ctrl .goQ, .wInsert]]
  | .goQ =>
      [Rule.ordinary [.qWait, .ctrl .goQ] [.ctrl .qCur]]
      ++ ((univLeftPass alph).map fun s => Rule.ordinary [s, .ctrl .goQ] [.ctrl .goQ, s])
  | .qCur =>
      [Rule.ordinary [.ctrl .qCur, .ruleEnd] [.ctrl .qRestore, .ruleEnd]]
      ++ (alph.map fun a =>
            Rule.ordinary [.ctrl .qCur, .qLet a] [.qDone a, .qWait, .ctrl (.put a)])
  | .put a =>
      [Rule.ordinary [.ctrl (.put a), .wInsert] [.ctrl .goQ, .wDone a, .wInsert]]
      ++ ((univRightPass alph).map fun s =>
            Rule.ordinary [.ctrl (.put a), s] [s, .ctrl (.put a)])
  | .qRestore =>
      [Rule.ordinary [.arrow, .ctrl .qRestore] [.ctrl .checkTag, .arrow]]
      ++ (alph.map fun a =>
            Rule.ordinary [.qDone a, .ctrl .qRestore] [.ctrl .qRestore, .qLet a])
  | .checkTag =>
      [ Rule.ordinary [.ordTag, .ctrl .checkTag] [.ordTag, .ctrl .goResetOrd]
      , Rule.ordinary [.finTag, .ctrl .checkTag] [.finTag, .ctrl .goHalt] ]
      ++ (alph.map fun a =>
            Rule.ordinary [.pLet a, .ctrl .checkTag] [.ctrl .checkTag, .pLet a])
  | .goResetOrd =>
      [Rule.ordinary [.ctrl .goResetOrd, .wInsert] [.ctrl .wClean]]
      ++ ((univRightPass alph).map fun s =>
            Rule.ordinary [.ctrl .goResetOrd, s] [s, .ctrl .goResetOrd])
  | .wClean =>
      [Rule.ordinary [.sep, .ctrl .wClean] [.ctrl .progRewind, .sep, .wCur]]
      ++ (alph.map fun a => Rule.ordinary [.wDone a, .ctrl .wClean] [.ctrl .wClean, .wLet a])
  | .goHalt =>
      [Rule.ordinary [.ctrl .goHalt, .wInsert] [.ctrl .wCleanHalt]]
      ++ ((univRightPass alph).map fun s =>
            Rule.ordinary [.ctrl .goHalt, s] [s, .ctrl .goHalt])
  | .wCleanHalt =>
      [Rule.ordinary [.sep, .ctrl .wCleanHalt] [.ctrl .haltErase]]
      ++ (alph.map fun a =>
            Rule.ordinary [.wDone a, .ctrl .wCleanHalt] [.ctrl .wCleanHalt, .wLet a])
  | .haltErase =>
      ((univProgSyms alph).map fun s => Rule.ordinary [s, .ctrl .haltErase] [.ctrl .haltErase])
      ++ [Rule.ordinary [.ctrl .haltErase] [.ctrl .outConv]]
  | .outConv =>
      (alph.map fun a => Rule.ordinary [.ctrl .outConv, .wLet a] [.letter a, .ctrl .outConv])
      ++ [Rule.final [.ctrl .outConv] []]

/-- Complete list of active control heads for `universalAlg alph`. -/
def allUnivCtrls {α : Type*} (alph : List α) : List (UnivCtrl α) :=
  [ .initConv, .initBack, .progRewind, .ruleStart, .pCur, .ok, .wUndo, .wAdv,
    .wRewind, .pReset, .pRewind, .pNext, .pRewindNext, .pSkip, .pRestore,
    .goDel, .wDel, .goQ, .qCur, .qRestore, .checkTag, .goResetOrd, .wClean,
    .goHalt, .wCleanHalt, .haltErase, .outConv ]
  ++ alph.map .ask
  ++ alph.map .put

/-- **Markov's Universal Normal Algorithm** (Markov 1954, Ch. IV, Theorem 1):
a single fixed normal algorithm depending *only* on the finite alphabet `alph` (and independent
of the simulated algorithm `A`) that simulates every normal algorithm `A` over `alph` on every
word `w` over `alph` via `encodeInput A w`. -/
def universalAlg {α : Type*} (alph : List α) : NormalAlgorithm (UnivAlpha α) :=
  (allUnivCtrls alph).flatMap (univCtrlBlock alph)
  ++ [Rule.ordinary [.progSep] [.sep, .ctrl .initConv]]

/-! #### Structural invariants and single-dispatch lemma for `universalAlg` -/

private def NoCtrl {α : Type*} (l : List (UnivAlpha α)) : Prop :=
  ∀ c, UnivAlpha.ctrl c ∉ l

private lemma noCtrl_nil {α : Type*} : NoCtrl ([] : List (UnivAlpha α)) :=
  fun _ h => nomatch h

private lemma noCtrl_cons {α : Type*} {x : UnivAlpha α} {l : List (UnivAlpha α)} :
    NoCtrl (x :: l) ↔ (∀ c, x ≠ .ctrl c) ∧ NoCtrl l := by
  constructor
  · intro h
    exact ⟨fun c hxc => h c (hxc ▸ List.mem_cons_self ..),
           fun c hm => h c (List.mem_cons_of_mem x hm)⟩
  · rintro ⟨hx, hl⟩ c hm
    rcases List.mem_cons.mp hm with rfl | h
    · exact hx c rfl
    · exact hl c h

private lemma noCtrl_append {α : Type*} {u v : List (UnivAlpha α)} :
    NoCtrl (u ++ v) ↔ NoCtrl u ∧ NoCtrl v := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left v hc),
           fun c hc => h c (List.mem_append_right u hc)⟩
  · rintro ⟨hu, hv⟩ c hc
    rcases List.mem_append.mp hc with h | h
    · exact hu c h
    · exact hv c h

private lemma noCtrl_map {α : Type*} {f : α → UnivAlpha α} (hf : ∀ a c, f a ≠ .ctrl c)
    (w : List α) : NoCtrl (w.map f) := by
  intro c hc
  obtain ⟨a, _, ha⟩ := List.mem_map.mp hc
  exact hf a c ha

private lemma noCtrl_encodeTag {α : Type*} (b : Bool) (c : UnivCtrl α) :
    encodeTag b ≠ .ctrl c := by
  cases b <;> simp [encodeTag]

private lemma noCtrl_encodeRule {α : Type*} (r : Rule α) : NoCtrl (encodeRule r) := by
  unfold encodeRule
  rw [noCtrl_append, noCtrl_append, noCtrl_append, noCtrl_append]
  refine ⟨⟨⟨⟨?_, noCtrl_map (fun _ _ => by simp) _⟩, ?_⟩, noCtrl_map (fun _ _ => by simp) _⟩, ?_⟩
  · rw [noCtrl_cons]; exact ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩
  · rw [noCtrl_cons]; exact ⟨fun _ => by simp, noCtrl_nil⟩
  · rw [noCtrl_cons]; exact ⟨fun _ => by simp, noCtrl_nil⟩

private lemma noCtrl_encodeAlg {α : Type*} (A : NormalAlgorithm α) : NoCtrl (encodeAlg A) := by
  induction A with
  | nil => exact noCtrl_nil
  | cons r rs ih =>
    unfold encodeAlg at ih ⊢
    rw [List.flatMap_cons, noCtrl_append]
    exact ⟨noCtrl_encodeRule r, ih⟩

private lemma univCtrlBlock_has_ctrl {α : Type*} (alph : List α) (c : UnivCtrl α) :
    ∀ r ∈ univCtrlBlock alph c, UnivAlpha.ctrl c ∈ r.lhs := by
  cases c <;> (
    intro r hr
    simp only [univCtrlBlock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hr
    first
    | (rcases hr with (rfl | rfl) | ⟨_, _, rfl⟩ <;> simp [Rule.ordinary])
    | (rcases hr with rfl | ⟨_, _, rfl⟩ <;> simp [Rule.ordinary])
    | (rcases hr with ⟨_, _, rfl⟩ | rfl <;> simp [Rule.ordinary, Rule.final])
    | (rcases hr with rfl | rfl | rfl <;> simp [Rule.ordinary]))

private lemma step_universalAlg_ctrl {α : Type*} [DecidableEq α] {alph : List α}
    {c : UnivCtrl α} (hc : c ∈ allUnivCtrls alph) {u v : List (UnivAlpha α)}
    (hu : NoCtrl u) (hv : NoCtrl v) {res : StepResult (UnivAlpha α)}
    (h : stepApply? (univCtrlBlock alph c) (u ++ [.ctrl c] ++ v) = some res) :
    step (universalAlg alph) (u ++ [.ctrl c] ++ v) = res := by
  unfold universalAlg
  refine step_append_of_some (stepApply?_flatMap_unique hc ?_ h)
  intro c' _ hne r hr
  have hnotmem : UnivAlpha.ctrl c' ∉ u ++ [.ctrl c] ++ v := by
    simp [hu c', hv c', hne]
  exact applyRuleFirst_none_of_mem_not_mem (univCtrlBlock_has_ctrl alph c' r hr) hnotmem

private lemma noCtrl_univProgSyms {α : Type*} (alph : List α) : NoCtrl (univProgSyms alph) := by
  unfold univProgSyms
  rw [noCtrl_append, noCtrl_append]
  refine ⟨⟨?_, noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_map (fun _ _ => by simp) _⟩
  intro c hc; simp at hc

private lemma noCtrl_univRightPass {α : Type*} (alph : List α) : NoCtrl (univRightPass alph) := by
  unfold univRightPass
  rw [noCtrl_append, noCtrl_append, noCtrl_append, noCtrl_append, noCtrl_append]
  exact ⟨⟨⟨⟨⟨noCtrl_univProgSyms alph, fun c hc => by simp at hc⟩,
    noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_map (fun _ _ => by simp) _⟩,
    noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_map (fun _ _ => by simp) _⟩

private lemma noCtrl_univLeftPass {α : Type*} (alph : List α) : NoCtrl (univLeftPass alph) := by
  unfold univLeftPass
  rw [noCtrl_append, noCtrl_append, noCtrl_append, noCtrl_append, noCtrl_append, noCtrl_append]
  exact ⟨⟨⟨⟨⟨⟨noCtrl_univProgSyms alph, fun c hc => by simp at hc⟩,
    noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_map (fun _ _ => by simp) _⟩,
    noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_map (fun _ _ => by simp) _⟩,
    noCtrl_map (fun _ _ => by simp) _⟩

private lemma noCtrl_univRuleBody {α : Type*} (alph : List α) : NoCtrl (univRuleBody alph) := by
  unfold univRuleBody
  rw [noCtrl_append, noCtrl_append]
  exact ⟨⟨fun c hc => by simp at hc, noCtrl_map (fun _ _ => by simp) _⟩,
    noCtrl_map (fun _ _ => by simp) _⟩

private lemma wordOver_encodeRule_progSyms {α : Type*} {alph : List α} {r : Rule α}
    (hr : WordOver alph r.lhs ∧ WordOver alph r.rhs) :
    WordOver (univProgSyms alph) (encodeRule r) := by
  unfold encodeRule univProgSyms
  intro x hx
  simp only [List.mem_append, List.mem_singleton, List.mem_map] at hx ⊢
  rcases hx with (((rfl | ⟨a, ha, rfl⟩) | rfl) | ⟨a, ha, rfl⟩) | rfl
  · cases r.isFinal <;> simp [encodeTag]
  · left; right; exact ⟨a, hr.1 a ha, rfl⟩
  · left; left; simp
  · right; exact ⟨a, hr.2 a ha, rfl⟩
  · left; left; simp

private lemma wordOver_encodeAlg_progSyms {α : Type*} {alph : List α} {A : NormalAlgorithm α}
    (hA : AlgOver alph A) : WordOver (univProgSyms alph) (encodeAlg A) := by
  intro x hx
  obtain ⟨r, hrA, hxr⟩ := List.mem_flatMap.mp hx
  exact wordOver_encodeRule_progSyms (hA r hrA) x hxr

private lemma wordOver_sub {β : Type*} {s₁ s₂ w : List β}
    (hsub : ∀ x ∈ s₁, x ∈ s₂) (hw : WordOver s₁ w) : WordOver s₂ w :=
  fun x hx => hsub x (hw x hx)

private lemma progSyms_sub_rightPass {α : Type*} (alph : List α) :
    ∀ x ∈ univProgSyms alph, x ∈ univRightPass alph := by
  intro x hx; simp [univRightPass, hx]

private lemma progSyms_sub_leftPass {α : Type*} (alph : List α) :
    ∀ x ∈ univProgSyms alph, x ∈ univLeftPass alph := by
  intro x hx; simp [univLeftPass, hx]

private lemma noCtrl_of_wordOver {α : Type*} {pass w : List (UnivAlpha α)}
    (hp : NoCtrl pass) (hw : WordOver pass w) : NoCtrl w :=
  fun c hc => hp c (hw (.ctrl c) hc)

/-! #### Generic multi-step zipping and sweeping lemmas for `universalAlg` -/

private lemma univ_zipRight {α : Type*} [DecidableEq α] {alph : List α}
    {c : UnivCtrl α} (hc : c ∈ allUnivCtrls alph)
    {pass : List (UnivAlpha α)} (hpass : NoCtrl pass)
    {target : UnivAlpha α} (htp : target ∉ pass) (htc : ∀ c', target ≠ .ctrl c')
    {repl : List (UnivAlpha α)}
    (hblk : univCtrlBlock alph c =
      [Rule.ordinary [.ctrl c, target] repl]
      ++ (pass.map fun s => Rule.ordinary [.ctrl c, s] [s, .ctrl c])) :
    ∀ (u mid v : List (UnivAlpha α)), NoCtrl u → WordOver pass mid → NoCtrl v →
      StepMulti (universalAlg alph)
        (u ++ [.ctrl c] ++ mid ++ [target] ++ v)
        (mid.length + 1)
        (u ++ mid ++ repl ++ v) := by
  intro u mid v
  induction mid generalizing u with
  | nil =>
    intro hu _ hv
    refine .single ?_
    have hstep := step_universalAlg_ctrl (alph := alph) hc hu
      (noCtrl_append.mpr ⟨noCtrl_cons.mpr ⟨htc, noCtrl_nil⟩, hv⟩)
      (res := .cont (u ++ repl ++ v)) (by
        rw [hblk, List.cons_append, List.nil_append, stepApply?, applyRuleFirst, Rule.ordinary]
        have hs_eq : u ++ [.ctrl c] ++ ([target] ++ v) = u ++ [.ctrl c, target] ++ v := by
          simp [List.append_assoc]
        rw [hs_eq, replaceFirst_pair_left_eq (fun h => htc c h.symm) (hu c) (hv c)]
        rfl)
    simpa [List.append_assoc] using hstep
  | cons x mid' ih =>
    intro hu hmid hv
    have hx : x ∈ pass := hmid x (List.mem_cons_self ..)
    have hmid' : WordOver pass mid' := fun y hy => hmid y (List.mem_cons_of_mem x hy)
    have hxc : ∀ c', x ≠ .ctrl c' := fun c' h => hpass c' (h ▸ hx)
    have htx : target ≠ x := fun h => htp (h ▸ hx)
    have hmid'_nc : NoCtrl mid' := noCtrl_of_wordOver hpass hmid'
    have hstep : step (universalAlg alph) (u ++ [.ctrl c] ++ (x :: mid') ++ [target] ++ v) =
        .cont ((u ++ [x]) ++ [.ctrl c] ++ mid' ++ [target] ++ v) := by
      have hv_all : NoCtrl (x :: mid' ++ [target] ++ v) := by
        rw [List.cons_append, List.cons_append, noCtrl_cons]
        exact ⟨hxc, noCtrl_append.mpr ⟨noCtrl_append.mpr ⟨hmid'_nc,
          noCtrl_cons.mpr ⟨htc, noCtrl_nil⟩⟩, hv⟩⟩
      have h1 := step_universalAlg_ctrl (alph := alph) hc hu hv_all
        (res := .cont ((u ++ [x]) ++ [.ctrl c] ++ mid' ++ [target] ++ v)) (by
          rw [hblk, List.cons_append, List.nil_append, stepApply?]
          have hs_eq : u ++ [.ctrl c] ++ (x :: mid' ++ [target] ++ v) =
              u ++ [.ctrl c, x] ++ (mid' ++ [target] ++ v) := by
            simp [List.append_assoc]
          have hsuf_nc : UnivAlpha.ctrl c ∉ mid' ++ [target] ++ v := by
            simp [hmid'_nc c, (htc c).symm, hv c]
          have hfirst : applyRuleFirst (Rule.ordinary [.ctrl c, target] repl)
              (u ++ [.ctrl c] ++ (x :: mid' ++ [target] ++ v)) = none := by
            rw [hs_eq]
            exact replaceFirst_pair_left_ne htx (fun h => hxc c h.symm) (hu c) hsuf_nc
          rw [hfirst, hs_eq, stepApply?_swapRight_list (hpass c) hx (hu c) hsuf_nc]
          simp [List.append_assoc])
      simpa [List.append_assoc] using h1
    have hux : NoCtrl (u ++ [x]) := noCtrl_append.mpr ⟨hu, noCtrl_cons.mpr ⟨hxc, noCtrl_nil⟩⟩
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using ih (u ++ [x]) hux hmid' hv)

private lemma univ_zipLeft {α : Type*} [DecidableEq α] {alph : List α}
    {c : UnivCtrl α} (hc : c ∈ allUnivCtrls alph)
    {pass : List (UnivAlpha α)} (hpass : NoCtrl pass)
    {target : UnivAlpha α} (htp : target ∉ pass) (htc : ∀ c', target ≠ .ctrl c')
    {repl : List (UnivAlpha α)}
    (hblk : univCtrlBlock alph c =
      [Rule.ordinary [target, .ctrl c] repl]
      ++ (pass.map fun s => Rule.ordinary [s, .ctrl c] [.ctrl c, s])) :
    ∀ (u mid v : List (UnivAlpha α)), NoCtrl u → WordOver pass mid → NoCtrl v →
      StepMulti (universalAlg alph)
        (u ++ [target] ++ mid ++ [.ctrl c] ++ v)
        (mid.length + 1)
        (u ++ repl ++ mid ++ v) := by
  intro u mid
  induction mid using list_rev_ind with
  | hnil =>
    intro v hu _ hv
    refine .single ?_
    have hstep := step_universalAlg_ctrl (alph := alph) hc
      (noCtrl_append.mpr ⟨hu, noCtrl_cons.mpr ⟨htc, noCtrl_nil⟩⟩) hv
      (res := .cont (u ++ repl ++ v)) (by
        rw [hblk, List.cons_append, List.nil_append, stepApply?, applyRuleFirst, Rule.ordinary]
        have hs_eq : (u ++ [target]) ++ [.ctrl c] ++ v = u ++ [target, .ctrl c] ++ v := by
          simp [List.append_assoc]
        rw [hs_eq, replaceFirst_pair_right_eq (fun h => htc c h.symm) (hu c) (hv c)]
        rfl)
    simpa [List.append_assoc] using hstep
  | hsnoc mid' x ih =>
    intro v hu hmid hv
    have hx : x ∈ pass := hmid x (List.mem_append_right mid' (List.mem_singleton_self x))
    have hmid' : WordOver pass mid' := fun y hy => hmid y (List.mem_append_left [x] hy)
    have hxc : ∀ c', x ≠ .ctrl c' := fun c' h => hpass c' (h ▸ hx)
    have htx : target ≠ x := fun h => htp (h ▸ hx)
    have hmid'_nc : NoCtrl mid' := noCtrl_of_wordOver hpass hmid'
    have hstep : step (universalAlg alph)
        (u ++ [target] ++ (mid' ++ [x]) ++ [.ctrl c] ++ v) =
        .cont (u ++ [target] ++ mid' ++ [.ctrl c] ++ (x :: v)) := by
      have hu_all : NoCtrl (u ++ [target] ++ mid' ++ [x]) :=
        noCtrl_append.mpr ⟨noCtrl_append.mpr ⟨noCtrl_append.mpr ⟨hu,
          noCtrl_cons.mpr ⟨htc, noCtrl_nil⟩⟩, hmid'_nc⟩, noCtrl_cons.mpr ⟨hxc, noCtrl_nil⟩⟩
      have h1 := step_universalAlg_ctrl (alph := alph) hc hu_all hv
        (res := .cont (u ++ [target] ++ mid' ++ [.ctrl c] ++ (x :: v))) (by
          rw [hblk, List.cons_append, List.nil_append, stepApply?]
          have hs_eq : (u ++ [target] ++ mid' ++ [x]) ++ [.ctrl c] ++ v =
              (u ++ [target] ++ mid') ++ [x, .ctrl c] ++ v := by simp [List.append_assoc]
          have hpre_nc : UnivAlpha.ctrl c ∉ u ++ [target] ++ mid' := by
            simp [hu c, (htc c).symm, hmid'_nc c]
          have hfirst : applyRuleFirst (Rule.ordinary [target, .ctrl c] repl)
              ((u ++ [target] ++ mid' ++ [x]) ++ [.ctrl c] ++ v) = none := by
            rw [hs_eq]
            exact replaceFirst_pair_right_ne htx (fun h => hxc c h.symm) hpre_nc (hv c)
          rw [hfirst, hs_eq, stepApply?_swapLeft_list (hpass c) hx hpre_nc (hv c)]
          simp [List.append_assoc])
      simpa [List.append_assoc] using h1
    have hxv : NoCtrl (x :: v) := noCtrl_cons.mpr ⟨hxc, hv⟩
    have hlen : (mid' ++ [x]).length + 1 = (mid'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using ih (x :: v) hu hmid' hxv)

private lemma univ_convLeft_target {α : Type*} [DecidableEq α] {alph : List α}
    {c : UnivCtrl α} (hc : c ∈ allUnivCtrls alph)
    {f g : α → UnivAlpha α} (hf : Function.Injective f)
    (hfc : ∀ a c', f a ≠ .ctrl c') (hgc : ∀ a c', g a ≠ .ctrl c')
    {target : UnivAlpha α} (htf : ∀ a, target ≠ f a) (htc : ∀ c', target ≠ .ctrl c')
    {repl : List (UnivAlpha α)}
    (hblk : univCtrlBlock alph c =
      [Rule.ordinary [target, .ctrl c] repl]
      ++ (alph.map fun a => Rule.ordinary [f a, .ctrl c] [.ctrl c, g a])) :
    ∀ (u : List (UnivAlpha α)) (w₁ w₂ : List α) (v : List (UnivAlpha α)),
      NoCtrl u → WordOver alph w₁ → NoCtrl v →
      StepMulti (universalAlg alph)
        (u ++ [target] ++ w₁.map f ++ [.ctrl c] ++ w₂.map g ++ v)
        (w₁.length + 1)
        (u ++ repl ++ (w₁ ++ w₂).map g ++ v) := by
  intro u w₁
  induction w₁ using list_rev_ind with
  | hnil =>
    intro w₂ v hu _ hv
    refine .single ?_
    have hv_all : NoCtrl (w₂.map g ++ v) := noCtrl_append.mpr ⟨noCtrl_map hgc w₂, hv⟩
    have hstep := step_universalAlg_ctrl (alph := alph) hc
      (noCtrl_append.mpr ⟨hu, noCtrl_cons.mpr ⟨htc, noCtrl_nil⟩⟩) hv_all
      (res := .cont (u ++ repl ++ w₂.map g ++ v)) (by
        rw [hblk, List.cons_append, List.nil_append, stepApply?, applyRuleFirst, Rule.ordinary]
        have hs_eq : (u ++ [target]) ++ [.ctrl c] ++ (w₂.map g ++ v) =
            u ++ [target, .ctrl c] ++ (w₂.map g ++ v) := by simp [List.append_assoc]
        rw [hs_eq, replaceFirst_pair_right_eq (fun h => htc c h.symm) (hu c) (hv_all c)]
        simp [List.append_assoc])
    simpa [List.append_assoc] using hstep
  | hsnoc w₁' a ih =>
    intro w₂ v hu hw₁ hv
    have hw₁' : WordOver alph w₁' := fun x hx => hw₁ x (List.mem_append_left [a] hx)
    have ha : a ∈ alph := hw₁ a (List.mem_append_right w₁' (List.mem_singleton_self a))
    have hstep : step (universalAlg alph)
        (u ++ [target] ++ (w₁' ++ [a]).map f ++ [.ctrl c] ++ w₂.map g ++ v) =
        .cont (u ++ [target] ++ w₁'.map f ++ [.ctrl c] ++ (a :: w₂).map g ++ v) := by
      have hu_all : NoCtrl (u ++ [target] ++ (w₁' ++ [a]).map f) :=
        noCtrl_append.mpr ⟨noCtrl_append.mpr ⟨hu, noCtrl_cons.mpr ⟨htc, noCtrl_nil⟩⟩,
          noCtrl_map hfc _⟩
      have hv_all : NoCtrl (w₂.map g ++ v) := noCtrl_append.mpr ⟨noCtrl_map hgc w₂, hv⟩
      have h1 := step_universalAlg_ctrl (alph := alph) hc hu_all hv_all
        (res := .cont (u ++ [target] ++ w₁'.map f ++ [.ctrl c] ++ (a :: w₂).map g ++ v)) (by
          rw [hblk, List.cons_append, List.nil_append, stepApply?]
          have hs_eq : (u ++ [target] ++ (w₁' ++ [a]).map f) ++ [.ctrl c] ++ (w₂.map g ++ v) =
              (u ++ [target] ++ w₁'.map f) ++ [f a, .ctrl c] ++ (w₂.map g ++ v) := by
            simp [List.map_append, List.append_assoc]
          have hpre_nc : UnivAlpha.ctrl c ∉ u ++ [target] ++ w₁'.map f := by
            simp [hu c, (htc c).symm, noCtrl_map hfc w₁' c]
          have hfirst : applyRuleFirst (Rule.ordinary [target, .ctrl c] repl)
              ((u ++ [target] ++ (w₁' ++ [a]).map f) ++ [.ctrl c] ++ (w₂.map g ++ v)) = none := by
            rw [hs_eq]
            exact replaceFirst_pair_right_ne (htf a) (fun h => hfc a c h.symm) hpre_nc (hv_all c)
          rw [hfirst, hs_eq, stepApply?_convLeft hf (fun x h => hfc x c h.symm) ha hpre_nc (hv_all c)]
          simp [List.append_assoc])
      simpa [List.append_assoc] using h1
    have hlen : (w₁' ++ [a]).length + 1 = (w₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using ih (a :: w₂) v hu hw₁' hv)

private lemma univ_convLeft_tag {α : Type*} [DecidableEq α] {alph : List α}
    {c : UnivCtrl α} (hc : c ∈ allUnivCtrls alph)
    {f g : α → UnivAlpha α} (hf : Function.Injective f)
    (hfc : ∀ a c', f a ≠ .ctrl c') (hgc : ∀ a c', g a ≠ .ctrl c')
    (hord : ∀ a, UnivAlpha.ordTag ≠ f a) (hfin : ∀ a, UnivAlpha.finTag ≠ f a)
    {cOrd cFin : UnivCtrl α}
    (hblk : univCtrlBlock alph c =
      [ Rule.ordinary [.ordTag, .ctrl c] [.ordTag, .ctrl cOrd]
      , Rule.ordinary [.finTag, .ctrl c] [.finTag, .ctrl cFin] ]
      ++ (alph.map fun a => Rule.ordinary [f a, .ctrl c] [.ctrl c, g a])) :
    ∀ (b : Bool) (u : List (UnivAlpha α)) (w₁ w₂ : List α) (v : List (UnivAlpha α)),
      NoCtrl u → WordOver alph w₁ → NoCtrl v →
      StepMulti (universalAlg alph)
        (u ++ [encodeTag b] ++ w₁.map f ++ [.ctrl c] ++ w₂.map g ++ v)
        (w₁.length + 1)
        (u ++ [encodeTag b, .ctrl (if b then cFin else cOrd)] ++ (w₁ ++ w₂).map g ++ v) := by
  intro b u w₁
  induction w₁ using list_rev_ind with
  | hnil =>
    intro w₂ v hu _ hv
    refine .single ?_
    have hv_all : NoCtrl (w₂.map g ++ v) := noCtrl_append.mpr ⟨noCtrl_map hgc w₂, hv⟩
    have hstep := step_universalAlg_ctrl (alph := alph) hc
      (noCtrl_append.mpr ⟨hu, noCtrl_cons.mpr ⟨noCtrl_encodeTag b, noCtrl_nil⟩⟩) hv_all
      (res := .cont (u ++ [encodeTag b, .ctrl (if b then cFin else cOrd)] ++ w₂.map g ++ v)) (by
        rw [hblk]
        have hs_eq : (u ++ [encodeTag b]) ++ [.ctrl c] ++ (w₂.map g ++ v) =
            u ++ [encodeTag b, .ctrl c] ++ (w₂.map g ++ v) := by simp [List.append_assoc]
        cases b with
        | false =>
          simp only [encodeTag, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
            stepApply?, applyRuleFirst, Rule.ordinary] at hs_eq ⊢
          rw [hs_eq, replaceFirst_pair_right_eq (by simp) (hu c) (hv_all c)]
          simp [List.append_assoc]
        | true =>
          simp only [encodeTag, ↓reduceIte, List.cons_append, List.nil_append, stepApply?,
            applyRuleFirst, Rule.ordinary] at hs_eq ⊢
          rw [hs_eq, replaceFirst_pair_right_ne (by simp) (by simp) (hu c) (hv_all c),
              replaceFirst_pair_right_eq (by simp) (hu c) (hv_all c)]
          simp [List.append_assoc])
    simpa [List.append_assoc] using hstep
  | hsnoc w₁' a ih =>
    intro w₂ v hu hw₁ hv
    have hw₁' : WordOver alph w₁' := fun x hx => hw₁ x (List.mem_append_left [a] hx)
    have ha : a ∈ alph := hw₁ a (List.mem_append_right w₁' (List.mem_singleton_self a))
    have hstep : step (universalAlg alph)
        (u ++ [encodeTag b] ++ (w₁' ++ [a]).map f ++ [.ctrl c] ++ w₂.map g ++ v) =
        .cont (u ++ [encodeTag b] ++ w₁'.map f ++ [.ctrl c] ++ (a :: w₂).map g ++ v) := by
      have hu_all : NoCtrl (u ++ [encodeTag b] ++ (w₁' ++ [a]).map f) :=
        noCtrl_append.mpr ⟨noCtrl_append.mpr ⟨hu, noCtrl_cons.mpr ⟨noCtrl_encodeTag b, noCtrl_nil⟩⟩,
          noCtrl_map hfc _⟩
      have hv_all : NoCtrl (w₂.map g ++ v) := noCtrl_append.mpr ⟨noCtrl_map hgc w₂, hv⟩
      have h1 := step_universalAlg_ctrl (alph := alph) hc hu_all hv_all
        (res := .cont (u ++ [encodeTag b] ++ w₁'.map f ++ [.ctrl c] ++ (a :: w₂).map g ++ v)) (by
          rw [hblk, List.cons_append, List.cons_append, List.nil_append, stepApply?]
          have hs_eq : (u ++ [encodeTag b] ++ (w₁' ++ [a]).map f) ++ [.ctrl c] ++ (w₂.map g ++ v) =
              (u ++ [encodeTag b] ++ w₁'.map f) ++ [f a, .ctrl c] ++ (w₂.map g ++ v) := by
            simp [List.map_append, List.append_assoc]
          have hpre_nc : UnivAlpha.ctrl c ∉ u ++ [encodeTag b] ++ w₁'.map f := by
            simp [hu c, (noCtrl_encodeTag b c).symm, noCtrl_map hfc w₁' c]
          have h1 : applyRuleFirst (Rule.ordinary [.ordTag, .ctrl c] [.ordTag, .ctrl cOrd])
              ((u ++ [encodeTag b] ++ (w₁' ++ [a]).map f) ++ [.ctrl c] ++ (w₂.map g ++ v)) = none := by
            rw [hs_eq]
            exact replaceFirst_pair_right_ne (hord a) (fun h => hfc a c h.symm) hpre_nc (hv_all c)
          have h2 : applyRuleFirst (Rule.ordinary [.finTag, .ctrl c] [.finTag, .ctrl cFin])
              ((u ++ [encodeTag b] ++ (w₁' ++ [a]).map f) ++ [.ctrl c] ++ (w₂.map g ++ v)) = none := by
            rw [hs_eq]
            exact replaceFirst_pair_right_ne (hfin a) (fun h => hfc a c h.symm) hpre_nc (hv_all c)
          rw [h1, stepApply?, h2, hs_eq,
              stepApply?_convLeft hf (fun x h => hfc x c h.symm) ha hpre_nc (hv_all c)]
          simp [List.append_assoc])
      simpa [List.append_assoc] using h1
    have hlen : (w₁' ++ [a]).length + 1 = (w₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using ih (a :: w₂) v hu hw₁' hv)

/-! #### Dedicated phase lemmas for `universalAlg` -/

private lemma univ_progRewind_loop {α : Type*} [DecidableEq α] (alph : List α) :
    ∀ (p₁ p₂ v : List (UnivAlpha α)),
      WordOver (univProgSyms alph) p₁ → NoCtrl p₂ → NoCtrl v →
      StepMulti (universalAlg alph)
        (p₁ ++ [.ctrl .progRewind] ++ p₂ ++ v)
        (p₁.length + 1)
        ([.ctrl .ruleStart] ++ p₁ ++ p₂ ++ v) := by
  intro p₁
  induction p₁ using list_rev_ind with
  | hnil =>
    intro p₂ v _ hp₂ hv
    refine .single ?_
    have hv_all : NoCtrl (p₂ ++ v) := noCtrl_append.mpr ⟨hp₂, hv⟩
    have hstep := step_universalAlg_ctrl (alph := alph) (c := .progRewind) (by simp [allUnivCtrls])
      noCtrl_nil hv_all (res := .cont ([.ctrl .ruleStart] ++ p₂ ++ v)) (by
        simp only [univCtrlBlock, stepApply?_append]
        have hn : stepApply? ((univProgSyms alph).map fun s =>
            Rule.ordinary [s, .ctrl .progRewind] [.ctrl .progRewind, s])
            ([] ++ [.ctrl .progRewind] ++ (p₂ ++ v)) = none := by
          rw [stepApply?_eq_none_iff]; intro r hr
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
          exact replaceFirst_pair_right_head (hv_all .progRewind)
        rw [hn]
        simp only [stepApply?, applyRuleFirst, Rule.ordinary, List.nil_append]
        have hrep := replaceFirst_singleton_unique (m := (UnivAlpha.ctrl .progRewind : UnivAlpha α))
          (q := [.ctrl .ruleStart]) (u := []) (v := p₂ ++ v) (by simp) (hv_all .progRewind)
        simp only [List.nil_append, List.cons_append] at hrep ⊢
        rw [hrep]; simp)
    simpa [List.append_assoc] using hstep
  | hsnoc p₁' s ih =>
    intro p₂ v hp₁ hp₂ hv
    have hs : s ∈ univProgSyms alph := hp₁ s (List.mem_append_right p₁' (List.mem_singleton_self s))
    have hp₁' : WordOver (univProgSyms alph) p₁' := fun x hx => hp₁ x (List.mem_append_left [s] hx)
    have hsc : ∀ c', s ≠ .ctrl c' := fun c' h => noCtrl_univProgSyms alph c' (h ▸ hs)
    have hp₁'_nc : NoCtrl p₁' := noCtrl_of_wordOver (noCtrl_univProgSyms alph) hp₁'
    have hstep : step (universalAlg alph) ((p₁' ++ [s]) ++ [.ctrl .progRewind] ++ p₂ ++ v) =
        .cont (p₁' ++ [.ctrl .progRewind] ++ (s :: p₂) ++ v) := by
      have hu_all : NoCtrl (p₁' ++ [s]) := noCtrl_append.mpr ⟨hp₁'_nc, noCtrl_cons.mpr ⟨hsc, noCtrl_nil⟩⟩
      have hv_all : NoCtrl (p₂ ++ v) := noCtrl_append.mpr ⟨hp₂, hv⟩
      have h1 := step_universalAlg_ctrl (alph := alph) (c := .progRewind) (by simp [allUnivCtrls])
        hu_all hv_all (res := .cont (p₁' ++ [.ctrl .progRewind] ++ (s :: p₂) ++ v)) (by
          simp only [univCtrlBlock, stepApply?_append]
          have hs_eq : (p₁' ++ [s]) ++ [.ctrl .progRewind] ++ (p₂ ++ v) =
              p₁' ++ [s, .ctrl .progRewind] ++ (p₂ ++ v) := by simp [List.append_assoc]
          rw [hs_eq, stepApply?_swapLeft_list (noCtrl_univProgSyms alph .progRewind) hs
            (hp₁'_nc .progRewind) (hv_all .progRewind)]
          simp [List.append_assoc])
      simpa [List.append_assoc] using h1
    have hlen : (p₁' ++ [s]).length + 1 = (p₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (by
      simpa [List.append_assoc] using ih (s :: p₂) v hp₁' (noCtrl_cons.mpr ⟨hsc, hp₂⟩) hv)

private lemma univ_haltErase_loop {α : Type*} [DecidableEq α] (alph : List α) :
    ∀ (p v : List (UnivAlpha α)),
      WordOver (univProgSyms alph) p → NoCtrl v →
      StepMulti (universalAlg alph)
        (p ++ [.ctrl .haltErase] ++ v)
        (p.length + 1)
        ([.ctrl .outConv] ++ v) := by
  intro p
  induction p using list_rev_ind with
  | hnil =>
    intro v _ hv
    refine .single ?_
    have hstep := step_universalAlg_ctrl (alph := alph) (c := .haltErase) (by simp [allUnivCtrls])
      noCtrl_nil hv (res := .cont ([.ctrl .outConv] ++ v)) (by
        simp only [univCtrlBlock, stepApply?_append]
        have hn : stepApply? ((univProgSyms alph).map fun s =>
            Rule.ordinary [s, .ctrl .haltErase] [.ctrl .haltErase])
            ([] ++ [.ctrl .haltErase] ++ v) = none := by
          rw [stepApply?_eq_none_iff]; intro r hr
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
          exact replaceFirst_pair_right_head (hv .haltErase)
        rw [hn]
        simp only [stepApply?, applyRuleFirst, Rule.ordinary, List.nil_append]
        have hrep := replaceFirst_singleton_unique (m := (UnivAlpha.ctrl .haltErase : UnivAlpha α))
          (q := [.ctrl .outConv]) (u := []) (v := v) (by simp) (hv .haltErase)
        simp only [List.nil_append, List.cons_append] at hrep ⊢
        rw [hrep]; rfl)
    simpa using hstep
  | hsnoc p' s ih =>
    intro v hp hv
    have hs : s ∈ univProgSyms alph := hp s (List.mem_append_right p' (List.mem_singleton_self s))
    have hp' : WordOver (univProgSyms alph) p' := fun x hx => hp x (List.mem_append_left [s] hx)
    have hsc : ∀ c', s ≠ .ctrl c' := fun c' h => noCtrl_univProgSyms alph c' (h ▸ hs)
    have hp'_nc : NoCtrl p' := noCtrl_of_wordOver (noCtrl_univProgSyms alph) hp'
    have hstep : step (universalAlg alph) ((p' ++ [s]) ++ [.ctrl .haltErase] ++ v) =
        .cont (p' ++ [.ctrl .haltErase] ++ v) := by
      have hu_all : NoCtrl (p' ++ [s]) := noCtrl_append.mpr ⟨hp'_nc, noCtrl_cons.mpr ⟨hsc, noCtrl_nil⟩⟩
      exact step_universalAlg_ctrl (alph := alph) (c := .haltErase) (by simp [allUnivCtrls])
        hu_all hv (res := .cont (p' ++ [.ctrl .haltErase] ++ v)) (by
          simp only [univCtrlBlock, stepApply?_append]
          have hs_eq : (p' ++ [s]) ++ [.ctrl .haltErase] ++ v =
              p' ++ [s, .ctrl .haltErase] ++ v := by simp [List.append_assoc]
          rw [hs_eq, stepApply?_eraseLeft_list (noCtrl_univProgSyms alph .haltErase) hs
            (hp'_nc .haltErase) (hv .haltErase)])
    have hlen : (p' ++ [s]).length + 1 = (p'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (ih v hp' hv)

private lemma univ_outConv_loop {α : Type*} [DecidableEq α] (alph : List α) :
    ∀ (v₁ v₂ : List α), WordOver alph v₂ →
      EvaluatesTo (universalAlg alph)
        (v₁.map .letter ++ [.ctrl .outConv] ++ v₂.map .wLet)
        (v₂.length + 1)
        ((v₁ ++ v₂).map .letter) := by
  intro v₁ v₂
  induction v₂ generalizing v₁ with
  | nil =>
    intro _
    refine .stop ?_
    have hstep := step_universalAlg_ctrl (alph := alph) (c := .outConv) (by simp [allUnivCtrls])
      (noCtrl_map (f := .letter) (fun _ _ => by simp) v₁) noCtrl_nil (res := .stop (v₁.map .letter)) (by
        simp only [univCtrlBlock, stepApply?_append]
        have hpre : UnivAlpha.ctrl .outConv ∉ v₁.map .letter :=
          noCtrl_map (f := .letter) (fun _ _ => by simp) v₁ .outConv
        have hn : stepApply? (alph.map fun a =>
            Rule.ordinary [UnivAlpha.ctrl .outConv, .wLet a] [.letter a, .ctrl .outConv])
            (v₁.map UnivAlpha.letter ++ [.ctrl .outConv] ++ []) = none := by
          rw [stepApply?_eq_none_iff]; intro r hr
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
          simp only [applyRuleFirst, Rule.ordinary, List.append_nil]
          exact replaceFirst_pair_left_end hpre
        rw [hn]
        simp only [stepApply?, applyRuleFirst, Rule.final, List.append_nil]
        have hrep := replaceFirst_singleton_unique (m := (UnivAlpha.ctrl .outConv : UnivAlpha α))
          (q := []) (u := v₁.map .letter) (v := []) hpre (by simp)
        simp only [List.append_nil] at hrep
        rw [hrep]; rfl)
    simpa [List.append_nil] using hstep
  | cons a v₂' ih =>
    intro hv₂
    have ha : a ∈ alph := hv₂ a (List.mem_cons_self ..)
    have hv₂' : WordOver alph v₂' := fun x hx => hv₂ x (List.mem_cons_of_mem a hx)
    have hstep : step (universalAlg alph)
        (v₁.map .letter ++ [.ctrl .outConv] ++ (a :: v₂').map .wLet) =
        .cont ((v₁ ++ [a]).map .letter ++ [.ctrl .outConv] ++ v₂'.map .wLet) := by
      exact step_universalAlg_ctrl (alph := alph) (c := .outConv) (by simp [allUnivCtrls])
        (noCtrl_map (f := .letter) (fun _ _ => by simp) v₁)
        (noCtrl_map (f := .wLet) (fun _ _ => by simp) (a :: v₂'))
        (res := .cont ((v₁ ++ [a]).map .letter ++ [.ctrl .outConv] ++ v₂'.map .wLet)) (by
          simp only [univCtrlBlock, stepApply?_append]
          have hs_eq : v₁.map UnivAlpha.letter ++ [.ctrl .outConv] ++ (a :: v₂').map .wLet =
              v₁.map UnivAlpha.letter ++ [.ctrl .outConv, .wLet a] ++ v₂'.map .wLet := by
            simp [List.append_assoc]
          rw [hs_eq, stepApply?_convRight (f := UnivAlpha.wLet) (g := UnivAlpha.letter)
            (fun _ _ h => by cases h; rfl) (fun _ => by simp) ha
            (noCtrl_map (f := .letter) (fun _ _ => by simp) v₁ .outConv)
            (noCtrl_map (f := .wLet) (fun _ _ => by simp) v₂' .outConv)]
          simp [List.map_append, List.append_assoc])
    exact EvaluatesTo.cont hstep (by simpa [List.append_assoc] using ih (v₁ ++ [a]) hv₂')

private lemma univ_initConv_loop {α : Type*} [DecidableEq α] (alph : List α)
    (u : List (UnivAlpha α)) (hu : NoCtrl u) :
    ∀ (w₁ w₂ : List α), WordOver alph w₂ →
      StepMulti (universalAlg alph)
        (u ++ w₁.map .wLet ++ [.ctrl .initConv] ++ w₂.map .letter)
        (w₂.length + 1)
        (u ++ (w₁ ++ w₂).map .wLet ++ [.ctrl .initBack]) := by
  intro w₁ w₂
  induction w₂ generalizing w₁ with
  | nil =>
    intro _
    refine .single ?_
    have hu_all : NoCtrl (u ++ w₁.map .wLet) := noCtrl_append.mpr ⟨hu, noCtrl_map (fun _ _ => by simp) w₁⟩
    have hstep := step_universalAlg_ctrl (alph := alph) (c := .initConv) (by simp [allUnivCtrls])
      hu_all noCtrl_nil (res := .cont (u ++ w₁.map .wLet ++ [.ctrl .initBack])) (by
        simp only [univCtrlBlock, stepApply?_append]
        have hn : stepApply? (alph.map fun a =>
            Rule.ordinary [.ctrl .initConv, .letter a] [.wLet a, .ctrl .initConv])
            ((u ++ w₁.map .wLet) ++ [.ctrl .initConv] ++ []) = none := by
          rw [stepApply?_eq_none_iff]; intro r hr
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
          simp only [applyRuleFirst, Rule.ordinary, List.append_nil]
          exact replaceFirst_pair_left_end (hu_all .initConv)
        rw [hn]
        simp only [stepApply?, applyRuleFirst, Rule.ordinary, List.append_nil]
        have hrep := replaceFirst_singleton_unique (m := (UnivAlpha.ctrl .initConv : UnivAlpha α))
          (q := [.ctrl .initBack]) (u := u ++ w₁.map .wLet) (v := []) (hu_all .initConv) (by simp)
        simp only [List.append_nil] at hrep
        rw [hrep]; rfl)
    simpa [List.append_nil] using hstep
  | cons a w₂' ih =>
    intro hw₂
    have ha : a ∈ alph := hw₂ a (List.mem_cons_self ..)
    have hw₂' : WordOver alph w₂' := fun x hx => hw₂ x (List.mem_cons_of_mem a hx)
    have hstep : step (universalAlg alph)
        (u ++ w₁.map .wLet ++ [.ctrl .initConv] ++ (a :: w₂').map .letter) =
        .cont (u ++ (w₁ ++ [a]).map .wLet ++ [.ctrl .initConv] ++ w₂'.map .letter) := by
      have hu_all : NoCtrl (u ++ w₁.map .wLet) := noCtrl_append.mpr ⟨hu, noCtrl_map (fun _ _ => by simp) w₁⟩
      exact step_universalAlg_ctrl (alph := alph) (c := .initConv) (by simp [allUnivCtrls])
        hu_all (noCtrl_map (f := .letter) (fun _ _ => by simp) (a :: w₂'))
        (res := .cont (u ++ (w₁ ++ [a]).map .wLet ++ [.ctrl .initConv] ++ w₂'.map .letter)) (by
          simp only [univCtrlBlock, stepApply?_append]
          have hs_eq : (u ++ w₁.map .wLet) ++ [.ctrl .initConv] ++ (a :: w₂').map .letter =
              (u ++ w₁.map .wLet) ++ [.ctrl .initConv, .letter a] ++ w₂'.map .letter := by
            simp [List.append_assoc]
          rw [hs_eq, stepApply?_convRight (f := UnivAlpha.letter) (g := UnivAlpha.wLet)
            (fun _ _ h => by cases h; rfl) (fun _ => by simp) ha
            (hu_all .initConv) (noCtrl_map (f := .letter) (fun _ _ => by simp) w₂' .initConv)]
          simp [List.map_append, List.append_assoc])
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using ih (w₁ ++ [a]) hw₂')

private lemma univ_init {α : Type*} [DecidableEq α] (alph : List α)
    {A : NormalAlgorithm α} (hA : AlgOver alph A) {w : List α} (hw : WordOver alph w) :
    ∃ k, 0 < k ∧ StepMulti (universalAlg alph) (encodeInput A w) k
      ([.ctrl .ruleStart] ++ encodeAlg A ++ [.sep, .wCur] ++ w.map .wLet) := by
  have h0 : step (universalAlg alph) (encodeInput A w) =
      .cont (encodeAlg A ++ [.sep, .ctrl .initConv] ++ w.map .letter) := by
    unfold universalAlg
    rw [step_append_of_none]
    · simp only [step_cons, applyRuleFirst, Rule.ordinary, encodeInput]
      have hnpA : UnivAlpha.progSep ∉ encodeAlg A := by
        intro hmem
        have := wordOver_encodeAlg_progSyms hA .progSep hmem
        simp [univProgSyms] at this
      have hnpW : UnivAlpha.progSep ∉ w.map .letter := by simp
      rw [replaceFirst_singleton_unique hnpA hnpW]
      simp [List.append_assoc]
    · intro r hr
      obtain ⟨c, _, hrc⟩ := List.mem_flatMap.mp hr
      have hnc : NoCtrl (encodeInput A w) := by
        unfold encodeInput
        rw [noCtrl_append, noCtrl_append]
        exact ⟨⟨noCtrl_encodeAlg A, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
          noCtrl_map (fun _ _ => by simp) w⟩
      exact applyRuleFirst_none_of_mem_not_mem (univCtrlBlock_has_ctrl alph c r hrc) (hnc c)
  have h1 : StepMulti (universalAlg alph)
      (encodeAlg A ++ [.sep, .ctrl .initConv] ++ w.map .letter) (w.length + 1)
      (encodeAlg A ++ [.sep] ++ w.map .wLet ++ [.ctrl .initBack]) := by
    have := univ_initConv_loop alph (encodeAlg A ++ [.sep])
      (noCtrl_append.mpr ⟨noCtrl_encodeAlg A, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩)
      [] w hw
    simpa [List.append_assoc] using this
  have h2 : StepMulti (universalAlg alph)
      (encodeAlg A ++ [.sep] ++ w.map .wLet ++ [.ctrl .initBack]) (w.length + 1)
      (encodeAlg A ++ [.ctrl .progRewind] ++ ([.sep, .wCur] ++ w.map .wLet)) := by
    have := univ_convLeft_target (alph := alph) (c := .initBack) (by simp [allUnivCtrls])
      (f := .wLet) (g := .wLet) (fun _ _ h => by cases h; rfl) (fun _ _ => by simp)
      (fun _ _ => by simp) (target := .sep) (fun _ => by simp) (fun _ => by simp)
      (repl := [.ctrl .progRewind, .sep, .wCur]) rfl (encodeAlg A) w [] []
      (noCtrl_encodeAlg A) hw noCtrl_nil
    simpa [List.append_assoc] using this
  have h3 : StepMulti (universalAlg alph)
      (encodeAlg A ++ [.ctrl .progRewind] ++ ([.sep, .wCur] ++ w.map .wLet))
      ((encodeAlg A).length + 1)
      ([.ctrl .ruleStart] ++ encodeAlg A ++ [.sep, .wCur] ++ w.map .wLet) := by
    have := univ_progRewind_loop alph (encodeAlg A) ([.sep, .wCur] ++ w.map .wLet) []
      (wordOver_encodeAlg_progSyms hA)
      (noCtrl_append.mpr ⟨noCtrl_cons.mpr ⟨fun _ => by simp,
        noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩, noCtrl_map (fun _ _ => by simp) w⟩)
      noCtrl_nil
    simpa [List.append_assoc] using this
  exact ⟨_, by omega, (((StepMulti.single h0).trans h1).trans h2).trans h3⟩

private lemma univ_ask_zip {α : Type*} [DecidableEq α] {alph : List α}
    {a : α} (ha : a ∈ alph) :
    ∀ (u mid v : List (UnivAlpha α)), NoCtrl u → WordOver (univRightPass alph) mid → NoCtrl v →
      StepMulti (universalAlg alph)
        (u ++ [.ctrl (.ask a)] ++ mid ++ [.wCur] ++ v)
        mid.length
        (u ++ mid ++ [.ctrl (.ask a), .wCur] ++ v) := by
  intro u mid v
  induction mid generalizing u with
  | nil =>
    intro _ _ _
    have hrefl := StepMulti.refl (A := universalAlg alph) (u ++ [.ctrl (.ask a), .wCur] ++ v)
    have heq : u ++ [.ctrl (.ask a)] ++ [] ++ [.wCur] ++ v =
        u ++ [.ctrl (.ask a), .wCur] ++ v := by simp [List.append_assoc]
    have heq2 : u ++ [] ++ [.ctrl (.ask a), .wCur] ++ v =
        u ++ [.ctrl (.ask a), .wCur] ++ v := by simp [List.append_assoc]
    rw [heq, heq2]; exact hrefl
  | cons x mid' ih =>
    intro hu hmid hv
    have hx : x ∈ univRightPass alph := hmid x (List.mem_cons_self ..)
    have hmid' : WordOver (univRightPass alph) mid' := fun y hy => hmid y (List.mem_cons_of_mem x hy)
    have hxc : ∀ c', x ≠ .ctrl c' := fun c' h => noCtrl_univRightPass alph c' (h ▸ hx)
    have hwcur_ne : UnivAlpha.wCur ≠ x := by
      intro h; subst h; simp [univRightPass, univProgSyms] at hx
    have hmid'_nc : NoCtrl mid' := noCtrl_of_wordOver (noCtrl_univRightPass alph) hmid'
    have hstep : step (universalAlg alph)
        (u ++ [.ctrl (.ask a)] ++ (x :: mid') ++ [.wCur] ++ v) =
        .cont ((u ++ [x]) ++ [.ctrl (.ask a)] ++ mid' ++ [.wCur] ++ v) := by
      have hv_all : NoCtrl (x :: mid' ++ [.wCur] ++ v) := by
        rw [List.cons_append, List.cons_append, noCtrl_cons]
        exact ⟨hxc, noCtrl_append.mpr ⟨noCtrl_append.mpr ⟨hmid'_nc,
          noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩, hv⟩⟩
      have hca : UnivCtrl.ask a ∈ allUnivCtrls alph := by simp [allUnivCtrls, ha]
      have h1 := step_universalAlg_ctrl (alph := alph) hca hu hv_all
        (res := .cont ((u ++ [x]) ++ [.ctrl (.ask a)] ++ mid' ++ [.wCur] ++ v)) (by
          simp only [univCtrlBlock, List.cons_append, List.nil_append, stepApply?]
          have hs_eq : u ++ [.ctrl (.ask a)] ++ x :: (mid' ++ [.wCur] ++ v) =
              u ++ [.ctrl (.ask a), x] ++ (mid' ++ [.wCur] ++ v) := by simp [List.append_assoc]
          have hsuf_nc : UnivAlpha.ctrl (.ask a) ∉ mid' ++ [.wCur] ++ v := by
            simp [hmid'_nc (.ask a), hv (.ask a)]
          have h1 : applyRuleFirst
              (Rule.ordinary [.ctrl (.ask a), .wCur, .wLet a] [.ctrl .ok, .wMatched a, .wCur])
              (u ++ [.ctrl (.ask a)] ++ x :: (mid' ++ [.wCur] ++ v)) = none := by
            rw [hs_eq]
            exact replaceFirst_triple_ne_second hwcur_ne (fun h => hxc (.ask a) h.symm)
              (hu (.ask a)) hsuf_nc
          have h2 : applyRuleFirst
              (Rule.ordinary [.ctrl (.ask a), .wCur] [.ctrl .wUndo])
              (u ++ [.ctrl (.ask a)] ++ x :: (mid' ++ [.wCur] ++ v)) = none := by
            rw [hs_eq]
            exact replaceFirst_pair_left_ne hwcur_ne (fun h => hxc (.ask a) h.symm)
              (hu (.ask a)) hsuf_nc
          rw [h1, h2, hs_eq,
              stepApply?_swapRight_list (noCtrl_univRightPass alph (.ask a)) hx
                (hu (.ask a)) hsuf_nc]
          simp [List.append_assoc])
      simpa [List.append_assoc] using h1
    have hux : NoCtrl (u ++ [x]) := noCtrl_append.mpr ⟨hu, noCtrl_cons.mpr ⟨hxc, noCtrl_nil⟩⟩
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using ih (u ++ [x]) hux hmid' hv)

private lemma univ_wUndo_loop {α : Type*} [DecidableEq α] (alph : List α)
    (u : List (UnivAlpha α)) (hu : NoCtrl u) (huM : ∀ a, UnivAlpha.wMatched a ∉ u) :
    ∀ (v₁ v₂ : List α), WordOver alph v₁ →
      StepMulti (universalAlg alph)
        (u ++ v₁.map .wMatched ++ [.ctrl .wUndo] ++ v₂.map .wLet)
        (v₁.length + 1)
        (u ++ [.ctrl .wAdv] ++ (v₁ ++ v₂).map .wLet) := by
  intro v₁
  induction v₁ using list_rev_ind with
  | hnil =>
    intro v₂ _
    refine .single ?_
    have hstep := step_universalAlg_ctrl (alph := alph) (c := .wUndo) (by simp [allUnivCtrls])
      hu (noCtrl_map (f := .wLet) (fun _ _ => by simp) v₂)
      (res := .cont (u ++ [.ctrl .wAdv] ++ v₂.map .wLet)) (by
        simp only [univCtrlBlock, stepApply?_append]
        have hn : stepApply? (alph.map fun a =>
            Rule.ordinary [.wMatched a, .ctrl .wUndo] [.ctrl .wUndo, .wLet a])
            (u ++ [.ctrl .wUndo] ++ v₂.map .wLet) = none := by
          rw [stepApply?_eq_none_iff]; intro r hr
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
          have hnm : UnivAlpha.wMatched a ∉ u ++ [.ctrl .wUndo] ++ v₂.map .wLet := by
            simp [huM a]
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnm
        rw [hn]
        simp only [stepApply?, applyRuleFirst, Rule.ordinary]
        rw [replaceFirst_singleton_unique (hu .wUndo)
          (noCtrl_map (f := .wLet) (fun _ _ => by simp) v₂ .wUndo)]
        rfl)
    simpa [List.append_assoc] using hstep
  | hsnoc v₁' a ih =>
    intro v₂ hv₁
    have hv₁' : WordOver alph v₁' := fun x hx => hv₁ x (List.mem_append_left [a] hx)
    have ha : a ∈ alph := hv₁ a (List.mem_append_right v₁' (List.mem_singleton_self a))
    have hstep : step (universalAlg alph)
        (u ++ (v₁' ++ [a]).map .wMatched ++ [.ctrl .wUndo] ++ v₂.map .wLet) =
        .cont (u ++ v₁'.map .wMatched ++ [.ctrl .wUndo] ++ (a :: v₂).map .wLet) := by
      have hu_all : NoCtrl (u ++ (v₁' ++ [a]).map .wMatched) :=
        noCtrl_append.mpr ⟨hu, noCtrl_map (f := .wMatched) (fun _ _ => by simp) _⟩
      have h1 := step_universalAlg_ctrl (alph := alph) (c := .wUndo) (by simp [allUnivCtrls])
        hu_all (noCtrl_map (f := .wLet) (fun _ _ => by simp) v₂)
        (res := .cont (u ++ v₁'.map .wMatched ++ [.ctrl .wUndo] ++ (a :: v₂).map .wLet)) (by
          simp only [univCtrlBlock, stepApply?_append]
          have hs_eq : (u ++ (v₁' ++ [a]).map .wMatched) ++ [.ctrl .wUndo] ++ v₂.map .wLet =
              (u ++ v₁'.map .wMatched) ++ [.wMatched a, .ctrl .wUndo] ++ v₂.map .wLet := by
            simp [List.map_append, List.append_assoc]
          have hpre_nc : UnivAlpha.ctrl .wUndo ∉ u ++ v₁'.map .wMatched := by
            simp [hu .wUndo, noCtrl_map (f := .wMatched) (fun _ _ => by simp) v₁' .wUndo]
          rw [hs_eq, stepApply?_convLeft (f := UnivAlpha.wMatched) (g := UnivAlpha.wLet)
            (fun _ _ h => by cases h; rfl) (fun _ => by simp) ha hpre_nc
            (noCtrl_map (f := .wLet) (fun _ _ => by simp) v₂ .wUndo)]
          simp [List.append_assoc])
      simpa [List.append_assoc] using h1
    have hlen : (v₁' ++ [a]).length + 1 = (v₁'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (by simpa [List.append_assoc] using ih (a :: v₂) hv₁')

private lemma univ_wDel_loop {α : Type*} [DecidableEq α] (alph : List α)
    (u : List (UnivAlpha α)) (hu : NoCtrl u) (huM : ∀ a, UnivAlpha.wMatched a ∉ u)
    (v₂ : List α) :
    ∀ (p : List α), WordOver alph p →
      StepMulti (universalAlg alph)
        (u ++ p.map .wMatched ++ [.ctrl .wDel] ++ v₂.map .wLet)
        (p.length + 1)
        (u ++ [.ctrl .goQ, .wInsert] ++ v₂.map .wLet) := by
  intro p
  induction p using list_rev_ind with
  | hnil =>
    intro _
    refine .single ?_
    have hstep := step_universalAlg_ctrl (alph := alph) (c := .wDel) (by simp [allUnivCtrls])
      hu (noCtrl_map (f := .wLet) (fun _ _ => by simp) v₂)
      (res := .cont (u ++ [.ctrl .goQ, .wInsert] ++ v₂.map .wLet)) (by
        simp only [univCtrlBlock, stepApply?_append]
        have hn : stepApply? (alph.map fun a =>
            Rule.ordinary [.wMatched a, .ctrl .wDel] [.ctrl .wDel])
            (u ++ [.ctrl .wDel] ++ v₂.map .wLet) = none := by
          rw [stepApply?_eq_none_iff]; intro r hr
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
          have hnm : UnivAlpha.wMatched a ∉ u ++ [.ctrl .wDel] ++ v₂.map .wLet := by
            simp [huM a]
          exact applyRuleFirst_none_of_mem_not_mem (by simp [Rule.ordinary]) hnm
        rw [hn]
        simp only [stepApply?, applyRuleFirst, Rule.ordinary]
        rw [replaceFirst_singleton_unique (hu .wDel)
          (noCtrl_map (f := .wLet) (fun _ _ => by simp) v₂ .wDel)]
        rfl)
    simpa [List.append_assoc] using hstep
  | hsnoc p' a ih =>
    intro hp
    have hp' : WordOver alph p' := fun x hx => hp x (List.mem_append_left [a] hx)
    have ha : a ∈ alph := hp a (List.mem_append_right p' (List.mem_singleton_self a))
    have hstep : step (universalAlg alph)
        (u ++ (p' ++ [a]).map .wMatched ++ [.ctrl .wDel] ++ v₂.map .wLet) =
        .cont (u ++ p'.map .wMatched ++ [.ctrl .wDel] ++ v₂.map .wLet) := by
      have hu_all : NoCtrl (u ++ (p' ++ [a]).map .wMatched) :=
        noCtrl_append.mpr ⟨hu, noCtrl_map (f := .wMatched) (fun _ _ => by simp) _⟩
      have h1 := step_universalAlg_ctrl (alph := alph) (c := .wDel) (by simp [allUnivCtrls])
        hu_all (noCtrl_map (f := .wLet) (fun _ _ => by simp) v₂)
        (res := .cont (u ++ p'.map .wMatched ++ [.ctrl .wDel] ++ v₂.map .wLet)) (by
          simp only [univCtrlBlock, stepApply?_append]
          have hs_eq : (u ++ (p' ++ [a]).map .wMatched) ++ [.ctrl .wDel] ++ v₂.map .wLet =
              (u ++ p'.map .wMatched) ++ [.wMatched a, .ctrl .wDel] ++ v₂.map .wLet := by
            simp [List.map_append, List.append_assoc]
          have hpre_nc : UnivAlpha.ctrl .wDel ∉ u ++ p'.map .wMatched := by
            simp [hu .wDel, noCtrl_map (f := .wMatched) (fun _ _ => by simp) p' .wDel]
          rw [hs_eq, stepApply?_eraseLeft (f := UnivAlpha.wMatched)
            (fun _ _ h => by cases h; rfl) (fun _ => by simp) ha hpre_nc
            (noCtrl_map (f := .wLet) (fun _ _ => by simp) v₂ .wDel)])
      simpa [List.append_assoc] using h1
    have hlen : (p' ++ [a]).length + 1 = (p'.length + 1) + 1 := by simp
    rw [hlen]
    exact StepMulti.cons hstep (ih hp')

/-! #### Core simulation lemmas: `stripPrefix?`, `replaceFirst`, `stepApply?`, `step` -/

private lemma not_mem_wMatched_encodeAlg {α : Type*} (a : α) (A : NormalAlgorithm α) :
    UnivAlpha.wMatched a ∉ encodeAlg A := by
  intro hmem
  obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hmem
  simp only [encodeRule, List.mem_append, List.mem_singleton, List.mem_map] at hr
  rcases hr with (((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | h
  · cases hfin : r.isFinal <;> simp [encodeTag, hfin] at h
  · cases h
  · cases h
  · cases h
  · cases h

private lemma univ_stripPrefix {α : Type*} [DecidableEq α] (alph : List α)
    {A₁ A₂ : NormalAlgorithm α} {r : Rule α}
    (_hA₁ : AlgOver alph A₁) (hA₂ : AlgOver alph A₂)
    (hr : WordOver alph r.lhs ∧ WordOver alph r.rhs)
    {u : List α} (hu : WordOver alph u) :
    ∀ (p₁ p₂ v₂ : List α), r.lhs = p₁ ++ p₂ → WordOver alph v₂ →
      match stripPrefix? p₂ v₂ with
      | some rest =>
        ∃ k, StepMulti (universalAlg alph)
          (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ p₁.map .pMatched ++ [.ctrl .pCur]
            ++ p₂.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
            ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched ++ [.wCur] ++ v₂.map .wLet)
          k
          (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pMatched ++ [.ctrl .pCur, .arrow]
            ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
            ++ [.sep] ++ u.map .wDone ++ r.lhs.map .wMatched ++ [.wCur] ++ rest.map .wLet)
      | none =>
        match p₁ ++ v₂ with
        | b :: v' =>
          ∃ k, 0 < k ∧ StepMulti (universalAlg alph)
            (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ p₁.map .pMatched ++ [.ctrl .pCur]
              ++ p₂.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
              ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched ++ [.wCur] ++ v₂.map .wLet)
            k
            (encodeAlg A₁ ++ [encodeTag r.isFinal, .ctrl .pCur] ++ r.lhs.map .pLet
              ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
              ++ [.sep] ++ (u ++ [b]).map .wDone ++ [.wCur] ++ v'.map .wLet)
        | [] =>
          ∃ k, 0 < k ∧ StepMulti (universalAlg alph)
            (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ p₁.map .pMatched ++ [.ctrl .pCur]
              ++ p₂.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
              ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched ++ [.wCur] ++ v₂.map .wLet)
            k
            (encodeAlg (A₁ ++ [r]) ++ [.ctrl .ruleStart] ++ encodeAlg A₂
              ++ [.sep, .wCur] ++ u.map .wLet) := by
  intro p₁ p₂
  induction p₂ generalizing p₁ with
  | nil =>
    intro v₂ hpeq _
    simp only [stripPrefix?, List.append_nil] at hpeq ⊢
    subst hpeq
    exact ⟨0, by simpa [List.append_assoc] using StepMulti.refl (A := universalAlg alph) _⟩
  | cons a p₂' ih =>
    intro v₂ hpeq hv₂
    have hp_all : WordOver alph (p₁ ++ a :: p₂') := hpeq ▸ hr.1
    have hp₁ : WordOver alph p₁ := (wordOver_append.mp hp_all).1
    have ha : a ∈ alph := (wordOver_append.mp hp_all).2 a (List.mem_cons_self ..)
    have hp₂' : WordOver alph p₂' := fun x hx => (wordOver_append.mp hp_all).2 x (List.mem_cons_of_mem a hx)
    -- Step 1: pCur sees pLet a -> [pMatched a, pWait, ctrl (ask a)]
    have hstep_pCur : step (universalAlg alph)
        (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ p₁.map .pMatched ++ [.ctrl .pCur]
          ++ (a :: p₂').map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
          ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched ++ [.wCur] ++ v₂.map .wLet) =
        .cont (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait]
          ++ [.ctrl (.ask a)] ++ (p₂'.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd]
            ++ encodeAlg A₂ ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched)
          ++ [.wCur] ++ v₂.map .wLet) := by
      have hpre_nc : NoCtrl (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ p₁.map .pMatched) :=
        noCtrl_append.mpr ⟨noCtrl_append.mpr ⟨noCtrl_encodeAlg A₁,
          noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩,
          noCtrl_map (fun _ _ => by simp) p₁⟩
      have hsuf_nc : NoCtrl ((a :: p₂').map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd]
          ++ encodeAlg A₂ ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched ++ [.wCur]
          ++ v₂.map .wLet) := by
        repeat rw [noCtrl_append]
        refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨noCtrl_map (fun _ _ => by simp) _,
          noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
          noCtrl_map (fun _ _ => by simp) _⟩,
          noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
          noCtrl_encodeAlg A₂⟩,
          noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
          noCtrl_map (fun _ _ => by simp) _⟩,
          noCtrl_map (fun _ _ => by simp) _⟩,
          noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
          noCtrl_map (fun _ _ => by simp) _⟩
      have h1 := step_universalAlg_ctrl (alph := alph) (c := .pCur) (by simp [allUnivCtrls])
        hpre_nc hsuf_nc
        (res := .cont (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait]
          ++ [.ctrl (.ask a)] ++ (p₂'.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd]
            ++ encodeAlg A₂ ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched)
          ++ [.wCur] ++ v₂.map .wLet)) (by
          simp only [univCtrlBlock, List.cons_append, List.nil_append, stepApply?]
          have hsuf'_nc : UnivAlpha.ctrl .pCur ∉ p₂'.map .pLet ++ [.arrow] ++ r.rhs.map .qLet
              ++ [.ruleEnd] ++ encodeAlg A₂ ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched
              ++ [.wCur] ++ v₂.map .wLet := by
            simp [noCtrl_encodeAlg A₂ .pCur]
          have hs_eq : (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ p₁.map .pMatched)
              ++ [.ctrl .pCur] ++ ((a :: p₂').map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd]
                ++ encodeAlg A₂ ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched ++ [.wCur]
                ++ v₂.map .wLet) =
              (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ p₁.map .pMatched)
              ++ [.ctrl .pCur, .pLet a]
              ++ (p₂'.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
                ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched ++ [.wCur] ++ v₂.map .wLet) := by
            simp [List.append_assoc]
          have hfirst : applyRuleFirst
              (Rule.ordinary [.ctrl .pCur, .arrow] [.ctrl .pRestore, .arrow, .qWait])
              ((encodeAlg A₁ ++ [encodeTag r.isFinal] ++ p₁.map .pMatched)
                ++ [.ctrl .pCur] ++ ((a :: p₂').map .pLet ++ [.arrow] ++ r.rhs.map .qLet
                  ++ [.ruleEnd] ++ encodeAlg A₂ ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched
                  ++ [.wCur] ++ v₂.map .wLet)) = none := by
            rw [hs_eq]
            exact replaceFirst_pair_left_ne (by simp) (by simp) (hpre_nc .pCur) hsuf'_nc
          rw [hfirst, hs_eq, stepApply?_leftAct (f := UnivAlpha.pLet)
            (fun _ _ h => by cases h; rfl) (fun _ => by simp)
            (fun x => [.pMatched x, .pWait, .ctrl (.ask x)]) ha (hpre_nc .pCur) hsuf'_nc]
          simp [List.map_append, List.append_assoc])
      simpa [List.append_assoc] using h1
    -- Step 2: ask a zips right across mid to wCur
    let mid := p₂'.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
      ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched
    have hmid_rp : WordOver (univRightPass alph) mid := by
      intro x hx
      simp only [mid, List.mem_append, List.mem_singleton, List.mem_map] at hx
      rcases hx with (((((((⟨y, hy, rfl⟩ | rfl) | ⟨y, hy, rfl⟩) | rfl) | hA2) | rfl) |
        ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
      · exact progSyms_sub_rightPass alph _ (by simp [univProgSyms, hp₂' y hy])
      · exact progSyms_sub_rightPass alph _ (by simp [univProgSyms])
      · exact progSyms_sub_rightPass alph _ (by simp [univProgSyms, hr.2 y hy])
      · exact progSyms_sub_rightPass alph _ (by simp [univProgSyms])
      · exact progSyms_sub_rightPass alph _ (wordOver_encodeAlg_progSyms hA₂ x hA2)
      · simp [univRightPass]
      · simp [univRightPass, hu y hy]
      · simp [univRightPass, hp₁ y hy]
    have hmid_lp : WordOver (univLeftPass alph) mid := by
      intro x hx
      simp only [mid, List.mem_append, List.mem_singleton, List.mem_map] at hx
      rcases hx with (((((((⟨y, hy, rfl⟩ | rfl) | ⟨y, hy, rfl⟩) | rfl) | hA2) | rfl) |
        ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
      · exact progSyms_sub_leftPass alph _ (by simp [univProgSyms, hp₂' y hy])
      · exact progSyms_sub_leftPass alph _ (by simp [univProgSyms])
      · exact progSyms_sub_leftPass alph _ (by simp [univProgSyms, hr.2 y hy])
      · exact progSyms_sub_leftPass alph _ (by simp [univProgSyms])
      · exact progSyms_sub_leftPass alph _ (wordOver_encodeAlg_progSyms hA₂ x hA2)
      · simp [univLeftPass]
      · simp [univLeftPass, hu y hy]
      · simp [univLeftPass, hp₁ y hy]
    have hpreWait_nc : NoCtrl (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched
        ++ [.pWait]) := by
      repeat rw [noCtrl_append]
      exact ⟨⟨⟨noCtrl_encodeAlg A₁, noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩,
        noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩
    have hzip_ask := univ_ask_zip (alph := alph) ha
      (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait])
      mid (v₂.map .wLet) hpreWait_nc hmid_rp (noCtrl_map (fun _ _ => by simp) v₂)
    have hto_wCur : StepMulti (universalAlg alph)
        (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ p₁.map .pMatched ++ [.ctrl .pCur]
          ++ (a :: p₂').map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
          ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched ++ [.wCur] ++ v₂.map .wLet)
        (1 + mid.length)
        ((encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait] ++ mid)
          ++ [.ctrl (.ask a), .wCur] ++ v₂.map .wLet) := by
      simpa [List.append_assoc] using (StepMulti.single hstep_pCur).trans hzip_ask
    have hpre_wCur_nc : NoCtrl (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched
        ++ [.pWait] ++ mid) :=
      noCtrl_append.mpr ⟨hpreWait_nc, noCtrl_of_wordOver (noCtrl_univRightPass alph) hmid_rp⟩
    -- Helper for the mismatch / failure branch (shared between v₂ = [] and v₂ = c :: v₂' with c ≠ a)
    have hfail_branch :
        step (universalAlg alph)
          ((encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait] ++ mid)
            ++ [.ctrl (.ask a), .wCur] ++ v₂.map .wLet) =
          .cont ((encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait]
            ++ mid) ++ [.ctrl .wUndo] ++ v₂.map .wLet) →
        match p₁ ++ v₂ with
        | b :: v' =>
          ∃ k, 0 < k ∧ StepMulti (universalAlg alph)
            (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ p₁.map .pMatched ++ [.ctrl .pCur]
              ++ (a :: p₂').map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
              ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched ++ [.wCur] ++ v₂.map .wLet)
            k
            (encodeAlg A₁ ++ [encodeTag r.isFinal, .ctrl .pCur] ++ r.lhs.map .pLet
              ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
              ++ [.sep] ++ (u ++ [b]).map .wDone ++ [.wCur] ++ v'.map .wLet)
        | [] =>
          ∃ k, 0 < k ∧ StepMulti (universalAlg alph)
            (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ p₁.map .pMatched ++ [.ctrl .pCur]
              ++ (a :: p₂').map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
              ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched ++ [.wCur] ++ v₂.map .wLet)
            k
            (encodeAlg (A₁ ++ [r]) ++ [.ctrl .ruleStart] ++ encodeAlg A₂
              ++ [.sep, .wCur] ++ u.map .wLet) := by
      intro hstep_fail
      let uBase := encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait]
        ++ p₂'.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
        ++ [.sep] ++ u.map .wDone
      have huBase_nc : NoCtrl uBase := by
        unfold uBase; repeat rw [noCtrl_append]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨noCtrl_encodeAlg A₁,
          noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩,
          noCtrl_map (fun _ _ => by simp) _⟩,
          noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
          noCtrl_map (fun _ _ => by simp) _⟩,
          noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
          noCtrl_map (fun _ _ => by simp) _⟩,
          noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
          noCtrl_encodeAlg A₂⟩,
          noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
          noCtrl_map (fun _ _ => by simp) _⟩
      have huBase_noM : ∀ x, UnivAlpha.wMatched x ∉ uBase := by
        intro x
        simp only [uBase, List.mem_append, List.mem_singleton, List.mem_map, not_or]
        refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨not_mem_wMatched_encodeAlg x A₁, by cases r.isFinal <;> simp [encodeTag]⟩,
          by simp⟩, by simp⟩, by simp⟩, by simp⟩, by simp⟩, by simp⟩,
          not_mem_wMatched_encodeAlg x A₂⟩, by simp⟩, by simp⟩
      have hundo := univ_wUndo_loop alph uBase huBase_nc huBase_noM p₁ v₂ hp₁
      have hto_wAdv : StepMulti (universalAlg alph)
          (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ p₁.map .pMatched ++ [.ctrl .pCur]
            ++ (a :: p₂').map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
            ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched ++ [.wCur] ++ v₂.map .wLet)
          ((1 + mid.length) + 1 + (p₁.length + 1))
          (uBase ++ [.ctrl .wAdv] ++ (p₁ ++ v₂).map .wLet) := by
        have h12 := hto_wCur.trans (StepMulti.single hstep_fail)
        have heq_mid : (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched
            ++ [.pWait] ++ mid) ++ [.ctrl .wUndo] ++ v₂.map .wLet =
            uBase ++ p₁.map .wMatched ++ [.ctrl .wUndo] ++ v₂.map .wLet := by
          simp [uBase, mid, List.append_assoc]
        rw [heq_mid] at h12
        exact h12.trans hundo
      cases hvfull : p₁ ++ v₂ with
      | cons b v' =>
        have hbv' : WordOver alph (b :: v') := hvfull ▸ wordOver_append.mpr ⟨hp₁, hv₂⟩
        have hb : b ∈ alph := hbv' b (List.mem_cons_self ..)
        -- wAdv advances past b, emits pReset
        have hstep_adv : step (universalAlg alph)
            (uBase ++ [.ctrl .wAdv] ++ (b :: v').map .wLet) =
            .cont (uBase ++ [.ctrl .pReset, .wDone b, .wCur] ++ v'.map .wLet) := by
          exact step_universalAlg_ctrl (alph := alph) (c := .wAdv) (by simp [allUnivCtrls])
            huBase_nc (noCtrl_map (f := .wLet) (fun _ _ => by simp) (b :: v'))
            (res := .cont (uBase ++ [.ctrl .pReset, .wDone b, .wCur] ++ v'.map .wLet)) (by
              simp only [univCtrlBlock, stepApply?_append]
              have hs_eq : uBase ++ [.ctrl .wAdv] ++ (b :: v').map .wLet =
                  uBase ++ [.ctrl .wAdv, .wLet b] ++ v'.map .wLet := by simp [List.append_assoc]
              rw [hs_eq, stepApply?_leftAct (f := UnivAlpha.wLet) (fun _ _ h => by cases h; rfl)
                (fun _ => by simp) (fun x => [.ctrl .pReset, .wDone x, .wCur]) hb
                (huBase_nc .wAdv) (noCtrl_map (f := .wLet) (fun _ _ => by simp) v' .wAdv)])
        -- pReset zips left back to pWait
        let midR := p₂'.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
          ++ [.sep] ++ u.map .wDone
        have hmidR_lp : WordOver (univLeftPass alph) midR :=
          fun x hx => hmid_lp x (List.mem_append_left (p₁.map .wMatched) hx)
        have hzip_reset := univ_zipLeft (alph := alph) (c := .pReset) (by simp [allUnivCtrls])
          (noCtrl_univLeftPass alph) (target := .pWait)
          (by simp [univLeftPass, univProgSyms]) (fun _ => by simp) (repl := [.ctrl .pRewind]) rfl
          (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched)
          midR ([.wDone b, .wCur] ++ v'.map .wLet)
          (noCtrl_append.mpr ⟨noCtrl_append.mpr ⟨noCtrl_encodeAlg A₁,
            noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩,
            noCtrl_map (f := .pMatched) (fun _ _ => by simp) _⟩)
          hmidR_lp
          (noCtrl_append.mpr ⟨noCtrl_cons.mpr ⟨fun _ => by simp,
            noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
            noCtrl_map (f := .wLet) (fun _ _ => by simp) v'⟩)
        -- pRewind restores (p₁ ++ [a]) to .pLet
        have hp₁a : WordOver alph (p₁ ++ [a]) := wordOver_append.mpr ⟨hp₁, fun x hx => by
          simp at hx; subst hx; exact ha⟩
        have hrew := univ_convLeft_tag (alph := alph) (c := .pRewind) (by simp [allUnivCtrls])
          (f := .pMatched) (g := .pLet) (fun _ _ h => by cases h; rfl) (fun _ _ => by simp)
          (fun _ _ => by simp) (fun _ => by simp) (fun _ => by simp) (cOrd := .pCur) (cFin := .pCur)
          rfl r.isFinal (encodeAlg A₁) (p₁ ++ [a]) p₂'
          ([.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂ ++ [.sep]
            ++ (u ++ [b]).map .wDone ++ [.wCur] ++ v'.map .wLet)
          (noCtrl_encodeAlg A₁) hp₁a (fun c => by simp [noCtrl_encodeAlg A₂ c])
        rw [hvfull] at hto_wAdv
        simp only [ite_self] at hrew
        have h123 := (hto_wAdv.trans (StepMulti.single hstep_adv)).trans_eq
          (by simp [uBase, midR, List.append_assoc]) hzip_reset
        have h1234 := h123.trans_eq (by simp [midR, List.append_assoc]) hrew
        refine ⟨_, ?_, by simpa [hpeq, List.map_append, List.append_assoc] using h1234⟩
        omega
      | nil =>
        -- wAdv sees end of word -> wRewind -> pNext -> pRewindNext -> pSkip -> ruleStart
        have hstep_adv : step (universalAlg alph) (uBase ++ [.ctrl .wAdv] ++ []) =
            .cont (uBase ++ [.ctrl .wRewind]) := by
          exact step_universalAlg_ctrl (alph := alph) (c := .wAdv) (by simp [allUnivCtrls])
            huBase_nc noCtrl_nil (res := .cont (uBase ++ [.ctrl .wRewind])) (by
              simp only [univCtrlBlock, stepApply?_append]
              have hn : stepApply? (alph.map fun x =>
                  Rule.ordinary [.ctrl .wAdv, .wLet x] [.ctrl .pReset, .wDone x, .wCur])
                  (uBase ++ [.ctrl .wAdv] ++ []) = none := by
                rw [stepApply?_eq_none_iff]; intro r' hr'
                obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr'
                simp only [applyRuleFirst, Rule.ordinary, List.append_nil]
                exact replaceFirst_pair_left_end (huBase_nc .wAdv)
              rw [hn]
              simp only [stepApply?, applyRuleFirst, Rule.ordinary, List.append_nil]
              have hrep := replaceFirst_singleton_unique (m := (UnivAlpha.ctrl .wAdv : UnivAlpha α))
                (q := [.ctrl .wRewind]) (u := uBase) (v := []) (huBase_nc .wAdv) (by simp)
              simp only [List.append_nil] at hrep
              rw [hrep]; rfl)
        let uSep := encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait]
          ++ p₂'.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
        have huSep_nc : NoCtrl uSep := by
          unfold uSep; repeat rw [noCtrl_append]
          exact ⟨⟨⟨⟨⟨⟨⟨⟨noCtrl_encodeAlg A₁,
            noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩,
            noCtrl_map (fun _ _ => by simp) _⟩,
            noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
            noCtrl_map (fun _ _ => by simp) _⟩,
            noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
            noCtrl_map (fun _ _ => by simp) _⟩,
            noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
            noCtrl_encodeAlg A₂⟩
        have hwRew := univ_convLeft_target (alph := alph) (c := .wRewind) (by simp [allUnivCtrls])
          (f := .wDone) (g := .wLet) (fun _ _ h => by cases h; rfl) (fun _ _ => by simp)
          (fun _ _ => by simp) (target := .sep) (fun _ => by simp) (fun _ => by simp)
          (repl := [.ctrl .pNext, .sep, .wCur]) rfl uSep u [] [] huSep_nc hu noCtrl_nil
        let midN := p₂'.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
        have hmidN_lp : WordOver (univLeftPass alph) midN :=
          fun x hx => hmid_lp x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
        have hzip_next := univ_zipLeft (alph := alph) (c := .pNext) (by simp [allUnivCtrls])
          (noCtrl_univLeftPass alph) (target := .pWait)
          (by simp [univLeftPass, univProgSyms]) (fun _ => by simp) (repl := [.ctrl .pRewindNext])
          rfl (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched)
          midN ([.sep, .wCur] ++ u.map .wLet)
          (noCtrl_append.mpr ⟨noCtrl_append.mpr ⟨noCtrl_encodeAlg A₁,
            noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩,
            noCtrl_map (fun _ _ => by simp) _⟩)
          hmidN_lp
          (noCtrl_append.mpr ⟨noCtrl_cons.mpr ⟨fun _ => by simp,
            noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩, noCtrl_map (fun _ _ => by simp) u⟩)
        have hp₁a : WordOver alph (p₁ ++ [a]) := wordOver_append.mpr ⟨hp₁, fun x hx => by
          simp at hx; subst hx; exact ha⟩
        have hrewN := univ_convLeft_tag (alph := alph) (c := .pRewindNext) (by simp [allUnivCtrls])
          (f := .pMatched) (g := .pLet) (fun _ _ h => by cases h; rfl) (fun _ _ => by simp)
          (fun _ _ => by simp) (fun _ => by simp) (fun _ => by simp) (cOrd := .pSkip) (cFin := .pSkip)
          rfl r.isFinal (encodeAlg A₁) (p₁ ++ [a]) p₂'
          ([.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂ ++ [.sep, .wCur] ++ u.map .wLet)
          (noCtrl_encodeAlg A₁) hp₁a (by
            repeat rw [noCtrl_append]
            exact ⟨⟨⟨⟨⟨noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩,
              noCtrl_map (fun _ _ => by simp) _⟩,
              noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
              noCtrl_encodeAlg A₂⟩,
              noCtrl_cons.mpr ⟨fun _ => by simp,
                noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩⟩,
              noCtrl_map (fun _ _ => by simp) u⟩)
        have hbody_wo : WordOver (univRuleBody alph) (r.lhs.map .pLet ++ [.arrow] ++ r.rhs.map .qLet) := by
          intro x hx
          simp only [List.mem_append, List.mem_singleton, List.mem_map] at hx
          rcases hx with (⟨y, hy, rfl⟩ | rfl) | ⟨y, hy, rfl⟩
          · simp [univRuleBody, hr.1 y hy]
          · simp [univRuleBody]
          · simp [univRuleBody, hr.2 y hy]
        have hskip := univ_zipRight (alph := alph) (c := .pSkip) (by simp [allUnivCtrls])
          (noCtrl_univRuleBody alph) (target := .ruleEnd) (by simp [univRuleBody])
          (fun _ => by simp) (repl := [.ruleEnd, .ctrl .ruleStart]) rfl
          (encodeAlg A₁ ++ [encodeTag r.isFinal])
          (r.lhs.map .pLet ++ [.arrow] ++ r.rhs.map .qLet)
          (encodeAlg A₂ ++ [.sep, .wCur] ++ u.map .wLet)
          (noCtrl_append.mpr ⟨noCtrl_encodeAlg A₁,
            noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩)
          hbody_wo
          (noCtrl_append.mpr ⟨noCtrl_append.mpr ⟨noCtrl_encodeAlg A₂,
            noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩⟩,
            noCtrl_map (fun _ _ => by simp) u⟩)
        rw [hvfull, List.map_nil] at hto_wAdv
        simp only [ite_self] at hrewN
        have h12 := (hto_wAdv.trans (StepMulti.single hstep_adv)).trans_eq
          (by simp [uBase, uSep, List.append_assoc]) hwRew
        have h123 := h12.trans_eq (by simp [uSep, midN, List.append_assoc]) hzip_next
        have h1234 := h123.trans_eq (by simp [midN, List.append_assoc]) hrewN
        have h12345 := h1234.trans_eq (by simp [hpeq, List.append_assoc]) hskip
        refine ⟨_, ?_, by
          simpa [encodeAlg, encodeRule, List.flatMap_append, List.append_assoc] using h12345⟩
        omega
    -- Now case split on v₂
    cases v₂ with
    | nil =>
      simp only [stripPrefix?]
      refine hfail_branch ?_
      have hca : UnivCtrl.ask a ∈ allUnivCtrls alph := by simp [allUnivCtrls, ha]
      have h1 := step_universalAlg_ctrl (alph := alph) hca hpre_wCur_nc
        (show NoCtrl [.wCur] from noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩)
        (res := .cont ((encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched
          ++ [.pWait] ++ mid) ++ [.ctrl .wUndo])) (by
          simp only [univCtrlBlock, List.cons_append, List.nil_append, stepApply?,
            applyRuleFirst, Rule.ordinary]
          have hs_eq : (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched
              ++ [.pWait] ++ mid) ++ [.ctrl (.ask a)] ++ [.wCur] =
              (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait] ++ mid)
                ++ [.ctrl (.ask a), .wCur] := by simp [List.append_assoc]
          rw [hs_eq, replaceFirst_triple_end2 (by simp) (hpre_wCur_nc (.ask a))]
          have h2 := replaceFirst_pair_left_eq (m := (UnivAlpha.ctrl (.ask a) : UnivAlpha α))
            (x := .wCur) (q := [.ctrl .wUndo])
            (u := encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait] ++ mid)
            (v := []) (by simp) (hpre_wCur_nc (.ask a)) (by simp)
          simp only [List.append_nil] at h2
          rw [h2]; rfl)
      simpa [List.append_assoc] using h1
    | cons c v₂' =>
      simp only [stripPrefix?]
      by_cases hac : a = c
      · subst hac
        simp only [↓reduceIte]
        have hv₂' : WordOver alph v₂' := fun x hx => hv₂ x (List.mem_cons_of_mem a hx)
        -- Match! [ctrl (ask a), wCur, wLet a] -> [ctrl ok, wMatched a, wCur]
        have hstep_ok : step (universalAlg alph)
            ((encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait] ++ mid)
              ++ [.ctrl (.ask a), .wCur] ++ (a :: v₂').map .wLet) =
            .cont ((encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait]
              ++ mid) ++ [.ctrl .ok, .wMatched a, .wCur] ++ v₂'.map .wLet) := by
          have hca : UnivCtrl.ask a ∈ allUnivCtrls alph := by simp [allUnivCtrls, ha]
          have hv_all : NoCtrl ([.wCur] ++ (a :: v₂').map .wLet) :=
            noCtrl_append.mpr ⟨noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩,
              noCtrl_map (fun _ _ => by simp) _⟩
          have h1 := step_universalAlg_ctrl (alph := alph) hca hpre_wCur_nc hv_all
            (res := .cont ((encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched
              ++ [.pWait] ++ mid) ++ [.ctrl .ok, .wMatched a, .wCur] ++ v₂'.map .wLet)) (by
              simp only [univCtrlBlock, List.cons_append, List.nil_append, stepApply?,
                applyRuleFirst, Rule.ordinary]
              have hs_eq : (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched
                  ++ [.pWait] ++ mid) ++ [.ctrl (.ask a)] ++ .wCur :: (a :: v₂').map .wLet =
                  (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait]
                    ++ mid) ++ [.ctrl (.ask a), .wCur, .wLet a] ++ v₂'.map .wLet := by
                simp [List.append_assoc]
              rw [hs_eq, replaceFirst_triple_unique (by simp) (by simp)
                (hpre_wCur_nc (.ask a)) (noCtrl_map (f := .wLet) (fun _ _ => by simp) v₂' (.ask a))]
              rfl)
          simpa [List.append_assoc] using h1
        -- ok zips left across mid back to pWait -> pCur
        have hzip_ok := univ_zipLeft (alph := alph) (c := .ok) (by simp [allUnivCtrls])
          (noCtrl_univLeftPass alph) (target := .pWait)
          (by simp [univLeftPass, univProgSyms]) (fun _ => by simp) (repl := [.ctrl .pCur]) rfl
          (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched)
          mid ([.wMatched a, .wCur] ++ v₂'.map .wLet)
          (noCtrl_append.mpr ⟨noCtrl_append.mpr ⟨noCtrl_encodeAlg A₁,
            noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩,
            noCtrl_map (f := .pMatched) (fun _ _ => by simp) _⟩)
          hmid_lp
          (noCtrl_append.mpr ⟨noCtrl_cons.mpr ⟨fun _ => by simp,
            noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
            noCtrl_map (f := .wLet) (fun _ _ => by simp) v₂'⟩)
        have hround : StepMulti (universalAlg alph)
            (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ p₁.map .pMatched ++ [.ctrl .pCur]
              ++ (a :: p₂').map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
              ++ [.sep] ++ u.map .wDone ++ p₁.map .wMatched ++ [.wCur] ++ (a :: v₂').map .wLet)
            ((1 + mid.length) + 1 + (mid.length + 1))
            (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.ctrl .pCur]
              ++ p₂'.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
              ++ [.sep] ++ u.map .wDone ++ (p₁ ++ [a]).map .wMatched ++ [.wCur] ++ v₂'.map .wLet) := by
          have h12 := hto_wCur.trans (StepMulti.single hstep_ok)
          have hzip_ok' : StepMulti (universalAlg alph)
              ((encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait] ++ mid)
                ++ [.ctrl .ok, .wMatched a, .wCur] ++ v₂'.map .wLet)
              (mid.length + 1)
              (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.ctrl .pCur]
                ++ p₂'.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
                ++ [.sep] ++ u.map .wDone ++ (p₁ ++ [a]).map .wMatched ++ [.wCur] ++ v₂'.map .wLet) := by
            simpa [mid, List.map_append, List.append_assoc] using hzip_ok
          exact h12.trans hzip_ok'
        have hih := ih (p₁ ++ [a]) v₂' (by simpa [List.append_assoc] using hpeq) hv₂'
        cases hsp : stripPrefix? p₂' v₂' with
        | some rest =>
          rw [hsp] at hih; obtain ⟨k, hk⟩ := hih
          exact ⟨_, hround.trans hk⟩
        | none =>
          rw [hsp] at hih
          have hrew_pv : (p₁ ++ [a]) ++ v₂' = p₁ ++ a :: v₂' := by simp [List.append_assoc]
          rw [hrew_pv] at hih
          cases hpv : p₁ ++ a :: v₂' with
          | nil => rw [hpv] at hih; obtain ⟨k, _, hk⟩ := hih; exact ⟨_, by omega, hround.trans hk⟩
          | cons b v' =>
            rw [hpv] at hih; obtain ⟨k, _, hk⟩ := hih; exact ⟨_, by omega, hround.trans hk⟩
      · simp only [hac, ↓reduceIte]
        refine hfail_branch ?_
        have hca : UnivCtrl.ask a ∈ allUnivCtrls alph := by simp [allUnivCtrls, ha]
        have hv_all : NoCtrl ([.wCur] ++ (c :: v₂').map .wLet) :=
          noCtrl_append.mpr ⟨noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩,
            noCtrl_map (fun _ _ => by simp) _⟩
        have h1 := step_universalAlg_ctrl (alph := alph) hca hpre_wCur_nc hv_all
          (res := .cont ((encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched
            ++ [.pWait] ++ mid) ++ [.ctrl .wUndo] ++ (c :: v₂').map .wLet)) (by
            simp only [univCtrlBlock, List.cons_append, List.nil_append, stepApply?,
              applyRuleFirst, Rule.ordinary]
            have hs_eq : (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched
                ++ [.pWait] ++ mid) ++ [.ctrl (.ask a)] ++ .wCur :: (c :: v₂').map .wLet =
                (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait]
                  ++ mid) ++ [.ctrl (.ask a), .wCur, .wLet c] ++ v₂'.map .wLet := by
              simp [List.append_assoc]
            have h1 : replaceFirst [.ctrl (.ask a), .wCur, .wLet a]
                [.ctrl .ok, .wMatched a, .wCur]
                ((encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait]
                  ++ mid) ++ [.ctrl (.ask a)] ++ .wCur :: (c :: v₂').map .wLet) = none := by
              rw [hs_eq]
              exact replaceFirst_triple_ne_third (fun h => hac (UnivAlpha.wLet.inj h))
                (by simp) (by simp) (hpre_wCur_nc (.ask a))
                (noCtrl_map (f := .wLet) (fun _ _ => by simp) v₂' (.ask a))
            rw [h1]
            have hs_eq2 : (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched
                ++ [.pWait] ++ mid) ++ [.ctrl (.ask a)] ++ .wCur :: (c :: v₂').map .wLet =
                (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ (p₁ ++ [a]).map .pMatched ++ [.pWait]
                  ++ mid) ++ [.ctrl (.ask a), .wCur] ++ (c :: v₂').map .wLet := by
              simp [List.append_assoc]
            rw [hs_eq2, replaceFirst_pair_left_eq (by simp) (hpre_wCur_nc (.ask a))
              (noCtrl_map (f := .wLet) (fun _ _ => by simp) (c :: v₂') (.ask a))]
            rfl)
        simpa [List.append_assoc] using h1

private lemma univ_copyQ_loop {α : Type*} [DecidableEq α] (alph : List α)
    {A₁ A₂ : NormalAlgorithm α} {r : Rule α}
    (hA₂ : AlgOver alph A₂) (hr : WordOver alph r.lhs ∧ WordOver alph r.rhs)
    {u rest : List α} (hu : WordOver alph u) :
    ∀ (q₁ q₂ : List α), r.rhs = q₁ ++ q₂ →
      ∃ k, StepMulti (universalAlg alph)
        (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow] ++ q₁.map .qDone
          ++ [.ctrl .qCur] ++ q₂.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
          ++ [.sep] ++ (u ++ q₁).map .wDone ++ [.wInsert] ++ rest.map .wLet)
        k
        (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow] ++ r.rhs.map .qDone
          ++ [.ctrl .qCur, .ruleEnd] ++ encodeAlg A₂
          ++ [.sep] ++ (u ++ r.rhs).map .wDone ++ [.wInsert] ++ rest.map .wLet) := by
  intro q₁ q₂
  induction q₂ generalizing q₁ with
  | nil =>
    intro hqeq
    simp only [List.append_nil] at hqeq; subst hqeq
    exact ⟨0, by simpa [List.append_assoc] using StepMulti.refl (A := universalAlg alph) _⟩
  | cons a q₂' ih =>
    intro hqeq
    have hq_all : WordOver alph (q₁ ++ a :: q₂') := hqeq ▸ hr.2
    have hq₁ : WordOver alph q₁ := (wordOver_append.mp hq_all).1
    have ha : a ∈ alph := (wordOver_append.mp hq_all).2 a (List.mem_cons_self ..)
    have hq₂' : WordOver alph q₂' := fun x hx => (wordOver_append.mp hq_all).2 x (List.mem_cons_of_mem a hx)
    have hpre_nc : NoCtrl (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
        ++ q₁.map .qDone) := by
      repeat rw [noCtrl_append]
      exact ⟨⟨⟨⟨noCtrl_encodeAlg A₁, noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩,
        noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
        noCtrl_map (fun _ _ => by simp) _⟩
    let midQ := q₂'.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂ ++ [.sep] ++ (u ++ q₁).map .wDone
    have hmidQ_rp : WordOver (univRightPass alph) midQ := by
      intro x hx
      simp only [midQ, List.mem_append, List.mem_singleton, List.mem_map] at hx
      rcases hx with ((((⟨y, hy, rfl⟩ | rfl) | hA2) | rfl) | ⟨y, hy, rfl⟩)
      · exact progSyms_sub_rightPass alph _ (by simp [univProgSyms, hq₂' y hy])
      · exact progSyms_sub_rightPass alph _ (by simp [univProgSyms])
      · exact progSyms_sub_rightPass alph _ (wordOver_encodeAlg_progSyms hA₂ x hA2)
      · simp [univRightPass]
      · simp [univRightPass, (wordOver_append.mpr ⟨hu, hq₁⟩) y (List.mem_append.mpr hy)]
    have hmidQ_lp : WordOver (univLeftPass alph) midQ := by
      intro x hx
      simp only [midQ, List.mem_append, List.mem_singleton, List.mem_map] at hx
      rcases hx with ((((⟨y, hy, rfl⟩ | rfl) | hA2) | rfl) | ⟨y, hy, rfl⟩)
      · exact progSyms_sub_leftPass alph _ (by simp [univProgSyms, hq₂' y hy])
      · exact progSyms_sub_leftPass alph _ (by simp [univProgSyms])
      · exact progSyms_sub_leftPass alph _ (wordOver_encodeAlg_progSyms hA₂ x hA2)
      · simp [univLeftPass]
      · simp [univLeftPass, (wordOver_append.mpr ⟨hu, hq₁⟩) y (List.mem_append.mpr hy)]
    have hmidQ_nc : NoCtrl midQ := noCtrl_of_wordOver (noCtrl_univRightPass alph) hmidQ_rp
    -- Step 1: qCur sees qLet a -> [qDone a, qWait, ctrl (put a)]
    have hstep1 : step (universalAlg alph)
        (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow] ++ q₁.map .qDone
          ++ [.ctrl .qCur] ++ (a :: q₂').map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
          ++ [.sep] ++ (u ++ q₁).map .wDone ++ [.wInsert] ++ rest.map .wLet) =
        .cont ((encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
          ++ (q₁ ++ [a]).map .qDone ++ [.qWait])
          ++ [.ctrl (.put a)] ++ midQ ++ [.wInsert] ++ rest.map .wLet) := by
      have hsuf_nc : NoCtrl ((a :: q₂').map .qLet ++ [.ruleEnd] ++ encodeAlg A₂ ++ [.sep]
          ++ (u ++ q₁).map .wDone ++ [.wInsert] ++ rest.map .wLet) := by
        repeat rw [noCtrl_append]
        exact ⟨⟨⟨⟨⟨⟨noCtrl_map (fun _ _ => by simp) _,
          noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩, noCtrl_encodeAlg A₂⟩,
          noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
          noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
          noCtrl_map (fun _ _ => by simp) _⟩
      have h1 := step_universalAlg_ctrl (alph := alph) (c := .qCur) (by simp [allUnivCtrls])
        hpre_nc hsuf_nc
        (res := .cont ((encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
          ++ (q₁ ++ [a]).map .qDone ++ [.qWait])
          ++ [.ctrl (.put a)] ++ midQ ++ [.wInsert] ++ rest.map .wLet)) (by
          simp only [univCtrlBlock, List.cons_append, List.nil_append, stepApply?]
          have hs_eq : (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
              ++ q₁.map .qDone) ++ [.ctrl .qCur] ++ ((a :: q₂').map .qLet ++ [.ruleEnd]
                ++ encodeAlg A₂ ++ [.sep] ++ (u ++ q₁).map .wDone ++ [.wInsert] ++ rest.map .wLet) =
              (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow] ++ q₁.map .qDone)
              ++ [.ctrl .qCur, .qLet a] ++ (midQ ++ [.wInsert] ++ rest.map .wLet) := by
            simp [midQ, List.append_assoc]
          have hsuf'_nc : UnivAlpha.ctrl .qCur ∉ midQ ++ [.wInsert] ++ rest.map .wLet := by
            simp [hmidQ_nc .qCur]
          have hfirst : applyRuleFirst
              (Rule.ordinary [.ctrl .qCur, .ruleEnd] [.ctrl .qRestore, .ruleEnd])
              ((encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
                ++ q₁.map .qDone) ++ [.ctrl .qCur] ++ ((a :: q₂').map .qLet ++ [.ruleEnd]
                  ++ encodeAlg A₂ ++ [.sep] ++ (u ++ q₁).map .wDone ++ [.wInsert]
                  ++ rest.map .wLet)) = none := by
            rw [hs_eq]
            exact replaceFirst_pair_left_ne (by simp) (by simp) (hpre_nc .qCur) hsuf'_nc
          rw [hfirst, hs_eq, stepApply?_leftAct (f := UnivAlpha.qLet)
            (fun _ _ h => by cases h; rfl) (fun _ => by simp)
            (fun x => [.qDone x, .qWait, .ctrl (.put x)]) ha (hpre_nc .qCur) hsuf'_nc]
          simp [midQ, List.map_append, List.append_assoc])
      simpa [List.append_assoc] using h1
    -- Step 2: put a zips right across midQ to wInsert -> [ctrl goQ, wDone a, wInsert]
    have hpreQ_nc : NoCtrl (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
        ++ (q₁ ++ [a]).map .qDone ++ [.qWait]) := by
      repeat rw [noCtrl_append]
      exact ⟨⟨⟨⟨⟨noCtrl_encodeAlg A₁, noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩,
        noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
        noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩
    have hstep2 := univ_zipRight (alph := alph) (c := .put a) (by simp [allUnivCtrls, ha])
      (noCtrl_univRightPass alph) (target := .wInsert)
      (by simp [univRightPass, univProgSyms]) (fun _ => by simp)
      (repl := [.ctrl .goQ, .wDone a, .wInsert]) rfl
      (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
        ++ (q₁ ++ [a]).map .qDone ++ [.qWait])
      midQ (rest.map .wLet) hpreQ_nc hmidQ_rp (noCtrl_map (fun _ _ => by simp) rest)
    -- Step 3: goQ zips left across midQ to qWait -> ctrl qCur
    have hstep3 := univ_zipLeft (alph := alph) (c := .goQ) (by simp [allUnivCtrls])
      (noCtrl_univLeftPass alph) (target := .qWait)
      (by simp [univLeftPass, univProgSyms]) (fun _ => by simp) (repl := [.ctrl .qCur]) rfl
      (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
        ++ (q₁ ++ [a]).map .qDone)
      midQ ([.wDone a, .wInsert] ++ rest.map .wLet)
      (by repeat rw [noCtrl_append]
          exact ⟨⟨⟨⟨noCtrl_encodeAlg A₁, noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩,
            noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
            noCtrl_map (fun _ _ => by simp) _⟩)
      hmidQ_lp
      (noCtrl_append.mpr ⟨noCtrl_cons.mpr ⟨fun _ => by simp,
        noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩, noCtrl_map (fun _ _ => by simp) rest⟩)
    obtain ⟨k, hrest⟩ := ih (q₁ ++ [a]) (by simpa [List.append_assoc] using hqeq)
    have h123 : StepMulti (universalAlg alph)
        (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow] ++ q₁.map .qDone
          ++ [.ctrl .qCur] ++ (a :: q₂').map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
          ++ [.sep] ++ (u ++ q₁).map .wDone ++ [.wInsert] ++ rest.map .wLet)
        ((1 + (midQ.length + 1)) + (midQ.length + 1))
        (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
          ++ (q₁ ++ [a]).map .qDone ++ [.ctrl .qCur] ++ q₂'.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
          ++ [.sep] ++ (u ++ (q₁ ++ [a])).map .wDone ++ [.wInsert] ++ rest.map .wLet) := by
      have h12 := (StepMulti.single hstep1).trans hstep2
      have hstep3' : StepMulti (universalAlg alph)
          ((encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
            ++ (q₁ ++ [a]).map .qDone ++ [.qWait]) ++ midQ
            ++ [.ctrl .goQ, .wDone a, .wInsert] ++ rest.map .wLet)
          (midQ.length + 1)
          (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
            ++ (q₁ ++ [a]).map .qDone ++ [.ctrl .qCur] ++ midQ
            ++ [.wDone a, .wInsert] ++ rest.map .wLet) := by
        simpa [List.append_assoc] using hstep3
      simpa [midQ, List.map_append, List.append_assoc] using h12.trans hstep3'
    exact ⟨_, h123.trans hrest⟩

private lemma univ_onMatch {α : Type*} [DecidableEq α] (alph : List α)
    {A₁ A₂ : NormalAlgorithm α} {r : Rule α}
    (hA₁ : AlgOver alph A₁) (hA₂ : AlgOver alph A₂)
    (hr : WordOver alph r.lhs ∧ WordOver alph r.rhs)
    {u rest : List α} (hu : WordOver alph u) (hrest : WordOver alph rest) :
    if r.isFinal then
      ∃ k, 0 < k ∧ EvaluatesTo (universalAlg alph)
        (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pMatched ++ [.ctrl .pCur, .arrow]
          ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
          ++ [.sep] ++ u.map .wDone ++ r.lhs.map .wMatched ++ [.wCur] ++ rest.map .wLet)
        k ((u ++ r.rhs ++ rest).map .letter)
    else
      ∃ k, 0 < k ∧ StepMulti (universalAlg alph)
        (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pMatched ++ [.ctrl .pCur, .arrow]
          ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
          ++ [.sep] ++ u.map .wDone ++ r.lhs.map .wMatched ++ [.wCur] ++ rest.map .wLet)
        k ([.ctrl .ruleStart] ++ encodeAlg (A₁ ++ r :: A₂)
          ++ [.sep, .wCur] ++ (u ++ r.rhs ++ rest).map .wLet) := by
  -- 1. [pCur, arrow] -> [pRestore, arrow, qWait]
  have h1 : step (universalAlg alph)
      (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pMatched ++ [.ctrl .pCur, .arrow]
        ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
        ++ [.sep] ++ u.map .wDone ++ r.lhs.map .wMatched ++ [.wCur] ++ rest.map .wLet) =
      .cont (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pMatched ++ [.ctrl .pRestore]
        ++ [.arrow, .qWait] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
        ++ [.sep] ++ u.map .wDone ++ r.lhs.map .wMatched ++ [.wCur] ++ rest.map .wLet) := by
    have hpre_nc : NoCtrl (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pMatched) :=
      noCtrl_append.mpr ⟨noCtrl_append.mpr ⟨noCtrl_encodeAlg A₁,
        noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩,
        noCtrl_map (fun _ _ => by simp) _⟩
    have hsuf_nc : NoCtrl ([.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂ ++ [.sep]
        ++ u.map .wDone ++ r.lhs.map .wMatched ++ [.wCur] ++ rest.map .wLet) := by
      repeat rw [noCtrl_append]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩,
        noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
        noCtrl_encodeAlg A₂⟩, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
        noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_map (fun _ _ => by simp) _⟩,
        noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩, noCtrl_map (fun _ _ => by simp) _⟩
    have hs := step_universalAlg_ctrl (alph := alph) (c := .pCur) (by simp [allUnivCtrls])
      hpre_nc hsuf_nc
      (res := .cont (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pMatched
        ++ [.ctrl .pRestore] ++ [.arrow, .qWait] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
        ++ [.sep] ++ u.map .wDone ++ r.lhs.map .wMatched ++ [.wCur] ++ rest.map .wLet)) (by
        simp only [univCtrlBlock, List.cons_append, List.nil_append, stepApply?,
          applyRuleFirst, Rule.ordinary]
        have hs_eq : (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pMatched)
            ++ [.ctrl .pCur] ++ (.arrow :: (r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂ ++ [.sep]
              ++ u.map .wDone ++ r.lhs.map .wMatched ++ [.wCur] ++ rest.map .wLet)) =
            (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pMatched)
            ++ [.ctrl .pCur, .arrow]
            ++ (r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂ ++ [.sep] ++ u.map .wDone
              ++ r.lhs.map .wMatched ++ [.wCur] ++ rest.map .wLet) := by simp [List.append_assoc]
        have hsuf'_nc : UnivAlpha.ctrl .pCur ∉ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
            ++ [.sep] ++ u.map .wDone ++ r.lhs.map .wMatched ++ [.wCur] ++ rest.map .wLet := by
          simp [noCtrl_encodeAlg A₂ .pCur]
        rw [hs_eq, replaceFirst_pair_left_eq (by simp) (hpre_nc .pCur) hsuf'_nc]
        simp [List.append_assoc])
    simpa [List.append_assoc] using hs
  -- 2. pRestore restores r.lhs.map .pMatched to .pLet -> goDel
  have h2 := univ_convLeft_tag (alph := alph) (c := .pRestore) (by simp [allUnivCtrls])
    (f := .pMatched) (g := .pLet) (fun _ _ h => by cases h; rfl) (fun _ _ => by simp)
    (fun _ _ => by simp) (fun _ => by simp) (fun _ => by simp) (cOrd := .goDel) (cFin := .goDel)
    rfl r.isFinal (encodeAlg A₁) r.lhs []
    ([.arrow, .qWait] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂ ++ [.sep]
      ++ u.map .wDone ++ r.lhs.map .wMatched ++ [.wCur] ++ rest.map .wLet)
    (noCtrl_encodeAlg A₁) hr.1 (by
      repeat rw [noCtrl_append]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
        noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
        noCtrl_encodeAlg A₂⟩, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
        noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_map (fun _ _ => by simp) _⟩,
        noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩, noCtrl_map (fun _ _ => by simp) _⟩)
  -- 3. goDel zips right to wCur -> wDel
  let midDel := r.lhs.map .pLet ++ [.arrow, .qWait] ++ r.rhs.map .qLet ++ [.ruleEnd]
    ++ encodeAlg A₂ ++ [.sep] ++ u.map .wDone ++ r.lhs.map .wMatched
  have hmidDel_rp : WordOver (univRightPass alph) midDel := by
    intro x hx
    simp only [midDel, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hx
    rcases hx with (((((((⟨y, hy, rfl⟩ | (rfl | rfl)) | ⟨y, hy, rfl⟩) | rfl) | hA2) | rfl) |
      ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · exact progSyms_sub_rightPass alph _ (by simp [univProgSyms, hr.1 y hy])
    · exact progSyms_sub_rightPass alph _ (by simp [univProgSyms])
    · simp [univRightPass]
    · exact progSyms_sub_rightPass alph _ (by simp [univProgSyms, hr.2 y hy])
    · exact progSyms_sub_rightPass alph _ (by simp [univProgSyms])
    · exact progSyms_sub_rightPass alph _ (wordOver_encodeAlg_progSyms hA₂ x hA2)
    · simp [univRightPass]
    · simp [univRightPass, hu y hy]
    · simp [univRightPass, hr.1 y hy]
  have h3 := univ_zipRight (alph := alph) (c := .goDel) (by simp [allUnivCtrls])
    (noCtrl_univRightPass alph) (target := .wCur) (by simp [univRightPass, univProgSyms])
    (fun _ => by simp) (repl := [.ctrl .wDel]) rfl
    (encodeAlg A₁ ++ [encodeTag r.isFinal]) midDel (rest.map .wLet)
    (noCtrl_append.mpr ⟨noCtrl_encodeAlg A₁,
      noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩)
    hmidDel_rp (noCtrl_map (fun _ _ => by simp) rest)
  -- 4. wDel erases r.lhs.map .wMatched -> [goQ, wInsert]
  let uDel := encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow, .qWait]
    ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂ ++ [.sep] ++ u.map .wDone
  have huDel_nc : NoCtrl uDel := by
    unfold uDel; repeat rw [noCtrl_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨noCtrl_encodeAlg A₁,
      noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩,
      noCtrl_map (fun _ _ => by simp) _⟩,
      noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩⟩,
      noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
      noCtrl_encodeAlg A₂⟩, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
      noCtrl_map (fun _ _ => by simp) _⟩
  have huDel_noM : ∀ x, UnivAlpha.wMatched x ∉ uDel := by
    intro x
    simp only [uDel, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      not_or]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨not_mem_wMatched_encodeAlg x A₁, by cases r.isFinal <;> simp [encodeTag]⟩,
      by simp⟩, ⟨by simp, by simp⟩⟩, by simp⟩, by simp⟩,
      not_mem_wMatched_encodeAlg x A₂⟩, by simp⟩, by simp⟩
  have h4 := univ_wDel_loop alph uDel huDel_nc huDel_noM rest r.lhs hr.1
  -- 5. goQ zips left to qWait -> qCur
  let midGoQ := r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂ ++ [.sep] ++ u.map .wDone
  have hmidGoQ_lp : WordOver (univLeftPass alph) midGoQ := by
    intro x hx
    simp only [midGoQ, List.mem_append, List.mem_singleton, List.mem_map] at hx
    rcases hx with ((((⟨y, hy, rfl⟩ | rfl) | hA2) | rfl) | ⟨y, hy, rfl⟩)
    · exact progSyms_sub_leftPass alph _ (by simp [univProgSyms, hr.2 y hy])
    · exact progSyms_sub_leftPass alph _ (by simp [univProgSyms])
    · exact progSyms_sub_leftPass alph _ (wordOver_encodeAlg_progSyms hA₂ x hA2)
    · simp [univLeftPass]
    · simp [univLeftPass, hu y hy]
  have h5 := univ_zipLeft (alph := alph) (c := .goQ) (by simp [allUnivCtrls])
    (noCtrl_univLeftPass alph) (target := .qWait) (by simp [univLeftPass, univProgSyms])
    (fun _ => by simp) (repl := [.ctrl .qCur]) rfl
    (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow])
    midGoQ ([.wInsert] ++ rest.map .wLet)
    (by repeat rw [noCtrl_append]
        exact ⟨⟨⟨noCtrl_encodeAlg A₁, noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩,
          noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩)
    hmidGoQ_lp
    (noCtrl_append.mpr ⟨noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩,
      noCtrl_map (fun _ _ => by simp) rest⟩)
  -- 6. Copy q into wInsert
  obtain ⟨k6, h6⟩ := univ_copyQ_loop alph (A₁ := A₁) hA₂ hr hu (rest := rest) [] r.rhs rfl
  -- 7. [qCur, ruleEnd] -> [qRestore, ruleEnd]
  have h7 : step (universalAlg alph)
      (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow] ++ r.rhs.map .qDone
        ++ [.ctrl .qCur, .ruleEnd] ++ encodeAlg A₂
        ++ [.sep] ++ (u ++ r.rhs).map .wDone ++ [.wInsert] ++ rest.map .wLet) =
      .cont (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow] ++ r.rhs.map .qDone
        ++ [.ctrl .qRestore] ++ [.ruleEnd] ++ encodeAlg A₂
        ++ [.sep] ++ (u ++ r.rhs).map .wDone ++ [.wInsert] ++ rest.map .wLet) := by
    have hpre_nc : NoCtrl (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
        ++ r.rhs.map .qDone) := by
      repeat rw [noCtrl_append]
      exact ⟨⟨⟨⟨noCtrl_encodeAlg A₁, noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩,
        noCtrl_map (fun _ _ => by simp) _⟩, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩,
        noCtrl_map (fun _ _ => by simp) _⟩
    have hsuf_nc : NoCtrl ([.ruleEnd] ++ encodeAlg A₂ ++ [.sep] ++ (u ++ r.rhs).map .wDone
        ++ [.wInsert] ++ rest.map .wLet) := by
      repeat rw [noCtrl_append]
      exact ⟨⟨⟨⟨⟨noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩, noCtrl_encodeAlg A₂⟩,
        noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩, noCtrl_map (fun _ _ => by simp) _⟩,
        noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩, noCtrl_map (fun _ _ => by simp) _⟩
    have hs := step_universalAlg_ctrl (alph := alph) (c := .qCur) (by simp [allUnivCtrls])
      hpre_nc hsuf_nc
      (res := .cont (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
        ++ r.rhs.map .qDone ++ [.ctrl .qRestore] ++ [.ruleEnd] ++ encodeAlg A₂
        ++ [.sep] ++ (u ++ r.rhs).map .wDone ++ [.wInsert] ++ rest.map .wLet)) (by
        simp only [univCtrlBlock, List.cons_append, List.nil_append, stepApply?,
          applyRuleFirst, Rule.ordinary]
        have hs_eq : (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
            ++ r.rhs.map .qDone) ++ [.ctrl .qCur] ++ (.ruleEnd :: (encodeAlg A₂ ++ [.sep]
              ++ (u ++ r.rhs).map .wDone ++ [.wInsert] ++ rest.map .wLet)) =
            (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
              ++ r.rhs.map .qDone) ++ [.ctrl .qCur, .ruleEnd]
            ++ (encodeAlg A₂ ++ [.sep] ++ (u ++ r.rhs).map .wDone ++ [.wInsert]
              ++ rest.map .wLet) := by simp [List.append_assoc]
        have hsuf'_nc : UnivAlpha.ctrl .qCur ∉ encodeAlg A₂ ++ [.sep] ++ (u ++ r.rhs).map .wDone
            ++ [.wInsert] ++ rest.map .wLet := by
          simp [noCtrl_encodeAlg A₂ .qCur]
        rw [hs_eq, replaceFirst_pair_left_eq (by simp) (hpre_nc .qCur) hsuf'_nc]
        simp [List.append_assoc])
    simpa [List.append_assoc] using hs
  -- 8. qRestore restores r.rhs.map .qDone to .qLet -> checkTag
  have h8 := univ_convLeft_target (alph := alph) (c := .qRestore) (by simp [allUnivCtrls])
    (f := .qDone) (g := .qLet) (fun _ _ h => by cases h; rfl) (fun _ _ => by simp)
    (fun _ _ => by simp) (target := .arrow) (fun _ => by simp) (fun _ => by simp)
    (repl := [.ctrl .checkTag, .arrow]) rfl
    (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet) r.rhs []
    ([.ruleEnd] ++ encodeAlg A₂ ++ [.sep] ++ (u ++ r.rhs).map .wDone ++ [.wInsert]
      ++ rest.map .wLet)
    (noCtrl_append.mpr ⟨noCtrl_append.mpr ⟨noCtrl_encodeAlg A₁,
      noCtrl_cons.mpr ⟨noCtrl_encodeTag r.isFinal, noCtrl_nil⟩⟩,
      noCtrl_map (fun _ _ => by simp) _⟩)
    hr.2 (by
      repeat rw [noCtrl_append]
      exact ⟨⟨⟨⟨⟨noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩, noCtrl_encodeAlg A₂⟩,
        noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩, noCtrl_map (fun _ _ => by simp) _⟩,
        noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩, noCtrl_map (fun _ _ => by simp) _⟩)
  -- 9. checkTag sweeps left across r.lhs.map .pLet to tag -> goResetOrd / goHalt
  have h9 := univ_convLeft_tag (alph := alph) (c := .checkTag) (by simp [allUnivCtrls])
    (f := .pLet) (g := .pLet) (fun _ _ h => by cases h; rfl) (fun _ _ => by simp)
    (fun _ _ => by simp) (fun _ => by simp) (fun _ => by simp)
    (cOrd := .goResetOrd) (cFin := .goHalt) rfl r.isFinal (encodeAlg A₁) r.lhs []
    ([.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂ ++ [.sep]
      ++ (u ++ r.rhs).map .wDone ++ [.wInsert] ++ rest.map .wLet)
    (noCtrl_encodeAlg A₁) hr.1 (fun c => by simp [noCtrl_encodeAlg A₂ c])
  -- Combine Steps 1..9
  have h1_9 : ∃ k, 0 < k ∧ StepMulti (universalAlg alph)
      (encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pMatched ++ [.ctrl .pCur, .arrow]
        ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
        ++ [.sep] ++ u.map .wDone ++ r.lhs.map .wMatched ++ [.wCur] ++ rest.map .wLet)
      k
      (encodeAlg A₁ ++ [encodeTag r.isFinal,
          .ctrl (if r.isFinal then .goHalt else .goResetOrd)]
        ++ r.lhs.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
        ++ [.sep] ++ (u ++ r.rhs).map .wDone ++ [.wInsert] ++ rest.map .wLet) := by
    simp only [ite_self] at h2
    have h12 := (StepMulti.single h1).trans_eq (by simp [List.append_assoc]) h2
    have h123 := h12.trans_eq (by simp [midDel, List.append_assoc]) h3
    have h1234 := h123.trans_eq (by simp [midDel, uDel, List.append_assoc]) h4
    have h12345 := h1234.trans_eq (by simp [uDel, midGoQ, List.append_assoc]) h5
    have h123456 := h12345.trans_eq (by simp [midGoQ, List.append_assoc]) h6
    have h1234567 := h123456.trans (StepMulti.single h7)
    have h12345678 := h1234567.trans_eq (by simp [List.append_assoc]) h8
    have h123456789 := h12345678.trans_eq (by simp [List.append_assoc]) h9
    refine ⟨_, ?_, by simpa [List.append_assoc] using h123456789⟩
    omega
  obtain ⟨k19, hk19, hm19⟩ := h1_9
  have huq : WordOver alph (u ++ r.rhs) := wordOver_append.mpr ⟨hu, hr.2⟩
  let midEnd := r.lhs.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd]
    ++ encodeAlg A₂ ++ [.sep] ++ (u ++ r.rhs).map .wDone
  have hmidEnd_rp : WordOver (univRightPass alph) midEnd := by
    intro x hx
    simp only [midEnd, List.mem_append, List.mem_singleton, List.mem_map] at hx
    rcases hx with ((((((⟨y, hy, rfl⟩ | rfl) | ⟨y, hy, rfl⟩) | rfl) | hA2) | rfl) | ⟨y, hy, rfl⟩)
    · exact progSyms_sub_rightPass alph _ (by simp [univProgSyms, hr.1 y hy])
    · exact progSyms_sub_rightPass alph _ (by simp [univProgSyms])
    · exact progSyms_sub_rightPass alph _ (by simp [univProgSyms, hr.2 y hy])
    · exact progSyms_sub_rightPass alph _ (by simp [univProgSyms])
    · exact progSyms_sub_rightPass alph _ (wordOver_encodeAlg_progSyms hA₂ x hA2)
    · simp [univRightPass]
    · simp [univRightPass, huq y (List.mem_append.mpr hy)]
  have hAfull : AlgOver alph (A₁ ++ r :: A₂) := by
    intro r' hr'
    simp only [List.mem_append, List.mem_cons] at hr'
    rcases hr' with h1 | rfl | h2
    · exact hA₁ r' h1
    · exact hr
    · exact hA₂ r' h2
  have henc_full : encodeAlg A₁ ++ [encodeTag r.isFinal] ++ r.lhs.map .pLet ++ [.arrow]
      ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂ = encodeAlg (A₁ ++ r :: A₂) := by
    simp [encodeAlg, encodeRule, List.flatMap_append, List.append_assoc]
  cases hfin : r.isFinal with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hm19 ⊢
    have h10 := univ_zipRight (alph := alph) (c := .goResetOrd) (by simp [allUnivCtrls])
      (noCtrl_univRightPass alph) (target := .wInsert) (by simp [univRightPass, univProgSyms])
      (fun _ => by simp) (repl := [.ctrl .wClean]) rfl
      (encodeAlg A₁ ++ [encodeTag false]) midEnd (rest.map .wLet)
      (noCtrl_append.mpr ⟨noCtrl_encodeAlg A₁,
        noCtrl_cons.mpr ⟨noCtrl_encodeTag false, noCtrl_nil⟩⟩)
      hmidEnd_rp (noCtrl_map (fun _ _ => by simp) rest)
    have h11 := univ_convLeft_target (alph := alph) (c := .wClean) (by simp [allUnivCtrls])
      (f := .wDone) (g := .wLet) (fun _ _ h => by cases h; rfl) (fun _ _ => by simp)
      (fun _ _ => by simp) (target := .sep) (fun _ => by simp) (fun _ => by simp)
      (repl := [.ctrl .progRewind, .sep, .wCur]) rfl
      (encodeAlg (A₁ ++ r :: A₂)) (u ++ r.rhs) rest []
      (noCtrl_encodeAlg _) huq noCtrl_nil
    have h12 := univ_progRewind_loop alph (encodeAlg (A₁ ++ r :: A₂))
      ([.sep, .wCur] ++ (u ++ r.rhs ++ rest).map .wLet) []
      (wordOver_encodeAlg_progSyms hAfull)
      (noCtrl_append.mpr ⟨noCtrl_cons.mpr ⟨fun _ => by simp,
        noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩, noCtrl_map (fun _ _ => by simp) _⟩)
      noCtrl_nil
    have hm10 := hm19.trans_eq (by simp [midEnd, hfin, List.append_assoc]) h10
    have hm11 := hm10.trans_eq (by simp [midEnd, ← henc_full, hfin, List.append_assoc]) h11
    have hm12 := hm11.trans_eq (by simp [List.append_assoc]) h12
    refine ⟨_, ?_, by simpa [hfin, List.append_assoc] using hm12⟩
    omega
  | true =>
    simp only [↓reduceIte] at hm19 ⊢
    have h10 := univ_zipRight (alph := alph) (c := .goHalt) (by simp [allUnivCtrls])
      (noCtrl_univRightPass alph) (target := .wInsert) (by simp [univRightPass, univProgSyms])
      (fun _ => by simp) (repl := [.ctrl .wCleanHalt]) rfl
      (encodeAlg A₁ ++ [encodeTag true]) midEnd (rest.map .wLet)
      (noCtrl_append.mpr ⟨noCtrl_encodeAlg A₁,
        noCtrl_cons.mpr ⟨noCtrl_encodeTag true, noCtrl_nil⟩⟩)
      hmidEnd_rp (noCtrl_map (fun _ _ => by simp) rest)
    have h11 := univ_convLeft_target (alph := alph) (c := .wCleanHalt) (by simp [allUnivCtrls])
      (f := .wDone) (g := .wLet) (fun _ _ h => by cases h; rfl) (fun _ _ => by simp)
      (fun _ _ => by simp) (target := .sep) (fun _ => by simp) (fun _ => by simp)
      (repl := [.ctrl .haltErase]) rfl
      (encodeAlg (A₁ ++ r :: A₂)) (u ++ r.rhs) rest []
      (noCtrl_encodeAlg _) huq noCtrl_nil
    have h12 := univ_haltErase_loop alph (encodeAlg (A₁ ++ r :: A₂))
      ((u ++ r.rhs ++ rest).map .wLet) (wordOver_encodeAlg_progSyms hAfull)
      (noCtrl_map (fun _ _ => by simp) _)
    have h13 : EvaluatesTo (universalAlg alph)
        ([.ctrl .outConv] ++ (u ++ r.rhs ++ rest).map .wLet)
        ((u ++ r.rhs ++ rest).length + 1)
        ((u ++ r.rhs ++ rest).map .letter) := by
      simpa using univ_outConv_loop alph [] (u ++ r.rhs ++ rest)
        (wordOver_append.mpr ⟨huq, hrest⟩)
    have hm10 := hm19.trans_eq (by simp [midEnd, hfin, List.append_assoc]) h10
    have hm11 := hm10.trans_eq (by simp [midEnd, ← henc_full, hfin, List.append_assoc]) h11
    have hm12 := hm11.trans_eq (by simp [List.append_assoc]) h12
    refine ⟨_, ?_, evaluatesTo_of_stepMulti (by simpa [hfin, List.append_assoc] using hm12) h13⟩
    omega

private lemma univ_replaceFirst {α : Type*} [DecidableEq α] (alph : List α)
    {A₁ A₂ : NormalAlgorithm α} {r : Rule α}
    (hA₁ : AlgOver alph A₁) (hA₂ : AlgOver alph A₂)
    (hr : WordOver alph r.lhs ∧ WordOver alph r.rhs) :
    ∀ (u v : List α), WordOver alph u → WordOver alph v →
      match replaceFirst r.lhs r.rhs v with
      | some v' =>
        if r.isFinal then
          ∃ k, 0 < k ∧ EvaluatesTo (universalAlg alph)
            (encodeAlg A₁ ++ [encodeTag r.isFinal, .ctrl .pCur] ++ r.lhs.map .pLet
              ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
              ++ [.sep] ++ u.map .wDone ++ [.wCur] ++ v.map .wLet)
            k ((u ++ v').map .letter)
        else
          ∃ k, 0 < k ∧ StepMulti (universalAlg alph)
            (encodeAlg A₁ ++ [encodeTag r.isFinal, .ctrl .pCur] ++ r.lhs.map .pLet
              ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
              ++ [.sep] ++ u.map .wDone ++ [.wCur] ++ v.map .wLet)
            k ([.ctrl .ruleStart] ++ encodeAlg (A₁ ++ r :: A₂)
              ++ [.sep, .wCur] ++ (u ++ v').map .wLet)
      | none =>
        ∃ k, 0 < k ∧ StepMulti (universalAlg alph)
          (encodeAlg A₁ ++ [encodeTag r.isFinal, .ctrl .pCur] ++ r.lhs.map .pLet
            ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂
            ++ [.sep] ++ u.map .wDone ++ [.wCur] ++ v.map .wLet)
          k (encodeAlg (A₁ ++ [r]) ++ [.ctrl .ruleStart] ++ encodeAlg A₂
            ++ [.sep, .wCur] ++ (u ++ v).map .wLet) := by
  intro u v
  induction v generalizing u with
  | nil =>
    intro hu _
    have hsp := univ_stripPrefix alph hA₁ hA₂ hr hu [] r.lhs [] rfl (wordOver_nil alph)
    unfold replaceFirst
    cases h : stripPrefix? r.lhs [] with
    | some rest =>
      rw [h] at hsp
      obtain ⟨k1, hm1⟩ := hsp
      have hrest : WordOver alph rest := by
        have hsp_eq := stripPrefix?_eq_some_iff.mp h
        have hnil : rest = [] := by
          cases hl : r.lhs with
          | nil => simpa [hl] using hsp_eq.symm
          | cons _ _ => simp [hl] at hsp_eq
        subst hnil; exact wordOver_nil alph
      have hmatch := univ_onMatch alph hA₁ hA₂ hr hu hrest
      cases hfin : r.isFinal with
      | false =>
        simp only [hfin, Bool.false_eq_true, ↓reduceIte] at hmatch ⊢
        obtain ⟨k2, hk2, hm2⟩ := hmatch
        exact ⟨k1 + k2, by omega,
          StepMulti.trans (by simpa [hfin, List.append_assoc] using hm1)
            (by simpa [hfin, List.append_assoc] using hm2)⟩
      | true =>
        simp only [hfin, ↓reduceIte] at hmatch ⊢
        obtain ⟨k2, hk2, he2⟩ := hmatch
        exact ⟨k1 + k2, by omega, evaluatesTo_of_stepMulti
          (by simpa [hfin, List.append_assoc] using hm1)
          (by simpa [hfin, List.append_assoc] using he2)⟩
    | none =>
      rw [h] at hsp
      simpa [List.append_nil, List.append_assoc] using hsp
  | cons b v' ih =>
    intro hu hv
    have hb : b ∈ alph := hv b (List.mem_cons_self ..)
    have hv' : WordOver alph v' := fun x hx => hv x (List.mem_cons_of_mem b hx)
    have hub : WordOver alph (u ++ [b]) := wordOver_append.mpr ⟨hu, fun x hx => by
      simp at hx; subst hx; exact hb⟩
    have hsp := univ_stripPrefix alph hA₁ hA₂ hr hu [] r.lhs (b :: v') rfl hv
    unfold replaceFirst
    cases h : stripPrefix? r.lhs (b :: v') with
    | some rest =>
      rw [h] at hsp
      obtain ⟨k1, hm1⟩ := hsp
      have hrest : WordOver alph rest := by
        have hbv := stripPrefix?_eq_some_iff.mp h
        exact (wordOver_append.mp (hbv ▸ hv)).2
      have hmatch := univ_onMatch alph hA₁ hA₂ hr hu hrest
      cases hfin : r.isFinal with
      | false =>
        simp only [hfin, Bool.false_eq_true, ↓reduceIte] at hmatch ⊢
        obtain ⟨k2, hk2, hm2⟩ := hmatch
        exact ⟨k1 + k2, by omega,
          StepMulti.trans (by simpa [hfin, List.append_assoc] using hm1)
            (by simpa [hfin, List.append_assoc] using hm2)⟩
      | true =>
        simp only [hfin, ↓reduceIte] at hmatch ⊢
        obtain ⟨k2, hk2, he2⟩ := hmatch
        exact ⟨k1 + k2, by omega, evaluatesTo_of_stepMulti
          (by simpa [hfin, List.append_assoc] using hm1)
          (by simpa [hfin, List.append_assoc] using he2)⟩
    | none =>
      rw [h] at hsp
      simp only [List.nil_append] at hsp
      obtain ⟨k1, hk1, hm1⟩ := hsp
      have hih := ih (u ++ [b]) hub hv'
      cases hrf : replaceFirst r.lhs r.rhs v' with
      | none =>
        rw [hrf] at hih
        obtain ⟨k2, hk2, hm2⟩ := hih
        exact ⟨k1 + k2, by omega,
          StepMulti.trans (by simpa [List.append_assoc] using hm1)
            (by simpa [List.append_assoc] using hm2)⟩
      | some v₀' =>
        rw [hrf] at hih
        simp only [Option.map_some]
        cases hfin : r.isFinal with
        | false =>
          simp only [hfin, Bool.false_eq_true, ↓reduceIte] at hih ⊢
          obtain ⟨k2, hk2, hm2⟩ := hih
          exact ⟨k1 + k2, by omega,
            StepMulti.trans (by simpa [hfin, List.append_assoc] using hm1)
              (by simpa [hfin, List.append_assoc] using hm2)⟩
        | true =>
          simp only [hfin, ↓reduceIte] at hih ⊢
          obtain ⟨k2, hk2, he2⟩ := hih
          exact ⟨k1 + k2, by omega, evaluatesTo_of_stepMulti
            (by simpa [hfin, List.append_assoc] using hm1)
            (by simpa [hfin, List.append_assoc] using he2)⟩

private lemma univ_stepApply {α : Type*} [DecidableEq α] (alph : List α)
    {w : List α} (hw : WordOver alph w) :
    ∀ (A₁ A₂ : NormalAlgorithm α), AlgOver alph A₁ → AlgOver alph A₂ →
      match stepApply? A₂ w with
      | none =>
        ∃ k, 0 < k ∧ EvaluatesTo (universalAlg alph)
          (encodeAlg A₁ ++ [.ctrl .ruleStart] ++ encodeAlg A₂ ++ [.sep, .wCur] ++ w.map .wLet)
          k (w.map .letter)
      | some (.cont w') =>
        ∃ k, 0 < k ∧ StepMulti (universalAlg alph)
          (encodeAlg A₁ ++ [.ctrl .ruleStart] ++ encodeAlg A₂ ++ [.sep, .wCur] ++ w.map .wLet)
          k ([.ctrl .ruleStart] ++ encodeAlg (A₁ ++ A₂) ++ [.sep, .wCur] ++ w'.map .wLet)
      | some (.stop out) =>
        ∃ k, 0 < k ∧ EvaluatesTo (universalAlg alph)
          (encodeAlg A₁ ++ [.ctrl .ruleStart] ++ encodeAlg A₂ ++ [.sep, .wCur] ++ w.map .wLet)
          k (out.map .letter) := by
  intro A₁ A₂
  induction A₂ generalizing A₁ with
  | nil =>
    intro hA₁ _
    simp only [stepApply?]
    have hstep : step (universalAlg alph)
        (encodeAlg A₁ ++ [.ctrl .ruleStart] ++ encodeAlg [] ++ [.sep, .wCur] ++ w.map .wLet) =
        .cont (encodeAlg A₁ ++ [.ctrl .haltErase] ++ w.map .wLet) := by
      have hsuf_nc : NoCtrl ([.sep, .wCur] ++ w.map .wLet) :=
        noCtrl_append.mpr ⟨noCtrl_cons.mpr ⟨fun _ => by simp,
          noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩, noCtrl_map (fun _ _ => by simp) w⟩
      have h1 := step_universalAlg_ctrl (alph := alph) (c := .ruleStart) (by simp [allUnivCtrls])
        (noCtrl_encodeAlg A₁) hsuf_nc
        (res := .cont (encodeAlg A₁ ++ [.ctrl .haltErase] ++ w.map .wLet)) (by
          simp only [univCtrlBlock, stepApply?, applyRuleFirst, Rule.ordinary]
          have hs_eq : encodeAlg A₁ ++ [.ctrl .ruleStart] ++ ([.sep, .wCur] ++ w.map .wLet) =
              encodeAlg A₁ ++ [.ctrl .ruleStart, .sep] ++ ([.wCur] ++ w.map .wLet) := by
            simp [List.append_assoc]
          have hs_eq3 : encodeAlg A₁ ++ [.ctrl .ruleStart] ++ ([.sep, .wCur] ++ w.map .wLet) =
              encodeAlg A₁ ++ [.ctrl .ruleStart, .sep, .wCur] ++ w.map .wLet := by
            simp [List.append_assoc]
          have h1 : replaceFirst [.ctrl .ruleStart, .ordTag] [.ordTag, .ctrl .pCur]
              (encodeAlg A₁ ++ [.ctrl .ruleStart] ++ ([.sep, .wCur] ++ w.map .wLet)) = none := by
            rw [hs_eq]
            exact replaceFirst_pair_left_ne (by simp) (by simp)
              (noCtrl_encodeAlg A₁ .ruleStart) (by simp)
          have h2 : replaceFirst [.ctrl .ruleStart, .finTag] [.finTag, .ctrl .pCur]
              (encodeAlg A₁ ++ [.ctrl .ruleStart] ++ ([.sep, .wCur] ++ w.map .wLet)) = none := by
            rw [hs_eq]
            exact replaceFirst_pair_left_ne (by simp) (by simp)
              (noCtrl_encodeAlg A₁ .ruleStart) (by simp)
          rw [h1, h2, hs_eq3, replaceFirst_triple_unique (by simp) (by simp)
            (noCtrl_encodeAlg A₁ .ruleStart) (noCtrl_map (f := .wLet) (fun _ _ => by simp) w .ruleStart)]
          rfl)
      simpa [encodeAlg, List.append_assoc] using h1
    have her := univ_haltErase_loop alph (encodeAlg A₁) (w.map .wLet)
      (wordOver_encodeAlg_progSyms hA₁) (noCtrl_map (f := .wLet) (fun _ _ => by simp) w)
    have hout : EvaluatesTo (universalAlg alph) ([.ctrl .outConv] ++ w.map .wLet)
        (w.length + 1) (w.map .letter) := by
      simpa using univ_outConv_loop alph [] w hw
    exact ⟨_, by omega, evaluatesTo_of_stepMulti ((StepMulti.single hstep).trans her) hout⟩
  | cons r A₂' ih =>
    intro hA₁ hA₂
    have hr := hA₂ r (List.mem_cons_self ..)
    have hA₂' : AlgOver alph A₂' := fun r' hr' => hA₂ r' (List.mem_cons_of_mem r hr')
    have hA₁r : AlgOver alph (A₁ ++ [r]) := fun r' hr' => by
      rcases List.mem_append.mp hr' with h1 | h2
      · exact hA₁ r' h1
      · simp at h2; subst h2; exact hr
    -- Step: ruleStart enters rule r -> [encodeTag r.isFinal, ctrl pCur]
    have hstep_enter : step (universalAlg alph)
        (encodeAlg A₁ ++ [.ctrl .ruleStart] ++ encodeAlg (r :: A₂') ++ [.sep, .wCur] ++ w.map .wLet) =
        .cont (encodeAlg A₁ ++ [encodeTag r.isFinal, .ctrl .pCur] ++ r.lhs.map .pLet
          ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂'
          ++ [.sep] ++ ([] : List α).map .wDone ++ [.wCur] ++ w.map .wLet) := by
      have hsuf_nc : NoCtrl (encodeAlg (r :: A₂') ++ [.sep, .wCur] ++ w.map .wLet) :=
        noCtrl_append.mpr ⟨noCtrl_append.mpr ⟨noCtrl_encodeAlg _,
          noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_cons.mpr ⟨fun _ => by simp, noCtrl_nil⟩⟩⟩,
          noCtrl_map (fun _ _ => by simp) w⟩
      have h1 := step_universalAlg_ctrl (alph := alph) (c := .ruleStart) (by simp [allUnivCtrls])
        (noCtrl_encodeAlg A₁) hsuf_nc
        (res := .cont (encodeAlg A₁ ++ [encodeTag r.isFinal, .ctrl .pCur] ++ r.lhs.map .pLet
          ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂'
          ++ [.sep, .wCur] ++ w.map .wLet)) (by
          have hs_eq : encodeAlg A₁ ++ [.ctrl .ruleStart]
              ++ (encodeAlg (r :: A₂') ++ [.sep, .wCur] ++ w.map .wLet) =
              encodeAlg A₁ ++ [.ctrl .ruleStart, encodeTag r.isFinal]
              ++ (r.lhs.map .pLet ++ [.arrow] ++ r.rhs.map .qLet ++ [.ruleEnd] ++ encodeAlg A₂'
                ++ [.sep, .wCur] ++ w.map .wLet) := by
            simp [encodeAlg, encodeRule, List.append_assoc]
          have hsuf'_nc : UnivAlpha.ctrl .ruleStart ∉ r.lhs.map .pLet ++ [.arrow] ++ r.rhs.map .qLet
              ++ [.ruleEnd] ++ encodeAlg A₂' ++ [.sep, .wCur] ++ w.map .wLet := by
            simp [noCtrl_encodeAlg A₂' .ruleStart]
          cases hfin : r.isFinal with
          | false =>
            simp only [univCtrlBlock, stepApply?, applyRuleFirst, Rule.ordinary, encodeTag,
              hfin, Bool.false_eq_true, ↓reduceIte] at hs_eq ⊢
            rw [hs_eq, replaceFirst_pair_left_eq (by simp) (noCtrl_encodeAlg A₁ .ruleStart) hsuf'_nc]
            simp [List.append_assoc]
          | true =>
            simp only [univCtrlBlock, stepApply?, applyRuleFirst, Rule.ordinary, encodeTag,
              hfin, ↓reduceIte] at hs_eq ⊢
            rw [hs_eq, replaceFirst_pair_left_ne (by simp) (by simp)
              (noCtrl_encodeAlg A₁ .ruleStart) hsuf'_nc,
              replaceFirst_pair_left_eq (by simp) (noCtrl_encodeAlg A₁ .ruleStart) hsuf'_nc]
            simp [List.append_assoc])
      simpa [List.append_assoc] using h1
    have hrf := univ_replaceFirst alph hA₁ hA₂' hr [] w (wordOver_nil alph) hw
    simp only [stepApply?, applyRuleFirst]
    cases h : replaceFirst r.lhs r.rhs w with
    | none =>
      rw [h] at hrf
      obtain ⟨k1, _, hm1⟩ := hrf
      have hih := ih (A₁ ++ [r]) hA₁r hA₂'
      have hjoin : (A₁ ++ [r]) ++ A₂' = A₁ ++ r :: A₂' := by simp [List.append_assoc]
      cases h2 : stepApply? A₂' w with
      | none =>
        rw [h2] at hih; obtain ⟨k2, _, he2⟩ := hih
        exact ⟨_, by omega, evaluatesTo_of_stepMulti
          ((StepMulti.single hstep_enter).trans (by simpa [List.append_assoc] using hm1)) he2⟩
      | some res =>
        rw [h2] at hih
        cases res with
        | cont w' =>
          obtain ⟨k2, _, hm2⟩ := hih
          rw [hjoin] at hm2
          exact ⟨_, by omega, ((StepMulti.single hstep_enter).trans
            (by simpa [List.append_assoc] using hm1)).trans hm2⟩
        | stop out =>
          obtain ⟨k2, _, he2⟩ := hih
          exact ⟨_, by omega, evaluatesTo_of_stepMulti
            ((StepMulti.single hstep_enter).trans (by simpa [List.append_assoc] using hm1)) he2⟩
    | some w' =>
      rw [h] at hrf
      cases hfin : r.isFinal with
      | false =>
        simp only [hfin, Bool.false_eq_true, ↓reduceIte] at hrf ⊢
        obtain ⟨k1, _, hm1⟩ := hrf
        exact ⟨_, by omega, (StepMulti.single hstep_enter).trans
          (by simpa [hfin, List.append_assoc] using hm1)⟩
      | true =>
        simp only [hfin, ↓reduceIte] at hrf ⊢
        obtain ⟨k1, _, he1⟩ := hrf
        exact ⟨_, by omega, evaluatesTo_of_stepMulti (StepMulti.single hstep_enter)
          (by simpa [hfin, List.append_assoc] using he1)⟩

private lemma univ_sim_step {α : Type*} [DecidableEq α] (alph : List α)
    {A : NormalAlgorithm α} (hA : AlgOver alph A) {w : List α} (hw : WordOver alph w) :
    match step A w with
    | .cont w' =>
      ∃ k, 0 < k ∧ StepMulti (universalAlg alph)
        ([.ctrl .ruleStart] ++ encodeAlg A ++ [.sep, .wCur] ++ w.map .wLet)
        k ([.ctrl .ruleStart] ++ encodeAlg A ++ [.sep, .wCur] ++ w'.map .wLet)
    | .stop out =>
      ∃ k, 0 < k ∧ EvaluatesTo (universalAlg alph)
        ([.ctrl .ruleStart] ++ encodeAlg A ++ [.sep, .wCur] ++ w.map .wLet)
        k (out.map .letter) := by
  have h := univ_stepApply alph hw [] A (fun _ hr => nomatch hr) hA
  unfold step
  cases hs : stepApply? A w with
  | none =>
    rw [hs] at h; simpa [encodeAlg] using h
  | some res =>
    rw [hs] at h
    cases res <;> simpa [encodeAlg] using h

private lemma univ_forward {α : Type*} [DecidableEq α] (alph : List α)
    {A : NormalAlgorithm α} (hA : AlgOver alph A)
    {w out : List α} {n : ℕ} (hw : WordOver alph w) (he : EvaluatesTo A w n out) :
    Computes (universalAlg alph)
      ([.ctrl .ruleStart] ++ encodeAlg A ++ [.sep, .wCur] ++ w.map .wLet)
      (out.map .letter) := by
  induction he with
  | stop hstop =>
    have h := univ_sim_step alph hA hw
    rw [hstop] at h
    obtain ⟨k, _, hk⟩ := h
    exact ⟨k, hk⟩
  | cont hcont _ ih =>
    have h := univ_sim_step alph hA hw
    rw [hcont] at h
    obtain ⟨k, _, hm⟩ := h
    exact (computes_iff_of_stepMulti hm).mpr (ih (wordOver_of_step_cont hA hw hcont))

private lemma univ_backward {α : Type*} [DecidableEq α] (alph : List α)
    {A : NormalAlgorithm α} (hA : AlgOver alph A) (m : ℕ) :
    ∀ {w : List α} {res : List (UnivAlpha α)}, WordOver alph w →
      EvaluatesTo (universalAlg alph)
        ([.ctrl .ruleStart] ++ encodeAlg A ++ [.sep, .wCur] ++ w.map .wLet) m res →
      ∃ out, res = out.map .letter ∧ Computes A w out := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro w res hw he
    have h := univ_sim_step alph hA hw
    cases hs : step A w with
    | stop out =>
      rw [hs] at h
      obtain ⟨k, _, hk⟩ := h
      exact ⟨out, (evaluatesTo_deterministic he hk).2, ⟨1, .stop hs⟩⟩
    | cont w' =>
      rw [hs] at h
      obtain ⟨k, hkpos, hm⟩ := h
      obtain ⟨hkm, he'⟩ := evaluatesTo_of_stepMulti_inv hm he
      have hmpos := evaluatesTo_pos he
      obtain ⟨out, hres, ⟨n, hn⟩⟩ :=
        ih (m - k) (by omega) (wordOver_of_step_cont hA hw hs) he'
      exact ⟨out, hres, ⟨n + 1, .cont hs hn⟩⟩

/-- **Markov's Universal Normal Algorithm Theorem (full output characterization):**
for every normal algorithm `A` over `alph` and every word `w` over `alph`, the single fixed
normal algorithm `universalAlg alph` halts on `encodeInput A w` with output `res` if and only if
`res = out.map UnivAlpha.letter` for a word `out` computed by `A` on `w`. -/
theorem universalAlg_iff_any {α : Type*} [DecidableEq α] (alph : List α)
    (A : NormalAlgorithm α) (hA : AlgOver alph A)
    {w : List α} (hw : WordOver alph w) (res : List (UnivAlpha α)) :
    Computes (universalAlg alph) (encodeInput A w) res ↔
      ∃ out, res = out.map UnivAlpha.letter ∧ Computes A w out := by
  constructor
  · intro hc
    obtain ⟨k0, _, hm0⟩ := univ_init alph hA hw
    obtain ⟨m, he⟩ := (computes_iff_of_stepMulti hm0).mp hc
    exact univ_backward alph hA m hw he
  · rintro ⟨out, rfl, ⟨n, he⟩⟩
    obtain ⟨k0, _, hm0⟩ := univ_init alph hA hw
    exact (computes_iff_of_stepMulti hm0).mpr (univ_forward alph hA hw he)

/-- **Markov's Universal Normal Algorithm Theorem (Markov 1954, Ch. IV, Theorem 1):**
the single fixed normal algorithm `universalAlg alph` (depending only on `alph`, not on `A`)
simulates every normal algorithm `A` over `alph` on every input word `w` over `alph`:
`Computes (universalAlg alph) (encodeInput A w) (out.map UnivAlpha.letter) ↔ Computes A w out`. -/
theorem universalAlg_iff {α : Type*} [DecidableEq α] (alph : List α)
    (A : NormalAlgorithm α) (hA : AlgOver alph A)
    {w : List α} (hw : WordOver alph w) (out : List α) :
    Computes (universalAlg alph) (encodeInput A w) (out.map UnivAlpha.letter) ↔
      Computes A w out := by
  rw [universalAlg_iff_any alph A hA hw]
  constructor
  · rintro ⟨out', hout, hc⟩
    have heq : out = out' :=
      List.map_injective_iff.mpr (fun _ _ h => UnivAlpha.letter.inj h) hout
    exact heq ▸ hc
  · intro hc
    exact ⟨out, rfl, hc⟩

/-- Corollary of Markov's Universal Normal Algorithm Theorem when `alph` enumerates the entire
base alphabet `α`. -/
theorem universalAlg_iff_of_complete {α : Type*} [DecidableEq α]
    (alph : List α) (halph : ∀ a : α, a ∈ alph)
    (A : NormalAlgorithm α) (w out : List α) :
    Computes (universalAlg alph) (encodeInput A w) (out.map UnivAlpha.letter) ↔
      Computes A w out :=
  universalAlg_iff alph A
    (fun _ _ => ⟨fun a _ => halph a, fun a _ => halph a⟩)
    (fun a _ => halph a) out

end SovietLean.Markov1951
