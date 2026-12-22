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

**Not formalized.** Markov's later sections on branching/conditional combination, universal
normal algorithms, and his 1954 monograph (*Trudy MIAN* 42) equivalence with partial recursive
functions and Turing machines.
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

end SovietLean.Markov1951
