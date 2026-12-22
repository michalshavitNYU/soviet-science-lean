module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Kolmogorov (1965), *Three approaches to the quantitative definition of information*

Entry: `entries/logic/1965-kolmogorov-information-approaches/`.

Original: А. Н. Колмогоров, «Три подхода к определению понятия „количество информации“»,
*Проблемы передачи информации* 1 (1965), № 1, 3–11.

**The paper.** A. N. Kolmogorov systematically compares three quantitative definitions of the
amount of information in a discrete object:

* **§ 1 (The combinatorial approach — Hartley entropy).** If an element `x` is known to belong to
  a finite set `S`, the amount of information required to specify `x` is `H(S) = log₂ |S|`. It is
  nonnegative on nonempty sets, monotone under inclusion, additive on Cartesian products, and
  equals `n` on the set of all `n`-bit binary strings.
* **§ 2 (The probabilistic approach — Shannon entropy).** Given a probability distribution `p` on
  a finite set `S`, the Shannon entropy `H(p) = -∑_{x ∈ S} p(x) log₂ p(x)` satisfies
  `0 ≤ H(p) ≤ log₂ |S|`, with equality on the uniform distribution `p(x) = 1 / |S|`.
* **§ 3 (The algorithmic approach — Kolmogorov complexity).** To define the information content
  of an *individual* finite object `x` (given side information `y`) without appealing to a
  probability distribution, Kolmogorov considers partial description methods
  `A : {0, 1}^* × Y ⇀ X` and defines the conditional description complexity
  `K_A(x | y) = min { |p| : A(p, y) = x }` (with `∞` if no such program `p` exists).
  - **Theorem 1 (Optimality / Invariance Theorem).** Over any countable class `𝒞` of description
    methods (in particular, all partial recursive functions), prefix-coding the index of a method
    yields a universal method `U` that is asymptotically optimal: for every `B ∈ 𝒞` there is a
    constant `c` with `K_U(x | y) ≤ K_B(x | y) + c` for all `x, y`. Any two optimal methods in
    `𝒞` agree up to an additive constant independent of `x` and `y`.
  - **Incompressibility (pigeonhole counting).** For every description method `A`, every condition
    `y`, every finite set `S`, and every `m : ℕ`, fewer than `2^m` elements `x ∈ S` satisfy
    `K_A(x | y) < m`. Consequently, for every `n` and `c ≤ n`, at least `2^n - 2^(n-c) + 1` of
    the `2^n` binary strings of length `n` satisfy `K_A(x | y) ≥ n - c`, and in particular there
    always exists an incompressible `n`-bit string with `K_A(x | y) ≥ n`.
  - **Structural bounds & comparison with § 1.** Upper bound by string length
    (`K_U(x | y) ≤ |x| + c`), data-processing inequality (`K_U(f(x) | y) ≤ K_U(x | y) + c`),
    conditioning cannot increase complexity (`K_U(x | y) ≤ K_{U₀}(x) + c`), subadditivity and
    logarithmic chain-rule upper bounds via self-delimiting codes (`pairEncode`,
    `lenPrefixEncode`), and tight agreement between algorithmic worst-case complexity over a
    finite set `S` and its combinatorial Hartley entropy `log₂ |S|`.

**Formal version.** All results in this file are completely proved with zero `sorry` and only
standard Lean axioms.
-/

@[expose] public section

namespace SovietLean.Kolmogorov1965

open Finset

/-! ### 1. Combinatorial (Hartley) and Probabilistic (Shannon) Entropy (§§ 1–2) -/

/-- Combinatorial (Hartley) entropy of a finite set `S`, measured in bits: `log₂ |S|`. -/
noncomputable def hartleyEntropy {α : Type*} (S : Finset α) : ℝ :=
  Real.logb 2 (S.card : ℝ)

/-- A singleton carries zero combinatorial information: `H({a}) = 0`. -/
theorem hartleyEntropy_singleton {α : Type*} (a : α) :
    hartleyEntropy ({a} : Finset α) = 0 := by
  simp [hartleyEntropy]

/-- Combinatorial entropy is nonnegative on any nonempty finite set. -/
theorem hartleyEntropy_nonneg {α : Type*} {S : Finset α} (hS : S.Nonempty) :
    0 ≤ hartleyEntropy S := by
  unfold hartleyEntropy
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  exact_mod_cast hS.card_pos

/-- Combinatorial entropy is monotone under set inclusion for nonempty sets. -/
theorem hartleyEntropy_mono {α : Type*} {S T : Finset α} (hS : S.Nonempty) (hST : S ⊆ T) :
    hartleyEntropy S ≤ hartleyEntropy T := by
  unfold hartleyEntropy
  apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
  · exact_mod_cast hS.card_pos
  · exact_mod_cast Finset.card_le_card hST

/-- Additivity of combinatorial (Hartley) entropy on Cartesian products (§ 1). -/
theorem hartleyEntropy_product {α β : Type*} {S : Finset α} {T : Finset β}
    (hS : S.Nonempty) (hT : T.Nonempty) :
    hartleyEntropy (S ×ˢ T) = hartleyEntropy S + hartleyEntropy T := by
  unfold hartleyEntropy
  rw [Finset.card_product, Nat.cast_mul]
  exact Real.logb_mul (Nat.cast_ne_zero.mpr hS.card_pos.ne')
    (Nat.cast_ne_zero.mpr hT.card_pos.ne')

/-- The combinatorial entropy of the set of all `n`-bit strings equals `n`. -/
theorem hartleyEntropy_fin_bool (n : ℕ) :
    hartleyEntropy (Finset.univ : Finset (Fin n → Bool)) = (n : ℝ) := by
  unfold hartleyEntropy
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- Probabilistic (Shannon) entropy in bits of a distribution `p` on a finite set `S` (§ 2):
`H(p) = -∑_{x ∈ S} p(x) log₂ p(x)` (using the convention `0 * log₂ 0 = 0`). -/
noncomputable def shannonEntropy {α : Type*} (S : Finset α) (p : α → ℝ) : ℝ :=
  -∑ x ∈ S, p x * Real.logb 2 (p x)

/-- Shannon entropy is nonnegative for any probability distribution on `S`. -/
theorem shannonEntropy_nonneg {α : Type*} {S : Finset α} {p : α → ℝ}
    (hp0 : ∀ x ∈ S, 0 ≤ p x) (hsum : ∑ x ∈ S, p x = 1) :
    0 ≤ shannonEntropy S p := by
  unfold shannonEntropy
  rw [neg_nonneg]
  apply Finset.sum_nonpos
  intro x hx
  have hpx0 : 0 ≤ p x := hp0 x hx
  have hpx1 : p x ≤ 1 := by
    calc p x ≤ ∑ y ∈ S, p y := Finset.single_le_sum hp0 hx
      _ = 1 := hsum
  rcases hpx0.eq_or_lt with hzero | hpos
  · simp [← hzero]
  · exact mul_nonpos_of_nonneg_of_nonpos hpx0
      (Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hpx0 hpx1)

/-- For the uniform distribution on a nonempty finite set `S`, Shannon entropy (§ 2) coincides
with combinatorial Hartley entropy (§ 1). -/
theorem shannonEntropy_uniform {α : Type*} {S : Finset α} (hS : S.Nonempty) :
    shannonEntropy S (fun _ => (S.card : ℝ)⁻¹) = hartleyEntropy S := by
  unfold shannonEntropy hartleyEntropy
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [Finset.sum_const, nsmul_eq_mul, Real.logb_inv]
  field_simp [hcard]

/-- Gibbs' upper bound comparing §§ 1–2: Shannon entropy of any probability distribution on a
nonempty finite set `S` is bounded above by the combinatorial Hartley entropy `log₂ |S|`. -/
theorem shannonEntropy_le_hartleyEntropy {α : Type*} {S : Finset α} {p : α → ℝ}
    (hS : S.Nonempty) (hp0 : ∀ x ∈ S, 0 ≤ p x) (hsum : ∑ x ∈ S, p x = 1) :
    shannonEntropy S p ≤ hartleyEntropy S := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hterm : ∀ x ∈ S,
      -(p x * Real.log (p x)) - p x * Real.log (S.card : ℝ) ≤ (S.card : ℝ)⁻¹ - p x := by
    intro x hx
    rcases (hp0 x hx).eq_or_lt with hzero | hpos
    · rw [← hzero]
      simp only [zero_mul, sub_zero, neg_zero]
      exact inv_nonneg.mpr hcard_pos.le
    · have harg : 0 < (p x * (S.card : ℝ))⁻¹ := by positivity
      have hineq := Real.log_le_sub_one_of_pos harg
      have hmul := mul_le_mul_of_nonneg_left hineq hpos.le
      have hlhs : p x * Real.log (p x * (S.card : ℝ))⁻¹ =
          -(p x * Real.log (p x)) - p x * Real.log (S.card : ℝ) := by
        rw [Real.log_inv, Real.log_mul hpos.ne' hcard_pos.ne']
        ring
      have hrhs : p x * ((p x * (S.card : ℝ))⁻¹ - 1) = (S.card : ℝ)⁻¹ - p x := by
        field_simp [hpos.ne', hcard_pos.ne']
      linarith
  have hsum_ineq :
      ∑ x ∈ S, (-(p x * Real.log (p x)) - p x * Real.log (S.card : ℝ)) ≤
        ∑ x ∈ S, ((S.card : ℝ)⁻¹ - p x) :=
    Finset.sum_le_sum hterm
  have hrhs_zero : ∑ x ∈ S, ((S.card : ℝ)⁻¹ - p x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum]
    field_simp [hcard_pos.ne']
    ring
  have hlhs_simp :
      ∑ x ∈ S, (-(p x * Real.log (p x)) - p x * Real.log (S.card : ℝ)) =
        -(∑ x ∈ S, p x * Real.log (p x)) - Real.log (S.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hnat_log : -(∑ x ∈ S, p x * Real.log (p x)) ≤ Real.log (S.card : ℝ) := by
    linarith
  unfold shannonEntropy hartleyEntropy
  simp only [Real.logb]
  have hdiv : -(∑ x ∈ S, p x * (Real.log (p x) / Real.log 2)) =
      (-(∑ x ∈ S, p x * Real.log (p x))) / Real.log 2 := by
    have : ∀ x ∈ S,
        p x * (Real.log (p x) / Real.log 2) = (p x * Real.log (p x)) * (Real.log 2)⁻¹ :=
      fun x _ => by ring
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, div_eq_mul_inv, neg_mul]
  rw [hdiv]
  exact div_le_div_of_nonneg_right hnat_log hlog2.le

/-! ### 2. Algorithmic Description Complexity (Kolmogorov 1965, § 3) -/

/-- Binary strings `{0, 1}^*`, representing programs / descriptions. -/
abbrev BinStr := List Bool

/-- A (partial) conditional description method `A(p, y) ≃ x`: given binary program `p` and
side information `y : Y`, it either halts with `some x` or diverges (`none`). -/
abbrev Method (X Y : Type*) := BinStr → Y → Option X

/-- A (partial) unconditional description method `A(p) ≃ x`. -/
abbrev UncondMethod (X : Type*) := BinStr → Option X

/-- Lift an unconditional description method to a conditional method ignoring its condition. -/
def ignoreCond {X Y : Type*} (A : UncondMethod X) : Method X Y :=
  fun p _ => A p

/-- Kolmogorov conditional description complexity `K_A(x | y)` in `ℕ∞` (§ 3): minimum length of a
binary program `p` satisfying `A(p, y) = some x`, or `⊤` if no such program exists. -/
noncomputable def K {X Y : Type*} (A : Method X Y) (x : X) (y : Y) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ p : BinStr, A p y = some x ∧ (p.length : ℕ∞) = n }

/-- Unconditional Kolmogorov description complexity `K_A(x)` in `ℕ∞`. -/
noncomputable def Ku {X : Type*} (A : UncondMethod X) (x : X) : ℕ∞ :=
  K (fun p _ => A p) x ()

/-- Ignoring the condition preserves unconditional complexity identically. -/
theorem K_ignoreCond_eq {X Y : Type*} (A : UncondMethod X) (x : X) (y : Y) :
    K (ignoreCond A) x y = Ku A x :=
  rfl

/-- Any valid description `p` of `x` given `y` upper-bounds `K_A(x | y)` by `|p|`. -/
theorem K_le_length {X Y : Type*} (A : Method X Y) {x : X} {y : Y} {p : BinStr}
    (hp : A p y = some x) : K A x y ≤ (p.length : ℕ∞) :=
  sInf_le ⟨p, hp, rfl⟩

/-- Unconditional version of `K_le_length`. -/
theorem Ku_le_length {X : Type*} (A : UncondMethod X) {x : X} {p : BinStr}
    (hp : A p = some x) : Ku A x ≤ (p.length : ℕ∞) :=
  K_le_length (fun q _ => A q) hp

/-- `K_A(x | y) < ⊤` if and only if `x` admits at least one description given `y`. -/
theorem K_lt_top_iff {X Y : Type*} (A : Method X Y) (x : X) (y : Y) :
    K A x y < ⊤ ↔ ∃ p : BinStr, A p y = some x := by
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have hempty :
        { n : ℕ∞ | ∃ p : BinStr, A p y = some x ∧ (p.length : ℕ∞) = n } = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro p hp
      exact absurd hp (hno p)
    have htop : K A x y = ⊤ := by
      unfold K
      rw [hempty, sInf_empty]
    exact hlt.ne htop
  · rintro ⟨p, hp⟩
    exact lt_of_le_of_lt (K_le_length A hp) (ENat.natCast_lt_top p.length)

/-- `K_A(x | y) = ⊤` if and only if no program describes `x` given `y`. -/
theorem K_eq_top_iff {X Y : Type*} (A : Method X Y) (x : X) (y : Y) :
    K A x y = ⊤ ↔ ∀ p : BinStr, A p y ≠ some x := by
  rw [← not_iff_not]
  change K A x y ≠ ⊤ ↔ ¬ ∀ p : BinStr, A p y ≠ some x
  rw [← lt_top_iff_ne_top, K_lt_top_iff]
  push Not
  rfl

/-- Every finite-complexity object admits an achieving shortest program: if `K_A(x | y) < ⊤`,
there exists a binary string `p` with `A p y = some x` and `(|p| : ℕ∞) = K_A(x | y)`. -/
theorem exists_shortest_program {X Y : Type*} (A : Method X Y) {x : X} {y : Y}
    (h : K A x y < ⊤) :
    ∃ p : BinStr, A p y = some x ∧ (p.length : ℕ∞) = K A x y := by
  classical
  have hex : ∃ n : ℕ, ∃ p : BinStr, A p y = some x ∧ p.length = n := by
    obtain ⟨p, hp⟩ := (K_lt_top_iff A x y).mp h
    exact ⟨p.length, p, hp, rfl⟩
  let n₀ : ℕ := Nat.find hex
  obtain ⟨p₀, hp₀, hlen₀⟩ := Nat.find_spec hex
  refine ⟨p₀, hp₀, le_antisymm ?_ ?_⟩
  · rw [hlen₀]
    apply le_sInf
    rintro m ⟨p, hp, rfl⟩
    exact Nat.cast_le.mpr (Nat.find_min' hex ⟨p, hp, rfl⟩)
  · exact K_le_length A hp₀

/-- General simulation comparison lemma: if every program `p` for `A` can be translated into a
program `q` for `B` of length at most `|p| + c`, then `K_B(x | y) ≤ K_A(x | y) + c`. -/
lemma K_le_add_of_translate {X₁ X₂ Y₁ Y₂ : Type*}
    {A : Method X₁ Y₁} {B : Method X₂ Y₂}
    {x₁ : X₁} {y₁ : Y₁} {x₂ : X₂} {y₂ : Y₂} {c : ℕ}
    (h : ∀ p : BinStr, A p y₁ = some x₁ →
      ∃ q : BinStr, B q y₂ = some x₂ ∧ q.length ≤ p.length + c) :
    K B x₂ y₂ ≤ K A x₁ y₁ + (c : ℕ∞) := by
  by_cases htop : K A x₁ y₁ = ⊤
  · simp [htop]
  · have hlt : K A x₁ y₁ < ⊤ := lt_top_iff_ne_top.mpr htop
    obtain ⟨p, hp, hplen⟩ := exists_shortest_program A hlt
    obtain ⟨q, hq, hqlen⟩ := h p hp
    calc K B x₂ y₂ ≤ (q.length : ℕ∞) := K_le_length B hq
      _ ≤ ((p.length + c : ℕ) : ℕ∞) := Nat.cast_le.mpr hqlen
      _ = (p.length : ℕ∞) + (c : ℕ∞) := Nat.cast_add p.length c
      _ = K A x₁ y₁ + (c : ℕ∞) := by rw [hplen]

/-! ### 3. Self-Delimiting Prefix Codes & Binary Pairing -/

/-- Unary self-delimiting prefix code for natural numbers: `n ↦ 1^n 0`. -/
def unaryCode (n : ℕ) : BinStr :=
  List.replicate n true ++ [false]

/-- Exact length of the unary prefix code: `|unaryCode n| = n + 1`. -/
theorem unaryCode_length (n : ℕ) : (unaryCode n).length = n + 1 := by
  simp [unaryCode]

/-- Prefix decoder for `unaryCode`, returning `(n, rest)` when the input begins with `1^n 0`. -/
def unaryDecode : BinStr → Option (ℕ × BinStr) := fun p =>
  match p with
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (unaryDecode rest).map fun nr => (nr.1 + 1, nr.2)

/-- Exact round-trip decoding of `unaryCode n ++ q`. -/
theorem unaryDecode_unaryCode_append (n : ℕ) (q : BinStr) :
    unaryDecode (unaryCode n ++ q) = some (n, q) := by
  induction n with
  | zero =>
    simp [unaryCode, unaryDecode]
  | succ n ih =>
    simp only [unaryCode, List.replicate_succ, List.cons_append]
    rw [unaryDecode]
    change (unaryDecode (unaryCode n ++ q)).map (fun nr => (nr.1 + 1, nr.2)) = some (n + 1, q)
    rw [ih]
    rfl

/-- Prefix-freeness of `unaryCode`: `unaryCode m ++ u = unaryCode n ++ v` implies
`m = n ∧ u = v`. -/
theorem unaryCode_prefix_free {m n : ℕ} {u v : BinStr}
    (h : unaryCode m ++ u = unaryCode n ++ v) : m = n ∧ u = v := by
  have hdec := congrArg unaryDecode h
  rw [unaryDecode_unaryCode_append, unaryDecode_unaryCode_append] at hdec
  simpa using hdec

/-- Bit-doubling map: repeats every bit twice (`b ↦ bb`). -/
def doubleBits : BinStr → BinStr := fun w =>
  match w with
  | [] => []
  | b :: rest => b :: b :: doubleBits rest

/-- `doubleBits` doubles the string length. -/
theorem doubleBits_length (w : BinStr) : (doubleBits w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    simp [doubleBits, ih]
    omega

/-- Doubled-bit self-delimiting prefix code: `w ↦ doubleBits w ++ [false, true]`.
Every bit of `w` is doubled (`00` or `11`), terminated by the unique delimiter `01`. -/
def selfDelim (w : BinStr) : BinStr :=
  doubleBits w ++ [false, true]

/-- Exact length of `selfDelim w`: `2 * |w| + 2`. -/
theorem selfDelim_length (w : BinStr) : (selfDelim w).length = 2 * w.length + 2 := by
  simp [selfDelim, doubleBits_length]

/-- Decoder for `selfDelim`: parses a doubled-bit prefix terminated by `[false, true]`. -/
def selfDelimDecode : BinStr → Option (BinStr × BinStr) := fun p =>
  match p with
  | false :: true :: rest => some ([], rest)
  | false :: false :: rest => (selfDelimDecode rest).map fun wt => (false :: wt.1, wt.2)
  | true :: true :: rest => (selfDelimDecode rest).map fun wt => (true :: wt.1, wt.2)
  | _ => none

/-- Exact round-trip decoding of `selfDelim w ++ v`. -/
theorem selfDelimDecode_selfDelim_append (w v : BinStr) :
    selfDelimDecode (selfDelim w ++ v) = some (w, v) := by
  induction w with
  | nil =>
    simp [selfDelim, doubleBits, selfDelimDecode]
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [selfDelim, doubleBits, List.cons_append]
      rw [selfDelimDecode]
      change (selfDelimDecode (selfDelim rest ++ v)).map (fun wt => (false :: wt.1, wt.2)) =
        some (false :: rest, v)
      rw [ih]
      rfl
    | true =>
      simp only [selfDelim, doubleBits, List.cons_append]
      rw [selfDelimDecode]
      change (selfDelimDecode (selfDelim rest ++ v)).map (fun wt => (true :: wt.1, wt.2)) =
        some (true :: rest, v)
      rw [ih]
      rfl

/-- Self-delimiting binary pairing `pairEncode u v = selfDelim u ++ v`. -/
def pairEncode (u v : BinStr) : BinStr :=
  selfDelim u ++ v

/-- Decoder for `pairEncode`. -/
def pairDecode (p : BinStr) : Option (BinStr × BinStr) :=
  selfDelimDecode p

/-- Exact round-trip decoding for `pairEncode` and `pairDecode`. -/
theorem pairDecode_pairEncode (u v : BinStr) :
    pairDecode (pairEncode u v) = some (u, v) :=
  selfDelimDecode_selfDelim_append u v

/-- Exact length of `pairEncode u v`: `2 * |u| + 2 + |v|`. -/
theorem pairEncode_length (u v : BinStr) :
    (pairEncode u v).length = 2 * u.length + 2 + v.length := by
  simp [pairEncode, selfDelim_length]

/-- Little-endian binary encoding of a natural number
(`0 ↦ []`, `n > 0 ↦ (n % 2) :: natToBin (n / 2)`). -/
def natToBin (n : ℕ) : BinStr :=
  if n = 0 then []
  else decide (n % 2 = 1) :: natToBin (n / 2)

/-- Little-endian binary decoding of a binary string to a natural number. -/
def binToNat : BinStr → ℕ := fun p =>
  match p with
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * binToNat bs

/-- Round-trip identity `binToNat (natToBin n) = n`. -/
theorem binToNat_natToBin (n : ℕ) : binToNat (natToBin n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [natToBin, binToNat]
    · rw [natToBin, ite_eq_right h0, binToNat]
      have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by norm_num)
      rw [ih (n / 2) hlt]
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
      rcases hmod with h | h <;> simp [h] <;> omega

/-- Length bound for `natToBin`: for every `n : ℕ`, `|natToBin n| ≤ Nat.log 2 n + 1`. -/
theorem natToBin_length_le (n : ℕ) : (natToBin n).length ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [natToBin]
    · by_cases h1 : n = 1
      · subst h1
        simp [natToBin]
      · have h2 : 2 ≤ n := by omega
        rw [natToBin, ite_eq_right h0, List.length_cons]
        have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
        have ih' := ih (n / 2) hlt
        have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := Nat.log_of_one_lt_of_le (by norm_num) h2
        omega

/-- Exact length bound for `natToBin i` when `i < m`: `|natToBin i| ≤ Nat.clog 2 m`. -/
theorem natToBin_length_le_clog {i m : ℕ} (hi : i < m) :
    (natToBin i).length ≤ Nat.clog 2 m := by
  by_cases h0 : i = 0
  · subst h0
    simp [natToBin]
  · have hlen : (natToBin i).length ≤ Nat.log 2 i + 1 := natToBin_length_le i
    have hm_le : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
    have hi_lt : i < 2 ^ Nat.clog 2 m := lt_of_lt_of_le hi hm_le
    have hlog_lt : Nat.log 2 i < Nat.clog 2 m :=
      (Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr hi_lt
    omega

/-- Length-prefixed binary pairing: encodes `|u|` in self-delimiting binary, followed by `u ++ v`,
achieving overhead `O(log |u|)` instead of `|u|`. -/
def lenPrefixEncode (u v : BinStr) : BinStr :=
  selfDelim (natToBin u.length) ++ u ++ v

/-- Decoder for `lenPrefixEncode`. -/
def lenPrefixDecode (p : BinStr) : Option (BinStr × BinStr) :=
  match selfDelimDecode p with
  | some (lenBits, rest) =>
    let k := binToNat lenBits
    if k ≤ rest.length then some (rest.take k, rest.drop k) else none
  | none => none

/-- Exact round-trip decoding for `lenPrefixEncode` and `lenPrefixDecode`. -/
theorem lenPrefixDecode_lenPrefixEncode (u v : BinStr) :
    lenPrefixDecode (lenPrefixEncode u v) = some (u, v) := by
  unfold lenPrefixDecode lenPrefixEncode
  rw [List.append_assoc, selfDelimDecode_selfDelim_append]
  simp [binToNat_natToBin]

/-- Logarithmic length bound for `lenPrefixEncode u v`:
`|lenPrefixEncode u v| ≤ |u| + |v| + 2 * (⌊log₂ |u|⌋ + 1) + 2`. -/
theorem lenPrefixEncode_length_le (u v : BinStr) :
    (lenPrefixEncode u v).length ≤ u.length + v.length + 2 * (Nat.log 2 u.length + 1) + 2 := by
  have h1 : (lenPrefixEncode u v).length =
      2 * (natToBin u.length).length + 2 + u.length + v.length := by
    simp [lenPrefixEncode, selfDelim_length]
    omega
  have h2 := natToBin_length_le u.length
  omega

/-! ### 4. Universal Optimal Method & Kolmogorov's Invariance Theorem (§ 3, Theorem 1) -/

/-- Universal description method for a countable enumeration `enum : ℕ → Method X Y`:
decodes a unary index `i` from the program prefix `1^i 0` and simulates `enum i` on the suffix. -/
def universalMethod {X Y : Type*} (enum : ℕ → Method X Y) : Method X Y :=
  fun p y =>
    match unaryDecode p with
    | some (i, q) => enum i q y
    | none => none

/-- Explicit simulation constant (`c = i + 1`) for `universalMethod enum` over `enum i`. -/
theorem kolmogorov_optimality_explicit {X Y : Type*} (enum : ℕ → Method X Y) (i : ℕ)
    (x : X) (y : Y) :
    K (universalMethod enum) x y ≤ K (enum i) x y + ((i + 1 : ℕ) : ℕ∞) := by
  apply K_le_add_of_translate
  intro p hp
  refine ⟨unaryCode i ++ p, ?_, ?_⟩
  · simp [universalMethod, unaryDecode_unaryCode_append, hp]
  · simp [unaryCode_length]
    omega

/-- **Kolmogorov's Optimality Theorem (1965, § 3, Theorem 1).**
For any countable enumeration `enum` of description methods and every index `i : ℕ`, there exists
an additive constant `c : ℕ` (independent of `x` and `y`) such that
`K_{U}(x | y) ≤ K_{enum i}(x | y) + c` for all `x : X` and `y : Y`. -/
theorem kolmogorov_optimality_theorem {X Y : Type*} (enum : ℕ → Method X Y) (i : ℕ) :
    ∃ c : ℕ, ∀ (x : X) (y : Y),
      K (universalMethod enum) x y ≤ K (enum i) x y + (c : ℕ∞) :=
  ⟨i + 1, fun x y => kolmogorov_optimality_explicit enum i x y⟩

/-- A description method `A` is *asymptotically optimal* in a class `𝒞` of methods if `A ∈ 𝒞`
and every `B ∈ 𝒞` is simulated by `A` up to an additive constant independent of `x` and `y`. -/
def IsOptimalIn {X Y : Type*} (𝒞 : Set (Method X Y)) (A : Method X Y) : Prop :=
  A ∈ 𝒞 ∧ ∀ B ∈ 𝒞, ∃ c : ℕ, ∀ (x : X) (y : Y),
    K A x y ≤ K B x y + (c : ℕ∞)

/-- If `enum` enumerates a class `𝒞` of description methods and `universalMethod enum ∈ 𝒞`
(as holds for all partial recursive functions by the universal Turing machine / `s-m-n` theorem),
then `universalMethod enum` is asymptotically optimal in `𝒞`. -/
theorem universalMethod_isOptimalIn {X Y : Type*} {𝒞 : Set (Method X Y)}
    (enum : ℕ → Method X Y)
    (hsurj : ∀ B ∈ 𝒞, ∃ i : ℕ, enum i = B)
    (hmem : universalMethod enum ∈ 𝒞) :
    IsOptimalIn 𝒞 (universalMethod enum) := by
  refine ⟨hmem, ?_⟩
  intro B hB
  obtain ⟨i, rfl⟩ := hsurj B hB
  exact kolmogorov_optimality_theorem enum i

/-- **Kolmogorov's Invariance Theorem (1965, § 3, Theorem 1 corollary).**
Any two asymptotically optimal description methods `A₁, A₂` in the same class `𝒞` agree up to
a single additive constant `C : ℕ` independent of `x` and `y`:
`K_{A₁}(x | y) ≤ K_{A₂}(x | y) + C` and `K_{A₂}(x | y) ≤ K_{A₁}(x | y) + C`. -/
theorem kolmogorov_invariance {X Y : Type*} {𝒞 : Set (Method X Y)} {A₁ A₂ : Method X Y}
    (h₁ : IsOptimalIn 𝒞 A₁) (h₂ : IsOptimalIn 𝒞 A₂) :
    ∃ C : ℕ, ∀ (x : X) (y : Y),
      K A₁ x y ≤ K A₂ x y + (C : ℕ∞) ∧ K A₂ x y ≤ K A₁ x y + (C : ℕ∞) := by
  obtain ⟨c₁, hc₁⟩ := h₁.2 A₂ h₂.1
  obtain ⟨c₂, hc₂⟩ := h₂.2 A₁ h₁.1
  refine ⟨max c₁ c₂, fun x y => ⟨?_, ?_⟩⟩
  · exact le_trans (hc₁ x y) (add_le_add le_rfl (Nat.cast_le.mpr (le_max_left c₁ c₂)))
  · exact le_trans (hc₂ x y) (add_le_add le_rfl (Nat.cast_le.mpr (le_max_right c₁ c₂)))

/-! ### 5. Incompressibility Theorem & Pigeonhole Counting (Kolmogorov 1965, § 3) -/

/-- Exact finset of all binary strings of length `k`. -/
def binStrOfLength : ℕ → Finset BinStr := fun k =>
  match k with
  | 0 => {[]}
  | k + 1 => (binStrOfLength k).image (false :: ·) ∪ (binStrOfLength k).image (true :: ·)

/-- Membership in `binStrOfLength k` is exact equality of length. -/
theorem mem_binStrOfLength {k : ℕ} {p : BinStr} :
    p ∈ binStrOfLength k ↔ p.length = k := by
  induction k generalizing p with
  | zero =>
    simp [binStrOfLength]
  | succ k ih =>
    simp only [binStrOfLength, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · simp [(ih.mp hq)]
      · simp [(ih.mp hq)]
    · intro hlen
      cases p with
      | nil => simp at hlen
      | cons b rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        cases b
        · exact Or.inl ⟨rest, ih.mpr hlen, rfl⟩
        · exact Or.inr ⟨rest, ih.mpr hlen, rfl⟩

/-- There are exactly `2 ^ k` binary strings of length `k`. -/
theorem card_binStrOfLength (k : ℕ) : (binStrOfLength k).card = 2 ^ k := by
  induction k with
  | zero =>
    simp [binStrOfLength]
  | succ k ih =>
    rw [binStrOfLength]
    have hdisj :
        Disjoint ((binStrOfLength k).image (false :: ·))
          ((binStrOfLength k).image (true :: ·)) := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨q₂, _, h⟩
      cases h
    rw [Finset.card_union_of_disjoint hdisj]
    have hinjF : Function.Injective (fun q : BinStr => false :: q) := fun _ _ h => by
      injection h
    have hinjT : Function.Injective (fun q : BinStr => true :: q) := fun _ _ h => by
      injection h
    rw [Finset.card_image_of_injective _ hinjF, Finset.card_image_of_injective _ hinjT, ih]
    ring

/-- Exact geometric sum `∑ k < m, 2 ^ k = 2 ^ m - 1` in `ℕ`. -/
lemma sum_pow_two_range (m : ℕ) : ∑ k ∈ Finset.range m, 2 ^ k = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

/-- Exact finset of all binary strings of length strictly less than `m`. -/
def binStrLtLength (m : ℕ) : Finset BinStr :=
  (Finset.range m).biUnion binStrOfLength

/-- Membership in `binStrLtLength m` is `p.length < m`. -/
theorem mem_binStrLtLength {m : ℕ} {p : BinStr} :
    p ∈ binStrLtLength m ↔ p.length < m := by
  simp [binStrLtLength, mem_binStrOfLength]

/-- Exact count of binary strings of length strictly less than `m`: `2 ^ m - 1`. -/
theorem card_binStrLtLength (m : ℕ) : (binStrLtLength m).card = 2 ^ m - 1 := by
  unfold binStrLtLength
  have hdisj : (Finset.range m : Set ℕ).PairwiseDisjoint binStrOfLength := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    exact hij ((mem_binStrOfLength.mp hpi).symm.trans (mem_binStrOfLength.mp hpj))
  rw [Finset.card_biUnion hdisj]
  simp_rw [card_binStrOfLength]
  exact sum_pow_two_range m

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred (fun x => ¬ p x)] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  have h : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _
    by_cases hx : p x <;> simp [hx]
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_one]

section ClassicalCounting

open Classical

/-- **Universal Counting Bound (Kolmogorov 1965, § 3).**
For every description method `A`, every condition `y`, every finite set `S`, and every `m : ℕ`,
at most `2 ^ m - 1` elements `x ∈ S` have complexity `K_A(x | y) < m`. -/
theorem kolmogorov_counting_bound {X Y : Type*} (A : Method X Y) (y : Y)
    (S : Finset X) (m : ℕ) :
    (S.filter (fun x => K A x y < (m : ℕ∞))).card ≤ 2 ^ m - 1 := by
  let T := S.filter (fun x => K A x y < (m : ℕ∞))
  have hprog : ∀ x ∈ T, ∃ p : BinStr, A p y = some x ∧ p ∈ binStrLtLength m := by
    intro x hx
    have hlt : K A x y < (m : ℕ∞) := (Finset.mem_filter.mp hx).2
    have htop : K A x y < ⊤ := lt_of_lt_of_le hlt le_top
    obtain ⟨p, hp, hlen⟩ := exists_shortest_program A htop
    refine ⟨p, hp, mem_binStrLtLength.mpr ?_⟩
    rw [← hlen] at hlt
    exact Nat.cast_lt.mp hlt
  let f : X → BinStr := fun x =>
    if hx : x ∈ T then Classical.choose (hprog x hx) else []
  have hmaps : Set.MapsTo f (T : Set X) (binStrLtLength m : Set BinStr) := by
    intro x hx
    have hx' : x ∈ T := hx
    simp only [f, dite_eq_left hx']
    exact (Classical.choose_spec (hprog x hx')).2
  have hinj : Set.InjOn f (T : Set X) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : x₁ ∈ T := hx₁
    have hx₂' : x₂ ∈ T := hx₂
    have h1 := (Classical.choose_spec (hprog x₁ hx₁')).1
    have h2 := (Classical.choose_spec (hprog x₂ hx₂')).1
    simp only [f, dite_eq_left hx₁', dite_eq_left hx₂'] at heq
    rw [heq] at h1
    have hsome : (some x₁ : Option X) = some x₂ := h1.symm.trans h2
    exact Option.some.inj hsome
  change T.card ≤ 2 ^ m - 1
  calc T.card ≤ (binStrLtLength m).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = 2 ^ m - 1 := card_binStrLtLength m

/-- Strict form of the universal counting bound: strictly fewer than `2 ^ m` elements of `S`
satisfy `K_A(x | y) < m`. -/
theorem kolmogorov_counting_bound_lt {X Y : Type*} (A : Method X Y) (y : Y)
    (S : Finset X) (m : ℕ) :
    (S.filter (fun x => K A x y < (m : ℕ∞))).card < 2 ^ m := by
  have hle := kolmogorov_counting_bound A y S m
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/-- **Incompressibility Fraction Theorem.**
For every description method `A` on `n`-bit strings, every condition `y`, and every compression
margin `c : ℕ`, at least `2 ^ n - 2 ^ (n - c) + 1` of the `2 ^ n` strings of length `n` satisfy
`K_A(x | y) ≥ n - c`. -/
theorem incompressibility_fraction {Y : Type*} (n c : ℕ)
    (A : Method (Fin n → Bool) Y) (y : Y) :
    2 ^ n - 2 ^ (n - c) + 1 ≤
      (Finset.univ.filter
        (fun x : Fin n → Bool => ((n - c : ℕ) : ℕ∞) ≤ K A x y)).card := by
  have hlt := kolmogorov_counting_bound A y (Finset.univ : Finset (Fin n → Bool)) (n - c)
  have hsplit := card_filter_add_not (Finset.univ : Finset (Fin n → Bool))
    (fun x => K A x y < ((n - c : ℕ) : ℕ∞))
  have hcard_univ : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have heq :
      Finset.univ.filter (fun x : Fin n → Bool => ¬ K A x y < ((n - c : ℕ) : ℕ∞)) =
        Finset.univ.filter (fun x : Fin n → Bool => ((n - c : ℕ) : ℕ∞) ≤ K A x y) := by
    ext x
    simp [not_lt]
  rw [heq, hcard_univ] at hsplit
  have hpow_le : 2 ^ (n - c) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n c)
  have hpow_pos : 1 ≤ 2 ^ (n - c) := Nat.one_le_two_pow
  omega

/-- For every description method `A`, every condition `y`, and every `c : ℕ`, there exists an
`n`-bit string whose complexity is at least `n - c`. -/
theorem incompressibility_exists {Y : Type*} (n c : ℕ)
    (A : Method (Fin n → Bool) Y) (y : Y) :
    ∃ x : Fin n → Bool, ((n - c : ℕ) : ℕ∞) ≤ K A x y := by
  have hfrac := incompressibility_fraction n c A y
  have hpow_le : 2 ^ (n - c) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n c)
  have hpos :
      0 < (Finset.univ.filter
        (fun x : Fin n → Bool => ((n - c : ℕ) : ℕ∞) ≤ K A x y)).card := by
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- **Existence of Incompressible Strings (Kolmogorov 1965, § 3).**
For every length `n : ℕ`, every description method `A`, and every condition `y`, there exists an
`n`-bit string `x : Fin n → Bool` that cannot be compressed below `n` bits: `K_A(x | y) ≥ n`. -/
theorem exists_incompressible_string {Y : Type*} (n : ℕ)
    (A : Method (Fin n → Bool) Y) (y : Y) :
    ∃ x : Fin n → Bool, (n : ℕ∞) ≤ K A x y := by
  simpa using incompressibility_exists n 0 A y

end ClassicalCounting

/-! ### 6. Upper Bounds, Data Processing, Subadditivity & Chain Rule (§ 3) -/

/-- The identity description method on binary strings: `idMethod p y = some p`. -/
def idMethod (Y : Type*) : Method BinStr Y :=
  fun p _ => some p

/-- Under the identity method, the complexity of every binary string equals its length. -/
theorem K_idMethod_eq (Y : Type*) (x : BinStr) (y : Y) :
    K (idMethod Y) x y = (x.length : ℕ∞) := by
  apply le_antisymm
  · exact K_le_length (idMethod Y) rfl
  · apply le_sInf
    rintro m ⟨p, hp, rfl⟩
    simp only [idMethod, Option.some.injEq] at hp
    rw [hp]

/-- **Identity Upper Bound (§ 3).** If `U` is optimal in a class `𝒞` containing the identity
decoder `idMethod Y`, then `∃ c : ℕ, ∀ x y, K_U(x | y) ≤ |x| + c`. -/
theorem K_le_length_add_const {Y : Type*} {𝒞 : Set (Method BinStr Y)} {U : Method BinStr Y}
    (hopt : IsOptimalIn 𝒞 U) (hid : idMethod Y ∈ 𝒞) :
    ∃ c : ℕ, ∀ (x : BinStr) (y : Y), K U x y ≤ (x.length : ℕ∞) + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := hopt.2 (idMethod Y) hid
  refine ⟨c, fun x y => ?_⟩
  simpa [K_idMethod_eq] using hc x y

/-- Post-composition of a description method `A` with a transformation `f : X₁ → X₂`. -/
def postCompose {X₁ X₂ Y : Type*} (f : X₁ → X₂) (A : Method X₁ Y) : Method X₂ Y :=
  fun p y => (A p y).map f

/-- Post-composition cannot increase description complexity:
`K_{f ∘ A}(f x | y) ≤ K_A(x | y)`. -/
theorem K_postCompose_le {X₁ X₂ Y : Type*} (f : X₁ → X₂) (A : Method X₁ Y)
    (x : X₁) (y : Y) :
    K (postCompose f A) (f x) y ≤ K A x y := by
  have h := K_le_add_of_translate (A := A) (B := postCompose f A)
    (x₁ := x) (y₁ := y) (x₂ := f x) (y₂ := y) (c := 0) (fun p hp =>
      ⟨p, by simp [postCompose, hp], by omega⟩)
  simpa using h

/-- **Transformation / Data-Processing Inequality (§ 3).**
If `U` is optimal in a class `𝒞` closed under post-composition by `f : X → X`, then applying
`f` can increase Kolmogorov complexity by at most an additive constant `c` depending only on `f`. -/
theorem K_map_le {X Y : Type*} {𝒞 : Set (Method X Y)} {U : Method X Y}
    (f : X → X) (hopt : IsOptimalIn 𝒞 U) (hf : postCompose f U ∈ 𝒞) :
    ∃ c : ℕ, ∀ (x : X) (y : Y), K U (f x) y ≤ K U x y + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := hopt.2 (postCompose f U) hf
  refine ⟨c, fun x y => ?_⟩
  exact le_trans (hc (f x) y) (add_le_add (K_postCompose_le f U x y) le_rfl)

/-- **Conditioning Cannot Increase Complexity (§ 3).**
If `U` is optimal in a class `𝒞` containing the lifted unconditional method `ignoreCond U₀`,
then `K_U(x | y) ≤ K_{U₀}(x) + c` for a constant `c` independent of `x` and `y`. -/
theorem K_cond_le_uncond {X Y : Type*} {𝒞 : Set (Method X Y)} {U : Method X Y}
    {U₀ : UncondMethod X} (hopt : IsOptimalIn 𝒞 U) (hU₀ : ignoreCond U₀ ∈ 𝒞) :
    ∃ c : ℕ, ∀ (x : X) (y : Y), K U x y ≤ Ku U₀ x + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := hopt.2 (ignoreCond U₀) hU₀
  exact ⟨c, fun x y => hc x y⟩

/-- Pairing description method built from `A` and `B` using the doubled-bit code `pairDecode`. -/
def pairMethod {X Y Z : Type*} (A : Method X Z) (B : Method Y Z) : Method (X × Y) Z :=
  fun p z =>
    match pairDecode p with
    | some (p₁, p₂) =>
      match A p₁ z, B p₂ z with
      | some x, some y => some (x, y)
      | _, _ => none
    | none => none

/-- Complexity bound for `pairMethod A B`:
`K_{pair}(x, y | z) ≤ 2 K_A(x | z) + K_B(y | z) + 2`. -/
theorem K_pairMethod_le {X Y Z : Type*} (A : Method X Z) (B : Method Y Z)
    (x : X) (y : Y) (z : Z) :
    K (pairMethod A B) (x, y) z ≤ 2 * K A x z + K B y z + (2 : ℕ∞) := by
  by_cases hA : K A x z = ⊤
  · have h2 : (2 : ℕ∞) * ⊤ = ⊤ := ENat.mul_top (by norm_num)
    simp [hA, h2]
  · by_cases hB : K B y z = ⊤
    · simp [hB]
    · obtain ⟨p₁, hp₁, hlen₁⟩ := exists_shortest_program A (lt_top_iff_ne_top.mpr hA)
      obtain ⟨p₂, hp₂, hlen₂⟩ := exists_shortest_program B (lt_top_iff_ne_top.mpr hB)
      have hrun : pairMethod A B (pairEncode p₁ p₂) z = some (x, y) := by
        simp [pairMethod, pairDecode_pairEncode, hp₁, hp₂]
      calc K (pairMethod A B) (x, y) z
          ≤ ((pairEncode p₁ p₂).length : ℕ∞) := K_le_length _ hrun
        _ = ((2 * p₁.length + 2 + p₂.length : ℕ) : ℕ∞) := by rw [pairEncode_length]
        _ = 2 * (p₁.length : ℕ∞) + (p₂.length : ℕ∞) + (2 : ℕ∞) := by push_cast; ring
        _ = 2 * K A x z + K B y z + (2 : ℕ∞) := by rw [hlen₁, hlen₂]

/-- **Subadditivity Upper Bound via Self-Delimiting Pairing (§ 3).**
If `U` is optimal in a class `𝒞` containing `pairMethod A B`, then
`∃ c : ℕ, ∀ x y z, K_U((x, y) | z) ≤ 2 K_A(x | z) + K_B(y | z) + c`. -/
theorem K_pair_le {X Y Z : Type*} {𝒞 : Set (Method (X × Y) Z)} {U : Method (X × Y) Z}
    {A : Method X Z} {B : Method Y Z}
    (hopt : IsOptimalIn 𝒞 U) (hpair : pairMethod A B ∈ 𝒞) :
    ∃ c : ℕ, ∀ (x : X) (y : Y) (z : Z),
      K U (x, y) z ≤ 2 * K A x z + K B y z + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := hopt.2 (pairMethod A B) hpair
  refine ⟨2 + c, fun x y z => ?_⟩
  calc K U (x, y) z
      ≤ K (pairMethod A B) (x, y) z + (c : ℕ∞) := hc (x, y) z
    _ ≤ (2 * K A x z + K B y z + (2 : ℕ∞)) + (c : ℕ∞) :=
        add_le_add (K_pairMethod_le A B x y z) le_rfl
    _ = 2 * K A x z + K B y z + ((2 + c : ℕ) : ℕ∞) := by push_cast; ring

/-- Length-prefixed pairing method built from `A` and `B` using `lenPrefixDecode`. -/
def lenPrefixPairMethod {X Y Z : Type*} (A : Method X Z) (B : Method Y Z) :
    Method (X × Y) Z :=
  fun p z =>
    match lenPrefixDecode p with
    | some (p₁, p₂) =>
      match A p₁ z, B p₂ z with
      | some x, some y => some (x, y)
      | _, _ => none
    | none => none

/-- Sharper logarithmic pairing bound: when `K_A(x | z) < ⊤`,
`K_{lenPair}(x, y | z) ≤ K_A(x | z) + K_B(y | z) + 2 (⌊log₂ K_A(x | z)⌋ + 1) + 2`. -/
theorem K_lenPrefixPairMethod_le {X Y Z : Type*} (A : Method X Z) (B : Method Y Z)
    {x : X} {y : Y} {z : Z} (hA : K A x z < ⊤) :
    K (lenPrefixPairMethod A B) (x, y) z ≤
      K A x z + K B y z + ((2 * (Nat.log 2 (K A x z).toNat + 1) + 2 : ℕ) : ℕ∞) := by
  by_cases hB : K B y z = ⊤
  · simp [hB]
  · obtain ⟨p₁, hp₁, hlen₁⟩ := exists_shortest_program A hA
    obtain ⟨p₂, hp₂, hlen₂⟩ := exists_shortest_program B (lt_top_iff_ne_top.mpr hB)
    have htoNat : (K A x z).toNat = p₁.length := by
      rw [← hlen₁]
      rfl
    have hrun : lenPrefixPairMethod A B (lenPrefixEncode p₁ p₂) z = some (x, y) := by
      simp [lenPrefixPairMethod, lenPrefixDecode_lenPrefixEncode, hp₁, hp₂]
    have hlen_bound := lenPrefixEncode_length_le p₁ p₂
    calc K (lenPrefixPairMethod A B) (x, y) z
        ≤ ((lenPrefixEncode p₁ p₂).length : ℕ∞) := K_le_length _ hrun
      _ ≤ ((p₁.length + p₂.length + 2 * (Nat.log 2 p₁.length + 1) + 2 : ℕ) : ℕ∞) :=
          Nat.cast_le.mpr hlen_bound
      _ = (p₁.length : ℕ∞) + (p₂.length : ℕ∞) +
            ((2 * (Nat.log 2 (K A x z).toNat + 1) + 2 : ℕ) : ℕ∞) := by
          rw [htoNat]
          push_cast
          ring
      _ = K A x z + K B y z + ((2 * (Nat.log 2 (K A x z).toNat + 1) + 2 : ℕ) : ℕ∞) := by
          rw [hlen₁, hlen₂]

/-- **Logarithmic Subadditivity Bound (§ 3).**
For an optimal method `U` in a class `𝒞` containing `lenPrefixPairMethod A B`,
`K_U((x, y) | z) ≤ K_A(x | z) + K_B(y | z) + 2 (⌊log₂ K_A(x | z)⌋ + 1) + c` whenever
`K_A(x | z) < ⊤`. -/
theorem K_pair_le_log {X Y Z : Type*} {𝒞 : Set (Method (X × Y) Z)} {U : Method (X × Y) Z}
    {A : Method X Z} {B : Method Y Z}
    (hopt : IsOptimalIn 𝒞 U) (hpair : lenPrefixPairMethod A B ∈ 𝒞) :
    ∃ c : ℕ, ∀ (x : X) (y : Y) (z : Z), K A x z < ⊤ →
      K U (x, y) z ≤
        K A x z + K B y z +
          ((2 * (Nat.log 2 (K A x z).toNat + 1) : ℕ) : ℕ∞) + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := hopt.2 (lenPrefixPairMethod A B) hpair
  refine ⟨2 + c, fun x y z hA => ?_⟩
  calc K U (x, y) z
      ≤ K (lenPrefixPairMethod A B) (x, y) z + (c : ℕ∞) := hc (x, y) z
    _ ≤ (K A x z + K B y z + ((2 * (Nat.log 2 (K A x z).toNat + 1) + 2 : ℕ) : ℕ∞)) +
          (c : ℕ∞) :=
        add_le_add (K_lenPrefixPairMethod_le A B hA) le_rfl
    _ = K A x z + K B y z + ((2 * (Nat.log 2 (K A x z).toNat + 1) : ℕ) : ℕ∞) +
          ((2 + c : ℕ) : ℕ∞) := by
        push_cast
        ring

/-- Chain-rule pairing method: first decodes `x` via `A(p₁, z)`, then passes `(x, z)` as side
information to `B(p₂, (x, z))` to decode `y`. -/
def chainPairMethod {X Y Z : Type*} (A : Method X Z) (B : Method Y (X × Z)) :
    Method (X × Y) Z :=
  fun p z =>
    match lenPrefixDecode p with
    | some (p₁, p₂) =>
      match A p₁ z with
      | some x =>
        match B p₂ (x, z) with
        | some y => some (x, y)
        | none => none
      | none => none
    | none => none

/-- **Chain-Rule Upper Bound (§ 3).**
If `U` is optimal in a class `𝒞` containing `chainPairMethod A B`, then
`K_U((x, y) | z) ≤ K_A(x | z) + K_B(y | (x, z)) + 2 (⌊log₂ K_A(x | z)⌋ + 1) + c`
whenever `K_A(x | z) < ⊤`. -/
theorem K_chain_rule_upper {X Y Z : Type*} {𝒞 : Set (Method (X × Y) Z)} {U : Method (X × Y) Z}
    {A : Method X Z} {B : Method Y (X × Z)}
    (hopt : IsOptimalIn 𝒞 U) (hchain : chainPairMethod A B ∈ 𝒞) :
    ∃ c : ℕ, ∀ (x : X) (y : Y) (z : Z), K A x z < ⊤ →
      K U (x, y) z ≤
        K A x z + K B y (x, z) +
          ((2 * (Nat.log 2 (K A x z).toNat + 1) : ℕ) : ℕ∞) + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := hopt.2 (chainPairMethod A B) hchain
  refine ⟨2 + c, fun x y z hA => ?_⟩
  by_cases hB : K B y (x, z) = ⊤
  · simp [hB]
  · obtain ⟨p₁, hp₁, hlen₁⟩ := exists_shortest_program A hA
    obtain ⟨p₂, hp₂, hlen₂⟩ := exists_shortest_program B (lt_top_iff_ne_top.mpr hB)
    have htoNat : (K A x z).toNat = p₁.length := by
      rw [← hlen₁]
      rfl
    have hrun : chainPairMethod A B (lenPrefixEncode p₁ p₂) z = some (x, y) := by
      simp [chainPairMethod, lenPrefixDecode_lenPrefixEncode, hp₁, hp₂]
    have hbound : K (chainPairMethod A B) (x, y) z ≤
        K A x z + K B y (x, z) + ((2 * (Nat.log 2 (K A x z).toNat + 1) + 2 : ℕ) : ℕ∞) := by
      calc K (chainPairMethod A B) (x, y) z
          ≤ ((lenPrefixEncode p₁ p₂).length : ℕ∞) := K_le_length _ hrun
        _ ≤ ((p₁.length + p₂.length + 2 * (Nat.log 2 p₁.length + 1) + 2 : ℕ) : ℕ∞) :=
            Nat.cast_le.mpr (lenPrefixEncode_length_le p₁ p₂)
        _ = (p₁.length : ℕ∞) + (p₂.length : ℕ∞) +
              ((2 * (Nat.log 2 (K A x z).toNat + 1) + 2 : ℕ) : ℕ∞) := by
            rw [htoNat]
            push_cast
            ring
        _ = K A x z + K B y (x, z) +
              ((2 * (Nat.log 2 (K A x z).toNat + 1) + 2 : ℕ) : ℕ∞) := by
            rw [hlen₁, hlen₂]
    calc K U (x, y) z
        ≤ K (chainPairMethod A B) (x, y) z + (c : ℕ∞) := hc (x, y) z
      _ ≤ (K A x z + K B y (x, z) +
            ((2 * (Nat.log 2 (K A x z).toNat + 1) + 2 : ℕ) : ℕ∞)) + (c : ℕ∞) :=
          add_le_add hbound le_rfl
      _ = K A x z + K B y (x, z) +
            ((2 * (Nat.log 2 (K A x z).toNat + 1) : ℕ) : ℕ∞) + ((2 + c : ℕ) : ℕ∞) := by
          push_cast
          ring

/-! ### 7. Comparison of Combinatorial (§ 1) and Algorithmic (§ 3) Complexity -/

/-- Sandwiching combinatorial Hartley entropy between integer floor and ceiling base-2 logs:
`⌊log₂ |S|⌋ ≤ hartleyEntropy S ≤ ⌈log₂ |S|⌉`. -/
theorem hartleyEntropy_sandwiched {α : Type*} {S : Finset α} (hS : S.Nonempty) :
    (Nat.log 2 S.card : ℝ) ≤ hartleyEntropy S ∧
      hartleyEntropy S ≤ (Nat.clog 2 S.card : ℝ) := by
  have h1lt2 : (1 : ℝ) < 2 := by norm_num
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  constructor
  · have hpow : (2 ^ Nat.log 2 S.card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hS.card_pos.ne'
    have hlog := Real.logb_le_logb_of_le h1lt2
      (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 S.card) hpow
    rw [Real.logb_pow, Real.logb_self_eq_one h1lt2, mul_one] at hlog
    exact hlog
  · have hpow : (S.card : ℝ) ≤ (2 ^ Nat.clog 2 S.card : ℝ) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) S.card
    have hlog := Real.logb_le_logb_of_le h1lt2 hcard_pos hpow
    rw [Real.logb_pow, Real.logb_self_eq_one h1lt2, mul_one] at hlog
    exact hlog

/-- Enumeration-based description method for a finite set `S`: decodes a binary string `p` to an
index `binToNat p` and returns the corresponding element of `S.toList`. -/
noncomputable def finsetMethod {X : Type*} (S : Finset X) : UncondMethod X :=
  fun p => S.toList[binToNat p]?

/-- **Combinatorial Upper Bound for Algorithmic Complexity (§ 1 vs § 3).**
For any finite set `S : Finset X`, `finsetMethod S` describes every element `x ∈ S` using at most
`⌈log₂ |S|⌉ = Nat.clog 2 S.card` bits. -/
theorem finsetMethod_upper_bound {X : Type*} (S : Finset X) {x : X} (hx : x ∈ S) :
    Ku (finsetMethod S) x ≤ (Nat.clog 2 S.card : ℕ∞) := by
  have hmem : x ∈ S.toList := Finset.mem_toList.mpr hx
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  have hlen_list : S.toList.length = S.card := Finset.length_toList S
  have hi_card : i < S.card := by omega
  have hrun : finsetMethod S (natToBin i) = some x := by
    unfold finsetMethod
    rw [binToNat_natToBin, List.getElem?_eq_getElem hi, hget]
  calc Ku (finsetMethod S) x
      ≤ ((natToBin i).length : ℕ∞) := Ku_le_length (finsetMethod S) hrun
    _ ≤ (Nat.clog 2 S.card : ℕ∞) := Nat.cast_le.mpr (natToBin_length_le_clog hi_card)

/-- **Combinatorial Lower Bound for Algorithmic Complexity (§ 1 vs § 3).**
For EVERY description method `A`, EVERY condition `y`, and EVERY nonempty finite set `S`,
at least one element `x ∈ S` requires at least `⌊log₂ |S|⌋ = Nat.log 2 S.card` bits to
describe. -/
theorem finset_incompressibility_lower_bound {X Y : Type*} (A : Method X Y) (y : Y)
    {S : Finset X} (hS : S.Nonempty) :
    ∃ x ∈ S, (Nat.log 2 S.card : ℕ∞) ≤ K A x y := by
  classical
  have hcount := kolmogorov_counting_bound_lt A y S (Nat.log 2 S.card)
  have hpow : 2 ^ Nat.log 2 S.card ≤ S.card := Nat.pow_log_le_self 2 hS.card_pos.ne'
  have hlt_card : (S.filter (fun x => K A x y < (Nat.log 2 S.card : ℕ∞))).card < S.card :=
    lt_of_lt_of_le hcount hpow
  have hsplit := card_filter_add_not S (fun x => K A x y < (Nat.log 2 S.card : ℕ∞))
  have hpos : 0 < (S.filter (fun x => ¬ K A x y < (Nat.log 2 S.card : ℕ∞))).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨hxS, hxge⟩ := Finset.mem_filter.mp hx
  exact ⟨x, hxS, le_of_not_gt hxge⟩

/-- **Tight Comparison of Combinatorial and Algorithmic Complexity (§ 1 vs § 3).**
For any nonempty finite set `S`:
1. `finsetMethod S` achieves `K(x) ≤ ⌈log₂ |S|⌉` for every `x ∈ S`;
2. Every description method `A` has an element `x ∈ S` with `K_A(x | y) ≥ ⌊log₂ |S|⌋`;
3. Both bounds sandwich the Hartley combinatorial entropy `hartleyEntropy S = log₂ |S|`. -/
theorem combinatorial_vs_algorithmic {X Y : Type*} {S : Finset X} (hS : S.Nonempty) :
    ((Nat.log 2 S.card : ℝ) ≤ hartleyEntropy S ∧
      hartleyEntropy S ≤ (Nat.clog 2 S.card : ℝ)) ∧
    (∃ A : UncondMethod X, ∀ x ∈ S, Ku A x ≤ (Nat.clog 2 S.card : ℕ∞)) ∧
    (∀ (A : Method X Y) (y : Y), ∃ x ∈ S, (Nat.log 2 S.card : ℕ∞) ≤ K A x y) :=
  ⟨hartleyEntropy_sandwiched hS,
   ⟨finsetMethod S, fun _ hx => finsetMethod_upper_bound S hx⟩,
   fun A y => finset_incompressibility_lower_bound A y hS⟩

end SovietLean.Kolmogorov1965
