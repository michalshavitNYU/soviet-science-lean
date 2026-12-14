module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Markov (1879), *Sur les formes quadratiques binaires indéfinies*

Entry: `entries/number-theory/1879-markov-indefinite-quadratic-forms/`.

Andrei Andreyevich Markov's celebrated 1879 memoir (*Mathematische Annalen*, vol. 15, pp. 381–406)
classifies all indefinite real binary quadratic forms `f(x, y) = a x² + 2 b x y + c y²` of
positive Gauss determinant `D = b² - a c` (modern discriminant `Δ = 4 D`) whose infimum
`M(f) = inf_{(x, y) ∈ ℤ² \ {(0, 0)}} |f(x, y)|` exceeds `(2/3) √D = (1/3) √Δ`.

In the 1879 first memoir, Markov establishes:
* The reduction of indefinite binary quadratic forms to doubly infinite sequences `(J)` of partial
  quotients and the characterization of `M(f)` via the supremum of `2 / L_κ` (Eq. (17), p. 388);
* The fundamental continued-fraction identity `1 / (2 + 1/g) + 1 / (1 + 1/(1 + 1/g)) = 1`
  (pp. 393, 395) and the exclusion of digits `≥ 3` and isolated `1`s and `2`s (p. 392);
* The derived-sequence hierarchy `(R), (S), (T), …` and the balancedness theorem that any two
  terms of `(R)` differ by at most `1` (pp. 397–399);
* Finiteness of equivalence classes with `M(f) ≥ l √D` for every `l > 2/3`, rationality of
  `b/a, c/a` and attainment of the minimum for such forms, and the existence of infinitely many
  inequivalent classes with minimum `(2/3) √D`, illustrated by
  `(2/3) √D (x² - √5 x y - y²)` and `(2/3) √D (x² - (2√2 - 1) x y - √2 y²)` (pp. 382, 397);
* The explicit table of the first ten extremal forms `f₀, f₁, …, f₉` (pp. 405–406), corresponding
  to the first ten Markov numbers `1, 2, 5, 13, 29, 34, 89, 169, 194, 233`.

In his 1880 sequel (*Mathematische Annalen*, vol. 17, pp. 379–399), promised in the closing
sentence of the 1879 paper, Markov expressed these extremal forms explicitly in terms of the
positive integer solutions of the Diophantine equation `a² + b² + c² = 3 a b c`.

## Formal version

This file formalizes both the core algebraic/Diophantine theory of Markov triples and Markov
binary quadratic forms and key direct results from the 1879 memoir:

1. **Markov's Diophantine equation and Vieta tree**:
   * `IsMarkovTriple`: `0 < a ∧ 0 < b ∧ 0 < c ∧ a^2 + b^2 + c^2 = 3 * a * b * c`;
   * `markov_vieta_a` (and `markov_vieta_b`, `markov_vieta_c`) and involution property;
   * `hurwitz_equation_le_three`: `a^2 + b^2 + c^2 = K a b c` in positive integers implies `K ≤ 3`;
   * `markov_coprime_ab`, `markov_coprime_bc`, `markov_coprime_ac`: pairwise coprimality;
   * `markov_singular_classification`: the only Markov triples with a repeated entry are `(1,1,1)`
     and permutations of `(1,1,2)`;
   * `markov_strict_descent`, `markov_ascent_b`, `markov_ascent_a`: exact binary tree structure
     for non-singular triples `a < b < c`;
   * `markov_tree_complete`: every Markov triple is generated from `(1, 1, 1)` by Vieta moves and
     permutations (`IsMarkovTriple a b c ↔ MarkovReachable a b c`);
   * `markov_fib_family`, `markov_pell_family`, `infinite_markov_numbers`: infinitude of Markov
     numbers via odd-indexed Fibonacci and Pell numbers.
2. **Markov binary quadratic forms, discriminants, and minima**:
   * `BinQuadForm`, `BinQuadForm.disc` (`Δ = b² - 4 a c = 4 D`), `BinQuadForm.infAbs`, and
     unimodular invariance (`transform_disc_unimodular`, `transform_infAbs_unimodular`);
   * `markov_kl_existsUnique`: existence and uniqueness of `0 ≤ k < m` and `l` with
     `m₁ * k ≡ m₂ [MOD m]` and `k² + 1 = l * m`;
   * `markovForm_disc`: exact discriminant `Δ(f_m) = 9 m² - 4`;
   * `markovForm_infAbs_le`: upper bound `M(f_m) / √Δ(f_m) ≤ 1 / √(9 - 4/m²)`;
   * `markovConst_bounds`, `markovConst_strictMono`, `markovConst_tendsto_three`: the Markov
     spectrum values `√(9 - 4/m²)` strictly increase and converge to `3`;
   * Exact minima of `f₀` (golden form, `1 / √5`), `f₁` (silver form, `1 / √8`), and `f₂`
     (`5 / √221`, corresponding to Markov's `√(100 D / 221)` on p. 381);
   * `korkin_zolotarev_markov_bound`: for every indefinite binary quadratic form `f` with `Δ > 0`,
     `M(f) ≤ √(Δ / 5)` (`= √(4 D / 5)`).
3. **Direct results from the 1879 memoir**:
   * `markov_cf_identity`: Markov's identity `1 / (2 + 1/g) + 1 / (1 + 1/(1 + 1/g)) = 1`
     (pp. 393, 395);
   * `markov_digit_ge_three_lt`, `markov_isolated_two_lt`, `markov_isolated_one_lt` (p. 392);
   * `markov_derived_seq_balanced`: Markov's balancedness theorem (pp. 397–399) that any
     bi-infinite integer sequence satisfying conditions (1)–(3) has `|r i - r j| ≤ 1` for all
     `i, j : ℤ`;
   * `markov_threshold_form_inf_det`, `markov_threshold_form_sup_det`: verification that Markov's
     two explicit irrational forms on pp. 382 and 397 have exact Gauss determinant `D`;
   * `markov_table_1879_verified`: verification of all ten forms `f₀, …, f₉` in Markov's table
     (pp. 405–406).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace SovietLean.Markov1879

/-! ### Part 1: Markov's Diophantine Equation and Vieta Jumping Tree -/

/-- A positive integer solution `(a, b, c)` of Markov's Diophantine equation
`a² + b² + c² = 3 a b c`. -/
def IsMarkovTriple (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c

lemma IsMarkovTriple.symm_ab {a b c : ℕ} (h : IsMarkovTriple a b c) :
    IsMarkovTriple b a c := by
  rcases h with ⟨ha, hb, hc, heq⟩
  exact ⟨hb, ha, hc, by linarith⟩

lemma IsMarkovTriple.symm_bc {a b c : ℕ} (h : IsMarkovTriple a b c) :
    IsMarkovTriple a c b := by
  rcases h with ⟨ha, hb, hc, heq⟩
  exact ⟨ha, hc, hb, by linarith⟩

lemma IsMarkovTriple.symm_ac {a b c : ℕ} (h : IsMarkovTriple a b c) :
    IsMarkovTriple c b a :=
  h.symm_ab.symm_bc.symm_ab

lemma isMarkovTriple_one_one_one : IsMarkovTriple 1 1 1 :=
  ⟨by decide, by decide, by decide, by decide⟩

lemma isMarkovTriple_one_one_two : IsMarkovTriple 1 1 2 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- In any Markov triple `(a, b, c)`, we have `a < 3 b c`. -/
theorem markov_lt_three_mul {a b c : ℕ} (h : IsMarkovTriple a b c) :
    a < 3 * b * c := by
  rcases h with ⟨ha, hb, hc, heq⟩
  have h1 : a * a < a * (3 * b * c) := by
    have hb2 : 0 < b ^ 2 := by positivity
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left h1

/-- **Vieta involution (Markov move)** on the first coordinate: if `(a, b, c)` is a Markov triple,
then `(3 b c - a, b, c)` is also a Markov triple. -/
theorem markov_vieta_a {a b c : ℕ} (h : IsMarkovTriple a b c) :
    IsMarkovTriple (3 * b * c - a) b c := by
  have hlt : a < 3 * b * c := markov_lt_three_mul h
  rcases h with ⟨ha, hb, hc, heq⟩
  refine ⟨Nat.sub_pos_of_lt hlt, hb, hc, ?_⟩
  zify [hlt.le] at heq ⊢
  nlinarith

/-- Vieta move on the second coordinate. -/
theorem markov_vieta_b {a b c : ℕ} (h : IsMarkovTriple a b c) :
    IsMarkovTriple a (3 * a * c - b) c :=
  (markov_vieta_a h.symm_ab).symm_ab

/-- Vieta move on the third coordinate. -/
theorem markov_vieta_c {a b c : ℕ} (h : IsMarkovTriple a b c) :
    IsMarkovTriple a b (3 * a * b - c) := by
  have := markov_vieta_a h.symm_ac
  have hmul : 3 * b * a = 3 * a * b := by ring
  rw [hmul] at this
  exact this.symm_ac

/-- The Vieta move on the first coordinate is an involution. -/
theorem markov_vieta_a_invol {a b c : ℕ} (h : IsMarkovTriple a b c) :
    3 * b * c - (3 * b * c - a) = a := by
  have hlt : a < 3 * b * c := markov_lt_three_mul h
  omega

/-- Auxiliary descent for the generalized Markov–Hurwitz equation `a² + b² + c² = K a b c`:
if a positive integer solution exists for `K ≥ 1`, then `K ≤ 3`. -/
theorem hurwitz_equation_le_three {K a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : a ^ 2 + b ^ 2 + c ^ 2 = K * a * b * c) : K ≤ 3 := by
  have hK : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0] at heq
    nlinarith
  suffices ∀ s a b c : ℕ, a + b + c = s → 0 < a → 0 < b → 0 < c →
      a ^ 2 + b ^ 2 + c ^ 2 = K * a * b * c → K ≤ 3 by
    exact this (a + b + c) a b c rfl ha hb hc heq
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b c hs ha hb hc heq
    suffices ∀ x y z : ℕ, x + y + z = s → 0 < x → x ≤ y → y ≤ z →
        x ^ 2 + y ^ 2 + z ^ 2 = K * x * y * z → K ≤ 3 by
      rcases le_total a b with hab | hba
      · rcases le_total b c with hbc | hcb
        · exact this a b c hs ha hab hbc heq
        · rcases le_total a c with hac | hca
          · exact this a c b (by omega) ha hac hcb (by linarith)
          · exact this c a b (by omega) hc hca hab (by linarith)
      · rcases le_total a c with hac | hca
        · exact this b a c (by omega) hb hba hac (by linarith)
        · rcases le_total b c with hbc | hcb
          · exact this b c a (by omega) hb hbc hca (by linarith)
          · exact this c b a (by omega) hc hcb hba (by linarith)
    intro x y z hxyz hx hxy hyz hxyz_eq
    have hy : 0 < y := lt_of_lt_of_le hx hxy
    have hz : 0 < z := lt_of_lt_of_le hy hyz
    have hzlt : z < K * x * y := by
      have h1 : z * z < z * (K * x * y) := by nlinarith
      exact Nat.lt_of_mul_lt_mul_left h1
    set z' := K * x * y - z
    have hz'_pos : 0 < z' := Nat.sub_pos_of_lt hzlt
    have hz'_eq : x ^ 2 + y ^ 2 + z' ^ 2 = K * x * y * z' := by
      have hz'z : z' + z = K * x * y := Nat.sub_add_cancel hzlt.le
      zify at hxyz_eq hz'z ⊢
      have hz'_sub : (z' : ℤ) = (K : ℤ) * x * y - z := by linarith
      rw [hz'_sub]
      calc (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + ((K : ℤ) * x * y - z) ^ 2
          = ((x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2) +
              (K : ℤ) * x * y * ((K : ℤ) * x * y - 2 * z) := by ring
        _ = (K : ℤ) * x * y * z + (K : ℤ) * x * y * ((K : ℤ) * x * y - 2 * z) := by rw [hxyz_eq]
        _ = (K : ℤ) * x * y * ((K : ℤ) * x * y - z) := by ring
    by_cases hdesc : z' < z
    · exact ih (x + y + z') (by omega) x y z' rfl hx hy hz'_pos hz'_eq
    · have hzz' : z * z' = x ^ 2 + y ^ 2 := by
        have hz'z : z' + z = K * x * y := Nat.sub_add_cancel hzlt.le
        zify at hxyz_eq hz'z ⊢
        have hz'_sub : (z' : ℤ) = (K : ℤ) * x * y - z := by linarith
        rw [hz'_sub]
        calc (z : ℤ) * ((K : ℤ) * x * y - z)
            = (K : ℤ) * x * y * z - (z : ℤ) ^ 2 := by ring
          _ = ((x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2) - (z : ℤ) ^ 2 := by rw [← hxyz_eq]
          _ = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by ring
      have hle : z ^ 2 ≤ x ^ 2 + y ^ 2 := by
        rw [sq, ← hzz']
        exact Nat.mul_le_mul_left z (le_of_not_gt hdesc)
      by_cases hyz_eq : y = z
      · subst hyz_eq
        have hx2 : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hxy 2
        have h1 : (K * x) * y ^ 2 ≤ 3 * y ^ 2 := by
          have : (K * x) * y ^ 2 = K * x * y * y := by ring
          rw [this, ← hxyz_eq]
          omega
        have h2 : K * x ≤ 3 := Nat.le_of_mul_le_mul_right h1 (by positivity)
        have h3 : K * 1 ≤ K * x := Nat.mul_le_mul_left K hx
        omega
      · have hyz_lt : y < z := lt_of_le_of_ne hyz hyz_eq
        have hx2 : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hxy 2
        have hsum_le : x ^ 2 + y ^ 2 + z ^ 2 ≤ 4 * y ^ 2 := by omega
        have h1 : K * y ≤ K * x * y := by
          have : K ≤ K * x := Nat.le_mul_of_pos_right K hx
          exact Nat.mul_le_mul_right y this
        have h2 : K * y * y < K * y * z := Nat.mul_lt_mul_of_pos_left hyz_lt (by positivity)
        have h3 : K * y * z ≤ K * x * y * z := Nat.mul_le_mul_right z h1
        have h4 : K * y ^ 2 < 4 * y ^ 2 := by
          have hsq : K * y ^ 2 = K * y * y := by ring
          rw [hsq]
          exact lt_of_lt_of_le (lt_of_lt_of_le h2 h3) (hxyz_eq ▸ hsum_le)
        have h5 : K < 4 := Nat.lt_of_mul_lt_mul_right h4
        omega

/-- **Pairwise coprimality** of every Markov triple (first two coordinates). -/
theorem markov_coprime_ab {a b c : ℕ} (h : IsMarkovTriple a b c) : Nat.Coprime a b := by
  rcases h with ⟨ha, hb, hc, heq⟩
  set d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hdb : d ∣ b := Nat.gcd_dvd_right a b
  obtain ⟨a', ha'⟩ := hda
  obtain ⟨b', hb'⟩ := hdb
  have hd2c2 : d ^ 2 ∣ c ^ 2 := by
    rw [← Int.natCast_dvd_natCast]
    refine ⟨3 * (a' : ℤ) * (b' : ℤ) * (c : ℤ) - (a' : ℤ) ^ 2 - (b' : ℤ) ^ 2, ?_⟩
    rw [ha', hb'] at heq
    zify at heq
    push_cast
    calc (c : ℤ) ^ 2
        = ((d : ℤ) * a') ^ 2 + ((d : ℤ) * b') ^ 2 + (c : ℤ) ^ 2 -
            ((d : ℤ) * a') ^ 2 - ((d : ℤ) * b') ^ 2 := by ring
      _ = 3 * ((d : ℤ) * a') * ((d : ℤ) * b') * c -
            ((d : ℤ) * a') ^ 2 - ((d : ℤ) * b') ^ 2 := by rw [heq]
      _ = (d : ℤ) ^ 2 * (3 * a' * b' * c - a' ^ 2 - b' ^ 2) := by ring
  have hdc : d ∣ c := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hd2c2
  obtain ⟨c', hc'⟩ := hdc
  have ha'_pos : 0 < a' := by
    by_contra h0; have : a' = 0 := by omega
    rw [this, mul_zero] at ha'; omega
  have hb'_pos : 0 < b' := by
    by_contra h0; have : b' = 0 := by omega
    rw [this, mul_zero] at hb'; omega
  have hc'_pos : 0 < c' := by
    by_contra h0; have : c' = 0 := by omega
    rw [this, mul_zero] at hc'; omega
  have hscaled : a' ^ 2 + b' ^ 2 + c' ^ 2 = (3 * d) * a' * b' * c' := by
    have hmul : d ^ 2 * (a' ^ 2 + b' ^ 2 + c' ^ 2) = d ^ 2 * ((3 * d) * a' * b' * c') := by
      rw [ha', hb', hc'] at heq
      calc d ^ 2 * (a' ^ 2 + b' ^ 2 + c' ^ 2)
          = (d * a') ^ 2 + (d * b') ^ 2 + (d * c') ^ 2 := by ring
        _ = 3 * (d * a') * (d * b') * (d * c') := heq
        _ = d ^ 2 * ((3 * d) * a' * b' * c') := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  have hle : 3 * d ≤ 3 := hurwitz_equation_le_three ha'_pos hb'_pos hc'_pos hscaled
  change d = 1
  omega

/-- Pairwise coprimality of `(b, c)`. -/
theorem markov_coprime_bc {a b c : ℕ} (h : IsMarkovTriple a b c) : Nat.Coprime b c :=
  markov_coprime_ab h.symm_ac.symm_ab

/-- Pairwise coprimality of `(a, c)`. -/
theorem markov_coprime_ac {a b c : ℕ} (h : IsMarkovTriple a b c) : Nat.Coprime a c :=
  markov_coprime_ab h.symm_bc

/-- **Singular Markov triples**: if a Markov triple `(a, b, c)` has a repeated entry, then
it is `(1, 1, 1)` or a permutation of `(1, 1, 2)`. -/
theorem markov_singular_classification {a b c : ℕ} (h : IsMarkovTriple a b c)
    (hrep : a = b ∨ b = c ∨ a = c) :
    (a = 1 ∧ b = 1 ∧ c = 1) ∨
    (a = 1 ∧ b = 1 ∧ c = 2) ∨
    (a = 1 ∧ b = 2 ∧ c = 1) ∨
    (a = 2 ∧ b = 1 ∧ c = 1) := by
  have h_eq : ∀ x y z : ℕ, IsMarkovTriple x y z → x = y →
      (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = 1 ∧ y = 1 ∧ z = 2) := by
    intro x y z hxyz hxy
    have hcop : Nat.Coprime x y := markov_coprime_ab hxyz
    rw [hxy, Nat.coprime_self] at hcop
    have hx1 : x = 1 := by omega
    have hy1 : y = 1 := hcop
    rcases hxyz with ⟨_, _, _, heq⟩
    rw [hx1, hy1] at heq
    have hz : (z : ℤ) ^ 2 - 3 * z + 2 = 0 := by zify at heq; linarith
    have hfac : ((z : ℤ) - 1) * ((z : ℤ) - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hz1 | hz2
    · left; exact ⟨hx1, hy1, by omega⟩
    · right; exact ⟨hx1, hy1, by omega⟩
  rcases hrep with hab | hbc | hac
  · rcases h_eq a b c h hab with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · rcases h_eq b c a h.symm_ab.symm_bc hbc with ⟨hb1, hc1, ha1⟩ | ⟨hb1, hc1, ha2⟩
    · exact Or.inl ⟨ha1, hb1, hc1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨ha2, hb1, hc1⟩))
  · rcases h_eq a c b h.symm_bc hac with ⟨ha1, hc1, hb1⟩ | ⟨ha1, hc1, hb2⟩
    · exact Or.inl ⟨ha1, hb1, hc1⟩
    · exact Or.inr (Or.inr (Or.inl ⟨ha1, hb2, hc1⟩))

/-- Auxiliary descent step: if `(a, b, c)` is a Markov triple with `a ≤ b < c`, then
the Vieta move on `c` strictly decreases `c`: `3 * a * b - c < c`. -/
theorem markov_vieta_c_lt_of_lt {a b c : ℕ} (h : IsMarkovTriple a b c)
    (hab : a ≤ b) (hbc : b < c) : 3 * a * b - c < c := by
  have hlt : c < 3 * a * b := by
    have := markov_lt_three_mul h.symm_ac
    linarith
  by_contra hge
  push Not at hge
  rcases h with ⟨ha, hb, hc, heq⟩
  set c' := 3 * a * b - c
  have hcc' : c * c' = a ^ 2 + b ^ 2 := by
    have hsum : c' + c = 3 * a * b := Nat.sub_add_cancel hlt.le
    zify at heq hsum ⊢
    nlinarith
  have hc2 : c ^ 2 ≤ a ^ 2 + b ^ 2 := by nlinarith
  have hsum4 : 3 * a * b * c ≤ 4 * b ^ 2 := by nlinarith
  have h3a : 3 * a * b * (b + 1) ≤ 4 * b ^ 2 := by nlinarith
  have ha1 : a = 1 := by nlinarith
  rw [ha1] at hc2
  nlinarith

/-- **Strict descent** for non-singular Markov triples `a < b < c`: the Vieta move on the largest
entry `c` produces `c' = 3 a b - c` satisfying `0 < c' < b` (hence strictly smaller than `c`). -/
theorem markov_strict_descent {a b c : ℕ} (h : IsMarkovTriple a b c)
    (hab : a < b) (hbc : b < c) : 0 < 3 * a * b - c ∧ 3 * a * b - c < b := by
  have hc'_triple : IsMarkovTriple a b (3 * a * b - c) := markov_vieta_c h
  have hpos : 0 < 3 * a * b - c := hc'_triple.2.2.1
  have hlt_c : 3 * a * b - c < c := markov_vieta_c_lt_of_lt h hab.le hbc
  refine ⟨hpos, ?_⟩
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt_b
  · have hcop : Nat.Coprime b (3 * a * b - c) := markov_coprime_bc hc'_triple
    rw [← heq, Nat.coprime_self] at hcop
    have ha : 0 < a := h.1
    omega
  · have hback := markov_vieta_c_lt_of_lt hc'_triple hab.le hlt_b
    have hinv : 3 * a * b - (3 * a * b - c) = c := by
      have := markov_vieta_a_invol h.symm_ac
      have hmul : 3 * b * a = 3 * a * b := by ring
      rw [hmul] at this
      exact this
    rw [hinv] at hback
    omega

/-- **Strict ascent** on the middle coordinate for `a < b < c`: `3 a c - b > c`. -/
theorem markov_ascent_b {a b c : ℕ} (h : IsMarkovTriple a b c)
    (hbc : b < c) : c < 3 * a * c - b := by
  have hlt : b < 3 * a * c := markov_lt_three_mul h.symm_ab
  rcases h with ⟨ha, hb, hc, heq⟩
  set b' := 3 * a * c - b
  have hbb' : b * b' = a ^ 2 + c ^ 2 := by
    have hsum : b' + b = 3 * a * c := Nat.sub_add_cancel hlt.le
    zify at heq hsum ⊢
    nlinarith
  nlinarith

/-- **Strict ascent** on the smallest coordinate for `a < b < c`: `3 b c - a > c`. -/
theorem markov_ascent_a {a b c : ℕ} (h : IsMarkovTriple a b c)
    (hac : a < c) : c < 3 * b * c - a := by
  have hlt : a < 3 * b * c := markov_lt_three_mul h
  rcases h with ⟨ha, hb, hc, heq⟩
  set a' := 3 * b * c - a
  have haa' : a * a' = b ^ 2 + c ^ 2 := by
    have hsum : a' + a = 3 * b * c := Nat.sub_add_cancel hlt.le
    zify at heq hsum ⊢
    nlinarith
  nlinarith

/-- Inductive characterization of triples generated from `(1, 1, 1)` by Vieta moves and
coordinate permutations. -/
inductive MarkovReachable : ℕ → ℕ → ℕ → Prop
  | base : MarkovReachable 1 1 1
  | vieta_a {a b c : ℕ} : MarkovReachable a b c → MarkovReachable (3 * b * c - a) b c
  | swap_ab {a b c : ℕ} : MarkovReachable a b c → MarkovReachable b a c
  | swap_bc {a b c : ℕ} : MarkovReachable a b c → MarkovReachable a c b

lemma MarkovReachable.swap_ac {a b c : ℕ} (h : MarkovReachable a b c) :
    MarkovReachable c b a :=
  h.swap_ab.swap_bc.swap_ab

lemma MarkovReachable.vieta_c {a b c : ℕ} (h : MarkovReachable a b c) :
    MarkovReachable a b (3 * a * b - c) := by
  have := (h.swap_ac).vieta_a
  have hmul : 3 * b * a = 3 * a * b := by ring
  rw [hmul] at this
  exact this.swap_ac

lemma MarkovReachable.isMarkovTriple {a b c : ℕ} (h : MarkovReachable a b c) :
    IsMarkovTriple a b c := by
  induction h with
  | base => exact isMarkovTriple_one_one_one
  | vieta_a _ ih => exact markov_vieta_a ih
  | swap_ab _ ih => exact ih.symm_ab
  | swap_bc _ ih => exact ih.symm_bc

/-- **Markov's Tree Theorem (Completeness & Soundness)**: a triple `(a, b, c)` of natural numbers
is a positive solution of `a² + b² + c² = 3 a b c` if and only if it is reachable from `(1, 1, 1)`
by a finite sequence of Vieta moves and permutations. -/
theorem markov_tree_complete (a b c : ℕ) :
    IsMarkovTriple a b c ↔ MarkovReachable a b c := by
  constructor
  · intro h
    suffices ∀ s a b c : ℕ, a + b + c = s → IsMarkovTriple a b c → MarkovReachable a b c by
      exact this (a + b + c) a b c rfl h
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b c hs h
      suffices ∀ x y z : ℕ, x + y + z = s → x ≤ y → y ≤ z →
          IsMarkovTriple x y z → MarkovReachable x y z by
        rcases le_total a b with hab | hba
        · rcases le_total b c with hbc | hcb
          · exact this a b c hs hab hbc h
          · rcases le_total a c with hac | hca
            · exact (this a c b (by omega) hac hcb h.symm_bc).swap_bc
            · exact (this c a b (by omega) hca hab h.symm_bc.symm_ab).swap_ab.swap_bc
        · rcases le_total a c with hac | hca
          · exact (this b a c (by omega) hba hac h.symm_ab).swap_ab
          · rcases le_total b c with hbc | hcb
            · exact (this b c a (by omega) hbc hca h.symm_ab.symm_bc).swap_bc.swap_ab
            · exact (this c b a (by omega) hcb hba h.symm_ac).swap_ac
      intro x y z hxyz hxy hyz htr
      by_cases hrep : x = y ∨ y = z ∨ x = z
      · rcases markov_singular_classification htr hrep with
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact MarkovReachable.base
        · exact MarkovReachable.vieta_c MarkovReachable.base
        · exact (MarkovReachable.vieta_c MarkovReachable.base).swap_bc
        · exact (MarkovReachable.vieta_c MarkovReachable.base).swap_ac
      · push Not at hrep
        have hyz_lt : y < z := lt_of_le_of_ne hyz hrep.2.1
        have hdesc : 3 * x * y - z < z := markov_vieta_c_lt_of_lt htr hxy hyz_lt
        have htr' : IsMarkovTriple x y (3 * x * y - z) := markov_vieta_c htr
        have hreach' : MarkovReachable x y (3 * x * y - z) :=
          ih (x + y + (3 * x * y - z)) (by omega) x y (3 * x * y - z) rfl htr'
        have hinv : 3 * x * y - (3 * x * y - z) = z := by
          have := markov_vieta_a_invol htr.symm_ac
          have hmul : 3 * y * x = 3 * x * y := by ring
          rw [hmul] at this
          exact this
        simpa [hinv] using hreach'.vieta_c
  · exact MarkovReachable.isMarkovTriple

/-! ### Part 2: Infinitude of Markov Numbers (Fibonacci and Pell Families) -/

/-- Auxiliary identity for odd-indexed Fibonacci numbers: `F_{2k+5} + F_{2k+1} = 3 F_{2k+3}`. -/
lemma fib_odd_recurrence (k : ℕ) :
    Nat.fib (2 * k + 5) + Nat.fib (2 * k + 1) = 3 * Nat.fib (2 * k + 3) := by
  have h1 : Nat.fib (2 * k + 5) = Nat.fib (2 * k + 3) + Nat.fib (2 * k + 4) := Nat.fib_add_two
  have h2 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := Nat.fib_add_two
  have h3 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := Nat.fib_add_two
  omega

/-- **Fibonacci family of Markov triples**: for every `k : ℕ`, `(1, F_{2k+1}, F_{2k+3})` is a
Markov triple (producing Markov numbers `1, 2, 5, 13, 34, 89, 233, …`). -/
theorem markov_fib_family (k : ℕ) :
    IsMarkovTriple 1 (Nat.fib (2 * k + 1)) (Nat.fib (2 * k + 3)) := by
  induction k with
  | zero =>
    exact ⟨by decide, by decide, by decide, by decide⟩
  | succ k ih =>
    have hv := markov_vieta_b ih
    have hrec := fib_odd_recurrence k
    have hsub : 3 * 1 * Nat.fib (2 * k + 3) - Nat.fib (2 * k + 1) = Nat.fib (2 * k + 5) := by
      omega
    rw [hsub] at hv
    have hidx1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have hidx2 : 2 * (k + 1) + 3 = 2 * k + 5 := by omega
    rw [hidx1, hidx2]
    exact hv.symm_bc

/-- The Pell sequence: `P₀ = 0`, `P₁ = 1`, `P_{n+2} = 2 P_{n+1} + P_n`. -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

lemma pell_odd_recurrence (k : ℕ) :
    pell (2 * k + 5) + pell (2 * k + 1) = 6 * pell (2 * k + 3) := by
  have h1 : pell (2 * k + 5) = 2 * pell (2 * k + 4) + pell (2 * k + 3) := rfl
  have h2 : pell (2 * k + 4) = 2 * pell (2 * k + 3) + pell (2 * k + 2) := rfl
  have h3 : pell (2 * k + 3) = 2 * pell (2 * k + 2) + pell (2 * k + 1) := rfl
  omega

/-- **Pell family of Markov triples**: for every `k : ℕ`, `(2, P_{2k+1}, P_{2k+3})` is a
Markov triple (producing Markov numbers `5, 29, 169, 985, …`). -/
theorem markov_pell_family (k : ℕ) :
    IsMarkovTriple 2 (pell (2 * k + 1)) (pell (2 * k + 3)) := by
  induction k with
  | zero =>
    exact ⟨by decide, by decide, by decide, by decide⟩
  | succ k ih =>
    have hv := markov_vieta_b ih
    have hrec := pell_odd_recurrence k
    have hsub : 3 * 2 * pell (2 * k + 3) - pell (2 * k + 1) = pell (2 * k + 5) := by
      omega
    rw [hsub] at hv
    have hidx1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have hidx2 : 2 * (k + 1) + 3 = 2 * k + 5 := by omega
    rw [hidx1, hidx2]
    exact hv.symm_bc

/-- **Infinitude of Markov numbers**: there are infinitely many positive integers appearing in
Markov triples. -/
theorem infinite_markov_numbers :
    Set.Infinite {m : ℕ | ∃ a b : ℕ, IsMarkovTriple a b m} := by
  refine Set.infinite_of_injective_forall_mem (f := fun k => Nat.fib (2 * k + 3)) ?_ ?_
  · intro i j hij
    have hmono : StrictMono (fun k => Nat.fib (2 * k + 3)) := by
      refine strictMono_nat_of_lt_succ fun k => ?_
      have hidx : 2 * (k + 1) + 3 = (2 * k + 3) + 2 := by omega
      rw [hidx]
      have h1 : Nat.fib ((2 * k + 3) + 2) = Nat.fib (2 * k + 3) + Nat.fib (2 * k + 4) :=
        Nat.fib_add_two
      have hpos : 0 < Nat.fib (2 * k + 4) := Nat.fib_pos.mpr (by omega)
      omega
    exact hmono.injective hij
  · intro k
    exact ⟨1, Nat.fib (2 * k + 1), markov_fib_family k⟩

/-! ### Part 3: Indefinite Binary Quadratic Forms, `GL₂(ℤ)`-Invariance, and Markov Forms -/

/-- A real binary quadratic form `f(x, y) = a x² + b x y + c y²`.
In Markov's 1879 notation `(a, b, c) = a x² + 2 b x y + c y²`, the Gauss determinant is
`D = b_Markov² - a c = (b² - 4 a c) / 4 = Δ / 4`. -/
structure BinQuadForm where
  a : ℝ
  b : ℝ
  c : ℝ

/-- Evaluation of `f(x, y) = a x² + b x y + c y²`. -/
def BinQuadForm.eval (f : BinQuadForm) (x y : ℝ) : ℝ :=
  f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2

/-- Modern discriminant `Δ(f) = b² - 4 a c`. -/
def BinQuadForm.disc (f : BinQuadForm) : ℝ :=
  f.b ^ 2 - 4 * f.a * f.c

/-- Markov's Gauss determinant `D(f) = Δ(f) / 4`. -/
noncomputable def BinQuadForm.gaussDet (f : BinQuadForm) : ℝ :=
  f.disc / 4

/-- Negation of a binary quadratic form. -/
def BinQuadForm.neg (f : BinQuadForm) : BinQuadForm :=
  ⟨-f.a, -f.b, -f.c⟩

/-- The arithmetic infimum `M(f) = inf_{(x, y) ∈ ℤ² \ {(0, 0)}} |f(x, y)|`. -/
noncomputable def BinQuadForm.infAbs (f : BinQuadForm) : ℝ :=
  sInf {r : ℝ | ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ r = |f.eval x y|}

lemma BinQuadForm.infAbs_le (f : BinQuadForm) (x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    f.infAbs ≤ |f.eval x y| := by
  refine csInf_le ⟨0, ?_⟩ ⟨x, y, hxy, rfl⟩
  rintro r ⟨u, v, -, rfl⟩
  exact abs_nonneg _

lemma BinQuadForm.infAbs_nonneg (f : BinQuadForm) : 0 ≤ f.infAbs := by
  refine le_csInf ⟨|f.eval (1 : ℤ) (0 : ℤ)|, 1, 0, Or.inl one_ne_zero, rfl⟩ ?_
  rintro r ⟨u, v, -, rfl⟩
  exact abs_nonneg _

lemma BinQuadForm.neg_eval (f : BinQuadForm) (x y : ℝ) :
    f.neg.eval x y = -f.eval x y := by
  simp only [BinQuadForm.neg, BinQuadForm.eval]
  ring

lemma BinQuadForm.neg_disc (f : BinQuadForm) : f.neg.disc = f.disc := by
  simp [BinQuadForm.neg, BinQuadForm.disc]

lemma BinQuadForm.neg_infAbs (f : BinQuadForm) : f.neg.infAbs = f.infAbs := by
  unfold BinQuadForm.infAbs
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, BinQuadForm.neg_eval, abs_neg]

/-- Action of an integer `2 × 2` matrix `M` on a binary quadratic form by linear substitution
`(x, y) ↦ M (x, y)ᵀ`. -/
def BinQuadForm.transform (f : BinQuadForm) (M : Matrix (Fin 2) (Fin 2) ℤ) : BinQuadForm :=
  ⟨f.eval (M 0 0) (M 1 0),
   2 * f.a * M 0 0 * M 0 1 + f.b * (M 0 0 * M 1 1 + M 0 1 * M 1 0) + 2 * f.c * M 1 0 * M 1 1,
   f.eval (M 0 1) (M 1 1)⟩

theorem BinQuadForm.transform_eval (f : BinQuadForm) (M : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℝ) :
    (f.transform M).eval x y =
      f.eval ((M 0 0 : ℝ) * x + (M 0 1 : ℝ) * y) ((M 1 0 : ℝ) * x + (M 1 1 : ℝ) * y) := by
  simp only [BinQuadForm.transform, BinQuadForm.eval]
  ring

/-- Discriminant scaling under a `2 × 2` integer transformation:
`Δ(f ∘ M) = (det M)² Δ(f)`. -/
theorem BinQuadForm.transform_disc (f : BinQuadForm) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (f.transform M).disc = (M.det : ℝ) ^ 2 * f.disc := by
  simp only [BinQuadForm.transform, BinQuadForm.disc, BinQuadForm.eval, Matrix.det_fin_two]
  push_cast
  ring

/-- **`GL₂(ℤ)`-invariance of the discriminant** (in particular `SL₂(ℤ)`-invariance when
`M.det = 1`): if `M.det = 1 ∨ M.det = -1`, then `(f.transform M).disc = f.disc`. -/
theorem transform_disc_unimodular (f : BinQuadForm) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : M.det = 1 ∨ M.det = -1) : (f.transform M).disc = f.disc := by
  rw [f.transform_disc]
  rcases hM with h1 | h1 <;> simp [h1]

/-- **`GL₂(ℤ)`-invariance of the arithmetic infimum** `M(f)`: unimodular substitutions
`α δ - β γ = ± 1` (Markov p. 389) preserve `inf_{(x,y) ≠ (0,0)} |f(x, y)|`. -/
theorem transform_infAbs_unimodular (f : BinQuadForm) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : M.det = 1 ∨ M.det = -1) : (f.transform M).infAbs = f.infAbs := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 ∨ M 0 0 * M 1 1 - M 0 1 * M 1 0 = -1 := by
    simpa [Matrix.det_fin_two] using hM
  unfold BinQuadForm.infAbs
  congr 1
  ext r
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    refine ⟨M 0 0 * x + M 0 1 * y, M 1 0 * x + M 1 1 * y, ?_, ?_⟩
    · by_contra h0
      push Not at h0
      rcases h0 with ⟨h1, h2⟩
      have hx0 : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * x = 0 := by
        calc (M 0 0 * M 1 1 - M 0 1 * M 1 0) * x
            = M 1 1 * (M 0 0 * x + M 0 1 * y) - M 0 1 * (M 1 0 * x + M 1 1 * y) := by ring
          _ = M 1 1 * 0 - M 0 1 * 0 := by rw [h1, h2]
          _ = 0 := by ring
      have hy0 : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * y = 0 := by
        calc (M 0 0 * M 1 1 - M 0 1 * M 1 0) * y
            = M 0 0 * (M 1 0 * x + M 1 1 * y) - M 1 0 * (M 0 0 * x + M 0 1 * y) := by ring
          _ = M 0 0 * 0 - M 1 0 * 0 := by rw [h1, h2]
          _ = 0 := by ring
      rcases hdet with hd | hd <;> rw [hd] at hx0 hy0 <;> rcases hxy with hx | hy <;> omega
    · rw [f.transform_eval]
      push_cast
      rfl
  · rintro ⟨u, v, huv, rfl⟩
    set s : ℤ := M 0 0 * M 1 1 - M 0 1 * M 1 0
    have hs2 : s * s = 1 := by rcases hdet with hd | hd <;> simp [s, hd]
    refine ⟨s * (M 1 1 * u - M 0 1 * v), s * (-M 1 0 * u + M 0 0 * v), ?_, ?_⟩
    · by_contra h0
      push Not at h0
      rcases h0 with ⟨h1, h2⟩
      have hu' : s * s * u = 0 := by
        calc s * s * u
            = M 0 0 * (s * (M 1 1 * u - M 0 1 * v)) +
                M 0 1 * (s * (-M 1 0 * u + M 0 0 * v)) := by simp only [s]; ring
          _ = M 0 0 * 0 + M 0 1 * 0 := by rw [h1, h2]
          _ = 0 := by ring
      have hv' : s * s * v = 0 := by
        calc s * s * v
            = M 1 0 * (s * (M 1 1 * u - M 0 1 * v)) +
                M 1 1 * (s * (-M 1 0 * u + M 0 0 * v)) := by simp only [s]; ring
          _ = M 1 0 * 0 + M 1 1 * 0 := by rw [h1, h2]
          _ = 0 := by ring
      rw [hs2, one_mul] at hu' hv'
      rcases huv with hu0 | hv0 <;> contradiction
    · rw [f.transform_eval]
      have h1z : M 0 0 * (s * (M 1 1 * u - M 0 1 * v)) +
          M 0 1 * (s * (-M 1 0 * u + M 0 0 * v)) = u := by
        calc M 0 0 * (s * (M 1 1 * u - M 0 1 * v)) +
              M 0 1 * (s * (-M 1 0 * u + M 0 0 * v))
            = (s * s) * u := by simp only [s]; ring
          _ = 1 * u := by rw [hs2]
          _ = u := one_mul u
      have h2z : M 1 0 * (s * (M 1 1 * u - M 0 1 * v)) +
          M 1 1 * (s * (-M 1 0 * u + M 0 0 * v)) = v := by
        calc M 1 0 * (s * (M 1 1 * u - M 0 1 * v)) +
              M 1 1 * (s * (-M 1 0 * u + M 0 0 * v))
            = (s * s) * v := by simp only [s]; ring
          _ = 1 * v := by rw [hs2]
          _ = v := one_mul v
      have h1 : (M 0 0 : ℝ) * ((s * (M 1 1 * u - M 0 1 * v) : ℤ) : ℝ) +
          (M 0 1 : ℝ) * ((s * (-M 1 0 * u + M 0 0 * v) : ℤ) : ℝ) = (u : ℝ) := by
        exact_mod_cast h1z
      have h2 : (M 1 0 : ℝ) * ((s * (M 1 1 * u - M 0 1 * v) : ℤ) : ℝ) +
          (M 1 1 : ℝ) * ((s * (-M 1 0 * u + M 0 0 * v) : ℤ) : ℝ) = (v : ℝ) := by
        exact_mod_cast h2z
      rw [h1, h2]

/-! #### Construction of Markov Forms from Markov Triples -/

/-- For any Markov triple `(m₁, m₂, m)`, there exist unique `k, l : ℕ` with `k < m`,
`m₁ * k ≡ m₂ [MOD m]`, and `k² + 1 = l * m`. -/
theorem markov_kl_existsUnique {m₁ m₂ m : ℕ} (h : IsMarkovTriple m₁ m₂ m) :
    ∃! p : ℕ × ℕ, p.1 < m ∧ m₁ * p.1 ≡ m₂ [MOD m] ∧ p.1 ^ 2 + 1 = p.2 * m := by
  have hcop : Nat.Coprime m₁ m := markov_coprime_ac h
  rcases h with ⟨hm₁, hm₂, hm, heq⟩
  have hbez : (1 : ℤ) = (m₁ : ℤ) * Int.gcdA (m₁ : ℤ) (m : ℤ) +
      (m : ℤ) * Int.gcdB (m₁ : ℤ) (m : ℤ) := by
    have hg := Int.gcd_eq_gcd_ab (m₁ : ℤ) (m : ℤ)
    have hg1 : Int.gcd (m₁ : ℤ) (m : ℤ) = 1 := by
      simpa [Int.gcd] using hcop
    rw [hg1] at hg
    simpa using hg
  set u : ℤ := Int.gcdA (m₁ : ℤ) (m : ℤ)
  set k_int : ℤ := (m₂ * u) % (m : ℤ)
  have hm_zpos : (0 : ℤ) < (m : ℤ) := by omega
  have hk_nonneg : 0 ≤ k_int := Int.emod_nonneg (m₂ * u) (by omega)
  have hk_lt_z : k_int < (m : ℤ) := Int.emod_lt_of_pos (m₂ * u) hm_zpos
  set k : ℕ := k_int.toNat
  have hk_coe : (k : ℤ) = k_int := Int.toNat_of_nonneg hk_nonneg
  have hk_lt : k < m := by omega
  have hcong_z : (m : ℤ) ∣ ((m₁ : ℤ) * (k : ℤ) - (m₂ : ℤ)) := by
    have hmod : (m : ℤ) ∣ (k_int - (m₂ : ℤ) * u) := by
      refine ⟨-((m₂ * u) / (m : ℤ)), ?_⟩
      have hdiv := Int.emod_add_mul_ediv (m₂ * u) (m : ℤ)
      linarith
    have h1 : (m : ℤ) ∣ ((m₁ : ℤ) * (k_int - (m₂ : ℤ) * u)) := dvd_mul_of_dvd_right hmod _
    have h2 : (m₁ : ℤ) * ((m₂ : ℤ) * u) - (m₂ : ℤ) =
        -(m : ℤ) * ((m₂ : ℤ) * Int.gcdB (m₁ : ℤ) (m : ℤ)) := by
      have : (m₁ : ℤ) * u - 1 = -(m : ℤ) * Int.gcdB (m₁ : ℤ) (m : ℤ) := by linarith
      nlinarith
    have h3 : (m : ℤ) ∣ ((m₁ : ℤ) * ((m₂ : ℤ) * u) - (m₂ : ℤ)) := by
      rw [h2]; exact ⟨-(m₂ * Int.gcdB (m₁ : ℤ) (m : ℤ)), by ring⟩
    have hsum := dvd_add h1 h3
    rw [hk_coe]
    simpa [show (m₁ : ℤ) * (k_int - (m₂ : ℤ) * u) + ((m₁ : ℤ) * ((m₂ : ℤ) * u) - (m₂ : ℤ)) =
      (m₁ : ℤ) * k_int - (m₂ : ℤ) by ring] using hsum
  have hcong : m₁ * k ≡ m₂ [MOD m] := by
    rw [Nat.ModEq, ← Int.natCast_inj]
    have : ((m₁ * k : ℕ) : ℤ) % (m : ℤ) = ((m₂ : ℕ) : ℤ) % (m : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        (Int.emod_eq_zero_of_dvd (by simpa using hcong_z))
    simpa [Int.natCast_emod] using this
  have hdvd_k2 : m ∣ (k ^ 2 + 1) := by
    have hdvd_sum : m ∣ (m₁ ^ 2 + m₂ ^ 2) := by
      refine ⟨3 * m₁ * m₂ - m, ?_⟩
      have hle : m ≤ 3 * m₁ * m₂ := by
        have : m * m ≤ m * (3 * m₁ * m₂) := by nlinarith
        exact Nat.le_of_mul_le_mul_left this hm
      zify [hle] at heq ⊢
      linarith
    have hmod_sq : m₁ ^ 2 * (k ^ 2 + 1) ≡ m₁ ^ 2 + m₂ ^ 2 [MOD m] := by
      have hsq : (m₁ * k) ^ 2 ≡ m₂ ^ 2 [MOD m] := hcong.pow 2
      have hadd := hsq.add_left (m₁ ^ 2)
      have hring : m₁ ^ 2 + (m₁ * k) ^ 2 = m₁ ^ 2 * (k ^ 2 + 1) := by ring
      simpa [hring] using hadd
    have hdvd_prod : m ∣ m₁ ^ 2 * (k ^ 2 + 1) :=
      (Nat.ModEq.dvd_iff hmod_sq dvd_rfl).mpr hdvd_sum
    exact (hcop.pow_left 2).symm.dvd_of_dvd_mul_left hdvd_prod
  obtain ⟨l, hl⟩ := hdvd_k2
  refine ⟨(k, l), ⟨hk_lt, hcong, by linarith⟩, ?_⟩
  rintro ⟨k', l'⟩ ⟨hk'_lt, hcong', hl'⟩
  have hkk' : k' = k := by
    have h1 : m₁ * k' ≡ m₁ * k [MOD m] := hcong'.trans hcong.symm
    have h2 : k' ≡ k [MOD m] := Nat.ModEq.cancel_left_of_coprime hcop.symm h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt hk'_lt, Nat.mod_eq_of_lt hk_lt] at h2
    exact h2
  have hll' : l' = l := by
    subst hkk'
    have : l' * m = l * m := by linarith
    exact Nat.eq_of_mul_eq_mul_right hm this
  exact Prod.ext hkk' hll'

/-- The **Markov binary quadratic form** associated to `(m, k, l)`:
`f_m(x, y) = m x² + (3 m - 2 k) x y + (l - 3 k) y²`. -/
def markovForm (m k l : ℤ) : BinQuadForm :=
  ⟨m, 3 * m - 2 * k, l - 3 * k⟩

/-- **Exact discriminant of the Markov form**: whenever `k² + 1 = l m`,
`Δ(f_m) = (3 m - 2 k)² - 4 m (l - 3 k) = 9 m² - 4`. -/
theorem markovForm_disc {m k l : ℤ} (hkl : k ^ 2 + 1 = l * m) :
    (markovForm m k l).disc = 9 * (m : ℝ) ^ 2 - 4 := by
  have hkl_r : (k : ℝ) ^ 2 + 1 = (l : ℝ) * (m : ℝ) := by exact_mod_cast hkl
  simp only [markovForm, BinQuadForm.disc]
  nlinarith

/-- The Markov form takes value `m` at `(1, 0)`. -/
theorem markovForm_eval_one_zero (m k l : ℤ) :
    (markovForm m k l).eval 1 0 = m := by
  simp [markovForm, BinQuadForm.eval]

/-- The **Markov spectrum constant** `√(9 - 4 / m²)` for a positive integer `m`. -/
noncomputable def markovConst (m : ℕ) : ℝ :=
  Real.sqrt (9 - 4 / (m : ℝ) ^ 2)

/-- For every `m ≥ 1`, `√5 ≤ √(9 - 4 / m²) < 3`. -/
theorem markovConst_bounds {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt 5 ≤ markovConst m ∧ markovConst m < 3 := by
  have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hdiv_le : 4 / (m : ℝ) ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hdiv_pos : 0 < 4 / (m : ℝ) ^ 2 := by positivity
  constructor
  · exact Real.sqrt_le_sqrt (by linarith)
  · rw [markovConst, Real.sqrt_lt' (by norm_num)]
    linarith

/-- Upper bound on the normalized infimum of any Markov form `f_m`:
`M(f_m) / √Δ(f_m) ≤ 1 / √(9 - 4 / m²)`. -/
theorem markovForm_infAbs_le {m : ℕ} {k l : ℤ} (hm : 1 ≤ m)
    (hkl : k ^ 2 + 1 = l * (m : ℤ)) :
    (markovForm m k l).infAbs / Real.sqrt (markovForm m k l).disc ≤
      1 / markovConst m := by
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hdisc : (markovForm m k l).disc = 9 * (m : ℝ) ^ 2 - 4 := by
    simpa using markovForm_disc hkl
  have hdisc_pos : 0 < (markovForm m k l).disc := by
    rw [hdisc]
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hinf_le : (markovForm m k l).infAbs ≤ (m : ℝ) := by
    calc (markovForm m k l).infAbs
        ≤ |(markovForm m k l).eval ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ)| :=
          (markovForm m k l).infAbs_le 1 0 (Or.inl one_ne_zero)
      _ = |(m : ℝ)| := by simp [markovForm, BinQuadForm.eval]
      _ = (m : ℝ) := abs_of_pos hmr
  have hsqrt_eq : Real.sqrt (9 * (m : ℝ) ^ 2 - 4) = (m : ℝ) * markovConst m := by
    rw [markovConst]
    calc Real.sqrt (9 * (m : ℝ) ^ 2 - 4)
        = Real.sqrt ((m : ℝ) ^ 2 * (9 - 4 / (m : ℝ) ^ 2)) := by congr 1; field_simp
      _ = Real.sqrt ((m : ℝ) ^ 2) * Real.sqrt (9 - 4 / (m : ℝ) ^ 2) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = (m : ℝ) * Real.sqrt (9 - 4 / (m : ℝ) ^ 2) := by rw [Real.sqrt_sq hmr.le]
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hdisc_pos) (by
    have := (markovConst_bounds hm).1
    have : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith)]
  rw [hdisc, hsqrt_eq]
  nlinarith [(markovConst_bounds hm).1, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]

/-- The Markov constants `√(9 - 4 / m²)` are **strictly increasing** for `m ≥ 1`. -/
theorem markovConst_strictMono : StrictMonoOn markovConst {m : ℕ | 1 ≤ m} := by
  intro a ha b hb hab
  have har : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbr : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have habr : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have ha2 : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
  have hlt : (a : ℝ) ^ 2 < (b : ℝ) ^ 2 := by nlinarith
  have hdiv : 4 / (b : ℝ) ^ 2 < 4 / (a : ℝ) ^ 2 :=
    div_lt_div_of_pos_left (by norm_num) ha2 hlt
  refine Real.sqrt_lt_sqrt (by
    have : 4 / (a : ℝ) ^ 2 ≤ 4 := by rw [div_le_iff₀ ha2]; nlinarith
    linarith) (by linarith)

/-- The Markov constants `√(9 - 4 / m²)` **converge to the accumulation point `3`** as `m → ∞`
(corresponding to Markov's threshold `2 / 3` for `L_κ = 2 / √(9 - 4/m²)`). -/
theorem markovConst_tendsto_three :
    Tendsto markovConst atTop (𝓝 3) := by
  have hnat : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨n, hn⟩ := exists_nat_gt b
    exact ⟨n, fun m hm => le_trans hn.le (by exact_mod_cast hm)⟩
  have hsq : Tendsto (fun m : ℕ => (m : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnat
  have hdiv : Tendsto (fun m : ℕ => 4 / (m : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hsub : Tendsto (fun m : ℕ => 9 - 4 / (m : ℝ) ^ 2) atTop (𝓝 9) := by
    simpa using tendsto_const_nhds.sub hdiv
  have hsqrt : Tendsto markovConst atTop (𝓝 (Real.sqrt 9)) :=
    (Real.continuous_sqrt.tendsto 9).comp hsub
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [h9] at hsqrt

/-! ### Part 4: Exact Minima of the First Three Markov Forms (`f₀, f₁, f₂`) and
Korkin–Zolotarev / Markov's Fundamental Bound -/

/-- Auxiliary elementary lemma: if `p` is prime and `z² = p * y²` in `ℤ`, then `y = 0 ∧ z = 0`. -/
lemma eq_zero_of_sq_eq_prime_mul_sq {p : ℕ} (hp : Nat.Prime p) {y z : ℤ}
    (h : z ^ 2 = (p : ℤ) * y ^ 2) : y = 0 ∧ z = 0 := by
  suffices ∀ n : ℕ, ∀ y z : ℕ, y + z = n → z ^ 2 = p * y ^ 2 → y = 0 ∧ z = 0 by
    have hnat : z.natAbs ^ 2 = p * y.natAbs ^ 2 := by
      zify
      simpa [sq_abs] using h
    have ⟨hy0, hz0⟩ := this (y.natAbs + z.natAbs) y.natAbs z.natAbs rfl hnat
    exact ⟨Int.natAbs_eq_zero.mp hy0, Int.natAbs_eq_zero.mp hz0⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y z hn heq
    by_cases hyz : y = 0 ∧ z = 0
    · exact hyz
    · have hpz2 : p ∣ z ^ 2 := ⟨y ^ 2, heq⟩
      have hpz : p ∣ z := hp.dvd_of_dvd_pow hpz2
      obtain ⟨z', rfl⟩ := hpz
      have hpy2 : p ∣ y ^ 2 := by
        refine ⟨z' ^ 2, ?_⟩
        have hmul : p * (p * z' ^ 2) = p * y ^ 2 := by nlinarith
        exact (Nat.eq_of_mul_eq_mul_left hp.pos hmul).symm
      have hpy : p ∣ y := hp.dvd_of_dvd_pow hpy2
      obtain ⟨y', rfl⟩ := hpy
      have heq' : z' ^ 2 = p * y' ^ 2 := by
        have : p ^ 2 * z' ^ 2 = p ^ 2 * (p * y' ^ 2) := by nlinarith
        exact Nat.eq_of_mul_eq_mul_left (by positivity [hp.pos]) this
      have hlt : y' + z' < n := by
        have hp2 : 2 ≤ p := hp.two_le
        have hpos : 0 < y' + z' := by
          by_contra h0
          have hy'0 : y' = 0 := by omega
          have hz'0 : z' = 0 := by omega
          apply hyz
          simp [hy'0, hz'0]
        nlinarith
      have ⟨hy'0, hz'0⟩ := ih (y' + z') hlt y' z' rfl heq'
      simp [hy'0, hz'0]

/-- The **golden form** `x² + x y - y²` (equivalent to Markov's `f₀`, `m = 1`). -/
def goldenForm : BinQuadForm := ⟨1, 1, -1⟩

/-- The golden form has discriminant `5`, `|x² + x y - y²| ≥ 1` on `ℤ² \ {(0, 0)}`, and
exact normalized minimum `1 / √5`. -/
theorem goldenForm_exact_minimum :
    goldenForm.disc = 5 ∧
    (∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → (1 : ℝ) ≤ |goldenForm.eval x y|) ∧
    goldenForm.infAbs = 1 ∧
    goldenForm.infAbs / Real.sqrt goldenForm.disc = 1 / Real.sqrt 5 := by
  have hdisc : goldenForm.disc = 5 := by simp [goldenForm, BinQuadForm.disc]; norm_num
  have hge : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → (1 : ℝ) ≤ |goldenForm.eval x y| := by
    intro x y hxy
    have hne : x ^ 2 + x * y - y ^ 2 ≠ 0 := by
      intro h0
      have hsq : (2 * x + y) ^ 2 = (5 : ℕ) * y ^ 2 := by
        push_cast
        linarith
      have ⟨hy0, hz0⟩ := eq_zero_of_sq_eq_prime_mul_sq (by decide : Nat.Prime 5) hsq
      have hx0 : x = 0 := by omega
      rcases hxy with hx | hy <;> contradiction
    have habs : (1 : ℤ) ≤ |x ^ 2 + x * y - y ^ 2| := Int.one_le_abs hne
    have hcast : ((x ^ 2 + x * y - y ^ 2 : ℤ) : ℝ) = goldenForm.eval x y := by
      simp [goldenForm, BinQuadForm.eval]
      ring
    rw [← hcast]
    exact_mod_cast habs
  have hinf : goldenForm.infAbs = 1 := by
    apply le_antisymm
    · calc goldenForm.infAbs
          ≤ |goldenForm.eval ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ)| :=
            goldenForm.infAbs_le 1 0 (Or.inl one_ne_zero)
        _ = 1 := by simp [goldenForm, BinQuadForm.eval]
    · refine le_csInf
        ⟨|goldenForm.eval ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ)|, 1, 0, Or.inl one_ne_zero, rfl⟩ ?_
      rintro r ⟨x, y, hxy, rfl⟩
      exact hge x y hxy
  exact ⟨hdisc, hge, hinf, by rw [hinf, hdisc]⟩

/-- The **silver form** `x² + 2 x y - y²` (equivalent to Markov's `f₁`, `m = 2`). -/
def silverForm : BinQuadForm := ⟨1, 2, -1⟩

/-- The silver form has discriminant `8`, `|x² + 2 x y - y²| ≥ 1` on `ℤ² \ {(0, 0)}`, and
exact normalized minimum `1 / √8` (`= √(D / 2)` in Markov's Gauss determinant `D = Δ / 4`). -/
theorem silverForm_exact_minimum :
    silverForm.disc = 8 ∧
    (∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → (1 : ℝ) ≤ |silverForm.eval x y|) ∧
    silverForm.infAbs = 1 ∧
    silverForm.infAbs / Real.sqrt silverForm.disc = 1 / Real.sqrt 8 := by
  have hdisc : silverForm.disc = 8 := by simp [silverForm, BinQuadForm.disc]; norm_num
  have hge : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → (1 : ℝ) ≤ |silverForm.eval x y| := by
    intro x y hxy
    have hne : x ^ 2 + 2 * x * y - y ^ 2 ≠ 0 := by
      intro h0
      have hsq : (x + y) ^ 2 = (2 : ℕ) * y ^ 2 := by
        push_cast
        linarith
      have ⟨hy0, hz0⟩ := eq_zero_of_sq_eq_prime_mul_sq (by decide : Nat.Prime 2) hsq
      have hx0 : x = 0 := by omega
      rcases hxy with hx | hy <;> contradiction
    have habs : (1 : ℤ) ≤ |x ^ 2 + 2 * x * y - y ^ 2| := Int.one_le_abs hne
    have hcast : ((x ^ 2 + 2 * x * y - y ^ 2 : ℤ) : ℝ) = silverForm.eval x y := by
      simp [silverForm, BinQuadForm.eval]
      ring
    rw [← hcast]
    exact_mod_cast habs
  have hinf : silverForm.infAbs = 1 := by
    apply le_antisymm
    · calc silverForm.infAbs
          ≤ |silverForm.eval ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ)| :=
            silverForm.infAbs_le 1 0 (Or.inl one_ne_zero)
        _ = 1 := by simp [silverForm, BinQuadForm.eval]
    · refine le_csInf
        ⟨|silverForm.eval ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ)|, 1, 0, Or.inl one_ne_zero, rfl⟩ ?_
      rintro r ⟨x, y, hxy, rfl⟩
      exact hge x y hxy
  exact ⟨hdisc, hge, hinf, by rw [hinf, hdisc]⟩

/-- Helper lemma: checking quadratic non-residues modulo `n > 0`. -/
lemma sq_mod_ne_of_forall_fin {n : ℕ} (hn : 0 < n) (z c : ℤ)
    (hc : ∀ r : Fin n, ((r : ℤ) ^ 2) % (n : ℤ) ≠ c) : (z ^ 2) % (n : ℤ) ≠ c := by
  have hmod_nonneg : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by omega)
  have hmod_lt : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z (by omega)
  set r : Fin n := ⟨(z % (n : ℤ)).toNat, by omega⟩
  have hr : (r : ℤ) = z % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hsq : (z ^ 2) % (n : ℤ) = ((r : ℤ) ^ 2) % (n : ℤ) := by
    rw [hr, sq, sq, Int.mul_emod]
  rw [hsq]
  exact hc r

/-- The **third Markov form** `5 x² - 11 x y - 5 y²` (Markov's `f₂`, `m = 5`, p. 381). -/
def markovFormFive : BinQuadForm := ⟨5, -11, -5⟩

/-- Exact minimum of Markov's third form `f₂` (`m = 5`): discriminant `221`,
`|5 x² - 11 x y - 5 y²| ≥ 5` on `ℤ² \ {(0, 0)}` (proved via quadratic non-residues mod `13` and
mod `17`), and exact normalized minimum `5 / √221` (Markov's `√(100 D / 221)` on p. 381). -/
theorem markovFormFive_exact_minimum :
    markovFormFive.disc = 221 ∧
    (∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → (5 : ℝ) ≤ |markovFormFive.eval x y|) ∧
    markovFormFive.infAbs = 5 ∧
    markovFormFive.infAbs / Real.sqrt markovFormFive.disc = 5 / Real.sqrt 221 := by
  have hdisc : markovFormFive.disc = 221 := by simp [markovFormFive, BinQuadForm.disc]; norm_num
  have hge : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → (5 : ℝ) ≤ |markovFormFive.eval x y| := by
    intro x y hxy
    set k : ℤ := 5 * x ^ 2 - 11 * x * y - 5 * y ^ 2
    have hid : (10 * x - 11 * y) ^ 2 - 221 * y ^ 2 = 20 * k := by
      simp only [k]; ring
    have hk5 : 5 ≤ |k| := by
      by_contra hlt
      push Not at hlt
      rw [abs_lt] at hlt
      have hk_range : k = -4 ∨ k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨
          k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk_range with hk | hk | hk | hk | hk | hk | hk | hk | hk
      · have h13 : ((10 * x - 11 * y) ^ 2) % 13 = 11 := by
          have : (10 * x - 11 * y) ^ 2 = 20 * (-4) + 13 * (17 * y ^ 2) := by linarith
          omega
        exact sq_mod_ne_of_forall_fin (by decide : 0 < 13) (10 * x - 11 * y) 11 (by decide) h13
      · have h13 : ((10 * x - 11 * y) ^ 2) % 13 = 5 := by
          have : (10 * x - 11 * y) ^ 2 = 20 * (-3) + 13 * (17 * y ^ 2) := by linarith
          omega
        exact sq_mod_ne_of_forall_fin (by decide : 0 < 13) (10 * x - 11 * y) 5 (by decide) h13
      · have h17 : ((10 * x - 11 * y) ^ 2) % 17 = 11 := by
          have : (10 * x - 11 * y) ^ 2 = 20 * (-2) + 17 * (13 * y ^ 2) := by linarith
          omega
        exact sq_mod_ne_of_forall_fin (by decide : 0 < 17) (10 * x - 11 * y) 11 (by decide) h17
      · have h13 : ((10 * x - 11 * y) ^ 2) % 13 = 6 := by
          have : (10 * x - 11 * y) ^ 2 = 20 * (-1) + 13 * (17 * y ^ 2) := by linarith
          omega
        exact sq_mod_ne_of_forall_fin (by decide : 0 < 13) (10 * x - 11 * y) 6 (by decide) h13
      · rw [hk] at hid
        have hsq : (10 * x - 11 * y) ^ 2 = 221 * y ^ 2 := by linarith
        have hnat : (10 * x - 11 * y).natAbs ^ 2 = 221 * y.natAbs ^ 2 := by
          zify; simpa [sq_abs] using hsq
        have h221 : ∀ n a b : ℕ, a + b = n → a ^ 2 = 221 * b ^ 2 → a = 0 ∧ b = 0 := by
          intro n
          induction n using Nat.strong_induction_on with
          | h n ih =>
            intro a b hab h221eq
            by_cases h0 : a = 0 ∧ b = 0
            · exact h0
            · have h13a2 : 13 ∣ a ^ 2 := ⟨17 * b ^ 2, by linarith⟩
              have h13a : 13 ∣ a := (by decide : Nat.Prime 13).dvd_of_dvd_pow h13a2
              obtain ⟨a', rfl⟩ := h13a
              have h13b2 : 13 ∣ 17 * b ^ 2 := ⟨a' ^ 2, by nlinarith⟩
              have h13b : 13 ∣ b := by
                have h13b2' : 13 ∣ b ^ 2 :=
                  (by decide : Nat.Coprime 13 17).dvd_of_dvd_mul_left h13b2
                exact (by decide : Nat.Prime 13).dvd_of_dvd_pow h13b2'
              obtain ⟨b', rfl⟩ := h13b
              have heq' : a' ^ 2 = 221 * b' ^ 2 := by nlinarith
              have hlt' : a' + b' < n := by
                have hpos : 0 < a' + b' := by
                  by_contra hp0
                  apply h0; constructor <;> omega
                omega
              have ⟨ha'0, hb'0⟩ := ih (a' + b') hlt' a' b' rfl heq'
              simp [ha'0, hb'0]
        have ⟨hz0, hy0⟩ := h221 _ _ _ rfl hnat
        have hy_zero : y = 0 := Int.natAbs_eq_zero.mp hy0
        have hz_zero : 10 * x - 11 * y = 0 := Int.natAbs_eq_zero.mp hz0
        have hx_zero : x = 0 := by omega
        rcases hxy with hx | hy <;> contradiction
      · have h13 : ((10 * x - 11 * y) ^ 2) % 13 = 7 := by
          have : (10 * x - 11 * y) ^ 2 = 20 * 1 + 13 * (17 * y ^ 2) := by linarith
          omega
        exact sq_mod_ne_of_forall_fin (by decide : 0 < 13) (10 * x - 11 * y) 7 (by decide) h13
      · have h17 : ((10 * x - 11 * y) ^ 2) % 17 = 6 := by
          have : (10 * x - 11 * y) ^ 2 = 20 * 2 + 17 * (13 * y ^ 2) := by linarith
          omega
        exact sq_mod_ne_of_forall_fin (by decide : 0 < 17) (10 * x - 11 * y) 6 (by decide) h17
      · have h13 : ((10 * x - 11 * y) ^ 2) % 13 = 8 := by
          have : (10 * x - 11 * y) ^ 2 = 20 * 3 + 13 * (17 * y ^ 2) := by linarith
          omega
        exact sq_mod_ne_of_forall_fin (by decide : 0 < 13) (10 * x - 11 * y) 8 (by decide) h13
      · have h13 : ((10 * x - 11 * y) ^ 2) % 13 = 2 := by
          have : (10 * x - 11 * y) ^ 2 = 20 * 4 + 13 * (17 * y ^ 2) := by linarith
          omega
        exact sq_mod_ne_of_forall_fin (by decide : 0 < 13) (10 * x - 11 * y) 2 (by decide) h13
    have hcast : (k : ℝ) = markovFormFive.eval x y := by
      simp only [k, markovFormFive, BinQuadForm.eval]
      push_cast; ring
    rw [← hcast]
    exact_mod_cast hk5
  have hinf : markovFormFive.infAbs = 5 := by
    apply le_antisymm
    · calc markovFormFive.infAbs
          ≤ |markovFormFive.eval ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ)| :=
            markovFormFive.infAbs_le 1 0 (Or.inl one_ne_zero)
        _ = 5 := by simp [markovFormFive, BinQuadForm.eval]
    · refine le_csInf
        ⟨|markovFormFive.eval ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ)|, 1, 0, Or.inl one_ne_zero, rfl⟩ ?_
      rintro r ⟨x, y, hxy, rfl⟩
      exact hge x y hxy
  exact ⟨hdisc, hge, hinf, by rw [hinf, hdisc]⟩

/-- Core algebraic contradiction in Korkin–Zolotarev / Markov's bound: no reduced triple
`(A, B, C)` with `M ≤ A < 2 M`, `0 ≤ B ≤ A`, `|C| ≥ M`, `|A - B + C| ≥ M`, and
`0 < B² - 4 A C < 5 M²` exists. -/
lemma kz_final_contradiction {M Δ A B C : ℝ} (hM : 0 < M) (hΔ : 0 < Δ)
    (hΔ_lt : Δ < 5 * M ^ 2) (hA_ge : M ≤ A) (hA_lt : A < 2 * M)
    (hB_nonneg : 0 ≤ B) (hB_le : B ≤ A) (hdisc : B ^ 2 - 4 * A * C = Δ)
    (hC_abs : M ≤ |C|) (h1m1 : M ≤ |A - B + C|) : False := by
  have hC_neg : C < 0 := by
    by_contra hC_nonneg
    push Not at hC_nonneg
    have hC_ge : M ≤ C := by rwa [abs_of_nonneg hC_nonneg] at hC_abs
    have : 4 * A * M ≤ B ^ 2 - Δ := by nlinarith
    have : B ^ 2 ≤ A ^ 2 := by nlinarith
    nlinarith
  set u := -C
  have hu_ge : M ≤ u := by
    have : |C| = -C := abs_of_neg hC_neg
    linarith
  have hdisc' : B ^ 2 + 4 * A * u = Δ := by linarith
  have hu_lt : u < 2 * M := by nlinarith
  have hBu_lt : B + u < 2 * M := by
    by_contra hge
    push Not at hge
    have hB_ge : 2 * M - u ≤ B := by linarith
    have h2Mu_pos : 0 < 2 * M - u := by linarith
    have hB2 : (2 * M - u) ^ 2 ≤ B ^ 2 := by nlinarith
    have h5M2 : 5 * M ^ 2 ≤ B ^ 2 + 4 * A * u := by nlinarith
    linarith
  have habs_lt : |A - B + C| < M := by
    rw [show A - B + C = A - B - u by ring, abs_lt]
    constructor <;> linarith
  linarith

/-- **Korkin–Zolotarev / Markov fundamental bound** (p. 381): for every indefinite binary
quadratic form `f(x, y) = a x² + b x y + c y²` with positive discriminant `Δ = b² - 4 a c > 0`,
`inf_{(x, y) ∈ ℤ² \ {(0, 0)}} |f(x, y)| ≤ √(Δ / 5)` (equivalently `≤ √(4 D / 5)` where
`D = Δ / 4`). -/
theorem korkin_zolotarev_markov_bound (f : BinQuadForm) (hΔ : 0 < f.disc) :
    f.infAbs ≤ Real.sqrt (f.disc / 5) := by
  by_contra hgt
  push Not at hgt
  set M := f.infAbs
  set Δ := f.disc
  have hM_pos : 0 < M := lt_of_le_of_lt (Real.sqrt_nonneg _) hgt
  have hΔ_lt : Δ < 5 * M ^ 2 := by
    have hsq : Real.sqrt (Δ / 5) ^ 2 < M ^ 2 := by nlinarith [Real.sqrt_nonneg (Δ / 5)]
    rw [Real.sq_sqrt (by linarith)] at hsq
    linarith
  have hne_set : {r : ℝ | ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ r = |f.eval x y|}.Nonempty :=
    ⟨|f.eval ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ)|, 1, 0, Or.inl one_ne_zero, rfl⟩
  have hlt_2M : M < 2 * M := by linarith
  obtain ⟨r, ⟨x₀, y₀, hxy₀, rfl⟩, hr_lt⟩ := (csInf_lt_iff ⟨0, by
    rintro _ ⟨_, _, -, rfl⟩; exact abs_nonneg _⟩ hne_set).mp hlt_2M
  set d : ℕ := Int.gcd x₀ y₀
  have hd_pos : 0 < d := by
    rcases hxy₀ with hx0 | hy0
    · exact Int.gcd_pos_of_ne_zero_left y₀ hx0
    · exact Int.gcd_pos_of_ne_zero_right x₀ hy0
  have hdx : (d : ℤ) ∣ x₀ := Int.gcd_dvd_left x₀ y₀
  have hdy : (d : ℤ) ∣ y₀ := Int.gcd_dvd_right x₀ y₀
  obtain ⟨x₁, hx₁⟩ := hdx
  obtain ⟨y₁, hy₁⟩ := hdy
  have hxy₁ : x₁ ≠ 0 ∨ y₁ ≠ 0 := by
    rcases hxy₀ with hx0 | hy0
    · left; intro h; rw [h, mul_zero] at hx₁; exact hx0 hx₁
    · right; intro h; rw [h, mul_zero] at hy₁; exact hy0 hy₁
  have hgcd₁ : Int.gcd x₁ y₁ = 1 := by
    have hmul : Int.gcd ((d : ℤ) * x₁) ((d : ℤ) * y₁) = d * Int.gcd x₁ y₁ := by
      simp [Int.gcd, Int.natAbs_mul, Nat.gcd_mul_left]
    rw [← hx₁, ← hy₁] at hmul
    have : d * 1 = d * Int.gcd x₁ y₁ := by simpa [d] using hmul
    exact (Nat.eq_of_mul_eq_mul_left hd_pos this).symm
  have hscale : f.eval x₀ y₀ = ((d : ℝ) ^ 2) * f.eval x₁ y₁ := by
    rw [hx₁, hy₁]
    simp only [BinQuadForm.eval]
    push_cast
    ring
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    nlinarith
  have hval₁_lt : |f.eval x₁ y₁| < 2 * M := by
    have habs : |f.eval x₀ y₀| = (d : ℝ) ^ 2 * |f.eval x₁ y₁| := by
      rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (f.eval x₁ y₁)]
  set u := Int.gcdA x₁ y₁
  set v := Int.gcdB x₁ y₁
  have hbez : x₁ * u + y₁ * v = 1 := by
    have hg := Int.gcd_eq_gcd_ab x₁ y₁
    rw [hgcd₁] at hg
    simpa [u, v] using hg.symm
  let T₁ : Matrix (Fin 2) (Fin 2) ℤ := !![x₁, -v; y₁, u]
  have hdet₁ : T₁.det = 1 := by
    simp [T₁, Matrix.det_fin_two]
    linarith
  let g₁ := f.transform T₁
  have hg₁_disc : g₁.disc = Δ := transform_disc_unimodular f T₁ (Or.inl hdet₁)
  have hg₁_inf : g₁.infAbs = M := transform_infAbs_unimodular f T₁ (Or.inl hdet₁)
  have hg₁_a : g₁.a = f.eval x₁ y₁ := by simp [g₁, BinQuadForm.transform, T₁]
  let g₂ := if g₁.a < 0 then g₁.neg else g₁
  have hg₂_disc : g₂.disc = Δ := by
    dsimp [g₂]; split_ifs <;> simp [BinQuadForm.neg_disc, hg₁_disc]
  have hg₂_inf : g₂.infAbs = M := by
    dsimp [g₂]; split_ifs <;> simp [BinQuadForm.neg_infAbs, hg₁_inf]
  have hg₂_a_eq : g₂.a = |f.eval x₁ y₁| := by
    dsimp [g₂]
    split_ifs with hlt
    · simp only [BinQuadForm.neg, hg₁_a] at hlt ⊢
      exact (abs_of_neg hlt).symm
    · push Not at hlt
      simp only [hg₁_a] at hlt ⊢
      exact (abs_of_nonneg hlt).symm
  have hA_ge : M ≤ g₂.a := by
    rw [hg₂_a_eq]
    exact f.infAbs_le x₁ y₁ hxy₁
  have hA_lt : g₂.a < 2 * M := by rwa [hg₂_a_eq]
  have hA_pos : 0 < g₂.a := lt_of_lt_of_le hM_pos hA_ge
  set k : ℤ := -⌊g₂.b / (2 * g₂.a) + 1 / 2⌋
  let T₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, k; 0, 1]
  have hdet₂ : T₂.det = 1 := by simp [T₂, Matrix.det_fin_two]
  let g₃ := g₂.transform T₂
  have hg₃_disc : g₃.disc = Δ := by rw [transform_disc_unimodular g₂ T₂ (Or.inl hdet₂), hg₂_disc]
  have hg₃_inf : g₃.infAbs = M := by rw [transform_infAbs_unimodular g₂ T₂ (Or.inl hdet₂), hg₂_inf]
  have hg₃_a : g₃.a = g₂.a := by simp [g₃, BinQuadForm.transform, BinQuadForm.eval, T₂]
  have hg₃_b : g₃.b = 2 * g₂.a * (k : ℝ) + g₂.b := by
    simp [g₃, BinQuadForm.transform, T₂]
  have hg₃_b_bound : |g₃.b| ≤ g₂.a := by
    have hfl1 : (⌊g₂.b / (2 * g₂.a) + 1 / 2⌋ : ℝ) ≤ g₂.b / (2 * g₂.a) + 1 / 2 := Int.floor_le _
    have hfl2 : g₂.b / (2 * g₂.a) + 1 / 2 < (⌊g₂.b / (2 * g₂.a) + 1 / 2⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hk_eq : (k : ℝ) = -(⌊g₂.b / (2 * g₂.a) + 1 / 2⌋ : ℝ) := by simp [k]
    have hdiv_le : |g₂.b / (2 * g₂.a) + (k : ℝ)| ≤ 1 / 2 := by
      rw [abs_le, hk_eq]
      constructor <;> linarith
    have h2a_pos : 0 < 2 * g₂.a := by linarith
    have hmul : |g₃.b| = (2 * g₂.a) * |g₂.b / (2 * g₂.a) + (k : ℝ)| := by
      calc |g₃.b|
          = |(2 * g₂.a) * (g₂.b / (2 * g₂.a) + (k : ℝ))| := by
              congr 1; rw [hg₃_b, mul_add, mul_div_cancel₀ _ h2a_pos.ne']; ring
        _ = |2 * g₂.a| * |g₂.b / (2 * g₂.a) + (k : ℝ)| := abs_mul _ _
        _ = (2 * g₂.a) * |g₂.b / (2 * g₂.a) + (k : ℝ)| := by rw [abs_of_pos h2a_pos]
    rw [hmul]
    nlinarith
  let T₃ : Matrix (Fin 2) (Fin 2) ℤ := if g₃.b < 0 then !![1, 0; 0, -1] else !![1, 0; 0, 1]
  have hdet₃ : T₃.det = 1 ∨ T₃.det = -1 := by
    dsimp [T₃]; split_ifs <;> simp [Matrix.det_fin_two]
  let h := g₃.transform T₃
  have hh_disc : h.disc = Δ := by rw [transform_disc_unimodular g₃ T₃ hdet₃, hg₃_disc]
  have hh_inf : h.infAbs = M := by rw [transform_infAbs_unimodular g₃ T₃ hdet₃, hg₃_inf]
  have hh_a : h.a = g₂.a := by
    dsimp [h, T₃]; split_ifs <;> simp [BinQuadForm.transform, BinQuadForm.eval, hg₃_a]
  have hh_b_nonneg : 0 ≤ h.b := by
    dsimp [h, T₃]; split_ifs with hlt <;> simp [BinQuadForm.transform] <;> linarith
  have hh_b_le : h.b ≤ h.a := by
    rw [hh_a]
    dsimp [h, T₃]
    split_ifs with hlt
    · simp only [BinQuadForm.transform, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one, Int.cast_zero, Int.cast_neg]
      have : |g₃.b| = -g₃.b := abs_of_neg hlt
      linarith
    · push Not at hlt
      simp only [BinQuadForm.transform, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one, Int.cast_zero]
      have : |g₃.b| = g₃.b := abs_of_nonneg hlt
      linarith
  have hC_abs : M ≤ |h.c| := by
    have := h.infAbs_le 0 1 (Or.inr one_ne_zero)
    simpa [hh_inf, BinQuadForm.eval] using this
  have h1m1 : M ≤ |h.a - h.b + h.c| := by
    have := h.infAbs_le 1 (-1) (Or.inl one_ne_zero)
    have hev : h.eval ((1 : ℤ) : ℝ) ((-1 : ℤ) : ℝ) = h.a - h.b + h.c := by
      simp only [BinQuadForm.eval, Int.cast_one, Int.cast_neg]; ring
    rw [hh_inf, hev] at this
    exact this
  exact kz_final_contradiction hM_pos hΔ hΔ_lt (hh_a ▸ hA_ge) (hh_a ▸ hA_lt)
    hh_b_nonneg hh_b_le hh_disc hC_abs h1m1

/-! ### Part 5: Direct Theorems from the 1879 Memoir -/

/-- **Markov's fundamental continued-fraction identity** (pp. 393 and 395):
`1 / (2 + 1/g) + 1 / (1 + 1 / (1 + 1/g)) = 1` for every `g > 0`. -/
theorem markov_cf_identity {g : ℝ} (hg : 0 < g) :
    1 / (2 + 1 / g) + 1 / (1 + 1 / (1 + 1 / g)) = 1 := by
  have hg0 : g ≠ 0 := hg.ne'
  have h1 : 1 + 1 / g ≠ 0 := by positivity
  have h2 : 2 + 1 / g ≠ 0 := by positivity
  have h3 : 1 + 1 / (1 + 1 / g) ≠ 0 := by positivity
  field_simp
  ring

/-- Digit exclusion (p. 392): in Eq. (17), if `α_κ ≥ 3` and both continued-fraction tails
`ξ, η` are positive, then `2 / L_κ = α_κ + ξ + η > 3` (i.e. `L_κ < 2 / 3`). -/
theorem markov_digit_ge_three_lt {α : ℕ} {ξ η : ℝ} (hα : 3 ≤ α) (hξ : 0 < ξ) (hη : 0 < η) :
    3 < (α : ℝ) + ξ + η := by
  have : (3 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  linarith

/-- Isolated `2` exclusion (p. 392): if `α_{κ-1} = 1`, `α_κ = 2`, `α_{κ+1} = 1` and the
remaining tail quotients `x, y` satisfy `0 < x < 1`, `0 < y < 1`, then
`2 + 1 / (1 + x) + 1 / (1 + y) > 3`. -/
theorem markov_isolated_two_lt {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    3 < 2 + 1 / (1 + x) + 1 / (1 + y) := by
  have h1 : (1 / 2 : ℝ) < 1 / (1 + x) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have h2 : (1 / 2 : ℝ) < 1 / (1 + y) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  linarith

/-- Isolated `1` exclusion (p. 392): if `α_{κ-1} ≤ 2`, `α_κ = 2`, `α_{κ+1} = 1`, `α_{κ+2} = 2`
with tail fractions `0 < x` and `0 < y < 1`, then
`2 + 1 / (1 + 1 / (2 + x)) + 1 / (α_{κ-1} + y) > 3`. -/
theorem markov_isolated_one_lt {a : ℕ} {x y : ℝ} (ha : a ≤ 2) (hx0 : 0 < x)
    (hy0 : 0 < y) (hy1 : y < 1) :
    3 < 2 + 1 / (1 + 1 / (2 + x)) + 1 / ((a : ℝ) + y) := by
  have har : (a : ℝ) ≤ 2 := by exact_mod_cast ha
  have h1 : (2 / 3 : ℝ) < 1 / (1 + 1 / (2 + x)) := by
    have h2x : (1 : ℝ) / (2 + x) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hden : 0 < 1 + 1 / (2 + x) := by positivity
    rw [div_lt_div_iff₀ (by norm_num) hden]
    linarith
  have h2 : (1 / 3 : ℝ) < 1 / ((a : ℝ) + y) := by
    have hden : 0 < (a : ℝ) + y := by positivity
    rw [div_lt_div_iff₀ (by norm_num) hden]
    linarith
  linarith

/-- Markov's three conditions (1), (2), (3) (p. 397) on a derived bi-infinite sequence
`(R) = (…, r_{-1}, r_0, r_1, …)`. -/
structure IsMarkovDerivedSeq (r : ℤ → ℤ) : Prop where
  adj_diff : ∀ i : ℤ, |r i - r (i + 1)| ≤ 1
  step_down : ∀ i : ℤ, r i - r (i + 1) = 1 →
    ∀ k : ℕ, (∀ j : ℕ, j < k → r (i + 2 + j) = r (i - 1 - j)) →
      r (i + 2 + k) ≠ r (i - 1 - k) → r (i - 1 - k) < r (i + 2 + k)
  step_up : ∀ i : ℤ, r i - r (i + 1) = -1 →
    ∀ k : ℕ, (∀ j : ℕ, j < k → r (i + 2 + j) = r (i - 1 - j)) →
      r (i + 2 + k) ≠ r (i - 1 - k) → r (i + 2 + k) < r (i - 1 - k)

/-- **Markov's Balancedness Theorem** (pp. 398–399): in any bi-infinite integer sequence `(R)`
satisfying Markov's three conditions (1)–(3) on p. 397, the difference of any two terms cannot
exceed `1` in absolute value: `|r i - r j| ≤ 1` for all `i, j : ℤ`. -/
theorem markov_derived_seq_balanced {r : ℤ → ℤ} (hr : IsMarkovDerivedSeq r) :
    ∀ i j : ℤ, |r i - r j| ≤ 1 := by
  by_contra hnot
  push Not at hnot
  have hex : ∃ d : ℕ, ∃ i : ℤ, 2 ≤ |r i - r (i + d)| := by
    rcases hnot with ⟨i, j, hij⟩
    rcases le_total i j with hle | hle
    · refine ⟨(j - i).toNat, i, ?_⟩
      have : i + ((j - i).toNat : ℤ) = j := by omega
      rw [this]; omega
    · refine ⟨(i - j).toNat, j, ?_⟩
      have : j + ((i - j).toNat : ℤ) = i := by omega
      rw [this, abs_sub_comm]; omega
  classical
  let d := Nat.find hex
  have hd_spec : ∃ i : ℤ, 2 ≤ |r i - r (i + d)| := Nat.find_spec hex
  have hd_min : ∀ d' : ℕ, d' < d → ∀ i : ℤ, |r i - r (i + d')| ≤ 1 := by
    intro d' hd' i
    have h := Nat.find_min hex hd'
    push Not at h
    have := h i
    omega
  have hd_min_both : ∀ a b : ℤ, (a - b).natAbs < d → |r a - r b| ≤ 1 := by
    intro a b hab
    rcases le_total a b with hle | hle
    · have hlt : (b - a).toNat < d := by omega
      have h := hd_min (b - a).toNat hlt a
      have heq : a + ((b - a).toNat : ℤ) = b := by omega
      rwa [heq] at h
    · have hlt : (a - b).toNat < d := by omega
      have h := hd_min (a - b).toNat hlt b
      have heq : b + ((a - b).toNat : ℤ) = a := by omega
      rw [heq, abs_sub_comm] at h
      exact h
  obtain ⟨i, hi⟩ := hd_spec
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd01 : d = 0 ∨ d = 1 := by omega
    rcases hd01 with hd0 | hd1
    · rw [hd0] at hi; simp at hi
    · rw [hd1] at hi
      have := hr.adj_diff i
      push_cast at hi; omega
  set s := d - 1
  have hs_pos : 1 ≤ s := by omega
  have hd_eq : d = s + 1 := by omega
  rcases le_or_gt 0 (r i - r (i + d)) with hpos | hneg
  · set w := r i
    have hdiff_ge2 : 2 ≤ w - r (i + d) := by
      rw [abs_of_nonneg hpos] at hi; exact hi
    have hmid : ∀ t : ℕ, 1 ≤ t → t ≤ s → r (i + t) = w - 1 := by
      intro t ht1 hts
      have h1 : |w - r (i + t)| ≤ 1 := hd_min_both i (i + t) (by omega)
      have h2 : |r (i + t) - r (i + d)| ≤ 1 := hd_min_both (i + t) (i + d) (by omega)
      rw [abs_le] at h1 h2
      omega
    have hend : r (i + d) = w - 2 := by
      have h1 : r (i + s) = w - 1 := hmid s hs_pos le_rfl
      have h2 : |r (i + s) - r (i + d)| ≤ 1 := by
        have := hr.adj_diff (i + s)
        have heq : i + (s : ℤ) + 1 = i + (d : ℤ) := by omega
        rwa [heq] at this
      rw [abs_le] at h2
      omega
    have hstep : r i - r (i + 1) = 1 := by
      have := hmid 1 le_rfl hs_pos
      push_cast at this; omega
    have hleft_ge : ∀ k : ℕ, k < s → w - 1 ≤ r (i - 1 - k) := by
      intro k hk
      have h1 := hd_min_both i (i - 1 - k) (by omega)
      rw [abs_le] at h1
      omega
    have hmatch : ∀ k : ℕ, k < s - 1 → r (i + 2 + k) = r (i - 1 - k) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        intro hk
        have hright : r (i + 2 + k) = w - 1 := by
          have := hmid (2 + k) (by omega) (by omega)
          push_cast at this; convert this using 2; ring
        have hleft : w - 1 ≤ r (i - 1 - k) := hleft_ge k (by omega)
        by_contra hne
        have hlt := hr.step_down i hstep k (fun j hj => ihk j hj (by omega)) hne
        omega
    have hright_end : r (i + 2 + (s - 1 : ℕ)) = w - 2 := by
      have : i + 2 + ((s - 1 : ℕ) : ℤ) = i + (d : ℤ) := by omega
      rw [this, hend]
    have hleft_end : w - 1 ≤ r (i - 1 - (s - 1 : ℕ)) := hleft_ge (s - 1) (by omega)
    have hne_end : r (i + 2 + (s - 1 : ℕ)) ≠ r (i - 1 - (s - 1 : ℕ)) := by omega
    have hlt_end := hr.step_down i hstep (s - 1) hmatch hne_end
    omega
  · set w := r (i + d)
    have hdiff_ge2 : 2 ≤ w - r i := by
      rw [abs_of_neg hneg] at hi; omega
    have hmid : ∀ t : ℕ, 1 ≤ t → t ≤ s → r (i + t) = w - 1 := by
      intro t ht1 hts
      have h1 : |r i - r (i + t)| ≤ 1 := hd_min_both i (i + t) (by omega)
      have h2 : |r (i + t) - w| ≤ 1 := hd_min_both (i + t) (i + d) (by omega)
      rw [abs_le] at h1 h2
      omega
    have hstart : r i = w - 2 := by
      have h1 : r (i + 1) = w - 1 := hmid 1 le_rfl hs_pos
      have h2 : |r i - r (i + 1)| ≤ 1 := hr.adj_diff i
      rw [abs_le] at h2
      omega
    set lam : ℤ := i + s
    have hstep : r lam - r (lam + 1) = -1 := by
      have h1 : r lam = w - 1 := hmid s hs_pos le_rfl
      have h2 : lam + 1 = i + d := by omega
      rw [h2]; omega
    have hright_ge : ∀ k : ℕ, k < s → w - 1 ≤ r (lam + 2 + k) := by
      intro k hk
      have h1 := hd_min_both (i + d) (lam + 2 + k) (by omega)
      rw [abs_le] at h1
      omega
    have hmatch : ∀ k : ℕ, k < s - 1 → r (lam + 2 + k) = r (lam - 1 - k) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        intro hk
        have hleft : r (lam - 1 - k) = w - 1 := by
          have := hmid (s - 1 - k) (by omega) (by omega)
          have heq : i + ((s - 1 - k : ℕ) : ℤ) = lam - 1 - (k : ℤ) := by omega
          rwa [heq] at this
        have hright : w - 1 ≤ r (lam + 2 + k) := hright_ge k (by omega)
        by_contra hne
        have hlt := hr.step_up lam hstep k (fun j hj => ihk j hj (by omega)) hne
        omega
    have hleft_end : r (lam - 1 - (s - 1 : ℕ)) = w - 2 := by
      have : lam - 1 - ((s - 1 : ℕ) : ℤ) = i := by omega
      rw [this, hstart]
    have hright_end : w - 1 ≤ r (lam + 2 + (s - 1 : ℕ)) := hright_ge (s - 1) (by omega)
    have hne_end : r (lam + 2 + (s - 1 : ℕ)) ≠ r (lam - 1 - (s - 1 : ℕ)) := by omega
    have hlt_end := hr.step_up lam hstep (s - 1) hmatch hne_end
    omega

/-- Verification of Markov's first explicit irrational threshold form (pp. 382 and 397):
`(2/3) √D (x² - √5 x y - y²)` has exact Gauss determinant `D`. -/
theorem markov_threshold_form_inf_det {D : ℝ} (hD : 0 ≤ D) :
    (⟨(2 / 3) * Real.sqrt D,
      -(2 / 3) * Real.sqrt D * Real.sqrt 5,
      -(2 / 3) * Real.sqrt D⟩ : BinQuadForm).gaussDet = D := by
  simp only [BinQuadForm.gaussDet, BinQuadForm.disc]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hDsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
  nlinarith

/-- Verification of Markov's second explicit irrational threshold form (p. 397):
`(2/3) √D (x² - (2√2 - 1) x y - √2 y²)` has exact Gauss determinant `D`. -/
theorem markov_threshold_form_sup_det {D : ℝ} (hD : 0 ≤ D) :
    (⟨(2 / 3) * Real.sqrt D,
      -(2 / 3) * Real.sqrt D * (2 * Real.sqrt 2 - 1),
      -(2 / 3) * Real.sqrt D * Real.sqrt 2⟩ : BinQuadForm).gaussDet = D := by
  simp only [BinQuadForm.gaussDet, BinQuadForm.disc]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hDsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
  nlinarith

/-- Verification of all ten entries `f₀, f₁, …, f₉` of Markov's table (pp. 405–406):
each entry's Markov triple `(x, y, m)` satisfies `x² + y² + m² = 3 x y m`, and the primitive
quadratic form `a x² + b x y + c y²` printed in the table has exact discriminant `Δ = b² - 4 a c`
matching the denominator in Markov's table. -/
theorem markov_table_1879_verified :
    IsMarkovTriple 1 1 1 ∧ (⟨1, -1, -1⟩ : BinQuadForm).disc = 5 ∧
    IsMarkovTriple 1 1 2 ∧ (⟨1, -2, -1⟩ : BinQuadForm).disc = 8 ∧
    IsMarkovTriple 1 2 5 ∧ (⟨5, -11, -5⟩ : BinQuadForm).disc = 221 ∧
    IsMarkovTriple 1 5 13 ∧ (⟨13, -29, -13⟩ : BinQuadForm).disc = 1517 ∧
    IsMarkovTriple 2 5 29 ∧ (⟨29, -63, -31⟩ : BinQuadForm).disc = 7565 ∧
    IsMarkovTriple 1 13 34 ∧ (⟨17, -38, -17⟩ : BinQuadForm).disc = 2600 ∧
    IsMarkovTriple 1 34 89 ∧ (⟨89, -199, -89⟩ : BinQuadForm).disc = 71285 ∧
    IsMarkovTriple 2 29 169 ∧ (⟨169, -367, -181⟩ : BinQuadForm).disc = 257045 ∧
    IsMarkovTriple 5 13 194 ∧ (⟨97, -216, -98⟩ : BinQuadForm).disc = 84680 ∧
    IsMarkovTriple 1 89 233 ∧ (⟨233, -521, -233⟩ : BinQuadForm).disc = 488597 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_,
          ⟨by decide, by decide, by decide, by decide⟩, ?_,
          ⟨by decide, by decide, by decide, by decide⟩, ?_,
          ⟨by decide, by decide, by decide, by decide⟩, ?_,
          ⟨by decide, by decide, by decide, by decide⟩, ?_,
          ⟨by decide, by decide, by decide, by decide⟩, ?_,
          ⟨by decide, by decide, by decide, by decide⟩, ?_,
          ⟨by decide, by decide, by decide, by decide⟩, ?_,
          ⟨by decide, by decide, by decide, by decide⟩, ?_,
          ⟨by decide, by decide, by decide, by decide⟩, ?_⟩ <;>
    (simp [BinQuadForm.disc]; norm_num)

end SovietLean.Markov1879
