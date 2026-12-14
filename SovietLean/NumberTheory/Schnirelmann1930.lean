module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.PSeries
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Schnirelmann (1930), *On additive properties of numbers*

Entry: `entries/number-theory/1930-schnirelmann-additive-properties-numbers/`.

L. G. Schnirelmann, «Об аддитивных свойствах чисел», *Izvestiya Donskogo Politekhnicheskogo
Instituta v Novocherkasske* 14 (1930), 3–27; read from the 1939 verbatim reprint in
*Uspekhi Matematicheskikh Nauk* 6 (1939), 9–25.

In this landmark paper Schnirelmann proved that every integer ≥ 2 is a sum of a bounded number
of primes (the first unconditional advance toward Goldbach's conjecture) and also proved a
generalized Waring's theorem for $p$-th powers of any positive-density sequence. Unlike his
later 1933 *Math. Ann.* exposition (which introduced the modern "Schnirelmann density"
$\inf_{n \ge 1} N(n)/n$ to avoid remainders), the 1930 paper works throughout with **lower
asymptotic density** $\liminf_{k \to \infty} k / n_k > \alpha$ and obtains representations as
bounded sums up to a bounded additive remainder $A$.

## Formal version

| Paper | Lean | Status |
|---|---|---|
| p. 9: density $> \alpha$ | `hasLowerDensityGt_iff_liminf_seq` | proved |
| p. 9: pigeonhole ($N(x) > x/2$) | `pigeonhole_two_sum`, `pigeonhole_sum_of_notMem` | proved |
| pp. 9–10: First Main Lemma | `first_main_lemma` | proved |
| pp. 10–12: Lemma Two | `lemma_two_sumset_density`, `lemma_two` | proved |
| pp. 12–13: Lemma Four | `lemma_four` | proved |
| p. 12: $p_j \le C j \ln j$ | `nth_prime_le_mul_log` | proved |
| p. 13: Theorem 1 (from Lemma 3) | `theorem_one_of_brun` | proved |
| p. 13: Theorem 2 (from Lemma 3) | `theorem_two_of_brun` | proved |
| pp. 15–16: Parseval for $f_x^u$ | `parseval_expSum` | proved |
| pp. 15–16: Second Main Lemma | `second_main_lemma` | proved |
| pp. 16–17: Discrete Corollary | `discrete_mean_ge_sum_sq`, `second_main_lemma_discrete` | proved |
| pp. 18, 24–25: Gen. Waring | `generalized_waring_of_vinogradov_bound` | proved |

## How the formal statements match the source

* **Density (p. 9).** `countingFn S x` counts elements of `S` in `{1, …, x}` (the paper's $N(x)$),
  and `HasLowerDensityGt S α` states `∃ β > α, ∀ᶠ x, β * x ≤ countingFn S x`. For a strictly
  increasing sequence `n : ℕ → ℕ` of positive integers (`n_1, n_2, …` indexed from `0`),
  `hasLowerDensityGt_iff_liminf_seq` proves equivalence with Schnirelmann's exact definition
  `α < liminf (fun k ↦ (k + 1) / n k) atTop`.
* **Pigeonhole lemma (p. 9).** When $x \in S$ is odd and $N(x) = (x + 1)/2$ (e.g. $x = 3$,
  $S = \{1, 3\}$), $x$ is a single term of $S$ rather than a sum of two terms. `pigeonhole_two_sum`
  records the exact disjunction `x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, x = a + b`, while
  `pigeonhole_sum_of_notMem` gives the pure two-term sum when `x ∉ S` (even for `x / 2 ≤ N(x)`).
* **First Main Lemma (pp. 9–10).** Stated literally with the paper's exact bound `2 * ⌊1 / α⌋₊`
  terms of `S` plus a nonnegative remainder `r ≤ A` (`HasBoundedRepr S (2 * ⌊1 / α⌋₊) A`).
  In Case 1 we take nonnegative remainders $y = t + r$ ($0 \le r \le p$), yielding $A = 2p$ rather
  than signed remainders of size $\le (p+1)/2$.
* **Lemma Two (pp. 10–12).** Uses rows `1, …, l` of the double-entry sum table so that the
  intersection count equals `∑_{u = 1}^{n_{l-1}} A(u, x) A(u, n_{l-1})` exactly. In the
  Cauchy-Schwarz step we use $n_l \ge l \implies \varphi(n_l) \ge \varphi(l)$ rather than the
  paper's upward substitution into $\varphi(n_l)$ in the denominator. Growth and `T(x, s)` bounds
  are stated eventually so `φ(x) = log (max x 1)` plugs in directly.
* **Lemma Four (pp. 12–13) and Theorems 1–2 (p. 13).** `lemma_four` is proved unconditionally,
  keeping the $2^\mu$ factor dropped in the source's penultimate line via the exact identity for
  $\prod_p (1 + 2/p^2 + 1/p^3)$. `nth_prime_le_mul_log` derives $p_j \le C (j + 1) \ln(j + 1)$
  unconditionally from Mathlib's `Chebyshev.pi_ge` (`Mathlib/NumberTheory/Chebyshev.lean`, by
  Alastair Irving, Terry Tao, and Ruben Van de Velde). `theorem_one_of_brun` and
  `theorem_two_of_brun` take only Viggo Brun's sieve bound (Lemma 3, cited without proof in the
  1930 paper itself) as an explicit hypothesis; in `theorem_one_of_brun` the remainder `r ≤ A` is
  eliminated completely so every integer `x ≥ 2` is an exact sum of at most `L` primes.
* **Second Main Lemma, Corollary, and Generalized Waring (pp. 15–18, 24–25).** The paper writes
  `f_x(t) = ∑ e^{2πi n_j t}` (period `1`) with $\frac{1}{2\pi}\int_0^{2\pi} |f_x(t)|^{2u} dt$;
  we use the mathematically correct period `∫ t in (0 : ℝ)..1, ‖expSum S x t‖ ^ (2 * u)`.
  `generalized_waring_of_vinogradov_bound` formalizes the deduction on pp. 24–25 conditional on
  Vinogradov's discrete $2u$-th moment bound for $p$-th powers.
-/

@[expose] public section

open Finset Filter
open scoped BigOperators Topology

namespace SovietLean.Schnirelmann1930

/-! ## Counting function, lower asymptotic density, and bounded representations -/

open Classical in
/-- `N(x)`: the number of elements of `S ⊆ ℕ` lying in `{1, …, x}` (p. 9). -/
noncomputable def countingFn (S : Set ℕ) (x : ℕ) : ℕ :=
  #{m ∈ Icc 1 x | m ∈ S}

/-- A set `S ⊆ ℕ` has lower asymptotic density strictly greater than `α` (p. 9):
there exists `β > α` such that `N(x) ≥ β x` for all sufficiently large `x`. -/
def HasLowerDensityGt (S : Set ℕ) (α : ℝ) : Prop :=
  ∃ β > α, ∀ᶠ x : ℕ in atTop, β * (x : ℝ) ≤ countingFn S x

/-- Every natural number `x` decomposes as a sum of at most `L` elements of `S` plus a
remainder `r ≤ A` (with `L, A` independent of `x`). -/
def HasBoundedRepr (S : Set ℕ) (L A : ℕ) : Prop :=
  ∀ x : ℕ, ∃ l : List ℕ, l.length ≤ L ∧ (∀ a ∈ l, a ∈ S) ∧ ∃ r ≤ A, x = l.sum + r

/-- Nonempty sums of at most `k` elements of `S`. -/
def BoundedSum (S : Set ℕ) (k : ℕ) : Set ℕ :=
  {x | ∃ l : List ℕ, 1 ≤ l.length ∧ l.length ≤ k ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = x}

lemma countingFn_le_self (S : Set ℕ) (x : ℕ) : countingFn S x ≤ x := by
  classical
  unfold countingFn
  calc #{m ∈ Icc 1 x | m ∈ S} ≤ #(Icc 1 x) := card_filter_le _ _
    _ = x := by simp

lemma countingFn_mono {S : Set ℕ} {x y : ℕ} (hxy : x ≤ y) : countingFn S x ≤ countingFn S y := by
  classical
  unfold countingFn
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right hxy))

lemma countingFn_range_strictMono {n : ℕ → ℕ} (hmono : StrictMono n) (hpos : ∀ k, 1 ≤ n k)
    (k : ℕ) : countingFn (Set.range n) (n k) = k + 1 := by
  classical
  unfold countingFn
  have hbij : {m ∈ Icc 1 (n k) | m ∈ Set.range n} = (range (k + 1)).image n := by
    ext m
    simp only [mem_filter, mem_Icc, mem_range, mem_image, Set.mem_range]
    constructor
    · rintro ⟨⟨_, hmk⟩, j, rfl⟩
      exact ⟨j, by
        by_contra h
        push Not at h
        exact absurd (hmono (Nat.lt_of_succ_le h)) (not_lt.mpr hmk), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨hpos j, hmono.monotone (Nat.lt_succ_iff.mp hj)⟩, j, rfl⟩
  rw [hbij, card_image_of_injective _ hmono.injective, card_range]

/-- Equivalence between `HasLowerDensityGt (Set.range n) α` and Schnirelmann's definition on p. 9:
the lower limit of `k / n_k` (written `(k + 1) / n k` in 0-based indexing) is greater than `α`. -/
theorem hasLowerDensityGt_iff_liminf_seq {n : ℕ → ℕ} (hmono : StrictMono n)
    (hpos : ∀ k, 1 ≤ n k) {α : ℝ} (hα : 0 ≤ α) :
    HasLowerDensityGt (Set.range n) α ↔
      α < liminf (fun k : ℕ ↦ ((k + 1 : ℝ) / (n k : ℝ))) atTop := by
  classical
  have hle_id : ∀ k, k + 1 ≤ n k := by
    intro k
    induction k with
    | zero => exact hpos 0
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hmono (Nat.lt_succ_self k)))
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ ((k + 1 : ℝ) / (n k : ℝ))) :=
    ⟨0, eventually_map.mpr
      (Eventually.of_forall fun k ↦ div_nonneg (by positivity) (Nat.cast_nonneg (n k)))⟩
  have hbdd_above : IsCoboundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ ((k + 1 : ℝ) / (n k : ℝ))) :=
    isCoboundedUnder_ge_of_le atTop fun k ↦ by
      rw [div_le_one (by exact_mod_cast hpos k)]
      exact_mod_cast hle_id k
  constructor
  · rintro ⟨β, hβα, hβ⟩
    rw [eventually_atTop] at hβ
    obtain ⟨M, hM⟩ := hβ
    have hge : β ≤ liminf (fun k : ℕ ↦ ((k + 1 : ℝ) / (n k : ℝ))) atTop := by
      refine le_liminf_of_le hbdd_above ?_
      refine eventually_atTop.mpr ⟨M, fun k hk ↦ ?_⟩
      have hnkM : M ≤ n k := le_trans hk (le_trans (Nat.le_succ k) (hle_id k))
      have h1 := hM (n k) hnkM
      rw [countingFn_range_strictMono hmono hpos k] at h1
      rw [le_div_iff₀ (by exact_mod_cast hpos k)]
      simpa [Nat.cast_add, Nat.cast_one] using h1
    exact lt_of_lt_of_le hβα hge
  · intro hlt
    set L := liminf (fun k : ℕ ↦ ((k + 1 : ℝ) / (n k : ℝ))) atTop
    set β := (α + L) / 2 with hβ_def
    have hβα : α < β := by linarith
    have hβlt : β < L := by linarith
    set β' := (α + β) / 2 with hβ'_def
    have hβ'α : α < β' := by linarith
    have hβ'β : β' < β := by linarith
    have hev : ∀ᶠ k : ℕ in atTop, β < (k + 1 : ℝ) / (n k : ℝ) :=
      eventually_lt_of_lt_liminf hβlt hbdd_below
    rw [eventually_atTop] at hev
    obtain ⟨K₀, hK₀⟩ := hev
    have hratio : Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k + 1 : ℝ)))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : (fun k : ℕ ↦ ((k : ℝ) / ((k + 1 : ℝ)))) = fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1) := by
        ext k; field_simp; ring
      rw [h2]
      simpa using tendsto_const_nhds.sub h1
    have hβpos : 0 < β := lt_of_le_of_lt hα hβα
    have hev2 : ∀ᶠ k : ℕ in atTop, β' / β < (k : ℝ) / ((k + 1 : ℝ)) :=
      hratio.eventually (Ioi_mem_nhds ((div_lt_one hβpos).mpr hβ'β))
    rw [eventually_atTop] at hev2
    obtain ⟨K₁, hK₁⟩ := hev2
    set K := max K₀ (max K₁ 1)
    refine ⟨β', hβ'α, eventually_atTop.mpr ⟨n K, fun x hx ↦ ?_⟩⟩
    have hex : ∃ j, x < n j := ⟨x + 1, by have := hle_id (x + 1); omega⟩
    let j := Nat.find hex
    have hj_gt : x < n j := Nat.find_spec hex
    have hj_pos : 1 ≤ j := by
      by_contra hj0
      have hjz : j = 0 := by omega
      rw [hjz] at hj_gt
      have : n 0 ≤ n K := hmono.monotone (Nat.zero_le K)
      omega
    have hj_ge : K + 1 ≤ j := by
      by_contra hltj
      have hleK : j ≤ K := by omega
      have := hmono.monotone hleK
      omega
    have hprev_le : n (j - 1) ≤ x := by
      have hlt' : j - 1 < j := by omega
      exact le_of_not_gt (Nat.find_min hex hlt')
    have hcount_ge : j ≤ countingFn (Set.range n) x := by
      have := countingFn_mono (S := Set.range n) hprev_le
      rw [countingFn_range_strictMono hmono hpos (j - 1)] at this
      omega
    have hj1 : β < (j + 1 : ℝ) / (n j : ℝ) := hK₀ j (by omega)
    have hj2 : β' / β < (j : ℝ) / ((j + 1 : ℝ)) := hK₁ j (by omega)
    have hnj_pos : (0 : ℝ) < n j := by exact_mod_cast hpos j
    have hjp1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hstep : β' * (n j : ℝ) ≤ (j : ℝ) := by
      have h1 : β * (n j : ℝ) < (j : ℝ) + 1 := (lt_div_iff₀ hnj_pos).mp hj1
      have h2 : β' / β * ((j : ℝ) + 1) < (j : ℝ) := (lt_div_iff₀ hjp1_pos).mp hj2
      have h3 : β' * (n j : ℝ) = β' / β * (β * (n j : ℝ)) := by field_simp
      rw [h3]
      have hβ'pos : 0 < β' / β := div_pos (lt_of_le_of_lt hα hβ'α) hβpos
      have := mul_lt_mul_of_pos_left h1 hβ'pos
      linarith
    have hxj : (x : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hj_gt.le
    have hβ'nn : 0 ≤ β' := (lt_of_le_of_lt hα hβ'α).le
    calc β' * (x : ℝ) ≤ β' * (n j : ℝ) := mul_le_mul_of_nonneg_left hxj hβ'nn
      _ ≤ (j : ℝ) := hstep
      _ ≤ (countingFn (Set.range n) x : ℝ) := by exact_mod_cast hcount_ge

/-! ## Pigeonhole lemma (p. 9) -/

/-- **Pigeonhole lemma (p. 9), when `x ∉ S`.**
If `1 ≤ x`, `x ∉ S`, and `N(x) ≥ x / 2`, then `x = n_i + n_j` for some `n_i, n_j ∈ S`. -/
theorem pigeonhole_sum_of_notMem {S : Set ℕ} {x : ℕ}
    (hx0 : 1 ≤ x) (hxS : x ∉ S) (hx : (x : ℝ) / 2 ≤ countingFn S x) :
    ∃ a ∈ S, ∃ b ∈ S, x = a + b := by
  classical
  let F := {a ∈ Icc 1 x | a ∈ S}
  let G := F.image (fun b ↦ x - b)
  have hF_sub : F ⊆ Ioo 0 x := by
    intro a ha
    simp only [F, mem_filter, mem_Icc] at ha
    rw [mem_Ioo]
    exact ⟨ha.1.1, lt_of_le_of_ne ha.1.2 (fun h ↦ hxS (h ▸ ha.2))⟩
  have hG_sub : G ⊆ Ioo 0 x := by
    intro c hc
    simp only [G, mem_image, F, mem_filter, mem_Icc] at hc
    rcases hc with ⟨b, ⟨⟨hb1, hbx⟩, hbS⟩, rfl⟩
    rw [mem_Ioo]
    have hbx' : b < x := lt_of_le_of_ne hbx (fun h ↦ hxS (h ▸ hbS))
    omega
  have hG_card : #G = #F := by
    refine card_image_of_injOn fun a ha b hb hab ↦ ?_
    simp only [mem_coe, F, mem_filter, mem_Icc] at ha hb
    omega
  have hnot_disj : ¬ Disjoint F G := by
    intro hdisj
    have hcard : #(F ∪ G) ≤ #(Ioo 0 x) := card_le_card (union_subset hF_sub hG_sub)
    rw [card_union_of_disjoint hdisj, hG_card, Nat.card_Ioo] at hcard
    have hFx : (x : ℝ) / 2 ≤ (#F : ℝ) := by simpa [F, countingFn] using hx
    have hcardR : (2 : ℝ) * (#F : ℝ) ≤ ((x - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * #F ≤ x - 1)
    rw [Nat.cast_sub hx0, Nat.cast_one] at hcardR
    linarith
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨a, haF, haG⟩ := hnot_disj
  simp only [G, mem_image] at haG
  obtain ⟨b, hbF, hba⟩ := haG
  simp only [F, mem_filter, mem_Icc] at haF hbF
  exact ⟨a, haF.2, b, hbF.2, by omega⟩

/-- **Pigeonhole lemma (p. 9).**
If `N(x) > x / 2`, then either `x ∈ S` or `x = n_i + n_j` with `n_i, n_j ∈ S`.
(The case `x ∈ S` is needed when `x` is odd and `N(x) = (x + 1)/2`, e.g. `x = 3, S = {1, 3}`.) -/
theorem pigeonhole_two_sum {S : Set ℕ} {x : ℕ}
    (hx : (x : ℝ) / 2 < countingFn S x) :
    x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, x = a + b := by
  by_cases hxS : x ∈ S
  · exact Or.inl hxS
  · have hx0 : 1 ≤ x := by
      by_contra h
      have hxz : x = 0 := by omega
      subst hxz
      simp [countingFn] at hx
    exact Or.inr (pigeonhole_sum_of_notMem hx0 hxS hx.le)

/-! ## First Main Lemma (pp. 9–10) -/

lemma boundedSum_one {S : Set ℕ} : BoundedSum S 1 = S := by
  ext x
  simp only [BoundedSum, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, hl1, hl2, hS, rfl⟩
    cases l with
    | nil => simp at hl1
    | cons a t =>
      cases t with
      | nil => simpa using hS a (by simp)
      | cons _ _ => simp at hl2
  · intro hx
    exact ⟨[x], by simp, by simp, by simpa, by simp⟩

lemma boundedSum_mono {S : Set ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    BoundedSum S k₁ ⊆ BoundedSum S k₂ := by
  rintro x ⟨l, h1, h2, hS, rfl⟩
  exact ⟨l, h1, h2.trans hk, hS, rfl⟩

lemma boundedSum_add_mem {S : Set ℕ} {k : ℕ} {a b : ℕ}
    (ha : a ∈ BoundedSum S k) (hb : b ∈ S) : a + b ∈ BoundedSum S (k + 1) := by
  rcases ha with ⟨l, h1, h2, hS, rfl⟩
  refine ⟨b :: l, by simp, by simp; omega, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hb
    · exact hS c hc
  · simp [add_comm]

lemma boundedSum_add_boundedSum {S : Set ℕ} {k : ℕ} {a b : ℕ}
    (ha : a ∈ BoundedSum S k) (hb : b ∈ BoundedSum S k) :
    a + b ∈ BoundedSum S (2 * k) := by
  rcases ha with ⟨l₁, h1, h2, hS₁, rfl⟩
  rcases hb with ⟨l₂, h3, h4, hS₂, rfl⟩
  refine ⟨l₁ ++ l₂, by simp; omega, by simp; omega, ?_, by simp⟩
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with hc | hc
  · exact hS₁ c hc
  · exact hS₂ c hc

lemma boundedSum_pos {S : Set ℕ} (hS : ∀ a ∈ S, 1 ≤ a) {k : ℕ} {a : ℕ}
    (ha : a ∈ BoundedSum S k) : 1 ≤ a := by
  rcases ha with ⟨l, h1, _, hmem, rfl⟩
  cases l with
  | nil => simp at h1
  | cons c t =>
    simp only [List.sum_cons]
    have := hS c (hmem c (by simp))
    omega

/-- One induction step of Schnirelmann's First Main Lemma (pp. 9–10): given a lower bound on
`#({1, …, x} ∩ BoundedSum S k)`, either `x` decomposes into at most `2k` terms of `S` plus a
remainder `≤ 2p`, or `#({1, …, x} ∩ BoundedSum S (k + 1))` grows by at least `(β' / 2) x`. -/
private lemma first_main_lemma_step {S : Set ℕ} (hS : ∀ a ∈ S, 1 ≤ a)
    {p : ℕ} {β' : ℝ} (hβ' : 0 ≤ β')
    {s₀ : ℕ} (hs₀ : s₀ ∈ S) (hs₀p : s₀ ≤ p)
    (hp_pred : ∀ m, p < m → β' * (m : ℝ) ≤ countingFn S (m - 1))
    (hp_self : ∀ m, p < m → β' * (m : ℝ) ≤ countingFn S m)
    {x k : ℕ} (hk : 1 ≤ k) (hx : 2 * p < x) :
    (∃ l : List ℕ, l.length ≤ 2 * k ∧ (∀ a ∈ l, a ∈ S) ∧ ∃ r ≤ 2 * p, x = l.sum + r) ∨
      (countingFn (BoundedSum S k) x : ℝ) + β' / 2 * (x : ℝ) ≤
        countingFn (BoundedSum S (k + 1)) x := by
  classical
  let T : Finset ℕ := {a ∈ Icc 1 x | a ∈ BoundedSum S k}
  have hs₀T : s₀ ∈ T := by
    simp only [T, mem_filter, mem_Icc]
    exact ⟨⟨hS s₀ hs₀, by omega⟩, boundedSum_mono hk (boundedSum_one.symm ▸ hs₀)⟩
  set r := #T with hr_def
  have hr_pos : 1 ≤ r := card_pos.mpr ⟨s₀, hs₀T⟩
  let emb : Fin r ↪o ℕ := T.orderEmbOfFin rfl
  have hemb_mem : ∀ i : Fin r, emb i ∈ T := fun i ↦ orderEmbOfFin_mem T rfl i
  have hemb_le_x : ∀ i : Fin r, emb i ≤ x := fun i ↦ (mem_Icc.mp (mem_filter.mp (hemb_mem i)).1).2
  have hemb_ge_1 : ∀ i : Fin r, 1 ≤ emb i := fun i ↦ (mem_Icc.mp (mem_filter.mp (hemb_mem i)).1).1
  have ha0_le_s₀ : emb ⟨0, hr_pos⟩ ≤ s₀ := by
    have ⟨j, hj⟩ : ∃ j : Fin r, emb j = s₀ := by
      have : s₀ ∈ Set.range emb := by rw [range_orderEmbOfFin]; exact hs₀T
      exact this
    rw [← hj]
    exact emb.monotone (Nat.zero_le j.val)
  have ha0_le_p : emb ⟨0, hr_pos⟩ ≤ p := ha0_le_s₀.trans hs₀p
  let d : Fin r → ℕ := fun i ↦
    if h : i.val + 1 < r then emb ⟨i.val + 1, h⟩ - emb i else x - emb i
  let largeIdx : Finset (Fin r) := univ.filter (fun i ↦ p < d i)
  let R : ℕ := ∑ i ∈ largeIdx, d i
  by_cases hR : 2 * R ≤ x
  · -- Case 1: R ≤ x / 2
    left
    let B : Finset ℕ := {y ∈ Icc 1 x | ∃ t ∈ T, t ≤ y ∧ y ≤ t + p}
    have hB_sub : B ⊆ Icc 1 x := filter_subset _ _
    have hcompl_lt : 2 * #(Icc 1 x \ B) < x := by
      by_cases hlarge : largeIdx.Nonempty
      · let gapSet : Fin r → Finset ℕ := fun i ↦
          if h : i.val + 1 < r then Ioo (emb i + p) (emb ⟨i.val + 1, h⟩)
          else Ioc (emb i + p) x
        have hcover : Icc 1 x \ B ⊆ Ico 1 (emb ⟨0, hr_pos⟩) ∪ largeIdx.biUnion gapSet := by
          intro y hy
          simp only [Finset.mem_sdiff, mem_Icc, B, mem_filter, not_and, not_exists] at hy
          obtain ⟨⟨hy1, hyx⟩, hyB⟩ := hy
          have hyB' : ∀ t ∈ T, t ≤ y → ¬ y ≤ t + p := fun t ht ↦ hyB ⟨hy1, hyx⟩ t ht
          by_cases hy0 : y < emb ⟨0, hr_pos⟩
          · exact mem_union_left _ (mem_Ico.mpr ⟨hy1, hy0⟩)
          · push Not at hy0
            refine mem_union_right _ ?_
            let below := univ.filter (fun i : Fin r ↦ emb i ≤ y)
            have hbelow_ne : below.Nonempty := ⟨⟨0, hr_pos⟩, by simp [below, hy0]⟩
            let i := below.max' hbelow_ne
            have hi_le : emb i ≤ y := (mem_filter.mp (max'_mem below hbelow_ne)).2
            have hi_gt : emb i + p < y := by
              have := hyB' (emb i) (hemb_mem i) hi_le
              omega
            refine mem_biUnion.mpr ⟨i, ?_, ?_⟩
            · simp only [largeIdx, mem_filter, mem_univ, true_and, d]
              split_ifs with h
              · have hgt : y < emb ⟨i.val + 1, h⟩ := by
                  by_contra hle
                  push Not at hle
                  have hmem : (⟨i.val + 1, h⟩ : Fin r) ∈ below := by simp [below, hle]
                  have := le_max' below ⟨i.val + 1, h⟩ hmem
                  change i.val + 1 ≤ i.val at this
                  omega
                omega
              · omega
            · simp only [gapSet]
              split_ifs with h
              · have hgt : y < emb ⟨i.val + 1, h⟩ := by
                  by_contra hle
                  push Not at hle
                  have hmem : (⟨i.val + 1, h⟩ : Fin r) ∈ below := by simp [below, hle]
                  have := le_max' below ⟨i.val + 1, h⟩ hmem
                  change i.val + 1 ≤ i.val at this
                  omega
                exact mem_Ioo.mpr ⟨hi_gt, hgt⟩
              · exact mem_Ioc.mpr ⟨hi_gt, hyx⟩
        have hgap_card : ∀ i ∈ largeIdx, #(gapSet i) ≤ d i - p := by
          intro i hi
          simp only [gapSet, d]
          split_ifs with h
          · rw [Nat.card_Ioo]
            have := emb.strictMono (show i < ⟨i.val + 1, h⟩ from Nat.lt_succ_self i.val)
            omega
          · rw [Nat.card_Ioc]
            have := hemb_le_x i
            omega
        have hcard_le : #(Icc 1 x \ B) ≤ (emb ⟨0, hr_pos⟩ - 1) + ∑ i ∈ largeIdx, (d i - p) := by
          calc #(Icc 1 x \ B)
              ≤ #(Ico 1 (emb ⟨0, hr_pos⟩) ∪ largeIdx.biUnion gapSet) := card_le_card hcover
            _ ≤ #(Ico 1 (emb ⟨0, hr_pos⟩)) + #(largeIdx.biUnion gapSet) := card_union_le _ _
            _ ≤ (emb ⟨0, hr_pos⟩ - 1) + ∑ i ∈ largeIdx, #(gapSet i) := by
                  rw [Nat.card_Ico]
                  exact Nat.add_le_add_left card_biUnion_le _
            _ ≤ (emb ⟨0, hr_pos⟩ - 1) + ∑ i ∈ largeIdx, (d i - p) :=
                  Nat.add_le_add_left (sum_le_sum hgap_card) _
        have hsum_sub : ∑ i ∈ largeIdx, (d i - p) + #largeIdx * p = R := by
          have : ∑ i ∈ largeIdx, ((d i - p) + p) = ∑ i ∈ largeIdx, d i := by
            refine sum_congr rfl fun i hi ↦ ?_
            have hdi : p < d i := (mem_filter.mp hi).2
            omega
          rw [sum_add_distrib, sum_const, smul_eq_mul] at this
          exact this
        have h1 : 1 ≤ #largeIdx := card_pos.mpr hlarge
        have h2 : p ≤ #largeIdx * p := Nat.le_mul_of_pos_left p h1
        have ha0_ge_1 : 1 ≤ emb ⟨0, hr_pos⟩ := hemb_ge_1 ⟨0, hr_pos⟩
        omega
      · rw [not_nonempty_iff_eq_empty] at hlarge
        have hall : ∀ i : Fin r, d i ≤ p := by
          intro i
          by_contra hgt
          push Not at hgt
          have : i ∈ largeIdx := by simp [largeIdx, hgt]
          rw [hlarge] at this
          exact notMem_empty i this
        have hcover : Icc 1 x \ B ⊆ Ico 1 (emb ⟨0, hr_pos⟩) := by
          intro y hy
          simp only [Finset.mem_sdiff, mem_Icc, B, mem_filter, not_and, not_exists] at hy
          obtain ⟨⟨hy1, hyx⟩, hyB⟩ := hy
          rw [mem_Ico]
          refine ⟨hy1, ?_⟩
          by_contra hy0
          push Not at hy0
          let below := univ.filter (fun i : Fin r ↦ emb i ≤ y)
          have hbelow_ne : below.Nonempty := ⟨⟨0, hr_pos⟩, by simp [below, hy0]⟩
          let i := below.max' hbelow_ne
          have hi_le : emb i ≤ y := (mem_filter.mp (max'_mem below hbelow_ne)).2
          have hdi : d i ≤ p := hall i
          have hy_le : y ≤ emb i + p := by
            simp only [d] at hdi
            split_ifs at hdi with h
            · have hgt : y < emb ⟨i.val + 1, h⟩ := by
                by_contra hle
                push Not at hle
                have hmem : (⟨i.val + 1, h⟩ : Fin r) ∈ below := by simp [below, hle]
                have := le_max' below ⟨i.val + 1, h⟩ hmem
                change i.val + 1 ≤ i.val at this
                omega
              omega
            · omega
          exact hyB ⟨hy1, hyx⟩ (emb i) (hemb_mem i) hi_le hy_le
        have hcard : #(Icc 1 x \ B) ≤ emb ⟨0, hr_pos⟩ - 1 := by
          calc #(Icc 1 x \ B) ≤ #(Ico 1 (emb ⟨0, hr_pos⟩)) := card_le_card hcover
            _ = emb ⟨0, hr_pos⟩ - 1 := Nat.card_Ico _ _
        have := hemb_ge_1 ⟨0, hr_pos⟩
        omega
    have hB_card_gt : (x : ℝ) / 2 < countingFn (B : Set ℕ) x := by
      have hcountB : countingFn (B : Set ℕ) x = #B := by
        unfold countingFn
        congr 1
        ext y
        simp only [mem_filter, mem_coe, and_iff_right_iff_imp]
        exact fun hy ↦ hB_sub hy
      rw [hcountB]
      have hsumB : #(Icc 1 x \ B) + #B = x := by
        rw [card_sdiff_add_card_eq_card hB_sub]
        simp
      have : x < 2 * #B := by omega
      have : (x : ℝ) < 2 * (#B : ℝ) := by exact_mod_cast this
      linarith
    rcases pigeonhole_two_sum hB_card_gt with hxB | ⟨y₁, hy₁B, y₂, hy₂B, hxy⟩
    · simp only [mem_coe, B, mem_filter] at hxB
      obtain ⟨_, t, htT, htx, hxtp⟩ := hxB
      rcases (mem_filter.mp htT).2 with ⟨l, _, hlk, hlS, rfl⟩
      exact ⟨l, by omega, hlS, x - l.sum, by omega, by omega⟩
    · simp only [mem_coe, B, mem_filter] at hy₁B hy₂B
      obtain ⟨_, t₁, ht₁T, ht₁y, hy₁p⟩ := hy₁B
      obtain ⟨_, t₂, ht₂T, ht₂y, hy₂p⟩ := hy₂B
      rcases (mem_filter.mp ht₁T).2 with ⟨l₁, _, hl₁k, hl₁S, rfl⟩
      rcases (mem_filter.mp ht₂T).2 with ⟨l₂, _, hl₂k, hl₂S, rfl⟩
      refine ⟨l₁ ++ l₂, by simp; omega, ?_, (y₁ - l₁.sum) + (y₂ - l₂.sum), by omega, ?_⟩
      · intro c hc
        simp only [List.mem_append] at hc
        rcases hc with hc | hc
        · exact hl₁S c hc
        · exact hl₂S c hc
      · simp only [List.sum_append]
        omega
  · -- Case 2: R > x / 2
    right
    push Not at hR
    let Ins : Fin r → Finset ℕ := fun i ↦
      if i.val + 1 < r then
        ({s ∈ Icc 1 (d i - 1) | s ∈ S}).image (fun s ↦ emb i + s)
      else
        ({s ∈ Icc 1 (d i) | s ∈ S}).image (fun s ↦ emb i + s)
    let T' : Finset ℕ := {a ∈ Icc 1 x | a ∈ BoundedSum S (k + 1)}
    have hT_sub : T ⊆ T' := fun a ha ↦ by
      simp only [T, T', mem_filter] at ha ⊢
      exact ⟨ha.1, boundedSum_mono (Nat.le_succ k) ha.2⟩
    have hIns_sub : ∀ i ∈ largeIdx, Ins i ⊆ T' := by
      intro i hi z hz
      simp only [Ins] at hz
      have hti : emb i ∈ BoundedSum S k := (mem_filter.mp (hemb_mem i)).2
      split_ifs at hz with h
      · simp only [mem_image, mem_filter, mem_Icc] at hz
        rcases hz with ⟨s, ⟨⟨hs1, hsd⟩, hsS⟩, rfl⟩
        simp only [T', mem_filter, mem_Icc]
        have hdi : d i = emb ⟨i.val + 1, h⟩ - emb i := by simp [d, h]
        have hlt : emb i < emb ⟨i.val + 1, h⟩ := emb.strictMono (Nat.lt_succ_self i.val)
        have hle := hemb_le_x ⟨i.val + 1, h⟩
        exact ⟨⟨by omega, by omega⟩, boundedSum_add_mem hti hsS⟩
      · simp only [mem_image, mem_filter, mem_Icc] at hz
        rcases hz with ⟨s, ⟨⟨hs1, hsd⟩, hsS⟩, rfl⟩
        simp only [T', mem_filter, mem_Icc]
        have hdi : d i = x - emb i := by simp [d, h]
        have hle := hemb_le_x i
        exact ⟨⟨by omega, by omega⟩, boundedSum_add_mem hti hsS⟩
    have hIns_range : ∀ i ∈ largeIdx, ∀ z ∈ Ins i,
        emb i < z ∧ (∀ h : i.val + 1 < r, z < emb ⟨i.val + 1, h⟩) := by
      intro i hi z hz
      simp only [Ins] at hz
      split_ifs at hz with h
      · simp only [mem_image, mem_filter, mem_Icc] at hz
        rcases hz with ⟨s, ⟨⟨hs1, hsd⟩, _⟩, rfl⟩
        have hdi : d i = emb ⟨i.val + 1, h⟩ - emb i := by simp [d, h]
        have hlt : emb i < emb ⟨i.val + 1, h⟩ := emb.strictMono (Nat.lt_succ_self i.val)
        exact ⟨by omega, fun _ ↦ by omega⟩
      · simp only [mem_image, mem_filter, mem_Icc] at hz
        rcases hz with ⟨s, ⟨⟨hs1, hsd⟩, _⟩, rfl⟩
        exact ⟨by omega, fun h' ↦ absurd h' h⟩
    have hIns_disj_T : Disjoint T (largeIdx.biUnion Ins) := by
      rw [Finset.disjoint_left]
      intro z hzT hzU
      rw [mem_biUnion] at hzU
      obtain ⟨i, hi, hzI⟩ := hzU
      obtain ⟨hgt, hlt⟩ := hIns_range i hi z hzI
      have ⟨j, hj⟩ : ∃ j : Fin r, emb j = z := by
        have : z ∈ Set.range emb := by rw [range_orderEmbOfFin]; exact hzT
        exact this
      subst hj
      have hij : i < j := emb.strictMono.lt_iff_lt.mp hgt
      have hi1 : i.val + 1 < r := by omega
      have hji : j < ⟨i.val + 1, hi1⟩ := emb.strictMono.lt_iff_lt.mp (hlt hi1)
      change j.val < i.val + 1 at hji
      change i.val < j.val at hij
      omega
    have hIns_pw : (largeIdx : Set (Fin r)).PairwiseDisjoint Ins := by
      intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro z hzi hzj
      obtain ⟨hgti, hlti⟩ := hIns_range i hi z hzi
      obtain ⟨hgtj, hltj⟩ := hIns_range j hj z hzj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hi1 : i.val + 1 < r := by omega
        have hle : emb ⟨i.val + 1, hi1⟩ ≤ emb j :=
          emb.monotone (show (⟨i.val + 1, hi1⟩ : Fin r) ≤ j from hlt)
        have := hlti hi1
        omega
      · have hj1 : j.val + 1 < r := by omega
        have hle : emb ⟨j.val + 1, hj1⟩ ≤ emb i :=
          emb.monotone (show (⟨j.val + 1, hj1⟩ : Fin r) ≤ i from hgt)
        have := hltj hj1
        omega
    have hIns_card : ∀ i ∈ largeIdx, β' * (d i : ℝ) ≤ (#(Ins i) : ℝ) := by
      intro i hi
      have hdi : p < d i := (mem_filter.mp hi).2
      simp only [Ins]
      split_ifs with h
      · rw [card_image_of_injective _ (add_right_injective (emb i))]
        simpa [countingFn] using hp_pred (d i) hdi
      · rw [card_image_of_injective _ (add_right_injective (emb i))]
        simpa [countingFn] using hp_self (d i) hdi
    have hcard_T' : #T + ∑ i ∈ largeIdx, #(Ins i) ≤ #T' := by
      rw [← card_biUnion hIns_pw, ← card_union_of_disjoint hIns_disj_T]
      exact card_le_card (union_subset hT_sub (biUnion_subset.mpr hIns_sub))
    have hcard_T'_R : (#T : ℝ) + ∑ i ∈ largeIdx, (#(Ins i) : ℝ) ≤ (#T' : ℝ) := by
      exact_mod_cast hcard_T'
    have hsum_ge : β' * (R : ℝ) ≤ ∑ i ∈ largeIdx, (#(Ins i) : ℝ) := by
      calc β' * (R : ℝ) = ∑ i ∈ largeIdx, β' * (d i : ℝ) := by
            simp only [R, Nat.cast_sum, mul_sum]
        _ ≤ ∑ i ∈ largeIdx, (#(Ins i) : ℝ) := sum_le_sum hIns_card
    have hRx : (x : ℝ) / 2 < (R : ℝ) := by
      have : (x : ℝ) < 2 * (R : ℝ) := by exact_mod_cast hR
      linarith
    have hβ'Rx : β' / 2 * (x : ℝ) ≤ β' * (R : ℝ) := by nlinarith
    have hT_eq : countingFn (BoundedSum S k) x = #T := by simp [countingFn, T]
    have hT'_eq : countingFn (BoundedSum S (k + 1)) x = #T' := by simp [countingFn, T']
    rw [hT_eq, hT'_eq]
    linarith

/-- **First Main Lemma (Первая основная лемма, pp. 9–10).**
If `S ⊆ ℕ_{>0}` has lower asymptotic density greater than `α > 0`, then there exists a constant
`A` (depending only on `S` and `α`) such that every natural number `x` decomposes as a sum of
at most `2 ⌊1 / α⌋` terms of `S` plus a remainder `r ≤ A`. -/
theorem first_main_lemma {S : Set ℕ} {α : ℝ} (hS : ∀ a ∈ S, 1 ≤ a) (hα : 0 < α)
    (hdens : HasLowerDensityGt S α) :
    ∃ A : ℕ, HasBoundedRepr S (2 * ⌊1 / α⌋₊) A := by
  classical
  obtain ⟨β, hβα, hβev⟩ := hdens
  rw [eventually_atTop] at hβev
  obtain ⟨N₀, hN₀⟩ := hβev
  have hβpos : 0 < β := hα.trans hβα
  have hSne : S.Nonempty := by
    let m := max N₀ 1
    have hm1 : 1 ≤ m := le_max_right _ _
    have hcnt : 0 < countingFn S m := by
      have h1 : β * (m : ℝ) ≤ countingFn S m := hN₀ m (le_max_left _ _)
      have h2 : (0 : ℝ) < β * (m : ℝ) := mul_pos hβpos (by exact_mod_cast hm1)
      have h3 : (0 : ℝ) < (countingFn S m : ℝ) := lt_of_lt_of_le h2 h1
      exact_mod_cast h3
    obtain ⟨s₀, hs₀⟩ := card_pos.mp (by simpa [countingFn] using hcnt)
    exact ⟨s₀, (mem_filter.mp hs₀).2⟩
  obtain ⟨s₀, hs₀⟩ := hSne
  have hβ_le_one : β ≤ 1 := by
    let m := max N₀ 1
    have h1 : β * (m : ℝ) ≤ countingFn S m := hN₀ m (le_max_left _ _)
    have h2 : (countingFn S m : ℝ) ≤ (m : ℝ) := by exact_mod_cast countingFn_le_self S m
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (le_max_right N₀ 1 : 1 ≤ m)
    nlinarith
  have hα_lt_one : α < 1 := lt_of_lt_of_le hβα hβ_le_one
  set K : ℕ := ⌊1 / α⌋₊ with hK_def
  have hK_pos : 1 ≤ K := Nat.le_floor (by simpa using (one_le_div hα).mpr hα_lt_one.le)
  set β' : ℝ := (α + β) / 2 with hβ'_def
  have hαβ' : α < β' := by linarith
  have hβ'β : β' < β := by linarith
  have hβ'pos : 0 < β' := hα.trans hαβ'
  let p : ℕ := max s₀ (max (N₀ + 1) (⌈β / (β - β')⌉₊ + 1))
  have hs₀p : s₀ ≤ p := le_max_left _ _
  have hN₀p : N₀ + 1 ≤ p := le_trans (le_max_left _ _) (le_max_right _ _)
  have hceil_le : ⌈β / (β - β')⌉₊ + 1 ≤ p := le_trans (le_max_right _ _) (le_max_right _ _)
  have hp_pred : ∀ m, p < m → β' * (m : ℝ) ≤ countingFn S (m - 1) := by
    intro m hm
    have hm1 : N₀ ≤ m - 1 := by omega
    have h1 : β * ((m - 1 : ℕ) : ℝ) ≤ countingFn S (m - 1) := hN₀ (m - 1) hm1
    have hge : β / (β - β') ≤ (m : ℝ) := by
      have hceil : β / (β - β') ≤ (⌈β / (β - β')⌉₊ : ℝ) := Nat.le_ceil _
      have : (⌈β / (β - β')⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : ⌈β / (β - β')⌉₊ ≤ m)
      exact hceil.trans this
    have hsub : 0 < β - β' := by linarith
    have hmul : β ≤ (m : ℝ) * (β - β') := (div_le_iff₀ hsub).mp hge
    have hm_ge_1 : 1 ≤ m := by omega
    rw [Nat.cast_sub hm_ge_1, Nat.cast_one] at h1
    linarith
  have hp_self : ∀ m, p < m → β' * (m : ℝ) ≤ countingFn S m := by
    intro m hm
    have h1 : β * (m : ℝ) ≤ countingFn S m := hN₀ m (by omega)
    nlinarith
  refine ⟨2 * p, fun x ↦ ?_⟩
  by_cases hxp : x ≤ 2 * p
  · exact ⟨[], by simp, by simp, x, hxp, by simp⟩
  · push Not at hxp
    have hind : ∀ k, 1 ≤ k →
        (∃ l : List ℕ, l.length ≤ 2 * k ∧ (∀ a ∈ l, a ∈ S) ∧ ∃ r ≤ 2 * p, x = l.sum + r) ∨
          ((k + 1 : ℝ) / 2 * β' * (x : ℝ) ≤ countingFn (BoundedSum S k) x) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
        · right
          rw [boundedSum_one]
          have h1 := hp_self x (by omega)
          norm_num
          linarith
        · rcases ih hkpos with ⟨l, hlen, hlS, r, hr, hsum⟩ | hdens_k
          · exact Or.inl ⟨l, by omega, hlS, r, hr, hsum⟩
          · rcases first_main_lemma_step hS hβ'pos.le hs₀ hs₀p hp_pred hp_self hkpos hxp with
              ⟨l, hlen, hlS, r, hr, hsum⟩ | hstep
            · exact Or.inl ⟨l, by omega, hlS, r, hr, hsum⟩
            · right
              push_cast
              linarith
    rcases hind K hK_pos with ⟨l, hlen, hlS, r, hr, hsum⟩ | hdens_K
    · exact ⟨l, hlen, hlS, r, hr, hsum⟩
    · have hK_gt : 1 / α < (K : ℝ) + 1 := Nat.lt_floor_add_one (1 / α)
      have hcoeff : (1 : ℝ) / 2 < ((K : ℝ) + 1) / 2 * β' := by
        have h1 : 1 < ((K : ℝ) + 1) * α := (div_lt_iff₀ hα).mp hK_gt
        have h2 : ((K : ℝ) + 1) * α < ((K : ℝ) + 1) * β' :=
          mul_lt_mul_of_pos_left hαβ' (by positivity)
        linarith
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hgt : (x : ℝ) / 2 < countingFn (BoundedSum S K) x := by nlinarith
      rcases pigeonhole_two_sum hgt with
        hxK | ⟨a, ha, b, hb, hxy⟩
      · rcases hxK with ⟨l, _, hlk, hlS, rfl⟩
        exact ⟨l, by omega, hlS, 0, Nat.zero_le _, by simp⟩
      · rcases boundedSum_add_boundedSum ha hb with ⟨l, _, hl2K, hlS, hsum⟩
        exact ⟨l, hl2K, hlS, 0, Nat.zero_le _, by omega⟩

/-! ## Lemma Two (pp. 10–12) -/

open Classical in
/-- `A(u, x)`: the number of solutions of `n_j - n_i = u` with `n_i < n_j ≤ x` in `S` (p. 10). -/
noncomputable def diffCount (S : Set ℕ) (u x : ℕ) : ℕ :=
  #{p ∈ Icc 1 x ×ˢ Icc 1 x | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ p.2 - p.1 = u}

/-- `T(x, s) = ∑_{u = 1}^s A(u, x)^2` (p. 10). -/
noncomputable def Tsum (S : Set ℕ) (x s : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 s, (diffCount S u x : ℝ) ^ 2

lemma diffCount_mono_set {S₁ S₂ : Set ℕ} (hsub : S₁ ⊆ S₂) (u x : ℕ) :
    diffCount S₁ u x ≤ diffCount S₂ u x := by
  classical
  unfold diffCount
  exact card_le_card fun p hp ↦ by
    simp only [mem_filter] at hp ⊢
    exact ⟨hp.1, hsub hp.2.1, hsub hp.2.2.1, hp.2.2.2⟩

/-- Combinatorial lower bound for the double-entry sum table (p. 11, using rows `1, …, l`). -/
private lemma card_sumset_table_ge {n : ℕ → ℕ} (hmono : StrictMono n) (hpos : ∀ k, 1 ≤ n k)
    (x l : ℕ) :
    (∑ j ∈ range l, (countingFn (Set.range n) (x - n j) : ℝ)) -
      (∑ j ∈ range l, ∑ j' ∈ range j, (diffCount (Set.range n) (n j - n j') x : ℝ)) ≤
      (countingFn (BoundedSum (Set.range n) 2) x : ℝ) := by
  classical
  let S := Set.range n
  let row : ℕ → Finset ℕ := fun j ↦
    ({a ∈ Icc 1 (x - n j) | a ∈ S}).image (fun a ↦ n j + a)
  let rows : ℕ → Finset ℕ := fun m ↦ (range m).biUnion row
  have hrows_sub : ∀ m, rows m ⊆ {z ∈ Icc 1 x | z ∈ BoundedSum S 2} := by
    intro m z hz
    simp only [rows, mem_biUnion, mem_range, row, mem_image, mem_filter, mem_Icc] at hz
    rcases hz with ⟨j, _, a, ⟨⟨ha1, hax⟩, haS⟩, rfl⟩
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨by have := hpos j; omega, by omega⟩, ?_⟩
    exact boundedSum_add_mem (boundedSum_one.symm ▸ ⟨j, rfl⟩) haS
  have hrow_card : ∀ j, #(row j) = countingFn S (x - n j) := by
    intro j
    unfold row countingFn
    rw [card_image_of_injective _ (add_right_injective (n j))]
  have hstep : ∀ m,
      (∑ j ∈ range m, (countingFn S (x - n j) : ℝ)) -
        (∑ j ∈ range m, ∑ j' ∈ range j, (diffCount S (n j - n j') x : ℝ)) ≤
        (#(rows m) : ℝ) := by
    intro m
    induction m with
    | zero => simp [rows]
    | succ m ih =>
      have hrows_eq : rows (m + 1) = rows m ∪ row m := by
        ext z
        simp only [rows, mem_union, mem_biUnion, mem_range, Nat.lt_succ_iff]
        constructor
        · rintro ⟨j, hj, hzj⟩
          rcases lt_or_eq_of_le hj with hlt | rfl
          · exact Or.inl ⟨j, hlt, hzj⟩
          · exact Or.inr hzj
        · rintro (⟨j, hj, hzj⟩ | hzm)
          · exact ⟨j, hj.le, hzj⟩
          · exact ⟨m, le_rfl, hzm⟩
      have hcard_union : #(rows m) + #(row m) = #(rows (m + 1)) + #(rows m ∩ row m) := by
        rw [hrows_eq, card_union_add_card_inter]
      have hinter_le : #(rows m ∩ row m) ≤ ∑ j' ∈ range m, diffCount S (n m - n j') x := by
        have hsub : rows m ∩ row m ⊆ (range m).biUnion (fun j' ↦ row j' ∩ row m) := by
          intro z hz
          simp only [mem_inter, rows, mem_biUnion, mem_range] at hz ⊢
          rcases hz with ⟨⟨j', hj', hzj'⟩, hzm⟩
          exact ⟨j', hj', hzj', hzm⟩
        calc #(rows m ∩ row m)
            ≤ #((range m).biUnion (fun j' ↦ row j' ∩ row m)) := card_le_card hsub
          _ ≤ ∑ j' ∈ range m, #(row j' ∩ row m) := card_biUnion_le
          _ ≤ ∑ j' ∈ range m, diffCount S (n m - n j') x := by
                refine sum_le_sum fun j' hj' ↦ ?_
                have hjm : j' < m := mem_range.mp hj'
                have hnj_lt : n j' < n m := hmono hjm
                let D := {p ∈ Icc 1 x ×ˢ Icc 1 x |
                  p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ p.2 - p.1 = n m - n j'}
                change #(row j' ∩ row m) ≤ #D
                let f : ℕ → ℕ × ℕ := fun z ↦ (z - n m, z - n j')
                have hmaps : ∀ z ∈ row j' ∩ row m, f z ∈ D := by
                  intro z hz
                  simp only [mem_inter, row, mem_image, mem_filter, mem_Icc] at hz
                  rcases hz with ⟨⟨b, ⟨⟨hb1, hbx⟩, hbS⟩, hzb⟩, ⟨a, ⟨⟨ha1, hax⟩, haS⟩, hza⟩⟩
                  have hfa : z - n m = a := by omega
                  have hfb : z - n j' = b := by omega
                  simp only [D, f, hfa, hfb, mem_filter, mem_product, mem_Icc]
                  exact ⟨⟨⟨ha1, by omega⟩, ⟨hb1, by omega⟩⟩, haS, hbS, by omega, by omega⟩
                have hinj : Set.InjOn f (row j' ∩ row m : Finset ℕ) := by
                  intro z₁ hz₁ z₂ hz₂ hEq
                  have hz₁' : z₁ ∈ row j' ∩ row m := Finset.mem_coe.mp hz₁
                  have hz₂' : z₂ ∈ row j' ∩ row m := Finset.mem_coe.mp hz₂
                  simp only [mem_inter, row, mem_image, mem_filter, mem_Icc] at hz₁' hz₂'
                  rcases hz₁'.2 with ⟨a₁, _, hza₁⟩
                  rcases hz₂'.2 with ⟨a₂, _, hza₂⟩
                  have h1 : (f z₁).1 = (f z₂).1 := congrArg Prod.fst hEq
                  simp only [f] at h1
                  omega
                exact card_le_card_of_injOn f hmaps hinj
      rw [sum_range_succ, sum_range_succ] at *
      have hcard_R : (#(rows m) : ℝ) + (#(row m) : ℝ) =
          (#(rows (m + 1)) : ℝ) + (#(rows m ∩ row m) : ℝ) := by exact_mod_cast hcard_union
      have hinter_R : (#(rows m ∩ row m) : ℝ) ≤
          ∑ j' ∈ range m, (diffCount S (n m - n j') x : ℝ) := by exact_mod_cast hinter_le
      rw [hrow_card] at hcard_R
      linarith
  have hle_count : (#(rows l) : ℝ) ≤ (countingFn (BoundedSum S 2) x : ℝ) := by
    have : #(rows l) ≤ countingFn (BoundedSum S 2) x := by
      unfold countingFn
      exact card_le_card (hrows_sub l)
    exact_mod_cast this
  exact (hstep l).trans hle_count

/-- Grouping the double sum of `A(n_j - n_{j'}, x)` over `j' < j < l` yields
`∑_{u = 1}^{n_{l-1}} A(u, x) A(u, n_{l-1})` (p. 11). -/
private lemma double_sum_diffCount_eq {n : ℕ → ℕ} (hmono : StrictMono n) (hpos : ∀ k, 1 ≤ n k)
    (x l : ℕ) (hl : 1 ≤ l) :
    (∑ j ∈ range l, ∑ j' ∈ range j, (diffCount (Set.range n) (n j - n j') x : ℝ)) =
      ∑ u ∈ Icc 1 (n (l - 1)),
        (diffCount (Set.range n) u x : ℝ) * (diffCount (Set.range n) u (n (l - 1)) : ℝ) := by
  classical
  let S := Set.range n
  -- Count pairs (j', j) with j' < j < l grouped by u = n j - n j'
  let pairs := (range l ×ˢ range l).filter (fun p ↦ p.1 < p.2)
  have h1 : ∑ j ∈ range l, ∑ j' ∈ range j, (diffCount S (n j - n j') x : ℝ) =
      ∑ p ∈ pairs, (diffCount S (n p.2 - n p.1) x : ℝ) := by
    have hswap : pairs = ((range l).sigma (fun j ↦ range j)).map
        ⟨fun q ↦ (q.2, q.1), fun q₁ q₂ h ↦ by
          cases q₁; cases q₂; simp only [Prod.mk.injEq] at h; ext <;> simp [h]⟩ := by
      ext ⟨j', j⟩
      simp only [pairs, mem_filter, mem_product, mem_range, Finset.mem_map, mem_sigma, Sigma.exists]
      constructor
      · rintro ⟨⟨hj', hj⟩, hlt⟩
        exact ⟨j, j', ⟨hj, hlt⟩, rfl⟩
      · rintro ⟨j₁, j₂, ⟨hj₁, hlt⟩, hEq⟩
        cases hEq
        exact ⟨⟨hlt.trans hj₁, hj₁⟩, hlt⟩
    rw [hswap, sum_map, sum_sigma]
    rfl
  rw [h1]
  have hmaps : ∀ p ∈ pairs, n p.2 - n p.1 ∈ Icc 1 (n (l - 1)) := by
    intro p hp
    simp only [pairs, mem_filter, mem_product, mem_range] at hp
    have hlt : n p.1 < n p.2 := hmono hp.2
    have hle : n p.2 ≤ n (l - 1) := hmono.monotone (by omega)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun u hu ↦ ?_
  have hcongr : ∑ p ∈ pairs with n p.2 - n p.1 = u, (diffCount S (n p.2 - n p.1) x : ℝ) =
      ∑ p ∈ pairs with n p.2 - n p.1 = u, (diffCount S u x : ℝ) :=
    sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]
  rw [hcongr, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  -- Bijection between {p ∈ pairs | n p.2 - n p.1 = u} and diffCount S u (n (l - 1))
  unfold diffCount
  refine card_bij (fun p _ ↦ (n p.1, n p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [pairs, mem_filter, mem_product, mem_range] at hp
    obtain ⟨⟨⟨hp1, hp2⟩, hlt⟩, hdiff⟩ := hp
    simp only [mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨hpos p.1, hmono.monotone (by omega)⟩, ⟨hpos p.2, hmono.monotone (by omega)⟩⟩,
      ⟨p.1, rfl⟩, ⟨p.2, rfl⟩, hmono hlt, hdiff⟩
  · intro p₁ _ p₂ _ hEq
    simp only [Prod.mk.injEq] at hEq
    exact Prod.ext (hmono.injective hEq.1) (hmono.injective hEq.2)
  · intro q hq
    simp only [mem_filter, mem_product, mem_Icc, Set.mem_range] at hq
    obtain ⟨⟨⟨_, hq1le⟩, ⟨_, hq2le⟩⟩, ⟨i, hi⟩, ⟨j, hj⟩, hlt, hdiff⟩ := hq
    refine ⟨(i, j), ?_, Prod.ext hi hj⟩
    simp only [pairs, mem_filter, mem_product, mem_range]
    have hij : i < j := hmono.lt_iff_lt.mp (by omega)
    have hjl : j < l := by
      have : j ≤ l - 1 := hmono.le_iff_le.mp (by omega)
      omega
    exact ⟨⟨⟨hij.trans hjl, hjl⟩, hij⟩, by omega⟩

/-- **Lemma Two (Лемма вторая, pp. 10–12), density part.**
Under the hypotheses of Lemma 2, the set of sums of at most `2` elements of `{n_k}` has
positive lower asymptotic density. -/
theorem lemma_two_sumset_density {n : ℕ → ℕ} (hmono : StrictMono n) (hpos : ∀ k, 1 ≤ n k)
    {φ : ℝ → ℝ} (hφ_mono : Monotone φ) (hφ_pos : ∀ᶠ x : ℝ in atTop, 0 < φ x)
    (hφ_o : Tendsto (fun x : ℝ ↦ φ x / Real.sqrt x) atTop (𝓝 0))
    {C k : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hn : ∀ᶠ j : ℕ in atTop, (n j : ℝ) ≤ C * (j + 1 : ℝ) * φ (j + 1 : ℝ))
    (hT : ∀ᶠ x : ℕ in atTop, ∀ s : ℕ,
      Tsum (Set.range n) x s ≤ k * (s : ℝ) * (x : ℝ) ^ 2 / (φ x) ^ 4) :
    ∃ δ > 0, HasLowerDensityGt (BoundedSum (Set.range n) 2) δ := by
  classical
  let S := Set.range n
  have hle_id : ∀ j, j + 1 ≤ n j := by
    intro j
    induction j with
    | zero => exact hpos 0
    | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hmono (Nat.lt_succ_self j)))
  -- Split on whether φ is bounded above or tends to +∞
  by_cases hbdd : ∃ B : ℝ, ∀ x : ℝ, φ x ≤ B
  · obtain ⟨B, hB⟩ := hbdd
    set B' := max B 1 with hB'_def
    have hB'pos : 0 < B' := lt_of_lt_of_le one_pos (le_max_right B 1)
    rw [eventually_atTop] at hn
    obtain ⟨J₀, hJ₀⟩ := hn
    have hCB'pos : 0 < C * B' := mul_pos hC hB'pos
    refine ⟨1 / (4 * C * B'), by positivity, 1 / (2 * C * B'), by
      change 1 / (4 * C * B') < 1 / (2 * C * B')
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith, ?_⟩
    let M₀ : ℕ := max (⌈(J₀ + 2 : ℝ) * (C * B')⌉₊ + 1) (⌈4 * C * B'⌉₊ + 1)
    refine eventually_atTop.mpr ⟨M₀, fun x hx ↦ ?_⟩
    set m := ⌊(x : ℝ) / (C * B')⌋₊ with hm_def
    have hx_div_ge_J : ((J₀ + 2 : ℕ) : ℝ) ≤ (x : ℝ) / (C * B') := by
      rw [le_div_iff₀ hCB'pos, Nat.cast_add, Nat.cast_ofNat]
      have h1 : ⌈(J₀ + 2 : ℝ) * (C * B')⌉₊ ≤ x := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hx_div_ge_4 : (4 : ℝ) ≤ (x : ℝ) / (C * B') := by
      rw [le_div_iff₀ hCB'pos]
      have h1 : ⌈4 * C * B'⌉₊ ≤ x := by omega
      have h2 : 4 * (C * B') = 4 * C * B' := by ring
      rw [h2]
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hm_ge_J : J₀ + 2 ≤ m := Nat.le_floor hx_div_ge_J
    have hm_ge_4 : 4 ≤ m := Nat.le_floor hx_div_ge_4
    have hnm_le : n (m - 1) ≤ x := by
      have hJ := hJ₀ (m - 1) (by omega)
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
      rw [hcast] at hJ
      have hφ_le : φ (m : ℝ) ≤ B' := (hB (m : ℝ)).trans (le_max_left B 1)
      have hm_le_div : (m : ℝ) ≤ (x : ℝ) / (C * B') := Nat.floor_le (by positivity)
      have hprod : C * (m : ℝ) * φ (m : ℝ) ≤ (x : ℝ) := by
        have h1 : C * (m : ℝ) * φ (m : ℝ) ≤ C * (m : ℝ) * B' :=
          mul_le_mul_of_nonneg_left hφ_le (by positivity)
        have h2 : (m : ℝ) * (C * B') ≤ (x : ℝ) := (le_div_iff₀ hCB'pos).mp hm_le_div
        linarith
      exact_mod_cast (hJ.trans hprod)
    have hcnt_S : m ≤ countingFn S x := by
      have := countingFn_mono (S := S) hnm_le
      rw [countingFn_range_strictMono hmono hpos (m - 1)] at this
      omega
    have hcnt_S2 : countingFn S x ≤ countingFn (BoundedSum S 2) x := by
      unfold countingFn
      exact card_le_card fun a ha ↦ by
        simp only [mem_filter] at ha ⊢
        exact ⟨ha.1, boundedSum_mono (by norm_num : 1 ≤ 2) (boundedSum_one.symm ▸ ha.2)⟩
    have hm_gt : (x : ℝ) / (C * B') - 1 < (m : ℝ) := by
      have := Nat.lt_floor_add_one ((x : ℝ) / (C * B'))
      linarith
    have hcntR : (m : ℝ) ≤ (countingFn (BoundedSum S 2) x : ℝ) := by
      exact_mod_cast (hcnt_S.trans hcnt_S2)
    have hEq : 1 / (2 * C * B') * (x : ℝ) = (1 / 2 : ℝ) * ((x : ℝ) / (C * B')) := by ring
    linarith
  · push Not at hbdd
    -- φ is monotone and unbounded above, so Tendsto φ atTop atTop
    have hφ_top : Tendsto φ atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      obtain ⟨x₀, hx₀⟩ := hbdd B
      exact ⟨x₀, fun x hx ↦ hx₀.le.trans (hφ_mono hx)⟩
    have hφ_nat_top : Tendsto (fun m : ℕ ↦ φ (m : ℝ)) atTop atTop :=
      hφ_top.comp tendsto_natCast_atTop_atTop
    -- Auxiliary limit: (φ x)^2 / x → 0
    have hφ_sq_o : Tendsto (fun x : ℝ ↦ (φ x) ^ 2 / x) atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ ↦ (φ x / Real.sqrt x) ^ 2) atTop (𝓝 (0 ^ 2)) :=
        hφ_o.pow 2
      rw [zero_pow (by norm_num)] at hsq
      refine hsq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, Real.sq_sqrt hx.le]
    -- Also φ x / x → 0
    have hφ_div_o : Tendsto (fun x : ℝ ↦ φ x / x) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hφ_o
      · filter_upwards [hφ_pos, eventually_gt_atTop (0 : ℝ)] with x hxφ hx
        exact div_nonneg hxφ.le hx.le
      · filter_upwards [hφ_pos, eventually_ge_atTop (1 : ℝ)] with x hxφ hx
        have hsqrt_le : Real.sqrt x ≤ x := by
          have : Real.sqrt x ≤ Real.sqrt (x * x) := Real.sqrt_le_sqrt (by nlinarith)
          rwa [Real.sqrt_mul_self (by linarith)] at this
        exact div_le_div_of_nonneg_left hxφ.le (Real.sqrt_pos.mpr (by linarith)) hsqrt_le
    -- Set α = 3 / (16 * k * C ^ 3)
    set α : ℝ := 3 / (16 * k * C ^ 3) with hα_def
    have hα_pos : 0 < α := by positivity
    -- Extract thresholds J₀, X_T, X_pos
    rw [eventually_atTop] at hn hT hφ_pos
    obtain ⟨J₀, hJ₀⟩ := hn
    obtain ⟨X_T, hX_T⟩ := hT
    obtain ⟨X_pos, hX_pos⟩ := hφ_pos
    -- Lower bound on countingFn S y for sufficiently large y
    have hcount_lower : ∀ᶠ y : ℕ in atTop,
        (2 / 3 : ℝ) * (y : ℝ) / (C * φ (y : ℝ)) ≤ (countingFn S y : ℝ) := by
      have h1 : ∀ᶠ y : ℕ in atTop, (2 : ℝ) ≤ C * φ (y : ℝ) :=
        (hφ_nat_top.const_mul_atTop hC).eventually (eventually_ge_atTop 2)
      have h2 : ∀ᶠ y : ℕ in atTop, (max (J₀ + 2) 12 : ℝ) ≤ (y : ℝ) / (C * φ (y : ℝ)) := by
        have hinv : Tendsto (fun y : ℝ ↦ y / (C * φ y)) atTop atTop := by
          have hpos' : Tendsto (fun y : ℝ ↦ C * (φ y / y)) atTop (𝓝 0) := by
            simpa using hφ_div_o.const_mul C
          have hpos_ev : ∀ᶠ y : ℝ in atTop, 0 < C * (φ y / y) := by
            filter_upwards [eventually_ge_atTop X_pos, eventually_gt_atTop (0 : ℝ)] with y hy1 hy2
            exact mul_pos hC (div_pos (hX_pos y hy1) hy2)
          have := Tendsto.inv_tendsto_nhdsGT_zero
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpos' hpos_ev)
          refine this.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
          simp only [Pi.inv_apply]
          field_simp
        exact (hinv.comp tendsto_natCast_atTop_atTop).eventually
          (eventually_ge_atTop (max (J₀ + 2) 12 : ℝ))
      filter_upwards [h1, h2] with y hy1 hy2
      have hCφ_pos : 0 < C * φ (y : ℝ) := by linarith
      set m := ⌊(y : ℝ) / (C * φ (y : ℝ))⌋₊ with hm_def
      have hm_ge_J : J₀ + 2 ≤ m := by
        have hle : ((J₀ + 2 : ℕ) : ℝ) ≤ (y : ℝ) / (C * φ (y : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_ofNat]
          exact (le_max_left (J₀ + 2 : ℝ) 12).trans hy2
        exact Nat.le_floor hle
      have hm_ge_12 : 12 ≤ m := by
        have hle : ((12 : ℕ) : ℝ) ≤ (y : ℝ) / (C * φ (y : ℝ)) := by
          rw [Nat.cast_ofNat]
          exact (le_max_right (J₀ + 2 : ℝ) 12).trans hy2
        exact Nat.le_floor hle
      have hm_le_y : (m : ℝ) ≤ (y : ℝ) := by
        have h1' : (m : ℝ) ≤ (y : ℝ) / (C * φ (y : ℝ)) := Nat.floor_le (by positivity)
        have h2' : (y : ℝ) / (C * φ (y : ℝ)) ≤ (y : ℝ) := by
          rw [div_le_iff₀ hCφ_pos]
          nlinarith
        exact h1'.trans h2'
      have hnm_le : n (m - 1) ≤ y := by
        have hJ := hJ₀ (m - 1) (by omega)
        have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
        rw [hcast] at hJ
        have hφ_le : φ (m : ℝ) ≤ φ (y : ℝ) := hφ_mono hm_le_y
        have hm_le_div : (m : ℝ) ≤ (y : ℝ) / (C * φ (y : ℝ)) := Nat.floor_le (by positivity)
        have hprod : C * (m : ℝ) * φ (m : ℝ) ≤ (y : ℝ) := by
          have h3 : C * (m : ℝ) * φ (m : ℝ) ≤ C * (m : ℝ) * φ (y : ℝ) :=
            mul_le_mul_of_nonneg_left hφ_le (by positivity)
          have h4 : C * (m : ℝ) * φ (y : ℝ) ≤ (y : ℝ) := by
            have := (le_div_iff₀ hCφ_pos).mp hm_le_div
            linarith
          exact h3.trans h4
        exact_mod_cast (hJ.trans hprod)
      have hcnt_ge : m ≤ countingFn S y := by
        have := countingFn_mono (S := S) hnm_le
        rw [countingFn_range_strictMono hmono hpos (m - 1)] at this
        omega
      have hm_gt : (y : ℝ) / (C * φ (y : ℝ)) - 1 < (m : ℝ) := by
        have := Nat.lt_floor_add_one ((y : ℝ) / (C * φ (y : ℝ)))
        linarith
      have h12 : (12 : ℝ) ≤ (y : ℝ) / (C * φ (y : ℝ)) :=
        (le_max_right (J₀ + 2 : ℝ) 12).trans hy2
      have hcntR : (m : ℝ) ≤ (countingFn S y : ℝ) := by exact_mod_cast hcnt_ge
      have hEq : (2 / 3 : ℝ) * (y : ℝ) / (C * φ (y : ℝ)) =
          (2 / 3 : ℝ) * ((y : ℝ) / (C * φ (y : ℝ))) := by ring
      linarith
    -- Now prove the main density bound for sufficiently large x
    refine ⟨9 / (512 * k * C ^ 4), by positivity, 9 / (256 * k * C ^ 4), by
      change 9 / (512 * k * C ^ 4) < 9 / (256 * k * C ^ 4)
      have : (0 : ℝ) < k * C ^ 4 := by positivity
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith, ?_⟩
    rw [eventually_atTop] at hcount_lower
    obtain ⟨Y₀, hY₀⟩ := hcount_lower
    let L₀ : ℕ := max (max (J₀ + 2) (max X_T 4)) ⌈max X_pos 1⌉₊
    have hev_l : ∀ᶠ x : ℕ in atTop, (L₀ : ℝ) ≤ α * φ (x : ℝ) :=
      (hφ_nat_top.const_mul_atTop hα_pos).eventually (eventually_ge_atTop (L₀ : ℝ))
    have hev_sq : ∀ᶠ x : ℕ in atTop, (φ (x : ℝ)) ^ 2 / (x : ℝ) ≤ 1 / (4 * C * α) :=
      (hφ_sq_o.comp tendsto_natCast_atTop_atTop).eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * C * α))) |>.mono fun _ h ↦ h.le
    have hev_sqrt : ∀ᶠ x : ℕ in atTop, α * φ (x : ℝ) ≤ (x : ℝ) := by
      have h1 : ∀ᶠ x : ℕ in atTop, φ (x : ℝ) / (x : ℝ) ≤ 1 / α :=
        (hφ_div_o.comp tendsto_natCast_atTop_atTop).eventually
          (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / α)) |>.mono fun _ h ↦ h.le
      filter_upwards [h1, eventually_ge_atTop 1] with x hx1 hx2
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx2
      have := (div_le_iff₀ hxpos).mp hx1
      have h2 := mul_le_mul_of_nonneg_left this hα_pos.le
      have : α * (1 / α * (x : ℝ)) = (x : ℝ) := by field_simp
      linarith
    have hev_x : ∀ᶠ x : ℕ in atTop, max (max X_T (4 * Y₀ + 4)) ⌈max X_pos 1⌉₊ ≤ x :=
      eventually_ge_atTop _
    filter_upwards [hev_l, hev_sq, hev_sqrt, hev_x] with x hxl hxsq hxsqrt hxx
    have hx_ge_XT : X_T ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxx
    have hx_ge_Y : 4 * Y₀ + 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxx
    have hx_ge_Xpos : X_pos ≤ (x : ℝ) := by
      have h1 : ⌈max X_pos 1⌉₊ ≤ x := le_trans (le_max_right _ _) hxx
      exact le_trans (le_max_left X_pos 1) ((Nat.le_ceil _).trans (by exact_mod_cast h1))
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hφx_pos : 0 < φ (x : ℝ) := hX_pos (x : ℝ) hx_ge_Xpos
    set l := ⌊α * φ (x : ℝ)⌋₊ with hl_def
    have hl_ge_L₀ : L₀ ≤ l := Nat.le_floor hxl
    have hl_ge_4 : 4 ≤ l := le_trans (le_trans (le_max_right X_T 4)
      (le_trans (le_max_right (J₀ + 2) _) (le_max_left _ _))) hl_ge_L₀
    have hl_ge_J : J₀ + 2 ≤ l :=
      le_trans (le_trans (le_max_left (J₀ + 2) _) (le_max_left _ _)) hl_ge_L₀
    have hl_ge_XT : X_T ≤ l := le_trans (le_trans (le_max_left X_T 4)
      (le_trans (le_max_right (J₀ + 2) _) (le_max_left _ _))) hl_ge_L₀
    have hl_ge_Xpos : X_pos ≤ (l : ℝ) := by
      have h1 : ⌈max X_pos 1⌉₊ ≤ l := le_trans (le_max_right _ _) hl_ge_L₀
      exact le_trans (le_max_left X_pos 1) ((Nat.le_ceil _).trans (by exact_mod_cast h1))
    have hl_le : (l : ℝ) ≤ α * φ (x : ℝ) := Nat.floor_le (by positivity)
    have hl_ge_three_fourths : (3 / 4 : ℝ) * (α * φ (x : ℝ)) ≤ (l : ℝ) := by
      have hlt := Nat.lt_floor_add_one (α * φ (x : ℝ))
      have h4 : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_ge_4
      linarith
    have hφl_pos : 0 < φ (l : ℝ) := hX_pos (l : ℝ) hl_ge_Xpos
    -- Upper bound on n (l - 1)
    have hnl_upper : (n (l - 1) : ℝ) ≤ C * (l : ℝ) * φ (l : ℝ) := by
      have hJ := hJ₀ (l - 1) (by omega)
      have hcast : ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]; ring
      rwa [hcast] at hJ
    have hnl_le_quarter : (n (l - 1) : ℝ) ≤ (x : ℝ) / 4 := by
      have hφl_le_φx : φ (l : ℝ) ≤ φ (x : ℝ) := hφ_mono (hl_le.trans hxsqrt)
      have h1 : C * (l : ℝ) * φ (l : ℝ) ≤ C * (α * φ (x : ℝ)) * φ (x : ℝ) := by
        have := mul_le_mul hl_le hφl_le_φx hφl_pos.le (by positivity)
        have := mul_le_mul_of_nonneg_left this hC.le
        linarith
      have h2 : (φ (x : ℝ)) ^ 2 ≤ (x : ℝ) / (4 * C * α) := by
        have := (div_le_iff₀ hx_pos).mp hxsq
        have hEq : 1 / (4 * C * α) * (x : ℝ) = (x : ℝ) / (4 * C * α) := by ring
        linarith
      have h3 : C * α * (φ (x : ℝ)) ^ 2 ≤ (x : ℝ) / 4 := by
        have := mul_le_mul_of_nonneg_left h2 (mul_pos hC hα_pos).le
        have hEq : C * α * ((x : ℝ) / (4 * C * α)) = (x : ℝ) / 4 := by field_simp
        linarith
      have hEq2 : C * (α * φ (x : ℝ)) * φ (x : ℝ) = C * α * (φ (x : ℝ)) ^ 2 := by ring
      linarith
    -- Lower bound on n (l - 1): n (l - 1) ≥ l
    have hnl_ge_l : l ≤ n (l - 1) := by
      have := hle_id (l - 1)
      omega
    -- Lower bound on ∑_{j < l} countingFn S (x - n j)
    have hmain_sum : (3 / 8 : ℝ) * α * (x : ℝ) / C ≤
        ∑ j ∈ range l, (countingFn S (x - n j) : ℝ) := by
      have hrow_ge : ∀ j ∈ range l, (1 / 2 : ℝ) * (x : ℝ) / (C * φ (x : ℝ)) ≤
          (countingFn S (x - n j) : ℝ) := by
        intro j hj
        have hjl : j ≤ l - 1 := by have := mem_range.mp hj; omega
        have hnj_le : n j ≤ n (l - 1) := hmono.monotone hjl
        have hnj_le_q : (n j : ℝ) ≤ (x : ℝ) / 4 :=
          (by exact_mod_cast hnj_le : (n j : ℝ) ≤ n (l - 1)).trans hnl_le_quarter
        have hsub_ge_34 : (3 / 4 : ℝ) * (x : ℝ) ≤ ((x - n j : ℕ) : ℝ) := by
          have hnj_le_x : n j ≤ x := by
            have : (n j : ℝ) ≤ (x : ℝ) := by linarith
            exact_mod_cast this
          rw [Nat.cast_sub hnj_le_x]
          linarith
        have hsub_ge_Y : Y₀ ≤ x - n j := by
          have : (Y₀ : ℝ) ≤ ((x - n j : ℕ) : ℝ) := by
            have hY_R : (4 * Y₀ + 4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge_Y
            linarith
          exact_mod_cast this
        have hcnt := hY₀ (x - n j) hsub_ge_Y
        have hφ_sub_le : φ ((x - n j : ℕ) : ℝ) ≤ φ (x : ℝ) :=
          hφ_mono (by exact_mod_cast Nat.sub_le x (n j))
        have hφ_sub_pos : 0 < φ ((x - n j : ℕ) : ℝ) := by
          have hl_le_sub : (l : ℝ) ≤ ((x - n j : ℕ) : ℝ) := by
            have : (l : ℝ) ≤ (n (l - 1) : ℝ) := by exact_mod_cast hnl_ge_l
            linarith
          exact hX_pos _ (hl_ge_Xpos.trans hl_le_sub)
        have h1 : (2 / 3 : ℝ) * ((3 / 4 : ℝ) * (x : ℝ)) / (C * φ (x : ℝ)) ≤
            (2 / 3 : ℝ) * ((x - n j : ℕ) : ℝ) / (C * φ ((x - n j : ℕ) : ℝ)) := by
          calc (2 / 3 : ℝ) * ((3 / 4 : ℝ) * (x : ℝ)) / (C * φ (x : ℝ))
              ≤ (2 / 3 : ℝ) * ((x - n j : ℕ) : ℝ) / (C * φ (x : ℝ)) := by
                gcongr
            _ ≤ (2 / 3 : ℝ) * ((x - n j : ℕ) : ℝ) / (C * φ ((x - n j : ℕ) : ℝ)) := by
                gcongr
        have h2 : (2 / 3 : ℝ) * ((3 / 4 : ℝ) * (x : ℝ)) / (C * φ (x : ℝ)) =
            (1 / 2 : ℝ) * (x : ℝ) / (C * φ (x : ℝ)) := by ring
        linarith
      calc (3 / 8 : ℝ) * α * (x : ℝ) / C
          = (3 / 4 : ℝ) * (α * φ (x : ℝ)) * ((1 / 2 : ℝ) * (x : ℝ) / (C * φ (x : ℝ))) := by
            field_simp; ring
        _ ≤ (l : ℝ) * ((1 / 2 : ℝ) * (x : ℝ) / (C * φ (x : ℝ))) := by
            gcongr
        _ = ∑ _j ∈ range l, ((1 / 2 : ℝ) * (x : ℝ) / (C * φ (x : ℝ))) := by
            simp [sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ range l, (countingFn S (x - n j) : ℝ) := sum_le_sum hrow_ge
    -- Error term bound via Cauchy-Schwarz
    have herr : (∑ j ∈ range l, ∑ j' ∈ range j, (diffCount S (n j - n j') x : ℝ)) ≤
        α ^ 2 * C ^ 2 * k * (x : ℝ) := by
      rw [double_sum_diffCount_eq hmono hpos x l (by omega)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 (n (l - 1)))
        (fun u ↦ (diffCount S u x : ℝ)) (fun u ↦ (diffCount S u (n (l - 1)) : ℝ))
      have hsum_nn : 0 ≤ ∑ u ∈ Icc 1 (n (l - 1)),
          (diffCount S u x : ℝ) * (diffCount S u (n (l - 1)) : ℝ) :=
        sum_nonneg fun _ _ ↦ by positivity
      have hT1 : Tsum S x (n (l - 1)) ≤ k * (n (l - 1) : ℝ) * (x : ℝ) ^ 2 / (φ (x : ℝ)) ^ 4 :=
        hX_T x hx_ge_XT (n (l - 1))
      have hT2 : Tsum S (n (l - 1)) (n (l - 1)) ≤
          k * (n (l - 1) : ℝ) * (n (l - 1) : ℝ) ^ 2 / (φ (n (l - 1) : ℝ)) ^ 4 :=
        hX_T (n (l - 1)) (hl_ge_XT.trans hnl_ge_l) (n (l - 1))
      have hT1_nn : 0 ≤ Tsum S x (n (l - 1)) := sum_nonneg fun _ _ ↦ sq_nonneg _
      have hT2_nn : 0 ≤ Tsum S (n (l - 1)) (n (l - 1)) := sum_nonneg fun _ _ ↦ sq_nonneg _
      have hφnl_ge : φ (l : ℝ) ≤ φ (n (l - 1) : ℝ) := hφ_mono (by exact_mod_cast hnl_ge_l)
      have hφnl_pos : 0 < φ (n (l - 1) : ℝ) := lt_of_lt_of_le hφl_pos hφnl_ge
      have hratio_nl : (n (l - 1) : ℝ) / φ (n (l - 1) : ℝ) ≤ C * α * φ (x : ℝ) := by
        rw [div_le_iff₀ hφnl_pos]
        calc (n (l - 1) : ℝ) ≤ C * (l : ℝ) * φ (l : ℝ) := hnl_upper
          _ ≤ C * (α * φ (x : ℝ)) * φ (n (l - 1) : ℝ) := by
              have := mul_le_mul hl_le hφnl_ge hφl_pos.le (by positivity)
              have := mul_le_mul_of_nonneg_left this hC.le
              linarith
          _ = C * α * φ (x : ℝ) * φ (n (l - 1) : ℝ) := by ring
      have hprod_le : Tsum S x (n (l - 1)) * Tsum S (n (l - 1)) (n (l - 1)) ≤
          (α ^ 2 * C ^ 2 * k * (x : ℝ)) ^ 2 := by
        calc Tsum S x (n (l - 1)) * Tsum S (n (l - 1)) (n (l - 1))
            ≤ (k * (n (l - 1) : ℝ) * (x : ℝ) ^ 2 / (φ (x : ℝ)) ^ 4) *
                (k * (n (l - 1) : ℝ) * (n (l - 1) : ℝ) ^ 2 / (φ (n (l - 1) : ℝ)) ^ 4) :=
              mul_le_mul hT1 hT2 hT2_nn (by positivity)
          _ = (k * (x : ℝ) / (φ (x : ℝ)) ^ 2) ^ 2 *
                ((n (l - 1) : ℝ) / φ (n (l - 1) : ℝ)) ^ 4 := by
              field_simp
          _ ≤ (k * (x : ℝ) / (φ (x : ℝ)) ^ 2) ^ 2 * (C * α * φ (x : ℝ)) ^ 4 := by
              gcongr
          _ = (α ^ 2 * C ^ 2 * k * (x : ℝ)) ^ 2 := by
              field_simp
      have hsq_le : (∑ u ∈ Icc 1 (n (l - 1)),
          (diffCount (Set.range n) u x : ℝ) * (diffCount (Set.range n) u (n (l - 1)) : ℝ)) ^ 2 ≤
          (α ^ 2 * C ^ 2 * k * (x : ℝ)) ^ 2 := hcs.trans hprod_le
      exact (sq_le_sq₀ hsum_nn (by positivity)).mp hsq_le
    have htable := card_sumset_table_ge hmono hpos x l
    have halg : 9 / (256 * k * C ^ 4) * (x : ℝ) =
        (3 / 8 : ℝ) * α * (x : ℝ) / C - α ^ 2 * C ^ 2 * k * (x : ℝ) := by
      rw [hα_def]; field_simp; ring
    linarith

/-- Helper: if `BoundedSum S m` has a bounded representation `(L, A)`, then `S` has a bounded
representation `(m * L, A)`. -/
lemma hasBoundedRepr_of_boundedSum {S : Set ℕ} {m L A : ℕ}
    (h : HasBoundedRepr (BoundedSum S m) L A) : HasBoundedRepr S (m * L) A := by
  intro x
  obtain ⟨l, hlen, hlB, r, hr, hsum⟩ := h x
  have hex : ∀ (ls : List ℕ), (∀ a ∈ ls, a ∈ BoundedSum S m) →
      ∃ l' : List ℕ, l'.length ≤ m * ls.length ∧ (∀ b ∈ l', b ∈ S) ∧ l'.sum = ls.sum := by
    intro ls
    induction ls with
    | nil => intro _; exact ⟨[], by simp, by simp, by simp⟩
    | cons a t ih =>
      intro hat
      obtain ⟨la, _, hlam, hlaS, hlasum⟩ := hat a (by simp)
      obtain ⟨lt', hltlen, hltS, hltsum⟩ := ih (fun b hb ↦ hat b (by simp [hb]))
      refine ⟨la ++ lt', ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        nlinarith
      · intro b hb
        simp only [List.mem_append] at hb
        rcases hb with hb | hb
        · exact hlaS b hb
        · exact hltS b hb
      · simp [hlasum, hltsum]
  obtain ⟨l', hl'len, hl'S, hl'sum⟩ := hex l hlB
  exact ⟨l', hl'len.trans (Nat.mul_le_mul_left m hlen), hl'S, r, hr, by omega⟩

/-- **Lemma Two (Лемма вторая, pp. 10–12).**
If `n_j ≤ C j φ(j)` with `φ` monotone, `φ(x) = o(√x)`, and `T(x, s) ≤ k s x² / φ(x)^4`,
then every natural number `x` decomposes as a sum of a bounded number `L` of terms of `{n_k}`
plus a summand not exceeding `A` (with `L, A` independent of `x`). -/
theorem lemma_two {n : ℕ → ℕ} (hmono : StrictMono n) (hpos : ∀ k, 1 ≤ n k)
    {φ : ℝ → ℝ} (hφ_mono : Monotone φ) (hφ_pos : ∀ᶠ x : ℝ in atTop, 0 < φ x)
    (hφ_o : Tendsto (fun x : ℝ ↦ φ x / Real.sqrt x) atTop (𝓝 0))
    {C k : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hn : ∀ᶠ j : ℕ in atTop, (n j : ℝ) ≤ C * (j + 1 : ℝ) * φ (j + 1 : ℝ))
    (hT : ∀ᶠ x : ℕ in atTop, ∀ s : ℕ,
      Tsum (Set.range n) x s ≤ k * (s : ℝ) * (x : ℝ) ^ 2 / (φ x) ^ 4) :
    ∃ L A : ℕ, HasBoundedRepr (Set.range n) L A := by
  obtain ⟨δ, hδ, hdens⟩ := lemma_two_sumset_density hmono hpos hφ_mono hφ_pos hφ_o hC hk hn hT
  have hS_pos : ∀ a ∈ Set.range n, 1 ≤ a := by rintro _ ⟨j, rfl⟩; exact hpos j
  obtain ⟨A, hrepr⟩ := first_main_lemma (fun a ha ↦ boundedSum_pos hS_pos ha) hδ hdens
  exact ⟨2 * (2 * ⌊1 / δ⌋₊), A, hasBoundedRepr_of_boundedSum hrepr⟩

/-! ## Lemma Four (pp. 12–13) -/

/-- The singular-series factor `S(u) = ∏_{p ∣ u, p odd prime} (p - 1) / (p - 2)` from
Lemmas 3 and 4 (p. 12). -/
noncomputable def brunFactor (u : ℕ) : ℝ :=
  ∏ p ∈ u.primeFactors.filter (· ≠ 2), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- The auxiliary product `P(u) = ∏_{p ∣ u, p odd prime} (1 + 1 / p)` used in Lemma 4 (p. 12). -/
noncomputable def auxP (u : ℕ) : ℝ :=
  ∏ p ∈ u.primeFactors.filter (· ≠ 2), (1 + 1 / (p : ℝ))

private lemma sum_powerset_prod_mul (F : Finset ℕ) (f : ℕ → ℝ) :
    ∑ T₁ ∈ F.powerset, ∑ T₂ ∈ F.powerset,
      (∏ p ∈ T₁, f p) * (∏ p ∈ T₂, f p) * (∏ p ∈ T₁ ∪ T₂, f p) =
      ∏ p ∈ F, (1 + 2 * (f p) ^ 2 + (f p) ^ 3) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [prod_insert ha, ← ih]
    have hps : (insert a F).powerset = F.powerset ∪ F.powerset.image (insert a) :=
      powerset_insert F a
    have hdisj : Disjoint F.powerset (F.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rw [mem_image] at hT2
      obtain ⟨U, _, rfl⟩ := hT2
      exact ha (mem_powerset.mp hT1 (mem_insert_self a U))
    have hinj : Set.InjOn (insert a) (F.powerset : Set (Finset ℕ)) := by
      intro U hU V hV hEq
      have haU : a ∉ U := fun h ↦ ha (mem_powerset.mp (Finset.mem_coe.mp hU) h)
      have haV : a ∉ V := fun h ↦ ha (mem_powerset.mp (Finset.mem_coe.mp hV) h)
      have := congrArg (fun S ↦ S.erase a) hEq
      simpa [erase_insert haU, erase_insert haV] using this
    have hsplit : ∀ g : Finset ℕ → ℝ,
        ∑ T ∈ (insert a F).powerset, g T =
          ∑ T ∈ F.powerset, g T + ∑ T ∈ F.powerset, g (insert a T) := by
      intro g
      rw [hps, sum_union hdisj, sum_image hinj]
    rw [hsplit]
    simp_rw [hsplit]
    have hA : ∀ T₁ ∈ F.powerset, ∀ T₂ ∈ F.powerset,
        (∏ p ∈ T₁, f p) * (∏ p ∈ insert a T₂, f p) * (∏ p ∈ T₁ ∪ insert a T₂, f p) =
        (f a) ^ 2 * ((∏ p ∈ T₁, f p) * (∏ p ∈ T₂, f p) * (∏ p ∈ T₁ ∪ T₂, f p)) := by
      intro T₁ hT₁ T₂ hT₂
      have ha1 : a ∉ T₁ := fun h ↦ ha (mem_powerset.mp hT₁ h)
      have ha2 : a ∉ T₂ := fun h ↦ ha (mem_powerset.mp hT₂ h)
      have ha12 : a ∉ T₁ ∪ T₂ := by simp [ha1, ha2]
      rw [union_insert, prod_insert ha2, prod_insert ha12]
      ring
    have hB : ∀ T₁ ∈ F.powerset, ∀ T₂ ∈ F.powerset,
        (∏ p ∈ insert a T₁, f p) * (∏ p ∈ T₂, f p) * (∏ p ∈ insert a T₁ ∪ T₂, f p) =
        (f a) ^ 2 * ((∏ p ∈ T₁, f p) * (∏ p ∈ T₂, f p) * (∏ p ∈ T₁ ∪ T₂, f p)) := by
      intro T₁ hT₁ T₂ hT₂
      have ha1 : a ∉ T₁ := fun h ↦ ha (mem_powerset.mp hT₁ h)
      have ha2 : a ∉ T₂ := fun h ↦ ha (mem_powerset.mp hT₂ h)
      have ha12 : a ∉ T₁ ∪ T₂ := by simp [ha1, ha2]
      rw [insert_union, prod_insert ha1, prod_insert ha12]
      ring
    have hC : ∀ T₁ ∈ F.powerset, ∀ T₂ ∈ F.powerset,
        (∏ p ∈ insert a T₁, f p) * (∏ p ∈ insert a T₂, f p) *
          (∏ p ∈ insert a T₁ ∪ insert a T₂, f p) =
        (f a) ^ 3 * ((∏ p ∈ T₁, f p) * (∏ p ∈ T₂, f p) * (∏ p ∈ T₁ ∪ T₂, f p)) := by
      intro T₁ hT₁ T₂ hT₂
      have ha1 : a ∉ T₁ := fun h ↦ ha (mem_powerset.mp hT₁ h)
      have ha2 : a ∉ T₂ := fun h ↦ ha (mem_powerset.mp hT₂ h)
      have ha12 : a ∉ T₁ ∪ T₂ := by simp [ha1, ha2]
      rw [insert_union, union_insert, insert_idem, prod_insert ha1, prod_insert ha2,
        prod_insert ha12]
      ring
    simp_rw [sum_add_distrib]
    have sA : ∑ T₁ ∈ F.powerset, ∑ T₂ ∈ F.powerset,
        (∏ p ∈ T₁, f p) * (∏ p ∈ insert a T₂, f p) * (∏ p ∈ T₁ ∪ insert a T₂, f p) =
        (f a) ^ 2 * ∑ T₁ ∈ F.powerset, ∑ T₂ ∈ F.powerset,
          (∏ p ∈ T₁, f p) * (∏ p ∈ T₂, f p) * (∏ p ∈ T₁ ∪ T₂, f p) := by
      rw [mul_sum]
      refine sum_congr rfl fun T₁ hT₁ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun T₂ hT₂ ↦ hA T₁ hT₁ T₂ hT₂
    have sB : ∑ T₁ ∈ F.powerset, ∑ T₂ ∈ F.powerset,
        (∏ p ∈ insert a T₁, f p) * (∏ p ∈ T₂, f p) * (∏ p ∈ insert a T₁ ∪ T₂, f p) =
        (f a) ^ 2 * ∑ T₁ ∈ F.powerset, ∑ T₂ ∈ F.powerset,
          (∏ p ∈ T₁, f p) * (∏ p ∈ T₂, f p) * (∏ p ∈ T₁ ∪ T₂, f p) := by
      rw [mul_sum]
      refine sum_congr rfl fun T₁ hT₁ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun T₂ hT₂ ↦ hB T₁ hT₁ T₂ hT₂
    have sC : ∑ T₁ ∈ F.powerset, ∑ T₂ ∈ F.powerset,
        (∏ p ∈ insert a T₁, f p) * (∏ p ∈ insert a T₂, f p) *
          (∏ p ∈ insert a T₁ ∪ insert a T₂, f p) =
        (f a) ^ 3 * ∑ T₁ ∈ F.powerset, ∑ T₂ ∈ F.powerset,
          (∏ p ∈ T₁, f p) * (∏ p ∈ T₂, f p) * (∏ p ∈ T₁ ∪ T₂, f p) := by
      rw [mul_sum]
      refine sum_congr rfl fun T₁ hT₁ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun T₂ hT₂ ↦ hC T₁ hT₁ T₂ hT₂
    rw [sA, sB, sC]
    ring

/-- **Lemma Four (Лемма четвёртая, pp. 12–13).**
For `S(u) = ∏_{p ∣ u, p odd prime} (p - 1) / (p - 2)`, there exists a constant `k > 0` such that
`∑_{u = 1}^r S(u)^2 < k r` for all `r ≥ 1`. -/
theorem lemma_four :
    ∃ k : ℝ, 0 < k ∧ ∀ r : ℕ, 1 ≤ r →
      ∑ u ∈ Icc 1 r, (brunFactor u) ^ 2 < k * (r : ℝ) := by
  classical
  have hsum2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  set S₂ : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 with hS₂_def
  set k₁ : ℝ := Real.exp (6 * S₂) with hk₁_def
  set k₂ : ℝ := Real.exp (3 * S₂) with hk₂_def
  have hk₁_pos : 0 < k₁ := Real.exp_pos _
  have hk₂_pos : 0 < k₂ := Real.exp_pos _
  -- Step 1: S(u) ≤ k₁ * P(u) for all u
  have hSP : ∀ u : ℕ, brunFactor u ≤ k₁ * auxP u := by
    intro u
    let Pset := u.primeFactors.filter (· ≠ 2)
    have hodd : ∀ p ∈ Pset, 3 ≤ p := by
      intro p hp
      simp only [Pset, mem_filter, Nat.mem_primeFactors] at hp
      have hp2 : 2 ≤ p := hp.1.1.two_le
      omega
    have hfactor : ∀ p ∈ Pset,
        ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ Real.exp (6 * (1 / (p : ℝ) ^ 2)) * (1 + 1 / (p : ℝ)) := by
      intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hodd p hp
      have hratio : ((p : ℝ) - 1) / ((p : ℝ) - 2) =
          (1 + 2 / ((p : ℝ) ^ 2 - (p : ℝ) - 2)) * (1 + 1 / (p : ℝ)) := by
        have h1 : (p : ℝ) - 2 ≠ 0 := by linarith
        have h2 : (p : ℝ) ≠ 0 := by linarith
        have h3 : (p : ℝ) + 1 ≠ 0 := by linarith
        have hfac : (p : ℝ) ^ 2 - (p : ℝ) - 2 = ((p : ℝ) - 2) * ((p : ℝ) + 1) := by ring
        rw [hfac]
        field_simp [h1, h2, h3]
        ring
      rw [hratio]
      have hquad : (p : ℝ) ^ 2 ≤ 3 * ((p : ℝ) ^ 2 - (p : ℝ) - 2) := by nlinarith
      have hfrac : 2 / ((p : ℝ) ^ 2 - (p : ℝ) - 2) ≤ 6 * (1 / (p : ℝ) ^ 2) := by
        have hpos1 : 0 < (p : ℝ) ^ 2 - (p : ℝ) - 2 := by nlinarith
        have hpos2 : 0 < (p : ℝ) ^ 2 := by positivity
        rw [show 6 * (1 / (p : ℝ) ^ 2) = 6 / (p : ℝ) ^ 2 by ring, div_le_div_iff₀ hpos1 hpos2]
        linarith
      have hexp : 1 + 2 / ((p : ℝ) ^ 2 - (p : ℝ) - 2) ≤ Real.exp (6 * (1 / (p : ℝ) ^ 2)) := by
        have h1 := Real.add_one_le_exp (6 * (1 / (p : ℝ) ^ 2))
        linarith
      exact mul_le_mul_of_nonneg_right hexp (by positivity)
    have hprod_le : brunFactor u ≤
        (∏ p ∈ Pset, Real.exp (6 * (1 / (p : ℝ) ^ 2))) * auxP u := by
      unfold brunFactor auxP
      rw [← prod_mul_distrib]
      gcongr with p hp
      · intro p hp
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hodd p hp
        exact div_nonneg (by linarith) (by linarith)
      · exact hfactor p hp
    have hexp_le : ∏ p ∈ Pset, Real.exp (6 * (1 / (p : ℝ) ^ 2)) ≤ k₁ := by
      rw [← Real.exp_sum, ← mul_sum]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact hsum2.sum_le_tsum Pset (fun n _ ↦ by positivity)
    have haux_nn : 0 ≤ auxP u := prod_nonneg fun _ _ ↦ by positivity
    exact hprod_le.trans (mul_le_mul_of_nonneg_right hexp_le haux_nn)
  -- Step 2: ∑_{u = 1}^r P(u)^2 ≤ k₂ * r
  have hP2 : ∀ r : ℕ, ∑ u ∈ Icc 1 r, (auxP u) ^ 2 ≤ k₂ * (r : ℝ) := by
    intro r
    let F : Finset ℕ := (Icc 1 r).filter Nat.Prime
    have hPF_sub : ∀ u ∈ Icc 1 r, u.primeFactors.filter (· ≠ 2) ⊆ F := by
      intro u hu p hp
      simp only [mem_filter, Nat.mem_primeFactors, mem_Icc] at hu hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.1.1.one_le,
        (Nat.le_of_dvd (by omega) hp.1.2.1).trans hu.2⟩, hp.1.1⟩
    have haux_eq : ∀ u ∈ Icc 1 r,
        (auxP u) ^ 2 = ∑ T₁ ∈ F.powerset, ∑ T₂ ∈ F.powerset,
          if (T₁ ⊆ u.primeFactors.filter (· ≠ 2) ∧ T₂ ⊆ u.primeFactors.filter (· ≠ 2)) then
            (∏ p ∈ T₁, (1 / (p : ℝ))) * (∏ p ∈ T₂, (1 / (p : ℝ)))
          else 0 := by
      intro u hu
      have h1 : auxP u = ∑ T ∈ (u.primeFactors.filter (· ≠ 2)).powerset,
          ∏ p ∈ T, (1 / (p : ℝ)) := by
        unfold auxP
        rw [Finset.prod_one_add]
      rw [h1, sq, sum_mul_sum, ← sum_product']
      have hsum_ite : ∑ p ∈ F.powerset ×ˢ F.powerset,
          (if (p.1 ⊆ u.primeFactors.filter (· ≠ 2) ∧ p.2 ⊆ u.primeFactors.filter (· ≠ 2)) then
            (∏ q ∈ p.1, (1 / (q : ℝ))) * (∏ q ∈ p.2, (1 / (q : ℝ))) else 0) =
          ∑ p ∈ (u.primeFactors.filter (· ≠ 2)).powerset ×ˢ
            (u.primeFactors.filter (· ≠ 2)).powerset,
            (∏ q ∈ p.1, (1 / (q : ℝ))) * (∏ q ∈ p.2, (1 / (q : ℝ))) := by
        rw [← sum_filter]
        congr 1
        ext ⟨T₁, T₂⟩
        simp only [mem_filter, mem_product, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1.trans (hPF_sub u hu), h2.trans (hPF_sub u hu)⟩, h1, h2⟩
      rw [← hsum_ite, Finset.sum_product]
    have hsum_le : ∑ u ∈ Icc 1 r, (auxP u) ^ 2 ≤
        ∑ T₁ ∈ F.powerset, ∑ T₂ ∈ F.powerset,
          (#{u ∈ Icc 1 r | (∏ p ∈ T₁ ∪ T₂, p) ∣ u} : ℝ) *
            ((∏ p ∈ T₁, (1 / (p : ℝ))) * (∏ p ∈ T₂, (1 / (p : ℝ)))) := by
      calc ∑ u ∈ Icc 1 r, (auxP u) ^ 2
          = ∑ u ∈ Icc 1 r, ∑ T₁ ∈ F.powerset, ∑ T₂ ∈ F.powerset,
              if (T₁ ⊆ u.primeFactors.filter (· ≠ 2) ∧ T₂ ⊆ u.primeFactors.filter (· ≠ 2)) then
                (∏ p ∈ T₁, (1 / (p : ℝ))) * (∏ p ∈ T₂, (1 / (p : ℝ)))
              else 0 := sum_congr rfl haux_eq
        _ = ∑ T₁ ∈ F.powerset, ∑ T₂ ∈ F.powerset, ∑ u ∈ Icc 1 r,
              if (T₁ ⊆ u.primeFactors.filter (· ≠ 2) ∧ T₂ ⊆ u.primeFactors.filter (· ≠ 2)) then
                (∏ p ∈ T₁, (1 / (p : ℝ))) * (∏ p ∈ T₂, (1 / (p : ℝ)))
              else 0 := by
            rw [sum_comm]
            refine sum_congr rfl fun T₁ _ ↦ sum_comm
        _ ≤ ∑ T₁ ∈ F.powerset, ∑ T₂ ∈ F.powerset,
              (#{u ∈ Icc 1 r | (∏ p ∈ T₁ ∪ T₂, p) ∣ u} : ℝ) *
                ((∏ p ∈ T₁, (1 / (p : ℝ))) * (∏ p ∈ T₂, (1 / (p : ℝ)))) := by
            refine sum_le_sum fun T₁ hT₁ ↦ sum_le_sum fun T₂ hT₂ ↦ ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            norm_cast
            refine card_le_card fun u hu ↦ ?_
            simp only [mem_filter] at hu ⊢
            refine ⟨hu.1, ?_⟩
            have hunion : T₁ ∪ T₂ ⊆ u.primeFactors := by
              intro p hp
              have : p ∈ u.primeFactors.filter (· ≠ 2) := by
                rcases mem_union.mp hp with hp1 | hp2
                · exact hu.2.1 hp1
                · exact hu.2.2 hp2
              exact (mem_filter.mp this).1
            exact Finset.prod_primes_dvd u
              (fun p hp ↦ (Nat.mem_primeFactors.mp (hunion hp)).1.prime)
              (fun p hp ↦ (Nat.mem_primeFactors.mp (hunion hp)).2.1)
    have hmult_le : ∀ T₁ ∈ F.powerset, ∀ T₂ ∈ F.powerset,
        (#{u ∈ Icc 1 r | (∏ p ∈ T₁ ∪ T₂, p) ∣ u} : ℝ) ≤
          (r : ℝ) * ∏ p ∈ T₁ ∪ T₂, (1 / (p : ℝ)) := by
      intro T₁ hT₁ T₂ hT₂
      set d := ∏ p ∈ T₁ ∪ T₂, p with hd_def
      have hd_pos : 1 ≤ d := by
        refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_)
        have hpF : p ∈ F := by
          rcases mem_union.mp hp with h1 | h2
          · exact mem_powerset.mp hT₁ h1
          · exact mem_powerset.mp hT₂ h2
        exact (mem_filter.mp hpF).2.ne_zero
      have hcard_dvd : #{u ∈ Icc 1 r | d ∣ u} ≤ r / d := by
        have hsub : {u ∈ Icc 1 r | d ∣ u} ⊆ (Icc 1 (r / d)).image (d * ·) := by
          intro u hu
          simp only [mem_filter, mem_Icc, mem_image] at hu ⊢
          obtain ⟨⟨hu1, hur⟩, k, rfl⟩ := hu
          refine ⟨k, ⟨?_, ?_⟩, rfl⟩
          · by_contra hk0
            have : k = 0 := by omega
            subst this; simp at hu1
          · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hur)
        calc #{u ∈ Icc 1 r | d ∣ u}
            ≤ #((Icc 1 (r / d)).image (d * ·)) := card_le_card hsub
          _ ≤ #(Icc 1 (r / d)) := card_image_le
          _ = r / d := by simp
      have hdiv_le : ((r / d : ℕ) : ℝ) ≤ (r : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hd_pos)]
        exact_mod_cast Nat.div_mul_le_self r d
      have hd_cast : (d : ℝ) = ∏ p ∈ T₁ ∪ T₂, (p : ℝ) := by simp [hd_def]
      have hprod_inv : (r : ℝ) / (d : ℝ) = (r : ℝ) * ∏ p ∈ T₁ ∪ T₂, (1 / (p : ℝ)) := by
        rw [hd_cast, div_eq_mul_inv, ← prod_inv_distrib]
        congr 1; refine prod_congr rfl fun p _ ↦ by ring
      exact ((by exact_mod_cast hcard_dvd : (#{u ∈ Icc 1 r | d ∣ u} : ℝ) ≤ (r / d : ℕ)).trans
        hdiv_le).trans_eq hprod_inv
    have hbound1 : ∑ u ∈ Icc 1 r, (auxP u) ^ 2 ≤
        (r : ℝ) * ∑ T₁ ∈ F.powerset, ∑ T₂ ∈ F.powerset,
          (∏ p ∈ T₁, (1 / (p : ℝ))) * (∏ p ∈ T₂, (1 / (p : ℝ))) *
            (∏ p ∈ T₁ ∪ T₂, (1 / (p : ℝ))) := by
      refine hsum_le.trans ?_
      rw [mul_sum]
      refine sum_le_sum fun T₁ hT₁ ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun T₂ hT₂ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_right (hmult_le T₁ hT₁ T₂ hT₂) (by positivity :
        0 ≤ (∏ p ∈ T₁, (1 / (p : ℝ))) * (∏ p ∈ T₂, (1 / (p : ℝ))))
      linarith
    rw [sum_powerset_prod_mul] at hbound1
    have hprod_le_k₂ : ∏ p ∈ F, (1 + 2 * (1 / (p : ℝ)) ^ 2 + (1 / (p : ℝ)) ^ 3) ≤ k₂ := by
      have hterm : ∀ p ∈ F,
          1 + 2 * (1 / (p : ℝ)) ^ 2 + (1 / (p : ℝ)) ^ 3 ≤ Real.exp (3 * (1 / (p : ℝ) ^ 2)) := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
        have hcube : (1 / (p : ℝ)) ^ 3 ≤ (1 / (p : ℝ)) ^ 2 := by
          rw [pow_succ, one_div]
          have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          nlinarith [sq_nonneg ((p : ℝ)⁻¹)]
        have hlin : 1 + 2 * (1 / (p : ℝ)) ^ 2 + (1 / (p : ℝ)) ^ 3 ≤
            1 + 3 * (1 / (p : ℝ) ^ 2) := by
          have : (1 / (p : ℝ)) ^ 2 = 1 / (p : ℝ) ^ 2 := by ring
          linarith
        have h1 := Real.add_one_le_exp (3 * (1 / (p : ℝ) ^ 2))
        linarith
      calc ∏ p ∈ F, (1 + 2 * (1 / (p : ℝ)) ^ 2 + (1 / (p : ℝ)) ^ 3)
          ≤ ∏ p ∈ F, Real.exp (3 * (1 / (p : ℝ) ^ 2)) := by
            gcongr with p hp
            exact hterm p hp
        _ = Real.exp (3 * ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ^ 2) := by rw [← Real.exp_sum, ← mul_sum]
        _ ≤ Real.exp (3 * S₂) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (hsum2.sum_le_tsum F (fun _ _ ↦ by positivity)) (by norm_num))
    calc ∑ u ∈ Icc 1 r, (auxP u) ^ 2
        ≤ (r : ℝ) * k₂ := hbound1.trans (mul_le_mul_of_nonneg_left hprod_le_k₂ (Nat.cast_nonneg r))
      _ = k₂ * (r : ℝ) := mul_comm _ _
  refine ⟨k₁ ^ 2 * k₂ + 1, by positivity, fun r hr ↦ ?_⟩
  have hsumS : ∑ u ∈ Icc 1 r, (brunFactor u) ^ 2 ≤ k₁ ^ 2 * k₂ * (r : ℝ) := by
    calc ∑ u ∈ Icc 1 r, (brunFactor u) ^ 2
        ≤ ∑ u ∈ Icc 1 r, (k₁ * auxP u) ^ 2 := by
          refine sum_le_sum fun u _ ↦ ?_
          have hnn : 0 ≤ brunFactor u := by
            unfold brunFactor
            refine prod_nonneg fun p hp ↦ ?_
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
              simp only [mem_filter, Nat.mem_primeFactors] at hp
              have := hp.1.1.two_le; exact_mod_cast (by omega : 3 ≤ p)
            exact div_nonneg (by linarith) (by linarith)
          exact pow_le_pow_left₀ hnn (hSP u) 2
      _ = k₁ ^ 2 * ∑ u ∈ Icc 1 r, (auxP u) ^ 2 := by
          simp_rw [mul_pow, ← mul_sum]
      _ ≤ k₁ ^ 2 * (k₂ * (r : ℝ)) := mul_le_mul_of_nonneg_left (hP2 r) (sq_nonneg k₁)
      _ = k₁ ^ 2 * k₂ * (r : ℝ) := by ring
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  nlinarith

/-! ## Theorems 1 and 2 (p. 13, via Chebyshev's bound and Brun's sieve Lemma 3) -/

/-- Chebyshev's upper bound for the `j`-th prime (derived unconditionally from Mathlib's
`Chebyshev.pi_ge`): there exists `C > 0` such that `p_j ≤ C (j + 1) ln (j + 1)` eventually. -/
theorem nth_prime_le_mul_log :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
      (Nat.nth Nat.Prime j : ℝ) ≤ C * (j + 1 : ℝ) * Real.log (j + 1 : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := 4 / Real.log 2 with hc_def
  have hc_pos : 0 < c := by positivity
  -- log x / √x → 0
  have hlog_sqrt : Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    have h2 : (fun x : ℝ ↦ Real.log x / x ^ ((1 : ℝ) / 2)) =
        fun x : ℝ ↦ Real.log x / Real.sqrt x := by
      ext x; rw [Real.sqrt_eq_rpow]
    rw [← h2]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  -- log (x + 1) / x → 0
  have hlog1_div : Tendsto (fun x : ℝ ↦ Real.log (x + 1) / x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log (x + 1) / (x + 1)) atTop (𝓝 0) := by
      have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      simp only [Real.rpow_one] at h0
      exact h0.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun x : ℝ ↦ (x + 1) / x) atTop (𝓝 1) := by
      have hsum : Tendsto (fun x : ℝ ↦ (1 : ℝ) + x⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_inv_atTop_zero
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp
    have h3 : Tendsto (fun x : ℝ ↦ (Real.log (x + 1) / (x + 1)) * ((x + 1) / x))
        atTop (𝓝 (0 * 1)) := h1.mul h2
    rw [zero_mul] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
  -- For sufficiently large n : ℕ, log (n + 1) ≤ (log 2 / 2) * n and log n ≤ √n
  have hev_p1 : ∀ᶠ p : ℕ in atTop, Real.log ((p : ℝ) + 1) ≤ (Real.log 2 / 2) * (p : ℝ) := by
    have h := (hlog1_div.comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.log 2 / 2))
    filter_upwards [h, eventually_ge_atTop 1] with p hp1 hp2
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    exact ((div_le_iff₀ hppos).mp hp1.le)
  have hev_p2 : ∀ᶠ p : ℕ in atTop, Real.log (p : ℝ) ≤ Real.sqrt (p : ℝ) := by
    have h := (hlog_sqrt.comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds one_pos)
    filter_upwards [h, eventually_ge_atTop 1] with p hp1 hp2
    have hsqpos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp2)
    have := (div_le_iff₀ hsqpos).mp hp1.le
    linarith
  have hnth_top : Tendsto (Nat.nth Nat.Prime) atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hev_j1 : ∀ᶠ j : ℕ in atTop,
      Real.log ((Nat.nth Nat.Prime j : ℝ) + 1) ≤ (Real.log 2 / 2) * (Nat.nth Nat.Prime j : ℝ) :=
    hnth_top.eventually hev_p1
  have hev_j2 : ∀ᶠ j : ℕ in atTop,
      Real.log (Nat.nth Nat.Prime j : ℝ) ≤ Real.sqrt (Nat.nth Nat.Prime j : ℝ) :=
    hnth_top.eventually hev_p2
  have hev_j3 : ∀ᶠ j : ℕ in atTop, Real.log (c ^ 2) ≤ Real.log ((j : ℝ) + 1) := by
    have h1 : Tendsto (fun j : ℕ ↦ Real.log ((j : ℝ) + 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h1.eventually (eventually_ge_atTop (Real.log (c ^ 2)))
  refine ⟨3 * c, by positivity, ?_⟩
  filter_upwards [hev_j1, hev_j2, hev_j3, eventually_ge_atTop 2] with j hj1 hj2 hj3 hj4
  set p := Nat.nth Nat.Prime j with hp_def
  have hp_prime : Nat.Prime p := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hpi_eq : Nat.primeCounting p = j + 1 := by
    simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hp_def,
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  have hcheb := Chebyshev.pi_ge p
  rw [hpi_eq] at hcheb
  have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hcheb
  have hcheb' : (p : ℝ) * Real.log 2 - Real.log ((p : ℝ) + 1) ≤
      ((j : ℝ) + 1) * Real.log (p : ℝ) := by
    have h1 := (div_le_iff₀ hlogp_pos).mp hcheb
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hp_le_clog : (p : ℝ) ≤ c * ((j : ℝ) + 1) * Real.log (p : ℝ) := by
    have h1 : (Real.log 2 / 2) * (p : ℝ) ≤ ((j : ℝ) + 1) * Real.log (p : ℝ) := by linarith
    have h2 : (p : ℝ) ≤ (2 / Real.log 2) * ((j : ℝ) + 1) * Real.log (p : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / Real.log 2)
      have hEq : (2 / Real.log 2) * ((Real.log 2 / 2) * (p : ℝ)) = (p : ℝ) := by field_simp
      linarith
    have h3 : (2 / Real.log 2) * ((j : ℝ) + 1) * Real.log (p : ℝ) ≤
        c * ((j : ℝ) + 1) * Real.log (p : ℝ) := by
      rw [hc_def]
      have : (0 : ℝ) ≤ ((j : ℝ) + 1) * Real.log (p : ℝ) := by positivity
      have h4 : (2 / Real.log 2 : ℝ) ≤ 4 / Real.log 2 := by gcongr; norm_num
      nlinarith
    exact h2.trans h3
  -- From p ≤ c (j + 1) √p, get √p ≤ c (j + 1), hence p ≤ c² (j + 1)²
  have hsqrt_le : Real.sqrt (p : ℝ) ≤ c * ((j : ℝ) + 1) := by
    have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have h1 : (p : ℝ) ≤ c * ((j : ℝ) + 1) * Real.sqrt (p : ℝ) :=
      hp_le_clog.trans (mul_le_mul_of_nonneg_left hj2 (by positivity))
    have h2 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
      Real.mul_self_sqrt (by linarith)
    nlinarith
  have hp_le_sq : (p : ℝ) ≤ c ^ 2 * ((j : ℝ) + 1) ^ 2 := by
    have h1 : Real.sqrt (p : ℝ) ^ 2 ≤ (c * ((j : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (by linarith), mul_pow] at h1
    exact h1
  have hlogp_le : Real.log (p : ℝ) ≤ 3 * Real.log ((j : ℝ) + 1) := by
    have h1 : Real.log (p : ℝ) ≤ Real.log (c ^ 2 * ((j : ℝ) + 1) ^ 2) :=
      Real.log_le_log (by linarith) hp_le_sq
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_pow ((j : ℝ) + 1) 2] at h1
    push_cast at h1
    linarith
  calc (p : ℝ) ≤ c * ((j : ℝ) + 1) * Real.log (p : ℝ) := hp_le_clog
    _ ≤ c * ((j : ℝ) + 1) * (3 * Real.log ((j : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hlogp_le (by positivity)
    _ = 3 * c * ((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) := by ring

/-- Every integer `m ≥ 2` is a sum of at most `m` primes (in fact using only `2` and `3`). -/
private lemma exists_prime_sum_of_two_le (m : ℕ) (hm : 2 ≤ m) :
    ∃ l : List ℕ, l.length ≤ m ∧ (∀ p ∈ l, Nat.Prime p) ∧ l.sum = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases (show m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with rfl | rfl | hm4
    · exact ⟨[2], by simp, by simp [Nat.prime_two], by simp⟩
    · exact ⟨[3], by simp, by simp [Nat.prime_three], by simp⟩
    · obtain ⟨l, hlen, hl, hsum⟩ := ih (m - 2) (by omega) (by omega)
      refine ⟨2 :: l, by simp; omega, ?_, by simp; omega⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Nat.prime_two
      · exact hl p hp

/-- **Theorem 2 (Теорема 2, p. 13), conditional on Brun's sieve (Lemma 3).**
Any subsequence `q_k` of prime numbers of positive relative density (`α q_k ≤ p_k` eventually
for some `α > 0`) forms an asymptotic basis up to a bounded remainder `A`. -/
theorem theorem_two_of_brun {q : ℕ → ℕ} (hq_mono : StrictMono q) (hq_prime : ∀ k, Nat.Prime (q k))
    {α : ℝ} (hα : 0 < α)
    (hrel : ∀ᶠ k : ℕ in atTop, α * (q k : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ))
    (hBrun : ∀ᶠ x : ℕ in atTop, ∀ u : ℕ, 1 ≤ u →
      (diffCount {p | Nat.Prime p} u x : ℝ) ≤ 100 * (x : ℝ) / (Real.log x) ^ 2 * brunFactor u) :
    ∃ L A : ℕ, HasBoundedRepr (Set.range q) L A := by
  obtain ⟨C₀, hC₀, hCheb⟩ := nth_prime_le_mul_log
  obtain ⟨k₄, hk₄, hL4⟩ := lemma_four
  have hlog_mono : Monotone (fun x : ℝ ↦ Real.log (max x 1)) := by
    intro a b hab
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right a 1)) (max_le_max_right 1 hab)
  have hlog_pos : ∀ᶠ x : ℝ in atTop, 0 < Real.log (max x 1) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [max_eq_left (by linarith : (1 : ℝ) ≤ x)]
    exact Real.log_pos (by linarith)
  have hlog_o : Tendsto (fun x : ℝ ↦ Real.log (max x 1) / Real.sqrt x) atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [max_eq_left hx, Real.sqrt_eq_rpow]
  have hq_pos : ∀ k, 1 ≤ q k := fun k ↦ (hq_prime k).one_le
  have hq_bound : ∀ᶠ j : ℕ in atTop,
      (q j : ℝ) ≤ (C₀ / α) * (j + 1 : ℝ) * Real.log (max (j + 1 : ℝ) 1) := by
    filter_upwards [hrel, hCheb] with j hj1 hj2
    have hmax : max ((j : ℝ) + 1) 1 = (j : ℝ) + 1 :=
      max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) j])
    rw [hmax]
    have h1 : α * (q j : ℝ) ≤ C₀ * ((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) := hj1.trans hj2
    have h2 := (le_div_iff₀' hα).mpr h1
    have hEq : C₀ * ((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) / α =
        C₀ / α * ((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) := by ring
    linarith
  have hT_bound : ∀ᶠ x : ℕ in atTop, ∀ s : ℕ,
      Tsum (Set.range q) x s ≤
        (10000 * k₄) * (s : ℝ) * (x : ℝ) ^ 2 / (Real.log (max (x : ℝ) 1)) ^ 4 := by
    filter_upwards [hBrun, eventually_ge_atTop 2] with x hxBrun hx2
    intro s
    have hmax : max (x : ℝ) 1 = (x : ℝ) := max_eq_left (by exact_mod_cast (by omega : 1 ≤ x))
    rw [hmax]
    have hsub : Set.range q ⊆ {p | Nat.Prime p} := by rintro _ ⟨k, rfl⟩; exact hq_prime k
    rcases eq_or_ne s 0 with rfl | hs0
    · simp [Tsum]
    have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
    calc Tsum (Set.range q) x s
        = ∑ u ∈ Icc 1 s, (diffCount (Set.range q) u x : ℝ) ^ 2 := rfl
      _ ≤ ∑ u ∈ Icc 1 s, (100 * (x : ℝ) / (Real.log x) ^ 2 * brunFactor u) ^ 2 := by
            refine sum_le_sum fun u hu ↦ ?_
            have hu1 : 1 ≤ u := (mem_Icc.mp hu).1
            have h1 : (diffCount (Set.range q) u x : ℝ) ≤
                (diffCount {p | Nat.Prime p} u x : ℝ) := by
              exact_mod_cast diffCount_mono_set hsub u x
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h1.trans (hxBrun u hu1)) 2
      _ = (100 * (x : ℝ) / (Real.log x) ^ 2) ^ 2 * ∑ u ∈ Icc 1 s, (brunFactor u) ^ 2 := by
            simp_rw [mul_pow, ← mul_sum]
      _ ≤ (100 * (x : ℝ) / (Real.log x) ^ 2) ^ 2 * (k₄ * (s : ℝ)) :=
            mul_le_mul_of_nonneg_left (hL4 s hs1).le (sq_nonneg _)
      _ = (10000 * k₄) * (s : ℝ) * (x : ℝ) ^ 2 / (Real.log x) ^ 4 := by ring
  exact lemma_two hq_mono hq_pos hlog_mono hlog_pos hlog_o (div_pos hC₀ hα) (by positivity)
    hq_bound hT_bound

/-- **Theorem 1 (Теорема 1, p. 13 — Schnirelmann's theorem on Goldbach's problem),
conditional on Brun's sieve (Lemma 3).**
There exists an absolute constant `L` such that every integer `x ≥ 2` is a sum of at most `L`
prime numbers. -/
theorem theorem_one_of_brun
    (hBrun : ∀ᶠ x : ℕ in atTop, ∀ u : ℕ, 1 ≤ u →
      (diffCount {p | Nat.Prime p} u x : ℝ) ≤ 100 * (x : ℝ) / (Real.log x) ^ 2 * brunFactor u) :
    ∃ L : ℕ, ∀ x : ℕ, 2 ≤ x →
      ∃ l : List ℕ, l.length ≤ L ∧ (∀ p ∈ l, Nat.Prime p) ∧ l.sum = x := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hprime : ∀ k, Nat.Prime (Nat.nth Nat.Prime k) :=
    fun k ↦ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  obtain ⟨L₀, A, hrepr⟩ := theorem_two_of_brun hmono hprime zero_lt_one
    (Eventually.of_forall fun k ↦ by simp) hBrun
  refine ⟨L₀ + (A + 2), fun x hx ↦ ?_⟩
  obtain ⟨l₁, hl₁len, hl₁mem, r, hr, hsum₁⟩ := hrepr (x - 2)
  obtain ⟨l₂, hl₂len, hl₂prime, hsum₂⟩ := exists_prime_sum_of_two_le (r + 2) (by omega)
  refine ⟨l₁ ++ l₂, by simp; omega, ?_, by simp; omega⟩
  intro p hp
  simp only [List.mem_append] at hp
  rcases hp with hp | hp
  · rcases hl₁mem p hp with ⟨k, rfl⟩
    exact hprime k
  · exact hl₂prime p hp

/-! ## Second Main Lemma and Corollary (pp. 15–17) -/

open Classical in
/-- The exponential sum `f_x(t) = ∑_{n ∈ S, 1 ≤ n ≤ x} e^{2πi n t}` (p. 15). -/
noncomputable def expSum (S : Set ℕ) (x : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ {m ∈ Icc 1 x | m ∈ S}, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))

open Classical in
/-- `A_j`: the number of ordered `u`-tuples of elements of `S ∩ {1, …, x}` whose sum is `j`
(p. 15). -/
noncomputable def repCount (S : Set ℕ) (x u j : ℕ) : ℕ :=
  #{f ∈ Fintype.piFinset (fun _ : Fin u ↦ {m ∈ Icc 1 x | m ∈ S}) | ∑ i, f i = j}

/-- Expansion of `[f_x(t)]^u = ∑_{j = 0}^{u x} A_j e^{2πi j t}` (p. 15). -/
lemma expSum_pow_eq (S : Set ℕ) (x u : ℕ) (t : ℝ) :
    (expSum S x t) ^ u =
      ∑ j ∈ Icc 0 (u * x),
        (repCount S x u j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ)) := by
  classical
  unfold expSum repCount
  let F := {m ∈ Icc 1 x | m ∈ S}
  have hpow : (∑ n ∈ F, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) ^ u =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin u ↦ F),
        ∏ i : Fin u, Complex.exp (2 * Real.pi * Complex.I * (f i : ℂ) * (t : ℂ)) := by
    rw [Finset.sum_pow']
  rw [hpow]
  have hprod : ∀ f : Fin u → ℕ,
      ∏ i : Fin u, Complex.exp (2 * Real.pi * Complex.I * (f i : ℂ) * (t : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i, f i : ℕ) : ℂ) * (t : ℂ)) := by
    intro f
    rw [← Complex.exp_sum]
    congr 1
    simp only [Nat.cast_sum, mul_sum, sum_mul]
  simp_rw [hprod]
  have hmaps : ∀ f ∈ Fintype.piFinset (fun _ : Fin u ↦ F), ∑ i, f i ∈ Icc 0 (u * x) := by
    intro f hf
    rw [mem_Icc]
    refine ⟨Nat.zero_le _, ?_⟩
    calc ∑ i : Fin u, f i ≤ ∑ _i : Fin u, x := by
          refine sum_le_sum fun i _ ↦ ?_
          have hfi : f i ∈ F := Fintype.mem_piFinset.mp hf i
          exact (mem_Icc.mp (mem_filter.mp hfi).1).2
      _ = u * x := by simp
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun j _ ↦ ?_
  have hcongr : ∑ f ∈ Fintype.piFinset (fun _ : Fin u ↦ F) with ∑ i, f i = j,
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, f i : ℕ) : ℂ) * (t : ℂ)) =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin u ↦ F) with ∑ i, f i = j,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ)) :=
    sum_congr rfl fun f hf ↦ by rw [(mem_filter.mp hf).2]
  rw [hcongr, sum_const, nsmul_eq_mul]

/-- Orthogonality of complex exponentials on `[0, 1]`. -/
private lemma integral_exp_two_pi_I_int (m : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) with hc_def
    have hc_ne : c ≠ 0 := by
      simp only [hc_def, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hm, or_self, not_false_eq_true]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
        simpa using h1.const_mul c
      have h3 : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := h2.cexp
      simpa [mul_div_cancel_right₀ _ hc_ne] using h3.div_const c
    have hcont : Continuous (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have hexp1 : Complex.exp c = 1 := by
      rw [hc_def]
      have : 2 * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [hexp1]

/-- Expansion of `‖expSum S x t‖^(2u)` as a double exponential sum. -/
private lemma norm_expSum_pow_eq_re (S : Set ℕ) (x u : ℕ) (t : ℝ) :
    ‖expSum S x t‖ ^ (2 * u) =
      (∑ j ∈ Icc 0 (u * x), ∑ k ∈ Icc 0 (u * x),
        ((repCount S x u j : ℂ) * (repCount S x u k : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ)))).re := by
  have h1 : ‖expSum S x t‖ ^ (2 * u) = ‖(expSum S x t) ^ u‖ ^ 2 := by
    rw [norm_pow, ← pow_mul, mul_comm]
  have hns : Complex.normSq ((expSum S x t) ^ u) =
      ((expSum S x t) ^ u * starRingEnd ℂ ((expSum S x t) ^ u)).re := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [h1, ← Complex.normSq_eq_norm_sq, hns, expSum_pow_eq]
  congr 1
  have hconj : starRingEnd ℂ
      (∑ k ∈ Icc 0 (u * x), (repCount S x u k : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
      ∑ k ∈ Icc 0 (u * x), (repCount S x u k : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) := by
    rw [map_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, Complex.conj_natCast, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_I, map_ofNat]
  rw [hconj, sum_mul_sum]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **Parseval's identity for `[f_x(t)]^u` (p. 15, with the corrected period `[0, 1]`).**
`∫_0^1 |f_x(t)|^{2u} dt = ∑_{j = 0}^{u x} A_j^2`. -/
theorem parseval_expSum (S : Set ℕ) (x u : ℕ) :
    ∫ t in (0 : ℝ)..1, ‖expSum S x t‖ ^ (2 * u) =
      ∑ j ∈ Icc 0 (u * x), (repCount S x u j : ℝ) ^ 2 := by
  have hint_C : ∫ t in (0 : ℝ)..1,
      (∑ j ∈ Icc 0 (u * x), ∑ k ∈ Icc 0 (u * x),
        ((repCount S x u j : ℂ) * (repCount S x u k : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ)))) =
      ∑ j ∈ Icc 0 (u * x), ((repCount S x u j : ℂ) ^ 2) := by
    have hcont : ∀ j k : ℕ, Continuous (fun t : ℝ ↦
        (repCount S x u j : ℂ) * (repCount S x u k : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ))) :=
      fun j k ↦ continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    rw [intervalIntegral.integral_finsetSum (fun j _ ↦
      Continuous.intervalIntegrable (continuous_finsetSum _ fun k _ ↦ hcont j k) _ _)]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [intervalIntegral.integral_finsetSum (fun k _ ↦ (hcont j k).intervalIntegrable _ _)]
    have hinner : ∀ k ∈ Icc 0 (u * x),
        ∫ t in (0 : ℝ)..1,
          (repCount S x u j : ℂ) * (repCount S x u k : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ)) =
        if k = j then (repCount S x u j : ℂ) ^ 2 else 0 := by
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int]
      split_ifs with h1 h2
      · have hkj : k = j := by omega
        subst hkj; ring
      · omega
      · omega
      · simp
    rw [sum_congr rfl hinner, sum_ite_eq' _ j]
    simp [hj]
  have hreal : (∫ t in (0 : ℝ)..1, ‖expSum S x t‖ ^ (2 * u)) =
      (∫ t in (0 : ℝ)..1,
        (∑ j ∈ Icc 0 (u * x), ∑ k ∈ Icc 0 (u * x),
          ((repCount S x u j : ℂ) * (repCount S x u k : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ))))).re := by
    have hcont : Continuous (fun t : ℝ ↦
        ∑ j ∈ Icc 0 (u * x), ∑ k ∈ Icc 0 (u * x),
          ((repCount S x u j : ℂ) * (repCount S x u k : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ)))) :=
      continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun t _ ↦ norm_expSum_pow_eq_re S x u t
  rw [hreal, hint_C, Complex.re_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sq, sq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Discrete mean inequality (Corollary to Second Main Lemma, pp. 16–17).**
For any `x ≥ 1`, `∑_{j = 0}^{u x} A_j^2 ≤ (1 / x) ∑_{a = 0}^{x - 1} |f_x(a / x)|^{2u}`. -/
theorem discrete_mean_ge_sum_sq (S : Set ℕ) {x : ℕ} (hx : 1 ≤ x) (u : ℕ) :
    ∑ j ∈ Icc 0 (u * x), (repCount S x u j : ℝ) ^ 2 ≤
      (1 / (x : ℝ)) * ∑ a ∈ range x, ‖expSum S x ((a : ℝ) / (x : ℝ))‖ ^ (2 * u) := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hxpos]
  have hgeom : ∀ m : ℤ,
      0 ≤ (∑ a ∈ range x,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((a : ℝ) / (x : ℝ) : ℝ) : ℂ))).re ∧
      (m = 0 → (∑ a ∈ range x,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((a : ℝ) / (x : ℝ) : ℝ) : ℂ))).re =
        (x : ℝ)) := by
    intro m
    set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (x : ℂ)) with hw_def
    have hpow : ∀ a : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
          (((a : ℝ) / (x : ℝ) : ℝ) : ℂ)) = w ^ a := by
      intro a
      rw [hw_def, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hpow]
    constructor
    · by_cases hw : w = 1
      · simp [hw]
      · rw [geom_sum_eq hw]
        have hwx : w ^ x = 1 := by
          rw [hw_def, ← Complex.exp_nat_mul]
          have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
          have hEq : (x : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (x : ℂ)) =
              (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp
          rw [hEq]
          exact Complex.exp_int_mul_two_pi_mul_I m
        simp [hwx]
    · rintro rfl
      have : w = 1 := by simp [hw_def]
      simp [this]
  simp_rw [norm_expSum_pow_eq_re, Complex.re_sum]
  rw [sum_comm]
  have hswap : ∑ j ∈ Icc 0 (u * x), ∑ a ∈ range x, ∑ k ∈ Icc 0 (u * x),
      ((repCount S x u j : ℂ) * (repCount S x u k : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) *
          (((a : ℝ) / (x : ℝ) : ℝ) : ℂ))).re =
      ∑ j ∈ Icc 0 (u * x), ∑ k ∈ Icc 0 (u * x),
        (repCount S x u j : ℝ) * (repCount S x u k : ℝ) *
          (∑ a ∈ range x, Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) *
            (((a : ℝ) / (x : ℝ) : ℝ) : ℂ))).re := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Complex.re_sum, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    have hre : ∀ z : ℂ, ((repCount S x u j : ℂ) * (repCount S x u k : ℂ) * z).re =
        (repCount S x u j : ℝ) * (repCount S x u k : ℝ) * z.re := by
      intro z
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul]
    exact hre _
  rw [hswap, sum_mul]
  refine sum_le_sum fun j hj ↦ ?_
  have hdiag : (repCount S x u j : ℝ) ^ 2 * (x : ℝ) =
      (repCount S x u j : ℝ) * (repCount S x u j : ℝ) *
        (∑ a ∈ range x, Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (j : ℤ) : ℤ) : ℂ) *
          (((a : ℝ) / (x : ℝ) : ℝ) : ℂ))).re := by
    rw [(hgeom ((j : ℤ) - (j : ℤ))).2 (sub_self _), sq]
  rw [hdiag]
  exact single_le_sum (f := fun k ↦ (repCount S x u j : ℝ) * (repCount S x u k : ℝ) *
    (∑ a ∈ range x, Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) *
      (((a : ℝ) / (x : ℝ) : ℝ) : ℂ))).re)
    (fun k _ ↦ mul_nonneg (by positivity) (hgeom ((j : ℤ) - (k : ℤ))).1) hj

/-- Core Cauchy-Schwarz density deduction common to the Second Main Lemma and its Corollary
(p. 16): if `∑_{j = 1}^x A_j^2 ≤ C (N(x / u))^{2u} / x` for large `x`, then `BoundedSum S u`
has positive lower density `≥ 1 / (2 C)`. -/
theorem density_of_repCount_sq_bound {S : Set ℕ} (hS : ∀ a ∈ S, 1 ≤ a) (hS_inf : S.Infinite)
    {u : ℕ} (hu : 1 ≤ u) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ᶠ x : ℕ in atTop,
      ∑ j ∈ Icc 1 x, (repCount S x u j : ℝ) ^ 2 ≤
        C * ((countingFn S (x / u) : ℝ) ^ (2 * u)) / (x : ℝ)) :
    HasLowerDensityGt (BoundedSum S u) (1 / (2 * C)) := by
  classical
  obtain ⟨s₀, hs₀⟩ := hS_inf.nonempty
  refine ⟨1 / C, by
    change 1 / (2 * C) < 1 / C
    rw [div_lt_div_iff₀ (by positivity) hC]; linarith, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (max (u * s₀) 1)] with x hxB hx0
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx0
  have hxus : u * s₀ ≤ x := le_trans (le_max_left _ _) hx0
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  -- N(x / u) ≥ 1 because s₀ ∈ S and s₀ ≤ x / u
  have hN_pos : 1 ≤ countingFn S (x / u) := by
    have hs₀_le : s₀ ≤ x / u := (Nat.le_div_iff_mul_le hu).mpr (by rw [mul_comm]; exact hxus)
    have hs₀_mem : s₀ ∈ {m ∈ Icc 1 (x / u) | m ∈ S} :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hS s₀ hs₀, hs₀_le⟩, hs₀⟩
    exact card_pos.mpr ⟨s₀, hs₀_mem⟩
  -- Lower bound: ∑_{j = 1}^x A_j ≥ (N(x / u))^u
  have hsum_ge : (countingFn S (x / u) : ℝ) ^ u ≤ ∑ j ∈ Icc 1 x, (repCount S x u j : ℝ) := by
    let F_small := {m ∈ Icc 1 (x / u) | m ∈ S}
    let F_big := {m ∈ Icc 1 x | m ∈ S}
    have hF_sub : F_small ⊆ F_big :=
      filter_subset_filter _ (Icc_subset_Icc_right (Nat.div_le_self x u))
    let PiSmall := Fintype.piFinset (fun _ : Fin u ↦ F_small)
    let PiBig := Fintype.piFinset (fun _ : Fin u ↦ F_big)
    have hPi_sub : PiSmall ⊆ PiBig := fun f hf ↦
      Fintype.mem_piFinset.mpr fun i ↦ hF_sub (Fintype.mem_piFinset.mp hf i)
    have hmaps : ∀ f ∈ PiSmall, ∑ i, f i ∈ Icc 1 x := by
      intro f hf
      rw [mem_Icc]
      constructor
      · have hi0 : (⟨0, hu⟩ : Fin u) ∈ univ := mem_univ _
        have hge : 1 ≤ f ⟨0, hu⟩ :=
          (mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hf ⟨0, hu⟩)).1).1
        exact hge.trans (single_le_sum (fun _ _ ↦ Nat.zero_le _) hi0)
      · calc ∑ i : Fin u, f i ≤ ∑ _i : Fin u, (x / u) :=
              sum_le_sum fun i _ ↦ (mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hf i)).1).2
          _ = u * (x / u) := by simp
          _ ≤ x := Nat.mul_div_le x u
    have hcard_le : #PiSmall ≤ ∑ j ∈ Icc 1 x, repCount S x u j := by
      calc #PiSmall = ∑ j ∈ Icc 1 x, #{f ∈ PiSmall | ∑ i, f i = j} := by
              rw [card_eq_sum_card_fiberwise hmaps]
        _ ≤ ∑ j ∈ Icc 1 x, repCount S x u j := by
              refine sum_le_sum fun j _ ↦ ?_
              unfold repCount
              exact card_le_card (filter_subset_filter _ hPi_sub)
    have hcard_Pi : #PiSmall = (countingFn S (x / u)) ^ u := by
      simp [PiSmall, Fintype.card_piFinset, countingFn, F_small]
    rw [hcard_Pi] at hcard_le
    exact_mod_cast hcard_le
  -- Let μ = {j ∈ Icc 1 x | 0 < repCount S x u j}; then μ ⊆ {j ∈ Icc 1 x | j ∈ BoundedSum S u}
  let supp := {j ∈ Icc 1 x | 0 < repCount S x u j}
  have hsupp_sub : supp ⊆ {j ∈ Icc 1 x | j ∈ BoundedSum S u} := by
    intro j hj
    simp only [supp, mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    obtain ⟨f, hf⟩ := card_pos.mp hj.2
    simp only [mem_filter, Fintype.mem_piFinset] at hf
    refine ⟨List.ofFn f, by simp [hu], by simp, ?_, ?_⟩
    · intro a ha
      rw [List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      exact (hf.1 i).2
    · rw [List.sum_ofFn]; exact hf.2
  have hsupp_le_cnt : (#supp : ℝ) ≤ (countingFn (BoundedSum S u) x : ℝ) := by
    exact_mod_cast (card_le_card hsupp_sub)
  -- Cauchy-Schwarz on supp: (∑_{j ∈ supp} A_j)^2 ≤ #supp * ∑_{j ∈ supp} A_j^2
  have hsum_supp : ∑ j ∈ Icc 1 x, (repCount S x u j : ℝ) =
      ∑ j ∈ supp, (repCount S x u j : ℝ) := by
    refine (sum_subset (filter_subset _ _) fun j hj hjn ↦ ?_).symm
    simp only [mem_filter, hj, true_and, not_lt, Nat.le_zero] at hjn
    simp [hjn]
  have hsum_sq_supp : ∑ j ∈ supp, (repCount S x u j : ℝ) ^ 2 ≤
      ∑ j ∈ Icc 1 x, (repCount S x u j : ℝ) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
  have hcs : (∑ j ∈ supp, (repCount S x u j : ℝ)) ^ 2 ≤
      (#supp : ℝ) * ∑ j ∈ supp, (repCount S x u j : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq supp (fun _ ↦ (1 : ℝ)) (fun j ↦ (repCount S x u j : ℝ))
    simpa [sum_const, nsmul_eq_mul] using h
  rw [← hsum_supp] at hcs
  have hN_pow_pos : (0 : ℝ) < (countingFn S (x / u) : ℝ) ^ (2 * u) := by
    have : (0 : ℝ) < (countingFn S (x / u) : ℝ) := by exact_mod_cast hN_pos
    positivity
  have hsq_ge : (countingFn S (x / u) : ℝ) ^ (2 * u) ≤
      (∑ j ∈ Icc 1 x, (repCount S x u j : ℝ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hsum_ge 2
    rwa [← pow_mul, mul_comm u 2] at h1
  have hchain : (countingFn S (x / u) : ℝ) ^ (2 * u) ≤
      (#supp : ℝ) * (C * ((countingFn S (x / u) : ℝ) ^ (2 * u)) / (x : ℝ)) := by
    calc (countingFn S (x / u) : ℝ) ^ (2 * u)
        ≤ (∑ j ∈ Icc 1 x, (repCount S x u j : ℝ)) ^ 2 := hsq_ge
      _ ≤ (#supp : ℝ) * ∑ j ∈ supp, (repCount S x u j : ℝ) ^ 2 := hcs
      _ ≤ (#supp : ℝ) * ∑ j ∈ Icc 1 x, (repCount S x u j : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_sq_supp (Nat.cast_nonneg _)
      _ ≤ (#supp : ℝ) * (C * ((countingFn S (x / u) : ℝ) ^ (2 * u)) / (x : ℝ)) :=
            mul_le_mul_of_nonneg_left hxB (Nat.cast_nonneg _)
  have hsupp_ge : 1 / C * (x : ℝ) ≤ (#supp : ℝ) := by
    have hrew : (#supp : ℝ) * (C * (countingFn S (x / u) : ℝ) ^ (2 * u) / (x : ℝ)) =
        ((#supp : ℝ) * C / (x : ℝ)) * (countingFn S (x / u) : ℝ) ^ (2 * u) := by ring
    rw [hrew] at hchain
    have h1 : 1 ≤ (#supp : ℝ) * C / (x : ℝ) := by nlinarith
    have h2 : (x : ℝ) ≤ (#supp : ℝ) * C := (one_le_div hxpos).mp h1
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hC]
    linarith
  exact hsupp_ge.trans hsupp_le_cnt

/-- **Second Main Lemma (Вторая основная лемма, pp. 15–16).**
If `S ⊆ ℕ_{>0}` is infinite and `∫_0^1 |f_x(t)|^{2u} dt ≤ C [N(x / u)]^{2u} / x` for all
sufficiently large `x` (with the corrected period `[0, 1]`), then every natural number
decomposes as a sum of a bounded number of terms of `S` plus a bounded remainder. -/
theorem second_main_lemma {S : Set ℕ} (hS : ∀ a ∈ S, 1 ≤ a) (hS_inf : S.Infinite)
    {u : ℕ} (hu : 1 ≤ u) {C : ℝ} (hC : 0 < C)
    (hint : ∀ᶠ x : ℕ in atTop,
      ∫ t in (0 : ℝ)..1, ‖expSum S x t‖ ^ (2 * u) ≤
        C * ((countingFn S (x / u) : ℝ) ^ (2 * u)) / (x : ℝ)) :
    ∃ L A : ℕ, HasBoundedRepr S L A := by
  have hdens : HasLowerDensityGt (BoundedSum S u) (1 / (2 * C)) := by
    refine density_of_repCount_sq_bound hS hS_inf hu hC ?_
    filter_upwards [hint] with x hx
    have hsub : Icc 1 x ⊆ Icc 0 (u * x) := by
      intro j hj
      rw [mem_Icc] at hj ⊢
      exact ⟨Nat.zero_le _, hj.2.trans (Nat.le_mul_of_pos_left x hu)⟩
    calc ∑ j ∈ Icc 1 x, (repCount S x u j : ℝ) ^ 2
        ≤ ∑ j ∈ Icc 0 (u * x), (repCount S x u j : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
      _ = ∫ t in (0 : ℝ)..1, ‖expSum S x t‖ ^ (2 * u) := (parseval_expSum S x u).symm
      _ ≤ C * ((countingFn S (x / u) : ℝ) ^ (2 * u)) / (x : ℝ) := hx
  obtain ⟨A, hrepr⟩ := first_main_lemma (fun a ha ↦ boundedSum_pos hS ha) (by positivity) hdens
  exact ⟨u * (2 * ⌊1 / (1 / (2 * C))⌋₊), A, hasBoundedRepr_of_boundedSum hrepr⟩

/-- **Corollary to Second Main Lemma (Следствие, pp. 16–17).**
The integral condition in the Second Main Lemma may be replaced by the discrete mean
`(1 / x) ∑_{a = 0}^{x - 1} |f_x(a / x)|^{2u} ≤ C [N(x / u)]^{2u} / x`. -/
theorem second_main_lemma_discrete {S : Set ℕ} (hS : ∀ a ∈ S, 1 ≤ a) (hS_inf : S.Infinite)
    {u : ℕ} (hu : 1 ≤ u) {C : ℝ} (hC : 0 < C)
    (hdisc : ∀ᶠ x : ℕ in atTop,
      (1 / (x : ℝ)) * ∑ a ∈ range x, ‖expSum S x ((a : ℝ) / (x : ℝ))‖ ^ (2 * u) ≤
        C * ((countingFn S (x / u) : ℝ) ^ (2 * u)) / (x : ℝ)) :
    ∃ L A : ℕ, HasBoundedRepr S L A := by
  have hdens : HasLowerDensityGt (BoundedSum S u) (1 / (2 * C)) := by
    refine density_of_repCount_sq_bound hS hS_inf hu hC ?_
    filter_upwards [hdisc, eventually_ge_atTop 1] with x hx hx1
    have hsub : Icc 1 x ⊆ Icc 0 (u * x) := by
      intro j hj
      rw [mem_Icc] at hj ⊢
      exact ⟨Nat.zero_le _, hj.2.trans (Nat.le_mul_of_pos_left x hu)⟩
    calc ∑ j ∈ Icc 1 x, (repCount S x u j : ℝ) ^ 2
        ≤ ∑ j ∈ Icc 0 (u * x), (repCount S x u j : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ (1 / (x : ℝ)) * ∑ a ∈ range x, ‖expSum S x ((a : ℝ) / (x : ℝ))‖ ^ (2 * u) :=
          discrete_mean_ge_sum_sq S hx1 u
      _ ≤ C * ((countingFn S (x / u) : ℝ) ^ (2 * u)) / (x : ℝ) := hx
  obtain ⟨A, hrepr⟩ := first_main_lemma (fun a ha ↦ boundedSum_pos hS ha) (by positivity) hdens
  exact ⟨u * (2 * ⌊1 / (1 / (2 * C))⌋₊), A, hasBoundedRepr_of_boundedSum hrepr⟩

/-! ## Generalized Waring's Theorem reduction (pp. 18, 24–25) -/

/-- **Generalized Waring's Theorem (p. 18, final deduction on pp. 24–25), conditional on
Vinogradov's discrete `2u`-th moment bound for `p`-th powers.**
If `S ⊆ ℕ_{>0}` has lower density `> α > 0` and the discrete `2u`-th moment of the Weyl sum
for all `p`-th powers satisfies `(1 / x) ∑_{a < x} |f_x(a / x)|^{2u} ≤ K x^{2u/p} / x`,
then every natural number decomposes into a bounded number of `p`-th powers of elements of `S`
plus a bounded remainder. -/
theorem generalized_waring_of_vinogradov_bound {S : Set ℕ} (hS : ∀ a ∈ S, 1 ≤ a)
    {α : ℝ} (hα : 0 < α) (hdens : HasLowerDensityGt S α)
    {p u : ℕ} (hp : 1 ≤ p) (hu : 1 ≤ u) {K : ℝ} (hK : 0 < K)
    (hVino : ∀ᶠ x : ℕ in atTop,
      (1 / (x : ℝ)) * ∑ a ∈ range x,
        ‖expSum {m | ∃ n ≥ 1, m = n ^ p} x ((a : ℝ) / (x : ℝ))‖ ^ (2 * u) ≤
        K * ((x : ℝ) ^ ((2 * u : ℝ) / (p : ℝ))) / (x : ℝ)) :
    ∃ L A : ℕ, HasBoundedRepr {m | ∃ n ∈ S, m = n ^ p} L A := by
  classical
  let P_all : Set ℕ := {m | ∃ n ≥ 1, m = n ^ p}
  let P_S : Set ℕ := {m | ∃ n ∈ S, m = n ^ p}
  have hPS_pos : ∀ m ∈ P_S, 1 ≤ m := by
    rintro _ ⟨n, hn, rfl⟩
    exact Nat.one_le_pow p n (hS n hn)
  have hPS_sub : P_S ⊆ P_all := by
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨n, hS n hn, rfl⟩
  -- S is infinite because it has positive lower density
  obtain ⟨β, hβα, hβev⟩ := hdens
  rw [eventually_atTop] at hβev
  obtain ⟨N₀, hN₀⟩ := hβev
  have hβpos : 0 < β := hα.trans hβα
  have hS_inf : S.Infinite := by
    intro hfin
    let B := hfin.toFinset.card
    let m := max N₀ (⌈((B : ℝ) + 1) / β⌉₊ + 1)
    have hm1 : β * (m : ℝ) ≤ countingFn S m := hN₀ m (le_max_left _ _)
    have hm2 : countingFn S m ≤ B := by
      unfold countingFn
      exact card_le_card fun a ha ↦ hfin.mem_toFinset.mpr (mem_filter.mp ha).2
    have hm3 : ((B : ℝ) + 1) / β ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈((B : ℝ) + 1) / β⌉₊ ≤ m by omega))
    have hm4 : (B : ℝ) + 1 ≤ β * (m : ℝ) := by
      have := (div_le_iff₀ hβpos).mp hm3; linarith
    have hm2R : (countingFn S m : ℝ) ≤ (B : ℝ) := by exact_mod_cast hm2
    linarith
  have hPS_inf : P_S.Infinite := by
    have hinj : Set.InjOn (· ^ p) S := fun a _ b _ h ↦
      Nat.pow_left_injective (by omega : p ≠ 0) h
    have hEq : P_S = (· ^ p) '' S := by
      ext m; simp [P_S, eq_comm]
    rw [hEq]
    exact hS_inf.image hinj
  -- Lower bound on countingFn P_S z for large z: N_{P_S}(z) ≥ (α / 2) * z^(1 / p)
  have hPS_count : ∀ᶠ z : ℕ in atTop,
      (α / 2) * ((z : ℝ) ^ ((1 : ℝ) / (p : ℝ))) ≤ (countingFn P_S z : ℝ) := by
    have hrpow_top : Tendsto (fun z : ℕ ↦ (z : ℝ) ^ ((1 : ℝ) / (p : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (p : ℝ))).comp
        tendsto_natCast_atTop_atTop
    let T₀ : ℕ := max N₀ (⌈2 / (β - α)⌉₊ + 2)
    have hev : ∀ᶠ z : ℕ in atTop, (T₀ : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / (p : ℝ)) :=
      hrpow_top.eventually (eventually_ge_atTop (T₀ : ℝ))
    filter_upwards [hev, eventually_ge_atTop 1] with z hz hz1
    set m := ⌊(z : ℝ) ^ ((1 : ℝ) / (p : ℝ))⌋₊ with hm_def
    have hm_ge_T : T₀ ≤ m := Nat.le_floor hz
    have hm_ge_N : N₀ ≤ m := le_trans (le_max_left _ _) hm_ge_T
    have hmp_le : m ^ p ≤ z := by
      have hm_le : (m : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / (p : ℝ)) := Nat.floor_le (by positivity)
      have h1 : (m : ℝ) ^ p ≤ ((z : ℝ) ^ ((1 : ℝ) / (p : ℝ))) ^ p :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le p
      rw [← Real.rpow_natCast ((z : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg z)] at h1
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
      rw [one_div_mul_cancel hp_ne, Real.rpow_one] at h1
      exact_mod_cast h1
    -- Every n ∈ S ∩ [1, m] gives n^p ∈ P_S ∩ [1, z]
    have hcnt_le : countingFn S m ≤ countingFn P_S z := by
      unfold countingFn
      have hsub : ({n ∈ Icc 1 m | n ∈ S}).image (· ^ p) ⊆ {a ∈ Icc 1 z | a ∈ P_S} := by
        intro a ha
        simp only [mem_image, mem_filter, mem_Icc] at ha ⊢
        rcases ha with ⟨n, ⟨⟨hn1, hnm⟩, hnS⟩, rfl⟩
        exact ⟨⟨Nat.one_le_pow p n hn1, (Nat.pow_le_pow_left hnm p).trans hmp_le⟩,
          ⟨n, hnS, rfl⟩⟩
      calc #{n ∈ Icc 1 m | n ∈ S}
          = #(({n ∈ Icc 1 m | n ∈ S}).image (· ^ p)) :=
            (card_image_of_injective _ (Nat.pow_left_injective (by omega : p ≠ 0))).symm
        _ ≤ #{a ∈ Icc 1 z | a ∈ P_S} := card_le_card hsub
    have hSm : β * (m : ℝ) ≤ (countingFn S m : ℝ) := hN₀ m hm_ge_N
    have hm_gt : (z : ℝ) ^ ((1 : ℝ) / (p : ℝ)) - 1 < (m : ℝ) := by
      have := Nat.lt_floor_add_one ((z : ℝ) ^ ((1 : ℝ) / (p : ℝ)))
      linarith
    have hm_ge_2 : (2 : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / (p : ℝ)) := by
      have : 2 ≤ T₀ := le_trans (by omega : 2 ≤ ⌈2 / (β - α)⌉₊ + 2) (le_max_right _ _)
      exact (by exact_mod_cast this : (2 : ℝ) ≤ (T₀ : ℝ)).trans hz
    have hcntR : (countingFn S m : ℝ) ≤ (countingFn P_S z : ℝ) := by exact_mod_cast hcnt_le
    nlinarith
  -- Apply density_of_repCount_sq_bound directly to P_S!
  set C₂ : ℝ := K * ((4 * (u : ℝ) ^ ((1 : ℝ) / (p : ℝ)) / α) ^ (2 * u)) with hC₂_def
  have hC₂_pos : 0 < C₂ := by
    have hup : (0 : ℝ) < (u : ℝ) ^ ((1 : ℝ) / (p : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hu) _
    positivity
  have hdens_PS : HasLowerDensityGt (BoundedSum P_S u) (1 / (2 * C₂)) := by
    refine density_of_repCount_sq_bound hPS_pos hPS_inf hu hC₂_pos ?_
    rw [eventually_atTop] at hPS_count
    obtain ⟨Z₀, hZ₀⟩ := hPS_count
    filter_upwards [hVino, eventually_ge_atTop (max (2 * u * max Z₀ 1) 1)] with x hxV hx0
    have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx0
    have hxu_ge_Z : Z₀ ≤ x / u := by
      have h1 : 2 * u * max Z₀ 1 ≤ x := le_trans (le_max_left _ _) hx0
      have h2 : u * Z₀ ≤ x := by
        have : Z₀ ≤ max Z₀ 1 := le_max_left _ _
        nlinarith
      exact (Nat.le_div_iff_mul_le hu).mpr (by rw [mul_comm]; exact h2)
    have hxu_ge_half : (x : ℝ) / (2 * (u : ℝ)) ≤ ((x / u : ℕ) : ℝ) := by
      have h1 : 2 * u * 1 ≤ x := by
        have : 2 * u * max Z₀ 1 ≤ x := le_trans (le_max_left _ _) hx0
        have : 1 ≤ max Z₀ 1 := le_max_right _ _
        nlinarith
      have h2 : x - u ≤ u * (x / u) := by
        have := Nat.div_add_mod x u
        have := Nat.mod_lt x hu
        omega
      have h2R : (x : ℝ) - (u : ℝ) ≤ (u : ℝ) * ((x / u : ℕ) : ℝ) := by
        have : u ≤ x := by omega
        rw [← Nat.cast_sub this]
        exact_mod_cast h2
      have hxuR : 2 * (u : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 2 * u ≤ x)
      have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (u : ℝ))]
      nlinarith
    -- Compare repCount P_S ≤ repCount P_all
    have hrep_le : ∀ j, repCount P_S x u j ≤ repCount P_all x u j := by
      intro j
      unfold repCount
      refine card_le_card (filter_subset_filter _ fun f hf ↦ ?_)
      rw [Fintype.mem_piFinset] at hf ⊢
      intro i
      have hfi := mem_filter.mp (hf i)
      exact mem_filter.mpr ⟨hfi.1, hPS_sub hfi.2⟩
    have hsub : Icc 1 x ⊆ Icc 0 (u * x) := by
      intro j hj; rw [mem_Icc] at hj ⊢
      exact ⟨Nat.zero_le _, hj.2.trans (Nat.le_mul_of_pos_left x hu)⟩
    have hN_lb : (α / (4 * (u : ℝ) ^ ((1 : ℝ) / (p : ℝ)))) * ((x : ℝ) ^ ((1 : ℝ) / (p : ℝ))) ≤
        (countingFn P_S (x / u) : ℝ) := by
      have h1 := hZ₀ (x / u) hxu_ge_Z
      have h2 : ((x : ℝ) / (2 * (u : ℝ))) ^ ((1 : ℝ) / (p : ℝ)) ≤
          (((x / u : ℕ) : ℝ)) ^ ((1 : ℝ) / (p : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hxu_ge_half (by positivity)
      have h3 : (2 : ℝ) ^ ((1 : ℝ) / (p : ℝ)) ≤ 2 := by
        calc (2 : ℝ) ^ ((1 : ℝ) / (p : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                ((div_le_one (by exact_mod_cast hp)).mpr (by exact_mod_cast hp))
          _ = 2 := Real.rpow_one 2
      have h4 : ((x : ℝ) / (2 * (u : ℝ))) ^ ((1 : ℝ) / (p : ℝ)) =
          (x : ℝ) ^ ((1 : ℝ) / (p : ℝ)) /
            ((2 : ℝ) ^ ((1 : ℝ) / (p : ℝ)) * (u : ℝ) ^ ((1 : ℝ) / (p : ℝ))) := by
        rw [Real.div_rpow (Nat.cast_nonneg x) (by positivity),
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg u)]
      rw [h4] at h2
      have hupos' : (0 : ℝ) < (u : ℝ) ^ ((1 : ℝ) / (p : ℝ)) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hu) _
      have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / (p : ℝ)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have h5 : (x : ℝ) ^ ((1 : ℝ) / (p : ℝ)) / (2 * (u : ℝ) ^ ((1 : ℝ) / (p : ℝ))) ≤
          (x : ℝ) ^ ((1 : ℝ) / (p : ℝ)) /
            ((2 : ℝ) ^ ((1 : ℝ) / (p : ℝ)) * (u : ℝ) ^ ((1 : ℝ) / (p : ℝ))) := by
        gcongr
      have h6 : (α / 2) * ((x : ℝ) ^ ((1 : ℝ) / (p : ℝ)) /
          (2 * (u : ℝ) ^ ((1 : ℝ) / (p : ℝ)))) ≤ (countingFn P_S (x / u) : ℝ) := by
        have := mul_le_mul_of_nonneg_left (h5.trans h2) (by positivity : (0 : ℝ) ≤ α / 2)
        linarith
      have hEq : (α / 2) * ((x : ℝ) ^ ((1 : ℝ) / (p : ℝ)) /
          (2 * (u : ℝ) ^ ((1 : ℝ) / (p : ℝ)))) =
          (α / (4 * (u : ℝ) ^ ((1 : ℝ) / (p : ℝ)))) * ((x : ℝ) ^ ((1 : ℝ) / (p : ℝ))) := by
        ring
      linarith
    have hx_rpow_le : (x : ℝ) ^ ((2 * u : ℝ) / (p : ℝ)) ≤
        ((4 * (u : ℝ) ^ ((1 : ℝ) / (p : ℝ)) / α) ^ (2 * u)) *
          ((countingFn P_S (x / u) : ℝ) ^ (2 * u)) := by
      have hupos' : (0 : ℝ) < (u : ℝ) ^ ((1 : ℝ) / (p : ℝ)) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hu) _
      have h1 : (x : ℝ) ^ ((1 : ℝ) / (p : ℝ)) ≤
          (4 * (u : ℝ) ^ ((1 : ℝ) / (p : ℝ)) / α) * (countingFn P_S (x / u) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hN_lb
          (by positivity : (0 : ℝ) ≤ 4 * (u : ℝ) ^ ((1 : ℝ) / (p : ℝ)) / α)
        have hEq : (4 * (u : ℝ) ^ ((1 : ℝ) / (p : ℝ)) / α) *
            ((α / (4 * (u : ℝ) ^ ((1 : ℝ) / (p : ℝ)))) * (x : ℝ) ^ ((1 : ℝ) / (p : ℝ))) =
            (x : ℝ) ^ ((1 : ℝ) / (p : ℝ)) := by field_simp
        linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 (2 * u)
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x)] at h2
      have hEq : (1 : ℝ) / (p : ℝ) * ((2 * u : ℕ) : ℝ) = (2 * u : ℝ) / (p : ℝ) := by
        push_cast; ring
      rwa [hEq] at h2
    calc ∑ j ∈ Icc 1 x, (repCount P_S x u j : ℝ) ^ 2
        ≤ ∑ j ∈ Icc 1 x, (repCount P_all x u j : ℝ) ^ 2 :=
          sum_le_sum fun j _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by exact_mod_cast hrep_le j) 2
      _ ≤ ∑ j ∈ Icc 0 (u * x), (repCount P_all x u j : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ (1 / (x : ℝ)) * ∑ a ∈ range x, ‖expSum P_all x ((a : ℝ) / (x : ℝ))‖ ^ (2 * u) :=
          discrete_mean_ge_sum_sq P_all hx1 u
      _ ≤ K * ((x : ℝ) ^ ((2 * u : ℝ) / (p : ℝ))) / (x : ℝ) := hxV
      _ ≤ K * (((4 * (u : ℝ) ^ ((1 : ℝ) / (p : ℝ)) / α) ^ (2 * u)) *
            ((countingFn P_S (x / u) : ℝ) ^ (2 * u))) / (x : ℝ) := by
          gcongr
      _ = C₂ * ((countingFn P_S (x / u) : ℝ) ^ (2 * u)) / (x : ℝ) := by
          rw [hC₂_def]; ring
  obtain ⟨A, hrepr⟩ :=
    first_main_lemma (fun a ha ↦ boundedSum_pos hPS_pos ha) (by positivity) hdens_PS
  exact ⟨u * (2 * ⌊1 / (1 / (2 * C₂))⌋₊), A, hasBoundedRepr_of_boundedSum hrepr⟩

end SovietLean.Schnirelmann1930
