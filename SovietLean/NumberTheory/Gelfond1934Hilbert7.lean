module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Gelfond (1934), *On the Seventh Problem of D. Hilbert*

Entry: `entries/number-theory/1934-gelfond-hilbert-seventh-problem/`.

A. O. Gelfond (А. О. Гельфонд), *«Sur le septième problème de D. Hilbert»* / *«О седьмой проблеме
Гильберта»*, *Doklady Akademii Nauk SSSR* **2** (1934), no. 1, 1–6 (announcement), and
*Izvestiya Akademii Nauk SSSR, Ser. VII, Otdel. Mat. i Estestv. Nauk* **7** (1934), no. 4,
623–634 (full proof).

In 1900, David Hilbert asked in the seventh of his 23 problems whether $\alpha^\beta$ is always
transcendental whenever $\alpha \notin \{0, 1\}$ is algebraic and $\beta$ is an irrational
algebraic number — naming $2^{\sqrt{2}}$ and $e^\pi = (-1)^{-i}$ as flagship test cases.
After Gelfond himself established the imaginary quadratic case (including $e^\pi$) in 1929 and
R. O. Kuzmin extended it to real quadratic $\beta$ (including $2^{\sqrt{2}}$) in 1930, Alexander
Osipovich Gelfond resolved Hilbert's Seventh Problem in full generality in 1934 (independently
proved shortly thereafter by Theodor Schneider, whence the name *Gelfond–Schneider theorem*).

## Formal version

This file contains a complete, self-contained, zero-`sorry` proof of the **Gelfond–Schneider
theorem** and its classical corollaries, using only Lean's standard axioms:

1. **Siegel's Lemma (Pigeonhole Principle for linear systems over `ℤ`)**:
   * `siegel_lemma`: integer-bound form `(N * B) ^ M < (H + 1) ^ (N - M)`;
   * `siegel_lemma_real`: classical real-exponent form `|(x j : ℝ)| ≤ (N * B) ^ (M / (N - M))`.
2. **Algebraic integers, denominator clearing, monomial power reduction, and norm lower bound**:
   * `exists_nat_mul_isIntegral`, `exists_common_denom_isIntegral`: clearing denominators of
     algebraic numbers to obtain algebraic integers;
   * `exists_power_reduction_bound`: expressing every power `x^r` of an algebraic integer `x` as
     a `ℤ`-linear combination of `1, x, ..., x^{d-1}` with coefficients bounded by `C^r`;
   * `algebraic_int_norm_lower_bound`, `algebraic_int_norm_lower_bound_div`: fundamental norm
     inequality `1 ≤ ‖(ξ : ℂ)‖ * M ^ (d - 1)` for a nonzero algebraic integer `ξ` in a finite
     number field `K ⊆ ℂ` of degree `d`.
3. **Linear independence of exponentials (Vandermonde derivative nonvanishing)**:
   * `iteratedDeriv_exp_mul`, `iteratedDeriv_expSum`;
   * `exists_iteratedDeriv_expSum_ne_zero`: a nontrivial linear combination of distinct
     exponentials `∑ c_i exp(μ_i z)` has a nonvanishing derivative of order `< n` at `0`.
4. **Complex-analytic extrapolation (`dslope` factorization + Maximum Modulus Principle)**:
   * `differentiable_dslope_entire`, `exists_entire_mul_pow_sub`,
     `exists_entire_mul_prod_pow_sub`: factoring an entire function with zeros of order `≥ K` at
     `0, 1, ..., M₀ - 1` via iterated `dslope`;
   * `iteratedDeriv_eq_factorial_mul_of_zeros`: exact evaluation of `f^(K)(m₀)` at a zero of
     multiplicity `K`;
   * `schwarz_max_modulus_deriv_bound`: Schwarz / maximum-modulus derivative estimate
     `‖f^(K)(m₀)‖ * (R - M₀)^(K * M₀) ≤ K! * M₀^(K * M₀) * B_f`.
5. **Gelfond's auxiliary exponential polynomial and the Gelfond–Schneider theorem**:
   * `exists_auxiliary_expPoly`: constructing a nonzero exponential polynomial
     `f(z) = ∑_{λ₁, λ₂ < L} p_{λ₁, λ₂} exp((λ₁ + λ₂ β) log_α z)` vanishing to order `≥ K₀` at
     `0, 1, ..., M₀ - 1` with controlled integer coefficients `p`;
   * `gelfond_schneider`: if `α, β ∈ ℂ` are algebraic over `ℚ`, `exp log_α = α`, `log_α ≠ 0`, and
     `β ∉ ℚ`, then `exp (β * log_α)` is transcendental over `ℚ`.
6. **Classical corollaries of Hilbert's Seventh Problem**:
   * `gelfond_schneider_cpow`: transcendence of `α ^ β` in `ℂ` for algebraic `α ∉ {0, 1}` and
     irrational algebraic `β`;
   * `gelfond_schneider_rpow`: transcendence of `a ^ b` in `ℝ` for positive algebraic `a ≠ 1` and
     irrational algebraic `b`;
   * `transcendental_exp_pi_complex`, `transcendental_exp_pi`: transcendence of Gelfond's
     constant `e^π`;
   * `transcendental_two_rpow_sqrt_two`: transcendence of Hilbert's example `2^√2`;
   * `transcendental_log_ratio`: transcendence of `log_γ / log_α` when irrational.
-/

@[expose] public section

namespace SovietLean.Gelfond1934

open Finset BigOperators Polynomial Complex
open scoped Topology Nat Matrix

/-! ### Section 1: Siegel's Lemma -/

/-- **Siegel's Lemma (integer pigeonhole form).**
Let `A` be an `M × N` integer matrix with `M ≤ N`, `1 ≤ N`, and entries bounded by `B ≥ 1`.
Whenever `(N * B) ^ M < (H + 1) ^ (N - M)`, there exists a nonzero integer vector `x : Fin N → ℤ`
in the kernel of `A` satisfying `|x j| ≤ H` for every `j`. -/
theorem siegel_lemma {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℤ) (B H : ℕ)
    (hM : M ≤ N) (hN : 1 ≤ N) (hB : 1 ≤ B)
    (hA : ∀ (i : Fin M) (j : Fin N), |A i j| ≤ (B : ℤ))
    (hH : (N * B) ^ M < (H + 1) ^ (N - M)) :
    ∃ x : Fin N → ℤ, x ≠ 0 ∧ A.mulVec x = 0 ∧ ∀ j : Fin N, |x j| ≤ (H : ℤ) := by
  -- For each row i, decompose entries into positive and negative parts.
  let P : Fin M → ℤ := fun i => ∑ j : Fin N, max (A i j) 0
  let Q : Fin M → ℤ := fun i => ∑ j : Fin N, max (-A i j) 0
  have hPQ : ∀ i : Fin M, P i + Q i ≤ (N : ℤ) * (B : ℤ) := by
    intro i
    have hsum : P i + Q i = ∑ j : Fin N, |A i j| := by
      simp only [P, Q, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases le_total (A i j) 0 with h | h
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
    rw [hsum]
    calc ∑ j : Fin N, |A i j|
        ≤ ∑ _j : Fin N, (B : ℤ) := Finset.sum_le_sum fun j _ => hA i j
      _ = (N : ℤ) * (B : ℤ) := by simp
  -- Map y ∈ {0, ..., H}^N into {0, ..., N * B * H}^M via row sums shifted by Q i * H.
  let L : (Fin N → Fin (H + 1)) → Fin M → ℤ :=
    fun y i => ∑ j : Fin N, A i j * (y j : ℤ)
  have hL_bounds : ∀ (y : Fin N → Fin (H + 1)) (i : Fin M),
      0 ≤ L y i + Q i * (H : ℤ) ∧ L y i + Q i * (H : ℤ) ≤ (N : ℤ) * (B : ℤ) * (H : ℤ) := by
    intro y i
    have hlo : -(Q i * (H : ℤ)) ≤ L y i := by
      have h1 : -(Q i * (H : ℤ)) = ∑ j : Fin N, (-max (-A i j) 0) * (H : ℤ) := by
        simp [Q, Finset.sum_mul, Finset.sum_neg_distrib]
      rw [h1]
      refine Finset.sum_le_sum fun j _ => ?_
      have hy0 : (0 : ℤ) ≤ (y j : ℤ) := Int.natCast_nonneg _
      have hyH : (y j : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (y j).isLt
      rcases le_total (A i j) 0 with h | h
      · have : -max (-A i j) 0 = A i j := by simp [max_eq_left (neg_nonneg.mpr h)]
        rw [this]
        exact mul_le_mul_of_nonpos_left hyH h
      · have : -max (-A i j) 0 = 0 := by simp [max_eq_right (neg_nonpos.mpr h)]
        rw [this, zero_mul]
        exact mul_nonneg h hy0
    have hhi : L y i ≤ P i * (H : ℤ) := by
      have h1 : P i * (H : ℤ) = ∑ j : Fin N, max (A i j) 0 * (H : ℤ) := by
        simp [P, Finset.sum_mul]
      rw [h1]
      refine Finset.sum_le_sum fun j _ => ?_
      have hy0 : (0 : ℤ) ≤ (y j : ℤ) := Int.natCast_nonneg _
      have hyH : (y j : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (y j).isLt
      calc A i j * (y j : ℤ)
          ≤ max (A i j) 0 * (y j : ℤ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hy0
        _ ≤ max (A i j) 0 * (H : ℤ) := mul_le_mul_of_nonneg_left hyH (le_max_right _ _)
    constructor
    · linarith
    · calc L y i + Q i * (H : ℤ)
          ≤ P i * (H : ℤ) + Q i * (H : ℤ) := by linarith
        _ = (P i + Q i) * (H : ℤ) := by ring
        _ ≤ (N : ℤ) * (B : ℤ) * (H : ℤ) :=
            mul_le_mul_of_nonneg_right (hPQ i) (Int.natCast_nonneg H)
  let f_map : (Fin N → Fin (H + 1)) → (Fin M → Fin (N * B * H + 1)) :=
    fun y i => ⟨(L y i + Q i * (H : ℤ)).toNat, by
      have hb := hL_bounds y i
      have hcast : ((N * B * H : ℕ) : ℤ) = (N : ℤ) * (B : ℤ) * (H : ℤ) := by push_cast; rfl
      omega⟩
  -- Compare cardinalities to apply the pigeonhole principle.
  have hcard : Fintype.card (Fin M → Fin (N * B * H + 1)) <
      Fintype.card (Fin N → Fin (H + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hNB : 1 ≤ N * B := Nat.mul_le_mul hN hB
    have hstep : N * B * H + 1 ≤ N * B * (H + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_left hNB _
    calc (N * B * H + 1) ^ M
        ≤ (N * B * (H + 1)) ^ M := Nat.pow_le_pow_left hstep M
      _ = (N * B) ^ M * (H + 1) ^ M := Nat.mul_pow _ _ _
      _ < (H + 1) ^ (N - M) * (H + 1) ^ M :=
          Nat.mul_lt_mul_of_pos_right hH (Nat.pow_pos (Nat.succ_pos H))
      _ = (H + 1) ^ ((N - M) + M) := (Nat.pow_add _ _ _).symm
      _ = (H + 1) ^ N := by rw [Nat.sub_add_cancel hM]
  obtain ⟨y₁, y₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f_map hcard
  refine ⟨fun j => (y₁ j : ℤ) - (y₂ j : ℤ), ?_, ?_, ?_⟩
  · intro hzero
    apply hne
    funext j
    have hj : (y₁ j : ℤ) - (y₂ j : ℤ) = 0 := congrFun hzero j
    exact Fin.ext (by omega)
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hi := congrArg (fun f => (f i).val) heq
    simp only [f_map] at hi
    have h1 := (hL_bounds y₁ i).1
    have h2 := (hL_bounds y₂ i).1
    have hLeq : L y₁ i = L y₂ i := by omega
    have hdiff : ∑ j : Fin N, A i j * ((y₁ j : ℤ) - (y₂ j : ℤ)) = L y₁ i - L y₂ i := by
      simp only [L, mul_sub, Finset.sum_sub_distrib]
    rw [hdiff, hLeq, sub_self]
  · intro j
    have h1 : (y₁ j : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (y₁ j).isLt
    have h2 : (y₂ j : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (y₂ j).isLt
    have h1' : (0 : ℤ) ≤ (y₁ j : ℤ) := Int.natCast_nonneg _
    have h2' : (0 : ℤ) ≤ (y₂ j : ℤ) := Int.natCast_nonneg _
    rw [abs_le]
    constructor <;> linarith

/-- **Siegel's Lemma (classical real-exponent form).**
For an `M × N` integer matrix `A` with `M < N` and entries bounded by `B ≥ 1`, there exists a
nonzero integer vector `x : Fin N → ℤ` with `A.mulVec x = 0` and
`|(x j : ℝ)| ≤ (N * B) ^ (M / (N - M))`. -/
theorem siegel_lemma_real {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℤ) (B : ℕ)
    (hMN : M < N) (hB : 1 ≤ B)
    (hA : ∀ (i : Fin M) (j : Fin N), |A i j| ≤ (B : ℤ)) :
    ∃ x : Fin N → ℤ, x ≠ 0 ∧ A.mulVec x = 0 ∧
      ∀ j : Fin N, |(x j : ℝ)| ≤ ((N * B : ℕ) : ℝ) ^ ((M : ℝ) / ((N - M : ℕ) : ℝ)) := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le M) hMN)
  let r : ℝ := ((N * B : ℕ) : ℝ) ^ ((M : ℝ) / ((N - M : ℕ) : ℝ))
  let H : ℕ := Nat.floor r
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hNM_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hMN
  have hH_gt : r < (H : ℝ) + 1 := Nat.lt_floor_add_one r
  have hH_nat : (N * B) ^ M < (H + 1) ^ (N - M) := by
    have hpow : r ^ (N - M) < ((H : ℝ) + 1) ^ (N - M) :=
      pow_lt_pow_left₀ hH_gt hr_nonneg (Nat.sub_ne_zero_of_lt hMN)
    have hr_pow : r ^ (N - M) = (((N * B) ^ M : ℕ) : ℝ) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      rw [div_mul_cancel₀ _ (ne_of_gt hNM_pos), Real.rpow_natCast]
      push_cast
      rfl
    rw [hr_pow] at hpow
    exact_mod_cast hpow
  obtain ⟨x, hxne, hAx, hxH⟩ := siegel_lemma A B H (Nat.le_of_lt hMN) hN hB hA hH_nat
  refine ⟨x, hxne, hAx, fun j => ?_⟩
  have h1 : |(x j : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hxH j
  exact h1.trans (Nat.floor_le hr_nonneg)

/-! ### Section 2: Algebraic Integers, Power Reduction, and Norm Lower Bound -/

/-- Every complex number algebraic over `ℚ` becomes an algebraic integer after multiplying by a
positive natural number (the leading coefficient of an annihilating integer polynomial). -/
theorem exists_nat_mul_isIntegral {x : ℂ} (hx : IsAlgebraic ℚ x) :
    ∃ D : ℕ, 1 ≤ D ∧ IsIntegral ℤ ((D : ℂ) * x) := by
  obtain ⟨p, hp0, hpx⟩ := hx
  -- Clear rational denominators of p ∈ ℚ[X] to obtain a nonzero polynomial q ∈ ℤ[X].
  let d : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => Rat.den_pos (p.coeff i)
  let q : ℤ[X] := ∑ i ∈ p.support,
    Polynomial.C ((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ)) * X ^ i
  have hq_map : q.map (algebraMap ℤ ℚ) = Polynomial.C (d : ℚ) * p := by
    ext n
    simp only [q, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Polynomial.coeff_C_mul]
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n]
      · simp only [↓reduceIte, map_mul, map_natCast, eq_intCast]
        have hdvd : (p.coeff n).den ∣ d := Finset.dvd_prod_of_mem _ hn
        have hden : ((p.coeff n).den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
        have hdiv : ((d / (p.coeff n).den : ℕ) : ℚ) = (d : ℚ) / ((p.coeff n).den : ℚ) := by
          rw [Nat.cast_div hdvd hden]
        rw [hdiv]
        have hrat : (p.coeff n) = ((p.coeff n).num : ℚ) / ((p.coeff n).den : ℚ) :=
          (Rat.num_div_den (p.coeff n)).symm
        conv_rhs => rw [hrat]
        ring
      · intro i _ hin
        simp [hin.symm]
      · intro hnot
        exact absurd hn hnot
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.notMem_support_iff.mp hn]
      · intro i hi
        have hin : n ≠ i := fun h => hn (h ▸ hi)
        simp [hin]
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hq_map
    have hdq : Polynomial.C (d : ℚ) ≠ 0 := by
      rw [Polynomial.C_ne_zero]
      exact_mod_cast hd_pos.ne'
    exact (mul_ne_zero hdq hp0) hq_map.symm
  have hqx : Polynomial.aeval x q = 0 := by
    have h1 : Polynomial.aeval x (q.map (algebraMap ℤ ℚ)) = Polynomial.aeval x q := by
      rw [Polynomial.aeval_map_algebraMap]
    rw [← h1, hq_map, map_mul, hpx, mul_zero]
  -- Construct a monic integer polynomial satisfied by q.leadingCoeff * x.
  let a : ℤ := q.leadingCoeff
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  let n : ℕ := q.natDegree
  let m : ℤ[X] := X ^ n + ∑ i ∈ Finset.range n,
    Polynomial.C (q.coeff i * a ^ (n - 1 - i)) * X ^ i
  have hm_monic : m.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hik : i ≠ k := by have := Finset.mem_range.mp hi; omega
    rw [Polynomial.coeff_C_mul_X_pow]
    simp [hik.symm]
  have hmax : Polynomial.aeval ((a : ℂ) * x) m = 0 := by
    have hmul : (a : ℂ) ^ (n - 1) * Polynomial.aeval x q = 0 := by rw [hqx, mul_zero]
    by_cases hn0 : n = 0
    · have hqdeg : q = Polynomial.C a := by
        have h1 : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn0
        have ha_eq : a = q.coeff 0 := by
          change q.coeff q.natDegree = q.coeff 0
          rw [show q.natDegree = 0 from hn0]
        rwa [ha_eq]
      rw [hqdeg, Polynomial.aeval_C] at hqx
      have ha_zero : (a : ℂ) = 0 := by simpa using hqx
      exact absurd (Int.cast_eq_zero.mp ha_zero) ha0
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hdecomp : Polynomial.aeval x q =
          (a : ℂ) * x ^ n + ∑ i ∈ Finset.range n, (q.coeff i : ℂ) * x ^ i := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
        simp only [eq_intCast]
        rfl
      have heval : Polynomial.aeval ((a : ℂ) * x) m =
          (a : ℂ) ^ (n - 1) * Polynomial.aeval x q := by
        rw [hdecomp, mul_add, Finset.mul_sum]
        simp only [m, map_add, map_sum, Polynomial.aeval_X,
          map_mul, map_pow, map_intCast, eq_intCast]
        congr 1
        · rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn1]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hin : i < n := Finset.mem_range.mp hi
          have hadd : n - 1 - i + i = n - 1 := Nat.sub_add_cancel (by omega)
          rw [mul_pow]
          calc (q.coeff i : ℂ) * (a : ℂ) ^ (n - 1 - i) * ((a : ℂ) ^ i * x ^ i)
              = (q.coeff i : ℂ) * ((a : ℂ) ^ (n - 1 - i) * (a : ℂ) ^ i) * x ^ i := by ring
            _ = (q.coeff i : ℂ) * (a : ℂ) ^ (n - 1) * x ^ i := by rw [← pow_add, hadd]
            _ = (a : ℂ) ^ (n - 1) * ((q.coeff i : ℂ) * x ^ i) := by ring
      rw [heval, hmul]
  have hint_a : IsIntegral ℤ ((a : ℂ) * x) := ⟨m, hm_monic, hmax⟩
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha0, ?_⟩
  rcases le_total 0 a with h | h
  · have ha_eq : (a.natAbs : ℂ) = (a : ℂ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]
    rwa [ha_eq]
  · have ha_eq : (a.natAbs : ℂ) = -(a : ℂ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h, Int.cast_neg]
    rw [ha_eq, neg_mul]
    exact hint_a.neg

/-- Simultaneous denominator clearing for three algebraic numbers `α, β, γ ∈ ℂ`. -/
theorem exists_common_denom_isIntegral {α β γ : ℂ}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (hγ : IsAlgebraic ℚ γ) :
    ∃ D : ℕ, 1 ≤ D ∧
      IsIntegral ℤ ((D : ℂ) * α) ∧ IsIntegral ℤ ((D : ℂ) * β) ∧ IsIntegral ℤ ((D : ℂ) * γ) := by
  obtain ⟨D₁, hD₁, h1⟩ := exists_nat_mul_isIntegral hα
  obtain ⟨D₂, hD₂, h2⟩ := exists_nat_mul_isIntegral hβ
  obtain ⟨D₃, hD₃, h3⟩ := exists_nat_mul_isIntegral hγ
  refine ⟨D₁ * D₂ * D₃, Nat.mul_le_mul (Nat.mul_le_mul hD₁ hD₂) hD₃, ?_, ?_, ?_⟩
  · have : ((D₁ * D₂ * D₃ : ℕ) : ℂ) * α = (((D₂ * D₃ : ℕ) : ℤ) : ℂ) * ((D₁ : ℂ) * α) := by
      push_cast; ring
    rw [this]
    exact (isIntegral_intCast (n := (D₂ * D₃ : ℤ))).mul h1
  · have : ((D₁ * D₂ * D₃ : ℕ) : ℂ) * β = (((D₁ * D₃ : ℕ) : ℤ) : ℂ) * ((D₂ : ℂ) * β) := by
      push_cast; ring
    rw [this]
    exact (isIntegral_intCast (n := (D₁ * D₃ : ℤ))).mul h2
  · have : ((D₁ * D₂ * D₃ : ℕ) : ℂ) * γ = (((D₁ * D₂ : ℕ) : ℤ) : ℂ) * ((D₃ : ℂ) * γ) := by
      push_cast; ring
    rw [this]
    exact (isIntegral_intCast (n := (D₁ * D₂ : ℤ))).mul h3

/-- **Monomial power reduction for an algebraic integer.**
If `x ∈ ℂ` is integral over `ℤ`, then there exist `d ≥ 1`, `C ≥ 1`, and integer coefficients
`c : ℕ → Fin d → ℤ` such that `x ^ r = ∑ i : Fin d, (c r i : ℂ) * x ^ (i : ℕ)` and
`|c r i| ≤ C ^ r` for every `r : ℕ` and `i : Fin d`. -/
theorem exists_power_reduction_bound {x : ℂ} (hx : IsIntegral ℤ x) :
    ∃ (d : ℕ) (C : ℕ) (c : ℕ → Fin d → ℤ),
      1 ≤ d ∧ 1 ≤ C ∧
      (∀ r : ℕ, x ^ r = ∑ i : Fin d, (c r i : ℂ) * x ^ (i : ℕ)) ∧
      (∀ (r : ℕ) (i : Fin d), |c r i| ≤ (C : ℤ) ^ r) := by
  obtain ⟨p, hpmonic, hpx⟩ := hx
  let d : ℕ := p.natDegree
  have hd_pos : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpmonic hd0
    rw [hp1, Polynomial.eval₂_one] at hpx
    exact one_ne_zero hpx
  -- Write x^d = ∑_{j < d} (-p.coeff j) * x^j.
  have hxd : x ^ d = ∑ j : Fin d, (-(p.coeff (j : ℕ)) : ℂ) * x ^ (j : ℕ) := by
    have h0 : Polynomial.aeval x p = 0 := hpx
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h0
    have hlead : p.coeff p.natDegree = 1 := hpmonic.coeff_natDegree
    rw [hlead] at h0
    simp only [map_one, one_mul, eq_intCast] at h0
    have hsum : ∑ i ∈ Finset.range d, (p.coeff i : ℂ) * x ^ i =
        ∑ j : Fin d, (p.coeff (j : ℕ) : ℂ) * x ^ (j : ℕ) :=
      (Fin.sum_univ_eq_sum_range (fun i => (p.coeff i : ℂ) * x ^ i) d).symm
    change (∑ i ∈ Finset.range d, (p.coeff i : ℂ) * x ^ i) + x ^ d = 0 at h0
    rw [hsum] at h0
    calc x ^ d
        = -(∑ j : Fin d, (p.coeff (j : ℕ) : ℂ) * x ^ (j : ℕ)) := eq_neg_of_add_eq_zero_right h0
      _ = ∑ j : Fin d, (-(p.coeff (j : ℕ)) : ℂ) * x ^ (j : ℕ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
  let C : ℕ := 1 + ∑ j : Fin d, (p.coeff (j : ℕ)).natAbs
  have hC1 : 1 ≤ C := Nat.le_add_right 1 _
  have hcoeff_le : ∀ j : Fin d, |p.coeff (j : ℕ)| + 1 ≤ (C : ℤ) := by
    intro j
    have hj : (p.coeff (j : ℕ)).natAbs ≤ ∑ k : Fin d, (p.coeff (k : ℕ)).natAbs :=
      Finset.single_le_sum (f := fun k : Fin d => (p.coeff (k : ℕ)).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have habs : |p.coeff (j : ℕ)| = ((p.coeff (j : ℕ)).natAbs : ℤ) := Int.abs_eq_natAbs _
    rw [habs]
    simp only [C]
    omega
  -- Define c recursively on r.
  let step : (Fin d → ℤ) → (Fin d → ℤ) := fun v j =>
    (if hj : (j : ℕ) = 0 then 0 else v ⟨(j : ℕ) - 1, by omega⟩) -
      v ⟨d - 1, by omega⟩ * p.coeff (j : ℕ)
  let c : ℕ → Fin d → ℤ := fun r =>
    Nat.recOn r (fun j => if (j : ℕ) = 0 then 1 else 0) (fun _ prev => step prev)
  refine ⟨d, C, c, hd_pos, hC1, ?_, ?_⟩
  · intro r
    induction r with
    | zero =>
      simp only [c, pow_zero]
      rw [Finset.sum_eq_single (⟨0, hd_pos⟩ : Fin d)]
      · simp
      · intro i _ hi
        have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ r ih =>
      have hc_succ : c (r + 1) = step (c r) := rfl
      rw [pow_succ', ih, Finset.mul_sum, hc_succ]
      -- Split the sum into i < d - 1 and i = d - 1.
      have hshift :
          ∑ i : Fin d, x * ((Int.cast (c r i) : ℂ) * x ^ (i : ℕ)) =
          (∑ j : Fin d,
              (Int.cast (if hj : (j : ℕ) = 0 then (0 : ℤ) else c r ⟨(j : ℕ) - 1, by omega⟩) : ℂ) *
                x ^ (j : ℕ)) +
            (Int.cast (c r ⟨d - 1, by omega⟩) : ℂ) * x ^ d := by
        let g₁ : ℕ → ℂ := fun i =>
          if hi : i < d then (Int.cast (c r ⟨i, hi⟩) : ℂ) * x ^ (i + 1) else 0
        let g₂ : ℕ → ℂ := fun j =>
          if hj : j < d then
            (Int.cast (if h0 : j = 0 then (0 : ℤ) else c r ⟨j - 1, by omega⟩) : ℂ) * x ^ j
          else 0
        have hlhs : ∑ i : Fin d, x * ((Int.cast (c r i) : ℂ) * x ^ (i : ℕ)) =
            ∑ i ∈ Finset.range d, g₁ i := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [g₁, i.isLt, ↓reduceDIte, pow_succ']
          ring
        have hrhs : ∑ j : Fin d,
            (Int.cast (if hj : (j : ℕ) = 0 then (0 : ℤ) else c r ⟨(j : ℕ) - 1, by omega⟩) : ℂ) *
              x ^ (j : ℕ) = ∑ j ∈ Finset.range d, g₂ j := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [g₂, j.isLt, ↓reduceDIte]
        rw [hlhs, hrhs]
        have hrange : Finset.range d = Finset.range ((d - 1) + 1) := by
          rw [Nat.sub_add_cancel hd_pos]
        rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ']
        have hg₂0 : g₂ 0 = 0 := by simp [g₂]
        have hg₁_last : g₁ (d - 1) = (Int.cast (c r ⟨d - 1, by omega⟩) : ℂ) * x ^ d := by
          have hlt : d - 1 < d := by omega
          simp [g₁, hlt, Nat.sub_add_cancel hd_pos]
        rw [hg₂0, add_zero, hg₁_last]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < d - 1 := Finset.mem_range.mp hi
        have hi1 : i + 1 < d := by omega
        have hi0 : i < d := by omega
        simp [g₁, g₂, hi0, hi1]
      rw [hshift, hxd, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [step, Int.cast_sub, Int.cast_mul]
      ring
  · intro r
    induction r with
    | zero =>
      intro i
      change |if (i : ℕ) = 0 then (1 : ℤ) else 0| ≤ (C : ℤ) ^ 0
      rw [pow_zero]
      split_ifs <;> norm_num
    | succ r ih =>
      intro i
      have hc_succ : c (r + 1) i = step (c r) i := rfl
      rw [hc_succ, pow_succ]
      simp only [step]
      have h1 : |if hj : (i : ℕ) = 0 then (0 : ℤ) else c r ⟨(i : ℕ) - 1, by omega⟩| ≤
          (C : ℤ) ^ r := by
        split_ifs
        · simp [pow_nonneg (Int.natCast_nonneg C)]
        · exact ih ⟨(i : ℕ) - 1, by omega⟩
      have h2 : |c r ⟨d - 1, by omega⟩ * p.coeff (i : ℕ)| ≤
          (C : ℤ) ^ r * |p.coeff (i : ℕ)| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ih ⟨d - 1, by omega⟩) (abs_nonneg _)
      calc |(if hj : (i : ℕ) = 0 then (0 : ℤ) else c r ⟨(i : ℕ) - 1, by omega⟩) -
              c r ⟨d - 1, by omega⟩ * p.coeff (i : ℕ)|
          ≤ |if hj : (i : ℕ) = 0 then (0 : ℤ) else c r ⟨(i : ℕ) - 1, by omega⟩| +
              |c r ⟨d - 1, by omega⟩ * p.coeff (i : ℕ)| := abs_sub _ _
        _ ≤ (C : ℤ) ^ r + (C : ℤ) ^ r * |p.coeff (i : ℕ)| := add_le_add h1 h2
        _ = (C : ℤ) ^ r * (|p.coeff (i : ℕ)| + 1) := by ring
        _ ≤ (C : ℤ) ^ r * (C : ℤ) :=
            mul_le_mul_of_nonneg_left (hcoeff_le i) (pow_nonneg (Int.natCast_nonneg C) r)

/-- **Fundamental Norm Lower Bound for Algebraic Integers.**
Let `K ⊆ ℂ` be a finite-dimensional subfield over `ℚ` of degree `d = [K : ℚ]`.
If `ξ ∈ K` is a nonzero algebraic integer (`IsIntegral ℤ (ξ : ℂ)`) and every complex embedding
`σ : K →ₐ[ℚ] ℂ` satisfies `‖σ ξ‖ ≤ M` (with `M ≥ 1`), then
`1 ≤ ‖(ξ : ℂ)‖ * M ^ (d - 1)`. -/
theorem algebraic_int_norm_lower_bound {K : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] {ξ : K} (hξ0 : ξ ≠ 0)
    (hξint : IsIntegral ℤ (ξ : ℂ)) {M : ℝ}
    (hconj : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ ξ‖ ≤ M) :
    1 ≤ ‖(ξ : ℂ)‖ * M ^ (Module.finrank ℚ K - 1) := by
  classical
  -- Pull IsIntegral ℤ from ℂ back to K along the injective map K.val.
  have hξintK : IsIntegral ℤ ξ :=
    (isIntegral_algHom_iff (K.val.restrictScalars ℤ) Subtype.val_injective).mp hξint
  -- The norm down to ℚ is integral over ℤ, hence an integer.
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ ξ) :=
    Algebra.isIntegral_norm ℚ hξintK
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_int
  have hnorm_ne : Algebra.norm ℚ ξ ≠ 0 := by
    rw [ne_eq, Algebra.norm_eq_zero_iff]
    exact hξ0
  have hn_ne : n ≠ 0 := by
    intro h0
    apply hnorm_ne
    rw [← hn, h0, map_zero]
  -- Hence ‖(Algebra.norm ℚ ξ : ℂ)‖ = |n| ≥ 1.
  have hnorm_ge : (1 : ℝ) ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ ξ)‖ := by
    rw [← hn]
    have heq : algebraMap ℚ ℂ (algebraMap ℤ ℚ n) = (n : ℂ) := by simp
    rw [heq, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hn_ne
  -- Express algebraMap ℚ ℂ (Algebra.norm ℚ ξ) as the product over all embeddings K →ₐ[ℚ] ℂ.
  have hprod : algebraMap ℚ ℂ (Algebra.norm ℚ ξ) = ∏ σ : K →ₐ[ℚ] ℂ, σ ξ :=
    Algebra.norm_eq_prod_embeddings ℚ ℂ ξ
  rw [hprod, norm_prod] at hnorm_ge
  -- Isolate the canonical inclusion embedding σ₀ = K.val.
  let σ₀ : K →ₐ[ℚ] ℂ := K.val
  have hsplit : ∏ σ : K →ₐ[ℚ] ℂ, ‖σ ξ‖ =
      ‖σ₀ ξ‖ * ∏ σ ∈ (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).erase σ₀, ‖σ ξ‖ :=
    (Finset.mul_prod_erase Finset.univ (fun σ : K →ₐ[ℚ] ℂ => ‖σ ξ‖) (Finset.mem_univ σ₀)).symm
  rw [hsplit] at hnorm_ge
  have hcard : ((Finset.univ : Finset (K →ₐ[ℚ] ℂ)).erase σ₀).card =
      Module.finrank ℚ K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ σ₀), Finset.card_univ, AlgHom.card]
  have hrest : ∏ σ ∈ (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).erase σ₀, ‖σ ξ‖ ≤
      M ^ (Module.finrank ℚ K - 1) := by
    calc ∏ σ ∈ (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).erase σ₀, ‖σ ξ‖
        ≤ ∏ _σ ∈ (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).erase σ₀, M := by
          gcongr with σ _
          exact hconj σ
      _ = M ^ ((Finset.univ : Finset (K →ₐ[ℚ] ℂ)).erase σ₀).card := Finset.prod_const M
      _ = M ^ (Module.finrank ℚ K - 1) := by rw [hcard]
  have hσ₀ : σ₀ ξ = (ξ : ℂ) := rfl
  rw [hσ₀] at hnorm_ge
  exact hnorm_ge.trans (mul_le_mul_of_nonneg_left hrest (norm_nonneg _))

/-- Division form of the fundamental norm lower bound: `1 / M ^ (d - 1) ≤ ‖(ξ : ℂ)‖`. -/
theorem algebraic_int_norm_lower_bound_div {K : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] {ξ : K} (hξ0 : ξ ≠ 0)
    (hξint : IsIntegral ℤ (ξ : ℂ)) {M : ℝ} (hM1 : 1 ≤ M)
    (hconj : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ ξ‖ ≤ M) :
    1 / M ^ (Module.finrank ℚ K - 1) ≤ ‖(ξ : ℂ)‖ := by
  have hMpos : 0 < M ^ (Module.finrank ℚ K - 1) := pow_pos (lt_of_lt_of_le zero_lt_one hM1) _
  rw [div_le_iff₀ hMpos]
  exact algebraic_int_norm_lower_bound hξ0 hξint hconj

/-! ### Section 3: Linear Independence of Exponentials (Vandermonde Derivative Nonvanishing) -/

/-- The `k`-th complex derivative of `z ↦ exp (μ * z)` is `μ ^ k * exp (μ * z)`. -/
theorem iteratedDeriv_exp_mul (k : ℕ) (μ z : ℂ) :
    iteratedDeriv k (fun w : ℂ => Complex.exp (μ * w)) z = μ ^ k * Complex.exp (μ * z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun w : ℂ => Complex.exp (μ * w)) =
        fun w : ℂ => μ ^ k * Complex.exp (μ * w) := funext ih
    rw [heq]
    have hd : HasDerivAt (fun w : ℂ => μ ^ k * Complex.exp (μ * w))
        (μ ^ k * (Complex.exp (μ * z) * μ)) z := by
      have h1 : HasDerivAt (fun w : ℂ => μ * w) μ z := by
        simpa using (hasDerivAt_id z).const_mul μ
      exact (h1.cexp).const_mul (μ ^ k)
    rw [hd.deriv]
    ring

/-- The `k`-th complex derivative of a finite exponential sum `∑ i, c i * exp (μ i * z)`. -/
theorem iteratedDeriv_expSum {ι : Type*} (s : Finset ι) (c μ : ι → ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w : ℂ => ∑ i ∈ s, c i * Complex.exp (μ i * w)) z =
      ∑ i ∈ s, c i * μ i ^ k * Complex.exp (μ i * z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun w : ℂ => ∑ i ∈ s, c i * Complex.exp (μ i * w)) =
        fun w : ℂ => ∑ i ∈ s, c i * μ i ^ k * Complex.exp (μ i * w) := funext ih
    rw [heq]
    have hd : HasDerivAt (fun w : ℂ => ∑ i ∈ s, c i * μ i ^ k * Complex.exp (μ i * w))
        (∑ i ∈ s, c i * μ i ^ k * (Complex.exp (μ i * z) * μ i)) z := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have h1 : HasDerivAt (fun w : ℂ => μ i * w) (μ i) z := by
        simpa using (hasDerivAt_id z).const_mul (μ i)
      exact (h1.cexp).const_mul (c i * μ i ^ k)
    rw [hd.deriv]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- **Vandermonde derivative nonvanishing for exponential polynomials.**
If `c : Fin n → ℂ` is nonzero and `μ : Fin n → ℂ` is injective, then the exponential polynomial
`f(z) = ∑ i, c i * exp (μ i * z)` has a nonvanishing `k`-th derivative at `0` for some `k < n`. -/
theorem exists_iteratedDeriv_expSum_ne_zero {n : ℕ} {c μ : Fin n → ℂ}
    (hc : c ≠ 0) (hμ : Function.Injective μ) :
    ∃ k : ℕ, k < n ∧
      iteratedDeriv k (fun w : ℂ => ∑ i : Fin n, c i * Complex.exp (μ i * w)) 0 ≠ 0 := by
  by_contra h
  push Not at h
  -- Rewrite the vanishing of derivatives at 0 as (vandermonde μ)ᵀ *ᵥ c = 0.
  let V : Matrix (Fin n) (Fin n) ℂ := (Matrix.vandermonde μ)ᵀ
  have hVc : V.mulVec c = 0 := by
    ext k
    simp only [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hk := h k.val k.isLt
    rw [iteratedDeriv_expSum] at hk
    simpa [mul_comm] using hk
  -- The Vandermonde determinant is nonzero since μ is injective.
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    exact sub_ne_zero.mpr (fun heq => (ne_of_gt hij) (hμ heq))
  have hinv : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  have hc0 : c = 0 := by
    have hmul : V⁻¹.mulVec (V.mulVec c) = 0 := by rw [hVc, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hinv, Matrix.one_mulVec] at hmul
    exact hmul
  exact hc hc0

/-! ### Section 4: Complex-Analytic Extrapolation (`dslope` + Maximum Modulus) -/

/-- If `f : ℂ → ℂ` is entire, then `dslope f a` is also entire for every `a : ℂ`. -/
theorem differentiable_dslope_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    Differentiable ℂ (dslope f a) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (Filter.univ_mem)).mpr hf.differentiableOn

/-- Evaluating `iteratedDeriv K ((· - a)^K * g) a` via Mathlib's analytic power-factor lemma. -/
private lemma iteratedDeriv_pow_sub_mul_self {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (a : ℂ) (K : ℕ) :
    iteratedDeriv K (fun z : ℂ => (z - a) ^ K * g z) a = (K.factorial : ℂ) * g a := by
  obtain ⟨R₂, _, hR₂⟩ :=
    iteratedDeriv_mul_pow_sub_of_analytic (k := K) (t := 0) (z₀ := a)
      (R := fun z => (z - a) ^ K * g z) (R₁ := g)
      (fun z => hg.analyticAt z) (fun z => by simp)
  simpa using hR₂ a

/-- **Single-point zero-factorization for entire functions.**
If `f : ℂ → ℂ` is entire and `iteratedDeriv k f a = 0` for all `k < K`, then there exists an
entire function `g : ℂ → ℂ` such that `f z = (z - a) ^ K * g z` for all `z : ℂ`. -/
theorem exists_entire_mul_pow_sub {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) (K : ℕ)
    (hzero : ∀ k : ℕ, k < K → iteratedDeriv k f a = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z : ℂ, f z = (z - a) ^ K * g z := by
  induction K with
  | zero => exact ⟨f, hf, fun z => by simp⟩
  | succ K ih =>
    obtain ⟨g, hg, hfg⟩ := ih (fun k hk => hzero k (Nat.lt_succ_of_lt hk))
    -- From iteratedDeriv K f a = 0 and f z = (z - a)^K * g z, deduce g a = 0.
    have hga : g a = 0 := by
      have hK : iteratedDeriv K f a = 0 := hzero K (Nat.lt_succ_self K)
      have heq : f = fun z => (z - a) ^ K * g z := funext hfg
      rw [heq, iteratedDeriv_pow_sub_mul_self hg a K] at hK
      have hfac : (K.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero K
      exact (mul_eq_zero.mp hK).resolve_left hfac
    refine ⟨dslope g a, differentiable_dslope_entire hg a, fun z => ?_⟩
    have hg_dslope : g z = (z - a) * dslope g a z := by
      have h1 := sub_smul_dslope g a z
      rw [hga, sub_zero, smul_eq_mul] at h1
      exact h1.symm
    rw [hfg z, hg_dslope, pow_succ]
    ring

/-- **Multi-point zero-factorization for entire functions.**
If `f : ℂ → ℂ` is entire and vanishes to order `≥ K` at every integer `m ∈ {0, 1, ..., M₀ - 1}`,
then there exists an entire function `g : ℂ → ℂ` such that
`f z = (∏ m ∈ Finset.range M₀, (z - m) ^ K) * g z` for all `z : ℂ`. -/
theorem exists_entire_mul_prod_pow_sub {f : ℂ → ℂ} (hf : Differentiable ℂ f) (M₀ K : ℕ)
    (hzero : ∀ m : ℕ, m < M₀ → ∀ k : ℕ, k < K → iteratedDeriv k f (m : ℂ) = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ z : ℂ, f z = (∏ m ∈ Finset.range M₀, (z - (m : ℂ)) ^ K) * g z := by
  induction M₀ with
  | zero => exact ⟨f, hf, fun z => by simp⟩
  | succ M₀ ih =>
    obtain ⟨h, hh, hfh⟩ := ih (fun m hm k hk => hzero m (Nat.lt_succ_of_lt hm) k hk)
    let P : ℂ → ℂ := fun z => ∏ m ∈ Finset.range M₀, (z - (m : ℂ)) ^ K
    have hP_diff : Differentiable ℂ P := by
      dsimp only [P]
      induction (Finset.range M₀) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have heq : (fun z : ℂ => ∏ m ∈ insert a s, (z - (m : ℂ)) ^ K) =
            fun z => (z - (a : ℂ)) ^ K * ∏ m ∈ s, (z - (m : ℂ)) ^ K := by
          funext z; exact Finset.prod_insert ha
        rw [heq]
        exact ((differentiable_id.sub_const (a : ℂ)).pow K).mul ih
    have hP_ne : P (M₀ : ℂ) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun m hm => ?_
      have hm_lt : m < M₀ := Finset.mem_range.mp hm
      refine pow_ne_zero K (sub_ne_zero.mpr ?_)
      exact_mod_cast hm_lt.ne'
    -- Show iteratedDeriv k h M₀ = 0 for all k < K by strong induction via Leibniz's rule.
    have hh_zero : ∀ k : ℕ, k < K → iteratedDeriv k h (M₀ : ℂ) = 0 := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ihk =>
        intro hk
        have hfk : iteratedDeriv k f (M₀ : ℂ) = 0 := hzero M₀ (Nat.lt_succ_self M₀) k hk
        have hfeq : f = P * h := funext hfh
        rw [hfeq, iteratedDeriv_mul (hP_diff.contDiff.contDiffAt) (hh.contDiff.contDiffAt)] at hfk
        rw [Finset.sum_range_succ'] at hfk
        have hsum0 : ∑ i ∈ Finset.range k,
            ↑(k.choose (i + 1)) * iteratedDeriv (i + 1) P (M₀ : ℂ) *
              iteratedDeriv (k - (i + 1)) h (M₀ : ℂ) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hsub_lt : k - (i + 1) < k := by
            have := Finset.mem_range.mp hi; omega
          have h0 := ihk (k - (i + 1)) hsub_lt (lt_trans hsub_lt hk)
          simp [h0]
        rw [hsum0, zero_add] at hfk
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
          Nat.sub_zero] at hfk
        exact (mul_eq_zero.mp hfk).resolve_left hP_ne
    obtain ⟨g, hg, hhg⟩ := exists_entire_mul_pow_sub hh (M₀ : ℂ) K hh_zero
    refine ⟨g, hg, fun z => ?_⟩
    rw [hfh z, hhg z, Finset.prod_range_succ]
    ring

/-- **Exact evaluation of `iteratedDeriv K f m₀` at a zero of multiplicity `K`.** -/
theorem iteratedDeriv_eq_factorial_mul_of_zeros {f g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {M₀ K m₀ : ℕ} (hm₀ : m₀ < M₀)
    (hfg : ∀ z : ℂ, f z = (∏ m ∈ Finset.range M₀, (z - (m : ℂ)) ^ K) * g z) :
    iteratedDeriv K f (m₀ : ℂ) =
      (K.factorial : ℂ) *
        (∏ m ∈ (Finset.range M₀).erase m₀, ((m₀ : ℂ) - (m : ℂ)) ^ K) * g (m₀ : ℂ) := by
  let Q : ℂ → ℂ := fun z =>
    (∏ m ∈ (Finset.range M₀).erase m₀, (z - (m : ℂ)) ^ K) * g z
  have hQ_diff : Differentiable ℂ Q := by
    refine Differentiable.mul ?_ hg
    induction ((Finset.range M₀).erase m₀) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun z : ℂ => ∏ m ∈ insert a s, (z - (m : ℂ)) ^ K) =
          fun z => (z - (a : ℂ)) ^ K * ∏ m ∈ s, (z - (m : ℂ)) ^ K := by
        funext z; exact Finset.prod_insert ha
      rw [heq]
      exact ((differentiable_id.sub_const (a : ℂ)).pow K).mul ih
  have hfeq : f = fun z => (z - (m₀ : ℂ)) ^ K * Q z := by
    funext z
    rw [hfg z]
    have hsplit : ∏ m ∈ Finset.range M₀, (z - (m : ℂ)) ^ K =
        (z - (m₀ : ℂ)) ^ K * ∏ m ∈ (Finset.range M₀).erase m₀, (z - (m : ℂ)) ^ K :=
      (Finset.mul_prod_erase (Finset.range M₀) (fun m => (z - (m : ℂ)) ^ K)
        (Finset.mem_range.mpr hm₀)).symm
    rw [hsplit]
    dsimp only [Q]
    ring
  rw [hfeq, iteratedDeriv_pow_sub_mul_self hQ_diff (m₀ : ℂ) K]
  dsimp only [Q]
  ring

/-- **Schwarz / Maximum Modulus Derivative Estimate.**
If `f : ℂ → ℂ` is entire, vanishes to order `≥ K` at `0, 1, ..., M₀ - 1` (`1 ≤ M₀`), `m₀ < M₀`,
`(M₀ : ℝ) < R`, and `‖f w‖ ≤ B_f` on the circle `‖w‖ = R` (`0 ≤ B_f`), then
`‖iteratedDeriv K f m₀‖ * (R - M₀) ^ (K * M₀) ≤ K! * M₀ ^ (K * M₀) * B_f`. -/
theorem schwarz_max_modulus_deriv_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {M₀ K m₀ : ℕ} (hM₀ : 1 ≤ M₀) (hm₀ : m₀ < M₀)
    (hzero : ∀ m : ℕ, m < M₀ → ∀ k : ℕ, k < K → iteratedDeriv k f (m : ℂ) = 0)
    {R B_f : ℝ} (hR : (M₀ : ℝ) < R)
    (hbound : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ B_f) :
    ‖iteratedDeriv K f (m₀ : ℂ)‖ * (R - (M₀ : ℝ)) ^ (K * M₀) ≤
      (K.factorial : ℝ) * (M₀ : ℝ) ^ (K * M₀) * B_f := by
  obtain ⟨g, hg, hfg⟩ := exists_entire_mul_prod_pow_sub hf M₀ K hzero
  have hRM_pos : 0 < R - (M₀ : ℝ) := sub_pos.mpr hR
  have hRM_pow_pos : 0 < (R - (M₀ : ℝ)) ^ (K * M₀) := pow_pos hRM_pos _
  -- Bound ‖g w‖ on the frontier of ball 0 R.
  have hg_frontier : ∀ w ∈ frontier (Metric.ball (0 : ℂ) R),
      ‖g w‖ ≤ B_f / (R - (M₀ : ℝ)) ^ (K * M₀) := by
    intro w hw
    have hw_norm : ‖w‖ = R := by
      rw [frontier_ball (0 : ℂ) (ne_of_gt (lt_of_le_of_lt (Nat.cast_nonneg M₀) hR)),
        Metric.mem_sphere, dist_zero_right] at hw
      exact hw
    have hprod_ge : (R - (M₀ : ℝ)) ^ (K * M₀) ≤
        ‖∏ m ∈ Finset.range M₀, (w - (m : ℂ)) ^ K‖ := by
      rw [norm_prod]
      have hterm : ∀ m ∈ Finset.range M₀, (R - (M₀ : ℝ)) ^ K ≤ ‖(w - (m : ℂ)) ^ K‖ := by
        intro m hm
        rw [norm_pow]
        refine pow_le_pow_left₀ (le_of_lt hRM_pos) ?_ K
        have hm_le : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp hm)
        calc R - (M₀ : ℝ)
            ≤ R - (m : ℝ) := sub_le_sub_left hm_le R
          _ = ‖w‖ - ‖(m : ℂ)‖ := by rw [hw_norm, Complex.norm_natCast]
          _ ≤ ‖w - (m : ℂ)‖ := norm_sub_norm_le w (m : ℂ)
      calc (R - (M₀ : ℝ)) ^ (K * M₀)
          = ((R - (M₀ : ℝ)) ^ K) ^ M₀ := pow_mul _ _ _
        _ = ∏ _m ∈ Finset.range M₀, (R - (M₀ : ℝ)) ^ K := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ m ∈ Finset.range M₀, ‖(w - (m : ℂ)) ^ K‖ := by
            gcongr with m hm
            exact hterm m hm
    have hprod_pos : 0 < ‖∏ m ∈ Finset.range M₀, (w - (m : ℂ)) ^ K‖ :=
      lt_of_lt_of_le hRM_pow_pos hprod_ge
    rw [le_div_iff₀ hRM_pow_pos]
    calc ‖g w‖ * (R - (M₀ : ℝ)) ^ (K * M₀)
        ≤ ‖g w‖ * ‖∏ m ∈ Finset.range M₀, (w - (m : ℂ)) ^ K‖ :=
          mul_le_mul_of_nonneg_left hprod_ge (norm_nonneg _)
      _ = ‖(∏ m ∈ Finset.range M₀, (w - (m : ℂ)) ^ K) * g w‖ := by
          rw [norm_mul, mul_comm]
      _ = ‖f w‖ := by rw [← hfg w]
      _ ≤ B_f := hbound w hw_norm
  -- Apply Maximum Modulus Principle on ball 0 R to g at m₀.
  have hm₀_mem : (m₀ : ℂ) ∈ closure (Metric.ball (0 : ℂ) R) := by
    apply subset_closure
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_natCast]
    exact lt_trans (by exact_mod_cast hm₀) hR
  have hg_m₀ : ‖g (m₀ : ℂ)‖ ≤ B_f / (R - (M₀ : ℝ)) ^ (K * M₀) :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hg.diffContOnCl hg_frontier hm₀_mem
  -- Evaluate iteratedDeriv K f m₀ and bound the product of differences |m₀ - m|.
  rw [iteratedDeriv_eq_factorial_mul_of_zeros hg hm₀ hfg, norm_mul, norm_mul, Complex.norm_natCast]
  have hdiff_prod : ‖∏ m ∈ (Finset.range M₀).erase m₀, ((m₀ : ℂ) - (m : ℂ)) ^ K‖ ≤
      (M₀ : ℝ) ^ (K * M₀) := by
    rw [norm_prod]
    have hcard : ((Finset.range M₀).erase m₀).card = M₀ - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hm₀), Finset.card_range]
    have hterm : ∀ m ∈ (Finset.range M₀).erase m₀, ‖((m₀ : ℂ) - (m : ℂ)) ^ K‖ ≤ (M₀ : ℝ) ^ K := by
      intro m hm
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ K
      have hm_lt : m < M₀ := Finset.mem_range.mp (Finset.mem_of_mem_erase hm)
      have hcast : ((m₀ : ℂ) - (m : ℂ)) = (((m₀ : ℤ) - (m : ℤ) : ℤ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_intCast]
      have habs : |(m₀ : ℤ) - (m : ℤ)| ≤ (M₀ : ℤ) := by
        rw [abs_le]; constructor <;> omega
      exact_mod_cast habs
    have hM1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
    calc ∏ m ∈ (Finset.range M₀).erase m₀, ‖((m₀ : ℂ) - (m : ℂ)) ^ K‖
        ≤ ∏ _m ∈ (Finset.range M₀).erase m₀, (M₀ : ℝ) ^ K := by
          gcongr with m hm
          exact hterm m hm
      _ = ((M₀ : ℝ) ^ K) ^ (M₀ - 1) := by rw [Finset.prod_const, hcard]
      _ = (M₀ : ℝ) ^ (K * (M₀ - 1)) := (pow_mul _ _ _).symm
      _ ≤ (M₀ : ℝ) ^ (K * M₀) :=
          pow_le_pow_right₀ hM1 (Nat.mul_le_mul_left K (Nat.sub_le M₀ 1))
  have hg_mul : ‖g (m₀ : ℂ)‖ * (R - (M₀ : ℝ)) ^ (K * M₀) ≤ B_f :=
    (le_div_iff₀ hRM_pow_pos).mp hg_m₀
  calc (K.factorial : ℝ) * ‖∏ m ∈ (Finset.range M₀).erase m₀, ((m₀ : ℂ) - (m : ℂ)) ^ K‖ *
          ‖g (m₀ : ℂ)‖ * (R - (M₀ : ℝ)) ^ (K * M₀)
      = (K.factorial : ℝ) * ‖∏ m ∈ (Finset.range M₀).erase m₀, ((m₀ : ℂ) - (m : ℂ)) ^ K‖ *
          (‖g (m₀ : ℂ)‖ * (R - (M₀ : ℝ)) ^ (K * M₀)) := by ring
    _ ≤ (K.factorial : ℝ) * (M₀ : ℝ) ^ (K * M₀) * B_f := by
        refine mul_le_mul ?_ hg_mul (mul_nonneg (norm_nonneg _) (le_of_lt hRM_pow_pos))
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
        exact mul_le_mul_of_nonneg_left hdiff_prod (Nat.cast_nonneg _)

/-! ### Section 5: Gelfond's Auxiliary Exponential Polynomial and Main Theorem -/

/-- **Construction of Gelfond's auxiliary exponential polynomial.**
Given algebraic numbers `α, β, γ ∈ ℂ` with `exp log_α = α` and `exp (β * log_α) = γ`, there exist
fixed constants `d_span ≥ 1` and `C_mat ≥ 2` (depending only on `α, β, γ`) such that for any
parameters `L, K₀, M₀, H ≥ 1` satisfying the Siegel inequality
`(L^2 * ((C_mat * L)^K₀ * C_mat^(L * M₀)))^(d_span * M₀ * K₀) < (H + 1)^(L^2 - d_span * M₀ * K₀)`
and `d_span * M₀ * K₀ ≤ L^2`, there exists a nonzero integer coefficient table
`p : Fin L × Fin L → ℤ` with `|p| ≤ H` such that the auxiliary exponential polynomial
`f(z) = ∑_{λ₁, λ₂} p(λ₁, λ₂) exp((λ₁ + λ₂ β) log_α z)` vanishes to order `≥ K₀` at
`0, 1, ..., M₀ - 1`. -/
theorem exists_auxiliary_expPoly {α β γ log_α : ℂ}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (hγ : IsAlgebraic ℚ γ)
    (hlog : Complex.exp log_α = α) (hγ_eq : Complex.exp (β * log_α) = γ) :
    ∃ (D d_span C_mat : ℕ), 1 ≤ D ∧ 1 ≤ d_span ∧ 2 ≤ C_mat ∧
      IsIntegral ℤ ((D : ℂ) * α) ∧ IsIntegral ℤ ((D : ℂ) * β) ∧ IsIntegral ℤ ((D : ℂ) * γ) ∧
      ∀ (L K₀ M₀ H : ℕ), 1 ≤ L → d_span * M₀ * K₀ ≤ L * L →
        ((L * L) * ((C_mat * L) ^ K₀ * C_mat ^ (L * M₀))) ^ (d_span * M₀ * K₀) <
          (H + 1) ^ (L * L - d_span * M₀ * K₀) →
        ∃ p : Fin L × Fin L → ℤ, p ≠ 0 ∧ (∀ q : Fin L × Fin L, |p q| ≤ (H : ℤ)) ∧
          ∀ (m : ℕ), m < M₀ → ∀ (k : ℕ), k < K₀ →
            iteratedDeriv k (fun z : ℂ =>
              ∑ q : Fin L × Fin L,
                (p q : ℂ) * Complex.exp (((q.1 : ℂ) + (q.2 : ℂ) * β) * log_α * z)) (m : ℂ) = 0 := by
  obtain ⟨D, hD, hα_int, hβ_int, hγ_int⟩ := exists_common_denom_isIntegral hα hβ hγ
  obtain ⟨d₁, C₁, c₁, hd₁, hC₁, hc₁_eq, hc₁_bd⟩ := exists_power_reduction_bound hα_int
  obtain ⟨d₂, C₂, c₂, hd₂, hC₂, hc₂_eq, hc₂_bd⟩ := exists_power_reduction_bound hβ_int
  obtain ⟨d₃, C₃, c₃, hd₃, hC₃, hc₃_eq, hc₃_bd⟩ := exists_power_reduction_bound hγ_int
  let d_span : ℕ := d₁ * d₂ * d₃
  let C_mat : ℕ := max 2 (max (D + C₂) (D * C₁ * (D * C₃)))
  have hd_span : 1 ≤ d_span := by
    have : 1 ≤ d₁ * d₂ := Nat.mul_le_mul hd₁ hd₂
    exact Nat.mul_le_mul this hd₃
  have hC_mat2 : 2 ≤ C_mat := le_max_left _ _
  have hC_mat1 : 1 ≤ C_mat := le_trans (by norm_num) hC_mat2
  have hDC₂ : D + C₂ ≤ C_mat := le_trans (le_max_left _ _) (le_max_right _ _)
  have hDC₁₃ : D * C₁ * (D * C₃) ≤ C_mat := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨D, d_span, C_mat, hD, hd_span, hC_mat2, hα_int, hβ_int, hγ_int, ?_⟩
  intro L K₀ M₀ H hL hdim hSiegel
  -- Index equations by eRow : Fin (d_span * M₀ * K₀) ≃ (((Fin d₁ × Fin d₂) × Fin d₃) × Fin M₀) × Fin K₀
  -- and unknowns by eCol : Fin (L * L) ≃ Fin L × Fin L.
  let eRow : Fin (d_span * M₀ * K₀) ≃ (((Fin d₁ × Fin d₂) × Fin d₃) × Fin M₀) × Fin K₀ :=
    finProdFinEquiv.symm.trans
      (Equiv.prodCongr
        (finProdFinEquiv.symm.trans
          (Equiv.prodCongr
            (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)))
            (Equiv.refl _)))
        (Equiv.refl _))
  let eCol : Fin (L * L) ≃ Fin L × Fin L := finProdFinEquiv.symm
  -- Coefficient of β'^i₂ in (D * λ₁ + λ₂ * β')^k = ∑_{r=0}^k C(k,r) (D λ₁)^(k-r) λ₂^r β'^r.
  let bCoeff : ℕ → Fin L × Fin L → Fin d₂ → ℤ := fun k q i₂ =>
    ∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℤ) * ((D * (q.1 : ℕ)) : ℤ) ^ (k - r) * ((q.2 : ℕ) : ℤ) ^ r * c₂ r i₂
  -- Entry of the integer matrix A for row (((i₁, i₂), i₃), m), k and column (λ₁, λ₂).
  let A_raw : ((((Fin d₁ × Fin d₂) × Fin d₃) × Fin M₀) × Fin K₀) → (Fin L × Fin L) → ℤ :=
    fun row q =>
      let i₁ := row.1.1.1.1
      let i₂ := row.1.1.1.2
      let i₃ := row.1.1.2
      let m := (row.1.2 : ℕ)
      let k := (row.2 : ℕ)
      bCoeff k q i₂ *
        ((D : ℤ) ^ ((L - (q.1 : ℕ)) * m) * c₁ ((q.1 : ℕ) * m) i₁) *
        ((D : ℤ) ^ ((L - (q.2 : ℕ)) * m) * c₃ ((q.2 : ℕ) * m) i₃)
  let A : Matrix (Fin (d_span * M₀ * K₀)) (Fin (L * L)) ℤ :=
    fun row col => A_raw (eRow row) (eCol col)
  -- Bound |A row col| ≤ B := (C_mat * L)^K₀ * C_mat^(L * M₀).
  let B : ℕ := (C_mat * L) ^ K₀ * C_mat ^ (L * M₀)
  have hB1 : 1 ≤ B := by
    simpa using Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul hC_mat1 hL) K₀)
      (Nat.pow_le_pow_left hC_mat1 (L * M₀))
  have hA_bd : ∀ (row : Fin (d_span * M₀ * K₀)) (col : Fin (L * L)), |A row col| ≤ (B : ℤ) := by
    intro row col
    set r0 := eRow row
    set q := eCol col
    set i₁ := r0.1.1.1.1
    set i₂ := r0.1.1.1.2
    set i₃ := r0.1.1.2
    set m := (r0.1.2 : ℕ)
    set k := (r0.2 : ℕ)
    have hk_le : k ≤ K₀ := Nat.le_of_lt r0.2.isLt
    have hm_le : m ≤ M₀ := Nat.le_of_lt r0.1.2.isLt
    have hq1_le : (q.1 : ℕ) ≤ L := Nat.le_of_lt q.1.isLt
    have hq2_le : (q.2 : ℕ) ≤ L := Nat.le_of_lt q.2.isLt
    -- Bound |bCoeff k q i₂| ≤ (C_mat * L)^K₀.
    have hb_bd : |bCoeff k q i₂| ≤ ((C_mat * L : ℕ) : ℤ) ^ K₀ := by
      have h1 : |bCoeff k q i₂| ≤
          ∑ r ∈ Finset.range (k + 1),
            (k.choose r : ℤ) * ((D * L : ℕ) : ℤ) ^ (k - r) * ((C₂ * L : ℕ) : ℤ) ^ r := by
        calc |bCoeff k q i₂|
            ≤ ∑ r ∈ Finset.range (k + 1),
                |(k.choose r : ℤ) * ((D * (q.1 : ℕ)) : ℤ) ^ (k - r) *
                  ((q.2 : ℕ) : ℤ) ^ r * c₂ r i₂| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r ∈ Finset.range (k + 1),
                (k.choose r : ℤ) * ((D * L : ℕ) : ℤ) ^ (k - r) * ((C₂ * L : ℕ) : ℤ) ^ r := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _),
                abs_pow, abs_pow,
                abs_of_nonneg (mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg _)),
                abs_of_nonneg (Int.natCast_nonneg _)]
              have hq1Z : ((D * (q.1 : ℕ) : ℕ) : ℤ) ≤ ((D * L : ℕ) : ℤ) := by
                exact_mod_cast Nat.mul_le_mul_left D hq1_le
              have hq2Z : ((q.2 : ℕ) : ℤ) ≤ (L : ℤ) := by exact_mod_cast hq2_le
              have hpow1 : ((D * (q.1 : ℕ) : ℕ) : ℤ) ^ (k - r) ≤ ((D * L : ℕ) : ℤ) ^ (k - r) :=
                pow_le_pow_left₀ (Int.natCast_nonneg _) hq1Z _
              have hpow2 : ((q.2 : ℕ) : ℤ) ^ r * |c₂ r i₂| ≤ ((C₂ * L : ℕ) : ℤ) ^ r := by
                calc ((q.2 : ℕ) : ℤ) ^ r * |c₂ r i₂|
                    ≤ (L : ℤ) ^ r * (C₂ : ℤ) ^ r :=
                      mul_le_mul (pow_le_pow_left₀ (Int.natCast_nonneg _) hq2Z r)
                        (hc₂_bd r i₂) (abs_nonneg _) (pow_nonneg (Int.natCast_nonneg _) r)
                  _ = ((C₂ * L : ℕ) : ℤ) ^ r := by push_cast; rw [← mul_pow, mul_comm]
              calc (k.choose r : ℤ) * ((D * (q.1 : ℕ)) : ℤ) ^ (k - r) *
                      ((q.2 : ℕ) : ℤ) ^ r * |c₂ r i₂|
                  = (k.choose r : ℤ) * ((D * (q.1 : ℕ)) : ℤ) ^ (k - r) *
                      (((q.2 : ℕ) : ℤ) ^ r * |c₂ r i₂|) := by ring
                _ ≤ (k.choose r : ℤ) * ((D * L : ℕ) : ℤ) ^ (k - r) * ((C₂ * L : ℕ) : ℤ) ^ r := by
                    have hnonneg : 0 ≤ ((q.2 : ℕ) : ℤ) ^ r * |c₂ r i₂| :=
                      mul_nonneg (pow_nonneg (Int.natCast_nonneg _) r) (abs_nonneg _)
                    refine mul_le_mul ?_ hpow2 hnonneg
                      (mul_nonneg (Int.natCast_nonneg _) (pow_nonneg (Int.natCast_nonneg _) _))
                    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpow1) (Int.natCast_nonneg _)
      have hbinom : ∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℤ) * ((D * L : ℕ) : ℤ) ^ (k - r) * ((C₂ * L : ℕ) : ℤ) ^ r =
          (((D + C₂) * L : ℕ) : ℤ) ^ k := by
        have h := add_pow (((C₂ * L : ℕ) : ℤ)) (((D * L : ℕ) : ℤ)) k
        have hsum_eq : (((C₂ * L : ℕ) : ℤ) + ((D * L : ℕ) : ℤ)) = (((D + C₂) * L : ℕ) : ℤ) := by
          push_cast; ring
        rw [hsum_eq] at h
        rw [h]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hbinom] at h1
      calc |bCoeff k q i₂|
          ≤ (((D + C₂) * L : ℕ) : ℤ) ^ k := h1
        _ ≤ ((C_mat * L : ℕ) : ℤ) ^ k :=
            pow_le_pow_left₀ (Int.natCast_nonneg _) (by exact_mod_cast Nat.mul_le_mul_right L hDC₂) k
        _ ≤ ((C_mat * L : ℕ) : ℤ) ^ K₀ :=
            pow_le_pow_right₀ (by exact_mod_cast Nat.mul_le_mul hC_mat1 hL) hk_le
    -- Bound the α' and γ' factors together by C_mat ^ (L * M₀).
    have hα_bd : |(D : ℤ) ^ ((L - (q.1 : ℕ)) * m) * c₁ ((q.1 : ℕ) * m) i₁| ≤
        ((D * C₁ : ℕ) : ℤ) ^ (L * M₀) := by
      rw [abs_mul, abs_pow, abs_of_nonneg (Int.natCast_nonneg D)]
      have h1 : (D : ℤ) ^ ((L - (q.1 : ℕ)) * m) * |c₁ ((q.1 : ℕ) * m) i₁| ≤
          (D : ℤ) ^ ((L - (q.1 : ℕ)) * m) * (C₁ : ℤ) ^ ((q.1 : ℕ) * m) :=
        mul_le_mul_of_nonneg_left (hc₁_bd _ _) (pow_nonneg (Int.natCast_nonneg D) _)
      have hDle : (D : ℤ) ≤ ((D * C₁ : ℕ) : ℤ) := by
        exact_mod_cast Nat.le_mul_of_pos_right D hC₁
      have hCle : (C₁ : ℤ) ≤ ((D * C₁ : ℕ) : ℤ) := by
        exact_mod_cast Nat.le_mul_of_pos_left C₁ hD
      have hsum_exp : (L - (q.1 : ℕ)) * m + (q.1 : ℕ) * m = L * m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hq1_le]
      calc (D : ℤ) ^ ((L - (q.1 : ℕ)) * m) * |c₁ ((q.1 : ℕ) * m) i₁|
          ≤ ((D * C₁ : ℕ) : ℤ) ^ ((L - (q.1 : ℕ)) * m) *
              ((D * C₁ : ℕ) : ℤ) ^ ((q.1 : ℕ) * m) :=
            h1.trans (mul_le_mul (pow_le_pow_left₀ (Int.natCast_nonneg _) hDle _)
              (pow_le_pow_left₀ (Int.natCast_nonneg _) hCle _)
              (pow_nonneg (Int.natCast_nonneg _) _) (pow_nonneg (Int.natCast_nonneg _) _))
        _ = ((D * C₁ : ℕ) : ℤ) ^ (L * m) := by rw [← pow_add, hsum_exp]
        _ ≤ ((D * C₁ : ℕ) : ℤ) ^ (L * M₀) :=
            pow_le_pow_right₀ (by exact_mod_cast Nat.mul_le_mul hD hC₁) (Nat.mul_le_mul_left L hm_le)
    have hγ_bd : |(D : ℤ) ^ ((L - (q.2 : ℕ)) * m) * c₃ ((q.2 : ℕ) * m) i₃| ≤
        ((D * C₃ : ℕ) : ℤ) ^ (L * M₀) := by
      rw [abs_mul, abs_pow, abs_of_nonneg (Int.natCast_nonneg D)]
      have h1 : (D : ℤ) ^ ((L - (q.2 : ℕ)) * m) * |c₃ ((q.2 : ℕ) * m) i₃| ≤
          (D : ℤ) ^ ((L - (q.2 : ℕ)) * m) * (C₃ : ℤ) ^ ((q.2 : ℕ) * m) :=
        mul_le_mul_of_nonneg_left (hc₃_bd _ _) (pow_nonneg (Int.natCast_nonneg D) _)
      have hDle : (D : ℤ) ≤ ((D * C₃ : ℕ) : ℤ) := by
        exact_mod_cast Nat.le_mul_of_pos_right D hC₃
      have hCle : (C₃ : ℤ) ≤ ((D * C₃ : ℕ) : ℤ) := by
        exact_mod_cast Nat.le_mul_of_pos_left C₃ hD
      have hsum_exp : (L - (q.2 : ℕ)) * m + (q.2 : ℕ) * m = L * m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hq2_le]
      calc (D : ℤ) ^ ((L - (q.2 : ℕ)) * m) * |c₃ ((q.2 : ℕ) * m) i₃|
          ≤ ((D * C₃ : ℕ) : ℤ) ^ ((L - (q.2 : ℕ)) * m) *
              ((D * C₃ : ℕ) : ℤ) ^ ((q.2 : ℕ) * m) :=
            h1.trans (mul_le_mul (pow_le_pow_left₀ (Int.natCast_nonneg _) hDle _)
              (pow_le_pow_left₀ (Int.natCast_nonneg _) hCle _)
              (pow_nonneg (Int.natCast_nonneg _) _) (pow_nonneg (Int.natCast_nonneg _) _))
        _ = ((D * C₃ : ℕ) : ℤ) ^ (L * m) := by rw [← pow_add, hsum_exp]
        _ ≤ ((D * C₃ : ℕ) : ℤ) ^ (L * M₀) :=
            pow_le_pow_right₀ (by exact_mod_cast Nat.mul_le_mul hD hC₃) (Nat.mul_le_mul_left L hm_le)
    have hαγ_bd : |(D : ℤ) ^ ((L - (q.1 : ℕ)) * m) * c₁ ((q.1 : ℕ) * m) i₁| *
        |(D : ℤ) ^ ((L - (q.2 : ℕ)) * m) * c₃ ((q.2 : ℕ) * m) i₃| ≤
        (C_mat : ℤ) ^ (L * M₀) := by
      calc |(D : ℤ) ^ ((L - (q.1 : ℕ)) * m) * c₁ ((q.1 : ℕ) * m) i₁| *
            |(D : ℤ) ^ ((L - (q.2 : ℕ)) * m) * c₃ ((q.2 : ℕ) * m) i₃|
          ≤ ((D * C₁ : ℕ) : ℤ) ^ (L * M₀) * ((D * C₃ : ℕ) : ℤ) ^ (L * M₀) :=
            mul_le_mul hα_bd hγ_bd (abs_nonneg _) (pow_nonneg (Int.natCast_nonneg _) _)
        _ = ((D * C₁ * (D * C₃) : ℕ) : ℤ) ^ (L * M₀) := by push_cast; rw [← mul_pow]
        _ ≤ (C_mat : ℤ) ^ (L * M₀) :=
            pow_le_pow_left₀ (Int.natCast_nonneg _) (by exact_mod_cast hDC₁₃) _
    change |bCoeff k q i₂ *
        ((D : ℤ) ^ ((L - (q.1 : ℕ)) * m) * c₁ ((q.1 : ℕ) * m) i₁) *
        ((D : ℤ) ^ ((L - (q.2 : ℕ)) * m) * c₃ ((q.2 : ℕ) * m) i₃)| ≤ (B : ℤ)
    rw [abs_mul, abs_mul, mul_assoc]
    calc |bCoeff k q i₂| *
          (|(D : ℤ) ^ ((L - (q.1 : ℕ)) * m) * c₁ ((q.1 : ℕ) * m) i₁| *
            |(D : ℤ) ^ ((L - (q.2 : ℕ)) * m) * c₃ ((q.2 : ℕ) * m) i₃|)
        ≤ ((C_mat * L : ℕ) : ℤ) ^ K₀ * (C_mat : ℤ) ^ (L * M₀) :=
          mul_le_mul hb_bd hαγ_bd (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (pow_nonneg (Int.natCast_nonneg _) _)
      _ = (B : ℤ) := by simp [B]
  -- Apply Siegel's Lemma to A.
  obtain ⟨x, hxne, hAx, hxH⟩ :=
    siegel_lemma A B H hdim (Nat.mul_le_mul hL hL) hB1 hA_bd hSiegel
  let p : Fin L × Fin L → ℤ := fun q => x (eCol.symm q)
  refine ⟨p, ?_, fun q => hxH (eCol.symm q), ?_⟩
  · intro hp0
    apply hxne
    funext col
    have := congrFun hp0 (eCol col)
    simpa [p] using this
  · intro m hm k hk
    -- Compute the k-th derivative at m.
    rw [iteratedDeriv_expSum]
    -- Show the inner algebraic sum vanishes by clearing D^(k + 2 * L * m).
    have hinner : ∑ q : Fin L × Fin L,
        (p q : ℂ) * (((q.1 : ℂ) + (q.2 : ℂ) * β) ^ k * α ^ ((q.1 : ℕ) * m) *
          γ ^ ((q.2 : ℕ) * m)) = 0 := by
      have hD_ne : ((D : ℂ) ^ (k + 2 * L * m)) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast (Nat.pos_of_ne_zero (by omega : D ≠ 0)).ne')
      apply (mul_eq_zero.mp ?_).resolve_left hD_ne
      rw [Finset.mul_sum]
      -- Expand each term in the monomial basis α'^i₁ * β'^i₂ * γ'^i₃.
      have hterm_exp : ∀ q : Fin L × Fin L,
          (D : ℂ) ^ (k + 2 * L * m) *
            ((p q : ℂ) * (((q.1 : ℂ) + (q.2 : ℂ) * β) ^ k * α ^ ((q.1 : ℕ) * m) *
              γ ^ ((q.2 : ℕ) * m))) =
          ∑ i₁ : Fin d₁, ∑ i₂ : Fin d₂, ∑ i₃ : Fin d₃,
            ((A_raw ((((i₁, i₂), i₃), ⟨m, hm⟩), ⟨k, hk⟩) q : ℤ) : ℂ) * (p q : ℂ) *
              (((D : ℂ) * α) ^ (i₁ : ℕ) * ((D : ℂ) * β) ^ (i₂ : ℕ) *
                ((D : ℂ) * γ) ^ (i₃ : ℕ)) := by
        intro q
        have hq1_le : (q.1 : ℕ) ≤ L := Nat.le_of_lt q.1.isLt
        have hq2_le : (q.2 : ℕ) ≤ L := Nat.le_of_lt q.2.isLt
        have h1 : (D : ℂ) ^ k * ((q.1 : ℂ) + (q.2 : ℂ) * β) ^ k =
            ∑ i₂ : Fin d₂, (bCoeff k q i₂ : ℂ) * ((D : ℂ) * β) ^ (i₂ : ℕ) := by
          rw [← mul_pow]
          have hadd : (D : ℂ) * ((q.1 : ℂ) + (q.2 : ℂ) * β) =
              ((D * (q.1 : ℕ) : ℕ) : ℂ) + (q.2 : ℂ) * ((D : ℂ) * β) := by push_cast; ring
          rw [hadd, add_comm, add_pow]
          calc ∑ r ∈ Finset.range (k + 1),
                ((q.2 : ℂ) * ((D : ℂ) * β)) ^ r * ((D * (q.1 : ℕ) : ℕ) : ℂ) ^ (k - r) *
                  (k.choose r : ℂ)
              = ∑ r ∈ Finset.range (k + 1),
                  (((k.choose r : ℤ) * ((D * (q.1 : ℕ)) : ℤ) ^ (k - r) *
                    ((q.2 : ℕ) : ℤ) ^ r : ℤ) : ℂ) *
                    (∑ i₂ : Fin d₂, (c₂ r i₂ : ℂ) * ((D : ℂ) * β) ^ (i₂ : ℕ)) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [← hc₂_eq r, mul_pow]
                push_cast; ring
            _ = ∑ r ∈ Finset.range (k + 1), ∑ i₂ : Fin d₂,
                  (((k.choose r : ℤ) * ((D * (q.1 : ℕ)) : ℤ) ^ (k - r) *
                    ((q.2 : ℕ) : ℤ) ^ r * c₂ r i₂ : ℤ) : ℂ) * ((D : ℂ) * β) ^ (i₂ : ℕ) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i₂ _ => by push_cast; ring
            _ = ∑ i₂ : Fin d₂, (bCoeff k q i₂ : ℂ) * ((D : ℂ) * β) ^ (i₂ : ℕ) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i₂ _ => ?_
                simp only [bCoeff, Int.cast_sum, Finset.sum_mul]
        have h2 : (D : ℂ) ^ (L * m) * α ^ ((q.1 : ℕ) * m) =
            ∑ i₁ : Fin d₁,
              (((D : ℤ) ^ ((L - (q.1 : ℕ)) * m) * c₁ ((q.1 : ℕ) * m) i₁ : ℤ) : ℂ) *
                ((D : ℂ) * α) ^ (i₁ : ℕ) := by
          have hexp : L * m = (L - (q.1 : ℕ)) * m + (q.1 : ℕ) * m := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hq1_le]
          rw [hexp, pow_add, mul_assoc, ← mul_pow, hc₁_eq ((q.1 : ℕ) * m), Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₁ _ => by push_cast; ring
        have h3 : (D : ℂ) ^ (L * m) * γ ^ ((q.2 : ℕ) * m) =
            ∑ i₃ : Fin d₃,
              (((D : ℤ) ^ ((L - (q.2 : ℕ)) * m) * c₃ ((q.2 : ℕ) * m) i₃ : ℤ) : ℂ) *
                ((D : ℂ) * γ) ^ (i₃ : ℕ) := by
          have hexp : L * m = (L - (q.2 : ℕ)) * m + (q.2 : ℕ) * m := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hq2_le]
          rw [hexp, pow_add, mul_assoc, ← mul_pow, hc₃_eq ((q.2 : ℕ) * m), Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₃ _ => by push_cast; ring
        have hDsplit : (D : ℂ) ^ (k + 2 * L * m) =
            (D : ℂ) ^ k * (D : ℂ) ^ (L * m) * (D : ℂ) ^ (L * m) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        calc (D : ℂ) ^ (k + 2 * L * m) *
              ((p q : ℂ) * (((q.1 : ℂ) + (q.2 : ℂ) * β) ^ k * α ^ ((q.1 : ℕ) * m) *
                γ ^ ((q.2 : ℕ) * m)))
            = (p q : ℂ) *
                (((D : ℂ) ^ k * ((q.1 : ℂ) + (q.2 : ℂ) * β) ^ k) *
                 ((D : ℂ) ^ (L * m) * α ^ ((q.1 : ℕ) * m)) *
                 ((D : ℂ) ^ (L * m) * γ ^ ((q.2 : ℕ) * m))) := by rw [hDsplit]; ring
          _ = (p q : ℂ) *
                ((∑ i₂ : Fin d₂, (bCoeff k q i₂ : ℂ) * ((D : ℂ) * β) ^ (i₂ : ℕ)) *
                 (∑ i₁ : Fin d₁,
                    (((D : ℤ) ^ ((L - (q.1 : ℕ)) * m) * c₁ ((q.1 : ℕ) * m) i₁ : ℤ) : ℂ) *
                      ((D : ℂ) * α) ^ (i₁ : ℕ)) *
                 (∑ i₃ : Fin d₃,
                    (((D : ℤ) ^ ((L - (q.2 : ℕ)) * m) * c₃ ((q.2 : ℕ) * m) i₃ : ℤ) : ℂ) *
                      ((D : ℂ) * γ) ^ (i₃ : ℕ))) := by rw [h1, h2, h3]
          _ = ∑ i₁ : Fin d₁, ∑ i₂ : Fin d₂, ∑ i₃ : Fin d₃,
                ((A_raw ((((i₁, i₂), i₃), ⟨m, hm⟩), ⟨k, hk⟩) q : ℤ) : ℂ) * (p q : ℂ) *
                  (((D : ℂ) * α) ^ (i₁ : ℕ) * ((D : ℂ) * β) ^ (i₂ : ℕ) *
                    ((D : ℂ) * γ) ^ (i₃ : ℕ)) := by
              simp only [Finset.sum_mul, Finset.mul_sum, A_raw]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₂ _ =>
                Finset.sum_congr rfl fun i₃ _ => by push_cast; ring
      simp_rw [hterm_exp]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i₃ _ => ?_
      rw [← Finset.sum_mul]
      have hrow0 : ∑ q : Fin L × Fin L,
          ((A_raw ((((i₁, i₂), i₃), ⟨m, hm⟩), ⟨k, hk⟩) q : ℤ) : ℂ) * (p q : ℂ) = 0 := by
        let rowIdx : Fin (d_span * M₀ * K₀) := eRow.symm ((((i₁, i₂), i₃), ⟨m, hm⟩), ⟨k, hk⟩)
        have hAx_row : (A.mulVec x) rowIdx = 0 := congrFun hAx rowIdx
        simp only [Matrix.mulVec, dotProduct, A, rowIdx, Equiv.apply_symm_apply] at hAx_row
        have hsum_int : ∑ q : Fin L × Fin L,
            A_raw ((((i₁, i₂), i₃), ⟨m, hm⟩), ⟨k, hk⟩) q * p q = 0 := by
          rw [← hAx_row]
          exact Equiv.sum_comp eCol (fun q => A_raw ((((i₁, i₂), i₃), ⟨m, hm⟩), ⟨k, hk⟩) q * p q)
            |>.symm.trans (Finset.sum_congr rfl fun col _ => by simp [p])
        exact_mod_cast hsum_int
      rw [hrow0, zero_mul]
    -- Relate the derivative sum to log_α ^ k * hinner.
    have hexp_eq : ∀ q : Fin L × Fin L,
        Complex.exp (((q.1 : ℂ) + (q.2 : ℂ) * β) * log_α * (m : ℂ)) =
          α ^ ((q.1 : ℕ) * m) * γ ^ ((q.2 : ℕ) * m) := by
      intro q
      have harg : ((q.1 : ℂ) + (q.2 : ℂ) * β) * log_α * (m : ℂ) =
          (((q.1 : ℕ) * m : ℕ) : ℂ) * log_α + (((q.2 : ℕ) * m : ℕ) : ℂ) * (β * log_α) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, hlog, hγ_eq]
    calc ∑ q : Fin L × Fin L,
          (p q : ℂ) * (((q.1 : ℂ) + (q.2 : ℂ) * β) * log_α) ^ k *
            Complex.exp (((q.1 : ℂ) + (q.2 : ℂ) * β) * log_α * (m : ℂ))
        = log_α ^ k * ∑ q : Fin L × Fin L,
            (p q : ℂ) * (((q.1 : ℂ) + (q.2 : ℂ) * β) ^ k * α ^ ((q.1 : ℕ) * m) *
              γ ^ ((q.2 : ℕ) * m)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [hexp_eq q, mul_pow]
          ring
      _ = 0 := by rw [hinner, mul_zero]

/-- **The Gelfond–Schneider Theorem (Hilbert's Seventh Problem, Gelfond 1934).**
If `α, β ∈ ℂ` are algebraic over `ℚ`, `log_α ∈ ℂ` satisfies `exp log_α = α` and `log_α ≠ 0`,
and `β ∉ ℚ`, then `exp (β * log_α)` is transcendental over `ℚ`. -/
theorem gelfond_schneider {α β log_α : ℂ}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hlog : Complex.exp log_α = α) (hlog_ne : log_α ≠ 0)
    (hβ_irr : β ∉ Set.range ((↑) : ℚ → ℂ)) :
    Transcendental ℚ (Complex.exp (β * log_α)) := by
  -- Prove by contradiction: assume γ = exp (β * log_α) is algebraic over ℚ.
  intro hγ
  set γ : ℂ := Complex.exp (β * log_α) with hγ_def
  obtain ⟨D, d_span, C_mat, hD, hd_span, hC_mat2, hα_int, hβ_int, hγ_int, haux⟩ :=
    exists_auxiliary_expPoly hα hβ hγ hlog rfl
  -- Form the finite-dimensional number field K = ℚ(α, β, γ) ⊆ ℂ.
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ)
  have hK_fin : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rcases hx with rfl | rfl | rfl
    · exact hα.isIntegral
    · exact hβ.isIntegral
    · exact hγ.isIntegral
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hαK : α ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hβK : β ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hγK : γ ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  let αK : K := ⟨α, hαK⟩
  let βK : K := ⟨β, hβK⟩
  let γK : K := ⟨γ, hγK⟩
  -- Bound all complex conjugates of α, β, γ by a single constant M_conj ≥ 2.
  let M_conj : ℝ := 2 + ∑ σ : K →ₐ[ℚ] ℂ, (‖σ αK‖ + ‖σ βK‖ + ‖σ γK‖)
  have hM_conj2 : 2 ≤ M_conj := by
    dsimp only [M_conj]
    linarith [Finset.sum_nonneg fun σ (_ : σ ∈ (Finset.univ : Finset (K →ₐ[ℚ] ℂ))) =>
      add_nonneg (add_nonneg (norm_nonneg (σ αK)) (norm_nonneg (σ βK))) (norm_nonneg (σ γK))]
  have hM_conj1 : 1 ≤ M_conj := by linarith
  have hconj_α : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ αK‖ ≤ M_conj := fun σ => by
    have hle : ‖σ αK‖ + ‖σ βK‖ + ‖σ γK‖ ≤
        ∑ τ : K →ₐ[ℚ] ℂ, (‖τ αK‖ + ‖τ βK‖ + ‖τ γK‖) :=
      Finset.single_le_sum (f := fun τ : K →ₐ[ℚ] ℂ => ‖τ αK‖ + ‖τ βK‖ + ‖τ γK‖)
        (fun τ _ => add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
        (Finset.mem_univ σ)
    dsimp only [M_conj]
    linarith [norm_nonneg (σ βK), norm_nonneg (σ γK)]
  have hconj_β : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ βK‖ ≤ M_conj := fun σ => by
    have hle : ‖σ αK‖ + ‖σ βK‖ + ‖σ γK‖ ≤
        ∑ τ : K →ₐ[ℚ] ℂ, (‖τ αK‖ + ‖τ βK‖ + ‖τ γK‖) :=
      Finset.single_le_sum (f := fun τ : K →ₐ[ℚ] ℂ => ‖τ αK‖ + ‖τ βK‖ + ‖τ γK‖)
        (fun τ _ => add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
        (Finset.mem_univ σ)
    dsimp only [M_conj]
    linarith [norm_nonneg (σ αK), norm_nonneg (σ γK)]
  have hconj_γ : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ γK‖ ≤ M_conj := fun σ => by
    have hle : ‖σ αK‖ + ‖σ βK‖ + ‖σ γK‖ ≤
        ∑ τ : K →ₐ[ℚ] ℂ, (‖τ αK‖ + ‖τ βK‖ + ‖τ γK‖) :=
      Finset.single_le_sum (f := fun τ : K →ₐ[ℚ] ℂ => ‖τ αK‖ + ‖τ βK‖ + ‖τ γK‖)
        (fun τ _ => add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
        (Finset.mem_univ σ)
    dsimp only [M_conj]
    linarith [norm_nonneg (σ αK), norm_nonneg (σ βK)]
  -- Define constants independent of N.
  have hlog_pos : 0 < ‖log_α‖ := norm_pos_iff.mpr hlog_ne
  let C_alg : ℝ := (C_mat : ℝ) * (D : ℝ) * (1 + M_conj) * ((D : ℝ) * M_conj) ^ 2
  have hC_alg1 : 1 ≤ C_alg := by
    have hCmat1 : (1 : ℝ) ≤ (C_mat : ℝ) := by exact_mod_cast le_trans (by norm_num) hC_mat2
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hDM1 : (1 : ℝ) ≤ (D : ℝ) * M_conj := one_le_mul_of_one_le_of_one_le hD1 hM_conj1
    have hDM2 : (1 : ℝ) ≤ ((D : ℝ) * M_conj) ^ 2 := one_le_pow₀ hDM1
    have h1M : (1 : ℝ) ≤ 1 + M_conj := by linarith
    dsimp only [C_alg]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCmat1 hD1) h1M) hDM2
  let C_low : ℝ := ((D : ℝ) ^ 3 / ‖log_α‖) * C_alg ^ (d - 1)
  have hC_low_pos : 0 < C_low := by
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    exact mul_pos (div_pos (pow_pos hDpos 3) hlog_pos)
      (pow_pos (lt_of_lt_of_le zero_lt_one hC_alg1) _)
  let C_exp : ℝ := (1 + ‖β‖) * ‖log_α‖
  have hC_exp_nonneg : 0 ≤ C_exp := mul_nonneg (by linarith [norm_nonneg β]) (le_of_lt hlog_pos)
  let C_tot : ℝ := (C_mat : ℝ) * Real.exp C_exp * C_low
  have hC_tot_pos : 0 < C_tot :=
    mul_pos (mul_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num) hC_mat2) (Real.exp_pos _))
      hC_low_pos
  -- Choose a sufficiently large integer parameter N.
  let N : ℕ := max (max (12 * d_span) (12 * d + 20)) (max 4 (Nat.ceil C_tot + 1))
  have hN_dspan : 12 * d_span ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_d : 12 * d + 20 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN_4 : 4 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN_2 : 2 ≤ N := le_trans (by norm_num) hN_4
  have hN_Ctot : C_tot < (N : ℝ) := by
    have h1 : Nat.ceil C_tot + 1 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : C_tot ≤ (Nat.ceil C_tot : ℝ) := Nat.le_ceil C_tot
    have h3 : ((Nat.ceil C_tot : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  -- Set M₀ = N, L = N^4, K₀ = N^6, H = (C_mat * N)^(12 * d_span * N^5).
  let M₀ : ℕ := N
  let L : ℕ := N ^ 4
  let K₀ : ℕ := N ^ 6
  let H : ℕ := (C_mat * N) ^ (12 * d_span * N ^ 5)
  have hL1 : 1 ≤ L := Nat.one_le_pow 4 N (by omega)
  have hM₀1 : 1 ≤ M₀ := by omega
  have hdim : d_span * M₀ * K₀ ≤ L * L := by
    have h1 : d_span * M₀ * K₀ = d_span * N ^ 7 := by dsimp only [M₀, K₀]; ring
    have h2 : L * L = N * N ^ 7 := by dsimp only [L]; ring
    rw [h1, h2]
    exact Nat.mul_le_mul_right _ (by omega)
  -- Verify the Siegel inequality for (L, K₀, M₀, H).
  have hSiegel : ((L * L) * ((C_mat * L) ^ K₀ * C_mat ^ (L * M₀))) ^ (d_span * M₀ * K₀) <
      (H + 1) ^ (L * L - d_span * M₀ * K₀) := by
    have hNB_le : L * L * ((C_mat * L) ^ K₀ * C_mat ^ (L * M₀)) ≤ (C_mat * N) ^ (6 * K₀) := by
      have h8 : 8 ≤ 2 * K₀ := by
        have : 2 ^ 6 ≤ N ^ 6 := Nat.pow_le_pow_left hN_2 6
        dsimp only [K₀]; omega
      have hL2 : L * L ≤ N ^ (2 * K₀) := by
        have : L * L = N ^ 8 := by dsimp only [L]; ring
        rw [this]
        exact Nat.pow_le_pow_right (by omega) h8
      have hLM : L * M₀ ≤ K₀ := by
        have h1 : L * M₀ = N ^ 5 := by dsimp only [L, M₀]; ring
        have h2 : K₀ = N ^ 6 := rfl
        rw [h1, h2]
        exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have hC_pow : C_mat ^ (L * M₀) ≤ C_mat ^ K₀ :=
        Nat.pow_le_pow_right (by omega) hLM
      have hCL : (C_mat * L) ^ K₀ = C_mat ^ K₀ * N ^ (4 * K₀) := by
        rw [Nat.mul_pow]; dsimp only [L]; rw [← pow_mul]
      calc L * L * ((C_mat * L) ^ K₀ * C_mat ^ (L * M₀))
          ≤ N ^ (2 * K₀) * (C_mat ^ K₀ * N ^ (4 * K₀) * C_mat ^ K₀) := by
            rw [hCL]
            exact Nat.mul_le_mul hL2 (Nat.mul_le_mul_left _ hC_pow)
        _ = C_mat ^ (2 * K₀) * N ^ (6 * K₀) := by
            have h1 : C_mat ^ K₀ * C_mat ^ K₀ = C_mat ^ (2 * K₀) := by
              rw [← pow_add, two_mul]
            have h2 : N ^ (2 * K₀) * N ^ (4 * K₀) = N ^ (6 * K₀) := by
              rw [← pow_add]; congr 1; ring
            calc N ^ (2 * K₀) * (C_mat ^ K₀ * N ^ (4 * K₀) * C_mat ^ K₀)
                = (C_mat ^ K₀ * C_mat ^ K₀) * (N ^ (2 * K₀) * N ^ (4 * K₀)) := by ring
              _ = C_mat ^ (2 * K₀) * N ^ (6 * K₀) := by rw [h1, h2]
        _ ≤ C_mat ^ (6 * K₀) * N ^ (6 * K₀) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
        _ = (C_mat * N) ^ (6 * K₀) := (Nat.mul_pow _ _ _).symm
    have hdiff_pos : 0 < L * L - d_span * M₀ * K₀ := by
      have h1 : d_span * M₀ * K₀ = d_span * N ^ 7 := by dsimp only [M₀, K₀]; ring
      have h2 : L * L = N * N ^ 7 := by dsimp only [L]; ring
      rw [h1, h2]
      have hN7 : 0 < N ^ 7 := Nat.pow_pos (by omega)
      have : d_span < N := by omega
      exact Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_right this hN7)
    have hexp_le : 6 * K₀ * (d_span * M₀ * K₀) ≤
        12 * d_span * N ^ 5 * (L * L - d_span * M₀ * K₀) := by
      have hsub : N ^ 8 ≤ 2 * (L * L - d_span * M₀ * K₀) := by
        have h1 : d_span * M₀ * K₀ = d_span * N ^ 7 := by dsimp only [M₀, K₀]; ring
        have h2 : L * L = N ^ 8 := by dsimp only [L]; ring
        have h3 : 2 * (d_span * N ^ 7) ≤ N ^ 8 := by
          have : 2 * d_span ≤ N := by omega
          calc 2 * (d_span * N ^ 7) = (2 * d_span) * N ^ 7 := by ring
            _ ≤ N * N ^ 7 := Nat.mul_le_mul_right _ this
            _ = N ^ 8 := by ring
        rw [h1, h2]; omega
      calc 6 * K₀ * (d_span * M₀ * K₀)
          = 6 * d_span * N ^ 5 * N ^ 8 := by dsimp only [M₀, K₀]; ring
        _ ≤ 6 * d_span * N ^ 5 * (2 * (L * L - d_span * M₀ * K₀)) :=
            Nat.mul_le_mul_left _ hsub
        _ = 12 * d_span * N ^ 5 * (L * L - d_span * M₀ * K₀) := by ring
    calc ((L * L) * ((C_mat * L) ^ K₀ * C_mat ^ (L * M₀))) ^ (d_span * M₀ * K₀)
        ≤ ((C_mat * N) ^ (6 * K₀)) ^ (d_span * M₀ * K₀) :=
          Nat.pow_le_pow_left hNB_le _
      _ = (C_mat * N) ^ (6 * K₀ * (d_span * M₀ * K₀)) := (pow_mul _ _ _).symm
      _ ≤ (C_mat * N) ^ (12 * d_span * N ^ 5 * (L * L - d_span * M₀ * K₀)) :=
          Nat.pow_le_pow_right (by nlinarith) hexp_le
      _ = H ^ (L * L - d_span * M₀ * K₀) := pow_mul _ _ _
      _ < (H + 1) ^ (L * L - d_span * M₀ * K₀) :=
          Nat.pow_lt_pow_left (Nat.lt_succ_self H) (ne_of_gt hdiff_pos)
  -- Obtain the nonzero auxiliary exponential polynomial f.
  obtain ⟨p, hpne, hpH, hf_zero₀⟩ := haux L K₀ M₀ H hL1 hdim hSiegel
  let f : ℂ → ℂ := fun z =>
    ∑ q : Fin L × Fin L,
      (p q : ℂ) * Complex.exp (((q.1 : ℂ) + (q.2 : ℂ) * β) * log_α * z)
  have hf_diff : Differentiable ℂ f := by
    refine Differentiable.fun_sum fun q _ => ?_
    refine Differentiable.const_mul ?_ _
    exact ((differentiable_id.const_mul _).cexp)
  -- By Vandermonde, f has a nonvanishing derivative at 0.
  have hex_ne : ∃ k : ℕ, ∃ m : ℕ, m < M₀ ∧ iteratedDeriv k f (m : ℂ) ≠ 0 := by
    let eCol : Fin (L * L) ≃ Fin L × Fin L := finProdFinEquiv.symm
    let c : Fin (L * L) → ℂ := fun i => (p (eCol i) : ℂ)
    let μ : Fin (L * L) → ℂ := fun i => (((eCol i).1 : ℂ) + ((eCol i).2 : ℂ) * β) * log_α
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hpne
      funext q
      have h := congrFun hc0 (eCol.symm q)
      simp only [c, Equiv.apply_symm_apply, Pi.zero_apply, Int.cast_eq_zero] at h
      exact h
    have hμ_inj : Function.Injective μ := by
      intro i j hij
      apply eCol.injective
      have h1 : ((eCol i).1 : ℂ) + ((eCol i).2 : ℂ) * β =
          ((eCol j).1 : ℂ) + ((eCol j).2 : ℂ) * β := mul_right_cancel₀ hlog_ne hij
      by_cases h2 : (eCol i).2 = (eCol j).2
      · rw [h2] at h1
        have h1' : ((eCol i).1 : ℂ) = ((eCol j).1 : ℂ) := add_right_cancel h1
        exact Prod.ext (Fin.ext (by exact_mod_cast h1')) h2
      · exfalso
        have hne_sub : (((eCol i).2 : ℂ) - ((eCol j).2 : ℂ)) ≠ 0 := by
          intro heq
          apply h2
          exact Fin.ext (by exact_mod_cast sub_eq_zero.mp heq)
        have hβ_eq : β = ((((eCol j).1 : ℤ) - ((eCol i).1 : ℤ) : ℚ) /
            (((eCol i).2 : ℤ) - ((eCol j).2 : ℤ) : ℚ) : ℚ) := by
          have hsub : (((eCol i).2 : ℂ) - ((eCol j).2 : ℂ)) * β =
              ((eCol j).1 : ℂ) - ((eCol i).1 : ℂ) := by linear_combination h1
          have hβc : β = (((eCol j).1 : ℂ) - ((eCol i).1 : ℂ)) /
              (((eCol i).2 : ℂ) - ((eCol j).2 : ℂ)) := eq_div_of_mul_eq hne_sub (by rwa [mul_comm])
          rw [hβc]
          push_cast
          rfl
        exact hβ_irr ⟨_, hβ_eq.symm⟩
    obtain ⟨k, _, hk⟩ := exists_iteratedDeriv_expSum_ne_zero hc_ne hμ_inj
    have hf_eq : f = fun w => ∑ i : Fin (L * L), c i * Complex.exp (μ i * w) := by
      funext w
      exact (Equiv.sum_comp eCol (fun q =>
        (p q : ℂ) * Complex.exp (((q.1 : ℂ) + (q.2 : ℂ) * β) * log_α * w))).symm
    refine ⟨k, 0, hM₀1, ?_⟩
    simpa [hf_eq] using hk
  -- Choose the minimal K with some m₀ < M₀ such that iteratedDeriv K f m₀ ≠ 0.
  classical
  let K_ord : ℕ := Nat.find hex_ne
  obtain ⟨m₀, hm₀, hne_m₀⟩ := Nat.find_spec hex_ne
  have hf_zero : ∀ m : ℕ, m < M₀ → ∀ k : ℕ, k < K_ord → iteratedDeriv k f (m : ℂ) = 0 := by
    intro m hm k hk
    by_contra h
    exact Nat.find_min hex_ne hk ⟨m, hm, h⟩
  have hK_ge : K₀ ≤ K_ord := by
    by_contra hlt
    exact hne_m₀ (hf_zero₀ m₀ hm₀ K_ord (by omega))
  have hK_pos : 1 ≤ K_ord := le_trans (Nat.one_le_pow 6 N (by omega)) hK_ge
  -- Auxiliary bounds comparing N^8, H, L*M₀ against K_ord.
  have hH_le_K : (H : ℝ) ≤ ((C_mat : ℝ) * (N : ℝ)) ^ K_ord := by
    have hexp : 12 * d_span * N ^ 5 ≤ K_ord := by
      have h1 : 12 * d_span * N ^ 5 ≤ N * N ^ 5 := Nat.mul_le_mul_right _ hN_dspan
      have h2 : N * N ^ 5 = K₀ := by dsimp only [K₀]; ring
      omega
    have hnat : H ≤ (C_mat * N) ^ K_ord :=
      Nat.pow_le_pow_right (by nlinarith) hexp
    exact_mod_cast hnat
  have hL2_le_K : ((L * L : ℕ) : ℝ) ≤ (N : ℝ) ^ K_ord := by
    have h8 : 8 ≤ K_ord := by
      have : 2 ^ 6 ≤ N ^ 6 := Nat.pow_le_pow_left hN_2 6
      dsimp only [K₀] at hK_ge; omega
    have hnat : L * L ≤ N ^ K_ord := by
      have : L * L = N ^ 8 := by dsimp only [L]; ring
      rw [this]
      exact Nat.pow_le_pow_right (by omega) h8
    exact_mod_cast hnat
  have hLM_le_K : L * M₀ ≤ K_ord := by
    have h1 : L * M₀ = N ^ 5 := by dsimp only [L, M₀]; ring
    have h2 : N ^ 5 ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    dsimp only [K₀] at hK_ge; omega
  -- Step 1: Algebraic lower bound on ‖iteratedDeriv K_ord f m₀‖.
  let ξK : K := ∑ q : Fin L × Fin L,
    (p q : K) * (((D : K) * (q.1 : K) + (q.2 : K) * ((D : K) * βK)) ^ K_ord *
      ((D : K) ^ ((L - (q.1 : ℕ)) * m₀) * ((D : K) * αK) ^ ((q.1 : ℕ) * m₀)) *
      ((D : K) ^ ((L - (q.2 : ℕ)) * m₀) * ((D : K) * γK) ^ ((q.2 : ℕ) * m₀)))
  have hξ_rel : iteratedDeriv K_ord f (m₀ : ℂ) * (D : ℂ) ^ (K_ord + 2 * L * m₀) =
      log_α ^ K_ord * (ξK : ℂ) := by
    rw [iteratedDeriv_expSum, Finset.sum_mul]
    have hval : (ξK : ℂ) = ∑ q : Fin L × Fin L,
        (p q : ℂ) * (((D : ℂ) * (q.1 : ℂ) + (q.2 : ℂ) * ((D : ℂ) * β)) ^ K_ord *
          ((D : ℂ) ^ ((L - (q.1 : ℕ)) * m₀) * ((D : ℂ) * α) ^ ((q.1 : ℕ) * m₀)) *
          ((D : ℂ) ^ ((L - (q.2 : ℕ)) * m₀) * ((D : ℂ) * γ) ^ ((q.2 : ℕ) * m₀))) := by
      simp [ξK, αK, βK, γK]
    rw [hval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq1_le : (q.1 : ℕ) ≤ L := Nat.le_of_lt q.1.isLt
    have hq2_le : (q.2 : ℕ) ≤ L := Nat.le_of_lt q.2.isLt
    have hexp_eq : Complex.exp (((q.1 : ℂ) + (q.2 : ℂ) * β) * log_α * (m₀ : ℂ)) =
        α ^ ((q.1 : ℕ) * m₀) * γ ^ ((q.2 : ℕ) * m₀) := by
      have harg : ((q.1 : ℂ) + (q.2 : ℂ) * β) * log_α * (m₀ : ℂ) =
          (((q.1 : ℕ) * m₀ : ℕ) : ℂ) * log_α + (((q.2 : ℕ) * m₀ : ℕ) : ℂ) * (β * log_α) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, hlog, hγ_def]
    rw [hexp_eq]
    have hDsplit : (D : ℂ) ^ (K_ord + 2 * L * m₀) =
        (D : ℂ) ^ K_ord *
          ((D : ℂ) ^ ((L - (q.1 : ℕ)) * m₀) * (D : ℂ) ^ ((q.1 : ℕ) * m₀)) *
          ((D : ℂ) ^ ((L - (q.2 : ℕ)) * m₀) * (D : ℂ) ^ ((q.2 : ℕ) * m₀)) := by
      have hexp1 : (L - (q.1 : ℕ)) * m₀ + (q.1 : ℕ) * m₀ = L * m₀ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hq1_le]
      have hexp2 : (L - (q.2 : ℕ)) * m₀ + (q.2 : ℕ) * m₀ = L * m₀ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hq2_le]
      rw [← pow_add (D : ℂ) ((L - (q.1 : ℕ)) * m₀), hexp1,
        ← pow_add (D : ℂ) ((L - (q.2 : ℕ)) * m₀), hexp2, ← pow_add, ← pow_add]
      congr 1; ring
    rw [hDsplit, mul_pow, mul_pow, mul_pow]
    have hlin : (D : ℂ) ^ K_ord * ((q.1 : ℂ) + (q.2 : ℂ) * β) ^ K_ord =
        ((D : ℂ) * (q.1 : ℂ) + (q.2 : ℂ) * ((D : ℂ) * β)) ^ K_ord := by
      rw [← mul_pow]; congr 1; ring
    calc (p q : ℂ) * (((q.1 : ℂ) + (q.2 : ℂ) * β) ^ K_ord * log_α ^ K_ord) *
            (α ^ ((q.1 : ℕ) * m₀) * γ ^ ((q.2 : ℕ) * m₀)) *
            ((D : ℂ) ^ K_ord * ((D : ℂ) ^ ((L - (q.1 : ℕ)) * m₀) * (D : ℂ) ^ ((q.1 : ℕ) * m₀)) *
              ((D : ℂ) ^ ((L - (q.2 : ℕ)) * m₀) * (D : ℂ) ^ ((q.2 : ℕ) * m₀)))
        = log_α ^ K_ord *
            ((p q : ℂ) * (((D : ℂ) ^ K_ord * ((q.1 : ℂ) + (q.2 : ℂ) * β) ^ K_ord) *
              ((D : ℂ) ^ ((L - (q.1 : ℕ)) * m₀) * ((D : ℂ) ^ ((q.1 : ℕ) * m₀) * α ^ ((q.1 : ℕ) * m₀))) *
              ((D : ℂ) ^ ((L - (q.2 : ℕ)) * m₀) * ((D : ℂ) ^ ((q.2 : ℕ) * m₀) * γ ^ ((q.2 : ℕ) * m₀))))) := by
          ring
      _ = log_α ^ K_ord *
            ((p q : ℂ) * (((D : ℂ) * (q.1 : ℂ) + (q.2 : ℂ) * ((D : ℂ) * β)) ^ K_ord *
              ((D : ℂ) ^ ((L - (q.1 : ℕ)) * m₀) * ((D : ℂ) ^ ((q.1 : ℕ) * m₀) * α ^ ((q.1 : ℕ) * m₀))) *
              ((D : ℂ) ^ ((L - (q.2 : ℕ)) * m₀) * ((D : ℂ) ^ ((q.2 : ℕ) * m₀) * γ ^ ((q.2 : ℕ) * m₀))))) := by
          rw [hlin]
  have hξ_ne : ξK ≠ 0 := by
    intro h0
    rw [h0, ZeroMemClass.coe_zero, mul_zero] at hξ_rel
    have hD_ne : (D : ℂ) ^ (K_ord + 2 * L * m₀) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (by omega : D ≠ 0))
    exact hne_m₀ ((mul_eq_zero.mp hξ_rel).resolve_right hD_ne)
  have hξ_int : IsIntegral ℤ (ξK : ℂ) := by
    have hval : (ξK : ℂ) = ∑ q : Fin L × Fin L,
        (p q : ℂ) * (((D : ℂ) * (q.1 : ℂ) + (q.2 : ℂ) * ((D : ℂ) * β)) ^ K_ord *
          ((D : ℂ) ^ ((L - (q.1 : ℕ)) * m₀) * ((D : ℂ) * α) ^ ((q.1 : ℕ) * m₀)) *
          ((D : ℂ) ^ ((L - (q.2 : ℕ)) * m₀) * ((D : ℂ) * γ) ^ ((q.2 : ℕ) * m₀))) := by
      simp [ξK, αK, βK, γK]
    rw [hval]
    refine IsIntegral.sum _ fun q _ => ?_
    refine (isIntegral_intCast (n := p q)).mul ?_
    refine (((((isIntegral_natCast (a := D)).mul (isIntegral_natCast (a := (q.1 : ℕ)))).add
        ((isIntegral_natCast (a := (q.2 : ℕ))).mul hβ_int)).pow K_ord).mul
        (((isIntegral_natCast (a := D)).pow _).mul (hα_int.pow _))).mul
        (((isIntegral_natCast (a := D)).pow _).mul (hγ_int.pow _))
  -- Bound every complex embedding ‖σ ξK‖ ≤ (C_alg * N^6)^K_ord.
  have hξ_conj : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ ξK‖ ≤ (C_alg * (N : ℝ) ^ 6) ^ K_ord := by
    intro σ
    have hσ_eq : σ ξK = ∑ q : Fin L × Fin L,
        (p q : ℂ) * (((D : ℂ) * (q.1 : ℂ) + (q.2 : ℂ) * ((D : ℂ) * σ βK)) ^ K_ord *
          ((D : ℂ) ^ ((L - (q.1 : ℕ)) * m₀) * ((D : ℂ) * σ αK) ^ ((q.1 : ℕ) * m₀)) *
          ((D : ℂ) ^ ((L - (q.2 : ℕ)) * m₀) * ((D : ℂ) * σ γK) ^ ((q.2 : ℕ) * m₀))) := by
      simp [ξK, map_sum, map_mul, map_pow, map_add]
    rw [hσ_eq]
    have hterm : ∀ q : Fin L × Fin L,
        ‖(p q : ℂ) * (((D : ℂ) * (q.1 : ℂ) + (q.2 : ℂ) * ((D : ℂ) * σ βK)) ^ K_ord *
          ((D : ℂ) ^ ((L - (q.1 : ℕ)) * m₀) * ((D : ℂ) * σ αK) ^ ((q.1 : ℕ) * m₀)) *
          ((D : ℂ) ^ ((L - (q.2 : ℕ)) * m₀) * ((D : ℂ) * σ γK) ^ ((q.2 : ℕ) * m₀)))‖ ≤
        (H : ℝ) * (((D : ℝ) * (1 + M_conj) * (L : ℝ)) ^ K_ord *
          ((D : ℝ) * M_conj) ^ (2 * (L * M₀))) := by
      intro q
      have hq1 : ((q.1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt q.1.isLt
      have hq2 : ((q.2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt q.2.isLt
      have hq1_le : (q.1 : ℕ) ≤ L := Nat.le_of_lt q.1.isLt
      have hq2_le : (q.2 : ℕ) ≤ L := Nat.le_of_lt q.2.isLt
      have hp_bd : ‖(p q : ℂ)‖ ≤ (H : ℝ) := by
        rw [Complex.norm_intCast]; exact_mod_cast hpH q
      have hβ_bd : ‖((D : ℂ) * (q.1 : ℂ) + (q.2 : ℂ) * ((D : ℂ) * σ βK)) ^ K_ord‖ ≤
          ((D : ℝ) * (1 + M_conj) * (L : ℝ)) ^ K_ord := by
        rw [norm_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ K_ord
        calc ‖(D : ℂ) * (q.1 : ℂ) + (q.2 : ℂ) * ((D : ℂ) * σ βK)‖
            ≤ ‖(D : ℂ) * (q.1 : ℂ)‖ + ‖(q.2 : ℂ) * ((D : ℂ) * σ βK)‖ := norm_add_le _ _
          _ = (D : ℝ) * ((q.1 : ℕ) : ℝ) + ((q.2 : ℕ) : ℝ) * ((D : ℝ) * ‖σ βK‖) := by
              simp
          _ ≤ (D : ℝ) * (L : ℝ) + (L : ℝ) * ((D : ℝ) * M_conj) := by
              refine add_le_add (mul_le_mul_of_nonneg_left hq1 (Nat.cast_nonneg D)) ?_
              exact mul_le_mul hq2 (mul_le_mul_of_nonneg_left (hconj_β σ) (Nat.cast_nonneg D))
                (mul_nonneg (Nat.cast_nonneg D) (norm_nonneg _)) (Nat.cast_nonneg L)
          _ = (D : ℝ) * (1 + M_conj) * (L : ℝ) := by ring
      have hDM1 : (1 : ℝ) ≤ (D : ℝ) * M_conj :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast hD) hM_conj1
      have hα_bd : ‖(D : ℂ) ^ ((L - (q.1 : ℕ)) * m₀) * ((D : ℂ) * σ αK) ^ ((q.1 : ℕ) * m₀)‖ ≤
          ((D : ℝ) * M_conj) ^ (L * M₀) := by
        rw [norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_natCast]
        have hDle : (D : ℝ) ≤ (D : ℝ) * M_conj := le_mul_of_one_le_right (Nat.cast_nonneg D) hM_conj1
        have hexp : (L - (q.1 : ℕ)) * m₀ + (q.1 : ℕ) * m₀ = L * m₀ := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hq1_le]
        calc (D : ℝ) ^ ((L - (q.1 : ℕ)) * m₀) * ((D : ℝ) * ‖σ αK‖) ^ ((q.1 : ℕ) * m₀)
            ≤ ((D : ℝ) * M_conj) ^ ((L - (q.1 : ℕ)) * m₀) *
                ((D : ℝ) * M_conj) ^ ((q.1 : ℕ) * m₀) :=
              mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg D) hDle _)
                (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg D) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_left (hconj_α σ) (Nat.cast_nonneg D)) _)
                (pow_nonneg (mul_nonneg (Nat.cast_nonneg D) (norm_nonneg _)) _)
                (pow_nonneg (le_trans zero_le_one hDM1) _)
          _ = ((D : ℝ) * M_conj) ^ (L * m₀) := by rw [← pow_add, hexp]
          _ ≤ ((D : ℝ) * M_conj) ^ (L * M₀) :=
              pow_le_pow_right₀ hDM1 (Nat.mul_le_mul_left L (le_of_lt hm₀))
      have hγ_bd : ‖(D : ℂ) ^ ((L - (q.2 : ℕ)) * m₀) * ((D : ℂ) * σ γK) ^ ((q.2 : ℕ) * m₀)‖ ≤
          ((D : ℝ) * M_conj) ^ (L * M₀) := by
        rw [norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_natCast]
        have hDle : (D : ℝ) ≤ (D : ℝ) * M_conj := le_mul_of_one_le_right (Nat.cast_nonneg D) hM_conj1
        have hexp : (L - (q.2 : ℕ)) * m₀ + (q.2 : ℕ) * m₀ = L * m₀ := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hq2_le]
        calc (D : ℝ) ^ ((L - (q.2 : ℕ)) * m₀) * ((D : ℝ) * ‖σ γK‖) ^ ((q.2 : ℕ) * m₀)
            ≤ ((D : ℝ) * M_conj) ^ ((L - (q.2 : ℕ)) * m₀) *
                ((D : ℝ) * M_conj) ^ ((q.2 : ℕ) * m₀) :=
              mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg D) hDle _)
                (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg D) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_left (hconj_γ σ) (Nat.cast_nonneg D)) _)
                (pow_nonneg (mul_nonneg (Nat.cast_nonneg D) (norm_nonneg _)) _)
                (pow_nonneg (le_trans zero_le_one hDM1) _)
          _ = ((D : ℝ) * M_conj) ^ (L * m₀) := by rw [← pow_add, hexp]
          _ ≤ ((D : ℝ) * M_conj) ^ (L * M₀) :=
              pow_le_pow_right₀ hDM1 (Nat.mul_le_mul_left L (le_of_lt hm₀))
      rw [norm_mul, norm_mul, norm_mul]
      have h2exp : ((D : ℝ) * M_conj) ^ (L * M₀) * ((D : ℝ) * M_conj) ^ (L * M₀) =
          ((D : ℝ) * M_conj) ^ (2 * (L * M₀)) := by rw [← pow_add, two_mul]
      rw [← h2exp]
      refine mul_le_mul hp_bd ?_ (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
        (Nat.cast_nonneg H)
      rw [mul_assoc]
      refine mul_le_mul hβ_bd (mul_le_mul hα_bd hγ_bd (norm_nonneg _) (pow_nonneg (le_trans zero_le_one hDM1) _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (pow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg D) (by linarith)) (Nat.cast_nonneg L)) _)
    have hDM1 : (1 : ℝ) ≤ (D : ℝ) * M_conj :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hD) hM_conj1
    calc ‖∑ q : Fin L × Fin L,
            (p q : ℂ) * (((D : ℂ) * (q.1 : ℂ) + (q.2 : ℂ) * ((D : ℂ) * σ βK)) ^ K_ord *
              ((D : ℂ) ^ ((L - (q.1 : ℕ)) * m₀) * ((D : ℂ) * σ αK) ^ ((q.1 : ℕ) * m₀)) *
              ((D : ℂ) ^ ((L - (q.2 : ℕ)) * m₀) * ((D : ℂ) * σ γK) ^ ((q.2 : ℕ) * m₀)))‖
        ≤ ∑ q : Fin L × Fin L,
            ‖(p q : ℂ) * (((D : ℂ) * (q.1 : ℂ) + (q.2 : ℂ) * ((D : ℂ) * σ βK)) ^ K_ord *
              ((D : ℂ) ^ ((L - (q.1 : ℕ)) * m₀) * ((D : ℂ) * σ αK) ^ ((q.1 : ℕ) * m₀)) *
              ((D : ℂ) ^ ((L - (q.2 : ℕ)) * m₀) * ((D : ℂ) * σ γK) ^ ((q.2 : ℕ) * m₀)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _q : Fin L × Fin L,
            (H : ℝ) * (((D : ℝ) * (1 + M_conj) * (L : ℝ)) ^ K_ord *
              ((D : ℝ) * M_conj) ^ (2 * (L * M₀))) := Finset.sum_le_sum fun q _ => hterm q
      _ = ((L * L : ℕ) : ℝ) * (H : ℝ) * (((D : ℝ) * (1 + M_conj) * (L : ℝ)) ^ K_ord *
            ((D : ℝ) * M_conj) ^ (2 * (L * M₀))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ (N : ℝ) ^ K_ord * ((C_mat : ℝ) * (N : ℝ)) ^ K_ord *
            (((D : ℝ) * (1 + M_conj) * (N : ℝ) ^ 4) ^ K_ord *
              (((D : ℝ) * M_conj) ^ 2) ^ K_ord) := by
          have hDM_le : ((D : ℝ) * M_conj) ^ (2 * (L * M₀)) ≤
              (((D : ℝ) * M_conj) ^ 2) ^ K_ord := by
            rw [← pow_mul]
            exact pow_le_pow_right₀ hDM1 (Nat.mul_le_mul_left 2 hLM_le_K)
          have hL_cast : (L : ℝ) = (N : ℝ) ^ 4 := by dsimp only [L]; push_cast; rfl
          rw [hL_cast]
          refine mul_le_mul
            (mul_le_mul hL2_le_K hH_le_K (Nat.cast_nonneg H) (pow_nonneg (Nat.cast_nonneg N) _))
            (mul_le_mul_of_nonneg_left hDM_le
              (pow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg D) (by linarith))
                (pow_nonneg (Nat.cast_nonneg N) 4)) _))
            (mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg D) (by linarith))
              (pow_nonneg (Nat.cast_nonneg N) 4)) _) (pow_nonneg (le_trans zero_le_one hDM1) _))
            (mul_nonneg (pow_nonneg (Nat.cast_nonneg N) _)
              (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _))
      _ = (C_alg * (N : ℝ) ^ 6) ^ K_ord := by
          dsimp only [C_alg]
          rw [← mul_pow, ← mul_pow, ← mul_pow]
          congr 1; ring
  have hnorm_lb := algebraic_int_norm_lower_bound hξ_ne hξ_int hξ_conj
  -- Combine with hξ_rel to get 1 ≤ ‖iteratedDeriv K_ord f m₀‖ * (C_low * N^(6 * d))^K_ord.
  have halg_lb : 1 ≤ ‖iteratedDeriv K_ord f (m₀ : ℂ)‖ * (C_low * (N : ℝ) ^ (6 * d)) ^ K_ord := by
    have hξ_norm : ‖(ξK : ℂ)‖ ≤
        ‖iteratedDeriv K_ord f (m₀ : ℂ)‖ * ((D : ℝ) ^ 3 / ‖log_α‖) ^ K_ord := by
      have hrel_norm : ‖iteratedDeriv K_ord f (m₀ : ℂ)‖ * (D : ℝ) ^ (K_ord + 2 * L * m₀) =
          ‖log_α‖ ^ K_ord * ‖(ξK : ℂ)‖ := by
        have := congrArg norm hξ_rel
        simpa [norm_mul, norm_pow] using this
      have hD_le : (D : ℝ) ^ (K_ord + 2 * L * m₀) ≤ ((D : ℝ) ^ 3) ^ K_ord := by
        rw [← pow_mul]
        have hexp : K_ord + 2 * L * m₀ ≤ 3 * K_ord := by
          have h1 : L * m₀ ≤ L * M₀ := Nat.mul_le_mul_left L (le_of_lt hm₀)
          have h2 : 2 * L * m₀ = 2 * (L * m₀) := by ring
          omega
        exact pow_le_pow_right₀ (by exact_mod_cast hD) hexp
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hlog_pos K_ord), mul_comm ‖(ξK : ℂ)‖,
        ← hrel_norm]
      exact mul_le_mul_of_nonneg_left hD_le (norm_nonneg _)
    have hN_pow : ((N : ℝ) ^ 6) ^ (d - 1) ≤ (N : ℝ) ^ (6 * d) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ N)) (Nat.mul_le_mul_left 6 (Nat.sub_le d 1))
    calc (1 : ℝ)
        ≤ ‖(ξK : ℂ)‖ * ((C_alg * (N : ℝ) ^ 6) ^ K_ord) ^ (d - 1) := hnorm_lb
      _ ≤ (‖iteratedDeriv K_ord f (m₀ : ℂ)‖ * ((D : ℝ) ^ 3 / ‖log_α‖) ^ K_ord) *
            ((C_alg * (N : ℝ) ^ 6) ^ (d - 1)) ^ K_ord := by
          rw [← pow_mul, mul_comm K_ord (d - 1), pow_mul]
          exact mul_le_mul_of_nonneg_right hξ_norm (pow_nonneg (pow_nonneg (by positivity) _) _)
      _ = ‖iteratedDeriv K_ord f (m₀ : ℂ)‖ *
            (((D : ℝ) ^ 3 / ‖log_α‖) * C_alg ^ (d - 1) * ((N : ℝ) ^ 6) ^ (d - 1)) ^ K_ord := by
          rw [mul_pow, mul_assoc, ← mul_pow]; congr 2; ring
      _ ≤ ‖iteratedDeriv K_ord f (m₀ : ℂ)‖ * (C_low * (N : ℝ) ^ (6 * d)) ^ K_ord := by
          dsimp only [C_low]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine pow_le_pow_left₀ (by positivity) ?_ K_ord
          exact mul_le_mul_of_nonneg_left hN_pow (le_of_lt hC_low_pos)
  -- Step 2: Analytic upper bound via Schwarz / Maximum Modulus on radius R = K_ord / N^4.
  let R : ℝ := (K_ord : ℝ) / (N : ℝ) ^ 4
  have hN4_pos : (0 : ℝ) < (N : ℝ) ^ 4 := pow_pos (by exact_mod_cast (by omega : 0 < N)) 4
  have hR_ge_2M : 2 * (M₀ : ℝ) ≤ R := by
    rw [le_div_iff₀ hN4_pos]
    have hnat : 2 * M₀ * N ^ 4 ≤ K_ord := by
      have h1 : 2 * M₀ * N ^ 4 = 2 * N ^ 5 := by dsimp only [M₀]; ring
      have h2 : 2 * N ^ 5 ≤ N ^ 6 := by
        calc 2 * N ^ 5 ≤ N * N ^ 5 := Nat.mul_le_mul_right _ hN_2
          _ = N ^ 6 := by ring
      dsimp only [K₀] at hK_ge; omega
    exact_mod_cast hnat
  have hR_gt_M : (M₀ : ℝ) < R := by
    have hMpos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀1
    linarith
  have hRM_ge : R / 2 ≤ R - (M₀ : ℝ) := by linarith
  -- Bound ‖f w‖ on ‖w‖ = R.
  let B_f : ℝ := ((C_mat : ℝ) * Real.exp C_exp * (N : ℝ) ^ 2) ^ K_ord
  have hBf_nonneg : 0 ≤ B_f := pow_nonneg (by positivity) K_ord
  have hf_circle : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ B_f := by
    intro w hw
    have hLR : (L : ℝ) * R = (K_ord : ℝ) := by
      dsimp only [L, R]
      push_cast
      exact mul_div_cancel₀ _ (ne_of_gt hN4_pos)
    calc ‖f w‖
        ≤ ∑ q : Fin L × Fin L,
            ‖(p q : ℂ) * Complex.exp (((q.1 : ℂ) + (q.2 : ℂ) * β) * log_α * w)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _q : Fin L × Fin L, (H : ℝ) * Real.exp (C_exp * (L : ℝ) * R) := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [norm_mul, Complex.norm_intCast, Complex.norm_exp]
          have hp_bd : |(p q : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hpH q
          have hre : (((q.1 : ℂ) + (q.2 : ℂ) * β) * log_α * w).re ≤ C_exp * (L : ℝ) * R := by
            have h1 : (((q.1 : ℂ) + (q.2 : ℂ) * β) * log_α * w).re ≤
                ‖((q.1 : ℂ) + (q.2 : ℂ) * β) * log_α * w‖ := Complex.re_le_norm _
            have h2 : ‖(q.1 : ℂ) + (q.2 : ℂ) * β‖ ≤ (1 + ‖β‖) * (L : ℝ) := by
              have hq1 : ((q.1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt q.1.isLt
              have hq2 : ((q.2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt q.2.isLt
              calc ‖(q.1 : ℂ) + (q.2 : ℂ) * β‖
                  ≤ ‖(q.1 : ℂ)‖ + ‖(q.2 : ℂ) * β‖ := norm_add_le _ _
                _ = ((q.1 : ℕ) : ℝ) + ((q.2 : ℕ) : ℝ) * ‖β‖ := by simp
                _ ≤ (L : ℝ) + (L : ℝ) * ‖β‖ :=
                    add_le_add hq1 (mul_le_mul_of_nonneg_right hq2 (norm_nonneg β))
                _ = (1 + ‖β‖) * (L : ℝ) := by ring
            calc (((q.1 : ℂ) + (q.2 : ℂ) * β) * log_α * w).re
                ≤ ‖(q.1 : ℂ) + (q.2 : ℂ) * β‖ * ‖log_α‖ * ‖w‖ := by
                  simpa [norm_mul] using h1
              _ ≤ ((1 + ‖β‖) * (L : ℝ)) * ‖log_α‖ * R := by
                  rw [hw]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right h2 (le_of_lt hlog_pos))
                    (le_trans (Nat.cast_nonneg M₀) (le_of_lt hR_gt_M))
              _ = C_exp * (L : ℝ) * R := by dsimp only [C_exp]; ring
          exact mul_le_mul hp_bd (Real.exp_le_exp.mpr hre) (le_of_lt (Real.exp_pos _))
            (Nat.cast_nonneg H)
      _ = ((L * L : ℕ) : ℝ) * (H : ℝ) * (Real.exp C_exp) ^ K_ord := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
            mul_assoc C_exp, hLR, ← Real.exp_nat_mul]
          push_cast; ring
      _ ≤ (N : ℝ) ^ K_ord * ((C_mat : ℝ) * (N : ℝ)) ^ K_ord * (Real.exp C_exp) ^ K_ord := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hL2_le_K hH_le_K (Nat.cast_nonneg H) (pow_nonneg (Nat.cast_nonneg N) _))
            (pow_nonneg (le_of_lt (Real.exp_pos _)) _)
      _ = B_f := by
          dsimp only [B_f]
          rw [← mul_pow, ← mul_pow]
          congr 1; ring
  have hschwarz := schwarz_max_modulus_deriv_bound hf_diff hM₀1 hm₀ hf_zero hR_gt_M hf_circle
  -- Step 3: Combine algebraic lower bound and analytic upper bound into a contradiction!
  have hRM_pos : 0 < R - (M₀ : ℝ) := sub_pos.mpr hR_gt_M
  have hcomb : (R - (M₀ : ℝ)) ^ (K_ord * M₀) ≤
      (K_ord.factorial : ℝ) * (M₀ : ℝ) ^ (K_ord * M₀) * B_f *
        (C_low * (N : ℝ) ^ (6 * d)) ^ K_ord := by
    calc (R - (M₀ : ℝ)) ^ (K_ord * M₀)
        = 1 * (R - (M₀ : ℝ)) ^ (K_ord * M₀) := (one_mul _).symm
      _ ≤ (‖iteratedDeriv K_ord f (m₀ : ℂ)‖ * (C_low * (N : ℝ) ^ (6 * d)) ^ K_ord) *
            (R - (M₀ : ℝ)) ^ (K_ord * M₀) :=
          mul_le_mul_of_nonneg_right halg_lb (pow_nonneg (le_of_lt hRM_pos) _)
      _ = (‖iteratedDeriv K_ord f (m₀ : ℂ)‖ * (R - (M₀ : ℝ)) ^ (K_ord * M₀)) *
            (C_low * (N : ℝ) ^ (6 * d)) ^ K_ord := by ring
      _ ≤ ((K_ord.factorial : ℝ) * (M₀ : ℝ) ^ (K_ord * M₀) * B_f) *
            (C_low * (N : ℝ) ^ (6 * d)) ^ K_ord :=
          mul_le_mul_of_nonneg_right hschwarz (pow_nonneg (by positivity) _)
  -- Replace K_ord! ≤ K_ord^K_ord and R - M₀ ≥ R / 2 = K_ord / (2 * N^4), then take K_ord-th root.
  have hfac_le : (K_ord.factorial : ℝ) ≤ (K_ord : ℝ) ^ K_ord := by
    exact_mod_cast Nat.factorial_le_pow K_ord
  have hR2_pos : 0 < R / 2 := by linarith
  have hpow_cmp : ((R / 2) ^ N) ^ K_ord ≤
      ((K_ord : ℝ) * (N : ℝ) ^ N * (C_tot * (N : ℝ) ^ (6 * d + 2))) ^ K_ord := by
    calc ((R / 2) ^ N) ^ K_ord
        = (R / 2) ^ (K_ord * M₀) := by rw [← pow_mul, mul_comm]
      _ ≤ (R - (M₀ : ℝ)) ^ (K_ord * M₀) :=
          pow_le_pow_left₀ (le_of_lt hR2_pos) hRM_ge _
      _ ≤ (K_ord.factorial : ℝ) * (M₀ : ℝ) ^ (K_ord * M₀) * B_f *
            (C_low * (N : ℝ) ^ (6 * d)) ^ K_ord := hcomb
      _ ≤ (K_ord : ℝ) ^ K_ord * (N : ℝ) ^ (K_ord * N) * B_f *
            (C_low * (N : ℝ) ^ (6 * d)) ^ K_ord := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _)
          refine mul_le_mul_of_nonneg_right ?_ hBf_nonneg
          exact mul_le_mul_of_nonneg_right hfac_le (pow_nonneg (Nat.cast_nonneg _) _)
      _ = ((K_ord : ℝ) * (N : ℝ) ^ N * (C_tot * (N : ℝ) ^ (6 * d + 2))) ^ K_ord := by
          dsimp only [B_f, C_tot]
          have hNN : (N : ℝ) ^ (K_ord * N) = ((N : ℝ) ^ N) ^ K_ord := by
            rw [← pow_mul, mul_comm]
          rw [hNN, ← mul_pow, ← mul_pow, ← mul_pow]
          congr 1
          have hpow_add : (N : ℝ) ^ (6 * d + 2) = (N : ℝ) ^ 2 * (N : ℝ) ^ (6 * d) := by
            rw [← pow_add, add_comm]
          rw [hpow_add]; ring
  have hbase_le : (R / 2) ^ N ≤ (K_ord : ℝ) * (N : ℝ) ^ N * (C_tot * (N : ℝ) ^ (6 * d + 2)) := by
    by_contra hlt
    push Not at hlt
    have hstrict := pow_lt_pow_left₀ hlt (by positivity) (by omega : K_ord ≠ 0)
    linarith
  -- Clear denominators in R / 2 = K_ord / (2 * N^4) and cancel K_ord > 0.
  have hK_posR : (0 : ℝ) < (K_ord : ℝ) := by exact_mod_cast hK_pos
  have h2N4_pos : (0 : ℝ) < 2 * (N : ℝ) ^ 4 := by positivity
  have hKN_le : (K_ord : ℝ) ^ N ≤
      (K_ord : ℝ) * C_tot * (2 : ℝ) ^ N * (N : ℝ) ^ (5 * N + 6 * d + 2) := by
    have hR2_eq : R / 2 = (K_ord : ℝ) / (2 * (N : ℝ) ^ 4) := by
      dsimp only [R]; rw [div_div, mul_comm ((N : ℝ) ^ 4) 2]
    rw [hR2_eq, div_pow, div_le_iff₀ (pow_pos h2N4_pos N)] at hbase_le
    calc (K_ord : ℝ) ^ N
        ≤ (K_ord : ℝ) * (N : ℝ) ^ N * (C_tot * (N : ℝ) ^ (6 * d + 2)) *
            (2 * (N : ℝ) ^ 4) ^ N := hbase_le
      _ = (K_ord : ℝ) * C_tot * (2 : ℝ) ^ N * (N : ℝ) ^ (5 * N + 6 * d + 2) := by
          rw [mul_pow, ← pow_mul]
          have h5 : (N : ℝ) ^ (5 * N + 6 * d + 2) =
              (N : ℝ) ^ N * (N : ℝ) ^ (6 * d + 2) * (N : ℝ) ^ (4 * N) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
          rw [h5]; ring
  have hKN1_le : (K_ord : ℝ) ^ (N - 1) ≤
      C_tot * (2 : ℝ) ^ N * (N : ℝ) ^ (5 * N + 6 * d + 2) := by
    have hsplit : (K_ord : ℝ) ^ N = (K_ord : ℝ) * (K_ord : ℝ) ^ (N - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]
    rw [hsplit] at hKN_le
    have h1 : (K_ord : ℝ) * (K_ord : ℝ) ^ (N - 1) ≤
        (K_ord : ℝ) * (C_tot * (2 : ℝ) ^ N * (N : ℝ) ^ (5 * N + 6 * d + 2)) := by linarith
    exact le_of_mul_le_mul_left h1 hK_posR
  -- Substitute K_ord ≥ N^6 and cancel N^(5*N + 6*d + 2) > 0.
  have hN_pow_le : (N : ℝ) ^ (N - 6 * d - 8) ≤ C_tot * (2 : ℝ) ^ N := by
    have hN6_le : ((N : ℝ) ^ 6) ^ (N - 1) ≤ (K_ord : ℝ) ^ (N - 1) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hK_ge) _
    have hle := hN6_le.trans hKN1_le
    rw [← pow_mul] at hle
    have hexp_split : 6 * (N - 1) = (N - 6 * d - 8) + (5 * N + 6 * d + 2) := by omega
    rw [hexp_split, pow_add] at hle
    have hpos : (0 : ℝ) < (N : ℝ) ^ (5 * N + 6 * d + 2) :=
      pow_pos (by exact_mod_cast (by omega : 0 < N)) _
    exact le_of_mul_le_mul_right hle hpos
  -- On the other hand, C_tot < N and 2^N ≤ 4^(N - 6*d - 9) ≤ N^(N - 6*d - 9), contradiction!
  have hN_pow_gt : C_tot * (2 : ℝ) ^ N < (N : ℝ) ^ (N - 6 * d - 8) := by
    have h2_le : (2 : ℝ) ^ N ≤ (N : ℝ) ^ (N - 6 * d - 9) := by
      have hexp : N ≤ 2 * (N - 6 * d - 9) := by omega
      calc (2 : ℝ) ^ N
          ≤ (2 : ℝ) ^ (2 * (N - 6 * d - 9)) := pow_le_pow_right₀ (by norm_num) hexp
        _ = (4 : ℝ) ^ (N - 6 * d - 9) := by rw [pow_mul]; norm_num
        _ ≤ (N : ℝ) ^ (N - 6 * d - 9) :=
            pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hN_4) _
    have hexp1 : N - 6 * d - 8 = (N - 6 * d - 9) + 1 := by omega
    rw [hexp1, pow_succ']
    calc C_tot * (2 : ℝ) ^ N
        < (N : ℝ) * (2 : ℝ) ^ N :=
          mul_lt_mul_of_pos_right hN_Ctot (pow_pos (by norm_num) N)
      _ ≤ (N : ℝ) * (N : ℝ) ^ (N - 6 * d - 9) :=
          mul_le_mul_of_nonneg_left h2_le (Nat.cast_nonneg N)
  linarith

/-! ### Section 6: Classical Corollaries of Hilbert's Seventh Problem -/

/-- Lifting transcendence from `ℂ` down to `ℝ`: if `(x : ℂ)` is transcendental over `ℚ`, then
`x : ℝ` is transcendental over `ℚ`. -/
theorem transcendental_real_of_complex {x : ℝ} (hx : Transcendental ℚ (x : ℂ)) :
    Transcendental ℚ x := by
  intro halg
  apply hx
  obtain ⟨p, hp0, hpx⟩ := halg
  refine ⟨p, hp0, ?_⟩
  let f : ℝ →ₐ[ℚ] ℂ := { Complex.ofRealHom with commutes' := fun r => by simp }
  have hmap : Polynomial.aeval (x : ℂ) p = ((Polynomial.aeval x p : ℝ) : ℂ) := by
    simpa [f] using (Polynomial.aeval_algHom_apply f x p)
  rw [hmap, hpx, Complex.ofReal_zero]

/-- Lifting algebraicity from `ℝ` up to `ℂ`. -/
theorem isAlgebraic_ofReal {x : ℝ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (x : ℂ) := by
  obtain ⟨p, hp0, hpx⟩ := hx
  refine ⟨p, hp0, ?_⟩
  let f : ℝ →ₐ[ℚ] ℂ := { Complex.ofRealHom with commutes' := fun r => by simp }
  have hmap : Polynomial.aeval (x : ℂ) p = ((Polynomial.aeval x p : ℝ) : ℂ) := by
    simpa [f] using (Polynomial.aeval_algHom_apply f x p)
  rw [hmap, hpx, Complex.ofReal_zero]

/-- **Gelfond–Schneider Theorem (`Complex.cpow` formulation).**
If `α, β ∈ ℂ` are algebraic over `ℚ` with `α ≠ 0`, `α ≠ 1`, and `β ∉ ℚ`, then `α ^ β` is
transcendental over `ℚ`. -/
theorem gelfond_schneider_cpow {α β : ℂ}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (hβ_irr : β ∉ Set.range ((↑) : ℚ → ℂ)) :
    Transcendental ℚ (α ^ β) := by
  rw [Complex.cpow_def_of_ne_zero hα0, mul_comm]
  have hlog : Complex.exp (Complex.log α) = α := Complex.exp_log hα0
  have hlog_ne : Complex.log α ≠ 0 := by
    intro h0
    rw [h0, Complex.exp_zero] at hlog
    exact hα1 hlog.symm
  exact gelfond_schneider hα hβ hlog hlog_ne hβ_irr

/-- **Gelfond–Schneider Theorem (real power formulation).**
If `a, b ∈ ℝ` are algebraic over `ℚ` with `0 < a`, `a ≠ 1`, and `b` irrational, then `a ^ b` is
transcendental over `ℚ`. -/
theorem gelfond_schneider_rpow {a b : ℝ}
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    (ha_pos : 0 < a) (ha_ne1 : a ≠ 1) (hb_irr : Irrational b) :
    Transcendental ℚ (a ^ b) := by
  apply transcendental_real_of_complex
  rw [Complex.ofReal_cpow (le_of_lt ha_pos)]
  refine gelfond_schneider_cpow (isAlgebraic_ofReal ha) (isAlgebraic_ofReal hb)
    (by exact_mod_cast ha_pos.ne') (by exact_mod_cast ha_ne1) ?_
  rintro ⟨q, hq⟩
  apply hb_irr
  refine ⟨q, ?_⟩
  exact_mod_cast hq

/-- **Transcendence of Gelfond's constant `e^π` (in `ℂ`).** -/
theorem transcendental_exp_pi_complex : Transcendental ℚ (Complex.exp (Real.pi : ℂ)) := by
  have hα : IsAlgebraic ℚ (-1 : ℂ) := by
    refine ⟨X + 1, ?_, by simp⟩
    intro h
    have := congrArg (fun p : ℚ[X] => p.coeff 0) h
    simp at this
  have hβ : IsAlgebraic ℚ (-Complex.I) := by
    refine ⟨X ^ 2 + 1, ?_, by simp⟩
    intro h
    have := congrArg (fun p : ℚ[X] => p.coeff 0) h
    simp at this
  have hlog : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have hlog_ne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have hβ_irr : -Complex.I ∉ Set.range ((↑) : ℚ → ℂ) := by
    rintro ⟨q, hq⟩
    have him := congrArg Complex.im hq
    simp at him
  have hgs := gelfond_schneider hα hβ hlog hlog_ne hβ_irr
  have harg : -Complex.I * ((Real.pi : ℂ) * Complex.I) = (Real.pi : ℂ) := by
    calc -Complex.I * ((Real.pi : ℂ) * Complex.I)
        = (Real.pi : ℂ) * (-(Complex.I * Complex.I)) := by ring
      _ = (Real.pi : ℂ) := by rw [Complex.I_mul_I, neg_neg, mul_one]
  rwa [harg] at hgs

/-- **Transcendence of Gelfond's constant `e^π` (in `ℝ`).** -/
theorem transcendental_exp_pi : Transcendental ℚ (Real.exp Real.pi) := by
  apply transcendental_real_of_complex
  simpa [Complex.ofReal_exp] using transcendental_exp_pi_complex

/-- **Hilbert's benchmark example: `2^√2` is transcendental over `ℚ`.** -/
theorem transcendental_two_rpow_sqrt_two : Transcendental ℚ ((2 : ℝ) ^ Real.sqrt 2) := by
  have h2 : IsAlgebraic ℚ (2 : ℝ) := ⟨X - 2, by
    intro h
    have := congrArg (fun p : ℚ[X] => p.coeff 1) h
    simp at this, by simp [map_ofNat]⟩
  have hsqrt2 : IsAlgebraic ℚ (Real.sqrt 2) := ⟨X ^ 2 - 2, by
    intro h
    have := congrArg (fun p : ℚ[X] => p.coeff 2) h
    simp at this, by simp [map_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]⟩
  exact gelfond_schneider_rpow h2 hsqrt2 (by norm_num) (by norm_num) irrational_sqrt_two

/-- **Ratio of Logarithms Corollary.**
If `α, γ ∈ ℂ` are algebraic over `ℚ`, `exp log_α = α`, `exp log_γ = γ`, `log_α ≠ 0`, and
`log_γ / log_α ∉ ℚ`, then `log_γ / log_α` is transcendental over `ℚ`. -/
theorem transcendental_log_ratio {α γ log_α log_γ : ℂ}
    (hα : IsAlgebraic ℚ α) (hγ : IsAlgebraic ℚ γ)
    (hlogα : Complex.exp log_α = α) (hlogγ : Complex.exp log_γ = γ)
    (hlogα_ne : log_α ≠ 0)
    (hratio_irr : log_γ / log_α ∉ Set.range ((↑) : ℚ → ℂ)) :
    Transcendental ℚ (log_γ / log_α) := by
  intro hratio_alg
  have hgs := gelfond_schneider hα hratio_alg hlogα hlogα_ne hratio_irr
  rw [div_mul_cancel₀ _ hlogα_ne, hlogγ] at hgs
  exact hgs hγ

end SovietLean.Gelfond1934
