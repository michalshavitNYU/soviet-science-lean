module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Linnik (1941), *The large sieve*

Entry: `entries/number-theory/1941-linnik-large-sieve/`.

Yu. V. Linnik, «Большое решето», *Doklady Akademii Nauk SSSR* **30** (1941), no. 4, 292–294.

In this concise, epoch-making note, Yuri Vladimirovich Linnik introduced the **Large Sieve**, a new
method in analytic number theory capable of bounding the size of a set of integers `A ⊆ (M, M + N]`
that avoids a *growing* number `ω(p)` of residue classes modulo primes `p` — in contrast to the
classical small sieves of Brun and Selberg, which handle bounded `ω(p)`. Linnik's original
motivation was Vinogradov's hypothesis on the least quadratic nonresidue modulo a prime, and the
method subsequently grew — through the analytic refinements of Rényi, Roth, Bombieri, Davenport–
Halberstam, Gallagher (1967), and Montgomery (1968) — into one of the central pillars of modern
analytic number theory, underpinning the Bombieri–Vinogradov theorem on primes in arithmetic
progressions.

## Formal version

This file formalizes the full analytic and arithmetic architecture of the Large Sieve, completely
proved with zero `sorry` and standard axioms only:

1. **Duality principle for finite bilinear forms**:
   * `large_sieve_duality`, `large_sieve_duality_of_nonempty`: equivalence of `ℓ²` operator-norm
     bounds for a finite complex matrix `c : ι → κ → ℂ` and its transpose.
2. **Gallagher's Sobolev inequality on intervals**:
   * `gallagher_sobolev_lemma`: `‖f x‖ ≤ δ⁻¹ ∫_{x-δ/2}^{x+δ/2} ‖f‖ + (1/2) ∫_{x-δ/2}^{x+δ/2} ‖f'‖`;
   * `gallagher_sobolev_sq`: `‖f x‖² ≤ δ⁻¹ ∫_{x-δ/2}^{x+δ/2} ‖f‖² + ∫_{x-δ/2}^{x+δ/2} ‖f‖ ‖f'‖`.
3. **Analytic Large Sieve inequality (Gallagher's proof)**:
   * `e`, `distInt`, `trigPoly`, `IsWellSpaced`;
   * `integral_e_int`, `expSum_parseval`, `shifted_expSum_parseval`;
   * `wellSpaced_intervals_disjoint_mod_one`, `sum_integral_wellSpaced_le`;
   * `analytic_large_sieve`:
     `∑ r, ‖trigPoly M N a (α r)‖² ≤ (δ⁻¹ + π N) ∑_{n=M+1}^{M+N} ‖a n‖²`;
   * `analytic_large_sieve_dual`: dual exponential-sum bound via `large_sieve_duality`.
4. **Farey-fraction Large Sieve**:
   * `fareyPairs`, `farey_wellSpaced`: `1 / Q²` spacing of reduced Farey fractions `a / q`
     (`1 ≤ q ≤ Q`, `0 ≤ a < q`, `gcd(a, q) = 1`);
   * `large_sieve_farey`:
     `∑_{q=1}^Q ∑_{(a,q)=1} ‖trigPoly M N a_seq (a / q)‖² ≤ (Q² + π N) ∑ ‖a_seq n‖²`.
5. **Linnik's Arithmetic Large Sieve and classic applications**:
   * `weighted_mod_fourier_parseval`, `prime_residue_variance_identity`,
     `prime_residue_variance_lower_bound`: finite Fourier analysis on `ℤ/pℤ` and residue-class
     variance lower bound `(ω / (p - ω)) |A|²`;
   * `primitiveEnergy`, `primitiveEnergy_mul_prime_ge`, `primitiveEnergy_squarefree_ge`:
     Montgomery's (1968) CRT multiplicative refinement for squarefree moduli;
   * `arithmetic_large_sieve_primes`: Linnik's prime-moduli arithmetic large sieve;
   * `arithmetic_large_sieve_squarefree`: full squarefree-moduli arithmetic large sieve;
   * `log_add_one_le_harmonic`, `harmonic_le_sum_squarefree_inv_totient`: elementary lower bound
     `log (Q + 1) ≤ H_Q ≤ ∑_{q ≤ Q, μ²(q)=1} 1 / φ(q)`;
   * `brun_titchmarsh_large_sieve_gt`, `brun_titchmarsh_large_sieve`: explicit large-sieve
     upper bound on primes in intervals `(M, M + N]`;
   * `twin_primes_large_sieve`: explicit large-sieve upper bound on twin primes in `(M, M + N]`.
-/

@[expose] public section

namespace SovietLean.Linnik1941

open MeasureTheory Filter Set Finset BigOperators
open scoped Topology

/-! ### Section 1: Duality Principle for Finite Bilinear Forms -/

private lemma large_sieve_duality_imp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → κ → ℂ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : ∀ a : κ → ℂ, ∑ r : ι, ‖∑ n : κ, c r n * a n‖ ^ 2 ≤ Δ * ∑ n : κ, ‖a n‖ ^ 2) :
    ∀ b : ι → ℂ, ∑ n : κ, ‖∑ r : ι, c r n * b r‖ ^ 2 ≤ Δ * ∑ r : ι, ‖b r‖ ^ 2 := by
  intro b
  set S : ℝ := ∑ n : κ, ‖∑ r : ι, c r n * b r‖ ^ 2 with hS_def
  set a : κ → ℂ := fun n ↦ starRingEnd ℂ (∑ r : ι, c r n * b r) with ha_def
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha_sq : ∑ n : κ, ‖a n‖ ^ 2 = S := by
    simp only [ha_def, hS_def, Complex.norm_conj]
  have hbilin : ∑ r : ι, (∑ n : κ, c r n * a n) * b r = (S : ℂ) := by
    have hswap :
        ∑ r : ι, (∑ n : κ, c r n * a n) * b r =
          ∑ n : κ, (∑ r : ι, c r n * b r) * a n := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hswap, hS_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [ha_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hS_le : S ≤ ∑ r : ι, ‖∑ n : κ, c r n * a n‖ * ‖b r‖ := by
    calc S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS_nonneg]
      _ = ‖∑ r : ι, (∑ n : κ, c r n * a n) * b r‖ := by rw [hbilin]
      _ ≤ ∑ r : ι, ‖(∑ n : κ, c r n * a n) * b r‖ := norm_sum_le _ _
      _ = ∑ r : ι, ‖∑ n : κ, c r n * a n‖ * ‖b r‖ := by
        refine Finset.sum_congr rfl fun r _ ↦ norm_mul _ _
  have hS_sq : S ^ 2 ≤ (Δ * S) * ∑ r : ι, ‖b r‖ ^ 2 := by
    have hcs :
        (∑ r : ι, ‖∑ n : κ, c r n * a n‖ * ‖b r‖) ^ 2 ≤
          (∑ r : ι, ‖∑ n : κ, c r n * a n‖ ^ 2) * (∑ r : ι, ‖b r‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun r ↦ ‖∑ n : κ, c r n * a n‖) (fun r ↦ ‖b r‖)
    have h1 : S ^ 2 ≤ (∑ r : ι, ‖∑ n : κ, c r n * a n‖ * ‖b r‖) ^ 2 :=
      pow_le_pow_left₀ hS_nonneg hS_le 2
    have h2 :
        (∑ r : ι, ‖∑ n : κ, c r n * a n‖ ^ 2) * (∑ r : ι, ‖b r‖ ^ 2) ≤
          (Δ * S) * (∑ r : ι, ‖b r‖ ^ 2) := by
      have ha_bound := h a
      rw [ha_sq] at ha_bound
      exact mul_le_mul_of_nonneg_right ha_bound (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact h1.trans (hcs.trans h2)
  rcases hS_nonneg.eq_or_lt with hS0 | hSpos
  · rw [← hS0]
    exact mul_nonneg hΔ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · nlinarith

/-- **Duality principle for finite bilinear forms**: for finite index sets `ι, κ`, any complex
matrix `c : ι → κ → ℂ`, and `Δ ≥ 0`, the `ℓ²` operator-norm bound `≤ Δ` holds for `c` if and only
if it holds for its transpose. -/
theorem large_sieve_duality {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → κ → ℂ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (∀ a : κ → ℂ, ∑ r : ι, ‖∑ n : κ, c r n * a n‖ ^ 2 ≤ Δ * ∑ n : κ, ‖a n‖ ^ 2) ↔
    (∀ b : ι → ℂ, ∑ n : κ, ‖∑ r : ι, c r n * b r‖ ^ 2 ≤ Δ * ∑ r : ι, ‖b r‖ ^ 2) :=
  ⟨large_sieve_duality_imp c hΔ, large_sieve_duality_imp (fun n r ↦ c r n) hΔ⟩

/-- When both index sets are nonempty, `0 ≤ Δ` is automatic in the duality principle. -/
theorem large_sieve_duality_of_nonempty {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (c : ι → κ → ℂ) (Δ : ℝ) :
    (∀ a : κ → ℂ, ∑ r : ι, ‖∑ n : κ, c r n * a n‖ ^ 2 ≤ Δ * ∑ n : κ, ‖a n‖ ^ 2) ↔
    (∀ b : ι → ℂ, ∑ n : κ, ‖∑ r : ι, c r n * b r‖ ^ 2 ≤ Δ * ∑ r : ι, ‖b r‖ ^ 2) := by
  constructor
  · intro h
    have hΔ : 0 ≤ Δ := by
      have h1 := h (fun _ ↦ (1 : ℂ))
      have hpos : (0 : ℝ) < ∑ _ : κ, ‖(1 : ℂ)‖ ^ 2 := by
        simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact Nat.cast_pos.mpr Fintype.card_pos
      have hnn : 0 ≤ ∑ r : ι, ‖∑ n : κ, c r n * (1 : ℂ)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    exact (large_sieve_duality c hΔ).mp h
  · intro h
    have hΔ : 0 ≤ Δ := by
      have h1 := h (fun _ ↦ (1 : ℂ))
      have hpos : (0 : ℝ) < ∑ _ : ι, ‖(1 : ℂ)‖ ^ 2 := by
        simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact Nat.cast_pos.mpr Fintype.card_pos
      have hnn : 0 ≤ ∑ n : κ, ‖∑ r : ι, c r n * (1 : ℂ)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    exact (large_sieve_duality c hΔ).mpr h

/-! ### Section 2: Gallagher's Sobolev Inequality on Intervals -/

/-- **Gallagher's Sobolev inequality (1967)** for a `C¹` complex-valued function on
`[x - δ/2, x + δ/2]`:
`‖f x‖ ≤ δ⁻¹ ∫_{x - δ/2}^{x + δ/2} ‖f t‖ dt + (1/2) ∫_{x - δ/2}^{x + δ/2} ‖f' t‖ dt`. -/
theorem gallagher_sobolev_lemma {f f' : ℝ → ℂ} {x δ : ℝ} (hδ : 0 < δ)
    (hderiv : ∀ t ∈ Set.Icc (x - δ / 2) (x + δ / 2), HasDerivAt f (f' t) t)
    (hcont' : ContinuousOn f' (Set.Icc (x - δ / 2) (x + δ / 2))) :
    ‖f x‖ ≤ δ⁻¹ * (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖) +
      (1 / 2) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖f' t‖) := by
  have hle_l : x - δ / 2 ≤ x := by linarith
  have hle_r : x ≤ x + δ / 2 := by linarith
  have hle_lr : x - δ / 2 ≤ x + δ / 2 := by linarith
  have hcont_f : ContinuousOn f (Set.Icc (x - δ / 2) (x + δ / 2)) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hcont_nf : ContinuousOn (fun t ↦ ‖f t‖) (Set.Icc (x - δ / 2) (x + δ / 2)) :=
    continuous_norm.comp_continuousOn hcont_f
  have hcont_nf' : ContinuousOn (fun t ↦ ‖f' t‖) (Set.Icc (x - δ / 2) (x + δ / 2)) :=
    continuous_norm.comp_continuousOn hcont'
  have hint_nf_l : IntervalIntegrable (fun t ↦ ‖f t‖) volume (x - δ / 2) x :=
    (hcont_nf.mono (Set.Icc_subset_Icc_right hle_r)).intervalIntegrable_of_Icc hle_l
  have hint_nf_r : IntervalIntegrable (fun t ↦ ‖f t‖) volume x (x + δ / 2) :=
    (hcont_nf.mono (Set.Icc_subset_Icc_left hle_l)).intervalIntegrable_of_Icc hle_r
  have hint_nf'_l : IntervalIntegrable (fun t ↦ ‖f' t‖) volume (x - δ / 2) x :=
    (hcont_nf'.mono (Set.Icc_subset_Icc_right hle_r)).intervalIntegrable_of_Icc hle_l
  have hint_nf'_r : IntervalIntegrable (fun t ↦ ‖f' t‖) volume x (x + δ / 2) :=
    (hcont_nf'.mono (Set.Icc_subset_Icc_left hle_l)).intervalIntegrable_of_Icc hle_r
  -- Pointwise bound on `[x, x + δ / 2]`
  have hright_pt : ∀ t ∈ Set.Icc x (x + δ / 2),
      ‖f x‖ ≤ ‖f t‖ + ∫ u in x..(x + δ / 2), ‖f' u‖ := by
    intro t ht
    have hsub : Set.uIcc x t ⊆ Set.Icc (x - δ / 2) (x + δ / 2) := by
      rw [Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Icc hle_l ht.2
    have hftc : ∫ u in x..t, f' u = f t - f x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hderiv u (hsub hu))
        ((hcont'.mono (Set.Icc_subset_Icc hle_l ht.2)).intervalIntegrable_of_Icc ht.1)
    have hfx : f x = f t - ∫ u in x..t, f' u := by
      rw [hftc]; abel
    have h1 : ‖f x‖ ≤ ‖f t‖ + ‖∫ u in x..t, f' u‖ := by
      rw [hfx]
      exact norm_sub_le _ _
    have h2 : ‖∫ u in x..t, f' u‖ ≤ ∫ u in x..t, ‖f' u‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.1
    have h3 : ∫ u in x..t, ‖f' u‖ ≤ ∫ u in x..(x + δ / 2), ‖f' u‖ := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_nf'.mono (Set.Icc_subset_Icc hle_l ht.2)).intervalIntegrable_of_Icc (μ := volume)
          ht.1)
        ((hcont_nf'.mono (Set.Icc_subset_Icc (hle_l.trans ht.1) le_rfl)).intervalIntegrable_of_Icc
          (μ := volume) ht.2)
      have hnn : 0 ≤ ∫ u in t..(x + δ / 2), ‖f' u‖ :=
        intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ norm_nonneg _
      linarith
    linarith
  -- Pointwise bound on `[x - δ / 2, x]`
  have hleft_pt : ∀ t ∈ Set.Icc (x - δ / 2) x,
      ‖f x‖ ≤ ‖f t‖ + ∫ u in (x - δ / 2)..x, ‖f' u‖ := by
    intro t ht
    have hsub : Set.uIcc t x ⊆ Set.Icc (x - δ / 2) (x + δ / 2) := by
      rw [Set.uIcc_of_le ht.2]
      exact Set.Icc_subset_Icc ht.1 hle_r
    have hftc : ∫ u in t..x, f' u = f x - f t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hderiv u (hsub hu))
        ((hcont'.mono (Set.Icc_subset_Icc ht.1 hle_r)).intervalIntegrable_of_Icc ht.2)
    have hfx : f x = f t + ∫ u in t..x, f' u := by
      rw [hftc]; abel
    have h1 : ‖f x‖ ≤ ‖f t‖ + ‖∫ u in t..x, f' u‖ := by
      rw [hfx]
      exact norm_add_le _ _
    have h2 : ‖∫ u in t..x, f' u‖ ≤ ∫ u in t..x, ‖f' u‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.2
    have h3 : ∫ u in t..x, ‖f' u‖ ≤ ∫ u in (x - δ / 2)..x, ‖f' u‖ := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_nf'.mono (Set.Icc_subset_Icc le_rfl (ht.2.trans hle_r))).intervalIntegrable_of_Icc
          (μ := volume) ht.1)
        ((hcont_nf'.mono (Set.Icc_subset_Icc ht.1 hle_r)).intervalIntegrable_of_Icc (μ := volume)
          ht.2)
      have hnn : 0 ≤ ∫ u in (x - δ / 2)..t, ‖f' u‖ :=
        intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
      linarith
    linarith
  -- Integrate the right half
  have hright_int :
      (δ / 2) * ‖f x‖ ≤
        (∫ t in x..(x + δ / 2), ‖f t‖) + (δ / 2) * (∫ u in x..(x + δ / 2), ‖f' u‖) := by
    have h := intervalIntegral.integral_mono_on hle_r
      intervalIntegrable_const (hint_nf_r.add intervalIntegrable_const) hright_pt
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add hint_nf_r
      intervalIntegrable_const, intervalIntegral.integral_const] at h
    simp only [smul_eq_mul, add_sub_cancel_left] at h
    exact h
  -- Integrate the left half
  have hleft_int :
      (δ / 2) * ‖f x‖ ≤
        (∫ t in (x - δ / 2)..x, ‖f t‖) + (δ / 2) * (∫ u in (x - δ / 2)..x, ‖f' u‖) := by
    have h := intervalIntegral.integral_mono_on hle_l
      intervalIntegrable_const (hint_nf_l.add intervalIntegrable_const) hleft_pt
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add hint_nf_l
      intervalIntegrable_const, intervalIntegral.integral_const] at h
    simp only [smul_eq_mul, sub_sub_cancel] at h
    exact h
  -- Combine both halves and divide by `δ > 0`
  have hsum_nf :
      (∫ t in (x - δ / 2)..x, ‖f t‖) + (∫ t in x..(x + δ / 2), ‖f t‖) =
        ∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖ :=
    intervalIntegral.integral_add_adjacent_intervals hint_nf_l hint_nf_r
  have hsum_nf' :
      (∫ t in (x - δ / 2)..x, ‖f' t‖) + (∫ t in x..(x + δ / 2), ‖f' t‖) =
        ∫ t in (x - δ / 2)..(x + δ / 2), ‖f' t‖ :=
    intervalIntegral.integral_add_adjacent_intervals hint_nf'_l hint_nf'_r
  have hcomb :
      δ * ‖f x‖ ≤
        (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖) +
          (δ / 2) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖f' t‖) := by
    have hadd := add_le_add hleft_int hright_int
    have hlhs : δ / 2 * ‖f x‖ + δ / 2 * ‖f x‖ = δ * ‖f x‖ := by ring
    have hrhs :
        ((∫ t in (x - δ / 2)..x, ‖f t‖) + δ / 2 * ∫ u in (x - δ / 2)..x, ‖f' u‖) +
          ((∫ t in x..(x + δ / 2), ‖f t‖) + δ / 2 * ∫ u in x..(x + δ / 2), ‖f' u‖) =
        ((∫ t in (x - δ / 2)..x, ‖f t‖) + ∫ t in x..(x + δ / 2), ‖f t‖) +
          (δ / 2) * ((∫ u in (x - δ / 2)..x, ‖f' u‖) + ∫ u in x..(x + δ / 2), ‖f' u‖) := by ring
    rw [hlhs, hrhs, hsum_nf, hsum_nf'] at hadd
    exact hadd
  have hinv_pos : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hmul := mul_le_mul_of_nonneg_left hcomb hinv_pos.le
  have hδ_ne : δ ≠ 0 := hδ.ne'
  calc ‖f x‖ = δ⁻¹ * (δ * ‖f x‖) := by rw [← mul_assoc, inv_mul_cancel₀ hδ_ne, one_mul]
    _ ≤ δ⁻¹ * ((∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖) +
          (δ / 2) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖f' t‖)) := hmul
    _ = δ⁻¹ * (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖) +
          (1 / 2) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖f' t‖) := by
        rw [mul_add, ← mul_assoc, ← mul_div_assoc, inv_mul_cancel₀ hδ_ne]

/-- **Gallagher's `L²` Sobolev lemma**: for a `C¹` complex-valued function `f` on
`[x - δ/2, x + δ/2]`,
`‖f x‖² ≤ δ⁻¹ ∫_{x-δ/2}^{x+δ/2} ‖f t‖² dt + ∫_{x-δ/2}^{x+δ/2} ‖f t‖ ‖f' t‖ dt`. -/
theorem gallagher_sobolev_sq {f f' : ℝ → ℂ} {x δ : ℝ} (hδ : 0 < δ)
    (hderiv : ∀ t ∈ Set.Icc (x - δ / 2) (x + δ / 2), HasDerivAt f (f' t) t)
    (hcont' : ContinuousOn f' (Set.Icc (x - δ / 2) (x + δ / 2))) :
    ‖f x‖ ^ 2 ≤ δ⁻¹ * (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖ ^ 2) +
      ∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖ * ‖f' t‖ := by
  let g : ℝ → ℂ := fun t ↦ ((‖f t‖ ^ 2 : ℝ) : ℂ)
  let g' : ℝ → ℂ := fun t ↦ ((2 * ((f t).re * (f' t).re + (f t).im * (f' t).im) : ℝ) : ℂ)
  have hderiv_g : ∀ t ∈ Set.Icc (x - δ / 2) (x + δ / 2), HasDerivAt g (g' t) t := by
    intro t ht
    have hft := hderiv t ht
    have hre : HasDerivAt (fun s ↦ (f s).re) (f' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hft
    have him : HasDerivAt (fun s ↦ (f s).im) (f' t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hft
    have hsq_re : HasDerivAt (fun s ↦ (f s).re ^ 2) (2 * (f t).re * (f' t).re) t := by
      have hmul := hre.mul hre
      have hfun : ((fun s ↦ (f s).re) * fun s ↦ (f s).re) = fun s ↦ (f s).re ^ 2 := by
        ext s; simp only [Pi.mul_apply, sq]
      rw [hfun] at hmul
      convert hmul using 1
      ring
    have hsq_im : HasDerivAt (fun s ↦ (f s).im ^ 2) (2 * (f t).im * (f' t).im) t := by
      have hmul := him.mul him
      have hfun : ((fun s ↦ (f s).im) * fun s ↦ (f s).im) = fun s ↦ (f s).im ^ 2 := by
        ext s; simp only [Pi.mul_apply, sq]
      rw [hfun] at hmul
      convert hmul using 1
      ring
    have hreal : HasDerivAt (fun s ↦ ‖f s‖ ^ 2)
        (2 * ((f t).re * (f' t).re + (f t).im * (f' t).im)) t := by
      have hfun : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (f s).re ^ 2 + (f s).im ^ 2 := by
        ext s
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      rw [hfun]
      convert hsq_re.add hsq_im using 1
      ring
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hreal
  have hcont_f : ContinuousOn f (Set.Icc (x - δ / 2) (x + δ / 2)) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hcont_g' : ContinuousOn g' (Set.Icc (x - δ / 2) (x + δ / 2)) := by
    have hre_f : ContinuousOn (fun t ↦ (f t).re) (Set.Icc (x - δ / 2) (x + δ / 2)) :=
      Complex.continuous_re.comp_continuousOn hcont_f
    have him_f : ContinuousOn (fun t ↦ (f t).im) (Set.Icc (x - δ / 2) (x + δ / 2)) :=
      Complex.continuous_im.comp_continuousOn hcont_f
    have hre_f' : ContinuousOn (fun t ↦ (f' t).re) (Set.Icc (x - δ / 2) (x + δ / 2)) :=
      Complex.continuous_re.comp_continuousOn hcont'
    have him_f' : ContinuousOn (fun t ↦ (f' t).im) (Set.Icc (x - δ / 2) (x + δ / 2)) :=
      Complex.continuous_im.comp_continuousOn hcont'
    exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul ((hre_f.mul hre_f').add (him_f.mul him_f')))
  have hsob := gallagher_sobolev_lemma hδ hderiv_g hcont_g'
  have hnorm_g : ∀ t, ‖g t‖ = ‖f t‖ ^ 2 := fun t ↦ by
    simp only [g, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hnorm_g'_le : ∀ t, ‖g' t‖ ≤ 2 * (‖f t‖ * ‖f' t‖) := fun t ↦ by
    simp only [g', Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hcs : |(f t).re * (f' t).re + (f t).im * (f' t).im| ≤ ‖f t‖ * ‖f' t‖ := by
      have hsq : ((f t).re * (f' t).re + (f t).im * (f' t).im) ^ 2 ≤ (‖f t‖ * ‖f' t‖) ^ 2 := by
        rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        nlinarith [sq_nonneg ((f t).re * (f' t).im - (f t).im * (f' t).re)]
      exact abs_le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    linarith
  have hle_lr : x - δ / 2 ≤ x + δ / 2 := by linarith
  have hint_g' : IntervalIntegrable (fun t ↦ ‖g' t‖) volume (x - δ / 2) (x + δ / 2) :=
    (continuous_norm.comp_continuousOn hcont_g').intervalIntegrable_of_Icc hle_lr
  have hint_prod : IntervalIntegrable (fun t ↦ 2 * (‖f t‖ * ‖f' t‖)) volume
      (x - δ / 2) (x + δ / 2) :=
    (continuousOn_const.mul
      ((continuous_norm.comp_continuousOn hcont_f).mul
        (continuous_norm.comp_continuousOn hcont'))).intervalIntegrable_of_Icc hle_lr
  have hint_mono :
      ∫ t in (x - δ / 2)..(x + δ / 2), ‖g' t‖ ≤
        ∫ t in (x - δ / 2)..(x + δ / 2), 2 * (‖f t‖ * ‖f' t‖) :=
    intervalIntegral.integral_mono_on hle_lr hint_g' hint_prod fun t _ ↦ hnorm_g'_le t
  rw [intervalIntegral.integral_const_mul] at hint_mono
  simp_rw [hnorm_g] at hsob
  linarith

/-! ### Section 3: Analytic Large Sieve Inequality (Gallagher's Proof) -/

/-- The standard additive character `e(x) = exp(2πi x)` of period `1`. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  rw [sub_eq_add_neg, e_add]

lemma e_int_eq_one (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_nat_eq_one (k : ℕ) : e (k : ℝ) = 1 := by
  simpa using e_int_eq_one (k : ℤ)

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [e_add, e_int_eq_one, mul_one]

lemma e_mul_nat (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma e_eq_one_iff (x : ℝ) : e x = 1 ↔ ∃ k : ℤ, x = k := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcx : (x : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ h2piI
      calc (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) := by ring
    exact_mod_cast hcx
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

lemma continuous_e_mul (c : ℝ) : Continuous (fun α : ℝ ↦ e (c * α)) := by
  unfold e
  refine Complex.continuous_exp.comp ?_
  have h : (fun α : ℝ ↦ 2 * Real.pi * Complex.I * ((c * α : ℝ) : ℂ)) =
      fun α : ℝ ↦ (2 * Real.pi * Complex.I * (c : ℂ)) * (α : ℂ) := by
    ext α; push_cast; ring
  rw [h]
  exact continuous_const.mul Complex.continuous_ofReal

lemma hasDerivAt_e_mul (c α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ e (c * t)) (2 * Real.pi * Complex.I * (c : ℂ) * e (c * α)) α := by
  unfold e
  have hfun : (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((c * t : ℝ) : ℂ))) =
      fun t : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * (c : ℂ)) * (t : ℂ)) := by
    ext t; congr 1; push_cast; ring
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 α := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi * Complex.I * (c : ℂ)) * (t : ℂ))
      (2 * Real.pi * Complex.I * (c : ℂ)) α := by
    simpa using h1.const_mul (2 * Real.pi * Complex.I * (c : ℂ))
  have h3 := h2.cexp
  convert h3 using 1
  push_cast; ring

/-- **Exact orthogonality of additive characters on `[0, 1]`**:
`∫₀¹ e(k α) dα = 1` if `k = 0`, and `0` for every nonzero integer `k`. -/
theorem integral_e_int (k : ℤ) :
    ∫ α in (0 : ℝ)..1, e ((k : ℝ) * α) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp [e_zero]
  · set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ) with hc_def
    have hc_ne : c ≠ 0 := by
      simp only [hc_def, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hk, or_self, not_false_eq_true]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ e ((k : ℝ) * s) / c) (e ((k : ℝ) * t)) t := by
      intro t _
      have h := (hasDerivAt_e_mul (k : ℝ) t).div_const c
      have hsimp : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) * e ((k : ℝ) * t) / c =
          e ((k : ℝ) * t) := by
        have hcast : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = c := by rw [hc_def]; push_cast; ring
        rw [hcast, mul_comm, mul_div_cancel_right₀ _ hc_ne]
      rwa [hsimp] at h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_e_mul (k : ℝ)).intervalIntegrable 0 1)]
    simp [e_int_eq_one, e_zero]

/-- **General Parseval identity** for trigonometric polynomials with integer frequencies. -/
theorem expSum_parseval (S : Finset ℕ) (w : ℕ → ℂ) :
    ∫ α in (0 : ℝ)..1, ‖∑ n ∈ S, w n * e ((n : ℝ) * α)‖ ^ 2 = ∑ n ∈ S, ‖w n‖ ^ 2 := by
  have hint : ∀ α : ℝ,
      ‖∑ n ∈ S, w n * e ((n : ℝ) * α)‖ ^ 2 =
        ∑ m ∈ S, ∑ n ∈ S, ((w m * starRingEnd ℂ (w n)) *
          e (((((m : ℤ) - (n : ℤ)) : ℤ) : ℝ) * α)).re := by
    intro α
    rw [← Complex.normSq_eq_norm_sq]
    have hre : Complex.normSq (∑ n ∈ S, w n * e ((n : ℝ) * α)) =
        ((∑ n ∈ S, w n * e ((n : ℝ) * α)) *
          starRingEnd ℂ (∑ n ∈ S, w n * e ((n : ℝ) * α))).re := by
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    rw [hre, map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    rw [map_mul, ← e_neg]
    have he : e ((m : ℝ) * α) * e (-((n : ℝ) * α)) =
        e (((((m : ℤ) - (n : ℤ)) : ℤ) : ℝ) * α) := by
      rw [← e_add]; congr 1; push_cast; ring
    calc w m * e ((m : ℝ) * α) * (starRingEnd ℂ (w n) * e (-((n : ℝ) * α)))
        = (w m * starRingEnd ℂ (w n)) * (e ((m : ℝ) * α) * e (-((n : ℝ) * α))) := by ring
      _ = (w m * starRingEnd ℂ (w n)) * e (((((m : ℤ) - (n : ℤ)) : ℤ) : ℝ) * α) := by rw [he]
  simp_rw [hint]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ n ∈ S,
          (∫ α in (0 : ℝ)..1, ((w m * starRingEnd ℂ (w n)) *
              e (((((m : ℤ) - (n : ℤ)) : ℤ) : ℝ) * α)).re) =
            if m = n then ‖w m‖ ^ 2 else 0 := by
        intro n _
        have hcont : IntervalIntegrable
            (fun α : ℝ ↦ (w m * starRingEnd ℂ (w n)) *
              e (((((m : ℤ) - (n : ℤ)) : ℤ) : ℝ) * α)) volume 0 1 :=
          (continuous_const.mul (continuous_e_mul _)).intervalIntegrable 0 1
        have hre_int :
            (∫ α in (0 : ℝ)..1, ((w m * starRingEnd ℂ (w n)) *
                e (((((m : ℤ) - (n : ℤ)) : ℤ) : ℝ) * α)).re) =
              (∫ α in (0 : ℝ)..1, (w m * starRingEnd ℂ (w n)) *
                e (((((m : ℤ) - (n : ℤ)) : ℤ) : ℝ) * α)).re := by
          simpa using (Complex.reCLM.intervalIntegral_comp_comm hcont)
        rw [hre_int, intervalIntegral.integral_const_mul, integral_e_int]
        by_cases hmn : m = n
        · subst hmn
          simp only [sub_self, ↓reduceIte, mul_one]
          rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        · have hne : ((m : ℤ) - (n : ℤ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
          simp only [hne, hmn, ↓reduceIte, mul_zero, Complex.zero_re]
      rw [Finset.sum_congr rfl hinner]
      simp [hm]
    · intro n _
      exact (Complex.continuous_re.comp
        (continuous_const.mul (continuous_e_mul _))).intervalIntegrable 0 1
  · intro m _
    exact (continuous_finsetSum S fun n _ ↦
      Complex.continuous_re.comp (continuous_const.mul (continuous_e_mul _))).intervalIntegrable 0 1

/-- **Shifted Parseval identity**: shifting all integer frequencies by a common real offset `c₀`
preserves the `L²` norm on `[0, 1]`. -/
theorem shifted_expSum_parseval (S : Finset ℕ) (w : ℕ → ℂ) (c₀ : ℝ) :
    ∫ α in (0 : ℝ)..1, ‖∑ n ∈ S, w n * e (((n : ℝ) - c₀) * α)‖ ^ 2 = ∑ n ∈ S, ‖w n‖ ^ 2 := by
  have heq : ∀ α : ℝ,
      ‖∑ n ∈ S, w n * e (((n : ℝ) - c₀) * α)‖ ^ 2 =
        ‖∑ n ∈ S, w n * e ((n : ℝ) * α)‖ ^ 2 := by
    intro α
    have hfac : ∑ n ∈ S, w n * e (((n : ℝ) - c₀) * α) =
        e (-c₀ * α) * ∑ n ∈ S, w n * e ((n : ℝ) * α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have he : e (((n : ℝ) - c₀) * α) = e (-c₀ * α) * e ((n : ℝ) * α) := by
        rw [← e_add]; congr 1; ring
      rw [he]; ring
    rw [hfac, norm_mul, norm_e, one_mul]
  simp_rw [heq]
  exact expSum_parseval S w

/-- Distance `‖α‖ = |α - round α|` from `α : ℝ` to the nearest integer. -/
noncomputable def distInt (α : ℝ) : ℝ := |α - (round α : ℝ)|

lemma distInt_nonneg (α : ℝ) : 0 ≤ distInt α := abs_nonneg _

lemma distInt_le_half (α : ℝ) : distInt α ≤ 1 / 2 := abs_sub_round α

lemma distInt_le_abs_sub_int (α : ℝ) (k : ℤ) : distInt α ≤ |α - (k : ℝ)| := by
  by_cases hk : k = round α
  · subst hk; exact le_rfl
  · have hge1 : (1 : ℝ) ≤ |(round α : ℝ) - (k : ℝ)| := by
      have hne : round α - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
      have h1 : (1 : ℤ) ≤ |round α - k| := Int.one_le_abs hne
      have h2 : (1 : ℝ) ≤ ((|round α - k| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs, Int.cast_sub] using h2
    have htri : |(round α : ℝ) - (k : ℝ)| ≤ |α - (round α : ℝ)| + |α - (k : ℝ)| := by
      have : (round α : ℝ) - (k : ℝ) = (α - (k : ℝ)) - (α - (round α : ℝ)) := by ring
      rw [this]
      calc |(α - (k : ℝ)) - (α - (round α : ℝ))|
          ≤ |α - (k : ℝ)| + |α - (round α : ℝ)| := abs_sub _ _
        _ = |α - (round α : ℝ)| + |α - (k : ℝ)| := add_comm _ _
    have hhalf : |α - (round α : ℝ)| ≤ 1 / 2 := abs_sub_round α
    unfold distInt
    linarith

lemma distInt_add_int (α : ℝ) (k : ℤ) : distInt (α + k) = distInt α := by
  apply le_antisymm
  · calc distInt (α + k) ≤ |(α + k) - ((round α + k : ℤ) : ℝ)| :=
          distInt_le_abs_sub_int (α + k) (round α + k)
      _ = |α - (round α : ℝ)| := by congr 1; push_cast; ring
  · calc distInt α ≤ |α - ((round (α + k) - k : ℤ) : ℝ)| :=
          distInt_le_abs_sub_int α (round (α + k) - k)
      _ = |(α + k) - (round (α + k) : ℝ)| := by congr 1; push_cast; ring

lemma distInt_sub_int (α : ℝ) (k : ℤ) : distInt (α - k) = distInt α := by
  have h : α - (k : ℝ) = α + ((-k : ℤ) : ℝ) := by push_cast; ring
  rw [h, distInt_add_int]

/-- Exponential sum / trigonometric polynomial on `(M, M + N]`:
`S(α) = ∑_{n = M + 1}^{M + N} a(n) e(n α)`. -/
noncomputable def trigPoly (M N : ℕ) (a : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N), a n * e ((n : ℝ) * α)

/-- A finite family of real frequencies `α : Fin R → ℝ` is `δ`-well-spaced modulo `1` if
`distInt (α r - α s) ≥ δ` for all distinct `r ≠ s`. -/
def IsWellSpaced {R : ℕ} (δ : ℝ) (α : Fin R → ℝ) : Prop :=
  ∀ r s : Fin R, r ≠ s → δ ≤ distInt (α r - α s)

/-- **Disjointness modulo `1` of intervals around well-spaced points**: if `α` is
`δ`-well-spaced modulo `1`, then for `r ≠ s` and every integer shift `k : ℤ`, the open intervals
`(α r - δ/2, α r + δ/2)` and `(α s - δ/2 + k, α s + δ/2 + k)` are disjoint. -/
theorem wellSpaced_intervals_disjoint_mod_one {R : ℕ} {δ : ℝ} {α : Fin R → ℝ}
    (hα : IsWellSpaced δ α) {r s : Fin R} (hrs : r ≠ s) (k : ℤ) :
    Disjoint (Set.Ioo (α r - δ / 2) (α r + δ / 2))
      (Set.Ioo (α s - δ / 2 + (k : ℝ)) (α s + δ / 2 + (k : ℝ))) := by
  rw [Set.disjoint_left]
  intro t htr hts
  have hdist : δ ≤ distInt (α r - α s) := hα r s hrs
  have hle : distInt (α r - α s) ≤ |(α r - α s) - (k : ℝ)| :=
    distInt_le_abs_sub_int (α r - α s) k
  have hlt : |(α r - α s) - (k : ℝ)| < δ := by
    rw [abs_lt]
    constructor <;> linarith [htr.1, htr.2, hts.1, hts.2]
  linarith

private lemma periodic_add_int {h : ℝ → ℝ} (hh : ∀ t, h (t + 1) = h t) (k : ℤ) (t : ℝ) :
    h (t + (k : ℝ)) = h t := by
  have hper : Function.Periodic h 1 := hh
  simpa using hper.int_mul k t

/-- **Periodic integral bound over well-spaced intervals**: for `0 < δ ≤ 1/2`, `δ`-well-spaced
points `α : Fin R → ℝ`, and any nonnegative continuous `1`-periodic function `h : ℝ → ℝ`,
`∑ r, ∫_{α r - δ/2}^{α r + δ/2} h(t) dt ≤ ∫₀¹ h(t) dt`. -/
theorem sum_integral_wellSpaced_le {R : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (α : Fin R → ℝ) (hα : IsWellSpaced δ α)
    (h : ℝ → ℝ) (hh_cont : Continuous h) (hh_nonneg : ∀ t, 0 ≤ h t)
    (hh_per : ∀ t, h (t + 1) = h t) :
    ∑ r : Fin R, ∫ t in (α r - δ / 2)..(α r + δ / 2), h t ≤ ∫ t in (0 : ℝ)..1, h t := by
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ hh_nonneg t
  -- Replace each `α r` by its fractional part `β r = Int.fract (α r) ∈ [0, 1)`.
  let β : Fin R → ℝ := fun r ↦ Int.fract (α r)
  have hβ_int : ∀ r : Fin R,
      ∫ t in (α r - δ / 2)..(α r + δ / 2), h t =
        ∫ t in (β r - δ / 2)..(β r + δ / 2), h t := by
    intro r
    have hshift : ∀ t, h (t + (⌊α r⌋ : ℝ)) = h t := periodic_add_int hh_per ⌊α r⌋
    have ha : α r - δ / 2 = (β r - δ / 2) + (⌊α r⌋ : ℝ) := by
      simp only [β, Int.fract]; ring
    have hb : α r + δ / 2 = (β r + δ / 2) + (⌊α r⌋ : ℝ) := by
      simp only [β, Int.fract]; ring
    rw [ha, hb, ← intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_congr fun t _ ↦ hshift t
  have hβ_ws : IsWellSpaced δ β := by
    intro r s hrs
    have heq : β r - β s = (α r - α s) - ((⌊α r⌋ - ⌊α s⌋ : ℤ) : ℝ) := by
      simp only [β, Int.fract]; push_cast; ring
    rw [heq, distInt_sub_int]
    exact hα r s hrs
  -- Sort `β` into strictly increasing order `γ : Fin R → ℝ`.
  let σ : Equiv.Perm (Fin R) := Tuple.sort β
  let γ : Fin R → ℝ := β ∘ σ
  have hγ_mono : Monotone γ := Tuple.monotone_sort β
  have hγ_ws : IsWellSpaced δ γ := by
    intro i j hij
    exact hβ_ws (σ i) (σ j) (fun heq ↦ hij (σ.injective heq))
  have hγ_lt : ∀ {i j : Fin R}, i < j → γ i < γ j := by
    intro i j hij
    have hle := hγ_mono hij.le
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hd := hγ_ws i j hij.ne
    rw [heq, sub_self] at hd
    have h0 : distInt 0 = 0 := by simp [distInt]
    linarith
  have hγ_mem : ∀ i : Fin R, 0 ≤ γ i ∧ γ i < 1 := fun i ↦
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  -- Consecutive gaps are `≥ δ`, and wrap-around gap is `≥ δ`.
  have hgap : ∀ {i j : Fin R}, i < j → δ ≤ γ j - γ i ∧ γ j - γ i ≤ 1 - δ := by
    intro i j hij
    have hd := hγ_ws j i hij.ne'
    have hpos : 0 < γ j - γ i := sub_pos.mpr (hγ_lt hij)
    have hlt1 : γ j - γ i < 1 := by linarith [(hγ_mem i).1, (hγ_mem j).2]
    have h0 : distInt (γ j - γ i) ≤ |γ j - γ i - (0 : ℤ)| :=
      distInt_le_abs_sub_int (γ j - γ i) 0
    have h1 : distInt (γ j - γ i) ≤ |γ j - γ i - (1 : ℤ)| :=
      distInt_le_abs_sub_int (γ j - γ i) 1
    simp only [Int.cast_zero, sub_zero, Int.cast_one] at h0 h1
    rw [abs_of_pos hpos] at h0
    rw [abs_of_neg (by linarith : γ j - γ i - 1 < 0)] at h1
    constructor <;> linarith
  -- Sum over `r` equals sum over sorted index `i : Fin R`.
  have hsum_eq :
      ∑ r : Fin R, ∫ t in (α r - δ / 2)..(α r + δ / 2), h t =
        ∑ i : Fin R, ∫ t in (γ i - δ / 2)..(γ i + δ / 2), h t := by
    simp_rw [hβ_int]
    exact (Equiv.sum_comp σ (fun r ↦ ∫ t in (β r - δ / 2)..(β r + δ / 2), h t)).symm
  rw [hsum_eq]
  -- Inductive bound: for every `k < R`, the first `k + 1` intervals fit inside
  -- `[γ 0 - δ / 2, γ k + δ / 2]`.
  let i0 : Fin R := ⟨0, hRpos⟩
  let a0 : ℝ := γ i0 - δ / 2
  have hind : ∀ (k : ℕ) (hk : k < R),
      ∑ i ∈ (Finset.univ : Finset (Fin R)).filter (fun i ↦ i.val ≤ k),
        ∫ t in (γ i - δ / 2)..(γ i + δ / 2), h t ≤
      ∫ t in a0..(γ ⟨k, hk⟩ + δ / 2), h t := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hfilt : (Finset.univ : Finset (Fin R)).filter (fun i ↦ i.val ≤ 0) = {i0} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Nat.le_zero, Fin.ext_iff, i0]
      rw [hfilt, Finset.sum_singleton]
    | succ k ih =>
      intro hk
      have hk' : k < R := Nat.lt_of_succ_lt hk
      let ik : Fin R := ⟨k, hk'⟩
      let ik1 : Fin R := ⟨k + 1, hk⟩
      have hsplit_set :
          (Finset.univ : Finset (Fin R)).filter (fun i ↦ i.val ≤ k + 1) =
            insert ik1 ((Finset.univ : Finset (Fin R)).filter (fun i ↦ i.val ≤ k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, ik1]
        omega
      have hnotmem : ik1 ∉ (Finset.univ : Finset (Fin R)).filter (fun i ↦ i.val ≤ k) := by
        simp [ik1]
      rw [hsplit_set, Finset.sum_insert hnotmem]
      have hstep := ih hk'
      have hgap_k : γ ik + δ / 2 ≤ γ ik1 - δ / 2 := by
        have hg := (hgap (show ik < ik1 from Nat.lt_succ_self k)).1
        linarith
      have hnonneg_gap : 0 ≤ ∫ t in (γ ik + δ / 2)..(γ ik1 - δ / 2), h t :=
        intervalIntegral.integral_nonneg hgap_k fun t _ ↦ hh_nonneg t
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.intervalIntegrable (μ := volume) a0 (γ ik + δ / 2))
        (hh_cont.intervalIntegrable (μ := volume) (γ ik + δ / 2) (γ ik1 - δ / 2))
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.intervalIntegrable (μ := volume) a0 (γ ik1 - δ / 2))
        (hh_cont.intervalIntegrable (μ := volume) (γ ik1 - δ / 2) (γ ik1 + δ / 2))
      linarith
  -- Apply at `k = R - 1`
  have hlast_lt : R - 1 < R := Nat.sub_lt hRpos Nat.one_pos
  have hall : (Finset.univ : Finset (Fin R)).filter (fun i ↦ i.val ≤ R - 1) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  let ilast : Fin R := ⟨R - 1, hlast_lt⟩
  have hbound : ∑ i : Fin R, ∫ t in (γ i - δ / 2)..(γ i + δ / 2), h t ≤
      ∫ t in a0..(γ ilast + δ / 2), h t := by
    simpa [hall, ilast] using hind (R - 1) hlast_lt
  -- Show `γ (R - 1) + δ / 2 ≤ a0 + 1`
  have hwrap : γ ilast + δ / 2 ≤ a0 + 1 := by
    by_cases hR1 : R = 1
    · have heq : ilast = i0 := by
        ext; simp [ilast, i0, hR1]
      rw [heq]
      simp only [a0]
      linarith
    · have hlt : i0 < ilast := by
        change 0 < R - 1
        omega
      have hg := (hgap hlt).2
      simp only [a0]
      linarith
  have hnonneg_tail : 0 ≤ ∫ t in (γ ilast + δ / 2)..(a0 + 1), h t :=
    intervalIntegral.integral_nonneg hwrap fun t _ ↦ hh_nonneg t
  have hadj_end := intervalIntegral.integral_add_adjacent_intervals
    (hh_cont.intervalIntegrable (μ := volume) a0 (γ ilast + δ / 2))
    (hh_cont.intervalIntegrable (μ := volume) (γ ilast + δ / 2) (a0 + 1))
  have hper_eq : ∫ t in a0..(a0 + 1), h t = ∫ t in (0 : ℝ)..1, h t := by
    have hper : Function.Periodic h 1 := hh_per
    simpa using hper.intervalIntegral_add_eq a0 0
  linarith

/-- **Analytic Large Sieve Inequality (Gallagher 1967 / Linnik 1941)**:
for `0 < δ ≤ 1/2`, any `δ`-well-spaced family `α : Fin R → ℝ`, and any complex coefficients
`a : ℕ → ℂ`,
`∑ r, ‖trigPoly M N a (α r)‖² ≤ (δ⁻¹ + π N) ∑_{n = M + 1}^{M + N} ‖a n‖²`. -/
theorem analytic_large_sieve {R : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (α : Fin R → ℝ) (hα : IsWellSpaced δ α) (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r : Fin R, ‖trigPoly M N a (α r)‖ ^ 2 ≤
      (δ⁻¹ + Real.pi * (N : ℝ)) * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2 := by
  set I : Finset ℕ := Finset.Icc (M + 1) (M + N)
  set E : ℝ := ∑ n ∈ I, ‖a n‖ ^ 2
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp [trigPoly, E, I]
  -- Center frequencies around `c₀ = M + (N + 1) / 2`
  let c₀ : ℝ := (M : ℝ) + ((N : ℝ) + 1) / 2
  let S : ℝ → ℂ := fun t ↦ ∑ n ∈ I, a n * e (((n : ℝ) - c₀) * t)
  let S' : ℝ → ℂ := fun t ↦
    ∑ n ∈ I, (2 * Real.pi * Complex.I * (((n : ℝ) - c₀ : ℝ) : ℂ) * a n) *
      e (((n : ℝ) - c₀) * t)
  have hnorm_S : ∀ t : ℝ, ‖S t‖ = ‖trigPoly M N a t‖ := by
    intro t
    have hfac : S t = e (-c₀ * t) * trigPoly M N a t := by
      simp only [S, trigPoly, I, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have he : e (((n : ℝ) - c₀) * t) = e (-c₀ * t) * e ((n : ℝ) * t) := by
        rw [← e_add]; congr 1; ring
      rw [he]; ring
    rw [hfac, norm_mul, norm_e, one_mul]
  have hderiv_S : ∀ t : ℝ, HasDerivAt S (S' t) t := by
    intro t
    have hterm : ∀ n ∈ I,
        HasDerivAt (fun u ↦ a n * e (((n : ℝ) - c₀) * u))
          ((2 * Real.pi * Complex.I * (((n : ℝ) - c₀ : ℝ) : ℂ) * a n) *
            e (((n : ℝ) - c₀) * t)) t := by
      intro n _
      have h1 := (hasDerivAt_e_mul ((n : ℝ) - c₀) t).const_mul (a n)
      convert h1 using 1
      ring
    simpa [S, S'] using HasDerivAt.fun_sum hterm
  have hcont_S : Continuous S :=
    continuous_finsetSum I fun n _ ↦ continuous_const.mul (continuous_e_mul _)
  have hcont_S' : Continuous S' :=
    continuous_finsetSum I fun n _ ↦ continuous_const.mul (continuous_e_mul _)
  -- Periodicity of `‖S t‖` and `‖S' t‖`
  have hper_S : ∀ t : ℝ, ‖S (t + 1)‖ = ‖S t‖ := by
    intro t
    have hfac : S (t + 1) = e (-c₀) * S t := by
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have he : e (((n : ℝ) - c₀) * (t + 1)) = e (-c₀) * e (((n : ℝ) - c₀) * t) := by
        rw [← e_add]
        have harg : ((n : ℝ) - c₀) * (t + 1) = (-c₀ + ((n : ℝ) - c₀) * t) + (n : ℝ) := by ring
        rw [harg]
        have := e_add_int (-c₀ + ((n : ℝ) - c₀) * t) (n : ℤ)
        simpa using this
      rw [he]; ring
    rw [hfac, norm_mul, norm_e, one_mul]
  have hper_S' : ∀ t : ℝ, ‖S' (t + 1)‖ = ‖S' t‖ := by
    intro t
    have hfac : S' (t + 1) = e (-c₀) * S' t := by
      simp only [S', Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have he : e (((n : ℝ) - c₀) * (t + 1)) = e (-c₀) * e (((n : ℝ) - c₀) * t) := by
        rw [← e_add]
        have harg : ((n : ℝ) - c₀) * (t + 1) = (-c₀ + ((n : ℝ) - c₀) * t) + (n : ℝ) := by ring
        rw [harg]
        have := e_add_int (-c₀ + ((n : ℝ) - c₀) * t) (n : ℤ)
        simpa using this
      rw [he]; ring
    rw [hfac, norm_mul, norm_e, one_mul]
  -- Apply Gallagher's `L²` Sobolev lemma at each `α r` and sum over `r`
  have hsob_sum :
      ∑ r : Fin R, ‖S (α r)‖ ^ 2 ≤
        δ⁻¹ * (∑ r : Fin R, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2) +
          ∑ r : Fin R, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖S' t‖ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    exact gallagher_sobolev_sq hδ0 (fun t _ ↦ hderiv_S t) hcont_S'.continuousOn
  -- Bound both interval-integral sums by integrals over `[0, 1]`
  have hint_S2 :
      ∑ r : Fin R, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2 :=
    sum_integral_wellSpaced_le hδ0 hδ1 α hα (fun t ↦ ‖S t‖ ^ 2)
      ((continuous_norm.comp hcont_S).pow 2) (fun _ ↦ sq_nonneg _)
      (fun t ↦ by rw [hper_S])
  have hint_SS' :
      ∑ r : Fin R, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖S' t‖ ≤
        ∫ t in (0 : ℝ)..1, ‖S t‖ * ‖S' t‖ :=
    sum_integral_wellSpaced_le hδ0 hδ1 α hα (fun t ↦ ‖S t‖ * ‖S' t‖)
      ((continuous_norm.comp hcont_S).mul (continuous_norm.comp hcont_S'))
      (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun t ↦ by rw [hper_S, hper_S'])
  -- Parseval for `S` and `S'`
  have hparseval_S : ∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2 = E :=
    shifted_expSum_parseval I a c₀
  have hparseval_S' : ∫ t in (0 : ℝ)..1, ‖S' t‖ ^ 2 ≤ (Real.pi * (N : ℝ)) ^ 2 * E := by
    rw [shifted_expSum_parseval I
      (fun n ↦ 2 * Real.pi * Complex.I * (((n : ℝ) - c₀ : ℝ) : ℂ) * a n) c₀]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_mem : M + 1 ≤ n ∧ n ≤ M + N := Finset.mem_Icc.mp hn
    have hdiff_abs : |(n : ℝ) - c₀| ≤ (N : ℝ) / 2 := by
      rw [abs_le]
      have h1 : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_mem.1
      have h2 : (n : ℝ) ≤ (M : ℝ) + (N : ℝ) := by exact_mod_cast hn_mem.2
      simp only [c₀]
      constructor <;> linarith
    have hcoeff :
        ‖2 * Real.pi * Complex.I * (((n : ℝ) - c₀ : ℝ) : ℂ) * a n‖ =
          (2 * Real.pi * |(n : ℝ) - c₀|) * ‖a n‖ := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    rw [hcoeff, mul_pow]
    have hle_c : 2 * Real.pi * |(n : ℝ) - c₀| ≤ Real.pi * (N : ℝ) := by
      have hpi := Real.pi_pos
      nlinarith
    have hle_sq : (2 * Real.pi * |(n : ℝ) - c₀|) ^ 2 ≤ (Real.pi * (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (abs_nonneg _))
        hle_c 2
    exact mul_le_mul_of_nonneg_right hle_sq (sq_nonneg _)
  -- AM-GM bound on `∫₀¹ ‖S t‖ * ‖S' t‖ dt` with `λ = π * N > 0`
  set lam : ℝ := Real.pi * (N : ℝ)
  have hlam_pos : 0 < lam := mul_pos Real.pi_pos (Nat.cast_pos.mpr hNpos)
  have hamgm_pt : ∀ t : ℝ,
      ‖S t‖ * ‖S' t‖ ≤ (lam / 2) * ‖S t‖ ^ 2 + (1 / (2 * lam)) * ‖S' t‖ ^ 2 := by
    intro t
    have hsq : 0 ≤ (lam * ‖S t‖ - ‖S' t‖) ^ 2 := sq_nonneg _
    have hmul : 2 * lam * (‖S t‖ * ‖S' t‖) ≤
        2 * lam * ((lam / 2) * ‖S t‖ ^ 2 + (1 / (2 * lam)) * ‖S' t‖ ^ 2) := by
      have hr : 2 * lam * ((lam / 2) * ‖S t‖ ^ 2 + (1 / (2 * lam)) * ‖S' t‖ ^ 2) =
          lam ^ 2 * ‖S t‖ ^ 2 + ‖S' t‖ ^ 2 := by
        field_simp [hlam_pos.ne']
      rw [hr]
      nlinarith
    nlinarith
  have hint_amgm :
      ∫ t in (0 : ℝ)..1, ‖S t‖ * ‖S' t‖ ≤
        (lam / 2) * (∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2) +
          (1 / (2 * lam)) * (∫ t in (0 : ℝ)..1, ‖S' t‖ ^ 2) := by
    have hint1 : IntervalIntegrable (fun t ↦ ‖S t‖ * ‖S' t‖) volume 0 1 :=
      ((continuous_norm.comp hcont_S).mul (continuous_norm.comp hcont_S')).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun t ↦ (lam / 2) * ‖S t‖ ^ 2) volume 0 1 :=
      (continuous_const.mul ((continuous_norm.comp hcont_S).pow 2)).intervalIntegrable 0 1
    have hint3 : IntervalIntegrable (fun t ↦ (1 / (2 * lam)) * ‖S' t‖ ^ 2) volume 0 1 :=
      (continuous_const.mul ((continuous_norm.comp hcont_S').pow 2)).intervalIntegrable 0 1
    have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      hint1 (hint2.add hint3) fun t _ ↦ hamgm_pt t
    rw [intervalIntegral.integral_add hint2 hint3, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hm
    exact hm
  have hcross_le : ∫ t in (0 : ℝ)..1, ‖S t‖ * ‖S' t‖ ≤ lam * E := by
    have h1 := mul_le_mul_of_nonneg_left hparseval_S'
      (div_nonneg zero_le_one (mul_pos two_pos hlam_pos).le)
    have h2 : (lam / 2) * E + (1 / (2 * lam)) * (lam ^ 2 * E) = lam * E := by
      field_simp [hlam_pos.ne']
      ring
    rw [hparseval_S] at hint_amgm
    linarith
  have hsum_eq : ∑ r : Fin R, ‖trigPoly M N a (α r)‖ ^ 2 = ∑ r : Fin R, ‖S (α r)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun r _ ↦ by rw [hnorm_S]
  rw [hsum_eq]
  have hδinv_pos : 0 ≤ δ⁻¹ := (inv_pos.mpr hδ0).le
  have hterm1 : δ⁻¹ * (∑ r : Fin R, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2) ≤
      δ⁻¹ * E := by
    rw [← hparseval_S]
    exact mul_le_mul_of_nonneg_left hint_S2 hδinv_pos
  calc ∑ r : Fin R, ‖S (α r)‖ ^ 2
      ≤ δ⁻¹ * (∑ r : Fin R, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2) +
          ∑ r : Fin R, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖S' t‖ := hsob_sum
    _ ≤ δ⁻¹ * E + lam * E := by linarith
    _ = (δ⁻¹ + lam) * E := by ring

/-- **Dual Analytic Large Sieve Inequality**: obtained immediately from `analytic_large_sieve` via
`large_sieve_duality`. -/
theorem analytic_large_sieve_dual {R : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (α : Fin R → ℝ) (hα : IsWellSpaced δ α) (M N : ℕ) (b : Fin R → ℂ) :
    ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖∑ r : Fin R, b r * e ((n : ℝ) * α r)‖ ^ 2 ≤
      (δ⁻¹ + Real.pi * (N : ℝ)) * ∑ r : Fin R, ‖b r‖ ^ 2 := by
  let I := Finset.Icc (M + 1) (M + N)
  let c : Fin R → I → ℂ := fun r n ↦ e ((n.val : ℝ) * α r)
  have hΔ : 0 ≤ δ⁻¹ + Real.pi * (N : ℝ) :=
    add_nonneg (inv_nonneg.mpr hδ0.le) (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg N))
  have hprimal :
      ∀ a : I → ℂ, ∑ r : Fin R, ‖∑ n : I, c r n * a n‖ ^ 2 ≤
        (δ⁻¹ + Real.pi * (N : ℝ)) * ∑ n : I, ‖a n‖ ^ 2 := by
    intro a
    let aExt : ℕ → ℂ := fun n ↦ if h : n ∈ I then a ⟨n, h⟩ else 0
    have hlhs : ∀ r : Fin R, ∑ n : I, c r n * a n = trigPoly M N aExt (α r) := by
      intro r
      unfold trigPoly
      rw [← Finset.sum_attach (s := I)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [aExt, c, mul_comm]
    have hrhs : ∑ n : I, ‖a n‖ ^ 2 = ∑ n ∈ I, ‖aExt n‖ ^ 2 := by
      rw [← Finset.sum_attach (s := I)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [aExt]
    simp_rw [hlhs]
    rw [hrhs]
    exact analytic_large_sieve hδ0 hδ1 α hα M N aExt
  have hdual := (large_sieve_duality c hΔ).mp hprimal b
  have hlhs_dual :
      ∑ n ∈ I, ‖∑ r : Fin R, b r * e ((n : ℝ) * α r)‖ ^ 2 =
        ∑ n : I, ‖∑ r : Fin R, c r n * b r‖ ^ 2 := by
    rw [← Finset.sum_attach I (fun n ↦ ‖∑ r : Fin R, b r * e ((n : ℝ) * α r)‖ ^ 2)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [c, mul_comm]
  rw [hlhs_dual]
  exact hdual

/-! ### Section 4: Farey-Fraction Large Sieve -/

/-- The finite set of reduced Farey fraction pairs `(q, a)` with `1 ≤ q ≤ Q`, `0 ≤ a < q`,
and `gcd(a, q) = 1`. -/
def fareyPairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 Q).biUnion fun q ↦
    ((Finset.range q).filter (fun a ↦ Nat.Coprime a q)).map
      ⟨fun a ↦ (q, a), fun _ _ h ↦ (Prod.mk.inj h).2⟩

lemma mem_fareyPairs {Q : ℕ} {p : ℕ × ℕ} :
    p ∈ fareyPairs Q ↔ 1 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1 := by
  simp only [fareyPairs, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, hcop⟩, rfl⟩
    exact ⟨hq1, hqQ, haq, hcop⟩
  · rintro ⟨h1, hQ, ha, hcop⟩
    exact ⟨p.1, ⟨h1, hQ⟩, p.2, ⟨ha, hcop⟩, rfl⟩

/-- **Farey fraction spacing**: distinct reduced fractions `a₁ / q₁` and `a₂ / q₂` with
`1 ≤ q₁, q₂ ≤ Q`, `0 ≤ aᵢ < qᵢ`, and `gcd(aᵢ, qᵢ) = 1` are `1 / Q²`-well-spaced modulo `1`. -/
theorem farey_wellSpaced {Q q₁ a₁ q₂ a₂ : ℕ}
    (hq₁1 : 1 ≤ q₁) (hq₁Q : q₁ ≤ Q) (ha₁ : a₁ < q₁) (hcop₁ : Nat.Coprime a₁ q₁)
    (hq₂1 : 1 ≤ q₂) (hq₂Q : q₂ ≤ Q) (ha₂ : a₂ < q₂) (hcop₂ : Nat.Coprime a₂ q₂)
    (hne : (q₁, a₁) ≠ (q₂, a₂)) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ distInt ((a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂) := by
  set x : ℝ := (a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂
  set k : ℤ := round x
  set m : ℤ := (a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) - k * (q₁ : ℤ) * (q₂ : ℤ)
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁1
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂1
  have hq₁₂_pos : (0 : ℝ) < (q₁ : ℝ) * (q₂ : ℝ) := mul_pos hq₁_pos hq₂_pos
  have hm_ne : m ≠ 0 := by
    intro hm0
    have heq : (a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) = k * (q₁ : ℤ) * (q₂ : ℤ) := by
      linarith
    have hdvd1 : (q₁ : ℤ) ∣ (a₁ : ℤ) * (q₂ : ℤ) :=
      ⟨(a₂ : ℤ) + k * (q₂ : ℤ), by linarith⟩
    have hdvd2 : (q₂ : ℤ) ∣ (a₂ : ℤ) * (q₁ : ℤ) :=
      ⟨(a₁ : ℤ) - k * (q₁ : ℤ), by linarith⟩
    have hq1_dvd_q2 : q₁ ∣ q₂ := by
      have h1 : q₁ ∣ a₁ * q₂ := by exact_mod_cast hdvd1
      exact hcop₁.symm.dvd_of_dvd_mul_left h1
    have hq2_dvd_q1 : q₂ ∣ q₁ := by
      have h2 : q₂ ∣ a₂ * q₁ := by exact_mod_cast hdvd2
      exact hcop₂.symm.dvd_of_dvd_mul_left h2
    have hq_eq : q₁ = q₂ := Nat.dvd_antisymm hq1_dvd_q2 hq2_dvd_q1
    subst hq_eq
    have hsub : (a₁ : ℤ) - (a₂ : ℤ) = k * (q₁ : ℤ) := by
      have hmul : ((a₁ : ℤ) - (a₂ : ℤ)) * (q₁ : ℤ) = (k * (q₁ : ℤ)) * (q₁ : ℤ) := by linarith
      have hq1_ne : (q₁ : ℤ) ≠ 0 := by omega
      exact mul_right_cancel₀ hq1_ne hmul
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
      have habs : |(a₁ : ℤ) - (a₂ : ℤ)| = |k| * (q₁ : ℤ) := by
        rw [hsub, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ q₁)]
      have hlt : |(a₁ : ℤ) - (a₂ : ℤ)| < (q₁ : ℤ) := by
        rw [abs_lt]; omega
      nlinarith
    rw [hk0, zero_mul] at hsub
    have ha_eq : a₁ = a₂ := by omega
    exact hne (Prod.ext rfl ha_eq)
  have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    have h2 : (1 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  have hdist_eq : distInt x = |(m : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    unfold distInt
    have hfrac : x - (k : ℝ) = (m : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      simp only [x, m]
      push_cast
      field_simp [hq₁_pos.ne', hq₂_pos.ne']
    rw [hfrac, abs_div, abs_of_pos hq₁₂_pos]
  rw [hdist_eq]
  have hQ_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have h1 : (q₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₁Q
    have h2 : (q₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₂Q
    nlinarith
  have h1 : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ (1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) :=
    one_div_le_one_div_of_le hq₁₂_pos hQ_le
  have h2 : (1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) ≤ |(m : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) :=
    div_le_div_of_nonneg_right hm_ge1 hq₁₂_pos.le
  exact h1.trans h2

/-- **Farey-Fraction Large Sieve Inequality**: for all `Q, M, N : ℕ` and any complex sequence
`a_seq : ℕ → ℂ`,
`∑_{q=1}^Q ∑_{0 ≤ a < q, (a, q) = 1} ‖trigPoly M N a_seq (a / q)‖² ≤ (Q² + π N) ∑ ‖a_seq n‖²`. -/
theorem large_sieve_farey (Q M N : ℕ) (a_seq : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q,
      ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q),
        ‖trigPoly M N a_seq ((a : ℝ) / (q : ℝ))‖ ^ 2 ≤
      ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) *
        ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a_seq n‖ ^ 2 := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have hIcc : Finset.Icc 1 0 = ∅ := by decide
    rw [hIcc, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  by_cases hQ1 : Q = 1
  · subst hQ1
    have hIcc : Finset.Icc 1 1 = {1} := by decide
    have hfilt : (Finset.range 1).filter (fun a ↦ Nat.Coprime a 1) = {0} := by decide
    rw [hIcc, Finset.sum_singleton, hfilt, Finset.sum_singleton]
    simp only [Nat.cast_zero, Nat.cast_one, zero_div, one_pow]
    have hcs :
        ‖trigPoly M N a_seq 0‖ ^ 2 ≤
          (N : ℝ) * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a_seq n‖ ^ 2 := by
      unfold trigPoly
      have htri : ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a_seq n * e ((n : ℝ) * 0)‖ ≤
          ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a_seq n‖ := by
        calc ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a_seq n * e ((n : ℝ) * 0)‖
            ≤ ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a_seq n * e ((n : ℝ) * 0)‖ :=
              norm_sum_le _ _
          _ = ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a_seq n‖ := by
              refine Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, norm_e, mul_one]
      have h1 : ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a_seq n * e ((n : ℝ) * 0)‖ ^ 2 ≤
          (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a_seq n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a_seq n‖) ^ 2 ≤
          ((Finset.Icc (M + 1) (M + N)).card : ℝ) *
            ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a_seq n‖ ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (M + 1) (M + N))
          (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖a_seq n‖)
      have hcard : ((Finset.Icc (M + 1) (M + N)).card : ℝ) = (N : ℝ) := by
        have hnat : (Finset.Icc (M + 1) (M + N)).card = N := by rw [Nat.card_Icc]; omega
        exact_mod_cast hnat
      rw [hcard] at h2
      exact h1.trans h2
    have hcoeff : (N : ℝ) ≤ 1 + Real.pi * (N : ℝ) := by
      have hpi : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.pi_gt_three.le
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    exact hcs.trans (mul_le_mul_of_nonneg_right hcoeff
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  -- General case `Q ≥ 2`: `δ = 1 / Q² ≤ 1 / 4 ≤ 1 / 2`
  have hQ2 : 2 ≤ Q := by omega
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  set δ : ℝ := (1 : ℝ) / (Q : ℝ) ^ 2
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    have hQsq : (2 : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
      nlinarith
    exact one_div_le_one_div_of_le (by norm_num) hQsq
  -- Rewrite the double sum as a sum over `fareyPairs Q`
  have hsum_farey :
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q),
          ‖trigPoly M N a_seq ((a : ℝ) / (q : ℝ))‖ ^ 2 =
      ∑ p ∈ fareyPairs Q, ‖trigPoly M N a_seq ((p.2 : ℝ) / (p.1 : ℝ))‖ ^ 2 := by
    unfold fareyPairs
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_map]
      rfl
    · intro q₁ _ q₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  rw [hsum_farey]
  -- Index `fareyPairs Q` by `Fin R` via `Finset.equivFin`
  let eqv := (fareyPairs Q).equivFin
  let R := (fareyPairs Q).card
  let α : Fin R → ℝ := fun r ↦ ((eqv.symm r).1.2 : ℝ) / ((eqv.symm r).1.1 : ℝ)
  have hα : IsWellSpaced δ α := by
    intro r s hrs
    have hne : (eqv.symm r).1 ≠ (eqv.symm s).1 := fun h ↦
      hrs (eqv.symm.injective (Subtype.ext h))
    have hr := mem_fareyPairs.mp (eqv.symm r).2
    have hs := mem_fareyPairs.mp (eqv.symm s).2
    exact farey_wellSpaced hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hne
  have hsum_fin :
      ∑ p ∈ fareyPairs Q, ‖trigPoly M N a_seq ((p.2 : ℝ) / (p.1 : ℝ))‖ ^ 2 =
        ∑ r : Fin R, ‖trigPoly M N a_seq (α r)‖ ^ 2 := by
    rw [← Finset.sum_attach (s := fareyPairs Q)]
    exact (Equiv.sum_comp eqv.symm
      (fun p : fareyPairs Q ↦ ‖trigPoly M N a_seq ((p.1.2 : ℝ) / (p.1.1 : ℝ))‖ ^ 2)).symm
  rw [hsum_fin]
  have hmain := analytic_large_sieve hδ0 hδ1 α hα M N a_seq
  have hδinv : δ⁻¹ = (Q : ℝ) ^ 2 := by
    simp [δ]
  rwa [hδinv] at hmain

/-! ### Section 5: Linnik's Arithmetic Large Sieve & Applications -/

/-- Orthogonality of roots of unity over `ℤ / qℤ`: for `q > 0` and any `d : ℤ`,
`∑_{a = 0}^{q - 1} e(d * a / q) = q` if `q ∣ d`, and `0` otherwise. -/
lemma sum_range_e_div (q : ℕ) (hq : 0 < q) (d : ℤ) :
    ∑ a ∈ Finset.range q, e ((d : ℝ) * (a : ℝ) / (q : ℝ)) =
      if (q : ℤ) ∣ d then (q : ℂ) else 0 := by
  let ζ : ℂ := e ((d : ℝ) / (q : ℝ))
  have hpow : ∀ a : ℕ, e ((d : ℝ) * (a : ℝ) / (q : ℝ)) = ζ ^ a := by
    intro a
    rw [show (d : ℝ) * (a : ℝ) / (q : ℝ) = (a : ℝ) * ((d : ℝ) / (q : ℝ)) by ring, e_mul_nat]
  simp_rw [hpow]
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    have hζ : ζ = 1 := by
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have harg : (((q : ℤ) * k : ℤ) : ℝ) / (q : ℝ) = (k : ℝ) := by
        push_cast; field_simp [hq_ne]
      simp only [ζ, harg, e_int_eq_one]
    simp [hζ]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [e_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hd : (d : ℝ) = ((q : ℤ) * k : ℤ) := by
        push_cast
        have := (div_eq_iff hq_ne).mp hk
        linarith
      exact hdvd ⟨k, by exact_mod_cast hd⟩
    have hζq : ζ ^ q = 1 := by
      rw [← e_mul_nat]
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have harg : (q : ℝ) * ((d : ℝ) / (q : ℝ)) = (d : ℝ) := by field_simp [hq_ne]
      rw [harg, e_int_eq_one]
    have hgeom := geom_sum_mul ζ q
    rw [hζq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- **Weighted finite Fourier Parseval identity on `ℤ / qℤ`**: for any finite set `A : Finset ℕ`,
complex weights `w : ℕ → ℂ`, and modulus `q > 0`,
`∑_{a = 0}^{q - 1} ‖∑_{n ∈ A} w(n) e(n a / q)‖² = q ∑_{r = 0}^{q - 1} ‖∑_{n ∈ A, n ≡ r (q)} w(n)‖²`. -/
theorem weighted_mod_fourier_parseval (A : Finset ℕ) (w : ℕ → ℂ) (q : ℕ) (hq : 0 < q) :
    ∑ a ∈ Finset.range q, ‖∑ n ∈ A, w n * e ((n : ℝ) * (a : ℝ) / (q : ℝ))‖ ^ 2 =
      (q : ℝ) * ∑ r ∈ Finset.range q,
        ‖∑ n ∈ A.filter (fun n ↦ n % q = r), w n‖ ^ 2 := by
  have hexpand_lhs :
      ∑ a ∈ Finset.range q, ‖∑ n ∈ A, w n * e ((n : ℝ) * (a : ℝ) / (q : ℝ))‖ ^ 2 =
        (∑ n ∈ A, ∑ m ∈ A, (w n * starRingEnd ℂ (w m)) *
          (∑ a ∈ Finset.range q, e (((n : ℤ) - (m : ℤ) : ℤ) * (a : ℝ) / (q : ℝ)))).re := by
    have hpt : ∀ a ∈ Finset.range q,
        ‖∑ n ∈ A, w n * e ((n : ℝ) * (a : ℝ) / (q : ℝ))‖ ^ 2 =
          (∑ n ∈ A, ∑ m ∈ A, (w n * starRingEnd ℂ (w m)) *
            e (((n : ℤ) - (m : ℤ) : ℤ) * (a : ℝ) / (q : ℝ))).re := by
      intro a _
      rw [← Complex.normSq_eq_norm_sq]
      have hre : Complex.normSq (∑ n ∈ A, w n * e ((n : ℝ) * (a : ℝ) / (q : ℝ))) =
          ((∑ n ∈ A, w n * e ((n : ℝ) * (a : ℝ) / (q : ℝ))) *
            starRingEnd ℂ (∑ n ∈ A, w n * e ((n : ℝ) * (a : ℝ) / (q : ℝ)))).re := by
        rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
      rw [hre]
      congr 1
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, ← e_neg]
      have he : e ((n : ℝ) * (a : ℝ) / (q : ℝ)) * e (-((m : ℝ) * (a : ℝ) / (q : ℝ))) =
          e (((n : ℤ) - (m : ℤ) : ℤ) * (a : ℝ) / (q : ℝ)) := by
        rw [← e_add]; congr 1; push_cast; ring
      calc w n * e ((n : ℝ) * (a : ℝ) / (q : ℝ)) *
              (starRingEnd ℂ (w m) * e (-((m : ℝ) * (a : ℝ) / (q : ℝ))))
          = (w n * starRingEnd ℂ (w m)) *
              (e ((n : ℝ) * (a : ℝ) / (q : ℝ)) * e (-((m : ℝ) * (a : ℝ) / (q : ℝ)))) := by ring
        _ = (w n * starRingEnd ℂ (w m)) *
              e (((n : ℤ) - (m : ℤ) : ℤ) * (a : ℝ) / (q : ℝ)) := by rw [he]
    rw [Finset.sum_congr rfl hpt, ← Complex.re_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hexpand_lhs]
  have hmod_iff : ∀ n m : ℕ, ((q : ℤ) ∣ ((n : ℤ) - (m : ℤ))) ↔ n % q = m % q := by
    intro n m
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact_mod_cast Iff.rfl
  simp_rw [sum_range_e_div q hq, hmod_iff]
  have hpart : ∀ n ∈ A,
      ∑ m ∈ A, (w n * starRingEnd ℂ (w m)) * (if n % q = m % q then (q : ℂ) else 0) =
        (q : ℂ) * ∑ m ∈ A.filter (fun m ↦ m % q = n % q), w n * starRingEnd ℂ (w m) := by
    intro n _
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h : m % q = n % q
    · simp only [h, ↓reduceIte]
      ring
    · have h' : n % q ≠ m % q := Ne.symm h
      simp only [h, h', ↓reduceIte, mul_zero]
  have hsum_q :
      ∑ n ∈ A, ∑ m ∈ A, (w n * starRingEnd ℂ (w m)) * (if n % q = m % q then (q : ℂ) else 0) =
        (q : ℂ) * ∑ r ∈ Finset.range q,
          (∑ n ∈ A.filter (fun n ↦ n % q = r), w n) *
            starRingEnd ℂ (∑ m ∈ A.filter (fun m ↦ m % q = r), w m) := by
    rw [Finset.sum_congr rfl hpart, ← Finset.mul_sum]
    congr 1
    have hfib :
        ∑ n ∈ A, ∑ m ∈ A.filter (fun m ↦ m % q = n % q), w n * starRingEnd ℂ (w m) =
          ∑ r ∈ Finset.range q, ∑ n ∈ A.filter (fun n ↦ n % q = r),
            ∑ m ∈ A.filter (fun m ↦ m % q = n % q), w n * starRingEnd ℂ (w m) :=
      (Finset.sum_fiberwise_of_maps_to
        (fun n _ ↦ Finset.mem_range.mpr (Nat.mod_lt n hq)) _).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnr : n % q = r := (Finset.mem_filter.mp hn).2
    rw [hnr, Finset.mul_sum]
  rw [hsum_q]
  have hre_mul :
      ((q : ℂ) * ∑ r ∈ Finset.range q,
        (∑ n ∈ A.filter (fun n ↦ n % q = r), w n) *
          starRingEnd ℂ (∑ m ∈ A.filter (fun m ↦ m % q = r), w m)).re =
      (q : ℝ) * ∑ r ∈ Finset.range q,
        ‖∑ n ∈ A.filter (fun n ↦ n % q = r), w n‖ ^ 2 := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact hre_mul

/-- Weighted prime residue-class variance lower bound: if `ω < p` and at least `ω` residue classes
modulo `p` contain no elements of `A`, then for any weights `w : ℕ → ℂ`,
`∑_{a = 1}^{p - 1} ‖∑_{n ∈ A} w(n) e(n a / p)‖² ≥ (ω / (p - ω)) ‖∑_{n ∈ A} w(n)‖²`. -/
lemma weighted_prime_variance_lower_bound (A : Finset ℕ) (w : ℕ → ℂ) {p ω : ℕ}
    (hp : 0 < p) (hω_lt : ω < p)
    (hω : ω ≤ ((Finset.range p).filter (fun r ↦ ∀ n ∈ A, n % p ≠ r)).card) :
    ((ω : ℝ) / ((p : ℝ) - (ω : ℝ))) * ‖∑ n ∈ A, w n‖ ^ 2 ≤
      ∑ a ∈ (Finset.range p).filter (· ≠ 0),
        ‖∑ n ∈ A, w n * e ((n : ℝ) * (a : ℝ) / (p : ℝ))‖ ^ 2 := by
  have hparseval := weighted_mod_fourier_parseval A w p hp
  have hsplit_zero :
      ∑ a ∈ Finset.range p, ‖∑ n ∈ A, w n * e ((n : ℝ) * (a : ℝ) / (p : ℝ))‖ ^ 2 =
        ‖∑ n ∈ A, w n‖ ^ 2 +
          ∑ a ∈ (Finset.range p).filter (· ≠ 0),
            ‖∑ n ∈ A, w n * e ((n : ℝ) * (a : ℝ) / (p : ℝ))‖ ^ 2 := by
    have h0 : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp
    rw [← Finset.add_sum_erase _ _ h0]
    congr 1
    · simp [e_zero]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext a
      simp only [Finset.mem_erase, Finset.mem_filter, and_comm]
  -- Partition `Finset.range p` into used and empty residue classes
  let S_empty := (Finset.range p).filter (fun r ↦ ∀ n ∈ A, n % p ≠ r)
  let S_used := (Finset.range p).filter (fun r ↦ ¬ ∀ n ∈ A, n % p ≠ r)
  have hcard_sum : S_empty.card + S_used.card = p := by
    have hunion : S_empty ∪ S_used = Finset.range p := by
      ext r; simp only [S_empty, S_used, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint S_empty S_used :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hused_card : (S_used.card : ℝ) ≤ (p : ℝ) - (ω : ℝ) := by
    have hω' : ω ≤ S_empty.card := hω
    have : S_used.card + ω ≤ p := by omega
    have hcast : (S_used.card : ℝ) + (ω : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
    linarith
  have hsum_A : ∑ n ∈ A, w n = ∑ r ∈ S_used, ∑ n ∈ A.filter (fun n ↦ n % p = r), w n := by
    have hfib : ∑ n ∈ A, w n =
        ∑ r ∈ Finset.range p, ∑ n ∈ A.filter (fun n ↦ n % p = r), w n :=
      (Finset.sum_fiberwise_of_maps_to
        (fun n _ ↦ Finset.mem_range.mpr (Nat.mod_lt n hp)) _).symm
    rw [hfib]
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro r hr hnot
    have hempty : A.filter (fun n ↦ n % p = r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      simp only [Finset.mem_filter, hr, true_and, not_not] at hnot
      exact hnot
    rw [hempty, Finset.sum_empty]
  have hcs :
      ‖∑ n ∈ A, w n‖ ^ 2 ≤
        ((p : ℝ) - (ω : ℝ)) *
          ∑ r ∈ Finset.range p, ‖∑ n ∈ A.filter (fun n ↦ n % p = r), w n‖ ^ 2 := by
    rw [hsum_A]
    have htri : ‖∑ r ∈ S_used, ∑ n ∈ A.filter (fun n ↦ n % p = r), w n‖ ≤
        ∑ r ∈ S_used, ‖∑ n ∈ A.filter (fun n ↦ n % p = r), w n‖ := norm_sum_le _ _
    have h1 : ‖∑ r ∈ S_used, ∑ n ∈ A.filter (fun n ↦ n % p = r), w n‖ ^ 2 ≤
        (∑ r ∈ S_used, ‖∑ n ∈ A.filter (fun n ↦ n % p = r), w n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (∑ r ∈ S_used, ‖∑ n ∈ A.filter (fun n ↦ n % p = r), w n‖) ^ 2 ≤
        (S_used.card : ℝ) *
          ∑ r ∈ S_used, ‖∑ n ∈ A.filter (fun n ↦ n % p = r), w n‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S_used (fun _ ↦ (1 : ℝ))
        (fun r ↦ ‖∑ n ∈ A.filter (fun n ↦ n % p = r), w n‖)
    have hsub_sum :
        ∑ r ∈ S_used, ‖∑ n ∈ A.filter (fun n ↦ n % p = r), w n‖ ^ 2 ≤
          ∑ r ∈ Finset.range p, ‖∑ n ∈ A.filter (fun n ↦ n % p = r), w n‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ sq_nonneg _
    have h3 : (S_used.card : ℝ) * ∑ r ∈ S_used, ‖∑ n ∈ A.filter (fun n ↦ n % p = r), w n‖ ^ 2 ≤
        ((p : ℝ) - (ω : ℝ)) *
          ∑ r ∈ Finset.range p, ‖∑ n ∈ A.filter (fun n ↦ n % p = r), w n‖ ^ 2 := by
      have hpω_nn : (0 : ℝ) ≤ (p : ℝ) - (ω : ℝ) := by
        have hlt : (ω : ℝ) < (p : ℝ) := by exact_mod_cast hω_lt
        linarith
      exact mul_le_mul hused_card hsub_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hpω_nn
    exact h1.trans (h2.trans h3)
  have hdenom_pos : (0 : ℝ) < (p : ℝ) - (ω : ℝ) := by
    have : (ω : ℝ) < (p : ℝ) := by exact_mod_cast hω_lt
    linarith
  have hvar_eq :
      ∑ a ∈ (Finset.range p).filter (· ≠ 0),
        ‖∑ n ∈ A, w n * e ((n : ℝ) * (a : ℝ) / (p : ℝ))‖ ^ 2 =
      (p : ℝ) * (∑ r ∈ Finset.range p, ‖∑ n ∈ A.filter (fun n ↦ n % p = r), w n‖ ^ 2) -
        ‖∑ n ∈ A, w n‖ ^ 2 := by
    linarith
  rw [hvar_eq]
  rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
  nlinarith

/-- **Prime residue-class variance identity**: for any finite set `A : Finset ℕ` and `p > 0`,
`∑_{a = 1}^{p - 1} ‖∑_{n ∈ A} e(n a / p)‖² = p ∑_{r = 0}^{p - 1} |A_r|² - |A|²`. -/
theorem prime_residue_variance_identity (A : Finset ℕ) (p : ℕ) (hp : 0 < p) :
    ∑ a ∈ (Finset.range p).filter (· ≠ 0),
        ‖∑ n ∈ A, e ((n : ℝ) * (a : ℝ) / (p : ℝ))‖ ^ 2 =
      (p : ℝ) * ∑ r ∈ Finset.range p, ((A.filter (fun n ↦ n % p = r)).card : ℝ) ^ 2 -
        (A.card : ℝ) ^ 2 := by
  have h := weighted_mod_fourier_parseval A (fun _ ↦ (1 : ℂ)) p hp
  have h0 : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp
  rw [← Finset.add_sum_erase _ _ h0] at h
  have hterm0 : ‖∑ n ∈ A, (1 : ℂ) * e ((n : ℝ) * ((0 : ℕ) : ℝ) / (p : ℝ))‖ ^ 2 =
      (A.card : ℝ) ^ 2 := by
    simp [e_zero]
  have hfilt : (Finset.range p).erase 0 = (Finset.range p).filter (· ≠ 0) := by
    ext a; simp [and_comm]
  have hrhs :
      ∑ r ∈ Finset.range p, ‖∑ n ∈ A.filter (fun n ↦ n % p = r), (1 : ℂ)‖ ^ 2 =
        ∑ r ∈ Finset.range p, ((A.filter (fun n ↦ n % p = r)).card : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp
  simp only [one_mul] at h hterm0
  rw [hterm0, hfilt, hrhs] at h
  linarith

/-- **Prime residue-class variance lower bound**: if `A` avoids at least `ω < p` residue classes
modulo `p`, then
`(ω / (p - ω)) |A|² ≤ ∑_{a = 1}^{p - 1} ‖∑_{n ∈ A} e(n a / p)‖²`. -/
theorem prime_residue_variance_lower_bound (A : Finset ℕ) {p ω : ℕ}
    (hp : 0 < p) (hω_lt : ω < p)
    (hω : ω ≤ ((Finset.range p).filter (fun r ↦ ∀ n ∈ A, n % p ≠ r)).card) :
    ((ω : ℝ) / ((p : ℝ) - (ω : ℝ))) * (A.card : ℝ) ^ 2 ≤
      ∑ a ∈ (Finset.range p).filter (· ≠ 0),
        ‖∑ n ∈ A, e ((n : ℝ) * (a : ℝ) / (p : ℝ))‖ ^ 2 := by
  have h := weighted_prime_variance_lower_bound A (fun _ ↦ (1 : ℂ)) hp hω_lt hω
  simpa using h

/-- Primitive exponential-sum energy of a finite set `A : Finset ℕ` at modulus `q`:
`E(A, q) = ∑_{0 ≤ a < q, (a, q) = 1} ‖∑_{n ∈ A} e(n a / q)‖²`. -/
noncomputable def primitiveEnergy (A : Finset ℕ) (q : ℕ) : ℝ :=
  ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q),
    ‖∑ n ∈ A, e ((n : ℝ) * (a : ℝ) / (q : ℝ))‖ ^ 2

lemma primitiveEnergy_nonneg (A : Finset ℕ) (q : ℕ) : 0 ≤ primitiveEnergy A q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma primitiveEnergy_one (A : Finset ℕ) : primitiveEnergy A 1 = (A.card : ℝ) ^ 2 := by
  unfold primitiveEnergy
  have hfilt : (Finset.range 1).filter (fun a ↦ Nat.Coprime a 1) = {0} := by decide
  rw [hfilt, Finset.sum_singleton]
  simp [e_zero]

lemma primitiveEnergy_prime (A : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    primitiveEnergy A p =
      ∑ a ∈ (Finset.range p).filter (· ≠ 0),
        ‖∑ n ∈ A, e ((n : ℝ) * (a : ℝ) / (p : ℝ))‖ ^ 2 := by
  unfold primitiveEnergy
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro ha
  constructor
  · intro hcop h0
    subst h0
    rw [Nat.coprime_zero_left] at hcop
    exact hp.ne_one hcop
  · intro hne
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) ha)).symm

/-- **CRT decomposition of primitive energy**: for coprime `q₁, q₂ ≥ 1`,
`E(A, q₁ q₂) = ∑_{(b, q₂) = 1} ∑_{(a, q₁) = 1} ‖∑_{n ∈ A} e(n b / q₂) e(n a / q₁)‖²`. -/
lemma primitiveEnergy_mul_coprime (A : Finset ℕ) {q₁ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂) :
    primitiveEnergy A (q₁ * q₂) =
      ∑ b ∈ (Finset.range q₂).filter (fun b ↦ Nat.Coprime b q₂),
        ∑ a ∈ (Finset.range q₁).filter (fun a ↦ Nat.Coprime a q₁),
          ‖∑ n ∈ A, e ((n : ℝ) * (b : ℝ) / (q₂ : ℝ)) *
            e ((n : ℝ) * (a : ℝ) / (q₁ : ℝ))‖ ^ 2 := by
  have hq₁₂ : 0 < q₁ * q₂ := Nat.mul_pos hq₁ hq₂
  let S₁ := (Finset.range q₁).filter (fun a ↦ Nat.Coprime a q₁)
  let S₂ := (Finset.range q₂).filter (fun b ↦ Nat.Coprime b q₂)
  let S₁₂ := (Finset.range (q₁ * q₂)).filter (fun c ↦ Nat.Coprime c (q₁ * q₂))
  let f : ℕ × ℕ → ℕ := fun p ↦ (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)
  have hmaps : ∀ p ∈ S₁ ×ˢ S₂, f p ∈ S₁₂ := by
    rintro ⟨a, b⟩ hp
    simp only [S₁, S₂, S₁₂, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨Nat.mod_lt _ hq₁₂, ?_⟩
    have hc1 : Nat.Coprime (a * q₂ + b * q₁) q₁ := by
      have : (a * q₂ + b * q₁) % q₁ = (a * q₂) % q₁ := Nat.add_mul_mod_self_right _ _ _
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, this,
        ← Nat.gcd_rec, ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm]
      exact hp.1.2.mul_left hcop.symm
    have hc2 : Nat.Coprime (a * q₂ + b * q₁) q₂ := by
      have : (a * q₂ + b * q₁) % q₂ = (b * q₁) % q₂ := by
        rw [add_comm, Nat.add_mul_mod_self_right]
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, this,
        ← Nat.gcd_rec, ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm]
      exact hp.2.2.mul_left hcop
    have hc12 : Nat.Coprime (a * q₂ + b * q₁) (q₁ * q₂) := hc1.mul_right hc2
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec] at hc12
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
    simpa [f, Nat.gcd_comm] using hc12
  have hinj : ∀ p₁ ∈ S₁ ×ˢ S₂, ∀ p₂ ∈ S₁ ×ˢ S₂, f p₁ = f p₂ → p₁ = p₂ := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hfeq
    simp only [S₁, S₂, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at h1 h2
    have hmod12 : a₁ * q₂ + b₁ * q₁ ≡ a₂ * q₂ + b₂ * q₁ [MOD q₁ * q₂] := hfeq
    have hmod1 : a₁ * q₂ ≡ a₂ * q₂ [MOD q₁] := by
      have hm := hmod12.of_dvd (dvd_mul_right q₁ q₂)
      have ha : a₁ * q₂ + b₁ * q₁ ≡ a₁ * q₂ [MOD q₁] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      have hb : a₂ * q₂ + b₂ * q₁ ≡ a₂ * q₂ [MOD q₁] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      exact ha.symm.trans (hm.trans hb)
    have hmod2 : b₁ * q₁ ≡ b₂ * q₁ [MOD q₂] := by
      have hm := hmod12.of_dvd (dvd_mul_left q₂ q₁)
      have ha : a₁ * q₂ + b₁ * q₁ ≡ b₁ * q₁ [MOD q₂] := by
        rw [Nat.ModEq, add_comm, Nat.add_mul_mod_self_right]
      have hb : a₂ * q₂ + b₂ * q₁ ≡ b₂ * q₁ [MOD q₂] := by
        rw [Nat.ModEq, add_comm, Nat.add_mul_mod_self_right]
      exact ha.symm.trans (hm.trans hb)
    have ha_mod : a₁ ≡ a₂ [MOD q₁] := hmod1.cancel_right_of_coprime hcop
    have hb_mod : b₁ ≡ b₂ [MOD q₂] := hmod2.cancel_right_of_coprime hcop.symm
    have ha_eq : a₁ = a₂ := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt h1.1.1, Nat.mod_eq_of_lt h2.1.1] using ha_mod
    have hb_eq : b₁ = b₂ := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt h1.2.1, Nat.mod_eq_of_lt h2.2.1] using hb_mod
    exact Prod.ext ha_eq hb_eq
  have hcard : S₁₂.card ≤ (S₁ ×ˢ S₂).card := by
    have h1 : S₁.card = q₁.totient := by
      simp [S₁, Nat.totient_eq_card_coprime, Nat.coprime_comm]
    have h2 : S₂.card = q₂.totient := by
      simp [S₂, Nat.totient_eq_card_coprime, Nat.coprime_comm]
    have h12 : S₁₂.card = (q₁ * q₂).totient := by
      simp [S₁₂, Nat.totient_eq_card_coprime, Nat.coprime_comm]
    rw [Finset.card_product, h1, h2, h12, Nat.totient_mul hcop]
  have hsurj : Set.SurjOn f ((S₁ ×ˢ S₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (S₁₂ : Set ℕ) :=
    Finset.surjOn_of_injOn_of_card_le f hmaps hinj hcard
  have hbij :
      ∑ c ∈ S₁₂, ‖∑ n ∈ A, e ((n : ℝ) * (c : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))‖ ^ 2 =
        ∑ p ∈ S₁ ×ˢ S₂, ‖∑ n ∈ A, e ((n : ℝ) * (f p : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))‖ ^ 2 := by
    symm
    refine Finset.sum_nbij f hmaps hinj ?_ fun _ _ ↦ rfl
    intro c hc
    obtain ⟨p, hp, rfl⟩ := hsurj hc
    exact ⟨p, hp, rfl⟩
  unfold primitiveEnergy
  change ∑ c ∈ S₁₂, _ = ∑ b ∈ S₂, ∑ a ∈ S₁, _
  rw [hbij, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hmod_div : ∃ k : ℕ, a * q₂ + b * q₁ = f (a, b) + k * (q₁ * q₂) :=
    ⟨(a * q₂ + b * q₁) / (q₁ * q₂), by
      have := (Nat.div_add_mod (a * q₂ + b * q₁) (q₁ * q₂)).symm
      dsimp only [f]
      linarith⟩
  rcases hmod_div with ⟨k, hk⟩
  have hq1_ne : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁.ne'
  have hq2_ne : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂.ne'
  have harg :
      (n : ℝ) * (b : ℝ) / (q₂ : ℝ) + (n : ℝ) * (a : ℝ) / (q₁ : ℝ) =
        (n : ℝ) * (f (a, b) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) + ((n * k : ℕ) : ℝ) := by
    have hkR : (a : ℝ) * (q₂ : ℝ) + (b : ℝ) * (q₁ : ℝ) =
        (f (a, b) : ℝ) + (k : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by
      exact_mod_cast hk
    push_cast
    field_simp [hq1_ne, hq2_ne]
    nlinarith
  rw [← e_add, harg]
  simpa using (e_add_int ((n : ℝ) * (f (a, b) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) (n * k : ℤ)).symm

/-- **Montgomery's (1968) multiplicative step**: for a prime `p` coprime to `d ≥ 1`, if `A`
avoids at least `ω < p` residue classes modulo `p`, then
`primitiveEnergy A (p * d) ≥ (ω / (p - ω)) * primitiveEnergy A d`. -/
theorem primitiveEnergy_mul_prime_ge (A : Finset ℕ) {p d ω : ℕ}
    (hp : p.Prime) (hd : 0 < d) (hcop : Nat.Coprime p d) (hω_lt : ω < p)
    (hω : ω ≤ ((Finset.range p).filter (fun r ↦ ∀ n ∈ A, n % p ≠ r)).card) :
    ((ω : ℝ) / ((p : ℝ) - (ω : ℝ))) * primitiveEnergy A d ≤ primitiveEnergy A (p * d) := by
  rw [primitiveEnergy_mul_coprime A hp.pos hd hcop]
  unfold primitiveEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hfilt : (Finset.range p).filter (fun a ↦ Nat.Coprime a p) =
      (Finset.range p).filter (· ≠ 0) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro ha
    constructor
    · intro hc h0
      subst h0
      rw [Nat.coprime_zero_left] at hc
      exact hp.ne_one hc
    · intro hne
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) ha)).symm
  rw [hfilt]
  exact weighted_prime_variance_lower_bound A
    (fun n ↦ e ((n : ℝ) * (b : ℝ) / (d : ℝ))) hp.pos hω_lt hω

/-- **Squarefree multiplicative lower bound (Montgomery 1968)**: for any squarefree `q ≥ 1`, if for
every prime `p ∣ q` the set `A` avoids at least `ω(p) < p` residue classes modulo `p`, then
`(∏_{p ∈ q.primeFactors} ω(p) / (p - ω(p))) * |A|² ≤ primitiveEnergy A q`. -/
theorem primitiveEnergy_squarefree_ge (A : Finset ℕ) (ω : ℕ → ℕ) :
    ∀ {q : ℕ}, 1 ≤ q → Squarefree q →
      (∀ p ∈ q.primeFactors, ω p < p ∧
        ω p ≤ ((Finset.range p).filter (fun r ↦ ∀ n ∈ A, n % p ≠ r)).card) →
      (∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ))) * (A.card : ℝ) ^ 2 ≤
        primitiveEnergy A q := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq1 hsq hω
    by_cases hq_one : q = 1
    · subst hq_one
      simp [primitiveEnergy_one]
    · have hq_gt1 : 1 < q := by omega
      let p := q.minFac
      have hp : p.Prime := Nat.minFac_prime hq_one
      have hpdvd : p ∣ q := Nat.minFac_dvd q
      let d := q / p
      have hq_eq : q = p * d := (Nat.mul_div_cancel' hpdvd).symm
      have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
      have hd_lt : d < q := Nat.div_lt_self (by omega) hp.one_lt
      have hcop : Nat.Coprime p d := by
        rw [hp.coprime_iff_not_dvd]
        intro hpd
        have hpp : p * p ∣ q := by
          rcases hpd with ⟨k, hk⟩
          exact ⟨k, by rw [hq_eq, hk]; ring⟩
        exact hp.not_isUnit (hsq p hpp)
      have hd_sq : Squarefree d := by
        intro r hr
        exact hsq r (dvd_trans hr ⟨p, by rw [hq_eq, mul_comm]⟩)
      have hp_mem : p ∈ q.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
      have hpf : q.primeFactors = insert p d.primeFactors := by
        rw [hq_eq, Nat.primeFactors_mul hp.ne_zero hd_pos.ne', hp.primeFactors]
        ext r; simp
      have hp_notmem_d : p ∉ d.primeFactors := by
        intro hm
        exact (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hm)
      have hω_d : ∀ r ∈ d.primeFactors, ω r < r ∧
          ω r ≤ ((Finset.range r).filter (fun s ↦ ∀ n ∈ A, n % r ≠ s)).card := by
        intro r hr
        exact hω r (hpf ▸ Finset.mem_insert_of_mem hr)
      have hih := ih d hd_lt hd_pos hd_sq hω_d
      have hstep := primitiveEnergy_mul_prime_ge A hp hd_pos hcop (hω p hp_mem).1 (hω p hp_mem).2
      rw [hpf, Finset.prod_insert hp_notmem_d, mul_assoc]
      have hfac_nonneg : 0 ≤ (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) := by
        have h1 : (ω p : ℝ) < (p : ℝ) := by exact_mod_cast (hω p hp_mem).1
        exact div_nonneg (Nat.cast_nonneg _) (by linarith)
      rw [hq_eq]
      exact (mul_le_mul_of_nonneg_left hih hfac_nonneg).trans hstep

/-- **Linnik's Arithmetic Large Sieve — Prime Moduli (1941)**:
if `A ⊆ (M, M + N]` avoids at least `ω(p) < p` residue classes modulo each prime `p ≤ Q`, then
`|A| ≤ (Q² + π N) / (1 + ∑_{p ≤ Q prime} ω(p) / (p - ω(p)))`. -/
theorem arithmetic_large_sieve_primes (M N Q : ℕ) (hQ : 1 ≤ Q) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc (M + 1) (M + N)) (ω : ℕ → ℕ)
    (hω : ∀ p ∈ (Finset.Icc 2 Q).filter Nat.Prime,
      ω p < p ∧ ω p ≤ ((Finset.range p).filter (fun r ↦ ∀ n ∈ A, n % p ≠ r)).card) :
    (A.card : ℝ) ≤
      ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) /
        (1 + ∑ p ∈ (Finset.Icc 2 Q).filter Nat.Prime,
          (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ))) := by
  let a_seq : ℕ → ℂ := fun n ↦ if n ∈ A then 1 else 0
  have htrig : ∀ α : ℝ, trigPoly M N a_seq α = ∑ n ∈ A, e ((n : ℝ) * α) := by
    intro α
    unfold trigPoly
    simp only [a_seq, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hn ↦ hA hn
  have hparseval_A : ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a_seq n‖ ^ 2 = (A.card : ℝ) := by
    have h1 : ∀ n, ‖a_seq n‖ ^ 2 = if n ∈ A then (1 : ℝ) else 0 := fun n ↦ by
      by_cases hn : n ∈ A <;> simp [a_seq, hn]
    simp_rw [h1, ← Finset.sum_filter]
    have hfilt : (Finset.Icc (M + 1) (M + N)).filter (· ∈ A) = A := by
      ext n
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hn ↦ hA hn
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfarey := large_sieve_farey Q M N a_seq
  simp_rw [htrig, ← mul_div_assoc] at hfarey
  rw [hparseval_A] at hfarey
  change ∑ q ∈ Finset.Icc 1 Q, primitiveEnergy A q ≤
      ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) * (A.card : ℝ) at hfarey
  -- Subset `{1} ∪ {p ∈ [2, Q] | p.Prime} ⊆ [1, Q]`
  let P := (Finset.Icc 2 Q).filter Nat.Prime
  have h1_notmem : 1 ∉ P := by
    intro h
    exact Nat.not_prime_one (Finset.mem_filter.mp h).2
  have hsub : insert 1 P ⊆ Finset.Icc 1 Q := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hp
    · exact Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩
    · have hp' := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by omega, hp'.2⟩
  have hE_sum :
      primitiveEnergy A 1 + ∑ p ∈ P, primitiveEnergy A p ≤
        ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) * (A.card : ℝ) := by
    rw [← Finset.sum_insert h1_notmem]
    calc ∑ q ∈ insert 1 P, primitiveEnergy A q
        ≤ ∑ q ∈ Finset.Icc 1 Q, primitiveEnergy A q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ primitiveEnergy_nonneg A q
      _ ≤ ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) * (A.card : ℝ) := hfarey
  have hlower :
      (1 + ∑ p ∈ P, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ))) * (A.card : ℝ) ^ 2 ≤
        primitiveEnergy A 1 + ∑ p ∈ P, primitiveEnergy A p := by
    rw [add_mul, one_mul, Finset.sum_mul, primitiveEnergy_one]
    gcongr with p hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    rw [primitiveEnergy_prime A hprime]
    exact prime_residue_variance_lower_bound A hprime.pos (hω p hp).1 (hω p hp).2
  have hdenom_pos : 0 < 1 + ∑ p ∈ P, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) := by
    have hnn : 0 ≤ ∑ p ∈ P, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) :=
      Finset.sum_nonneg fun p hp ↦ by
        have hlt : (ω p : ℝ) < (p : ℝ) := by exact_mod_cast (hω p hp).1
        exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  rw [le_div_iff₀ hdenom_pos]
  rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
  · rw [hA0, Nat.cast_zero, zero_mul]
    exact add_nonneg (sq_nonneg _) (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg N))
  · have hAposR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hApos
    nlinarith

/-- **Full Squarefree-Moduli Arithmetic Large Sieve (Linnik 1941 / Montgomery 1968)**:
if `A ⊆ (M, M + N]` avoids at least `ω(p) < p` residue classes modulo each prime `p ≤ Q`, then
`|A| ≤ (Q² + π N) / (∑_{1 ≤ q ≤ Q, q squarefree} ∏_{p ∣ q} ω(p) / (p - ω(p)))`. -/
theorem arithmetic_large_sieve_squarefree (M N Q : ℕ) (hQ : 1 ≤ Q) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc (M + 1) (M + N)) (ω : ℕ → ℕ)
    (hω : ∀ p ∈ (Finset.Icc 2 Q).filter Nat.Prime,
      ω p < p ∧ ω p ≤ ((Finset.range p).filter (fun r ↦ ∀ n ∈ A, n % p ≠ r)).card) :
    (A.card : ℝ) ≤
      ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) /
        (∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
          ∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ))) := by
  let a_seq : ℕ → ℂ := fun n ↦ if n ∈ A then 1 else 0
  have htrig : ∀ α : ℝ, trigPoly M N a_seq α = ∑ n ∈ A, e ((n : ℝ) * α) := by
    intro α
    unfold trigPoly
    simp only [a_seq, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hn ↦ hA hn
  have hparseval_A : ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a_seq n‖ ^ 2 = (A.card : ℝ) := by
    have h1 : ∀ n, ‖a_seq n‖ ^ 2 = if n ∈ A then (1 : ℝ) else 0 := fun n ↦ by
      by_cases hn : n ∈ A <;> simp [a_seq, hn]
    simp_rw [h1, ← Finset.sum_filter]
    have hfilt : (Finset.Icc (M + 1) (M + N)).filter (· ∈ A) = A := by
      ext n
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hn ↦ hA hn
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfarey := large_sieve_farey Q M N a_seq
  simp_rw [htrig, ← mul_div_assoc] at hfarey
  rw [hparseval_A] at hfarey
  change ∑ q ∈ Finset.Icc 1 Q, primitiveEnergy A q ≤
      ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) * (A.card : ℝ) at hfarey
  let SQ := (Finset.Icc 1 Q).filter Squarefree
  have hlower :
      (∑ q ∈ SQ, ∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ))) * (A.card : ℝ) ^ 2 ≤
        ∑ q ∈ SQ, primitiveEnergy A q := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq_mem := Finset.mem_filter.mp hq
    have hq_Icc := Finset.mem_Icc.mp hq_mem.1
    refine primitiveEnergy_squarefree_ge A ω hq_Icc.1 hq_mem.2 fun p hp ↦ ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hp_le_Q : p ≤ Q := (Nat.le_of_dvd hq_Icc.1 hp_dvd).trans hq_Icc.2
    exact hω p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.two_le, hp_le_Q⟩, hp_prime⟩)
  have hupper :
      ∑ q ∈ SQ, primitiveEnergy A q ≤ ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) * (A.card : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun q _ _ ↦ primitiveEnergy_nonneg A q).trans hfarey
  have h1_mem : 1 ∈ SQ := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩, squarefree_one⟩
  have hterm_nn : ∀ q ∈ SQ,
      0 ≤ ∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) := by
    intro q hq
    have hq_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    refine Finset.prod_nonneg fun p hp ↦ ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_le_Q : p ≤ Q := (Nat.le_of_dvd hq_Icc.1 (Nat.dvd_of_mem_primeFactors hp)).trans hq_Icc.2
    have hlt : (ω p : ℝ) < (p : ℝ) := by
      exact_mod_cast (hω p (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp_prime.two_le, hp_le_Q⟩, hp_prime⟩)).1
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hdenom_pos :
      0 < ∑ q ∈ SQ, ∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) := by
    have h1_le : (1 : ℝ) ≤
        ∑ q ∈ SQ, ∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) := by
      calc (1 : ℝ) = ∏ p ∈ (1 : ℕ).primeFactors, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) := by simp
        _ ≤ ∑ q ∈ SQ, ∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) :=
          Finset.single_le_sum hterm_nn h1_mem
    linarith
  rw [le_div_iff₀ hdenom_pos]
  rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
  · rw [hA0, Nat.cast_zero, zero_mul]
    exact add_nonneg (sq_nonneg _) (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg N))
  · have hAposR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hApos
    nlinarith

/-! #### Elementary Lower Bounds for the Sieve Denominator & Classic Applications -/

/-- Telescoping bound `log(Q + 1) ≤ ∑_{n = 1}^Q 1 / n`. -/
theorem log_add_one_le_harmonic (Q : ℕ) :
    Real.log ((Q : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / (n : ℝ) := by
  induction Q with
  | zero =>
    simp
  | succ Q ih =>
    have hsplit : Finset.Icc 1 (Q + 1) = insert (Q + 1) (Finset.Icc 1 Q) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : Q + 1 ∉ Finset.Icc 1 Q := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hQ1 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
    have hlog_step : Real.log ((Q : ℝ) + 2) - Real.log ((Q : ℝ) + 1) ≤ 1 / ((Q : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) hQ1.ne']
      have hdiv : ((Q : ℝ) + 2) / ((Q : ℝ) + 1) = 1 + 1 / ((Q : ℝ) + 1) := by
        field_simp [hQ1.ne']; ring
      rw [hdiv]
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((Q : ℝ) + 1))]
    push_cast
    have hadd2 : (Q : ℝ) + 1 + 1 = (Q : ℝ) + 2 := by ring
    rw [hadd2]
    linarith

private lemma totient_eq_prod_primeFactors_of_squarefree :
    ∀ {q : ℕ}, 1 ≤ q → Squarefree q →
      (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq1 hsq
    by_cases hq_one : q = 1
    · subst hq_one; simp
    · let p := q.minFac
      have hp : p.Prime := Nat.minFac_prime hq_one
      have hpdvd : p ∣ q := Nat.minFac_dvd q
      let d := q / p
      have hq_eq : q = p * d := (Nat.mul_div_cancel' hpdvd).symm
      have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
      have hd_lt : d < q := Nat.div_lt_self (by omega) hp.one_lt
      have hcop : Nat.Coprime p d := by
        rw [hp.coprime_iff_not_dvd]
        intro hpd
        rcases hpd with ⟨k, hk⟩
        exact hp.not_isUnit (hsq p ⟨k, by rw [hq_eq, hk]; ring⟩)
      have hd_sq : Squarefree d := fun r hr ↦ hsq r (dvd_trans hr ⟨p, by rw [hq_eq, mul_comm]⟩)
      have hpf : q.primeFactors = insert p d.primeFactors := by
        rw [hq_eq, Nat.primeFactors_mul hp.ne_zero hd_pos.ne', hp.primeFactors]
        ext r; simp
      have hp_notmem : p ∉ d.primeFactors := fun hm ↦
        (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hm)
      rw [hpf, Finset.prod_insert hp_notmem, hq_eq, Nat.totient_mul hcop, Nat.totient_prime hp]
      push_cast [Nat.cast_sub hp.one_le]
      rw [ih d hd_lt hd_pos hd_sq]

private lemma geom_sum_prime_le (p Q : ℕ) (hp : p.Prime) :
    ∑ k ∈ Finset.Icc 1 Q, ((1 : ℝ) / (p : ℝ)) ^ k ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have htele : ∀ M : ℕ,
      ((p : ℝ) - 1) * ∑ k ∈ Finset.Icc 1 M, ((1 : ℝ) / (p : ℝ)) ^ k =
        1 - ((1 : ℝ) / (p : ℝ)) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ m ihm =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnot, mul_add, ihm]
      have hterm : ((p : ℝ) - 1) * ((1 : ℝ) / (p : ℝ)) ^ (m + 1) =
          ((1 : ℝ) / (p : ℝ)) ^ m - ((1 : ℝ) / (p : ℝ)) ^ (m + 1) := by
        rw [pow_succ]
        field_simp [hp_pos.ne']
      linarith
  rw [le_div_iff₀ hp1, mul_comm, htele Q]
  have hnn : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ Q := pow_nonneg (by positivity) Q
  linarith

/-- **Montgomery–Vaughan harmonic lower bound on the squarefree totient sum**:
`∑_{n = 1}^Q 1 / n ≤ ∑_{1 ≤ q ≤ Q, q squarefree} 1 / φ(q)`. -/
theorem harmonic_le_sum_squarefree_inv_totient (Q : ℕ) :
    ∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / (n : ℝ) ≤
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / (q.totient : ℝ) := by
  let rad : ℕ → ℕ := fun n ↦ ∏ p ∈ n.primeFactors, p
  have hrad_sq : ∀ n : ℕ, Squarefree (rad n) := by
    intro n
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hp_mem : p ∈ n.primeFactors := by
      have hpdvd : p ∣ ∏ r ∈ n.primeFactors, r := dvd_trans (dvd_mul_left p p) hpp
      obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ ↦ r)).mp hpdvd
      have hrp := Nat.prime_of_mem_primeFactors hr
      have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr
      rwa [heq]
    have hsplit : rad n = p * ∏ r ∈ n.primeFactors.erase p, r :=
      (Finset.mul_prod_erase n.primeFactors (fun r ↦ r) hp_mem).symm
    rw [hsplit] at hpp
    have hpdvd' : p ∣ ∏ r ∈ n.primeFactors.erase p, r :=
      (mul_dvd_mul_iff_left hp.ne_zero).mp hpp
    obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ ↦ r)).mp hpdvd'
    have hr_ne : r ≠ p := (Finset.mem_erase.mp hr).1
    have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
    exact hr_ne ((Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr).symm
  have hrad_dvd : ∀ {n : ℕ}, 1 ≤ n → rad n ∣ n := by
    intro n _
    have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ n) → (∏ p ∈ s, p) ∣ n := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; exact one_dvd n
      | cons p s hps ihs =>
        intro hs
        rw [Finset.prod_cons]
        have hp := hs p (Finset.mem_cons_self p s)
        have hdvd_s := ihs fun r hr ↦ hs r (Finset.mem_cons_of_mem hr)
        have hcop : Nat.Coprime p (∏ r ∈ s, r) := by
          rw [hp.1.coprime_iff_not_dvd]
          intro hdvd
          obtain ⟨r, hr, hpr⟩ := (hp.1.prime.dvd_finsetProd_iff (fun r : ℕ ↦ r)).mp hdvd
          have hrp := (hs r (Finset.mem_cons_of_mem hr)).1
          have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp.1 hrp).mp hpr
          exact hps (heq ▸ hr)
        exact hcop.mul_dvd_of_dvd_of_dvd hp.2 hdvd_s
    exact hgen n.primeFactors fun p hp ↦
      ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  have hrad_maps : ∀ n ∈ Finset.Icc 1 Q, rad n ∈ (Finset.Icc 1 Q).filter Squarefree := by
    intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnQ := (Finset.mem_Icc.mp hn).2
    have hpos : 0 < rad n := Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
    have hle : rad n ≤ Q := (Nat.le_of_dvd (by omega) (hrad_dvd hn1)).trans hnQ
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hrad_sq n⟩
  rw [← Finset.sum_fiberwise_of_maps_to hrad_maps]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  have hq_mem := Finset.mem_filter.mp hq
  have hq1 := (Finset.mem_Icc.mp hq_mem.1).1
  have hq_sq := hq_mem.2
  have hpf_eq : ∀ n ∈ (Finset.Icc 1 Q).filter (fun n ↦ rad n = q),
      n.primeFactors = q.primeFactors := by
    intro n hn
    have hrad_q : rad n = q := (Finset.mem_filter.mp hn).2
    ext p
    simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpdvd, hn0⟩
      refine ⟨hp, ?_, by omega⟩
      rw [← hrad_q]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn0⟩)
    · rintro ⟨hp, hpdvd, _⟩
      have hn1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      rw [← hrad_q] at hpdvd
      obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ ↦ r)).mp hpdvd
      have hrp := Nat.prime_of_mem_primeFactors hr
      have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr
      subst heq
      exact ⟨hp, Nat.dvd_of_mem_primeFactors hr, by omega⟩
  -- Expand the product of geometric sums over `Fintype.piFinset`
  let E_set : Finset (q.primeFactors → ℕ) :=
    Fintype.piFinset fun _ : q.primeFactors ↦ Finset.Icc 1 Q
  have hprod_expand :
      ∏ p ∈ q.primeFactors, (∑ k ∈ Finset.Icc 1 Q, ((1 : ℝ) / (p : ℝ)) ^ k) =
        ∑ f ∈ E_set, ∏ p : q.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
    rw [← Finset.prod_attach q.primeFactors
      (fun p ↦ ∑ k ∈ Finset.Icc 1 Q, ((1 : ℝ) / (p : ℝ)) ^ k)]
    exact Finset.prod_univ_sum (fun _ : q.primeFactors ↦ Finset.Icc 1 Q)
      (fun (p : q.primeFactors) (k : ℕ) ↦ ((1 : ℝ) / (p.1 : ℝ)) ^ k)
  -- Inject `n ↦ (fun p => n.factorization p)` into `E_set`
  let φ : ℕ → (q.primeFactors → ℕ) := fun n p ↦ n.factorization p.1
  have hφ_maps : ∀ n ∈ (Finset.Icc 1 Q).filter (fun n ↦ rad n = q), φ n ∈ E_set := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro p
    have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hp_mem_n : p.1 ∈ n.primeFactors := by rw [hpf_eq n hn]; exact p.2
    have hpos : 1 ≤ n.factorization p.1 :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem_n))
    have hp_prime := Nat.prime_of_mem_primeFactors p.2
    have hpow_dvd : p.1 ^ (n.factorization p.1) ∣ n := Nat.ordProj_dvd n p.1
    have hpow_le : p.1 ^ (n.factorization p.1) ≤ Q :=
      (Nat.le_of_dvd (by omega) hpow_dvd).trans hn_Icc.2
    have hle_Q : n.factorization p.1 ≤ Q := by
      have h1 : n.factorization p.1 < 2 ^ (n.factorization p.1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (n.factorization p.1) ≤ p.1 ^ (n.factorization p.1) :=
        Nat.pow_le_pow_left hp_prime.two_le _
      omega
    exact Finset.mem_Icc.mpr ⟨hpos, hle_Q⟩
  have hrec_self : ∀ {n : ℕ}, n ≠ 0 → ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    intro n hn0
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
  have hφ_inj : ∀ n₁ ∈ (Finset.Icc 1 Q).filter (fun n ↦ rad n = q),
      ∀ n₂ ∈ (Finset.Icc 1 Q).filter (fun n ↦ rad n = q), φ n₁ = φ n₂ → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ hfeq
    have h1_pos : n₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1; omega
    have h2_pos : n₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1; omega
    rw [← hrec_self h1_pos, ← hrec_self h2_pos, hpf_eq n₁ hn₁, hpf_eq n₂ hn₂]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have := congr_fun hfeq ⟨p, hp⟩
    dsimp [φ] at this
    rw [this]
  have hφ_val : ∀ n ∈ (Finset.Icc 1 Q).filter (fun n ↦ rad n = q),
      ∏ p : q.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p) = (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
    have hrec : ∏ p ∈ q.primeFactors, p ^ (n.factorization p) = n := by
      rw [← hpf_eq n hn]
      exact hrec_self hn0
    have hprod_div :
        ∏ p : q.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p) =
          (1 : ℝ) / ∏ p : q.primeFactors, ((p.1 : ℝ) ^ (n.factorization p.1)) := by
      simp_rw [φ, one_div, inv_pow, Finset.prod_inv_distrib]
    rw [hprod_div]
    congr 1
    have hattach :
        (∏ p : q.primeFactors, (p.1 : ℝ) ^ (n.factorization p.1)) =
          ∏ p ∈ q.primeFactors, (p : ℝ) ^ (n.factorization p) :=
      Finset.prod_attach q.primeFactors (fun p ↦ (p : ℝ) ^ (n.factorization p))
    rw [hattach]
    have hcast :
        (∏ p ∈ q.primeFactors, (p : ℝ) ^ (n.factorization p)) =
          ((∏ p ∈ q.primeFactors, p ^ (n.factorization p) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hrec]
  have hsum_le_E :
      ∑ n ∈ (Finset.Icc 1 Q).filter (fun n ↦ rad n = q), (1 : ℝ) / (n : ℝ) ≤
        ∑ f ∈ E_set, ∏ p : q.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
    calc ∑ n ∈ (Finset.Icc 1 Q).filter (fun n ↦ rad n = q), (1 : ℝ) / (n : ℝ)
        = ∑ n ∈ (Finset.Icc 1 Q).filter (fun n ↦ rad n = q),
            ∏ p : q.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p) :=
          Finset.sum_congr rfl fun n hn ↦ (hφ_val n hn).symm
      _ = ∑ f ∈ ((Finset.Icc 1 Q).filter (fun n ↦ rad n = q)).image φ,
            ∏ p : q.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p) :=
          (Finset.sum_image
            (f := fun f : q.primeFactors → ℕ ↦ ∏ p : q.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p))
            hφ_inj).symm
      _ ≤ ∑ f ∈ E_set, ∏ p : q.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro f hf
            rcases Finset.mem_image.mp hf with ⟨n, hn, rfl⟩
            exact hφ_maps n hn
          · intro f _ _
            exact Finset.prod_nonneg fun p _ ↦ pow_nonneg (by positivity) _
  have hprod_le_tot :
      ∏ p ∈ q.primeFactors, (∑ k ∈ Finset.Icc 1 Q, ((1 : ℝ) / (p : ℝ)) ^ k) ≤
        (1 : ℝ) / (q.totient : ℝ) := by
    rw [totient_eq_prod_primeFactors_of_squarefree hq1 hq_sq, one_div, ← Finset.prod_inv_distrib]
    have hstep : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        ∏ p ∈ s, (∑ k ∈ Finset.Icc 1 Q, ((1 : ℝ) / (p : ℝ)) ^ k) ≤
          ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; simp
      | cons p s hps ihs =>
        intro hs
        rw [Finset.prod_cons, Finset.prod_cons]
        have hp_prime : p.Prime := hs p (Finset.mem_cons_self p s)
        have h1 : ∑ k ∈ Finset.Icc 1 Q, ((1 : ℝ) / (p : ℝ)) ^ k ≤ ((p : ℝ) - 1)⁻¹ := by
          simpa [one_div] using geom_sum_prime_le p Q hp_prime
        have h2 := ihs fun r hr ↦ hs r (Finset.mem_cons_of_mem hr)
        have hnn1 : 0 ≤ ∑ k ∈ Finset.Icc 1 Q, ((1 : ℝ) / (p : ℝ)) ^ k :=
          Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by positivity) _
        have hnn2 : 0 ≤ ∏ r ∈ s, ((r : ℝ) - 1)⁻¹ :=
          Finset.prod_nonneg fun r hr ↦ by
            have hrp := hs r (Finset.mem_cons_of_mem hr)
            have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrp.two_le
            exact inv_nonneg.mpr (by linarith)
        exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by positivity) _)
          (by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
            exact inv_nonneg.mpr (by linarith))
    exact hstep q.primeFactors fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  rw [← hprod_expand] at hsum_le_E
  exact hsum_le_E.trans hprod_le_tot

/-- **Large-sieve Brun–Titchmarsh bound for primes `> Q` in `(M, M + N]`**:
for all `M, N : ℕ` and `Q ≥ 1`,
`|{p ∈ (M, M + N] : p prime, p > Q}| ≤ (Q² + π N) / log(Q + 1)`. -/
theorem brun_titchmarsh_large_sieve_gt (M N Q : ℕ) (hQ : 1 ≤ Q) :
    (((Finset.Icc (M + 1) (M + N)).filter (fun n ↦ Nat.Prime n ∧ Q < n)).card : ℝ) ≤
      ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) / Real.log ((Q : ℝ) + 1) := by
  let A := (Finset.Icc (M + 1) (M + N)).filter (fun n ↦ Nat.Prime n ∧ Q < n)
  have hA_sub : A ⊆ Finset.Icc (M + 1) (M + N) := Finset.filter_subset _ _
  have hω : ∀ p ∈ (Finset.Icc 2 Q).filter Nat.Prime,
      1 < p ∧ 1 ≤ ((Finset.range p).filter (fun r ↦ ∀ n ∈ A, n % p ≠ r)).card := by
    intro p hp
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hp_le_Q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    refine ⟨hp_prime.one_lt, ?_⟩
    have h0_mem : 0 ∈ (Finset.range p).filter (fun r ↦ ∀ n ∈ A, n % p ≠ r) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_prime.pos, ?_⟩
      intro n hn hmod
      have hn' := (Finset.mem_filter.mp hn).2
      have hpdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have heq : p = n := (Nat.prime_dvd_prime_iff_eq hp_prime hn'.1).mp hpdvd
      omega
    exact Finset.one_le_card.mpr ⟨0, h0_mem⟩
  have hsieve := arithmetic_large_sieve_squarefree M N Q hQ A hA_sub (fun _ ↦ 1) hω
  have hdenom_eq :
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ q.primeFactors, ((1 : ℝ) / ((p : ℝ) - 1)) =
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / (q.totient : ℝ) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_mem := Finset.mem_filter.mp hq
    rw [totient_eq_prod_primeFactors_of_squarefree (Finset.mem_Icc.mp hq_mem.1).1 hq_mem.2,
      one_div, ← Finset.prod_inv_distrib]
    simp [one_div]
  simp only [Nat.cast_one] at hsieve
  rw [hdenom_eq] at hsieve
  have hlog_pos : 0 < Real.log ((Q : ℝ) + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith
  have hlog_le : Real.log ((Q : ℝ) + 1) ≤
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / (q.totient : ℝ) :=
    (log_add_one_le_harmonic Q).trans (harmonic_le_sum_squarefree_inv_totient Q)
  have hnum_nn : 0 ≤ (Q : ℝ) ^ 2 + Real.pi * (N : ℝ) :=
    add_nonneg (sq_nonneg _) (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg N))
  exact hsieve.trans (div_le_div_of_nonneg_left hnum_nn hlog_pos hlog_le)

/-- **Large-sieve Brun–Titchmarsh upper bound on primes in intervals `(M, M + N]`**:
for all `M, N : ℕ` and `Q ≥ 1`,
`π(M + N) - π(M) ≤ Q + (Q² + π N) / log(Q + 1)`. -/
theorem brun_titchmarsh_large_sieve (M N Q : ℕ) (hQ : 1 ≤ Q) :
    (((Finset.Icc (M + 1) (M + N)).filter Nat.Prime).card : ℝ) ≤
      (Q : ℝ) + ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) / Real.log ((Q : ℝ) + 1) := by
  let P := (Finset.Icc (M + 1) (M + N)).filter Nat.Prime
  let P_le := P.filter (· ≤ Q)
  let P_gt := P.filter (fun n ↦ ¬ n ≤ Q)
  have hcard : P.card = P_le.card + P_gt.card := by
    have hunion : P_le ∪ P_gt = P := by
      ext n; simp only [P_le, P_gt, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint P_le P_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hle_Q : P_le.card ≤ Q := by
    have hsub : P_le ⊆ Finset.Icc 1 Q := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hprime := (Finset.mem_filter.mp hn'.1).2
      exact Finset.mem_Icc.mpr ⟨hprime.one_le, hn'.2⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hgt_eq : P_gt = (Finset.Icc (M + 1) (M + N)).filter (fun n ↦ Nat.Prime n ∧ Q < n) := by
    ext n
    simp only [P_gt, P, Finset.mem_filter, not_le, and_assoc]
  have hgt_bound := brun_titchmarsh_large_sieve_gt M N Q hQ
  rw [← hgt_eq] at hgt_bound
  have hle_R : (P_le.card : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hle_Q
  have hcard_R : (P.card : ℝ) = (P_le.card : ℝ) + (P_gt.card : ℝ) := by exact_mod_cast hcard
  linarith

/-- **Twin-primes Large Sieve upper bound**: for any `M, N : ℕ` and `Q ≥ 1`, let `ω₂(2) = 1`
and `ω₂(p) = 2` for `p ≠ 2`. The number of twin-prime pairs `(n, n + 2)` with `n ∈ (M, M + N]`
and `n > Q` satisfies the squarefree large-sieve bound with `ω₂`. -/
theorem twin_primes_large_sieve (M N Q : ℕ) (hQ : 1 ≤ Q) :
    let ω₂ : ℕ → ℕ := fun p ↦ if p = 2 then 1 else 2
    (((Finset.Icc (M + 1) (M + N)).filter
      (fun n ↦ Nat.Prime n ∧ Nat.Prime (n + 2) ∧ Q < n)).card : ℝ) ≤
      ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) /
        (∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
          ∏ p ∈ q.primeFactors, (ω₂ p : ℝ) / ((p : ℝ) - (ω₂ p : ℝ))) := by
  intro ω₂
  let A := (Finset.Icc (M + 1) (M + N)).filter
    (fun n ↦ Nat.Prime n ∧ Nat.Prime (n + 2) ∧ Q < n)
  refine arithmetic_large_sieve_squarefree M N Q hQ A (Finset.filter_subset _ _) ω₂ ?_
  intro p hp
  have hp_prime := (Finset.mem_filter.mp hp).2
  have hp_le_Q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  by_cases hp2 : p = 2
  · subst hp2
    simp only [ω₂, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    have h0_mem : 0 ∈ (Finset.range 2).filter (fun r ↦ ∀ n ∈ A, n % 2 ≠ r) := by
      refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
      intro n hn hmod
      have hn' := (Finset.mem_filter.mp hn).2
      have h2dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have heq : 2 = n := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hn'.1).mp h2dvd
      omega
    exact Finset.one_le_card.mpr ⟨0, h0_mem⟩
  · have hp_ge3 : 3 ≤ p := by
      have := hp_prime.two_le; omega
    simp only [ω₂, hp2, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    have h0_mem : 0 ∈ (Finset.range p).filter (fun r ↦ ∀ n ∈ A, n % p ≠ r) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      intro n hn hmod
      have hn' := (Finset.mem_filter.mp hn).2
      have hpdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have heq : p = n := (Nat.prime_dvd_prime_iff_eq hp_prime hn'.1).mp hpdvd
      omega
    have hm2_mem : p - 2 ∈ (Finset.range p).filter (fun r ↦ ∀ n ∈ A, n % p ≠ r) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      intro n hn hmod
      have hn' := (Finset.mem_filter.mp hn).2
      have hmod2 : (n + 2) % p = 0 := by
        rw [Nat.add_mod, hmod]
        have : p - 2 + 2 = p := by omega
        rw [Nat.mod_eq_of_lt (by omega : 2 < p), this, Nat.mod_self]
      have hpdvd : p ∣ n + 2 := Nat.dvd_of_mod_eq_zero hmod2
      have heq : p = n + 2 := (Nat.prime_dvd_prime_iff_eq hp_prime hn'.2.1).mp hpdvd
      omega
    have hsub : ({0, p - 2} : Finset ℕ) ⊆
        (Finset.range p).filter (fun r ↦ ∀ n ∈ A, n % p ≠ r) := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact h0_mem
      · rw [Finset.mem_singleton.mp hr']; exact hm2_mem
    have hcard2 : ({0, p - 2} : Finset ℕ).card = 2 :=
      Finset.card_pair (by omega)
    exact hcard2 ▸ Finset.card_le_card hsub

end SovietLean.Linnik1941
