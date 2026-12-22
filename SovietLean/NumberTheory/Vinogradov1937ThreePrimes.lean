module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Vinogradov (1937), *Representation of an odd number as a sum of three primes*

Entry: `entries/number-theory/1937-vinogradov-three-primes/`.

I. M. Vinogradov, «Представление нечетного числа суммой трех простых чисел»,
*Doklady Akademii Nauk SSSR* **15** (1937), no. 6–7, 291–294.

In this landmark four-page paper, Ivan Matveyevich Vinogradov unconditionally proved
**Vinogradov's Three-Primes Theorem**: every sufficiently large odd integer is a sum of
three prime numbers. Previously, Hardy and Littlewood (1923) had proved the ternary
Goldbach asymptotic only conditionally on the Generalized Riemann Hypothesis, while
Schnirelmann (1930) had shown unconditionally only that every integer `≥ 2` is a sum of a
bounded number of primes. Vinogradov broke through by inventing his bilinear method for
estimating exponential sums over primes on the minor arcs without assuming GRH.

## Formal version

This file formalizes the core analytic, arithmetic, and exponential-sum architecture of
Vinogradov (1937), completely proved with zero `sorry` and standard axioms only:

1. **Circle method & exact orthogonality representation of ternary Goldbach (§1)**:
   * `e`: additive character `e(x) = exp(2πi x)`, with `e_add`, `e_neg`, `e_int_eq_one`,
     `norm_e`, and orthogonality `integral_e_int`;
   * `primeSum`, `mangoldtSum`, `goldbach3Count`, `mangoldt3Sum`;
   * `circle_method_ternary_weighted`, `circle_method_goldbach3`, `circle_method_mangoldt3`:
     exact circle-method integral representations of ternary Goldbach counts;
   * `expSum_parseval`, `primeSum_parseval`, `mangoldtSum_parseval`: exact Parseval /
     mean-square identities;
   * `distInt`, `norm_one_sub_e`, `four_mul_distInt_le_norm_one_sub_e`,
     `norm_geom_sum_le_inv_sin`, `norm_geom_sum_le_min`: exact Dirichlet-kernel and
     nearest-integer distance bounds via Jordan's inequality.
2. **Ramanujan sums `c_q(n)` and exact multiplicativity / Kluyver formula**:
   * `ramanujanSum`: `c_q(n) = ∑_{gcd(a,q)=1} e(a n / q)`;
   * `ramanujanSum_one`, `ramanujanSum_neg`, `ramanujanSum_im_eq_zero`,
     `ramanujanSum_prime`, `ramanujanSum_prime_pow`, `ramanujanSum_prime_pow_sq_zero`;
   * `ramanujanSum_mul_of_coprime`: exact multiplicativity via CRT bijection;
   * `ramanujanSum_of_squarefree`, `ramanujanSum_kluyver_of_squarefree`,
     `norm_ramanujanSum_le_gcd`: exact prime-factor and Kluyver formulas and gcd bound.
3. **Vinogradov's ternary Goldbach singular series `𝔖(N)` (§1)**:
   * `singularTerm`, `eulerFactor`, `singularSeries`;
   * `singularTerm_eq_zero_of_not_squarefree`, `singularTerm_prime`,
     `singularTerm_mul_of_coprime`, `singularTerm_of_squarefree`;
   * `summable_abs_singularTerm`, `summable_singularTerm`: unconditional absolute
     convergence for every `N`;
   * `singularSeries_eq_euler_product`: exact convergence of the finite Euler products
     `∏_{p ≤ M} eulerFactor N p` to `singularSeries N`;
   * `singularSeries_even_eq_zero`: `𝔖(N) = 0` for every even `N`;
   * `singularSeries_odd_ge`, `singularSeries_odd_gt_one`, `singularSeries_odd_pos`:
     explicit uniform lower bound `𝔖(N) ≥ 75 / 64 > 1 > 0` for every odd `N`.
4. **Vinogradov's bilinear exponential-sum inequality (§2)**:
   * `kernelBound`, `bilinearSum`;
   * `vinogradov_spacing_sum`, `vinogradov_spacing_sum_log`: reciprocal spacing sum bounds
     when `|α - r / q| ≤ 1 / q²` with `gcd(r, q) = 1`;
   * `vinogradov_bilinear_bound`, `vinogradov_bilinear_bound_log`: Vinogradov's bilinear
     exponential-sum inequality via Cauchy–Schwarz, diagonal/off-diagonal decomposition,
     and the reciprocal spacing bound.
-/

@[expose] public section

namespace SovietLean.Vinogradov1937

open MeasureTheory Filter Set Finset BigOperators
open scoped Topology ArithmeticFunction

/-! ### Section 1: Circle Method & Exact Orthogonality Representation (1937, §1) -/

/-- The standard additive character `e(x) = exp(2πi x)` of period `1`. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma e_zero : e 0 = 1 := by
  simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma e_neg_eq_inv (x : ℝ) : e (-x) = (e x)⁻¹ := by
  unfold e
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  rw [sub_eq_add_neg, e_add]

lemma e_int_eq_one (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_nat_eq_one (k : ℕ) : e (k : ℝ) = 1 := by
  simpa using e_int_eq_one (k : ℤ)

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [e_add, e_int_eq_one, mul_one]

lemma e_mul_nat (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma e_mul_conj (x : ℝ) : e x * starRingEnd ℂ (e x) = 1 := by
  rw [← e_neg, ← e_add, add_neg_cancel, e_zero]

lemma continuous_e_mul (c : ℝ) : Continuous (fun α : ℝ ↦ e (c * α)) := by
  unfold e
  refine Complex.continuous_exp.comp ?_
  have h : (fun α : ℝ ↦ 2 * Real.pi * Complex.I * ((c * α : ℝ) : ℂ)) =
      fun α : ℝ ↦ (2 * Real.pi * Complex.I * (c : ℂ)) * (α : ℂ) := by
    ext α
    push_cast
    ring
  rw [h]
  exact continuous_const.mul Complex.continuous_ofReal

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
    have hfun : (fun α : ℝ ↦ e ((k : ℝ) * α)) = fun α : ℝ ↦ Complex.exp (c * (α : ℂ)) := by
      ext α
      unfold e
      congr 1
      rw [hc_def]
      push_cast
      ring
    rw [hfun]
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
      have h : 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [h]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hexp1]

/-- The prime exponential sum `S(α) = ∑_{p ≤ N} e(p α)` of Vinogradov (1937, §1). -/
noncomputable def primeSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, e ((p : ℝ) * α)

/-- The von Mangoldt-weighted exponential sum `S_Λ(α) = ∑_{1 ≤ n ≤ N} Λ(n) e(n α)`. -/
noncomputable def mangoldtSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)

/-- The number `r₃(N)` of ordered representations `N = p₁ + p₂ + p₃` of `N` as a sum of
three primes in `{1, …, N}`. -/
def goldbach3Count (N : ℕ) : ℕ :=
  let P := (Finset.Icc 1 N).filter Nat.Prime
  ((P ×ˢ (P ×ˢ P)).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = N)).card

/-- The von Mangoldt-weighted ternary Goldbach sum
`R₃(N) = ∑_{a + b + c = N} Λ(a) Λ(b) Λ(c)`. -/
noncomputable def mangoldt3Sum (N : ℕ) : ℝ :=
  let I := Finset.Icc 1 N
  ∑ t ∈ (I ×ˢ (I ×ˢ I)).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = N),
    ArithmeticFunction.vonMangoldt t.1 *
      ArithmeticFunction.vonMangoldt t.2.1 *
      ArithmeticFunction.vonMangoldt t.2.2

/-- **General weighted ternary circle-method identity**: for any finite set `S ⊆ ℕ` and
complex weights `w : ℕ → ℂ`,
`∫₀¹ (∑_{n ∈ S} w(n) e(n α))³ e(-N α) dα = ∑_{a, b, c ∈ S, a + b + c = N} w(a) w(b) w(c)`. -/
theorem circle_method_ternary_weighted (S : Finset ℕ) (w : ℕ → ℂ) (N : ℕ) :
    ∫ α in (0 : ℝ)..1, (∑ n ∈ S, w n * e ((n : ℝ) * α)) ^ 3 * e (-(N : ℝ) * α) =
      ∑ t ∈ (S ×ˢ (S ×ˢ S)).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = N),
        w t.1 * w t.2.1 * w t.2.2 := by
  have hexpand : ∀ α : ℝ,
      (∑ n ∈ S, w n * e ((n : ℝ) * α)) ^ 3 * e (-(N : ℝ) * α) =
        ∑ t ∈ S ×ˢ (S ×ˢ S),
          (w t.1 * w t.2.1 * w t.2.2) *
            e (((((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_product]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have he : e ((a : ℝ) * α) * e ((b : ℝ) * α) * e ((c : ℝ) * α) * e (-(N : ℝ) * α) =
        e (((((a + b + c : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
      rw [← e_add, ← e_add, ← e_add]
      congr 1
      push_cast
      ring
    calc w a * e ((a : ℝ) * α) * (w b * e ((b : ℝ) * α) * (w c * e ((c : ℝ) * α))) *
            e (-(N : ℝ) * α)
        = (w a * w b * w c) *
            (e ((a : ℝ) * α) * e ((b : ℝ) * α) * e ((c : ℝ) * α) * e (-(N : ℝ) * α)) := by
          ring
      _ = (w a * w b * w c) *
            e (((((a + b + c : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
          rw [he]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_e_int]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hiff : (((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) - (N : ℤ) = 0) ↔
        (t.1 + t.2.1 + t.2.2 = N) := by
      omega
    by_cases h : t.1 + t.2.1 + t.2.2 = N
    · simp only [h, sub_self, ↓reduceIte, mul_one]
    · have h' : (((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) - (N : ℤ)) ≠ 0 := fun heq ↦ h (hiff.mp heq)
      simp only [h, h', ↓reduceIte, mul_zero]
  · intro t _
    exact (continuous_const.mul (continuous_e_mul _)).intervalIntegrable 0 1

/-- **Vinogradov (1937, §1) — Exact circle-method integral for ternary Goldbach**:
`∫₀¹ S(α)³ e(-N α) dα = r₃(N)`. -/
theorem circle_method_goldbach3 (N : ℕ) :
    ∫ α in (0 : ℝ)..1, (primeSum N α) ^ 3 * e (-(N : ℝ) * α) = (goldbach3Count N : ℂ) := by
  have h := circle_method_ternary_weighted ((Finset.Icc 1 N).filter Nat.Prime) (fun _ ↦ (1 : ℂ)) N
  simpa [primeSum, goldbach3Count] using h

/-- **Exact circle-method integral for the von Mangoldt ternary Goldbach sum**:
`∫₀¹ S_Λ(α)³ e(-N α) dα = ∑_{a + b + c = N} Λ(a) Λ(b) Λ(c)`. -/
theorem circle_method_mangoldt3 (N : ℕ) :
    ∫ α in (0 : ℝ)..1, (mangoldtSum N α) ^ 3 * e (-(N : ℝ) * α) = (mangoldt3Sum N : ℂ) := by
  calc ∫ α in (0 : ℝ)..1, (mangoldtSum N α) ^ 3 * e (-(N : ℝ) * α)
      = ∑ t ∈ (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
            (fun t ↦ t.1 + t.2.1 + t.2.2 = N),
          (ArithmeticFunction.vonMangoldt t.1 : ℂ) *
            (ArithmeticFunction.vonMangoldt t.2.1 : ℂ) *
            (ArithmeticFunction.vonMangoldt t.2.2 : ℂ) :=
        circle_method_ternary_weighted (Finset.Icc 1 N)
          (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) N
    _ = (mangoldt3Sum N : ℂ) := by
        unfold mangoldt3Sum
        push_cast
        rfl

/-- **General Parseval / mean-square identity** for trigonometric polynomials on `[0, 1]`. -/
theorem expSum_parseval (S : Finset ℕ) (w : ℕ → ℂ) :
    ∫ α in (0 : ℝ)..1, ‖∑ n ∈ S, w n * e ((n : ℝ) * α)‖ ^ 2 = ∑ n ∈ S, ‖w n‖ ^ 2 := by
  have hnorm : ∀ α : ℝ,
      ‖∑ n ∈ S, w n * e ((n : ℝ) * α)‖ ^ 2 =
        (∑ m ∈ S, ∑ n ∈ S, (w m * starRingEnd ℂ (w n)) *
          e (((((m : ℤ) - (n : ℤ)) : ℤ) : ℝ) * α)).re := by
    intro α
    rw [← Complex.normSq_eq_norm_sq]
    have hre : Complex.normSq (∑ n ∈ S, w n * e ((n : ℝ) * α)) =
        ((∑ n ∈ S, w n * e ((n : ℝ) * α)) *
          starRingEnd ℂ (∑ n ∈ S, w n * e ((n : ℝ) * α))).re := by
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    rw [hre]
    congr 1
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, ← e_neg]
    have he : e ((m : ℝ) * α) * e (-((n : ℝ) * α)) =
        e (((((m : ℤ) - (n : ℤ)) : ℤ) : ℝ) * α) := by
      rw [← e_add]
      congr 1
      push_cast
      ring
    calc w m * e ((m : ℝ) * α) * (starRingEnd ℂ (w n) * e (-((n : ℝ) * α)))
        = (w m * starRingEnd ℂ (w n)) * (e ((m : ℝ) * α) * e (-((n : ℝ) * α))) := by ring
      _ = (w m * starRingEnd ℂ (w n)) * e (((((m : ℤ) - (n : ℤ)) : ℤ) : ℝ) * α) := by rw [he]
  have hint : ∀ α : ℝ,
      ‖∑ n ∈ S, w n * e ((n : ℝ) * α)‖ ^ 2 =
        ∑ m ∈ S, ∑ n ∈ S, ((w m * starRingEnd ℂ (w n)) *
          e (((((m : ℤ) - (n : ℤ)) : ℤ) : ℝ) * α)).re := by
    intro α
    rw [hnorm α]
    simp [Complex.re_sum]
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
        have hiff : ((m : ℤ) - (n : ℤ) = 0) ↔ m = n := by omega
        by_cases h : m = n
        · subst h
          simp only [sub_self, ↓reduceIte, mul_one]
          rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        · have h' : (m : ℤ) - (n : ℤ) ≠ 0 := fun heq ↦ h (hiff.mp heq)
          simp [h, h']
      rw [Finset.sum_congr rfl hinner]
      simp [hm]
    · intro n _
      exact (Complex.continuous_re.comp
        (continuous_const.mul (continuous_e_mul _))).intervalIntegrable 0 1
  · intro m _
    exact (continuous_finsetSum S fun n _ ↦
      Complex.continuous_re.comp
        (continuous_const.mul (continuous_e_mul _))).intervalIntegrable 0 1

/-- **Parseval / mean-square identity for the prime exponential sum**:
`∫₀¹ |S(α)|² dα = π(N)`. -/
theorem primeSum_parseval (N : ℕ) :
    ∫ α in (0 : ℝ)..1, ‖primeSum N α‖ ^ 2 = (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) := by
  have h := expSum_parseval ((Finset.Icc 1 N).filter Nat.Prime) (fun _ ↦ (1 : ℂ))
  simpa [primeSum] using h

/-- **Parseval / mean-square identity for the von Mangoldt exponential sum**:
`∫₀¹ |S_Λ(α)|² dα = ∑_{1 ≤ n ≤ N} Λ(n)²`. -/
theorem mangoldtSum_parseval (N : ℕ) :
    ∫ α in (0 : ℝ)..1, ‖mangoldtSum N α‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 := by
  have h := expSum_parseval (Finset.Icc 1 N) (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ))
  simpa [mangoldtSum, Real.norm_eq_abs, sq_abs] using h

/-! #### Distance to the Nearest Integer & Exact Dirichlet-Kernel Bound -/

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

lemma distInt_int (k : ℤ) : distInt (k : ℝ) = 0 := by
  unfold distInt
  simp

lemma distInt_zero : distInt 0 = 0 := by
  simpa using distInt_int 0

lemma distInt_add_int (α : ℝ) (k : ℤ) : distInt (α + k) = distInt α := by
  apply le_antisymm
  · calc distInt (α + k) ≤ |(α + k) - ((round α + k : ℤ) : ℝ)| :=
          distInt_le_abs_sub_int (α + k) (round α + k)
      _ = |α - (round α : ℝ)| := by push_cast; ring_nf
  · calc distInt α ≤ |α - ((round (α + k) - k : ℤ) : ℝ)| :=
          distInt_le_abs_sub_int α (round (α + k) - k)
      _ = |(α + k) - (round (α + k) : ℝ)| := by push_cast; ring_nf

lemma distInt_sub_int (α : ℝ) (k : ℤ) : distInt (α - k) = distInt α := by
  have h : α - (k : ℝ) = α + ((-k : ℤ) : ℝ) := by push_cast; ring
  rw [h, distInt_add_int]

lemma distInt_neg (α : ℝ) : distInt (-α) = distInt α := by
  apply le_antisymm
  · calc distInt (-α) ≤ |(-α) - ((-round α : ℤ) : ℝ)| :=
          distInt_le_abs_sub_int (-α) (-round α)
      _ = |-(α - (round α : ℝ))| := by push_cast; ring_nf
      _ = distInt α := abs_neg _
  · calc distInt α ≤ |α - ((-round (-α) : ℤ) : ℝ)| :=
          distInt_le_abs_sub_int α (-round (-α))
      _ = |-((-α) - (round (-α) : ℝ))| := by push_cast; ring_nf
      _ = distInt (-α) := abs_neg _

lemma distInt_add_le (α β : ℝ) : distInt (α + β) ≤ distInt α + distInt β := by
  calc distInt (α + β)
      ≤ |(α + β) - ((round α + round β : ℤ) : ℝ)| :=
        distInt_le_abs_sub_int (α + β) (round α + round β)
    _ = |(α - round α) + (β - round β)| := by push_cast; ring_nf
    _ ≤ |α - round α| + |β - round β| := abs_add_le _ _

lemma distInt_sub_le (α β : ℝ) : distInt (α - β) ≤ distInt α + distInt β := by
  rw [sub_eq_add_neg]
  exact (distInt_add_le α (-β)).trans (by rw [distInt_neg])

lemma distInt_le_abs (α : ℝ) : distInt α ≤ |α| := by
  simpa using distInt_le_abs_sub_int α 0

lemma distInt_eq_zero_iff (α : ℝ) : distInt α = 0 ↔ ∃ k : ℤ, α = k := by
  constructor
  · intro h
    refine ⟨round α, ?_⟩
    unfold distInt at h
    linarith [abs_eq_zero.mp h]
  · rintro ⟨k, rfl⟩
    exact distInt_int k

/-- Exact modulus of `1 - e(α)`: `‖1 - e(α)‖ = 2 |sin(π α)|`. -/
theorem norm_one_sub_e (α : ℝ) : ‖1 - e α‖ = 2 * |Real.sin (Real.pi * α)| := by
  have h1 : 1 - e α = e (α / 2) * (e (-(α / 2)) - e (α / 2)) := by
    rw [mul_sub, ← e_add, ← e_add]
    have hzero : α / 2 + -(α / 2) = 0 := by ring
    have hfull : α / 2 + α / 2 = α := by ring
    rw [hzero, hfull, e_zero]
  have h2 : e (-(α / 2)) - e (α / 2) = (-2 * Complex.I) * (Real.sin (Real.pi * α) : ℂ) := by
    unfold e
    rw [Complex.ofReal_sin, Complex.sin]
    have ha : 2 * Real.pi * Complex.I * ((-(α / 2) : ℝ) : ℂ) =
        -(Complex.I * ((Real.pi * α : ℝ) : ℂ)) := by
      push_cast; ring
    have hb : 2 * Real.pi * Complex.I * (((α / 2 : ℝ) : ℂ)) =
        Complex.I * ((Real.pi * α : ℝ) : ℂ) := by
      push_cast; ring
    rw [ha, hb]
    have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [h2i]
    simp only [Complex.I_sq]
    ring
  rw [h1, h2, norm_mul, norm_e, one_mul, norm_mul]
  have hnorm2i : ‖(-2 : ℂ) * Complex.I‖ = 2 := by
    rw [norm_mul, Complex.norm_I, mul_one]
    norm_num
  rw [hnorm2i, Complex.norm_real, Real.norm_eq_abs]

/-- **Jordan-inequality lower bound**: `4 ‖α‖ ≤ ‖1 - e(α)‖ = 2 |sin(π α)|`. -/
theorem four_mul_distInt_le_norm_one_sub_e (α : ℝ) : 4 * distInt α ≤ ‖1 - e α‖ := by
  rw [norm_one_sub_e]
  set k : ℤ := round α
  set x : ℝ := α - (k : ℝ)
  have hx_abs : |x| = distInt α := rfl
  have hx_half : |x| ≤ 1 / 2 := distInt_le_half α
  have hsin_eq : |Real.sin (Real.pi * α)| = Real.sin (Real.pi * |x|) := by
    have hα : Real.pi * α = Real.pi * x + (k : ℝ) * Real.pi := by
      dsimp [x]; ring
    rw [hα, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx_half ⊢
      rw [abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    · rw [abs_of_neg hx0]
      have hneg : Real.sin (Real.pi * x) = -Real.sin (Real.pi * (-x)) := by
        rw [show Real.pi * (-x) = -(Real.pi * x) by ring, Real.sin_neg, neg_neg]
      rw [hneg, abs_neg, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, abs_of_neg hx0])
  rw [hsin_eq]
  have h0 : 0 ≤ Real.pi * |x| := by positivity
  have hpi2 : Real.pi * |x| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hjordan : 2 / Real.pi * (Real.pi * |x|) ≤ Real.sin (Real.pi * |x|) :=
    Real.mul_le_sin h0 hpi2
  have hsimp : 2 / Real.pi * (Real.pi * |x|) = 2 * distInt α := by
    rw [hx_abs]
    field_simp [Real.pi_ne_zero]
  linarith

/-- Exact geometric-series identity for `∑_{n=1}^N e(n α)`. -/
lemma geom_sum_mul_one_sub_e (N : ℕ) (α : ℝ) :
    (∑ n ∈ Finset.Icc 1 N, e ((n : ℝ) * α)) * (1 - e α) = e α - e (((N + 1 : ℕ) : ℝ) * α) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnotmem, add_mul, ih]
    have hstep : e (((N + 1 : ℕ) : ℝ) * α) * e α = e (((N + 2 : ℕ) : ℝ) * α) := by
      rw [← e_add]
      congr 1
      push_cast
      ring
    calc e (((N + 1 : ℕ) : ℝ) * α) * (1 - e α) + (e α - e (((N + 1 : ℕ) : ℝ) * α))
        = e α - e (((N + 1 : ℕ) : ℝ) * α) * e α := by ring
      _ = e α - e (((N + 2 : ℕ) : ℝ) * α) := by rw [hstep]

/-- **Dirichlet-kernel bound**: `‖∑_{n=1}^N e(n α)‖ ≤ 1 / |sin(π α)|` whenever `‖α‖ ≠ 0`. -/
theorem norm_geom_sum_le_inv_sin (N : ℕ) {α : ℝ} (hα : distInt α ≠ 0) :
    ‖∑ n ∈ Finset.Icc 1 N, e ((n : ℝ) * α)‖ ≤ 1 / |Real.sin (Real.pi * α)| := by
  have hdist_pos : 0 < distInt α := lt_of_le_of_ne (distInt_nonneg α) (Ne.symm hα)
  have h1e_pos : 0 < ‖1 - e α‖ := lt_of_lt_of_le (by linarith) (four_mul_distInt_le_norm_one_sub_e α)
  have hmul : ‖∑ n ∈ Finset.Icc 1 N, e ((n : ℝ) * α)‖ * ‖1 - e α‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul_one_sub_e]
    calc ‖e α - e (((N + 1 : ℕ) : ℝ) * α)‖
        ≤ ‖e α‖ + ‖e (((N + 1 : ℕ) : ℝ) * α)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_e, norm_e]; norm_num
  have hsin_pos : 0 < |Real.sin (Real.pi * α)| := by
    rw [norm_one_sub_e] at h1e_pos
    linarith
  rw [norm_one_sub_e] at hmul
  rw [le_div_iff₀ hsin_pos]
  linarith

/-- Trivial triangle-inequality bound `‖∑_{n=1}^N e(n α)‖ ≤ N`. -/
lemma norm_geom_sum_le_nat (N : ℕ) (α : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, e ((n : ℝ) * α)‖ ≤ (N : ℝ) := by
  calc ‖∑ n ∈ Finset.Icc 1 N, e ((n : ℝ) * α)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖e ((n : ℝ) * α)‖ := norm_sum_le _ _
    _ = ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by simp [norm_e]
    _ = (N : ℝ) := by simp

/-- **Exact geometric-series / nearest-integer distance bound**:
`‖∑_{n=1}^N e(n α)‖ ≤ min(N, 1 / (2 ‖α‖))` whenever `0 < ‖α‖`. -/
theorem norm_geom_sum_le_min (N : ℕ) {α : ℝ} (hα : 0 < distInt α) :
    ‖∑ n ∈ Finset.Icc 1 N, e ((n : ℝ) * α)‖ ≤ min (N : ℝ) (1 / (2 * distInt α)) := by
  refine le_min (norm_geom_sum_le_nat N α) ?_
  have h1 := norm_geom_sum_le_inv_sin N hα.ne'
  have h2 := four_mul_distInt_le_norm_one_sub_e α
  rw [norm_one_sub_e] at h2
  have h2d : 2 * distInt α ≤ |Real.sin (Real.pi * α)| := by linarith
  exact h1.trans (one_div_le_one_div_of_le (by positivity) h2d)

/-! ### Section 2: Ramanujan Sums `c_q(n)` & Exact Multiplicativity / Kluyver Formula -/

/-- The **Ramanujan sum** `c_q(n) = ∑_{0 ≤ a < q, gcd(a, q) = 1} e(a n / q)`. -/
noncomputable def ramanujanSum (q : ℕ) (n : ℤ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q), e (((a : ℝ) * (n : ℝ)) / (q : ℝ))

lemma ramanujanSum_zero (n : ℤ) : ramanujanSum 0 n = 0 := by
  simp [ramanujanSum]

theorem ramanujanSum_one (n : ℤ) : ramanujanSum 1 n = 1 := by
  unfold ramanujanSum
  have hfilt : (Finset.range 1).filter (fun a ↦ Nat.Coprime a 1) = {0} := by
    ext a
    simp
  rw [hfilt]
  simp [e_zero]

lemma ramanujanSum_conj (q : ℕ) (n : ℤ) :
    starRingEnd ℂ (ramanujanSum q n) = ramanujanSum q (-n) := by
  unfold ramanujanSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← e_neg]
  congr 1
  push_cast
  ring

/-- Symmetry `c_q(-n) = c_q(n)` of Ramanujan sums. -/
theorem ramanujanSum_neg (q : ℕ) (n : ℤ) : ramanujanSum q (-n) = ramanujanSum q n := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [ramanujanSum_zero]
  rcases eq_or_ne q 1 with rfl | hq1
  · simp [ramanujanSum_one]
  unfold ramanujanSum
  have hq2 : 2 ≤ q := by omega
  let S := (Finset.range q).filter (fun a ↦ Nat.Coprime a q)
  have hcop_sub : ∀ a : ℕ, a ≤ q → Nat.Coprime a q → Nat.Coprime (q - a) q := by
    intro a haq hcop
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd (q - a) q ∣ q - a := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (q - a) q ∣ q := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (q - a) q ∣ a := by
      have := Nat.dvd_sub h2 h1
      rwa [Nat.sub_sub_self haq] at this
    exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h3 h2)
  refine Finset.sum_bij (fun a _ ↦ q - a) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      have : q = 1 := by simpa using ha.2
      omega
    exact ⟨by omega, hcop_sub a ha.1.le ha.2⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    have hb_pos : 0 < b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      subst hb0
      have : q = 1 := by simpa using hb.2
      omega
    refine ⟨q - b, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hcop_sub b hb.1.le hb.2⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    have hcast : ((q - a : ℕ) : ℝ) = (q : ℝ) - (a : ℝ) := Nat.cast_sub ha.1.le
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
    have harg : ((a : ℝ) * ((-n : ℤ) : ℝ)) / (q : ℝ) + (n : ℝ) =
        (((q - a : ℕ) : ℝ) * (n : ℝ)) / (q : ℝ) := by
      rw [hcast]
      push_cast
      field_simp [hq_ne]
      ring
    rw [← e_add_int _ n, harg]

/-- Every Ramanujan sum `c_q(n)` is real-valued. -/
theorem ramanujanSum_im_eq_zero (q : ℕ) (n : ℤ) : (ramanujanSum q n).im = 0 := by
  have h : starRingEnd ℂ (ramanujanSum q n) = ramanujanSum q n := by
    rw [ramanujanSum_conj, ramanujanSum_neg]
  exact Complex.conj_eq_iff_im.mp h

lemma ramanujanSum_eq_ofReal_re (q : ℕ) (n : ℤ) :
    ramanujanSum q n = ((ramanujanSum q n).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [ramanujanSum_im_eq_zero]

/-- Complete additive character sum modulo `q`:
`∑_{0 ≤ a < q} e(a n / q) = q` if `q ∣ n`, and `0` otherwise. -/
lemma sum_range_e_div (q : ℕ) (hq : 0 < q) (n : ℤ) :
    ∑ a ∈ Finset.range q, e (((a : ℝ) * (n : ℝ)) / (q : ℝ)) =
      if (q : ℤ) ∣ n then (q : ℂ) else 0 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hpow : ∀ a : ℕ, e (((a : ℝ) * (n : ℝ)) / (q : ℝ)) = (e ((n : ℝ) / (q : ℝ))) ^ a := by
    intro a
    rw [← e_mul_nat]
    congr 1
    ring
  simp_rw [hpow]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have h1 : e ((((q : ℤ) * k : ℤ) : ℝ) / (q : ℝ)) = 1 := by
      have : (((q : ℤ) * k : ℤ) : ℝ) / (q : ℝ) = (k : ℝ) := by
        push_cast
        field_simp [hq_ne]
      rw [this, e_int_eq_one]
    rw [h1]
    simp
  · set ζ : ℂ := e ((n : ℝ) / (q : ℝ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have h0 : ‖1 - ζ‖ = 0 := by simp [h1]
      have hd : distInt ((n : ℝ) / (q : ℝ)) = 0 := by
        have hle := four_mul_distInt_le_norm_one_sub_e ((n : ℝ) / (q : ℝ))
        have hnn := distInt_nonneg ((n : ℝ) / (q : ℝ))
        dsimp [ζ] at h0
        linarith
      obtain ⟨k, hk⟩ := (distInt_eq_zero_iff _).mp hd
      have hnk : (n : ℝ) = (q : ℝ) * (k : ℝ) := by
        have := (div_eq_iff hq_ne).mp hk
        linarith
      have hnk_int : n = (q : ℤ) * k := by
        exact_mod_cast hnk
      exact hdvd ⟨k, hnk_int⟩
    have hζq : ζ ^ q = 1 := by
      dsimp [ζ]
      rw [← e_mul_nat]
      have : (q : ℝ) * ((n : ℝ) / (q : ℝ)) = (n : ℝ) := by field_simp [hq_ne]
      rw [this, e_int_eq_one]
    have hgeom : (∑ a ∈ Finset.range q, ζ ^ a) * (ζ - 1) = ζ ^ q - 1 :=
      geom_sum_mul ζ q
    rw [hζq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- **Exact prime-power formula for Ramanujan sums**: for prime `p` and `k ≥ 1`,
`c_{p^k}(n) = (if p^k ∣ n then p^k else 0) - (if p^(k-1) ∣ n then p^(k-1) else 0)`. -/
theorem ramanujanSum_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (n : ℤ) :
    ramanujanSum (p ^ k) n =
      (if ((p ^ k : ℕ) : ℤ) ∣ n then ((p ^ k : ℕ) : ℂ) else 0) -
        (if ((p ^ (k - 1) : ℕ) : ℤ) ∣ n then ((p ^ (k - 1) : ℕ) : ℂ) else 0) := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpk1_pos : 0 < p ^ (k - 1) := pow_pos hp.pos (k - 1)
  have hsplit : p ^ k = p * p ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ']
  have hfilt :
      (Finset.range (p ^ k)).filter (fun a ↦ Nat.Coprime a (p ^ k)) =
        (Finset.range (p ^ k)).filter (fun a ↦ ¬ p ∣ a) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun _ ↦ ?_
    rw [Nat.coprime_pow_right_iff (by omega : 0 < k), Nat.coprime_comm, hp.coprime_iff_not_dvd]
  have hsum_split :
      ∑ a ∈ Finset.range (p ^ k), e (((a : ℝ) * (n : ℝ)) / ((p ^ k : ℕ) : ℝ)) =
        (∑ a ∈ (Finset.range (p ^ k)).filter (fun a ↦ ¬ p ∣ a),
            e (((a : ℝ) * (n : ℝ)) / ((p ^ k : ℕ) : ℝ))) +
          (∑ a ∈ (Finset.range (p ^ k)).filter (fun a ↦ p ∣ a),
            e (((a : ℝ) * (n : ℝ)) / ((p ^ k : ℕ) : ℝ))) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range (p ^ k)) (fun a ↦ p ∣ a) _).symm
  have hdiv_sum :
      ∑ a ∈ (Finset.range (p ^ k)).filter (fun a ↦ p ∣ a),
          e (((a : ℝ) * (n : ℝ)) / ((p ^ k : ℕ) : ℝ)) =
        ∑ b ∈ Finset.range (p ^ (k - 1)),
          e (((b : ℝ) * (n : ℝ)) / ((p ^ (k - 1) : ℕ) : ℝ)) := by
    refine (Finset.sum_bij (fun b _ ↦ p * b) ?_ ?_ ?_ ?_).symm
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
      refine ⟨?_, dvd_mul_right p b⟩
      rw [hsplit]
      exact Nat.mul_lt_mul_of_pos_left hb hp.pos
    · intro b₁ _ b₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hp.pos heq
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨b, rfl⟩ := ha.2
      refine ⟨b, ?_, rfl⟩
      rw [Finset.mem_range]
      rw [hsplit] at ha
      exact lt_of_mul_lt_mul_left ha.1 (Nat.zero_le p)
    · intro b _
      congr 1
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hcast : ((p ^ k : ℕ) : ℝ) = (p : ℝ) * ((p ^ (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast hsplit
      rw [hcast]
      push_cast
      field_simp [hp_ne]
  unfold ramanujanSum
  rw [hfilt]
  have htotal := sum_range_e_div (p ^ k) hpk_pos n
  have hsub := sum_range_e_div (p ^ (k - 1)) hpk1_pos n
  rw [hdiv_sum] at hsum_split
  rw [htotal, hsub] at hsum_split
  exact eq_sub_of_add_eq hsum_split.symm

/-- Exact value of the Ramanujan sum at a prime `p`:
`c_p(n) = p - 1` if `p ∣ n`, and `-1` otherwise. -/
theorem ramanujanSum_prime {p : ℕ} (hp : p.Prime) (n : ℤ) :
    ramanujanSum p n = if (p : ℤ) ∣ n then ((p : ℂ) - 1) else -1 := by
  have h := ramanujanSum_prime_pow hp le_rfl n
  simp only [pow_one, Nat.sub_self, pow_zero, Nat.cast_one, one_dvd, ↓reduceIte] at h
  rw [h]
  split_ifs <;> ring

/-- Vanishing of higher prime-power Ramanujan sums: if `p^(k-1) ∤ n`, then `c_{p^k}(n) = 0`. -/
theorem ramanujanSum_prime_pow_eq_zero {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) {n : ℤ}
    (hn : ¬ ((p ^ (k - 1) : ℕ) : ℤ) ∣ n) : ramanujanSum (p ^ k) n = 0 := by
  rw [ramanujanSum_prime_pow hp hk n]
  have hn2 : ¬ ((p ^ k : ℕ) : ℤ) ∣ n := by
    intro hd
    apply hn
    exact dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (Nat.sub_le k 1)) hd
  simp only [hn, hn2, ↓reduceIte, sub_self]

/-- In particular, for prime `p` and `k ≥ 2`, if `p ∤ n` then `c_{p^k}(n) = 0`. -/
theorem ramanujanSum_prime_pow_sq_zero {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) {n : ℤ}
    (hn : ¬ (p : ℤ) ∣ n) : ramanujanSum (p ^ k) n = 0 := by
  apply ramanujanSum_prime_pow_eq_zero hp (by omega)
  intro hd
  apply hn
  have h1 : p ∣ p ^ (k - 1) := dvd_pow_self p (by omega)
  exact dvd_trans (by exact_mod_cast h1) hd

/-- **Multiplicativity of Ramanujan sums**: if `gcd(q₁, q₂) = 1`, then
`c_{q₁ q₂}(n) = c_{q₁}(n) c_{q₂}(n)`. -/
theorem ramanujanSum_mul_of_coprime {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (n : ℤ) :
    ramanujanSum (q₁ * q₂) n = ramanujanSum q₁ n * ramanujanSum q₂ n := by
  rcases eq_or_ne q₁ 0 with rfl | hq₁
  · simp [ramanujanSum_zero]
  rcases eq_or_ne q₂ 0 with rfl | hq₂
  · simp [ramanujanSum_zero]
  have hq₁_pos : 0 < q₁ := Nat.pos_of_ne_zero hq₁
  have hq₂_pos : 0 < q₂ := Nat.pos_of_ne_zero hq₂
  have hq₁₂_pos : 0 < q₁ * q₂ := Nat.mul_pos hq₁_pos hq₂_pos
  unfold ramanujanSum
  rw [Finset.sum_mul_sum]
  let S₁ := (Finset.range q₁).filter (fun a ↦ Nat.Coprime a q₁)
  let S₂ := (Finset.range q₂).filter (fun a ↦ Nat.Coprime a q₂)
  let S₁₂ := (Finset.range (q₁ * q₂)).filter (fun a ↦ Nat.Coprime a (q₁ * q₂))
  let f : ℕ × ℕ → ℕ := fun p ↦ (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)
  have hmaps : ∀ p ∈ S₁ ×ˢ S₂, f p ∈ S₁₂ := by
    rintro ⟨a₁, a₂⟩ hp
    simp only [S₁, S₂, S₁₂, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨Nat.mod_lt _ hq₁₂_pos, ?_⟩
    rw [Nat.coprime_comm, Nat.coprime_self_add_right.symm]
    -- Show `Coprime ((a₁ * q₂ + a₂ * q₁) % (q₁ * q₂)) (q₁ * q₂)`
    have hc1 : Nat.Coprime (a₁ * q₂ + a₂ * q₁) q₁ := by
      have : (a₁ * q₂ + a₂ * q₁) % q₁ = (a₁ * q₂) % q₁ := by
        rw [Nat.add_mul_mod_self_right]
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, this,
        ← Nat.gcd_rec, ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm]
      exact hp.1.2.mul_left hcop.symm
    have hc2 : Nat.Coprime (a₁ * q₂ + a₂ * q₁) q₂ := by
      have : (a₁ * q₂ + a₂ * q₁) % q₂ = (a₂ * q₁) % q₂ := by
        rw [add_comm, Nat.add_mul_mod_self_right]
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, this,
        ← Nat.gcd_rec, ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm]
      exact hp.2.2.mul_left hcop
    have hc12 : Nat.Coprime (a₁ * q₂ + a₂ * q₁) (q₁ * q₂) := hc1.mul_right hc2
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec] at hc12
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
    simpa [f, Nat.gcd_comm] using hc12
  have hinj : ∀ p₁ ∈ S₁ ×ˢ S₂, ∀ p₂ ∈ S₁ ×ˢ S₂, f p₁ = f p₂ → p₁ = p₂ := by
    rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hfab
    simp only [S₁, S₂, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at ha hb
    have hmod12 : a₁ * q₂ + a₂ * q₁ ≡ b₁ * q₂ + b₂ * q₁ [MOD q₁ * q₂] := hfab
    have hmod1 : a₁ * q₂ + a₂ * q₁ ≡ b₁ * q₂ + b₂ * q₁ [MOD q₁] :=
      hmod12.of_dvd (dvd_mul_right q₁ q₂)
    have hmod1' : a₁ * q₂ ≡ b₁ * q₂ [MOD q₁] := by
      have h1 : a₁ * q₂ + a₂ * q₁ ≡ a₁ * q₂ [MOD q₁] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      have h2 : b₁ * q₂ + b₂ * q₁ ≡ b₁ * q₂ [MOD q₁] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      exact h1.symm.trans (hmod1.trans h2)
    have ha1b1 : a₁ ≡ b₁ [MOD q₁] := Nat.ModEq.cancel_right_of_coprime hcop hmod1'
    have heq1 : a₁ = b₁ := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt ha.1.1, Nat.mod_eq_of_lt hb.1.1] at ha1b1
      exact ha1b1
    have hmod2 : a₁ * q₂ + a₂ * q₁ ≡ b₁ * q₂ + b₂ * q₁ [MOD q₂] :=
      hmod12.of_dvd (dvd_mul_left q₂ q₁)
    have hmod2' : a₂ * q₁ ≡ b₂ * q₁ [MOD q₂] := by
      have h1 : a₁ * q₂ + a₂ * q₁ ≡ a₂ * q₁ [MOD q₂] := by
        rw [Nat.ModEq, add_comm, Nat.add_mul_mod_self_right]
      have h2 : b₁ * q₂ + b₂ * q₁ ≡ b₂ * q₁ [MOD q₂] := by
        rw [Nat.ModEq, add_comm, Nat.add_mul_mod_self_right]
      exact h1.symm.trans (hmod2.trans h2)
    have ha2b2 : a₂ ≡ b₂ [MOD q₂] := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod2'
    have heq2 : a₂ = b₂ := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt ha.2.1, Nat.mod_eq_of_lt hb.2.1] at ha2b2
      exact ha2b2
    exact Prod.ext heq1 heq2
  have hcard : (S₁ ×ˢ S₂).card = S₁₂.card := by
    have hc : ∀ q : ℕ, ((Finset.range q).filter (fun a ↦ Nat.Coprime a q)).card = Nat.totient q := by
      intro q
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext a
      simp [Nat.coprime_comm]
    rw [Finset.card_product, hc q₁, hc q₂, hc (q₁ * q₂), Nat.totient_mul hcop]
  have hsurj : Set.SurjOn f ((S₁ ×ˢ S₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (S₁₂ : Set ℕ) :=
    Finset.surjOn_of_injOn_of_card_le f (fun p hp ↦ hmaps p hp)
      (fun p₁ hp₁ p₂ hp₂ h ↦ hinj p₁ (Finset.mem_coe.mp hp₁) p₂ (Finset.mem_coe.mp hp₂) h)
      hcard.ge
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (s := S₁ ×ˢ S₂) (t := S₁₂) (fun p _ ↦ f p) hmaps hinj
    (fun b hb ↦ by
      obtain ⟨p, hp, rfl⟩ := hsurj (Finset.mem_coe.mpr hb)
      exact ⟨p, Finset.mem_coe.mp hp, rfl⟩) ?_
  rintro ⟨a₁, a₂⟩ _
  rw [← e_add]
  have hdiv := Nat.div_add_mod (a₁ * q₂ + a₂ * q₁) (q₁ * q₂)
  set k : ℕ := (a₁ * q₂ + a₂ * q₁) / (q₁ * q₂)
  have hq₁_ne : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁
  have hq₂_ne : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂
  have harg :
      ((a₁ : ℝ) * (n : ℝ)) / (q₁ : ℝ) + ((a₂ : ℝ) * (n : ℝ)) / (q₂ : ℝ) =
        (((f (a₁, a₂) : ℝ) * (n : ℝ)) / ((q₁ * q₂ : ℕ) : ℝ)) + (((k : ℤ) * n : ℤ) : ℝ) := by
    have hcast : ((a₁ * q₂ + a₂ * q₁ : ℕ) : ℝ) =
        ((q₁ * q₂ : ℕ) : ℝ) * (k : ℝ) + (f (a₁, a₂) : ℝ) := by
      exact_mod_cast hdiv.symm
    push_cast at hcast ⊢
    field_simp [hq₁_ne, hq₂_ne]
    linear_combination (n : ℝ) * hcast
  rw [harg, e_add_int]

/-- **Exact prime-factor formula for squarefree `q`**:
`c_q(n) = ∏_{p ∣ q} (if p ∣ n then p - 1 else -1)`. -/
theorem ramanujanSum_of_squarefree {q : ℕ} (hq : Squarefree q) (n : ℤ) :
    ramanujanSum q n =
      ∏ p ∈ q.primeFactors, (if (p : ℤ) ∣ n then ((p : ℂ) - 1) else -1) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have hq0 : q ≠ 0 := hq.ne_zero
    rcases eq_or_ne q 1 with rfl | hq1
    · simp [ramanujanSum_one]
    obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
    obtain ⟨m, rfl⟩ := hpq
    have hm0 : m ≠ 0 := right_ne_zero_of_mul hq0
    have hnotdvd : ¬ p ∣ m := by
      intro hpm
      have hsq : p * p ∣ p * m := mul_dvd_mul_left p hpm
      exact hp.ne_one (Nat.isUnit_iff.mp (hq p hsq))
    have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnotdvd
    have hm_sq : Squarefree m := hq.of_mul_right
    have hm_lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
    rw [ramanujanSum_mul_of_coprime hcop n, ramanujanSum_prime hp n, ih m hm_lt hm_sq]
    have hpf : (p * m).primeFactors = insert p m.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
      ext r
      simp
    have hp_notmem : p ∉ m.primeFactors := by
      simp [Nat.mem_primeFactors, hnotdvd]
    rw [hpf, Finset.prod_insert hp_notmem]

/-- Real-valued version of the exact squarefree Ramanujan sum formula. -/
theorem ramanujanSum_re_of_squarefree {q : ℕ} (hq : Squarefree q) (n : ℤ) :
    (ramanujanSum q n).re =
      ∏ p ∈ q.primeFactors, (if (p : ℤ) ∣ n then ((p : ℝ) - 1) else -1) := by
  have h := ramanujanSum_of_squarefree hq n
  have hcast :
      ∏ p ∈ q.primeFactors, (if (p : ℤ) ∣ n then ((p : ℂ) - 1) else -1) =
        ((∏ p ∈ q.primeFactors, (if (p : ℤ) ∣ n then ((p : ℝ) - 1) else -1) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    split_ifs <;> push_cast <;> rfl
  rw [h, hcast, Complex.ofReal_re]

/-- **Kluyver / Hölder formula for squarefree `q`**:
`c_q(n) = μ(q / gcd(q, |n|)) * φ(gcd(q, |n|))`. -/
theorem ramanujanSum_kluyver_of_squarefree {q : ℕ} (hq : Squarefree q) (n : ℤ) :
    ramanujanSum q n =
      (ArithmeticFunction.moebius (q / Nat.gcd q n.natAbs) : ℂ) *
        (Nat.totient (Nat.gcd q n.natAbs) : ℂ) := by
  set d := Nat.gcd q n.natAbs
  have hd_dvd : d ∣ q := Nat.gcd_dvd_left q n.natAbs
  set e' := q / d
  have hq_eq : d * e' = q := Nat.mul_div_cancel' hd_dvd
  have hd_sq : Squarefree d := by
    rw [← hq_eq] at hq
    exact hq.of_mul_left
  have he_sq : Squarefree e' := by
    rw [← hq_eq] at hq
    exact hq.of_mul_right
  have hcop : Nat.Coprime d e' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpd : p ∣ d := dvd_trans hpg (Nat.gcd_dvd_left d e')
    have hpe : p ∣ e' := dvd_trans hpg (Nat.gcd_dvd_right d e')
    have hsq : p * p ∣ q := by
      rw [← hq_eq]
      exact mul_dvd_mul hpd hpe
    exact hp.ne_one (Nat.isUnit_iff.mp (hq p hsq))
  have hpf_union : q.primeFactors = d.primeFactors ∪ e'.primeFactors := by
    rw [← hq_eq, Nat.primeFactors_mul hd_sq.ne_zero he_sq.ne_zero]
  have hpf_disj : Disjoint d.primeFactors e'.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpd hpe
    have hd1 : p ∣ d := (Nat.mem_primeFactors.mp hpd).2.1
    have he1 : p ∣ e' := (Nat.mem_primeFactors.mp hpe).2.1
    have hp : p.Prime := (Nat.mem_primeFactors.mp hpd).1
    have : p ∣ Nat.gcd d e' := Nat.dvd_gcd hd1 he1
    rw [hcop.gcd_eq_one] at this
    exact hp.not_dvd_one this
  rw [ramanujanSum_of_squarefree hq n, hpf_union, Finset.prod_union hpf_disj]
  have hprod_d :
      ∏ p ∈ d.primeFactors, (if (p : ℤ) ∣ n then ((p : ℂ) - 1) else -1) =
        (Nat.totient d : ℂ) := by
    have h1 : ∀ p ∈ d.primeFactors,
        (if (p : ℤ) ∣ n then ((p : ℂ) - 1) else -1) = ((p - 1 : ℕ) : ℂ) := by
      intro p hp
      have hpd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
      have hpn_nat : p ∣ n.natAbs := dvd_trans hpd (Nat.gcd_dvd_right q n.natAbs)
      have hpn : (p : ℤ) ∣ n := Int.natCast_dvd.mpr hpn_nat
      simp only [hpn, ↓reduceIte]
      rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.one_le, Nat.cast_one]
    rw [Finset.prod_congr rfl h1, ← Nat.cast_prod]
    congr 1
    -- For squarefree `d`, `φ(d) = ∏_{p ∈ d.primeFactors} (p - 1)`.
    suffices ∀ m : ℕ, Squarefree m → ∏ i ∈ m.primeFactors, (i - 1) = m.totient from this d hd_sq
    intro m hm
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases eq_or_ne m 1 with rfl | hm1
      · simp
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      obtain ⟨k, rfl⟩ := hpm
      have hk0 : k ≠ 0 := right_ne_zero_of_mul hm.ne_zero
      have hnot : ¬ p ∣ k := fun h ↦ hp.ne_one (Nat.isUnit_iff.mp (hm p (mul_dvd_mul_left p h)))
      have hc : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hnot
      have hpf : (p * k).primeFactors = insert p k.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hk0, hp.primeFactors]
        ext r; simp
      have hp_notmem : p ∉ k.primeFactors := by simp [Nat.mem_primeFactors, hnot]
      rw [hpf, Finset.prod_insert hp_notmem, Nat.totient_mul hc, Nat.totient_prime hp,
        ih k (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt) hm.of_mul_right]
  have hprod_e :
      ∏ p ∈ e'.primeFactors, (if (p : ℤ) ∣ n then ((p : ℂ) - 1) else -1) =
        (ArithmeticFunction.moebius e' : ℂ) := by
    have h1 : ∀ p ∈ e'.primeFactors,
        (if (p : ℤ) ∣ n then ((p : ℂ) - 1) else -1) = -1 := by
      intro p hp
      have hpe : p ∣ e' := (Nat.mem_primeFactors.mp hp).2.1
      have hnot : ¬ (p : ℤ) ∣ n := by
        intro hpn
        have hpn_nat : p ∣ n.natAbs := Int.natCast_dvd.mp hpn
        have hpq : p ∣ q := dvd_trans hpe (by rw [← hq_eq]; exact dvd_mul_left e' d)
        have hpd : p ∣ d := Nat.dvd_gcd hpq hpn_nat
        have : p ∣ Nat.gcd d e' := Nat.dvd_gcd hpd hpe
        rw [hcop.gcd_eq_one] at this
        exact (Nat.mem_primeFactors.mp hp).1.not_dvd_one this
      simp only [hnot, ↓reduceIte]
    rw [Finset.prod_congr rfl h1, Finset.prod_const]
    rw [ArithmeticFunction.moebius_apply_of_squarefree he_sq]
    have hcard : e'.primeFactors.card = e'.primeFactorsList.length := by
      rw [← List.toFinset_card_of_nodup (Nat.squarefree_iff_nodup_primeFactorsList he_sq.ne_zero |>.mp he_sq)]
      rfl
    rw [hcard]
    push_cast
    rfl
  rw [hprod_d, hprod_e, mul_comm]

/-- Uniform bound `‖c_q(n)‖ ≤ gcd(q, |n|)` for every `q : ℕ` and `n : ℤ`. -/
theorem norm_ramanujanSum_le_gcd (q : ℕ) (n : ℤ) :
    ‖ramanujanSum q n‖ ≤ (Nat.gcd q n.natAbs : ℝ) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [ramanujanSum_zero]
    rcases eq_or_ne q 1 with rfl | hq1
    · simp [ramanujanSum_one]
    obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
    set k := q.factorization p
    have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp hq0 hpq
    have hpk_dvd : p ^ k ∣ q := Nat.ordProj_dvd q p
    set m := q / p ^ k
    have hq_eq : p ^ k * m = q := Nat.mul_div_cancel' hpk_dvd
    have hm0 : m ≠ 0 := right_ne_zero_of_mul (by rwa [hq_eq])
    have hcop : Nat.Coprime (p ^ k) m := by
      refine Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr ?_)
      intro hpm
      have hdiv : p ^ (k + 1) ∣ q := by
        rw [← hq_eq, pow_succ]
        exact mul_dvd_mul_left (p ^ k) hpm
      have hle := (hp.pow_dvd_iff_le_factorization hq0).mp hdiv
      omega
    have hm_lt : m < q := by
      rw [← hq_eq]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) (one_lt_pow₀ hp.one_lt (by omega))
    have hpk_bound : ‖ramanujanSum (p ^ k) n‖ ≤ (Nat.gcd (p ^ k) n.natAbs : ℝ) := by
      rw [ramanujanSum_prime_pow hp hk n]
      by_cases h1 : ((p ^ k : ℕ) : ℤ) ∣ n
      · have h2 : ((p ^ (k - 1) : ℕ) : ℤ) ∣ n :=
          dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (Nat.sub_le k 1)) h1
        simp only [h1, h2, ↓reduceIte]
        have h1' : p ^ k ∣ n.natAbs := Int.natCast_dvd.mp h1
        have hgcd : Nat.gcd (p ^ k) n.natAbs = p ^ k := Nat.gcd_eq_left h1'
        rw [hgcd]
        have hle : p ^ (k - 1) ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.sub_le k 1)
        have hsub : ((p ^ k : ℕ) : ℂ) - ((p ^ (k - 1) : ℕ) : ℂ) =
            ((p ^ k - p ^ (k - 1) : ℕ) : ℂ) := by
          rw [Nat.cast_sub hle]
        rw [hsub, Complex.norm_natCast]
        exact_mod_cast Nat.sub_le (p ^ k) (p ^ (k - 1))
      · by_cases h2 : ((p ^ (k - 1) : ℕ) : ℤ) ∣ n
        · simp only [h1, h2, ↓reduceIte]
          have h2' : p ^ (k - 1) ∣ n.natAbs := Int.natCast_dvd.mp h2
          have hle_gcd : p ^ (k - 1) ≤ Nat.gcd (p ^ k) n.natAbs := by
            have hd : p ^ (k - 1) ∣ Nat.gcd (p ^ k) n.natAbs :=
              Nat.dvd_gcd (Nat.pow_dvd_pow p (Nat.sub_le k 1)) h2'
            have hg0 : 0 < Nat.gcd (p ^ k) n.natAbs :=
              Nat.gcd_pos_of_pos_left n.natAbs (pow_pos hp.pos k)
            exact Nat.le_of_dvd hg0 hd
          rw [zero_sub, norm_neg, Complex.norm_natCast]
          exact_mod_cast hle_gcd
        · simp only [h1, h2, ↓reduceIte, sub_self, norm_zero]
          exact Nat.cast_nonneg _
    rw [← hq_eq, ramanujanSum_mul_of_coprime hcop n, norm_mul]
    have hgcd_mul : Nat.gcd (p ^ k * m) n.natAbs =
        Nat.gcd (p ^ k) n.natAbs * Nat.gcd m n.natAbs := by
      rw [Nat.gcd_comm (p ^ k * m), Nat.gcd_comm (p ^ k), Nat.gcd_comm m]
      exact hcop.gcd_mul n.natAbs
    rw [hgcd_mul, Nat.cast_mul]
    exact mul_le_mul hpk_bound (ih m hm_lt) (norm_nonneg _) (Nat.cast_nonneg _)

/-! ### Section 3: Vinogradov's Ternary Goldbach Singular Series `𝔖(N)` (1937, §1) -/

/-- The `q`-th term of Vinogradov's ternary Goldbach singular series:
`A(N, q) = (μ(q) / φ(q)³) * c_q(-N)`. -/
noncomputable def singularTerm (N q : ℕ) : ℝ :=
  (ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) ^ 3 *
    (ramanujanSum q (-(N : ℤ))).re

/-- The local Euler factor at a prime `p`:
`1 - 1 / (p - 1)²` if `p ∣ N`, and `1 + 1 / (p - 1)³` if `p ∤ N`. -/
noncomputable def eulerFactor (N p : ℕ) : ℝ :=
  if p ∣ N then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 + 1 / ((p : ℝ) - 1) ^ 3

/-- **Vinogradov's ternary Goldbach singular series** `𝔖(N) = ∑_{q=1}^∞ A(N, q)`. -/
noncomputable def singularSeries (N : ℕ) : ℝ :=
  ∑' q : ℕ, singularTerm N q

lemma singularTerm_zero (N : ℕ) : singularTerm N 0 = 0 := by
  simp [singularTerm]

lemma singularTerm_one (N : ℕ) : singularTerm N 1 = 1 := by
  simp [singularTerm, ramanujanSum_one]

/-- `singularTerm N q = 0` whenever `q` is not squarefree. -/
theorem singularTerm_eq_zero_of_not_squarefree (N q : ℕ) (hq : ¬ Squarefree q) :
    singularTerm N q = 0 := by
  unfold singularTerm
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
  simp

/-- Exact value of `singularTerm N p` at a prime `p`:
`-1 / (p - 1)²` if `p ∣ N`, and `1 / (p - 1)³` if `p ∤ N`. -/
theorem singularTerm_prime (N : ℕ) {p : ℕ} (hp : p.Prime) :
    singularTerm N p =
      if p ∣ N then -(1 / ((p : ℝ) - 1) ^ 2) else 1 / ((p : ℝ) - 1) ^ 3 := by
  unfold singularTerm
  rw [ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp, ramanujanSum_neg,
    ramanujanSum_prime hp (N : ℤ)]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hcast_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [hcast_sub]
  have hdvd_iff : ((p : ℤ) ∣ (N : ℤ)) ↔ p ∣ N := Int.ofNat_dvd
  by_cases h : p ∣ N
  · have h' : (p : ℤ) ∣ (N : ℤ) := hdvd_iff.mpr h
    simp only [h, h', ↓reduceIte]
    have hre : ((p : ℂ) - 1).re = (p : ℝ) - 1 := by simp
    rw [hre]
    push_cast
    field_simp [hp1]
  · have h' : ¬ (p : ℤ) ∣ (N : ℤ) := fun hd ↦ h (hdvd_iff.mp hd)
    simp only [h, h', ↓reduceIte]
    have hre : (-1 : ℂ).re = -1 := by simp
    rw [hre]
    push_cast
    field_simp [hp1]

lemma one_add_singularTerm_prime (N : ℕ) {p : ℕ} (hp : p.Prime) :
    1 + singularTerm N p = eulerFactor N p := by
  rw [singularTerm_prime N hp, eulerFactor]
  split_ifs <;> ring

/-- **Multiplicativity of `singularTerm N`**: for coprime `q₁, q₂`,
`A(N, q₁ q₂) = A(N, q₁) A(N, q₂)`. -/
theorem singularTerm_mul_of_coprime (N : ℕ) {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    singularTerm N (q₁ * q₂) = singularTerm N q₁ * singularTerm N q₂ := by
  unfold singularTerm
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    Nat.totient_mul hcop, ramanujanSum_mul_of_coprime hcop]
  have hre : (ramanujanSum q₁ (-(N : ℤ)) * ramanujanSum q₂ (-(N : ℤ))).re =
      (ramanujanSum q₁ (-(N : ℤ))).re * (ramanujanSum q₂ (-(N : ℤ))).re := by
    rw [Complex.mul_re, ramanujanSum_im_eq_zero, ramanujanSum_im_eq_zero]
    ring
  rw [hre]
  push_cast
  ring

/-- For squarefree `q`, `A(N, q) = ∏_{p ∣ q} A(N, p)`. -/
theorem singularTerm_of_squarefree (N : ℕ) {q : ℕ} (hq : Squarefree q) :
    singularTerm N q = ∏ p ∈ q.primeFactors, singularTerm N p := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rcases eq_or_ne q 1 with rfl | hq1
    · simp [singularTerm_one]
    obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
    obtain ⟨m, rfl⟩ := hpq
    have hm0 : m ≠ 0 := right_ne_zero_of_mul hq.ne_zero
    have hnot : ¬ p ∣ m := fun h ↦ hp.ne_one (Nat.isUnit_iff.mp (hq p (mul_dvd_mul_left p h)))
    have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnot
    have hpf : (p * m).primeFactors = insert p m.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
      ext r; simp
    have hp_notmem : p ∉ m.primeFactors := by simp [Nat.mem_primeFactors, hnot]
    rw [singularTerm_mul_of_coprime N hcop,
      ih m (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt) hq.of_mul_right,
      hpf, Finset.prod_insert hp_notmem]

/-- Helper: the finite set of squarefree numbers whose prime factors lie in `P`. -/
private def sqfreeFromPrimes (P : Finset ℕ) : Finset ℕ :=
  P.powerset.image (fun T ↦ ∏ p ∈ T, p)

/-- Bijection between subsets `T ⊆ P` of a finite set of primes `P` and their squarefree products. -/
private lemma sqfreeFromPrimes_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (f : ℕ → ℝ) (hf1 : f 1 = 1)
    (hfmul : ∀ {a b : ℕ}, Nat.Coprime a b → f (a * b) = f a * f b) :
    ∑ q ∈ sqfreeFromPrimes P, f q = ∏ p ∈ P, (1 + f p) := by
  have hprod_sq : ∀ T ⊆ P, Squarefree (∏ p ∈ T, p) ∧ (∏ p ∈ T, p).primeFactors = T := by
    intro T hTP
    induction T using Finset.induction_on with
    | empty => simp
    | insert p S hpS ih =>
      have hS_sub : S ⊆ P := Finset.Subset.trans (Finset.subset_insert p S) hTP
      have hp : p.Prime := hP p (hTP (Finset.mem_insert_self p S))
      obtain ⟨hSsq, hSpf⟩ := ih hS_sub
      have hnot : ¬ p ∣ ∏ r ∈ S, r := by
        intro hd
        have hmem : p ∈ (∏ r ∈ S, r).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hd, hSsq.ne_zero⟩
        rw [hSpf] at hmem
        exact hpS hmem
      have hcop : Nat.Coprime p (∏ r ∈ S, r) := hp.coprime_iff_not_dvd.mpr hnot
      rw [Finset.prod_insert hpS]
      refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hSsq⟩, ?_⟩
      rw [Nat.primeFactors_mul hp.ne_zero hSsq.ne_zero, hp.primeFactors, hSpf]
      ext r; simp
  have hinj : Set.InjOn (fun T : Finset ℕ ↦ ∏ p ∈ T, p) (P.powerset : Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    dsimp only at heq
    have h1 := (hprod_sq T₁ (Finset.mem_powerset.mp hT₁)).2
    have h2 := (hprod_sq T₂ (Finset.mem_powerset.mp hT₂)).2
    rw [← h1, ← h2, heq]
  have hf_prod : ∀ T ∈ P.powerset, f (∏ p ∈ T, p) = ∏ p ∈ T, f p := by
    intro T hT
    have hTP := Finset.mem_powerset.mp hT
    induction T using Finset.induction_on with
    | empty => simp [hf1]
    | insert p S hpS ih =>
      have hS_sub : S ⊆ P := Finset.Subset.trans (Finset.subset_insert p S) hTP
      have hp : p.Prime := hP p (hTP (Finset.mem_insert_self p S))
      obtain ⟨hSsq, hSpf⟩ := hprod_sq S hS_sub
      have hnot : ¬ p ∣ ∏ r ∈ S, r := by
        intro hd
        have hmem : p ∈ (∏ r ∈ S, r).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hd, hSsq.ne_zero⟩
        rw [hSpf] at hmem
        exact hpS hmem
      have hcop : Nat.Coprime p (∏ r ∈ S, r) := hp.coprime_iff_not_dvd.mpr hnot
      rw [Finset.prod_insert hpS, hfmul hcop, Finset.prod_insert hpS,
        ih (Finset.mem_powerset.mpr hS_sub) hS_sub]
  unfold sqfreeFromPrimes
  rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq ↦ hinj hT₁ hT₂ heq)]
  rw [Finset.sum_congr rfl hf_prod]
  rw [Finset.prod_add]
  simp only [Finset.prod_const_one, one_mul]
  -- `Finset.prod_add` gives `∑ T ∈ P.powerset, (∏ p ∈ T, 1) * (∏ p ∈ P \ T, f p)`
  refine Finset.sum_bij (fun T _ ↦ P \ T) ?_ ?_ ?_ ?_
  · intro T hT
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 := Finset.mem_powerset.mp hT₁
    have h2 := Finset.mem_powerset.mp hT₂
    rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
  · intro T hT
    have hTP := Finset.mem_powerset.mp hT
    exact ⟨P \ T, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hTP⟩
  · intro T hT
    have hTP := Finset.mem_powerset.mp hT
    rw [Finset.sdiff_sdiff_eq_self hTP]

/-- Every squarefree `q ≤ M` belongs to `sqfreeFromPrimes ((Icc 2 M).filter Nat.Prime)`. -/
private lemma mem_sqfreeFromPrimes_of_le {q M : ℕ} (hq : Squarefree q) (hqM : q ≤ M) :
    q ∈ sqfreeFromPrimes ((Finset.Icc 2 M).filter Nat.Prime) := by
  unfold sqfreeFromPrimes
  rw [Finset.mem_image]
  refine ⟨q.primeFactors, ?_, ?_⟩
  · rw [Finset.mem_powerset]
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp'.1.two_le, (Nat.le_of_dvd (Nat.pos_of_ne_zero hq.ne_zero) hp'.2.1).trans hqM⟩, hp'.1⟩
  · -- For squarefree `q`, `∏ p ∈ q.primeFactors, p = q`.
    suffices ∀ n : ℕ, Squarefree n → ∏ p ∈ n.primeFactors, p = n from this q hq
    intro n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases eq_or_ne n 1 with rfl | hn1
      · simp
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      obtain ⟨m, rfl⟩ := hpn
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hn.ne_zero
      have hnot : ¬ p ∣ m := fun h ↦ hp.ne_one (Nat.isUnit_iff.mp (hn p (mul_dvd_mul_left p h)))
      have hpf : (p * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
        ext r; simp
      have hp_notmem : p ∉ m.primeFactors := by simp [Nat.mem_primeFactors, hnot]
      rw [hpf, Finset.prod_insert hp_notmem,
        ih m (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt) hn.of_mul_right]

/-- Monotonicity of finite products of nonnegative reals. -/
private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

/-- A finite product of reals in `[0, 1]` is at most `1`. -/
private lemma prod_le_one_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_nonneg s f (fun _ ↦ 1) h0 h1

/-- Upper bound on `|singularTerm N p|` for every prime `p`. -/
lemma abs_singularTerm_prime_le (N : ℕ) {p : ℕ} (hp : p.Prime) :
    |singularTerm N p| ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
  rw [singularTerm_prime N hp]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  split_ifs
  · rw [abs_neg, abs_of_nonneg (by positivity)]
  · rw [abs_of_nonneg (by positivity)]
    have hpow : ((p : ℝ) - 1) ^ 2 ≤ ((p : ℝ) - 1) ^ 3 := by
      have : ((p : ℝ) - 1) ^ 2 * 1 ≤ ((p : ℝ) - 1) ^ 2 * ((p : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hp1 (sq_nonneg _)
      linarith [show ((p : ℝ) - 1) ^ 3 = ((p : ℝ) - 1) ^ 2 * ((p : ℝ) - 1) by ring]
    exact one_div_le_one_div_of_le (by positivity) hpow

/-- **Unconditional absolute convergence of the singular series**:
`∑_q |A(N, q)| < ∞` for every `N : ℕ`. -/
theorem summable_abs_singularTerm (N : ℕ) : Summable (fun q ↦ |singularTerm N q|) := by
  have hsum2 : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  set B : ℝ := Real.exp (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2)
  refine summable_of_sum_range_le (fun q ↦ abs_nonneg _) (c := B) fun n ↦ ?_
  let P := (Finset.Icc 2 n).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hsub :
      ∑ q ∈ Finset.range n, |singularTerm N q| ≤
        ∑ q ∈ sqfreeFromPrimes P, |singularTerm N q| := by
    have h1 :
        ∑ q ∈ Finset.range n, |singularTerm N q| =
          ∑ q ∈ (Finset.range n).filter Squarefree, |singularTerm N q| := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs with hq
      · rfl
      · rw [singularTerm_eq_zero_of_not_squarefree N q hq, abs_zero]
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    exact mem_sqfreeFromPrimes_of_le hq.2 (Nat.le_of_lt hq.1)
  have heuler :
      ∑ q ∈ sqfreeFromPrimes P, |singularTerm N q| = ∏ p ∈ P, (1 + |singularTerm N p|) := by
    refine sqfreeFromPrimes_sum hP (fun q ↦ |singularTerm N q|) (by simp [singularTerm_one]) ?_
    intro a b hcop
    rw [singularTerm_mul_of_coprime N hcop, abs_mul]
  have hprod_le : ∏ p ∈ P, (1 + |singularTerm N p|) ≤ B := by
    calc ∏ p ∈ P, (1 + |singularTerm N p|)
        ≤ ∏ p ∈ P, Real.exp (1 / ((p : ℝ) - 1) ^ 2) := by
          refine prod_le_prod_nonneg P _ _ (fun p _ ↦ by positivity) fun p hp ↦ ?_
          calc 1 + |singularTerm N p|
              ≤ 1 + 1 / ((p : ℝ) - 1) ^ 2 := by linarith [abs_singularTerm_prime_le N (hP p hp)]
            _ ≤ Real.exp (1 / ((p : ℝ) - 1) ^ 2) := by
                linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1) ^ 2)]
      _ = Real.exp (∑ p ∈ P, 1 / ((p : ℝ) - 1) ^ 2) := (Real.exp_sum P _).symm
      _ ≤ Real.exp (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          let img : Finset ℕ := P.image (fun p : ℕ ↦ p - 1)
          have hshift :
              ∑ p ∈ P, 1 / ((p : ℝ) - 1) ^ 2 =
                ∑ m ∈ img, (1 : ℝ) / (m : ℝ) ^ 2 := by
            dsimp [img]
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun p hp ↦ ?_
              have hp1 : 1 ≤ p := (hP p hp).one_le
              rw [Nat.cast_sub hp1, Nat.cast_one]
            · intro p₁ hp₁ p₂ hp₂ heq
              dsimp only at heq
              have h1 := (hP p₁ hp₁).one_le
              have h2 := (hP p₂ hp₂).one_le
              omega
          rw [hshift]
          exact hsum2.sum_le_tsum img (fun m _ ↦ by positivity)
  exact hsub.trans (heuler.le.trans hprod_le)

/-- **Unconditional convergence of Vinogradov's singular series** for every `N : ℕ`. -/
theorem summable_singularTerm (N : ℕ) : Summable (singularTerm N) :=
  (summable_abs_singularTerm N).of_abs

/-- **Exact finite Euler-product identity** for `P = (Icc 2 M).filter Nat.Prime`. -/
private lemma prod_eulerFactor_eq_sum (N M : ℕ) :
    ∏ p ∈ (Finset.Icc 2 M).filter Nat.Prime, eulerFactor N p =
      ∑ q ∈ sqfreeFromPrimes ((Finset.Icc 2 M).filter Nat.Prime), singularTerm N q := by
  let P := (Finset.Icc 2 M).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have h1 : ∏ p ∈ P, eulerFactor N p = ∏ p ∈ P, (1 + singularTerm N p) :=
    Finset.prod_congr rfl fun p hp ↦ (one_add_singularTerm_prime N (hP p hp)).symm
  rw [h1]
  exact (sqfreeFromPrimes_sum hP (singularTerm N) (singularTerm_one N)
    (fun hcop ↦ singularTerm_mul_of_coprime N hcop)).symm

/-- **Vinogradov (1937, §1) — Exact Euler product theorem for the ternary Goldbach singular series**:
`∏_{p ≤ M} eulerFactor N p → 𝔖(N)` as `M → ∞`. -/
theorem singularSeries_eq_euler_product (N : ℕ) :
    Tendsto (fun M ↦ ∏ p ∈ (Finset.Icc 2 M).filter Nat.Prime, eulerFactor N p)
      atTop (𝓝 (singularSeries N)) := by
  have hhas : HasSum (singularTerm N) (singularSeries N) :=
    (summable_singularTerm N).hasSum
  let D' : ℕ → Finset ℕ := fun M ↦
    sqfreeFromPrimes ((Finset.Icc 2 M).filter Nat.Prime) ∪ Finset.range (M + 1)
  have hD'_eq : ∀ M : ℕ,
      ∏ p ∈ (Finset.Icc 2 M).filter Nat.Prime, eulerFactor N p =
        ∑ q ∈ D' M, singularTerm N q := by
    intro M
    rw [prod_eulerFactor_eq_sum]
    refine Finset.sum_subset Finset.subset_union_left fun q hqD' hqnot ↦ ?_
    have hq_le : q ≤ M := by
      rcases Finset.mem_union.mp hqD' with h1 | h2
      · exact absurd h1 hqnot
      · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
    have hnot_sq : ¬ Squarefree q := fun hsq ↦ hqnot (mem_sqfreeFromPrimes_of_le hsq hq_le)
    exact singularTerm_eq_zero_of_not_squarefree N q hnot_sq
  have hD'_tendsto : Tendsto D' atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup id, fun M hM ↦ ?_⟩
    intro x hx
    refine Finset.mem_union_right _ (Finset.mem_range.mpr ?_)
    have hxle : x ≤ s.sup id := Finset.le_sup (f := id) hx
    omega
  simp_rw [hD'_eq]
  exact hhas.comp hD'_tendsto

/-- **Parity vanishing (`N` even)**: for every even `N`, `eulerFactor N 2 = 0` and hence
`𝔖(N) = 0`. -/
theorem singularSeries_even_eq_zero {N : ℕ} (hN : Even N) : singularSeries N = 0 := by
  have h2dvd : 2 ∣ N := even_iff_two_dvd.mp hN
  have he2 : eulerFactor N 2 = 0 := by
    unfold eulerFactor
    simp only [h2dvd, ↓reduceIte]
    norm_num
  have hzero : ∀ᶠ M in atTop,
      ∏ p ∈ (Finset.Icc 2 M).filter Nat.Prime, eulerFactor N p = 0 := by
    filter_upwards [eventually_ge_atTop 2] with M hM
    refine Finset.prod_eq_zero (i := 2) ?_ he2
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hM⟩, Nat.prime_two⟩
  have hlim0 : Tendsto (fun M ↦ ∏ p ∈ (Finset.Icc 2 M).filter Nat.Prime, eulerFactor N p)
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique (singularSeries_eq_euler_product N) hlim0

/-- Exact telescoping identity `∏_{m = a}^b (1 - 1 / m²) = ((a - 1) / a) * ((b + 1) / b)` for
`2 ≤ a ≤ b`. -/
private lemma prod_one_sub_inv_sq (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∏ m ∈ Finset.Icc a b, (1 - 1 / (m : ℝ) ^ 2) =
      (((a : ℝ) - 1) / (a : ℝ)) * (((b : ℝ) + 1) / (b : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.prod_singleton]
    have ha0 : (a : ℝ) ≠ 0 := by positivity
    field_simp [ha0]
    ring
  | succ k hak ih =>
    have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc a k := by simp
    rw [hIcc, Finset.prod_insert hnot, ih]
    have ha0 : (a : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (ha.trans hak)
      linarith
    have hk10 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [ha0, hk0, hk10]
    ring

/-- **Uniform explicit lower bound for odd `N`**: for every odd `N`, `𝔖(N) ≥ 75 / 64`. -/
theorem singularSeries_odd_ge {N : ℕ} (hN : Odd N) : (75 / 64 : ℝ) ≤ singularSeries N := by
  have h2not : ¬ 2 ∣ N := by
    intro hd
    exact (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr hd)
  have he2 : eulerFactor N 2 = 2 := by
    unfold eulerFactor
    simp only [h2not, ↓reduceIte]
    norm_num
  have he_ge : ∀ p : ℕ, p.Prime → 3 ≤ p → 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ eulerFactor N p := by
    intro p hp hp3
    unfold eulerFactor
    split_ifs
    · exact le_rfl
    · have hp1 : 0 < (p : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        linarith
      linarith [show (0 : ℝ) < 1 / ((p : ℝ) - 1) ^ 2 by positivity,
        show (0 : ℝ) < 1 / ((p : ℝ) - 1) ^ 3 by positivity]
  have hge_ev : ∀ᶠ M in atTop,
      (75 / 64 : ℝ) ≤ ∏ p ∈ (Finset.Icc 2 M).filter Nat.Prime, eulerFactor N p := by
    filter_upwards [eventually_ge_atTop 7] with M hM
    let P := (Finset.Icc 2 M).filter Nat.Prime
    have h2mem : 2 ∈ P := by
      rw [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨le_rfl, by omega⟩, Nat.prime_two⟩
    have h3mem : 3 ∈ P.erase 2 := by
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨by norm_num, ⟨by omega, by omega⟩, Nat.prime_three⟩
    have h5mem : 5 ∈ (P.erase 2).erase 3 := by
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨by norm_num, by norm_num, ⟨by omega, by omega⟩, Nat.prime_five⟩
    let Q := ((P.erase 2).erase 3).erase 5
    have hprod_split :
        ∏ p ∈ P, eulerFactor N p =
          eulerFactor N 2 * (eulerFactor N 3 * (eulerFactor N 5 * ∏ p ∈ Q, eulerFactor N p)) := by
      rw [← Finset.mul_prod_erase P _ h2mem,
        ← Finset.mul_prod_erase (P.erase 2) _ h3mem,
        ← Finset.mul_prod_erase ((P.erase 2).erase 3) _ h5mem]
    have hQ_ge7 : ∀ p ∈ Q, 7 ≤ p ∧ p.Prime ∧ p ≤ M := by
      intro p hp
      simp only [Q, P, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨h5, h3, h2, ⟨hp2, hpM⟩, hprime⟩ := hp
      have h4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hprime (by decide)
      have h6 : p ≠ 6 := fun h ↦ by subst h; exact absurd hprime (by decide)
      exact ⟨by omega, hprime, hpM⟩
    have h3_ge : (3 / 4 : ℝ) ≤ eulerFactor N 3 := by
      have h := he_ge 3 Nat.prime_three le_rfl
      norm_num at h
      exact h
    have h5_ge : (15 / 16 : ℝ) ≤ eulerFactor N 5 := by
      have h := he_ge 5 Nat.prime_five (by omega)
      norm_num at h
      exact h
    have hQ_ge : (5 / 6 : ℝ) ≤ ∏ p ∈ Q, eulerFactor N p := by
      have h1 : ∏ p ∈ Q, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ ∏ p ∈ Q, eulerFactor N p := by
        refine prod_le_prod_nonneg Q _ _ (fun p hp ↦ ?_) fun p hp ↦ ?_
        · obtain ⟨hp7, _, _⟩ := hQ_ge7 p hp
          have hp1 : (6 : ℝ) ≤ (p : ℝ) - 1 := by
            have : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
            linarith
          have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith
          linarith
        · obtain ⟨hp7, hprime, _⟩ := hQ_ge7 p hp
          exact he_ge p hprime (by omega)
      let Qimg : Finset ℕ := Q.image (fun p : ℕ ↦ p - 1)
      have h2 :
          ∏ p ∈ Q, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
            ∏ m ∈ Qimg, (1 - 1 / (m : ℝ) ^ 2) := by
        dsimp [Qimg]
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun p hp ↦ ?_
          obtain ⟨hp7, _, _⟩ := hQ_ge7 p hp
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        · intro p₁ hp₁ p₂ hp₂ heq
          dsimp only at heq
          have h1' := (hQ_ge7 p₁ hp₁).1
          have h2' := (hQ_ge7 p₂ hp₂).1
          omega
      have hsub : Qimg ⊆ Finset.Icc 6 M := by
        intro m hm
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hp7, _, hpM⟩ := hQ_ge7 p hp
        rw [Finset.mem_Icc]
        omega
      have h3 :
          ∏ m ∈ Finset.Icc 6 M, (1 - 1 / (m : ℝ) ^ 2) ≤
            ∏ m ∈ Qimg, (1 - 1 / (m : ℝ) ^ 2) := by
        have hsplit := (Finset.prod_sdiff hsub (f := fun m : ℕ ↦ 1 - 1 / (m : ℝ) ^ 2)).symm
        rw [hsplit]
        have hle1 : ∏ m ∈ Finset.Icc 6 M \ Qimg, (1 - 1 / (m : ℝ) ^ 2) ≤ 1 := by
          refine prod_le_one_nonneg _ _ (fun m hm ↦ ?_) (fun m _ ↦ ?_)
          · have hm6 : 6 ≤ m := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1).1
            have : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
            have : 1 / (m : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
            linarith
          · have : (0 : ℝ) ≤ 1 / (m : ℝ) ^ 2 := by positivity
            linarith
        have hnn : 0 ≤ ∏ m ∈ Qimg, (1 - 1 / (m : ℝ) ^ 2) := by
          refine Finset.prod_nonneg fun m hm ↦ ?_
          have hm6 : 6 ≤ m := (Finset.mem_Icc.mp (hsub hm)).1
          have : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
          have : 1 / (m : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
          linarith
        calc (∏ m ∈ Finset.Icc 6 M \ Qimg, (1 - 1 / (m : ℝ) ^ 2)) *
                (∏ m ∈ Qimg, (1 - 1 / (m : ℝ) ^ 2))
            ≤ 1 * (∏ m ∈ Qimg, (1 - 1 / (m : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hle1 hnn
          _ = ∏ m ∈ Qimg, (1 - 1 / (m : ℝ) ^ 2) := one_mul _
      have h4 : (5 / 6 : ℝ) ≤ ∏ m ∈ Finset.Icc 6 M, (1 - 1 / (m : ℝ) ^ 2) := by
        rw [prod_one_sub_inv_sq 6 M (by omega) (by omega)]
        have hM1 : (1 : ℝ) ≤ ((M : ℝ) + 1) / (M : ℝ) := by
          rw [one_le_div (by positivity)]
          linarith
        nlinarith
      exact h4.trans (h3.trans (h2.symm.le.trans h1))
    rw [hprod_split, he2]
    have hmul1 : (15 / 16 : ℝ) * (5 / 6) ≤ eulerFactor N 5 * ∏ p ∈ Q, eulerFactor N p :=
      mul_le_mul h5_ge hQ_ge (by norm_num) (by linarith)
    have hmul2 : (3 / 4 : ℝ) * ((15 / 16) * (5 / 6)) ≤
        eulerFactor N 3 * (eulerFactor N 5 * ∏ p ∈ Q, eulerFactor N p) :=
      mul_le_mul h3_ge hmul1 (by norm_num) (by linarith)
    linarith
  exact ge_of_tendsto (singularSeries_eq_euler_product N) hge_ev

/-- **Strict positivity (`𝔖(N) > 1`)** for every odd `N`. -/
theorem singularSeries_odd_gt_one {N : ℕ} (hN : Odd N) : 1 < singularSeries N :=
  lt_of_lt_of_le (by norm_num : (1 : ℝ) < 75 / 64) (singularSeries_odd_ge hN)

/-- In particular, `𝔖(N) > 0` for every odd `N`. -/
theorem singularSeries_odd_pos {N : ℕ} (hN : Odd N) : 0 < singularSeries N :=
  zero_lt_one.trans (singularSeries_odd_gt_one hN)

/-! ### Section 4: Vinogradov's Bilinear Exponential-Sum Inequality (1937, §2) -/

/-- The total Dirichlet-kernel upper bound `min(N, 1 / (2 ‖α‖))` (defined as `N` when `‖α‖ = 0`). -/
noncomputable def kernelBound (N : ℕ) (α : ℝ) : ℝ :=
  if distInt α = 0 then (N : ℝ) else min (N : ℝ) (1 / (2 * distInt α))

lemma kernelBound_nonneg (N : ℕ) (α : ℝ) : 0 ≤ kernelBound N α := by
  unfold kernelBound
  split_ifs with h
  · exact Nat.cast_nonneg N
  · refine le_min (Nat.cast_nonneg N) ?_
    have : 0 < distInt α := lt_of_le_of_ne (distInt_nonneg α) (Ne.symm h)
    positivity

lemma kernelBound_le_nat (N : ℕ) (α : ℝ) : kernelBound N α ≤ (N : ℝ) := by
  unfold kernelBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma kernelBound_le_inv (N : ℕ) {α : ℝ} (hα : 0 < distInt α) :
    kernelBound N α ≤ 1 / (2 * distInt α) := by
  unfold kernelBound
  simp only [hα.ne', ↓reduceIte]
  exact min_le_right _ _

lemma kernelBound_zero (N : ℕ) : kernelBound N 0 = (N : ℝ) := by
  unfold kernelBound
  simp only [distInt_zero, ↓reduceIte]

lemma kernelBound_neg (N : ℕ) (α : ℝ) : kernelBound N (-α) = kernelBound N α := by
  unfold kernelBound
  rw [distInt_neg]

lemma norm_geom_sum_le_kernelBound (N : ℕ) (α : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, e ((n : ℝ) * α)‖ ≤ kernelBound N α := by
  unfold kernelBound
  split_ifs with h
  · exact norm_geom_sum_le_nat N α
  · exact norm_geom_sum_le_min N (lt_of_le_of_ne (distInt_nonneg α) (Ne.symm h))

/-- Exact nearest-integer distance of a rational `t / q` in terms of `s = (t mod q) ∈ {0, …, q - 1}`. -/
private lemma distInt_div_eq_min_mod (t : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    distInt ((t : ℝ) / (q : ℝ)) =
      (((min (t % (q : ℤ)).toNat (q - (t % (q : ℤ)).toNat) : ℕ) : ℝ)) / (q : ℝ) := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set s_int : ℤ := t % (q : ℤ)
  have hs_nn : 0 ≤ s_int := Int.emod_nonneg t hq_pos.ne'
  have hs_lt : s_int < (q : ℤ) := Int.emod_lt_of_pos t hq_pos
  set s : ℕ := s_int.toNat
  have hs_cast : (s : ℤ) = s_int := Int.toNat_of_nonneg hs_nn
  have hs_lt_nat : s < q := by omega
  set k : ℤ := t / (q : ℤ)
  have hdiv : t = (q : ℤ) * k + (s : ℤ) := by
    rw [hs_cast]
    exact (Int.mul_ediv_add_emod t (q : ℤ)).symm
  have hfrac : (t : ℝ) / (q : ℝ) = (k : ℝ) + (s : ℝ) / (q : ℝ) := by
    have hcast : (t : ℝ) = (q : ℝ) * (k : ℝ) + (s : ℝ) := by exact_mod_cast hdiv
    rw [hcast]
    field_simp [hq_rpos.ne']
  rw [hfrac, add_comm, distInt_add_int]
  by_cases hhalf : 2 * s ≤ q
  · have hmin : min s (q - s) = s := min_eq_left (by omega)
    rw [hmin]
    apply le_antisymm
    · calc distInt ((s : ℝ) / (q : ℝ))
          ≤ |(s : ℝ) / (q : ℝ) - ((0 : ℤ) : ℝ)| := distInt_le_abs_sub_int _ 0
        _ = (s : ℝ) / (q : ℝ) := by rw [Int.cast_zero, sub_zero, abs_of_nonneg (by positivity)]
    · have hle_half : (s : ℝ) / (q : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hq_rpos two_pos]
        exact_mod_cast (by omega : s * 2 ≤ 1 * q)
      set m := round ((s : ℝ) / (q : ℝ))
      rcases le_or_gt m 0 with hm0 | hm1
      · have h1 : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
        unfold distInt
        rw [abs_of_nonneg (by linarith [show (0 : ℝ) ≤ (s : ℝ) / (q : ℝ) by positivity])]
        linarith
      · have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        unfold distInt
        rw [abs_of_nonpos (by linarith)]
        linarith
  · have hmin : min s (q - s) = q - s := min_eq_right (by omega)
    rw [hmin]
    have hsub_cast : ((q - s : ℕ) : ℝ) = (q : ℝ) - (s : ℝ) := Nat.cast_sub hs_lt_nat.le
    have hle_half : ((q - s : ℕ) : ℝ) / (q : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hq_rpos two_pos]
      exact_mod_cast (by omega : (q - s) * 2 ≤ 1 * q)
    apply le_antisymm
    · calc distInt ((s : ℝ) / (q : ℝ))
          ≤ |(s : ℝ) / (q : ℝ) - ((1 : ℤ) : ℝ)| := distInt_le_abs_sub_int _ 1
        _ = ((q - s : ℕ) : ℝ) / (q : ℝ) := by
            rw [Int.cast_one, hsub_cast]
            have h1 : (s : ℝ) / (q : ℝ) - 1 = -(((q : ℝ) - (s : ℝ)) / (q : ℝ)) := by
              field_simp [hq_rpos.ne']; ring
            rw [h1, abs_neg, abs_of_nonneg]
            have : (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast hs_lt_nat.le
            exact div_nonneg (by linarith) hq_rpos.le
    · set m := round ((s : ℝ) / (q : ℝ))
      rcases le_or_gt m 0 with hm0 | hm1
      · have h1 : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
        unfold distInt
        rw [abs_of_nonneg (by linarith [show (0 : ℝ) ≤ (s : ℝ) / (q : ℝ) by positivity])]
        rw [hsub_cast]
        have hgt : (1 / 2 : ℝ) < (s : ℝ) / (q : ℝ) := by
          rw [div_lt_div_iff₀ two_pos hq_rpos]
          exact_mod_cast (by omega : 1 * q < s * 2)
        have : ((q : ℝ) - (s : ℝ)) / (q : ℝ) = 1 - (s : ℝ) / (q : ℝ) := by
          field_simp [hq_rpos.ne']
        linarith
      · have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        unfold distInt
        have hlt1 : (s : ℝ) / (q : ℝ) ≤ 1 := by
          rw [div_le_one hq_rpos]
          exact_mod_cast hs_lt_nat.le
        rw [abs_of_nonpos (by linarith)]
        rw [hsub_cast]
        have : ((q : ℝ) - (s : ℝ)) / (q : ℝ) = 1 - (s : ℝ) / (q : ℝ) := by
          field_simp [hq_rpos.ne']
        linarith

/-- Single-block spacing bound over any block of `q` consecutive integers:
`∑_{j = 0}^{q - 1} kernelBound N (β + α j) ≤ 3 N + q * H_q`. -/
private lemma vinogradov_spacing_block (N : ℕ) (β : ℝ) {α : ℝ} {r : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hcop : Nat.Coprime r.natAbs q)
    (happrox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ j ∈ Finset.range q, kernelBound N (β + α * (j : ℝ)) ≤
      3 * (N : ℝ) + (q : ℝ) * (harmonic q : ℝ) := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set θ : ℝ := α - (r : ℝ) / (q : ℝ)
  set β' : ℝ := β + θ * (((q : ℝ) - 1) / 2)
  set b : ℤ := round ((q : ℝ) * β')
  -- For every `j < q`, `β + α j` is within `< 1 / q` of `(b + r j) / q`.
  have herr : ∀ j ∈ Finset.range q,
      |(β + α * (j : ℝ)) - (((b + r * (j : ℤ) : ℤ) : ℝ) / (q : ℝ))| < 1 / (q : ℝ) := by
    intro j hj
    have hj_lt : j < q := Finset.mem_range.mp hj
    have hdiff :
        (β + α * (j : ℝ)) - (((b + r * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
          (β' - (b : ℝ) / (q : ℝ)) + θ * ((j : ℝ) - ((q : ℝ) - 1) / 2) := by
      dsimp [θ, β']
      push_cast
      field_simp [hq_rpos.ne']
      ring
    rw [hdiff]
    have h1 : |β' - (b : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
      have hround := abs_sub_round ((q : ℝ) * β')
      have heq : β' - (b : ℝ) / (q : ℝ) = ((q : ℝ) * β' - (b : ℝ)) / (q : ℝ) := by
        field_simp [hq_rpos.ne']
      rw [heq, abs_div, abs_of_pos hq_rpos]
      rw [div_le_div_iff₀ hq_rpos (by positivity)]
      nlinarith
    have h2 : |θ * ((j : ℝ) - ((q : ℝ) - 1) / 2)| < 1 / (2 * (q : ℝ)) := by
      rw [abs_mul]
      have hj_bound : |(j : ℝ) - ((q : ℝ) - 1) / 2| ≤ ((q : ℝ) - 1) / 2 := by
        rw [abs_le]
        have hj1 : (j : ℝ) ≤ (q : ℝ) - 1 := by
          have : j + 1 ≤ q := hj_lt
          have : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
          linarith
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
      have hq1_nn : 0 ≤ ((q : ℝ) - 1) / 2 := by
        have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        linarith
      calc |θ| * |(j : ℝ) - ((q : ℝ) - 1) / 2|
          ≤ (1 / (q : ℝ) ^ 2) * (((q : ℝ) - 1) / 2) :=
            mul_le_mul happrox hj_bound (abs_nonneg _) (by positivity)
        _ < (1 / (q : ℝ) ^ 2) * ((q : ℝ) / 2) := by
            refine mul_lt_mul_of_pos_left ?_ (by positivity)
            linarith
        _ = 1 / (2 * (q : ℝ)) := by field_simp [hq_rpos.ne']
    calc |(β' - (b : ℝ) / (q : ℝ)) + θ * ((j : ℝ) - ((q : ℝ) - 1) / 2)|
        ≤ |β' - (b : ℝ) / (q : ℝ)| + |θ * ((j : ℝ) - ((q : ℝ) - 1) / 2)| := abs_add_le _ _
      _ < 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) := add_lt_add_of_le_of_lt h1 h2
      _ = 1 / (q : ℝ) := by field_simp [hq_rpos.ne']; ring
  -- Define the bijection `j ↦ ((b + r * j) % q).toNat` on `Finset.range q`.
  let φ : ℕ → ℕ := fun j ↦ ((b + r * (j : ℤ)) % (q : ℤ)).toNat
  have hφ_mem : ∀ j ∈ Finset.range q, φ j ∈ Finset.range q := by
    intro j _
    rw [Finset.mem_range]
    dsimp [φ]
    have hlt := Int.emod_lt_of_pos (b + r * (j : ℤ)) hq_pos
    have hnn := Int.emod_nonneg (b + r * (j : ℤ)) hq_pos.ne'
    omega
  have hφ_inj : Set.InjOn φ (Finset.range q : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hnn1 := Int.emod_nonneg (b + r * (j₁ : ℤ)) hq_pos.ne'
    have hnn2 := Int.emod_nonneg (b + r * (j₂ : ℤ)) hq_pos.ne'
    have hmod : (b + r * (j₁ : ℤ)) % (q : ℤ) = (b + r * (j₂ : ℤ)) % (q : ℤ) := by
      dsimp [φ] at heq
      omega
    have hdvd : (q : ℤ) ∣ r * ((j₁ : ℤ) - (j₂ : ℤ)) := by
      have hd : (q : ℤ) ∣ (b + r * (j₁ : ℤ)) - (b + r * (j₂ : ℤ)) := by
        refine ⟨(b + r * (j₁ : ℤ)) / (q : ℤ) - (b + r * (j₂ : ℤ)) / (q : ℤ), ?_⟩
        have h1 := Int.mul_ediv_add_emod (b + r * (j₁ : ℤ)) (q : ℤ)
        have h2 := Int.mul_ediv_add_emod (b + r * (j₂ : ℤ)) (q : ℤ)
        linarith
      simpa [mul_sub] using hd
    have hcop_int : IsCoprime (q : ℤ) r := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Int.gcd (q : ℤ) r = Nat.gcd q r.natAbs := rfl
      rw [this, Nat.gcd_comm]
      exact hcop.gcd_eq_one
    have hdvd' : (q : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) := hcop_int.dvd_of_dvd_mul_left hdvd
    obtain ⟨m, hm⟩ := hdvd'
    have hlt : |(j₁ : ℤ) - (j₂ : ℤ)| < (q : ℤ) := by
      rw [abs_lt]
      omega
    rw [hm, abs_mul, abs_of_pos hq_pos] at hlt
    have hm0 : m = 0 := by
      by_contra hne
      have : 1 ≤ |m| := Int.one_le_abs hne
      nlinarith
    subst hm0
    omega
  have hφ_surj : Set.SurjOn φ (Finset.range q : Set ℕ) (Finset.range q : Set ℕ) :=
    Finset.surjOn_of_injOn_of_card_le φ (fun j hj ↦ hφ_mem j hj) hφ_inj le_rfl
  -- Per-term bound in terms of `s = φ j` and `u = min s (q - s)`:
  let bound : ℕ → ℝ := fun s ↦
    if min s (q - s) ≤ 1 then (N : ℝ)
    else (q : ℝ) / (2 * (((min s (q - s) : ℕ) : ℝ) - 1))
  have hterm : ∀ j ∈ Finset.range q, kernelBound N (β + α * (j : ℝ)) ≤ bound (φ j) := by
    intro j hj
    dsimp [bound]
    split_ifs with hu
    · exact kernelBound_le_nat N _
    · have hu2 : 2 ≤ min (φ j) (q - φ j) := by omega
      have hdist_rat :
          distInt (((b + r * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
            (((min (φ j) (q - φ j) : ℕ) : ℝ)) / (q : ℝ) :=
        distInt_div_eq_min_mod (b + r * (j : ℤ)) hq
      have htri :
          distInt (((b + r * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) ≤
            distInt (β + α * (j : ℝ)) +
              |(β + α * (j : ℝ)) - (((b + r * (j : ℤ) : ℤ) : ℝ) / (q : ℝ))| := by
        have h1 := distInt_add_le (β + α * (j : ℝ))
          ((((b + r * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) - (β + α * (j : ℝ)))
        have h2 : (β + α * (j : ℝ)) +
            ((((b + r * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) - (β + α * (j : ℝ))) =
              (((b + r * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by ring
        rw [h2] at h1
        have h3 := distInt_le_abs ((((b + r * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) - (β + α * (j : ℝ)))
        rw [abs_sub_comm] at h3
        linarith
      have hdist_lb : ((((min (φ j) (q - φ j) : ℕ) : ℝ)) - 1) / (q : ℝ) <
          distInt (β + α * (j : ℝ)) := by
        have hsub : ((((min (φ j) (q - φ j) : ℕ) : ℝ)) - 1) / (q : ℝ) =
            (((min (φ j) (q - φ j) : ℕ) : ℝ)) / (q : ℝ) - 1 / (q : ℝ) := by
          field_simp [hq_rpos.ne']
        linarith [herr j hj]
      have hu_pos : (0 : ℝ) < (((min (φ j) (q - φ j) : ℕ) : ℝ)) - 1 := by
        have : (2 : ℝ) ≤ (((min (φ j) (q - φ j) : ℕ) : ℝ)) := by exact_mod_cast hu2
        linarith
      have hlb_pos : 0 < ((((min (φ j) (q - φ j) : ℕ) : ℝ)) - 1) / (q : ℝ) :=
        div_pos hu_pos hq_rpos
      have hd_pos : 0 < distInt (β + α * (j : ℝ)) := hlb_pos.trans hdist_lb
      calc kernelBound N (β + α * (j : ℝ))
          ≤ 1 / (2 * distInt (β + α * (j : ℝ))) := kernelBound_le_inv N hd_pos
        _ ≤ 1 / (2 * (((((min (φ j) (q - φ j) : ℕ) : ℝ)) - 1) / (q : ℝ))) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = (q : ℝ) / (2 * ((((min (φ j) (q - φ j) : ℕ) : ℝ)) - 1)) := by
            field_simp [hq_rpos.ne', hu_pos.ne']
  have hsum_bij :
      ∑ j ∈ Finset.range q, bound (φ j) = ∑ s ∈ Finset.range q, bound s :=
    Finset.sum_bij (fun j _ ↦ φ j) hφ_mem (fun j₁ hj₁ j₂ hj₂ h ↦ hφ_inj hj₁ hj₂ h)
      (fun s hs ↦ by
        obtain ⟨j, hj, rfl⟩ := hφ_surj (Finset.mem_coe.mpr hs)
        exact ⟨j, Finset.mem_coe.mp hj, rfl⟩)
      (fun _ _ ↦ rfl)
  -- Split `∑ s ∈ range q, bound s` into `min s (q - s) ≤ 1` (at most 3 elements) and `≥ 2`.
  have hbound_sum :
      ∑ s ∈ Finset.range q, bound s ≤ 3 * (N : ℝ) + (q : ℝ) * (harmonic q : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun s ↦ min s (q - s) ≤ 1)]
    have hsmall :
        ∑ s ∈ (Finset.range q).filter (fun s ↦ min s (q - s) ≤ 1), bound s ≤ 3 * (N : ℝ) := by
      have hval : ∀ s ∈ (Finset.range q).filter (fun s ↦ min s (q - s) ≤ 1), bound s = (N : ℝ) := by
        intro s hs
        dsimp [bound]
        simp only [(Finset.mem_filter.mp hs).2, ↓reduceIte]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.range q).filter (fun s ↦ min s (q - s) ≤ 1)).card ≤ 3 := by
        have hsub : (Finset.range q).filter (fun s ↦ min s (q - s) ≤ 1) ⊆ {0, 1, q - 1} := by
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton] at hs ⊢
          omega
        exact (Finset.card_le_card hsub).trans (by
          calc ({0, 1, q - 1} : Finset ℕ).card ≤ ({1, q - 1} : Finset ℕ).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ ({q - 1} : Finset ℕ).card + 1 + 1 := by
                have := Finset.card_insert_le 1 ({q - 1} : Finset ℕ)
                omega
            _ = 3 := by simp)
      have hcard_r : (((Finset.range q).filter (fun s ↦ min s (q - s) ≤ 1)).card : ℝ) ≤ 3 := by
        exact_mod_cast hcard
      exact mul_le_mul_of_nonneg_right hcard_r (Nat.cast_nonneg N)
    have hlarge :
        ∑ s ∈ (Finset.range q).filter (fun s ↦ ¬ min s (q - s) ≤ 1), bound s ≤
          (q : ℝ) * (harmonic q : ℝ) := by
      let L := (Finset.range q).filter (fun s ↦ ¬ min s (q - s) ≤ 1)
      have hL_split :
          ∑ s ∈ L, bound s =
            (∑ s ∈ L.filter (fun s ↦ 2 * s ≤ q), bound s) +
              (∑ s ∈ L.filter (fun s ↦ ¬ 2 * s ≤ q), bound s) :=
        (Finset.sum_filter_add_sum_filter_not L (fun s ↦ 2 * s ≤ q) bound).symm
      have hhalf_sum : ∀ A : Finset ℕ,
          (∀ s ∈ A, 2 ≤ min s (q - s) ∧ s < q) →
          (∀ s₁ ∈ A, ∀ s₂ ∈ A, min s₁ (q - s₁) = min s₂ (q - s₂) → s₁ = s₂) →
          ∑ s ∈ A, bound s ≤ (q : ℝ) / 2 * (harmonic q : ℝ) := by
        intro A hA hinjA
        have hval : ∀ s ∈ A, bound s = (q : ℝ) / 2 * (1 / ((min s (q - s) - 1 : ℕ) : ℝ)) := by
          intro s hs
          have hu2 := (hA s hs).1
          have hnot : ¬ min s (q - s) ≤ 1 := by omega
          dsimp [bound]
          simp only [hnot, ↓reduceIte]
          rw [Nat.cast_sub (by omega : 1 ≤ min s (q - s)), Nat.cast_one]
          have hne : ((min s (q - s) : ℕ) : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ ((min s (q - s) : ℕ) : ℝ) := by exact_mod_cast hu2
            linarith
          field_simp [hne]
        rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have himg :
            ∑ s ∈ A, (1 : ℝ) / ((min s (q - s) - 1 : ℕ) : ℝ) =
              ∑ v ∈ A.image (fun s : ℕ ↦ min s (q - s) - 1), (1 : ℝ) / (v : ℝ) := by
          rw [Finset.sum_image]
          intro s₁ hs₁ s₂ hs₂ heq
          dsimp only at heq
          have h1 := (hA s₁ hs₁).1
          have h2 := (hA s₂ hs₂).1
          exact hinjA s₁ hs₁ s₂ hs₂ (by omega)
        rw [himg]
        have hsub : A.image (fun s ↦ min s (q - s) - 1) ⊆ Finset.Icc 1 q := by
          intro v hv
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨hu2, hsq⟩ := hA s hs
          rw [Finset.mem_Icc]
          omega
        have hle_Icc :
            ∑ v ∈ A.image (fun s ↦ min s (q - s) - 1), (1 : ℝ) / (v : ℝ) ≤
              ∑ v ∈ Finset.Icc 1 q, (1 : ℝ) / (v : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
        have hharm : (harmonic q : ℝ) = ∑ v ∈ Finset.Icc 1 q, (1 : ℝ) / (v : ℝ) := by
          rw [harmonic_eq_sum_Icc]
          push_cast
          refine Finset.sum_congr rfl fun v _ ↦ by simp [one_div]
        rw [hharm]
        exact hle_Icc
      have hleft : ∑ s ∈ L.filter (fun s ↦ 2 * s ≤ q), bound s ≤
          (q : ℝ) / 2 * (harmonic q : ℝ) := by
        refine hhalf_sum _ ?_ ?_
        · intro s hs
          simp only [L, Finset.mem_filter, Finset.mem_range] at hs
          exact ⟨by omega, hs.1.1⟩
        · intro s₁ hs₁ s₂ hs₂ heq
          simp only [L, Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
          omega
      have hright : ∑ s ∈ L.filter (fun s ↦ ¬ 2 * s ≤ q), bound s ≤
          (q : ℝ) / 2 * (harmonic q : ℝ) := by
        refine hhalf_sum _ ?_ ?_
        · intro s hs
          simp only [L, Finset.mem_filter, Finset.mem_range] at hs
          exact ⟨by omega, hs.1.1⟩
        · intro s₁ hs₁ s₂ hs₂ heq
          simp only [L, Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
          omega
      linarith
    linarith
  exact (Finset.sum_le_sum hterm).trans (hsum_bij.le.trans hbound_sum)

/-- **Vinogradov's reciprocal spacing sum bound (harmonic form)**:
if `|α - r / q| ≤ 1 / q²` with `q ≥ 1` and `gcd(|r|, q) = 1`, then
`∑_{m=1}^M min(N, 1 / (2 ‖α m‖)) ≤ (⌊M / q⌋ + 1) * (3 N + q H_q)`. -/
theorem vinogradov_spacing_sum (M N : ℕ) {α : ℝ} {r : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hcop : Nat.Coprime r.natAbs q)
    (happrox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Finset.Icc 1 M, kernelBound N (α * (m : ℝ)) ≤
      (((M / q : ℕ) : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (harmonic q : ℝ)) := by
  let K := M / q + 1
  have hcover : Finset.Icc 1 M ⊆ Finset.Icc 1 (K * q) := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    refine ⟨hm.1, hm.2.trans ?_⟩
    have hlt : M < K * q := by
      dsimp [K]
      have hdiv := Nat.div_add_mod M q
      have hmod := Nat.mod_lt M (by omega : 0 < q)
      nlinarith
    exact hlt.le
  have hle_cover :
      ∑ m ∈ Finset.Icc 1 M, kernelBound N (α * (m : ℝ)) ≤
        ∑ m ∈ Finset.Icc 1 (K * q), kernelBound N (α * (m : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ ↦ kernelBound_nonneg N _)
  have hblocks :
      ∑ m ∈ Finset.Icc 1 (K * q), kernelBound N (α * (m : ℝ)) =
        ∑ b ∈ Finset.range K,
          ∑ j ∈ Finset.range q, kernelBound N (α * ((1 + b * q : ℕ) : ℝ) + α * (j : ℝ)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun m _ ↦ ((m - 1) / q, (m - 1) % q)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨?_, Nat.mod_lt _ (by omega)⟩
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Icc] at hm₁ hm₂
      have h1 : (m₁ - 1) / q = (m₂ - 1) / q := congrArg Prod.fst heq
      have h2 : (m₁ - 1) % q = (m₂ - 1) % q := congrArg Prod.snd heq
      have hd1 := Nat.div_add_mod (m₁ - 1) q
      have hd2 := Nat.div_add_mod (m₂ - 1) q
      have hsub_eq : m₁ - 1 = m₂ - 1 := by nlinarith
      omega
    · rintro ⟨b, j⟩ hbj
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hbj
      refine ⟨1 + b * q + j, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        refine ⟨by omega, ?_⟩
        have : (b + 1) * q ≤ K * q := Nat.mul_le_mul_right q (by omega)
        nlinarith
      · have hsub : 1 + b * q + j - 1 = j + q * b := by
          have : 1 + b * q + j = 1 + (b * q + j) := by omega
          rw [this, Nat.add_sub_cancel_left]
          ring
        ext
        · dsimp
          rw [hsub, Nat.add_mul_div_left _ _ (by omega : 0 < q), Nat.div_eq_of_lt hbj.2, zero_add]
        · dsimp
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbj.2]
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hdiv := Nat.div_add_mod (m - 1) q
      have hm_nat : m = 1 + ((m - 1) / q) * q + (m - 1) % q := by
        have hm1 : 1 ≤ m := hm.1
        have h1 : 1 + ((m - 1) / q) * q + (m - 1) % q =
            1 + (q * ((m - 1) / q) + (m - 1) % q) := by ring
        rw [h1, hdiv]
        omega
      have hm_eq : (m : ℝ) = ((1 + ((m - 1) / q) * q : ℕ) : ℝ) + (((m - 1) % q : ℕ) : ℝ) := by
        exact_mod_cast hm_nat
      congr 1
      rw [hm_eq]
      ring
  calc ∑ m ∈ Finset.Icc 1 M, kernelBound N (α * (m : ℝ))
      ≤ ∑ b ∈ Finset.range K,
          ∑ j ∈ Finset.range q, kernelBound N (α * ((1 + b * q : ℕ) : ℝ) + α * (j : ℝ)) := by
        rw [← hblocks]; exact hle_cover
    _ ≤ ∑ _b ∈ Finset.range K, (3 * (N : ℝ) + (q : ℝ) * (harmonic q : ℝ)) :=
        Finset.sum_le_sum fun b _ ↦ vinogradov_spacing_block N _ hq hcop happrox
    _ = (K : ℝ) * (3 * (N : ℝ) + (q : ℝ) * (harmonic q : ℝ)) := by simp; ring
    _ = (((M / q : ℕ) : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (harmonic q : ℝ)) := by
        dsimp [K]; push_cast; rfl

/-- Logarithmic form of Vinogradov's reciprocal spacing sum bound, using `H_q ≤ 1 + log q`. -/
theorem vinogradov_spacing_sum_log (M N : ℕ) {α : ℝ} {r : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hcop : Nat.Coprime r.natAbs q)
    (happrox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Finset.Icc 1 M, kernelBound N (α * (m : ℝ)) ≤
      (((M / q : ℕ) : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log q)) := by
  have hharm : (harmonic q : ℝ) ≤ 1 + Real.log q := harmonic_le_one_add_log q
  have h1 := vinogradov_spacing_sum M N hq hcop happrox
  have h2 : 3 * (N : ℝ) + (q : ℝ) * (harmonic q : ℝ) ≤
      3 * (N : ℝ) + (q : ℝ) * (1 + Real.log q) := by
    gcongr
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- A general bilinear exponential sum
`B(M, N; a, b; α) = ∑_{1 ≤ m ≤ M} ∑_{1 ≤ n ≤ N} a_m b_n e(α m n)`. -/
noncomputable def bilinearSum (M N : ℕ) (a b : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, a m * b n * e (α * ((m * n : ℕ) : ℝ))

/-- **Vinogradov's Bilinear Exponential-Sum Inequality (1937, §2 — engine of the minor-arc
estimate)**: for any `M, N : ℕ`, any complex weights `a, b : ℕ → ℂ`, and any `α` with
`|α - r / q| ≤ 1 / q²` (`q ≥ 1`, `gcd(|r|, q) = 1`),
`‖∑_{m=1}^M ∑_{n=1}^N a_m b_n e(α m n)‖² ≤ (∑ |a_m|²) (∑ |b_n|²) (N + 2 (⌊M/q⌋ + 1) (3 N + q H_q))`. -/
theorem vinogradov_bilinear_bound (M N : ℕ) (a b : ℕ → ℂ) {α : ℝ} {r : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hcop : Nat.Coprime r.natAbs q)
    (happrox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ‖bilinearSum M N a b α‖ ^ 2 ≤
      (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) * (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) *
        ((N : ℝ) + 2 * ((((M / q : ℕ) : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (harmonic q : ℝ)))) := by
  -- Step 1: Swap sums and apply Cauchy–Schwarz over `n ∈ Icc 1 N`.
  have hswap :
      bilinearSum M N a b α =
        ∑ n ∈ Finset.Icc 1 N, b n *
          (∑ m ∈ Finset.Icc 1 M, a m * e (α * ((m * n : ℕ) : ℝ))) := by
    unfold bilinearSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hcs :
      ‖bilinearSum M N a b α‖ ^ 2 ≤
        (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) *
          (∑ n ∈ Finset.Icc 1 N, ‖∑ m ∈ Finset.Icc 1 M, a m * e (α * ((m * n : ℕ) : ℝ))‖ ^ 2) := by
    rw [hswap]
    have htri :
        ‖∑ n ∈ Finset.Icc 1 N, b n *
            (∑ m ∈ Finset.Icc 1 M, a m * e (α * ((m * n : ℕ) : ℝ)))‖ ≤
          ∑ n ∈ Finset.Icc 1 N, ‖b n‖ *
            ‖∑ m ∈ Finset.Icc 1 M, a m * e (α * ((m * n : ℕ) : ℝ))‖ := by
      calc ‖∑ n ∈ Finset.Icc 1 N, b n *
              (∑ m ∈ Finset.Icc 1 M, a m * e (α * ((m * n : ℕ) : ℝ)))‖
          ≤ ∑ n ∈ Finset.Icc 1 N, ‖b n *
              (∑ m ∈ Finset.Icc 1 M, a m * e (α * ((m * n : ℕ) : ℝ)))‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Icc 1 N, ‖b n‖ *
              ‖∑ m ∈ Finset.Icc 1 M, a m * e (α * ((m * n : ℕ) : ℝ))‖ := by
            simp_rw [norm_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
        (fun n ↦ ‖b n‖)
        (fun n ↦ ‖∑ m ∈ Finset.Icc 1 M, a m * e (α * ((m * n : ℕ) : ℝ))‖))
  -- Step 2: Expand the mean square over `n ∈ Icc 1 N` into a double sum over `m₁, m₂ ∈ Icc 1 M`.
  have hexpand :
      ∑ n ∈ Finset.Icc 1 N, ‖∑ m ∈ Finset.Icc 1 M, a m * e (α * ((m * n : ℕ) : ℝ))‖ ^ 2 =
        (∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
          a m₁ * starRingEnd ℂ (a m₂) *
            (∑ n ∈ Finset.Icc 1 N, e ((n : ℝ) * (α * ((m₁ : ℝ) - (m₂ : ℝ)))))).re := by
    have hinner : ∀ n ∈ Finset.Icc 1 N,
        ‖∑ m ∈ Finset.Icc 1 M, a m * e (α * ((m * n : ℕ) : ℝ))‖ ^ 2 =
          (∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
            a m₁ * starRingEnd ℂ (a m₂) *
              e ((n : ℝ) * (α * ((m₁ : ℝ) - (m₂ : ℝ))))).re := by
      intro n _
      rw [← Complex.normSq_eq_norm_sq]
      have hre : Complex.normSq (∑ m ∈ Finset.Icc 1 M, a m * e (α * ((m * n : ℕ) : ℝ))) =
          ((∑ m ∈ Finset.Icc 1 M, a m * e (α * ((m * n : ℕ) : ℝ))) *
            starRingEnd ℂ (∑ m ∈ Finset.Icc 1 M, a m * e (α * ((m * n : ℕ) : ℝ)))).re := by
        rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
      rw [hre]
      congr 1
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [map_mul, ← e_neg]
      have he : e (α * ((m₁ * n : ℕ) : ℝ)) * e (-(α * ((m₂ * n : ℕ) : ℝ))) =
          e ((n : ℝ) * (α * ((m₁ : ℝ) - (m₂ : ℝ)))) := by
        rw [← e_add]
        congr 1
        push_cast
        ring
      calc a m₁ * e (α * ((m₁ * n : ℕ) : ℝ)) *
              (starRingEnd ℂ (a m₂) * e (-(α * ((m₂ * n : ℕ) : ℝ))))
          = a m₁ * starRingEnd ℂ (a m₂) *
              (e (α * ((m₁ * n : ℕ) : ℝ)) * e (-(α * ((m₂ * n : ℕ) : ℝ)))) := by ring
        _ = a m₁ * starRingEnd ℂ (a m₂) * e ((n : ℝ) * (α * ((m₁ : ℝ) - (m₂ : ℝ)))) := by rw [he]
    rw [Finset.sum_congr rfl hinner, ← Complex.re_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [Finset.mul_sum]
  -- Step 3: Bound each `(m₁, m₂)` term by `‖a m₁‖ * ‖a m₂‖ * kernelBound N (α (m₁ - m₂))`,
  -- then decouple with AM-GM and symmetry of `kernelBound`.
  set C : ℝ :=
    (N : ℝ) + 2 * ((((M / q : ℕ) : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (harmonic q : ℝ)))
  have hrow : ∀ m₁ ∈ Finset.Icc 1 M,
      ∑ m₂ ∈ Finset.Icc 1 M, kernelBound N (α * ((m₁ : ℝ) - (m₂ : ℝ))) ≤ C := by
    intro m₁ hm₁
    rw [← Finset.add_sum_erase _ _ hm₁]
    have hdiag : kernelBound N (α * ((m₁ : ℝ) - (m₁ : ℝ))) = (N : ℝ) := by
      rw [sub_self, mul_zero, kernelBound_zero]
    rw [hdiag]
    let S := (Finset.Icc 1 M).erase m₁
    rw [← Finset.sum_filter_add_sum_filter_not S (fun m₂ ↦ m₂ < m₁)]
    have hlt :
        ∑ m₂ ∈ S.filter (fun m₂ ↦ m₂ < m₁), kernelBound N (α * ((m₁ : ℝ) - (m₂ : ℝ))) ≤
          ∑ d ∈ Finset.Icc 1 M, kernelBound N (α * (d : ℝ)) := by
      have himg :
          ∑ m₂ ∈ S.filter (fun m₂ ↦ m₂ < m₁), kernelBound N (α * ((m₁ : ℝ) - (m₂ : ℝ))) =
            ∑ d ∈ (S.filter (fun m₂ ↦ m₂ < m₁)).image (fun m₂ ↦ m₁ - m₂),
              kernelBound N (α * (d : ℝ)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
          have hlt2 : m₂ < m₁ := (Finset.mem_filter.mp hm₂).2
          rw [Nat.cast_sub hlt2.le]
        · intro x hx y hy heq
          dsimp only at heq
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          omega
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ kernelBound_nonneg N _)
      intro d hd
      obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hd
      simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hm₂ hm₁ ⊢
      omega
    have hgt :
        ∑ m₂ ∈ S.filter (fun m₂ ↦ ¬ m₂ < m₁), kernelBound N (α * ((m₁ : ℝ) - (m₂ : ℝ))) ≤
          ∑ d ∈ Finset.Icc 1 M, kernelBound N (α * (d : ℝ)) := by
      have himg :
          ∑ m₂ ∈ S.filter (fun m₂ ↦ ¬ m₂ < m₁), kernelBound N (α * ((m₁ : ℝ) - (m₂ : ℝ))) =
            ∑ d ∈ (S.filter (fun m₂ ↦ ¬ m₂ < m₁)).image (fun m₂ ↦ m₂ - m₁),
              kernelBound N (α * (d : ℝ)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
          simp only [S, Finset.mem_filter, Finset.mem_erase] at hm₂
          have hle : m₁ ≤ m₂ := by omega
          rw [← kernelBound_neg, Nat.cast_sub hle]
          congr 1
          ring
        · intro x hx y hy heq
          dsimp only at heq
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          omega
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ kernelBound_nonneg N _)
      intro d hd
      obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hd
      simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hm₂ hm₁ ⊢
      omega
    have hsp := vinogradov_spacing_sum M N hq hcop happrox
    dsimp [C]
    linarith
  have hmean :
      ∑ n ∈ Finset.Icc 1 N, ‖∑ m ∈ Finset.Icc 1 M, a m * e (α * ((m * n : ℕ) : ℝ))‖ ^ 2 ≤
        (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) * C := by
    rw [hexpand]
    calc (∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
            a m₁ * starRingEnd ℂ (a m₂) *
              (∑ n ∈ Finset.Icc 1 N, e ((n : ℝ) * (α * ((m₁ : ℝ) - (m₂ : ℝ)))))).re
        ≤ ‖∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
            a m₁ * starRingEnd ℂ (a m₂) *
              (∑ n ∈ Finset.Icc 1 N, e ((n : ℝ) * (α * ((m₁ : ℝ) - (m₂ : ℝ)))))‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
            ‖a m₁ * starRingEnd ℂ (a m₂) *
              (∑ n ∈ Finset.Icc 1 N, e ((n : ℝ) * (α * ((m₁ : ℝ) - (m₂ : ℝ)))))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
            ‖a m₁‖ * ‖a m₂‖ * kernelBound N (α * ((m₁ : ℝ) - (m₂ : ℝ))) := by
          refine Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ ?_
          rw [norm_mul, norm_mul, RCLike.norm_conj]
          exact mul_le_mul_of_nonneg_left (norm_geom_sum_le_kernelBound N _) (by positivity)
      _ ≤ ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
            ((‖a m₁‖ ^ 2 + ‖a m₂‖ ^ 2) / 2) * kernelBound N (α * ((m₁ : ℝ) - (m₂ : ℝ))) := by
          refine Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (kernelBound_nonneg N _)
          nlinarith [sq_nonneg (‖a m₁‖ - ‖a m₂‖)]
      _ = ∑ m₁ ∈ Finset.Icc 1 M, ‖a m₁‖ ^ 2 *
            (∑ m₂ ∈ Finset.Icc 1 M, kernelBound N (α * ((m₁ : ℝ) - (m₂ : ℝ)))) := by
          have hsplit :
              ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
                  ((‖a m₁‖ ^ 2 + ‖a m₂‖ ^ 2) / 2) * kernelBound N (α * ((m₁ : ℝ) - (m₂ : ℝ))) =
                (∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
                  (‖a m₁‖ ^ 2 / 2) * kernelBound N (α * ((m₁ : ℝ) - (m₂ : ℝ)))) +
                (∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
                  (‖a m₂‖ ^ 2 / 2) * kernelBound N (α * ((m₁ : ℝ) - (m₂ : ℝ)))) := by
            simp_rw [add_div, add_mul, Finset.sum_add_distrib]
          rw [hsplit]
          have hsymm :
              ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
                  (‖a m₂‖ ^ 2 / 2) * kernelBound N (α * ((m₁ : ℝ) - (m₂ : ℝ))) =
                ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
                  (‖a m₁‖ ^ 2 / 2) * kernelBound N (α * ((m₁ : ℝ) - (m₂ : ℝ))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
            rw [← kernelBound_neg]
            congr 2
            ring
          rw [hsymm, ← two_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₂ _ ↦ by ring
      _ ≤ ∑ m₁ ∈ Finset.Icc 1 M, ‖a m₁‖ ^ 2 * C :=
          Finset.sum_le_sum fun m₁ hm₁ ↦ mul_le_mul_of_nonneg_left (hrow m₁ hm₁) (sq_nonneg _)
      _ = (∑ m₁ ∈ Finset.Icc 1 M, ‖a m₁‖ ^ 2) * C := (Finset.sum_mul _ _ _).symm
  have hfinal := hcs.trans (mul_le_mul_of_nonneg_left hmean
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  linarith [show (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) * ((∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) * C) =
      (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) * (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) * C by ring]

/-- Logarithmic form of **Vinogradov's Bilinear Exponential-Sum Inequality**. -/
theorem vinogradov_bilinear_bound_log (M N : ℕ) (a b : ℕ → ℂ) {α : ℝ} {r : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hcop : Nat.Coprime r.natAbs q)
    (happrox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ‖bilinearSum M N a b α‖ ^ 2 ≤
      (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) * (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) *
        ((N : ℝ) + 2 * ((((M / q : ℕ) : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log q)))) := by
  have h1 := vinogradov_bilinear_bound M N a b hq hcop happrox
  have hharm : (harmonic q : ℝ) ≤ 1 + Real.log q := harmonic_le_one_add_log q
  have h2 :
      (N : ℝ) + 2 * ((((M / q : ℕ) : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (harmonic q : ℝ))) ≤
        (N : ℝ) + 2 * ((((M / q : ℕ) : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log q))) := by
    gcongr
  have hnn : 0 ≤ (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) * (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hnn)

end SovietLean.Vinogradov1937
