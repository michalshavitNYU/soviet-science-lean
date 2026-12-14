module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Topology.ContinuousMap.Weierstrass

import Mathlib.Algebra.BigOperators.Field

/-!
# S. N. Bernstein (1912), *Démonstration du théorème de Weierstrass…*

Entry: `entries/analysis/1912-bernstein-weierstrass-probabilites/`.

In a two-page note in the *Communications de la Société mathématique de Kharkow* (2nd series,
vol. 13, 1912, pp. 1–2), Sergei Natanovich Bernstein gave a constructive, probabilistic proof of
Weierstrass's polynomial approximation theorem.

Given a bounded function $f$ on $[0, 1]$, consider $n$ independent Bernoulli trials each with
success probability $x \in [0, 1]$. If $k$ successes yield a payoff $f(k/n)$, the expected payoff
is the polynomial of degree at most $n$
$$B_n(f)(x) = \sum_{k=0}^n f\!\left(\frac{k}{n}\right) \binom{n}{k} x^k (1 - x)^{n - k},$$
now known as the $n$-th **Bernstein polynomial** of $f$. By Bernoulli's theorem (quantified via
Chebyshev's inequality for the binomial variance $x(1-x)/n \le 1/(4n)$), the probability that the
empirical frequency $k/n$ deviates from $x$ by at least $\delta > 0$ is at most
$x(1-x)/(n\delta^2) \le 1/(4n\delta^2)$. Splitting the sum into $|k/n - x| < \delta$ and
$|k/n - x| \ge \delta$ yields the explicit error bound
$$|B_n(f)(x) - f(x)| \le \varepsilon + \frac{M}{2n\delta^2}$$
whenever $|f| \le M$ on $[0, 1]$ and $|f(y) - f(x)| < \varepsilon$ for $|y - x| < \delta$.
Uniform continuity of a continuous function on $[0, 1]$ then gives uniform convergence
$B_n(f) \to f$ on $[0, 1]$, and affine rescaling extends Weierstrass's theorem to any compact
interval $[a, b]$.

## Formal version

| Paper | Lean | Status |
|---|---|---|
| Bernstein operator $B_n(f)(x)$ as a polynomial | `bernsteinPoly_eval` | proved |
| Match with Mathlib's `bernsteinApproximation` | `bernsteinOp_eq_bernsteinApproximation` | proved |
| Partition of unity $\sum_k p_{n,k}(x) = 1$ | `binomial_sum_eq_one` | proved |
| First moment $\sum_k (k/n)\, p_{n,k}(x) = x$ | `binomial_mean` | proved |
| Variance $\sum_k (k/n - x)^2 p_{n,k}(x) = x(1-x)/n$ | `binomial_variance` | proved |
| Uniform variance bound $\le 1/(4n)$ | `binomial_variance_le` | proved |
| Bernoulli / Chebyshev tail bound $\le x(1-x)/(n\delta^2)$ | `bernoulli_tail_bound` | proved |
| Uniform tail bound $\le 1/(4n\delta^2)$ | `bernoulli_tail_bound_uniform` | proved |
| Pointwise quantitative error bound | `bernsteinOp_sub_abs_le` | proved |
| Uniform quantitative modulus bound on $[0, 1]$ | `bernsteinOp_sub_abs_le_uniform` | proved |
| Pointwise convergence at continuity pts | `bernsteinOp_tendsto_at_continuousWithinAt` | proved |
| Main theorem on $[0, 1]$ (`TendstoUniformlyOn`) | `bernstein_weierstrass_unit_interval` | proved |
| Main theorem on $[0, 1]$ (ε–N form) | `bernstein_weierstrass_unit_interval_eps` | proved |
| Weierstrass approximation on $[a, b]$ | `weierstrass_approximation_Icc` | proved |
| Positivity: $f \ge 0 \implies B_n(f) \ge 0$ | `bernsteinOp_nonneg` | proved |
| Monotonicity: $f \le g \implies B_n(f) \le B_n(g)$ | `bernsteinOp_mono` | proved |
| Endpoint interpolation $B_n(f)(0) = f(0)$ | `bernsteinOp_zero` | proved |
| Endpoint interpolation $B_n(f)(1) = f(1)$ ($n > 0$) | `bernsteinOp_one` | proved |

**How the formal statements match the paper.**
- We define the Bernstein polynomial both as an algebraic polynomial `bernsteinPoly f n : ℝ[X]`
  (using Mathlib's `bernsteinPolynomial`, by Kim Morrison) and explicitly as a real function
  `bernsteinOp f n x`, and prove they agree everywhere (`bernsteinPoly_eval`) and match
  Mathlib's `bernsteinApproximation` (`Mathlib.Analysis.SpecialFunctions.Bernstein`, by Kim
  Morrison) on `unitInterval`.
- The algebraic moment identities (`binomial_sum_eq_one`, `binomial_mean`, `binomial_variance`)
  use Mathlib's polynomial identities `bernsteinPolynomial.sum`, `bernsteinPolynomial.sum_smul`,
  and `bernsteinPolynomial.variance` (`Mathlib.RingTheory.Polynomial.Bernstein`, by Kim Morrison).
- From `binomial_variance` onwards, the Chebyshev tail bound, the quantitative approximation
  estimates, pointwise convergence at continuity points, uniform convergence on `[0, 1]`, and
  affine rescaling to `[a, b]` are proved directly following Bernstein's 1912 argument.
- In Lean, `0 / 0 = 0`, so `bernsteinOp f 0 x = f 0` for all `x`; hence `bernsteinOp_zero` holds
  for every `n : ℕ`, whereas `bernsteinOp_one`, `binomial_mean`, and `binomial_variance` require
  `0 < n`.
-/

@[expose] public section

open Filter Finset Set
open scoped Polynomial Topology unitInterval

namespace SovietLean.Bernstein1912

/-- The $n$-th **Bernstein polynomial** of $f : \mathbb{R} \to \mathbb{R}$ as an element of
$\mathbb{R}[X]$:
$$B_n(f)(X) = \sum_{k=0}^n f(k/n) \binom{n}{k} X^k (1 - X)^{n - k}.$$ -/
noncomputable def bernsteinPoly (f : ℝ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (f ((k : ℝ) / n)) * bernsteinPolynomial ℝ n k

/-- The $n$-th **Bernstein operator** evaluated at $x \in \mathbb{R}$:
$$B_n(f)(x) = \sum_{k=0}^n f\!\left(\frac{k}{n}\right) \binom{n}{k} x^k (1 - x)^{n - k}.$$ -/
noncomputable def bernsteinOp (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)

/-- Evaluating the polynomial `bernsteinPoly f n` at `x` gives `bernsteinOp f n x`. -/
theorem bernsteinPoly_eval (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (bernsteinPoly f n).eval x = bernsteinOp f n x := by
  simp only [bernsteinPoly, bernsteinOp, bernsteinPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, mul_assoc]

/-- On the unit interval `[0, 1]`, `bernsteinOp` agrees with Mathlib's `bernsteinApproximation`. -/
theorem bernsteinOp_eq_bernsteinApproximation (n : ℕ) (f : C(I, ℝ)) (g : ℝ → ℝ)
    (hg : ∀ t : I, g t = f t) (x : I) :
    bernsteinOp g n x = bernsteinApproximation n f x := by
  rw [bernsteinApproximation.apply, bernsteinOp, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bernstein_apply, smul_eq_mul, ← hg (bernstein.z k)]
  simp only [bernstein.z]
  ring

private lemma bernstein_weight_nonneg {n k : ℕ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  positivity

private lemma div_nat_mem_Icc {n k : ℕ} (hk : k ∈ Finset.range (n + 1)) :
    ((k : ℝ) / n) ∈ Icc (0 : ℝ) 1 := by
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (div_le_one (Nat.cast_pos.2 hn)).2 (Nat.cast_le.2 hkn)

/-! ### Fundamental binomial moment identities -/

/-- **Partition of unity (0th moment)**:
$\sum_{k=0}^n \binom{n}{k} x^k (1 - x)^{n - k} = 1$. -/
theorem binomial_sum_eq_one (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) = 1 := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ n)
  simpa only [bernsteinPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one] using h

/-- **First moment (mean of $S_n / n$)**:
$\sum_{k=0}^n \frac{k}{n} \binom{n}{k} x^k (1 - x)^{n - k} = x$ for $n > 0$. -/
theorem binomial_mean (n : ℕ) (hn : 0 < n) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
      ((k : ℝ) / n) * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) = x := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum_smul ℝ n)
  simp only [bernsteinPolynomial, nsmul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one] at h
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  calc
    ∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) / n) * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))
      = (∑ k ∈ Finset.range (n + 1),
          (k : ℝ) * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))) / n := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = ((n : ℝ) * x) / n := by rw [h]
    _ = x := by field_simp [hn']

/-- **Second central moment (variance of $S_n / n$)**:
$\sum_{k=0}^n \left(\frac{k}{n} - x\right)^2 \binom{n}{k} x^k (1 - x)^{n - k} = \frac{x(1-x)}{n}$
for $n > 0$. -/
theorem binomial_variance (n : ℕ) (hn : 0 < n) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
      ((k : ℝ) / n - x) ^ 2 * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) =
      x * (1 - x) / n := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.variance ℝ n)
  simp only [bernsteinPolynomial, nsmul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_natCast, Polynomial.eval_X,
    Polynomial.eval_one] at h
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  calc
    ∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) / n - x) ^ 2 * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))
      = (∑ k ∈ Finset.range (n + 1),
          ((n : ℝ) * x - k) ^ 2 * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))) /
          (n : ℝ) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp [hn']
        ring
    _ = ((n : ℝ) * x * (1 - x)) / (n : ℝ) ^ 2 := by rw [h]
    _ = x * (1 - x) / n := by field_simp [hn']

/-- **Uniform variance bound**: for $n > 0$ and every $x \in \mathbb{R}$,
$\sum_{k=0}^n \left(\frac{k}{n} - x\right)^2 \binom{n}{k} x^k (1 - x)^{n - k} \le \frac{1}{4n}$. -/
theorem binomial_variance_le (n : ℕ) (hn : 0 < n) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
      ((k : ℝ) / n - x) ^ 2 * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) ≤
      1 / (4 * (n : ℝ)) := by
  rw [binomial_variance n hn x]
  have hx : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  calc
    x * (1 - x) / n ≤ (1 / 4) / n := div_le_div_of_nonneg_right hx hn'.le
    _ = 1 / (4 * (n : ℝ)) := by ring

/-! ### Probabilistic tail bound (Bernoulli's theorem / Chebyshev step) -/

/-- **Bernoulli / Chebyshev tail bound**: for $x \in [0, 1]$, $n > 0$, and $\delta > 0$,
$$\sum_{|k/n - x| \ge \delta} \binom{n}{k} x^k (1 - x)^{n - k} \le \frac{x(1 - x)}{n \delta^2}.$$ -/
theorem bernoulli_tail_bound {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ δ ≤ |(k : ℝ) / n - x|),
      (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) ≤ x * (1 - x) / (n * δ ^ 2) := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  calc
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ δ ≤ |(k : ℝ) / n - x|),
        (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)
      ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ δ ≤ |(k : ℝ) / n - x|),
          (((k : ℝ) / n - x) ^ 2 / δ ^ 2) * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkm : δ ≤ |(k : ℝ) / n - x| := (Finset.mem_filter.1 hk).2
        have hsq : δ ^ 2 ≤ ((k : ℝ) / n - x) ^ 2 := by
          have := sq_le_sq' (by linarith [abs_nonneg ((k : ℝ) / n - x)]) hkm
          simpa only [sq_abs] using this
        have hone : 1 ≤ ((k : ℝ) / n - x) ^ 2 / δ ^ 2 := (one_le_div hδ2).2 hsq
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hone (bernstein_weight_nonneg hx)
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          (((k : ℝ) / n - x) ^ 2 / δ ^ 2) * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ ?_
        have hw := bernstein_weight_nonneg (n := n) (k := k) hx
        positivity
    _ = (∑ k ∈ Finset.range (n + 1),
          ((k : ℝ) / n - x) ^ 2 * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))) / δ ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = x * (1 - x) / (n * δ ^ 2) := by
        rw [binomial_variance n hn x, div_div]

/-- **Uniform Bernoulli / Chebyshev tail bound**: for $x \in [0, 1]$, $n > 0$, and $\delta > 0$,
$$\sum_{|k/n - x| \ge \delta} \binom{n}{k} x^k (1 - x)^{n - k} \le \frac{1}{4 n \delta^2}.$$ -/
theorem bernoulli_tail_bound_uniform {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ δ ≤ |(k : ℝ) / n - x|),
      (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) ≤ 1 / (4 * n * δ ^ 2) := by
  have hx' : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hden : (0 : ℝ) < n * δ ^ 2 := mul_pos (Nat.cast_pos.2 hn) (sq_pos_of_pos hδ)
  calc
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ δ ≤ |(k : ℝ) / n - x|),
        (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)
      ≤ x * (1 - x) / (n * δ ^ 2) := bernoulli_tail_bound hn hx hδ
    _ ≤ (1 / 4) / (n * δ ^ 2) := div_le_div_of_nonneg_right hx' hden.le
    _ = 1 / (4 * n * δ ^ 2) := by ring

/-! ### Quantitative approximation bounds -/

/-- **Bernstein's pointwise quantitative error bound**: if $|f(y)| \le M$ on $[0, 1]$ and
$|f(y) - f(x)| < \varepsilon$ whenever $y \in [0, 1]$ satisfies $|y - x| < \delta$, then for
every $n > 0$,
$$|B_n(f)(x) - f(x)| \le \varepsilon + \frac{M}{2 n \delta^2}.$$ -/
theorem bernsteinOp_sub_abs_le {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {M ε δ : ℝ} (hδ : 0 < δ) (hM : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ M)
    (hloc : ∀ y ∈ Icc (0 : ℝ) 1, |y - x| < δ → |f y - f x| < ε) :
    |bernsteinOp f n x - f x| ≤ ε + M / (2 * n * δ ^ 2) := by
  have hε0 : 0 ≤ ε := by
    have := hloc x hx (by simpa using hδ)
    linarith [abs_nonneg (f x - f x)]
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (f x)) (hM x hx)
  have hdiff :
      bernsteinOp f n x - f x =
        ∑ k ∈ Finset.range (n + 1),
          (f ((k : ℝ) / n) - f x) * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) := by
    rw [bernsteinOp]
    have h1 : f x = ∑ k ∈ Finset.range (n + 1),
        f x * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) := by
      rw [← Finset.mul_sum, binomial_sum_eq_one, mul_one]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hdiff]
  set P : ℕ → Prop := fun k ↦ |(k : ℝ) / n - x| < δ
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) P
    (fun k ↦ |f ((k : ℝ) / n) - f x| * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)))).symm
  have hnear :
      ∑ k ∈ (Finset.range (n + 1)).filter P,
        |f ((k : ℝ) / n) - f x| * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) ≤ ε := by
    calc
      ∑ k ∈ (Finset.range (n + 1)).filter P,
          |f ((k : ℝ) / n) - f x| * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))
        ≤ ∑ k ∈ (Finset.range (n + 1)).filter P,
            ε * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨hkr, hkP⟩ := Finset.mem_filter.1 hk
          have hlt := hloc ((k : ℝ) / n) (div_nat_mem_Icc hkr) hkP
          exact mul_le_mul_of_nonneg_right hlt.le (bernstein_weight_nonneg hx)
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            ε * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ ?_
          exact mul_nonneg hε0 (bernstein_weight_nonneg hx)
      _ = ε := by
          rw [← Finset.mul_sum, binomial_sum_eq_one, mul_one]
  have hfar :
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬ P k),
        |f ((k : ℝ) / n) - f x| * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) ≤
        M / (2 * n * δ ^ 2) := by
    have hfilt :
        (Finset.range (n + 1)).filter (fun k ↦ ¬ P k) =
          (Finset.range (n + 1)).filter (fun k : ℕ ↦ δ ≤ |(k : ℝ) / n - x|) := by
      ext k
      simp [P, not_lt]
    rw [hfilt]
    calc
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ δ ≤ |(k : ℝ) / n - x|),
          |f ((k : ℝ) / n) - f x| * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))
        ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ δ ≤ |(k : ℝ) / n - x|),
            (2 * M) * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkr := (Finset.mem_filter.1 hk).1
          have hbd : |f ((k : ℝ) / n) - f x| ≤ 2 * M := by
            calc
              |f ((k : ℝ) / n) - f x| ≤ |f ((k : ℝ) / n)| + |f x| := abs_sub _ _
              _ ≤ M + M := add_le_add (hM _ (div_nat_mem_Icc hkr)) (hM x hx)
              _ = 2 * M := by ring
          exact mul_le_mul_of_nonneg_right hbd (bernstein_weight_nonneg hx)
      _ = (2 * M) * ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ δ ≤ |(k : ℝ) / n - x|),
            (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * M) * (1 / (4 * n * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left (bernoulli_tail_bound_uniform hn hx hδ) (by positivity)
      _ = M / (2 * n * δ ^ 2) := by ring
  calc
    |∑ k ∈ Finset.range (n + 1),
        (f ((k : ℝ) / n) - f x) * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))|
      ≤ ∑ k ∈ Finset.range (n + 1),
          |(f ((k : ℝ) / n) - f x) * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range (n + 1),
          |f ((k : ℝ) / n) - f x| * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (bernstein_weight_nonneg hx)]
    _ = (∑ k ∈ (Finset.range (n + 1)).filter P,
            |f ((k : ℝ) / n) - f x| * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))) +
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬ P k),
            |f ((k : ℝ) / n) - f x| * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) := hsplit
    _ ≤ ε + M / (2 * n * δ ^ 2) := add_le_add hnear hfar

/-- **Uniform quantitative modulus-of-continuity bound on $[0, 1]$**: if $|f| \le M$ on $[0, 1]$
and $|f(y) - f(x)| < \varepsilon$ for all $x, y \in [0, 1]$ with $|y - x| < \delta$, then
$|B_n(f)(x) - f(x)| \le \varepsilon + \frac{M}{2 n \delta^2}$ uniformly for $x \in [0, 1]$. -/
theorem bernsteinOp_sub_abs_le_uniform {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    {M ε δ : ℝ} (hδ : 0 < δ) (hM : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ M)
    (hunif : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |y - x| < δ → |f y - f x| < ε) :
    ∀ x ∈ Icc (0 : ℝ) 1, |bernsteinOp f n x - f x| ≤ ε + M / (2 * n * δ ^ 2) :=
  fun x hx ↦ bernsteinOp_sub_abs_le hn hx hδ hM (hunif x hx)

/-- **Pointwise convergence at a point of continuity**: if $f$ is bounded on $[0, 1]$ and
continuous (within $[0, 1]$) at $x \in [0, 1]$, then $B_n(f)(x) \to f(x)$ as $n \to \infty$. -/
theorem bernsteinOp_tendsto_at_continuousWithinAt {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hcont : ContinuousWithinAt f (Icc (0 : ℝ) 1) x) :
    Tendsto (fun n ↦ bernsteinOp f n x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hloc⟩ := Metric.continuousWithinAt_iff.1 hcont (ε / 2) (half_pos hε)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (f x)) (hM x hx)
  have hlim : Tendsto (fun n : ℕ ↦ (M / (2 * δ ^ 2)) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N, hN⟩ := (eventually_atTop.1
    ((hlim.eventually_lt_const (half_pos hε)).and (eventually_gt_atTop 0)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hsmall, hnpos⟩ := hN n hn
  rw [Real.dist_eq]
  have hbd := bernsteinOp_sub_abs_le hnpos hx hδ hM fun y hy hyx ↦ by
    have := hloc hy (by simpa [Real.dist_eq] using hyx)
    simpa [Real.dist_eq] using this
  have heq : M / (2 * (n : ℝ) * δ ^ 2) = (M / (2 * δ ^ 2)) / (n : ℝ) := by ring
  linarith

/-! ### Bernstein's Main Theorem: Weierstrass Approximation on `[0, 1]` and `[a, b]` -/

/-- **Bernstein's Main Theorem (Weierstrass Approximation on $[0, 1]$, $\varepsilon$–$N$ form)**:
for every function $f : \mathbb{R} \to \mathbb{R}$ continuous on $[0, 1]$ and every
$\varepsilon > 0$, there exists $N$ such that $|B_n(f)(x) - f(x)| < \varepsilon$ for all
$n \ge N$ and all $x \in [0, 1]$. -/
theorem bernstein_weierstrass_unit_interval_eps (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0 : ℝ) 1, |bernsteinOp f n x - f x| < ε := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ M := by
    have hbdd : BddAbove ((fun y ↦ |f y|) '' Icc (0 : ℝ) 1) :=
      (hcomp.image_of_continuousOn hf.abs).bddAbove
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, fun y hy ↦ hM ⟨y, hy, rfl⟩⟩
  have huc : UniformContinuousOn f (Icc (0 : ℝ) 1) :=
    hcomp.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  have hlim : Tendsto (fun n : ℕ ↦ (M / (2 * δ ^ 2)) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hlim.eventually_lt_const (half_pos hε)).and (eventually_gt_atTop 0))
  refine ⟨N, fun n hn x hx ↦ ?_⟩
  obtain ⟨hsmall, hnpos⟩ := hN n hn
  have hbd := bernsteinOp_sub_abs_le_uniform hnpos hδ hM
    (fun u hu v hv huv ↦ by
      have := hunif v hv u hu (by simpa [Real.dist_eq] using huv)
      simpa [Real.dist_eq] using this)
    x hx
  have heq : M / (2 * (n : ℝ) * δ ^ 2) = (M / (2 * δ ^ 2)) / (n : ℝ) := by ring
  linarith

/-- **Bernstein's Main Theorem (Weierstrass Approximation on $[0, 1]$, `TendstoUniformlyOn`)**:
for every function $f : \mathbb{R} \to \mathbb{R}$ continuous on $[0, 1]$, the Bernstein
polynomials $B_n(f)$ converge uniformly to $f$ on $[0, 1]$. -/
theorem bernstein_weierstrass_unit_interval (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    TendstoUniformlyOn (fun n x ↦ bernsteinOp f n x) f atTop (Icc (0 : ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := bernstein_weierstrass_unit_interval_eps f hf hε
  refine eventually_atTop.2 ⟨N, fun n hn x hx ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact hN n hn x hx

/-- **Weierstrass Approximation Theorem on any compact interval $[a, b]$** (derived from
Bernstein's theorem on $[0, 1]$ by affine rescaling): every function continuous on $[a, b]$
can be uniformly approximated to within any $\varepsilon > 0$ by a polynomial. -/
theorem weierstrass_approximation_Icc (a b : ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ x ∈ Icc a b, |p.eval x - f x| < ε := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hba_pos : 0 < b - a := sub_pos.2 hab
    set g : ℝ → ℝ := fun t ↦ f (a + t * (b - a))
    have hg : ContinuousOn g (Icc (0 : ℝ) 1) := by
      refine hf.comp (by fun_prop) fun t ht ↦ ?_
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    obtain ⟨N, hN⟩ := bernstein_weierstrass_unit_interval_eps g hg hε
    refine ⟨(bernsteinPoly g N).comp
      (Polynomial.C (1 / (b - a)) * (Polynomial.X - Polynomial.C a)), fun x hx ↦ ?_⟩
    set t : ℝ := (x - a) / (b - a)
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.2 hx.1) hba_pos.le,
        (div_le_one hba_pos).2 (sub_le_sub_right hx.2 a)⟩
    have htx : a + t * (b - a) = x := by
      simp only [t]
      field_simp [hba_pos.ne']
      ring
    have heval : ((bernsteinPoly g N).comp
        (Polynomial.C (1 / (b - a)) * (Polynomial.X - Polynomial.C a))).eval x =
        bernsteinOp g N t := by
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, bernsteinPoly_eval]
      congr 1
      simp only [t]
      ring
    rw [heval]
    simpa only [g, htx] using hN N le_rfl t ht
  · refine ⟨Polynomial.C (f a), fun x hx ↦ ?_⟩
    have hxa : x = a := le_antisymm hx.2 hx.1
    simpa [hxa] using hε
  · refine ⟨0, fun x hx ↦ ?_⟩
    linarith [hx.1, hx.2]

/-! ### Shape-preserving properties of Bernstein polynomials -/

/-- **Positivity**: if $f \ge 0$ on $[0, 1]$, then $B_n(f)(x) \ge 0$ for all $x \in [0, 1]$. -/
theorem bernsteinOp_nonneg (f : ℝ → ℝ) (n : ℕ) (hf : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f y)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ bernsteinOp f n x := by
  rw [bernsteinOp]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have h1 : 0 ≤ f ((k : ℝ) / n) := hf _ (div_nat_mem_Icc hk)
  have h2 : 0 ≤ (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := bernstein_weight_nonneg hx
  have hmul := mul_nonneg h1 h2
  linarith [show f ((k : ℝ) / n) * (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) =
      f ((k : ℝ) / n) * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) by ring]

/-- **Monotonicity**: if $f \le g$ on $[0, 1]$, then $B_n(f)(x) \le B_n(g)(x)$ for all
$x \in [0, 1]$. -/
theorem bernsteinOp_mono (f g : ℝ → ℝ) (n : ℕ) (hfg : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ g y)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    bernsteinOp f n x ≤ bernsteinOp g n x := by
  rw [bernsteinOp, bernsteinOp]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have h1 : f ((k : ℝ) / n) ≤ g ((k : ℝ) / n) := hfg _ (div_nat_mem_Icc hk)
  have h2 : 0 ≤ (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := bernstein_weight_nonneg hx
  have hmul := mul_le_mul_of_nonneg_right h1 h2
  linarith [show f ((k : ℝ) / n) * (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) =
      f ((k : ℝ) / n) * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) by ring,
    show g ((k : ℝ) / n) * (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) =
      g ((k : ℝ) / n) * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) by ring]

/-- **Left endpoint interpolation**: $B_n(f)(0) = f(0)$ for every $n \in \mathbb{N}$. -/
theorem bernsteinOp_zero (f : ℝ → ℝ) (n : ℕ) : bernsteinOp f n 0 = f 0 := by
  rw [← bernsteinPoly_eval, bernsteinPoly, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, bernsteinPolynomial.eval_at_0]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    simp [hk0]
  · simp

/-- **Right endpoint interpolation**: $B_n(f)(1) = f(1)$ for every $n > 0$. -/
theorem bernsteinOp_one (f : ℝ → ℝ) {n : ℕ} (hn : 0 < n) : bernsteinOp f n 1 = f 1 := by
  rw [← bernsteinPoly_eval, bernsteinPoly, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, bernsteinPolynomial.eval_at_1]
  rw [Finset.sum_eq_single n]
  · simp [Nat.cast_ne_zero.2 hn.ne']
  · intro k _ hkn
    simp [hkn]
  · simp

end SovietLean.Bernstein1912
