module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Markov (1906), *Extension of the law of large numbers to quantities depending on each other*

Entry: `entries/probability/1906-markov-law-large-numbers-dependent/`.

A. A. Markov, «Распространение закона больших чисел на величины, зависящие друг от друга»,
Izvestiya Fiz.-Mat. Obshchestva pri Kazanskom Universitete, 2nd series, 15 (1906), no. 4,
135–156. The paper in which Markov chains first appear.

## The paper

**Introduction.** Chebyshev's proof of the law of large numbers works whenever the expectation
of the square of `(x₁ + ⋯ + xₙ) - (a₁ + ⋯ + aₙ)` (`aᵢ` the expectation of `xᵢ`) grows more slowly
than `n²`. Markov shows that this happens in some cases where the `xᵢ` depend on each other.

**§1.** Write `zᵢ = xᵢ - aᵢ`. If the expectation of each product `z_l z_k` (`l ≠ k`) is
negative, then `E (z₁ + ⋯ + zₙ)² < ∑ E z_k²`. Markov gets the sign from an inequality of
Chebyshev for oppositely ordered sequences, and uses the identity
`(z₁ + ⋯ + zₙ)² = ∑ z_k² + 2 z₁ z₂ + 2 (z₁ + z₂) z₃ + ⋯` (p. 138). Example: an urn.

**§2.** The first Markov chain. Trials are linked so that the probability of the event `A` at a
trial is `p'` if `A` occurred at the immediately preceding trial and `p''` otherwise, whatever
the earlier results; with no information, `A` has the same probability `p` at every trial, and
`p = p p' + q p''`. Markov finds the probability `R_m` of `A` at trial `l + m` given `A` at trial
`l`: `R_{m+1} = p'' + (p' - p'') R_m`, `R_m = p + q (p' - p'')^m`. Hence
`E z_l z_k = p q (p' - p'')^{k-l}`, `E (z₁ + ⋯ + zₙ)² < n p q` if `p' < p''` and
`< n p q (1 + p' - p'')/(1 - p' + p'')` if `p' > p''`, and the law of large numbers holds: the
frequency of `A` tends to `p` in probability.

**§3.** The probability generating function `Ω_k = ∑_{m=0}^k P_{m,k} ξ^m` for the number of
occurrences of `A` in `k` trials, splitting `P_{m,k} = V_{m,k} + U_{m,k}` by the outcome of the
last trial. From the §2 chain hypotheses, `U_{m,k}` and `V_{m,k}` satisfy coupled first-order
recurrences, yielding `Ω_{k+2} - (p' ξ + q'') Ω_{k+1} + (p' - p'') ξ Ω_k = 0` and the generating
function identity
`∑_{k=0}^∞ Ω_k t^k = (1 + (p'' - p')(q ξ + p) t) / (1 - (p' ξ + q'') t + (p' - p'') ξ t²)`.

**§4.** The Pólya-type urn (initially `a` white and `b` black balls; each ball drawn is returned
with another of the same colour), for which `P^{a,b}_{m,n}` has an explicit rising-factorial
formula, exact variance `n a b (n + a + b) / ((a + b)² (a + b + 1))`, uniform distribution for
`a = b = 1`, and the law of large numbers fails (the frequency `m / n` cannot concentrate around
`a / (a + b)` or any other constant `g`).

**§5.** The general chain: `x_{k+1}` is independent of `x₁, …, x_{k-1}` once `x_k` is known, with
transition probabilities `p_{α,γ}`, all positive. The conditional expectations
`A^{(i)}_α = ∑_γ p_{α,γ} A^{(i-1)}_γ` contract: the spread `Δ^{(i)}` satisfies
`Δ^{(i)} < H Δ^{(i-1)}` with `0 < H < 1`, so all `A^{(i)}_α` and `a_{k+i}` tend to one limit `a`.
Then `|E z_k (z₁ + ⋯ + z_{k-1})| < D (H + ⋯ + H^{k-1})`, `E (z₁ + ⋯ + zₙ)² < G n`, and the
arithmetic mean tends to `a` in probability: "independence of the quantities is not a necessary
condition for the law of large numbers".

## Formal version

| Paper | Lean | Status |
|---|---|---|
| Introduction: Chebyshev's principle | `chebyshev_principle` | proved |
| p. 138: the identity for `(z₁ + ⋯ + zₙ)²` | `sq_sum_eq`, `integral_dev_sq` | proved |
| p. 138: Chebyshev's inequality for oppositely ordered sequences | `chebyshev_sum_le` | proved |
| §1: negative products ⇒ law of large numbers | `lln_of_cov_nonpos` | proved |
| §5 (end), §2: geometric decay of `E z_l z_k` ⇒ LLN | `lln_of_cov_decay` | proved |
| §2, p. 140: `p = p p' + q p''` | `IsSimpleChain.stationary` | proved |
| §2, p. 141: `R_m = p + q (p' - p'')^m` | `R_eq`, `IsSimpleChain.prob_both` | proved |
| §2, p. 142: `E z_l z_k = p q (p' - p'')^{k-l}` | `IsSimpleChain.cov_eq` | proved |
| §2, p. 142: the bound for `p' ≤ p''` | `IsSimpleChain.second_moment_le_of_nonpos` | proved |
| §2, p. 142: the bound for `p' ≥ p''` | `IsSimpleChain.second_moment_le_of_nonneg` | proved |
| §2: law of large numbers for the simple chain | `IsSimpleChain.lln` | proved |
| §3, p. 143: `P_{m,k} = V_{m,k} + U_{m,k}` | `IsSimpleChain.P_prob_eq_add` | proved |
| §3, p. 143: recurrences for `U`, `V` | `U_prob_recurrence`, `V_prob_recurrence` | proved |
| §3, p. 144: recurrences for `Φ`, `Ψ`, `Ω` | `Omega_recurrence`, `Omega_pgf_recurrence` | proved |
| §3, p. 145: numerator `A + B t` & `∑ Ω_k t^k` | `numerator_B`, `Omega_pgf_hasSum` | proved |
| §4, p. 146: formula for `P^{a,b}_{m,n}` & shift | `polyaProb_eq`, `polyaProb_mul_shift` | proved |
| §4, pp. 146–147: mean, variance of Pólya's urn | `polya_mean`, `polya_variance` | proved |
| §4, pp. 148–149: mode & case `a = b = 1` | `polyaProb_le_succ_iff`, `polyaProb_one_one` | proved |
| §4, pp. 147–148: failure of the LLN | `polya_tail_lower_bound`, `polya_not_lln` | proved |
| §5, p. 152: `A^{(i)}` lies between the extremes of `A^{(i-1)}` | `T_mem` | proved |
| §5, p. 153: `A^{(i)}_α - A^{(i)}_β ≤ h Δ^{(i-1)}`, `h < 1` | `T_sub_le`, `h_lt_one` | proved |
| §5, p. 154: a constant `H < 1` | `exists_H` | proved |
| §5, p. 154: one limit, `Δ^{(i)} ≤ C H^i` | `iterate_spread`, `iterate_tendsto` | proved |
| §5, p. 155: `|E z_l z_{l+i}| ≤ D H^i` | `IsChain.abs_cov_le` | proved |
| §5: law of large numbers for a chain | `IsChain.lln` | proved |

## How the formal statements match the source

* **Probability.** Markov's "mathematical expectation" is the integral against a probability
  measure `μ`; "with probability arbitrarily close to certainty, the arithmetic mean differs
  arbitrarily little from …" is convergence in probability:
  `μ.real {ω | ε ≤ |(x₀ + ⋯ + x_{n-1})/n - a|} → 0` for every `ε > 0`. Trials and quantities are
  numbered from `0` instead of `1`.
* **Chebyshev's principle** is stated with the hypothesis
  `E((x₀ + ⋯ + x_{n-1}) - (a₀ + ⋯ + a_{n-1}))² / n² → 0`, exactly as in the introduction, and
  proved with Markov's (Chebyshev's) inequality on the square. The variables are assumed square
  integrable (`MemLp _ 2`), which the paper takes for granted.
* **§1.** The paper assumes that increasing any one of the quantities lowers the expectations
  of the others, and deduces `E z_l z_k < 0` from Chebyshev's inequality. We prove that
  inequality in its weighted form (`chebyshev_sum_le`) and, separately, the conclusion
  (`lln_of_cov_nonpos`) from `E z_l z_k ≤ 0`; we do not formalize the passage from the
  monotonicity of conditional expectations to the sign of `E z_l z_k` for general random
  variables. Instead of "`E z_n²` remains finite" we assume a uniform bound, which is what the
  argument uses; and since the paper compares the mean with the mean of the expectations, we
  assume the expectations converge to a limit `a`.
* **§2.** `IsSimpleChain μ X p p₁ p₂` (with `p₁ = p'`, `p₂ = p''`) records the hypotheses: `X k`
  is `1` or `0` as `A` occurs at trial `k` or not; `P(X k = 1) = p` for all `k`; and for every
  event `E` determined by trials `0, …, k`,
  `P(E, X k = 1, X (k+1) = 1) = p' P(E, X k = 1)` and the same with `0` and `p''`. This is
  "probability `p'` if `A` occurred at the immediately preceding trial and `p''` otherwise,
  whatever the results of the other preceding trials". The relation `p = p p' + q p''` is then
  derived, not assumed. The law of large numbers needs `|p' - p''| < 1`, which the paper
  assumes tacitly (it divides by `1 - p' + p''`).
* **§3.** Under `IsSimpleChain`, `P_prob μ X m k` is `P(∑_{i<k} X_i = m)`, while `U_prob μ X m k`
  and `V_prob μ X m k` intersect this event with `{X (k-1) = 0}` and `{X (k-1) = 1}` respectively.
  Since `{∑_{i<k} X_i = m}` is measurable with respect to `past X (k - 1)`, the §2 chain hypotheses
  directly yield the recurrences for `U_{m,k}`, `V_{m,k}`, `Φ_k`, `Ψ_k`, and `Ω_k` (including
  `k = 0` with `Ω_0 = 1`), and the convergent generating function identity `Omega_pgf_hasSum` for
  `|ξ| ≤ 1`, `|t| < 1`.
* **§4.** `polyaProb a b m n` is defined directly by the urn transition on the first draw (draw
  white with probability `a / (a + b)` and add a white ball, or black with probability
  `b / (a + b)` and add a black ball). From this definition we prove `∑_{m=0}^n P^{a,b}_{m,n} = 1`,
  Markov's closed-form rising-factorial formula (`polyaProb_eq`), the forward-step urn recurrence
  (`polyaProb_step`), his factorial shift identities, his exact variance formula (`polya_variance`),
  the mode inequality (`polyaProb_le_succ_iff`), the uniform case `a = b = 1` (`polyaProb_one_one`),
  and his proof that the law of large numbers fails (`polya_tail_lower_bound`, `polya_not_lln`, and
  `polya_not_lln_any_limit`).
* **§5.** `IsChain μ X P`: `X k` takes values in a finite set `S` of labels (the paper's
  `α, β, γ, …`), `P α γ = p_{α,γ}` does not depend on `k`, and
  `P(E, X k = α, X (k+1) = γ) = p_{α,γ} P(E, X k = α)` for every event `E` determined by
  `X 0, …, X k`. The numerical value of the quantity is `v (X k)`; the paper writes `α` for both
  the label and the value. The paper allows "α, β, γ, …" without saying the list is finite; the
  argument (a constant `H < 1` bounding every `h`) needs finitely many values, and we assume it.
  The initial law `p^{(1)}` is arbitrary. The paper's `A^{(i)}_α` is `(T P)^[i] v α`, its `h` is
  `h P α β`, and its `C` is `M - m` for bounds `m ≤ v ≤ M`.
* **Strict versus non-strict.** Most of the paper's inequalities `<` are proved as `≤`; Markov's
  §4 reverse Chebyshev bound (`polya_tail_lower_bound`) is proved as a strict inequality `<`.

## What is not formalized

In §1, the passage from "a larger `x_l` lowers the conditional expectation of `x_k`" to
`E z_l z_k < 0` for general random variables and the topped-up urn example without replacement are
not formalized.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace SovietLean.Markov1906

/-! ## The identity on p. 138 -/

/-- p. 138: `(z₁ + ⋯ + zₙ)² = z₁² + ⋯ + zₙ² + 2 z₁ z₂ + 2 (z₁ + z₂) z₃ + ⋯`. -/
theorem sq_sum_eq {R : Type*} [CommRing R] (z : ℕ → R) (n : ℕ) :
    (∑ k ∈ range n, z k) ^ 2 = ∑ k ∈ range n, (z k ^ 2 + 2 * (∑ l ∈ range k, z l) * z k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, ← ih]; ring

/-- `x^k + x^{k-1} + ⋯ + x = x (1 + x + ⋯ + x^{k-1})`. -/
theorem sum_pow_sub {R : Type*} [CommSemiring R] (x : R) (k : ℕ) :
    ∑ l ∈ range k, x ^ (k - l) = x * ∑ j ∈ range k, x ^ j := by
  rw [mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun j hj ↦ ?_
  have : j < k := mem_range.1 hj
  rw [← pow_succ']; congr 1; omega

/-! ## Chebyshev's principle (introduction) -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The deviation `(x₁ - a₁) + ⋯ + (xₙ - aₙ)` of the sum from the sum of expectations. -/
noncomputable def dev (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range n, (X i ω - ∫ ω', X i ω' ∂μ)

/-- **Chebyshev's principle**, as stated in the introduction: if the mathematical expectation of
the square of `(x₁ + ⋯ + xₙ) - (a₁ + ⋯ + aₙ)` divided by `n²` tends to zero, then for every
`ε > 0` the probability that the arithmetic mean of `x₁, …, xₙ` differs from the arithmetic
mean of `a₁, …, aₙ` by at least `ε` tends to zero. -/
theorem chebyshev_principle (X : ℕ → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (h : Tendsto (fun n : ℕ ↦ (∫ ω, dev (μ := μ) X n ω ^ 2 ∂μ) / (n : ℝ) ^ 2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ μ.real {ω | ε ≤ |(∑ i ∈ range n, X i ω) / n
        - (∑ i ∈ range n, ∫ ω', X i ω' ∂μ) / n|}) atTop (𝓝 0) := by
  have hD : ∀ n, MemLp (dev (μ := μ) X n) 2 μ := fun n ↦ by
    have : dev (μ := μ) X n = ∑ i ∈ range n, (X i - fun _ ↦ ∫ ω', X i ω' ∂μ) := by
      funext ω; simp [dev, Finset.sum_apply]
    rw [this]; exact memLp_finsetSum' _ fun i _ ↦ (hX i).sub (memLp_const _)
  have hbound : ∀ n : ℕ, 1 ≤ n → μ.real {ω | ε ≤ |(∑ i ∈ range n, X i ω) / n
        - (∑ i ∈ range n, ∫ ω', X i ω' ∂μ) / n|}
        ≤ (∫ ω, dev (μ := μ) X n ω ^ 2 ∂μ) / (n : ℝ) ^ 2 / ε ^ 2 := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hset : {ω | ε ≤ |(∑ i ∈ range n, X i ω) / n - (∑ i ∈ range n, ∫ ω', X i ω' ∂μ) / n|}
        = {ω | (ε * n) ^ 2 ≤ dev (μ := μ) X n ω ^ 2} := by
      ext ω
      simp only [Set.mem_ofPred_eq, dev, sum_sub_distrib]
      rw [← sub_div, abs_div, abs_of_pos hn', le_div_iff₀ hn', ← sq_abs (_ - _),
        sq_le_sq₀ (by positivity) (abs_nonneg _)]
    rw [hset]
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Eventually.of_forall fun ω ↦ sq_nonneg (dev (μ := μ) X n ω)) (hD n).integrable_sq
      ((ε * n) ^ 2)
    rw [div_div, le_div_iff₀ (by positivity)]
    calc _ = (ε * n) ^ 2 * μ.real {ω | (ε * n) ^ 2 ≤ dev (μ := μ) X n ω ^ 2} := by ring
      _ ≤ _ := hm
  have hlim : Tendsto (fun n : ℕ ↦ (∫ ω, dev (μ := μ) X n ω ^ 2 ∂μ) / (n : ℝ) ^ 2 / ε ^ 2)
      atTop (𝓝 0) := by simpa using h.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn using hbound n hn

/-! ## Second moment of the deviation, term by term -/

/-- Integrating the identity of p. 138:
`E (z₁ + ⋯ + zₙ)² = ∑ₖ (E zₖ² + 2 E (z₁ + ⋯ + z_{k-1}) zₖ)`, with `zᵢ = xᵢ - aᵢ`. -/
theorem integral_dev_sq (X : ℕ → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ) (n : ℕ) :
    ∫ ω, dev (μ := μ) X n ω ^ 2 ∂μ = ∑ k ∈ range n,
      (∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ + 2 * ∑ l ∈ range k,
        ∫ ω, (X l ω - ∫ ω', X l ω' ∂μ) * (X k ω - ∫ ω', X k ω' ∂μ) ∂μ) := by
  set z : ℕ → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ with hz
  have hzL : ∀ i, MemLp (z i) 2 μ := fun i ↦ (hX i).sub (memLp_const _)
  have hprod : ∀ l k, Integrable (fun ω ↦ z l ω * z k ω) μ := fun l k ↦
    (hzL l).integrable_mul (hzL k)
  have hsq : ∀ k, Integrable (fun ω ↦ z k ω ^ 2) μ := fun k ↦ (hzL k).integrable_sq
  have : ∀ ω, dev (μ := μ) X n ω ^ 2 = ∑ k ∈ range n,
      (z k ω ^ 2 + 2 * ∑ l ∈ range k, z l ω * z k ω) := by
    intro ω
    rw [dev, sq_sum_eq (fun i ↦ z i ω) n]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, sum_mul]
  simp_rw [this]
  rw [integral_finsetSum (range n)
    (f := fun k ω ↦ z k ω ^ 2 + 2 * ∑ l ∈ range k, z l ω * z k ω)
    (fun k _ ↦ by exact (hsq k).add ((integrable_finsetSum _ fun l _ ↦ hprod l k).const_mul 2))]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_add (hsq k) ((integrable_finsetSum _ fun l _ ↦ hprod l k).const_mul 2),
    integral_const_mul, integral_finsetSum _ fun l _ ↦ hprod l k]

/-- If `E (z₁ + ⋯ + zₙ)² ≤ G n` and the expectations `aₖ` tend to a limit `a`, then the
arithmetic mean of `x₁, …, xₙ` converges in probability to `a`. -/
theorem lln_of_second_moment_le (X : ℕ → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ) (G a : ℝ)
    (hG : ∀ n : ℕ, ∫ ω, dev (μ := μ) X n ω ^ 2 ∂μ ≤ G * n)
    (ha : Tendsto (fun k ↦ ∫ ω, X k ω ∂μ) atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ μ.real {ω | ε ≤ |(∑ i ∈ range n, X i ω) / n - a|}) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ ↦ (∫ ω, dev (μ := μ) X n ω ^ 2 ∂μ) / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have hGn : Tendsto (fun n : ℕ ↦ G / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat G
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hGn
      (Eventually.of_forall fun n ↦ div_nonneg (integral_nonneg fun ω ↦ sq_nonneg _)
        (sq_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) hn']
    calc _ ≤ G * n * n := mul_le_mul_of_nonneg_right (hG n) hn'.le
      _ = _ := by ring
  have hcheb := chebyshev_principle X hX h2 (half_pos hε)
  have hces := ha.cesaro
  have hclose : ∀ᶠ n : ℕ in atTop,
      |(∑ i ∈ range n, ∫ ω', X i ω' ∂μ) / n - a| < ε / 2 := by
    have := (Metric.tendsto_nhds.1 hces) (ε / 2) (half_pos hε)
    filter_upwards [this] with n hn
    rw [Real.dist_eq] at hn
    simpa [div_eq_inv_mul] using hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcheb
    (Eventually.of_forall fun n ↦ measureReal_nonneg) ?_
  filter_upwards [hclose] with n hn
  refine measureReal_mono (fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have := abs_sub_le ((∑ i ∈ range n, X i ω) / n) ((∑ i ∈ range n, ∫ ω', X i ω' ∂μ) / n) a
  linarith

/-- **§5, final step (and §2).** If the covariances decay geometrically,
`|E zₗ zₖ| ≤ D H^{k-l}` for `l < k` with `0 ≤ H < 1`, the variances are bounded by `D`, and
the expectations `aₖ` tend to `a`, then the arithmetic mean converges in probability to `a`.
The bound `E (z₁ + ⋯ + zₙ)² ≤ G n` is the paper's, with `G = D (1 + 2H/(1-H))`. -/
theorem lln_of_cov_decay (X : ℕ → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ) {D H a : ℝ}
    (hH0 : 0 ≤ H) (hH1 : H < 1)
    (hvar : ∀ k, ∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ ≤ D)
    (hcov : ∀ l k, l < k →
      |∫ ω, (X l ω - ∫ ω', X l ω' ∂μ) * (X k ω - ∫ ω', X k ω' ∂μ) ∂μ| ≤ D * H ^ (k - l))
    (ha : Tendsto (fun k ↦ ∫ ω, X k ω ∂μ) atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ μ.real {ω | ε ≤ |(∑ i ∈ range n, X i ω) / n - a|}) atTop (𝓝 0) := by
  have hD : 0 ≤ D := (integral_nonneg fun ω ↦ sq_nonneg _).trans (hvar 0)
  refine lln_of_second_moment_le X hX (D * (1 + 2 * (H / (1 - H)))) a (fun n ↦ ?_) ha hε
  rw [integral_dev_sq X hX n]
  have hgeom : ∀ k, ∑ l ∈ range k, H ^ (k - l) ≤ H / (1 - H) := by
    intro k
    have : ∑ l ∈ range k, H ^ (k - l) = H * ∑ j ∈ range k, H ^ j := sum_pow_sub H k
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := k) hH0 hH1
    rw [← Finset.range_eq_Ico, pow_zero] at h
    rw [this]
    calc H * ∑ j ∈ range k, H ^ j ≤ H * (1 / (1 - H)) := mul_le_mul_of_nonneg_left h hH0
      _ = H / (1 - H) := by ring
  calc _ ≤ ∑ k ∈ range n, (D + 2 * (D * (H / (1 - H)))) := by
        refine sum_le_sum fun k _ ↦ add_le_add (hvar k) ?_
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc _ ≤ ∑ l ∈ range k, D * H ^ (k - l) :=
              sum_le_sum fun l hl ↦ (le_abs_self _).trans (hcov l k (mem_range.1 hl))
          _ = D * ∑ l ∈ range k, H ^ (k - l) := by rw [mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left (hgeom k) hD
    _ = _ := by simp; ring

/-- **§1.** If every product `zₗ zₖ` (`l < k`) has nonpositive expectation and the expectations
of the squares stay bounded, then `E (z₁ + ⋯ + zₙ)² ≤ ∑ E zₖ²`, so the law of large numbers
holds. -/
theorem lln_of_cov_nonpos (X : ℕ → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ) {D a : ℝ}
    (hvar : ∀ k, ∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ ≤ D)
    (hcov : ∀ l k, l < k →
      ∫ ω, (X l ω - ∫ ω', X l ω' ∂μ) * (X k ω - ∫ ω', X k ω' ∂μ) ∂μ ≤ 0)
    (ha : Tendsto (fun k ↦ ∫ ω, X k ω ∂μ) atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ μ.real {ω | ε ≤ |(∑ i ∈ range n, X i ω) / n - a|}) atTop (𝓝 0) := by
  refine lln_of_second_moment_le X hX D a (fun n ↦ ?_) ha hε
  rw [integral_dev_sq X hX n]
  calc _ ≤ ∑ k ∈ range n, D := by
        refine sum_le_sum fun k _ ↦ ?_
        have : ∑ l ∈ range k, ∫ ω, (X l ω - ∫ ω', X l ω' ∂μ) *
            (X k ω - ∫ ω', X k ω' ∂μ) ∂μ ≤ 0 :=
          sum_nonpos fun l hl ↦ hcov l k (mem_range.1 hl)
        linarith [hvar k]
    _ = D * n := by simp [mul_comm]

/-! ## §1: Chebyshev's inequality for oppositely ordered sequences (p. 138) -/

/-- The inequality of Chebyshev used on p. 138: if `z` increases while `a` decreases (on the
support of the weights), then `∑ pᵢ zᵢ aᵢ ≤ (∑ pᵢ zᵢ)(∑ pᵢ aᵢ)` for probability weights `p`.
Markov applies it with `zᵢ` the possible values of `z_l` in increasing order and `aᵢ` the
corresponding conditional expectations of `z_k`; since `∑ pᵢ aᵢ = 0`, the expectation of
`z_l z_k` is negative. -/
theorem chebyshev_sum_le {ι : Type*} (s : Finset ι) (p z a : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hp1 : ∑ i ∈ s, p i = 1)
    (hanti : ∀ i ∈ s, ∀ j ∈ s, (z i - z j) * (a i - a j) ≤ 0) :
    ∑ i ∈ s, p i * z i * a i ≤ (∑ i ∈ s, p i * z i) * (∑ i ∈ s, p i * a i) := by
  have key : ∑ i ∈ s, ∑ j ∈ s, p i * p j * ((z i - z j) * (a i - a j)) ≤ 0 :=
    sum_nonpos fun i hi ↦ sum_nonpos fun j hj ↦
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp i hi) (hp j hj)) (hanti i hi j hj)
  have expand : ∑ i ∈ s, ∑ j ∈ s, p i * p j * ((z i - z j) * (a i - a j)) =
      2 * ((∑ j ∈ s, p j) * ∑ i ∈ s, p i * z i * a i
        - (∑ i ∈ s, p i * z i) * (∑ i ∈ s, p i * a i)) := by
    have e : ∀ i j, p i * p j * ((z i - z j) * (a i - a j)) =
        p j * (p i * z i * a i) + p i * (p j * z j * a j) - (p i * z i) * (p j * a j)
          - (p i * a i) * (p j * z j) := fun i j ↦ by ring
    simp_rw [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    simp only [mul_assoc, ← mul_sum]
    ring
  rw [expand, hp1, one_mul] at key
  linarith

/-! ## §2: two trials linked in a chain -/

/-- The σ-algebra of the results of the trials `0, …, k` (the paper numbers them `1, …, k+1`). -/
abbrev past {β : Type*} [MeasurableSpace β] (X : ℕ → Ω → β) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ Set.Iic k, MeasurableSpace.comap (X j) inferInstance

theorem measurableSet_past {β : Type*} [MeasurableSpace β] (X : ℕ → Ω → β) {j k : ℕ}
    (hjk : j ≤ k) {s : Set β} (hs : MeasurableSet s) : MeasurableSet[past X k] (X j ⁻¹' s) := by
  have : MeasurableSpace.comap (X j) inferInstance ≤ past X k :=
    le_iSup₂ (f := fun j (_ : j ∈ Set.Iic k) ↦
      MeasurableSpace.comap (X j) (inferInstance : MeasurableSpace β)) j (by simpa using hjk)
  exact this _ ⟨s, hs, rfl⟩

/-- **The hypotheses of §2.** `X k` is `1` if the event `A` occurs at trial `k` and `0`
otherwise. While the results of all trials are unknown, `A` has the same probability `p` at
every trial. Given the results of trials `0, …, k`, the probability of `A` at trial `k + 1` is
`p₁` (the paper's `p'`) if `A` occurred at trial `k` and `p₂` (the paper's `p''`) if not,
"whatever the results of the other preceding trials": the identities hold for every event `E`
determined by trials `0, …, k`. -/
structure IsSimpleChain (μ : Measure Ω) (X : ℕ → Ω → ℝ) (p p₁ p₂ : ℝ) : Prop where
  measurable : ∀ k, Measurable (X k)
  zero_or_one : ∀ k ω, X k ω = 0 ∨ X k ω = 1
  prob : ∀ k, μ.real {ω | X k ω = 1} = p
  after_one : ∀ k (E : Set Ω), MeasurableSet[past X k] E →
    μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 1}) = p₁ * μ.real (E ∩ {ω | X k ω = 1})
  after_zero : ∀ k (E : Set Ω), MeasurableSet[past X k] E →
    μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 1}) = p₂ * μ.real (E ∩ {ω | X k ω = 0})

/-- The paper's `R_m`: the probability of `A` at trial `l + m` when `A` occurred at trial `l`.
`R₀ = 1`, and `R_{m+1} = R_m p' + (1 - R_m) p'' = p'' + (p' - p'') R_m` (p. 141). -/
def R (p₁ p₂ : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => p₂ + (p₁ - p₂) * R p₁ p₂ m

theorem R_one (p₁ p₂ : ℝ) : R p₁ p₂ 1 = p₁ := by simp [R]

/-- p. 141: `R_m = p + C (p' - p'')^m` with `C = 1 - p = q`, using `p = p p' + q p''`. -/
theorem R_eq {p p₁ p₂ : ℝ} (hp : p = p * p₁ + (1 - p) * p₂) (m : ℕ) :
    R p₁ p₂ m = p + (1 - p) * (p₁ - p₂) ^ m := by
  induction m with
  | zero => simp [R]
  | succ m ih => rw [R, ih, pow_succ]; linear_combination (-1 : ℝ) * hp

namespace IsSimpleChain

variable {X : ℕ → Ω → ℝ} {p p₁ p₂ : ℝ}

theorem measurableSet_eq (h : IsSimpleChain μ X p p₁ p₂) (k : ℕ) (c : ℝ) :
    MeasurableSet {ω | X k ω = c} :=
  h.measurable k (measurableSet_singleton c)

theorem eq_indicator (h : IsSimpleChain μ X p p₁ p₂) (k : ℕ) :
    X k = Set.indicator {ω | X k ω = 1} 1 := by
  funext ω
  rcases h.zero_or_one k ω with h0 | h1
  · simp [Set.indicator, h0]
  · simp [Set.indicator, h1]

theorem zero_eq_diff (h : IsSimpleChain μ X p p₁ p₂) (E : Set Ω) (k : ℕ) :
    E ∩ {ω | X k ω = 0} = E \ {ω | X k ω = 1} := by
  ext ω
  rcases h.zero_or_one k ω with h0 | h1 <;> simp [*]

theorem zero_eq_compl (h : IsSimpleChain μ X p p₁ p₂) (k : ℕ) :
    {ω | X k ω = 0} = {ω | X k ω = 1}ᶜ := by
  ext ω
  rcases h.zero_or_one k ω with h0 | h1 <;> simp [*]

/-- p. 140: `p = p p' + q p''`. -/
theorem stationary (h : IsSimpleChain μ X p p₁ p₂) : p = p * p₁ + (1 - p) * p₂ := by
  have h1 := h.after_one 0 Set.univ MeasurableSet.univ
  have h0 := h.after_zero 0 Set.univ MeasurableSet.univ
  simp only [Set.univ_inter, zero_add] at h1 h0
  rw [h.zero_eq_compl 0, measureReal_compl (h.measurableSet_eq 0 1), h.prob 0,
    probReal_univ] at h0
  rw [h.prob 0] at h1
  have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := {ω | X 1 ω = 1})
    (h.measurableSet_eq 0 1)
  rw [h.prob 1, Set.inter_comm, Set.sdiff_eq, Set.inter_comm _ {ω | X 0 ω = 1}ᶜ, h1, h0]
    at hsplit
  linarith

theorem integrable_ind (_h : IsSimpleChain μ X p p₁ p₂) {s : Set Ω} (hs : MeasurableSet s) :
    Integrable (s.indicator (1 : Ω → ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator hs

theorem memLp (h : IsSimpleChain μ X p p₁ p₂) (k : ℕ) : MemLp (X k) 2 μ := by
  refine MemLp.of_bound (h.measurable k).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ ?_)
  rcases h.zero_or_one k ω with h0 | h1 <;> simp [*]

/-- p. 140: `a_l = p`. -/
theorem integral_eq (h : IsSimpleChain μ X p p₁ p₂) (k : ℕ) : ∫ ω, X k ω ∂μ = p := by
  rw [h.eq_indicator k, integral_indicator_one (h.measurableSet_eq k 1), h.prob k]

/-- p. 141: the probability that `A` occurs at both trials `l` and `l + m` is `p R_m`. -/
theorem prob_both (h : IsSimpleChain μ X p p₁ p₂) (l m : ℕ) :
    μ.real ({ω | X l ω = 1} ∩ {ω | X (l + m) ω = 1}) = p * R p₁ p₂ m := by
  induction m with
  | zero => simp [R, h.prob l]
  | succ m ih =>
    set E := {ω | X l ω = 1}
    set T := {ω | X (l + m) ω = 1}
    set B := {ω | X (l + m + 1) ω = 1}
    have hE : MeasurableSet[past X (l + m)] E :=
      measurableSet_past X (by omega) (measurableSet_singleton 1)
    have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := E ∩ B)
      (h.measurableSet_eq (l + m) 1)
    have e1 : E ∩ B ∩ T = E ∩ T ∩ B := by ext; simp [E, T, B]; tauto
    have e2 : (E ∩ B) \ T = E ∩ {ω | X (l + m) ω = 0} ∩ B := by
      rw [h.zero_eq_diff E (l + m)]; ext; simp [E, T, B]; tauto
    rw [e1, e2, h.after_one (l + m) E hE, h.after_zero (l + m) E hE, ih,
      h.zero_eq_diff E (l + m)] at hsplit
    have hE2 := measureReal_inter_add_sdiff (μ := μ) (s := E) (h.measurableSet_eq (l + m) 1)
    rw [ih, h.prob l] at hE2
    rw [show l + (m + 1) = l + m + 1 by omega, ← hsplit, R]
    have : μ.real (E \ T) = p - p * R p₁ p₂ m := by linarith
    rw [this]; ring

/-- p. 142: `E z_l z_k = p q (p' - p'')^{k - l}`, with `z = x - p`, `q = 1 - p`. -/
theorem cov_eq (h : IsSimpleChain μ X p p₁ p₂) (l m : ℕ) :
    ∫ ω, (X l ω - p) * (X (l + m) ω - p) ∂μ = p * (1 - p) * (p₁ - p₂) ^ m := by
  set A := {ω | X l ω = 1}
  set B := {ω | X (l + m) ω = 1}
  have hA := h.measurableSet_eq l 1
  have hB := h.measurableSet_eq (l + m) 1
  have hfun : (fun ω ↦ (X l ω - p) * (X (l + m) ω - p)) = fun ω ↦
      ((A ∩ B).indicator 1 ω - p * A.indicator 1 ω) - (p * B.indicator 1 ω - p ^ 2) := by
    funext ω
    rcases h.zero_or_one l ω with h0 | h1 <;> rcases h.zero_or_one (l + m) ω with h0' | h1' <;>
      simp [A, B, Set.indicator, *] <;> ring
  rw [hfun, integral_sub, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_indicator_one (hA.inter hB), integral_indicator_one hA, integral_indicator_one hB,
    prob_both h l m, h.prob l, h.prob (l + m), R_eq h.stationary m]
  · simp; ring
  all_goals first
    | exact (h.integrable_ind (hA.inter hB)).sub ((h.integrable_ind hA).const_mul p)
    | exact ((h.integrable_ind hB).const_mul p).sub (integrable_const _)
    | exact h.integrable_ind (hA.inter hB)
    | exact (h.integrable_ind hA).const_mul p
    | exact (h.integrable_ind hB).const_mul p
    | exact integrable_const _

theorem prob_mem_Icc (h : IsSimpleChain μ X p p₁ p₂) : 0 ≤ p ∧ p ≤ 1 := by
  rw [← h.prob 0]; exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- `E z_l z_k = p q (p' - p'')^{k-l}` for `l ≤ k`, with `z_i = x_i - a_i`. -/
theorem cov_eq' (h : IsSimpleChain μ X p p₁ p₂) {l k : ℕ} (hlk : l ≤ k) :
    ∫ ω, (X l ω - ∫ ω', X l ω' ∂μ) * (X k ω - ∫ ω', X k ω' ∂μ) ∂μ
      = p * (1 - p) * (p₁ - p₂) ^ (k - l) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlk
  rw [h.integral_eq, h.integral_eq, h.cov_eq l m, Nat.add_sub_cancel_left]

theorem var_eq (h : IsSimpleChain μ X p p₁ p₂) (k : ℕ) :
    ∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ = p * (1 - p) := by
  simpa [sq] using h.cov_eq' (le_refl k)

/-- p. 142, the case `p' < p''`: `E (z₁ + ⋯ + zₙ)² ≤ n p q`. -/
theorem second_moment_le_of_nonpos (h : IsSimpleChain μ X p p₁ p₂)
    (hδ1 : -1 < p₁ - p₂) (hδ0 : p₁ - p₂ ≤ 0) (n : ℕ) :
    ∫ ω, dev (μ := μ) X n ω ^ 2 ∂μ ≤ n * (p * (1 - p)) := by
  have hpq : 0 ≤ p * (1 - p) := mul_nonneg h.prob_mem_Icc.1 (by linarith [h.prob_mem_Icc.2])
  rw [integral_dev_sq X h.memLp n]
  calc _ ≤ ∑ k ∈ range n, p * (1 - p) := by
        refine sum_le_sum fun k _ ↦ ?_
        rw [h.var_eq, sum_congr rfl fun l hl ↦ h.cov_eq' (mem_range.1 hl).le, ← mul_sum,
          sum_pow_sub]
        have hg : 0 ≤ ∑ j ∈ range k, (p₁ - p₂) ^ j := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · exact (geom_sum_pos' (by linarith) hk.ne').le
        have : p * (1 - p) * ((p₁ - p₂) * ∑ j ∈ range k, (p₁ - p₂) ^ j) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hpq (mul_nonpos_of_nonpos_of_nonneg hδ0 hg)
        linarith
    _ = _ := by simp

/-- p. 142, the case `p' > p''`: `E (z₁ + ⋯ + zₙ)² ≤ n p q (1 + p' - p'')/(1 - p' + p'')`. -/
theorem second_moment_le_of_nonneg (h : IsSimpleChain μ X p p₁ p₂)
    (hδ0 : 0 ≤ p₁ - p₂) (hδ1 : p₁ - p₂ < 1) (n : ℕ) :
    ∫ ω, dev (μ := μ) X n ω ^ 2 ∂μ ≤
      n * (p * (1 - p) * (1 + p₁ - p₂) / (1 - p₁ + p₂)) := by
  have hpq : 0 ≤ p * (1 - p) := mul_nonneg h.prob_mem_Icc.1 (by linarith [h.prob_mem_Icc.2])
  set δ := p₁ - p₂ with hδ
  have hpos : 0 < 1 - δ := by linarith
  rw [integral_dev_sq X h.memLp n]
  calc _ ≤ ∑ k ∈ range n, p * (1 - p) * (1 + 2 * (δ / (1 - δ))) := by
        refine sum_le_sum fun k _ ↦ ?_
        rw [h.var_eq, sum_congr rfl fun l hl ↦ h.cov_eq' (mem_range.1 hl).le, ← mul_sum,
          sum_pow_sub]
        have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := k) hδ0 hδ1
        rw [← Finset.range_eq_Ico, pow_zero] at hg
        have : δ * ∑ j ∈ range k, δ ^ j ≤ δ / (1 - δ) := by
          calc _ ≤ δ * (1 / (1 - δ)) := mul_le_mul_of_nonneg_left hg hδ0
            _ = _ := by ring
        nlinarith
    _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        congr 1
        rw [show 1 + p₁ - p₂ = 1 + δ by ring, show 1 - p₁ + p₂ = 1 - δ by ring]
        field_simp
        ring

/-- **§2, the law of large numbers for the simple chain.** If `|p' - p''| < 1`, then for every
`ε > 0` the probability that the frequency of `A` in the first `n` trials differs from `p` by at
least `ε` tends to zero. -/
theorem lln (h : IsSimpleChain μ X p p₁ p₂) (hδ : |p₁ - p₂| < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ μ.real {ω | ε ≤ |(∑ i ∈ range n, X i ω) / n - p|}) atTop (𝓝 0) := by
  have hpq : 0 ≤ p * (1 - p) := mul_nonneg h.prob_mem_Icc.1 (by linarith [h.prob_mem_Icc.2])
  refine lln_of_cov_decay X h.memLp (D := p * (1 - p)) (H := |p₁ - p₂|) (abs_nonneg _) hδ
    (fun k ↦ (h.var_eq k).le) (fun l k hlk ↦ ?_) ?_ hε
  · rw [h.cov_eq' hlk.le, abs_mul, abs_of_nonneg hpq, abs_pow]
  · simp_rw [h.integral_eq]; exact tendsto_const_nhds

end IsSimpleChain

/-! ## §3: the generating function (algebraic part) -/

/-- p. 144: from `Φ_k = q' Ψ_{k-1} + q'' Φ_{k-1}` and `Ψ_k = p' ξ Ψ_{k-1} + p'' ξ Φ_{k-1}` (p. 143,
with `q' = 1 - p'`, `q'' = 1 - p''`), the sum `Ω_k = Φ_k + Ψ_k` satisfies
`Ω_{k+1} - (p' ξ + q'') Ω_k + (p' - p'') ξ Ω_{k-1} = 0`. -/
theorem Omega_recurrence {R : Type*} [CommRing R] (p₁ p₂ ξ : R) (Φ Ψ : ℕ → R)
    (hΦ : ∀ k, Φ (k + 1) = (1 - p₁) * Ψ k + (1 - p₂) * Φ k)
    (hΨ : ∀ k, Ψ (k + 1) = p₁ * ξ * Ψ k + p₂ * ξ * Φ k) (k : ℕ) :
    (Φ (k + 2) + Ψ (k + 2)) - (p₁ * ξ + (1 - p₂)) * (Φ (k + 1) + Ψ (k + 1))
      + (p₁ - p₂) * ξ * (Φ k + Ψ k) = 0 := by
  rw [hΦ (k + 1), hΨ (k + 1), hΦ k, hΨ k]; ring

/-- p. 144–145: with `Ω₀ = 1` and `Ω₁ = q + p ξ`, the numerator `A + B t` of the generating
function has `A = 1` and `B = Ω₁ - (p' ξ + q'') = (p'' - p')(q ξ + p)`, using
`p = p p' + q p''`. -/
theorem numerator_B {p p₁ p₂ ξ : ℝ} (hp : p = p * p₁ + (1 - p) * p₂) :
    ((1 - p) + p * ξ) - (p₁ * ξ + (1 - p₂)) = (p₂ - p₁) * ((1 - p) * ξ + p) := by
  linear_combination (ξ - 1) * hp

/-! ## §3: probabilistic derivation of the recurrences and generating function (pp. 143–145) -/

/-- p. 143: `P_{m,k}`, the probability that the event `A` occurs exactly `m` times in the first `k`
trials. -/
noncomputable def P_prob (μ : Measure Ω) (X : ℕ → Ω → ℝ) (m k : ℕ) : ℝ :=
  μ.real {ω | ∑ i ∈ range k, X i ω = (m : ℝ)}

/-- p. 143: `U_{m,k}`, the probability that `A` occurs `m` times in the first `k` trials and does
not occur at the last trial (defined as `0` for `k = 0`). -/
noncomputable def U_prob (μ : Measure Ω) (X : ℕ → Ω → ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => μ.real ({ω | ∑ i ∈ range (k + 1), X i ω = (m : ℝ)} ∩ {ω | X k ω = 0})

/-- p. 143: `V_{m,k}`, the probability that `A` occurs `m` times in the first `k` trials and
occurs at the last trial (defined as `0` for `k = 0`). -/
noncomputable def V_prob (μ : Measure Ω) (X : ℕ → Ω → ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => μ.real ({ω | ∑ i ∈ range (k + 1), X i ω = (m : ℝ)} ∩ {ω | X k ω = 1})

/-- p. 143: `Φ_k = ∑_{m=0}^k U_{m,k} ξ^m` (the `m = k` term vanishes for `k ≥ 1`). -/
noncomputable def Phi_pgf (μ : Measure Ω) (X : ℕ → Ω → ℝ) (ξ : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ range (k + 1), U_prob μ X m k * ξ ^ m

/-- p. 143: `Ψ_k = ∑_{m=0}^k V_{m,k} ξ^m` (the `m = 0` term vanishes for `k ≥ 1`). -/
noncomputable def Psi_pgf (μ : Measure Ω) (X : ℕ → Ω → ℝ) (ξ : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ range (k + 1), V_prob μ X m k * ξ ^ m

/-- p. 143: `Ω_k = ∑_{m=0}^k P_{m,k} ξ^m`, the probability generating function of the number of
occurrences of `A` in the first `k` trials. -/
noncomputable def Omega_pgf (μ : Measure Ω) (X : ℕ → Ω → ℝ) (ξ : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ range (k + 1), P_prob μ X m k * ξ ^ m

namespace IsSimpleChain

variable {X : ℕ → Ω → ℝ} {p p₁ p₂ : ℝ}

theorem past_le_ambient (h : IsSimpleChain μ X p p₁ p₂) (k : ℕ) :
    past X k ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun j _ ↦ (h.measurable j).comap_le

theorem measurable_sum_past (_h : IsSimpleChain μ X p p₁ p₂) (k : ℕ) :
    Measurable[past X k] (fun ω ↦ ∑ i ∈ range (k + 1), X i ω) := by
  let _ : MeasurableSpace Ω := past X k
  refine Finset.measurable_sum (range (k + 1)) fun i hi ↦ ?_
  intro s hs
  exact measurableSet_past X (Nat.lt_succ_iff.1 (mem_range.1 hi)) hs

theorem measurableSet_sum_eq_past (h : IsSimpleChain μ X p p₁ p₂) (k m : ℕ) :
    MeasurableSet[past X k] {ω | ∑ i ∈ range (k + 1), X i ω = (m : ℝ)} :=
  h.measurable_sum_past k (measurableSet_singleton (m : ℝ))

theorem measurableSet_sum_eq (h : IsSimpleChain μ X p p₁ p₂) (k m : ℕ) :
    MeasurableSet {ω | ∑ i ∈ range k, X i ω = (m : ℝ)} := by
  have hm : Measurable (fun ω ↦ ∑ i ∈ range k, X i ω) :=
    Finset.measurable_sum (range k) fun i _ ↦ h.measurable i
  exact hm (measurableSet_singleton (m : ℝ))

theorem after_one_zero (h : IsSimpleChain μ X p p₁ p₂) (k : ℕ) (E : Set Ω)
    (hE : MeasurableSet[past X k] E) :
    μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 0}) =
      (1 - p₁) * μ.real (E ∩ {ω | X k ω = 1}) := by
  have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := E ∩ {ω | X k ω = 1})
    (h.measurableSet_eq (k + 1) 1)
  rw [← h.zero_eq_diff (E ∩ {ω | X k ω = 1}) (k + 1), h.after_one k E hE] at hsplit
  linarith

theorem after_zero_zero (h : IsSimpleChain μ X p p₁ p₂) (k : ℕ) (E : Set Ω)
    (hE : MeasurableSet[past X k] E) :
    μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 0}) =
      (1 - p₂) * μ.real (E ∩ {ω | X k ω = 0}) := by
  have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := E ∩ {ω | X k ω = 0})
    (h.measurableSet_eq (k + 1) 1)
  rw [← h.zero_eq_diff (E ∩ {ω | X k ω = 0}) (k + 1), h.after_zero k E hE] at hsplit
  linarith

theorem sum_eq_nat_cast (h : IsSimpleChain μ X p p₁ p₂) (k : ℕ) (ω : Ω) :
    ∃ m : ℕ, m ≤ k ∧ ∑ i ∈ range k, X i ω = (m : ℝ) := by
  induction k with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨m, hmk, hm⟩ := ih
    rw [sum_range_succ, hm]
    rcases h.zero_or_one k ω with h0 | h1
    · exact ⟨m, by omega, by simp [h0]⟩
    · exact ⟨m + 1, by omega, by simp [h1]⟩

theorem U_prob_eq_zero_of_lt (h : IsSimpleChain μ X p p₁ p₂) {m k : ℕ} (hkm : k < m) :
    U_prob μ X m (k + 1) = 0 := by
  have hempty : {ω | ∑ i ∈ range (k + 1), X i ω = (m : ℝ)} ∩ {ω | X k ω = 0} = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hsum h0
    rw [sum_range_succ, h0, add_zero] at hsum
    obtain ⟨r, hrk, hr⟩ := h.sum_eq_nat_cast k ω
    rw [hr] at hsum
    have : r = m := Nat.cast_injective hsum
    omega
  simp [U_prob, hempty]

theorem V_prob_zero (h : IsSimpleChain μ X p p₁ p₂) (k : ℕ) :
    V_prob μ X 0 (k + 1) = 0 := by
  have hempty : {ω | ∑ i ∈ range (k + 1), X i ω = (0 : ℝ)} ∩ {ω | X k ω = 1} = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hsum h1
    rw [sum_range_succ, h1] at hsum
    obtain ⟨r, -, hr⟩ := h.sum_eq_nat_cast k ω
    rw [hr] at hsum
    have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  simp [V_prob, hempty]

/-- p. 143: `P_{m,k} = V_{m,k} + U_{m,k}` for `k ≥ 1`. -/
theorem P_prob_eq_add (h : IsSimpleChain μ X p p₁ p₂) (m k : ℕ) :
    P_prob μ X m (k + 1) = V_prob μ X m (k + 1) + U_prob μ X m (k + 1) := by
  have hsplit := measureReal_inter_add_sdiff (μ := μ)
    (s := {ω | ∑ i ∈ range (k + 1), X i ω = (m : ℝ)}) (h.measurableSet_eq k 1)
  rw [← h.zero_eq_diff _ k] at hsplit
  simpa [P_prob, U_prob, V_prob] using hsplit.symm

/-- p. 143: `U_{m,k} = q' V_{m,k-1} + q'' U_{m,k-1}` (with `q' = 1 - p'`, `q'' = 1 - p''`). -/
theorem U_prob_recurrence (h : IsSimpleChain μ X p p₁ p₂) (m k : ℕ) :
    U_prob μ X m (k + 2) =
      (1 - p₁) * V_prob μ X m (k + 1) + (1 - p₂) * U_prob μ X m (k + 1) := by
  set E := {ω | ∑ i ∈ range (k + 1), X i ω = (m : ℝ)}
  have hE : MeasurableSet[past X k] E := h.measurableSet_sum_eq_past k m
  have hset : {ω | ∑ i ∈ range (k + 2), X i ω = (m : ℝ)} ∩ {ω | X (k + 1) ω = 0} =
      E ∩ {ω | X (k + 1) ω = 0} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E]
    constructor <;> rintro ⟨hsum, h0⟩ <;> refine ⟨?_, h0⟩
    · rwa [sum_range_succ, h0, add_zero] at hsum
    · rw [sum_range_succ, h0, add_zero]; exact hsum
  have hsplit := measureReal_inter_add_sdiff (μ := μ)
    (s := E ∩ {ω | X (k + 1) ω = 0}) (h.measurableSet_eq k 1)
  have e1 : E ∩ {ω | X (k + 1) ω = 0} ∩ {ω | X k ω = 1} =
      E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 0} := by
    ext ω; simp only [Set.mem_inter_iff]; tauto
  have e2 : (E ∩ {ω | X (k + 1) ω = 0}) \ {ω | X k ω = 1} =
      E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 0} := by
    rw [h.zero_eq_diff E k]; ext ω; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
  rw [e1, e2, h.after_one_zero k E hE, h.after_zero_zero k E hE] at hsplit
  dsimp only [U_prob, V_prob]
  rw [hset]
  exact hsplit.symm

/-- p. 143: `V_{m,k} = p' V_{m-1,k-1} + p'' U_{m-1,k-1}`. -/
theorem V_prob_recurrence (h : IsSimpleChain μ X p p₁ p₂) (m k : ℕ) :
    V_prob μ X (m + 1) (k + 2) =
      p₁ * V_prob μ X m (k + 1) + p₂ * U_prob μ X m (k + 1) := by
  set E := {ω | ∑ i ∈ range (k + 1), X i ω = (m : ℝ)}
  have hE : MeasurableSet[past X k] E := h.measurableSet_sum_eq_past k m
  have hset : {ω | ∑ i ∈ range (k + 2), X i ω = ((m + 1 : ℕ) : ℝ)} ∩ {ω | X (k + 1) ω = 1} =
      E ∩ {ω | X (k + 1) ω = 1} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one, E]
    constructor <;> rintro ⟨hsum, h1⟩ <;> refine ⟨?_, h1⟩
    · rw [sum_range_succ, h1] at hsum; linarith
    · rw [sum_range_succ, h1, hsum]
  have hsplit := measureReal_inter_add_sdiff (μ := μ)
    (s := E ∩ {ω | X (k + 1) ω = 1}) (h.measurableSet_eq k 1)
  have e1 : E ∩ {ω | X (k + 1) ω = 1} ∩ {ω | X k ω = 1} =
      E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 1} := by
    ext ω; simp only [Set.mem_inter_iff]; tauto
  have e2 : (E ∩ {ω | X (k + 1) ω = 1}) \ {ω | X k ω = 1} =
      E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 1} := by
    rw [h.zero_eq_diff E k]; ext ω; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
  rw [e1, e2, h.after_one k E hE, h.after_zero k E hE] at hsplit
  dsimp only [U_prob, V_prob]
  rw [hset]
  exact hsplit.symm

/-- p. 143: `Ω_k = Φ_k + Ψ_k` for `k ≥ 1`. -/
theorem Omega_pgf_eq_add (h : IsSimpleChain μ X p p₁ p₂) (ξ : ℝ) (k : ℕ) :
    Omega_pgf μ X ξ (k + 1) = Phi_pgf μ X ξ (k + 1) + Psi_pgf μ X ξ (k + 1) := by
  simp only [Omega_pgf, Phi_pgf, Psi_pgf, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [h.P_prob_eq_add m k]; ring

/-- p. 144: `Φ_k = q' Ψ_{k-1} + q'' Φ_{k-1}` derived from the §2 chain hypotheses. -/
theorem Phi_pgf_recurrence (h : IsSimpleChain μ X p p₁ p₂) (ξ : ℝ) (k : ℕ) :
    Phi_pgf μ X ξ (k + 2) =
      (1 - p₁) * Psi_pgf μ X ξ (k + 1) + (1 - p₂) * Phi_pgf μ X ξ (k + 1) := by
  simp only [Phi_pgf, Psi_pgf]
  rw [sum_range_succ, h.U_prob_eq_zero_of_lt (by omega), zero_mul, add_zero]
  simp_rw [h.U_prob_recurrence _ k, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]

/-- p. 144: `Ψ_k = p' ξ Ψ_{k-1} + p'' ξ Φ_{k-1}` derived from the §2 chain hypotheses. -/
theorem Psi_pgf_recurrence (h : IsSimpleChain μ X p p₁ p₂) (ξ : ℝ) (k : ℕ) :
    Psi_pgf μ X ξ (k + 2) =
      p₁ * ξ * Psi_pgf μ X ξ (k + 1) + p₂ * ξ * Phi_pgf μ X ξ (k + 1) := by
  simp only [Phi_pgf, Psi_pgf]
  rw [sum_range_succ', h.V_prob_zero (k + 1), zero_mul, add_zero]
  simp_rw [h.V_prob_recurrence _ k, pow_succ']
  have : ∀ m, (p₁ * V_prob μ X m (k + 1) + p₂ * U_prob μ X m (k + 1)) * (ξ * ξ ^ m) =
      p₁ * ξ * (V_prob μ X m (k + 1) * ξ ^ m) + p₂ * ξ * (U_prob μ X m (k + 1) * ξ ^ m) :=
    fun m ↦ by ring
  simp_rw [this, sum_add_distrib, ← mul_sum]

theorem Omega_pgf_zero (_h : IsSimpleChain μ X p p₁ p₂) (ξ : ℝ) :
    Omega_pgf μ X ξ 0 = 1 := by
  simp [Omega_pgf, P_prob]

theorem Phi_pgf_one (h : IsSimpleChain μ X p p₁ p₂) (ξ : ℝ) :
    Phi_pgf μ X ξ 1 = 1 - p := by
  simp only [Phi_pgf, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, mul_one, pow_one]
  rw [h.U_prob_eq_zero_of_lt (m := 1) (k := 0) (by omega), zero_mul, add_zero]
  have hset : {ω | ∑ i ∈ range 1, X i ω = (0 : ℝ)} ∩ {ω | X 0 ω = 0} = {ω | X 0 ω = 1}ᶜ := by
    ext ω; simp [h.zero_eq_compl 0]
  simp only [U_prob, Nat.cast_zero, hset]
  rw [measureReal_compl (h.measurableSet_eq 0 1), probReal_univ, h.prob 0]

theorem Psi_pgf_one (h : IsSimpleChain μ X p p₁ p₂) (ξ : ℝ) :
    Psi_pgf μ X ξ 1 = p * ξ := by
  simp only [Psi_pgf, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, mul_one, pow_one]
  rw [h.V_prob_zero 0, zero_add]
  have hset : {ω | ∑ i ∈ range 1, X i ω = (1 : ℝ)} ∩ {ω | X 0 ω = 1} = {ω | X 0 ω = 1} := by
    ext ω; simp
  simp only [V_prob, Nat.cast_one, hset, h.prob 0]

theorem Omega_pgf_one (h : IsSimpleChain μ X p p₁ p₂) (ξ : ℝ) :
    Omega_pgf μ X ξ 1 = (1 - p) + p * ξ := by
  rw [h.Omega_pgf_eq_add ξ 0, h.Phi_pgf_one, h.Psi_pgf_one]

theorem Omega_pgf_two (h : IsSimpleChain μ X p p₁ p₂) (ξ : ℝ) :
    Omega_pgf μ X ξ 2 =
      (1 - p) * (1 - p₂) + ((1 - p) * p₂ + p * (1 - p₁)) * ξ + p * p₁ * ξ ^ 2 := by
  rw [h.Omega_pgf_eq_add ξ 1, h.Phi_pgf_recurrence ξ 0, h.Psi_pgf_recurrence ξ 0,
    h.Phi_pgf_one, h.Psi_pgf_one]
  ring

/-- p. 144: the probability generating function `Ω_k = ∑_{m=0}^k P_{m,k} ξ^m` of the §2 chain
satisfies `Ω_{k+2} - (p' ξ + q'') Ω_{k+1} + (p' - p'') ξ Ω_k = 0` for all `k ≥ 0`. -/
theorem Omega_pgf_recurrence (h : IsSimpleChain μ X p p₁ p₂) (ξ : ℝ) (k : ℕ) :
    Omega_pgf μ X ξ (k + 2) - (p₁ * ξ + (1 - p₂)) * Omega_pgf μ X ξ (k + 1)
      + (p₁ - p₂) * ξ * Omega_pgf μ X ξ k = 0 := by
  cases k with
  | zero =>
    rw [h.Omega_pgf_zero, h.Omega_pgf_one, h.Omega_pgf_two]
    ring
  | succ k =>
    rw [h.Omega_pgf_eq_add ξ (k + 2), h.Omega_pgf_eq_add ξ (k + 1), h.Omega_pgf_eq_add ξ k]
    exact Omega_recurrence p₁ p₂ ξ (fun j ↦ Phi_pgf μ X ξ (j + 1))
      (fun j ↦ Psi_pgf μ X ξ (j + 1)) (h.Phi_pgf_recurrence ξ) (h.Psi_pgf_recurrence ξ) k

theorem sum_P_prob (h : IsSimpleChain μ X p p₁ p₂) (k : ℕ) :
    ∑ m ∈ range (k + 1), P_prob μ X m k = 1 := by
  have hU : (Set.univ : Set Ω) = ⋃ m ∈ range (k + 1), {ω | ∑ i ∈ range k, X i ω = (m : ℝ)} := by
    ext ω
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    obtain ⟨m, hmk, hm⟩ := h.sum_eq_nat_cast k ω
    exact ⟨m, mem_range.2 (by omega), hm⟩
  have hdisj : Set.PairwiseDisjoint (range (k + 1) : Set ℕ)
      (fun m ↦ {ω | ∑ i ∈ range k, X i ω = (m : ℝ)}) := by
    intro m _ m' _ hne
    refine Set.disjoint_left.2 fun ω h1 h2 ↦ hne ?_
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact Nat.cast_injective (h1.symm.trans h2)
  have hmeas := measureReal_biUnion_finset (μ := μ) hdisj fun m _ ↦ h.measurableSet_sum_eq k m
  rw [← hU, probReal_univ] at hmeas
  simpa [P_prob] using hmeas.symm

theorem abs_Omega_pgf_le_one (h : IsSimpleChain μ X p p₁ p₂) {ξ : ℝ} (hξ : |ξ| ≤ 1) (k : ℕ) :
    |Omega_pgf μ X ξ k| ≤ 1 := by
  calc |Omega_pgf μ X ξ k|
      ≤ ∑ m ∈ range (k + 1), |P_prob μ X m k * ξ ^ m| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ range (k + 1), P_prob μ X m k := by
        refine sum_le_sum fun m _ ↦ ?_
        have hP0 : 0 ≤ P_prob μ X m k := measureReal_nonneg
        rw [abs_mul, abs_of_nonneg hP0, abs_pow]
        have hpow : |ξ| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg ξ) hξ
        calc P_prob μ X m k * |ξ| ^ m ≤ P_prob μ X m k * 1 :=
              mul_le_mul_of_nonneg_left hpow hP0
          _ = P_prob μ X m k := mul_one _
    _ = 1 := h.sum_P_prob k

theorem Omega_pgf_partial_sum (h : IsSimpleChain μ X p p₁ p₂) (ξ t : ℝ) (N : ℕ) :
    (1 - (p₁ * ξ + (1 - p₂)) * t + (p₁ - p₂) * ξ * t ^ 2) *
        ∑ k ∈ range (N + 2), Omega_pgf μ X ξ k * t ^ k =
      1 + (p₂ - p₁) * ((1 - p) * ξ + p) * t
        - Omega_pgf μ X ξ (N + 2) * t ^ (N + 2)
        + (p₁ - p₂) * ξ * Omega_pgf μ X ξ (N + 1) * t ^ (N + 3) := by
  induction N with
  | zero =>
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, mul_one, pow_one]
    have hrec := h.Omega_pgf_recurrence ξ 0
    have hB := numerator_B (ξ := ξ) h.stationary
    simp only [zero_add] at hrec
    rw [h.Omega_pgf_zero, h.Omega_pgf_one] at hrec ⊢
    linear_combination t ^ 2 * hrec + t * hB
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih]
    have hrec := h.Omega_pgf_recurrence ξ (N + 1)
    rw [show N + 1 + 2 = N + 3 by omega, show N + 1 + 1 = N + 2 by omega] at hrec
    rw [show N + 1 + 2 = N + 3 by omega, show N + 1 + 1 = N + 2 by omega,
      show N + 1 + 3 = N + 4 by omega]
    linear_combination t ^ (N + 3) * hrec

/-- p. 145: the generating function identity
`(1 + (p'' - p')(q ξ + p) t) / (1 - (p' ξ + q'') t + (p' - p'') ξ t²) = ∑_{k=0}^∞ Ω_k t^k`,
proved for `|ξ| ≤ 1`, `|t| < 1` whenever the denominator is nonzero. -/
theorem Omega_pgf_hasSum (h : IsSimpleChain μ X p p₁ p₂) {ξ t : ℝ} (hξ : |ξ| ≤ 1) (ht : |t| < 1)
    (hden : 1 - (p₁ * ξ + (1 - p₂)) * t + (p₁ - p₂) * ξ * t ^ 2 ≠ 0) :
    HasSum (fun k ↦ Omega_pgf μ X ξ k * t ^ k)
      ((1 + (p₂ - p₁) * ((1 - p) * ξ + p) * t) /
        (1 - (p₁ * ξ + (1 - p₂)) * t + (p₁ - p₂) * ξ * t ^ 2)) := by
  have hs : Summable (fun k ↦ Omega_pgf μ X ξ k * t ^ k) := by
    refine Summable.of_norm_bounded (g := fun k ↦ |t| ^ k)
      (summable_geometric_of_lt_one (abs_nonneg t) ht) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |Omega_pgf μ X ξ k| * |t| ^ k ≤ 1 * |t| ^ k :=
          mul_le_mul_of_nonneg_right (h.abs_Omega_pgf_le_one hξ k) (pow_nonneg (abs_nonneg t) k)
      _ = |t| ^ k := one_mul _
  have hpow : Tendsto (fun N : ℕ ↦ |t| ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg t) ht
  have hrem1 : Tendsto (fun N : ℕ ↦ Omega_pgf μ X ξ (N + 2) * t ^ (N + 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) (hpow.comp (tendsto_add_atTop_nat 2))
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |Omega_pgf μ X ξ (N + 2)| * |t| ^ (N + 2) ≤ 1 * |t| ^ (N + 2) :=
          mul_le_mul_of_nonneg_right (h.abs_Omega_pgf_le_one hξ (N + 2))
            (pow_nonneg (abs_nonneg t) _)
      _ = |t| ^ (N + 2) := one_mul _
  have hrem2 : Tendsto
      (fun N : ℕ ↦ (p₁ - p₂) * ξ * Omega_pgf μ X ξ (N + 1) * t ^ (N + 3)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun N : ℕ ↦ |(p₁ - p₂) * ξ| * |t| ^ (N + 3)) atTop (𝓝 0) := by
      simpa using (hpow.comp (tendsto_add_atTop_nat 3)).const_mul |(p₁ - p₂) * ξ|
    refine squeeze_zero_norm (fun N ↦ ?_) hbound
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    calc |(p₁ - p₂) * ξ| * |Omega_pgf μ X ξ (N + 1)| * |t| ^ (N + 3)
        ≤ |(p₁ - p₂) * ξ| * 1 * |t| ^ (N + 3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (h.abs_Omega_pgf_le_one hξ (N + 1)) (abs_nonneg _))
            (pow_nonneg (abs_nonneg t) _)
      _ = |(p₁ - p₂) * ξ| * |t| ^ (N + 3) := by ring
  set den := 1 - (p₁ * ξ + (1 - p₂)) * t + (p₁ - p₂) * ξ * t ^ 2
  set num := 1 + (p₂ - p₁) * ((1 - p) * ξ + p) * t
  have hmul : Tendsto (fun N : ℕ ↦ den * ∑ k ∈ range (N + 2), Omega_pgf μ X ξ k * t ^ k)
      atTop (𝓝 num) := by
    have hrhs : Tendsto (fun N : ℕ ↦ num - Omega_pgf μ X ξ (N + 2) * t ^ (N + 2)
        + (p₁ - p₂) * ξ * Omega_pgf μ X ξ (N + 1) * t ^ (N + 3)) atTop (𝓝 num) := by
      simpa using (tendsto_const_nhds.sub hrem1).add hrem2
    exact hrhs.congr fun N ↦ (h.Omega_pgf_partial_sum ξ t N).symm
  have hpart : Tendsto (fun N : ℕ ↦ ∑ k ∈ range (N + 2), Omega_pgf μ X ξ k * t ^ k)
      atTop (𝓝 (num / den)) := by
    have hdiv := hmul.div_const den
    refine hdiv.congr fun N ↦ ?_
    rw [mul_div_cancel_left₀ _ hden]
  have hsum_shift : Tendsto (fun N : ℕ ↦ ∑ k ∈ range (N + 2), Omega_pgf μ X ξ k * t ^ k)
      atTop (𝓝 (∑' k, Omega_pgf μ X ξ k * t ^ k)) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  rw [← tendsto_nhds_unique hsum_shift hpart]
  exact hs.hasSum

end IsSimpleChain

/-! ## §4: Pólya's urn — variance formula and failure of the law of large numbers (pp. 145–149)

An urn initially contains `a` white balls and `b` black balls. Each ball drawn is returned
together with another ball of the same colour. We define `polyaProb a b m n` (Markov's
`P^{a,b}_{m,n}`) recursively by the urn transition on the first draw, prove Markov's closed-form
formula (p. 146), his factorial shift identities and exact variance formula (pp. 146–147), the
uniform distribution for `a = b = 1` (pp. 148–149), and his proof that the law of large numbers
fails (pp. 147–148). -/

/-- **§4, p. 146: Pólya's urn probability `P^{a,b}_{m,n}`.** Starting from `a` white balls and `b`
black balls, each ball drawn is returned together with another of the same colour.
`polyaProb a b m n` is the probability of drawing exactly `m` white balls in `n` trials, defined by
conditioning on the first draw. -/
noncomputable def polyaProb (a b m : ℕ) : ℕ → ℝ
  | 0 => if m = 0 then 1 else 0
  | n + 1 =>
      match m with
      | 0 => (b : ℝ) / ((a : ℝ) + (b : ℝ)) * polyaProb a (b + 1) 0 n
      | m + 1 =>
          (a : ℝ) / ((a : ℝ) + (b : ℝ)) * polyaProb (a + 1) b m n +
          (b : ℝ) / ((a : ℝ) + (b : ℝ)) * polyaProb a (b + 1) (m + 1) n

theorem polyaProb_nonneg (a b m n : ℕ) : 0 ≤ polyaProb a b m n := by
  induction n generalizing a b m with
  | zero =>
    dsimp [polyaProb]
    split_ifs <;> norm_num
  | succ n ih =>
    cases m with
    | zero =>
      dsimp [polyaProb]
      exact mul_nonneg (by positivity) (ih a (b + 1) 0)
    | succ m =>
      dsimp [polyaProb]
      exact add_nonneg (mul_nonneg (by positivity) (ih (a + 1) b m))
        (mul_nonneg (by positivity) (ih a (b + 1) (m + 1)))

theorem polyaProb_eq_zero_of_lt {a b m n : ℕ} (h : n < m) : polyaProb a b m n = 0 := by
  induction n generalizing a b m with
  | zero =>
    have hm : m ≠ 0 := by omega
    simp [polyaProb, hm]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      dsimp [polyaProb]
      rw [ih (by omega), ih (by omega)]
      ring

/-- p. 146: `∑_{m=0}^n P^{a,b}_{m,n} = 1`. -/
theorem sum_polyaProb {a b : ℕ} (hab : 0 < a + b) (n : ℕ) :
    ∑ m ∈ range (n + 1), polyaProb a b m n = 1 := by
  induction n generalizing a b with
  | zero => simp [polyaProb]
  | succ n ih =>
    have hab' : (a : ℝ) + (b : ℝ) ≠ 0 := by exact_mod_cast hab.ne'
    rw [sum_range_succ']
    dsimp [polyaProb]
    simp_rw [sum_add_distrib, ← mul_sum]
    have h1 : ∑ m ∈ range (n + 1), polyaProb (a + 1) b m n = 1 := ih (by omega)
    have h2 : ∑ m ∈ range (n + 1), polyaProb a (b + 1) (m + 1) n + polyaProb a (b + 1) 0 n = 1 := by
      have hsum := ih (a := a) (b := b + 1) (by omega)
      have hlast : polyaProb a (b + 1) (n + 1) n = 0 := polyaProb_eq_zero_of_lt (Nat.lt_succ_self n)
      have hshift : ∑ m ∈ range (n + 1), polyaProb a (b + 1) (m + 1) n + polyaProb a (b + 1) 0 n =
          ∑ m ∈ range (n + 2), polyaProb a (b + 1) m n :=
        (Finset.sum_range_succ' (fun m ↦ polyaProb a (b + 1) m n) (n + 1)).symm
      rw [hshift, sum_range_succ, hlast, add_zero, hsum]
    rw [h1]
    have hgroup : (a : ℝ) / ((a : ℝ) + (b : ℝ)) * 1 +
        (b : ℝ) / ((a : ℝ) + (b : ℝ)) * ∑ m ∈ range (n + 1), polyaProb a (b + 1) (m + 1) n +
        (b : ℝ) / ((a : ℝ) + (b : ℝ)) * polyaProb a (b + 1) 0 n =
        (a : ℝ) / ((a : ℝ) + (b : ℝ)) +
        (b : ℝ) / ((a : ℝ) + (b : ℝ)) *
          (∑ m ∈ range (n + 1), polyaProb a (b + 1) (m + 1) n + polyaProb a (b + 1) 0 n) := by
      ring
    rw [hgroup, h2]
    field_simp

private theorem mul_succ_ascFactorial (x k : ℕ) :
    x * (x + 1).ascFactorial k = x.ascFactorial (k + 1) := by
  rw [Nat.ascFactorial_succ, Nat.succ_ascFactorial]

private theorem ascFactorial_pos_of_pos {x : ℕ} (hx : 0 < x) (k : ℕ) :
    0 < x.ascFactorial k := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  exact Nat.ascFactorial_pos y k

/-- **§4, p. 146: Markov's closed-form formula for Pólya's urn:**
`P^{a,b}_{m,n} = C(n, m) · a(a+1)⋯(a+m-1) · b(b+1)⋯(b+n-m-1) / ((a+b)(a+b+1)⋯(a+b+n-1))`. -/
theorem polyaProb_eq {a b m n : ℕ} (hab : 0 < a + b) (hmn : m ≤ n) :
    polyaProb a b m n =
      ((n.choose m : ℝ) * (a.ascFactorial m : ℝ) * (b.ascFactorial (n - m) : ℝ)) /
        ((a + b).ascFactorial n : ℝ) := by
  induction n generalizing a b m with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    simp [polyaProb]
  | succ n ih =>
    have hab_ne : ((a : ℝ) + (b : ℝ)) ≠ 0 := by exact_mod_cast hab.ne'
    have hden_pos : 0 < (a + b + 1).ascFactorial n := ascFactorial_pos_of_pos (by omega) n
    have hden_ne : ((a + b + 1).ascFactorial n : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have hden_step : ((a + b).ascFactorial (n + 1) : ℝ) =
        ((a : ℝ) + (b : ℝ)) * ((a + b + 1).ascFactorial n : ℝ) := by
      have := mul_succ_ascFactorial (a + b) n
      exact_mod_cast this.symm
    cases m with
    | zero =>
      dsimp [polyaProb]
      rw [ih (a := a) (b := b + 1) (m := 0) (by omega) (Nat.zero_le n)]
      have hb_step : (b.ascFactorial (n + 1) : ℝ) = (b : ℝ) * ((b + 1).ascFactorial n : ℝ) := by
        exact_mod_cast (mul_succ_ascFactorial b n).symm
      have hcomm : a + (b + 1) = a + b + 1 := by omega
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.ascFactorial_zero, Nat.sub_zero,
        one_mul, hcomm]
      rw [hden_step, hb_step]
      field_simp
    | succ m =>
      dsimp [polyaProb]
      have hmn' : m ≤ n := Nat.le_of_succ_le_succ hmn
      have ha_step : (a.ascFactorial (m + 1) : ℝ) = (a : ℝ) * ((a + 1).ascFactorial m : ℝ) := by
        exact_mod_cast (mul_succ_ascFactorial a m).symm
      have hcomm1 : (a + 1) + b = a + b + 1 := by omega
      have hcomm2 : a + (b + 1) = a + b + 1 := by omega
      rcases eq_or_lt_of_le hmn' with rfl | hlt
      · rw [ih (a := a + 1) (b := b) (m := m) (by omega) le_rfl,
          polyaProb_eq_zero_of_lt (Nat.lt_succ_self m)]
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, Nat.ascFactorial_zero,
          one_mul, mul_one, mul_zero, add_zero, hcomm1]
        rw [hden_step, ha_step]
        field_simp
      · have hle : m + 1 ≤ n := hlt
        rw [ih (a := a + 1) (b := b) (m := m) (by omega) hmn',
          ih (a := a) (b := b + 1) (m := m + 1) (by omega) hle]
        have hsub : n + 1 - (m + 1) = n - m := by omega
        have hsub' : n - (m + 1) + 1 = n - m := by omega
        have hb_step : (b.ascFactorial (n - m) : ℝ) =
            (b : ℝ) * ((b + 1).ascFactorial (n - (m + 1)) : ℝ) := by
          have := mul_succ_ascFactorial b (n - (m + 1))
          rw [hsub'] at this
          exact_mod_cast this.symm
        have hchoose : ((n + 1).choose (m + 1) : ℝ) =
            (n.choose m : ℝ) + (n.choose (m + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ n m
        rw [hcomm1, hcomm2, hsub, hden_step, hchoose]
        field_simp
        rw [ha_step, hb_step]
        ring

/-- Forward-step recurrence for Pólya's urn: after `n` draws, having observed `m` white balls, the
urn contains `a + m` white balls and `b + n - m` black balls out of `a + b + n` total. -/
theorem polyaProb_step {a b m n : ℕ} (hab : 0 < a + b) (hmn : m ≤ n) :
    polyaProb a b (m + 1) (n + 1) =
      ((a + m : ℕ) : ℝ) / ((a + b + n : ℕ) : ℝ) * polyaProb a b m n +
      ((b + (n - (m + 1)) : ℕ) : ℝ) / ((a + b + n : ℕ) : ℝ) * polyaProb a b (m + 1) n := by
  have hden_pos : 0 < (a + b).ascFactorial n := ascFactorial_pos_of_pos hab n
  have hden_ne : ((a + b).ascFactorial n : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have habn_ne : ((a + b + n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 0 < a + b + n by omega).ne'
  have hden_succ : ((a + b).ascFactorial (n + 1) : ℝ) =
      ((a + b + n : ℕ) : ℝ) * ((a + b).ascFactorial n : ℝ) := by
    exact_mod_cast Nat.ascFactorial_succ (n := a + b) (k := n)
  have ha_succ : (a.ascFactorial (m + 1) : ℝ) = ((a + m : ℕ) : ℝ) * (a.ascFactorial m : ℝ) := by
    exact_mod_cast Nat.ascFactorial_succ (n := a) (k := m)
  rw [polyaProb_eq hab (Nat.succ_le_succ hmn), polyaProb_eq hab hmn]
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · rw [polyaProb_eq_zero_of_lt (Nat.lt_succ_self m)]
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, Nat.ascFactorial_zero,
      one_mul, mul_one, mul_zero, add_zero]
    rw [hden_succ, ha_succ]
    field_simp
  · rw [polyaProb_eq hab hlt]
    have hsub : n + 1 - (m + 1) = n - m := by omega
    have hsub' : n - (m + 1) + 1 = n - m := by omega
    have hb_succ : (b.ascFactorial (n - m) : ℝ) =
        ((b + (n - (m + 1)) : ℕ) : ℝ) * (b.ascFactorial (n - (m + 1)) : ℝ) := by
      have := Nat.ascFactorial_succ (n := b) (k := n - (m + 1))
      rw [Nat.succ_eq_add_one, hsub'] at this
      exact_mod_cast this
    have hchoose : ((n + 1).choose (m + 1) : ℝ) = (n.choose m : ℝ) + (n.choose (m + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ n m
    rw [hsub, hden_succ, hchoose]
    field_simp
    rw [ha_succ, hb_succ]
    ring

/-- p. 146: `m P^{a,b}_{m,n} = (n a / (a + b)) P^{a+1,b}_{m-1,n-1}`. -/
theorem polyaProb_mul_shift {a b : ℕ} (hab : 0 < a + b) (m n : ℕ) :
    ((m + 1 : ℕ) : ℝ) * polyaProb a b (m + 1) (n + 1) =
      ((n + 1 : ℕ) : ℝ) * (a : ℝ) / ((a : ℝ) + (b : ℝ)) * polyaProb (a + 1) b m n := by
  by_cases hmn : m ≤ n
  · rw [polyaProb_eq hab (Nat.succ_le_succ hmn), polyaProb_eq (a := a + 1) (b := b) (by omega) hmn]
    have hab_ne : ((a : ℝ) + (b : ℝ)) ≠ 0 := by exact_mod_cast hab.ne'
    have hden_ne : (((a + 1) + b).ascFactorial n : ℝ) ≠ 0 := by
      exact_mod_cast (ascFactorial_pos_of_pos (by omega : 0 < (a + 1) + b) n).ne'
    have hden_step : ((a + b).ascFactorial (n + 1) : ℝ) =
        ((a : ℝ) + (b : ℝ)) * (((a + 1) + b).ascFactorial n : ℝ) := by
      have hcomm : (a + 1) + b = a + b + 1 := by omega
      rw [hcomm]
      exact_mod_cast (mul_succ_ascFactorial (a + b) n).symm
    have ha_step : (a.ascFactorial (m + 1) : ℝ) = (a : ℝ) * ((a + 1).ascFactorial m : ℝ) := by
      exact_mod_cast (mul_succ_ascFactorial a m).symm
    have hchoose : ((n + 1 : ℕ) : ℝ) * (n.choose m : ℝ) =
        ((n + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n m
    have hsub : n + 1 - (m + 1) = n - m := by omega
    rw [hsub, hden_step]
    field_simp
    rw [ha_step]
    linear_combination
      -(a : ℝ) * ((a + 1).ascFactorial m : ℝ) * (b.ascFactorial (n - m) : ℝ) * hchoose
  · have hlt : n < m := by omega
    rw [polyaProb_eq_zero_of_lt (Nat.succ_lt_succ hlt), polyaProb_eq_zero_of_lt hlt]
    ring

/-- p. 146:
`m (m - 1) P^{a,b}_{m,n} = (n (n - 1) a (a + 1) / ((a + b)(a + b + 1))) P^{a+2,b}_{m-2,n-2}`. -/
theorem polyaProb_mul_mul_shift {a b : ℕ} (hab : 0 < a + b) (m n : ℕ) :
    ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * polyaProb a b (m + 2) (n + 2) =
      ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (a : ℝ) * ((a + 1 : ℕ) : ℝ) /
        (((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ) + 1)) * polyaProb (a + 2) b m n := by
  have h1 := polyaProb_mul_shift hab (m + 1) (n + 1)
  have h2 := polyaProb_mul_shift (a := a + 1) (b := b) (by omega) m n
  calc ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * polyaProb a b (m + 2) (n + 2)
      = ((m + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) * polyaProb a b (m + 2) (n + 2)) := by ring
    _ = ((n + 2 : ℕ) : ℝ) * (a : ℝ) / ((a : ℝ) + (b : ℝ)) *
          (((m + 1 : ℕ) : ℝ) * polyaProb (a + 1) b (m + 1) (n + 1)) := by rw [h1]; ring
    _ = ((n + 2 : ℕ) : ℝ) * (a : ℝ) / ((a : ℝ) + (b : ℝ)) *
          (((n + 1 : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) / (((a + 1 : ℕ) : ℝ) + (b : ℝ)) *
            polyaProb (a + 2) b m n) := by rw [h2]
    _ = _ := by
      have hab_ne : (a : ℝ) + (b : ℝ) ≠ 0 := by exact_mod_cast hab.ne'
      have hab1_ne : (a : ℝ) + (b : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring

/-- **§4, p. 146:** `∑_{m=0}^n m P^{a,b}_{m,n} = n a / (a + b)`. -/
theorem polya_mean {a b : ℕ} (hab : 0 < a + b) (n : ℕ) :
    ∑ m ∈ range (n + 1), (m : ℝ) * polyaProb a b m n =
      (n : ℝ) * (a : ℝ) / ((a : ℝ) + (b : ℝ)) := by
  cases n with
  | zero => simp [polyaProb]
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    simp_rw [polyaProb_mul_shift hab _ n, ← mul_sum, sum_polyaProb (a := a + 1) (b := b) (by omega)]
    ring

/-- **§4, p. 146:**
`∑_{m=0}^n m (m - 1) P^{a,b}_{m,n} = n (n - 1) a (a + 1) / ((a + b)(a + b + 1))`. -/
theorem polya_second_factorial_moment {a b : ℕ} (hab : 0 < a + b) (n : ℕ) :
    ∑ m ∈ range (n + 1), (m : ℝ) * ((m : ℝ) - 1) * polyaProb a b m n =
      (n : ℝ) * ((n : ℝ) - 1) * (a : ℝ) * ((a : ℝ) + 1) /
        (((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ) + 1)) := by
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp [sum_range_succ]
    | succ n =>
      rw [sum_range_succ', sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ m, ((m + 1 + 1 : ℕ) : ℝ) * (((m + 1 + 1 : ℕ) : ℝ) - 1) *
          polyaProb a b (m + 1 + 1) (n + 2) =
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * polyaProb a b (m + 2) (n + 2) := by
        intro m; push_cast; ring
      simp_rw [hterm, polyaProb_mul_mul_shift hab _ n, ← mul_sum,
        sum_polyaProb (a := a + 2) (b := b) (by omega)]
      push_cast
      ring

/-- **§4, p. 147: Markov's exact variance formula for Pólya's urn:**
`∑_{m=0}^n (m - n a / (a + b))² P^{a,b}_{m,n} = n a b (n + a + b) / ((a + b)² (a + b + 1))`. -/
theorem polya_variance {a b : ℕ} (hab : 0 < a + b) (n : ℕ) :
    ∑ m ∈ range (n + 1), ((m : ℝ) - (n : ℝ) * (a : ℝ) / ((a : ℝ) + (b : ℝ))) ^ 2 *
        polyaProb a b m n =
      (n : ℝ) * (a : ℝ) * (b : ℝ) * ((n : ℝ) + (a : ℝ) + (b : ℝ)) /
        (((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1)) := by
  have hab_ne : (a : ℝ) + (b : ℝ) ≠ 0 := by exact_mod_cast hab.ne'
  have hab1_ne : (a : ℝ) + (b : ℝ) + 1 ≠ 0 := by positivity
  have hdecomp : ∀ m : ℕ,
      ((m : ℝ) - (n : ℝ) * (a : ℝ) / ((a : ℝ) + (b : ℝ))) ^ 2 * polyaProb a b m n =
      (m : ℝ) * ((m : ℝ) - 1) * polyaProb a b m n
        - (2 * (n : ℝ) * (a : ℝ) / ((a : ℝ) + (b : ℝ)) - 1) * ((m : ℝ) * polyaProb a b m n)
        + ((n : ℝ) * (a : ℝ) / ((a : ℝ) + (b : ℝ))) ^ 2 * polyaProb a b m n := fun m ↦ by ring
  simp_rw [hdecomp, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [polya_second_factorial_moment hab n, polya_mean hab n, sum_polyaProb hab n]
  field_simp
  ring

/-- **§4, pp. 148–149:** when `a = b = 1`, every count `m = 0, …, n` has the same probability
`1 / (n + 1)`. -/
theorem polyaProb_one_one {m n : ℕ} (hmn : m ≤ n) :
    polyaProb 1 1 m n = 1 / ((n : ℝ) + 1) := by
  rw [polyaProb_eq (a := 1) (b := 1) (by omega) hmn]
  have h1 : (1 : ℕ).ascFactorial m = m.factorial := Nat.one_ascFactorial m
  have h2 : (1 : ℕ).ascFactorial (n - m) = (n - m).factorial := Nat.one_ascFactorial (n - m)
  have h3 : (2 : ℕ).ascFactorial n = (n + 1).factorial := by
    have := mul_succ_ascFactorial 1 n
    rw [one_mul, Nat.one_ascFactorial] at this
    exact this
  have hchoose : n.choose m * m.factorial * (n - m).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hmn
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [show (1 + 1 : ℕ) = 2 from rfl, h1, h2, h3]
  have hchoose' : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast hchoose
  have hfac_succ : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  rw [hchoose', hfac_succ]
  field_simp

/-- The variance of the frequency `m / n` in Pólya's urn equals
`a b (n + a + b) / (n (a + b)² (a + b + 1))`. -/
theorem polya_scaled_variance {a b : ℕ} (hab : 0 < a + b) {n : ℕ} (hn : 0 < n) :
    ∑ m ∈ range (n + 1), ((m : ℝ) / (n : ℝ) - (a : ℝ) / ((a : ℝ) + (b : ℝ))) ^ 2 *
        polyaProb a b m n =
      (a : ℝ) * (b : ℝ) * ((n : ℝ) + (a : ℝ) + (b : ℝ)) /
        ((n : ℝ) * ((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hab' : (a : ℝ) + (b : ℝ) ≠ 0 := by exact_mod_cast hab.ne'
  have hab1' : (a : ℝ) + (b : ℝ) + 1 ≠ 0 := by positivity
  have hterm : ∀ m : ℕ,
      ((m : ℝ) / (n : ℝ) - (a : ℝ) / ((a : ℝ) + (b : ℝ))) ^ 2 * polyaProb a b m n =
      ((1 : ℝ) / (n : ℝ) ^ 2) *
        (((m : ℝ) - (n : ℝ) * (a : ℝ) / ((a : ℝ) + (b : ℝ))) ^ 2 * polyaProb a b m n) := by
    intro m; field_simp
  simp_rw [hterm, ← mul_sum, polya_variance hab n]
  field_simp

/-- **§4, p. 148:** as `n → ∞`, the variance of the frequency `m / n` tends to the strictly
positive limit `a b / ((a + b)² (a + b + 1))`, rather than `0`. -/
theorem polya_scaled_variance_tendsto {a b : ℕ} (hab : 0 < a + b) :
    Tendsto (fun n : ℕ ↦ ∑ m ∈ range (n + 1),
        ((m : ℝ) / (n : ℝ) - (a : ℝ) / ((a : ℝ) + (b : ℝ))) ^ 2 * polyaProb a b m n)
      atTop (𝓝 ((a : ℝ) * (b : ℝ) / (((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1)))) := by
  have hab' : (a : ℝ) + (b : ℝ) ≠ 0 := by exact_mod_cast hab.ne'
  have hab1' : (a : ℝ) + (b : ℝ) + 1 ≠ 0 := by positivity
  set c := (a : ℝ) * (b : ℝ) / (((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1))
  set d := (a : ℝ) * (b : ℝ) / (((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ) + 1))
  have hlim : Tendsto (fun n : ℕ ↦ c + d / (n : ℝ)) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat d)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show 0 < n by omega).ne'
  rw [polya_scaled_variance hab (by omega)]
  dsimp [c, d]
  field_simp
  ring

/-- **§4, p. 148:** Markov's mode inequality for Pólya's urn: for `a, b ≥ 1` and `m < n`,
`P^{a,b}_{m,n} ≤ P^{a,b}_{m+1,n}` holds iff `(a + b - 2) m ≤ (a - 1) n - b + 1`. Consequently, a
most probable value `μ` satisfies `(a - 1) n - b + 1 ≤ (a + b - 2) μ ≤ (a - 1) n + a - 1`
(confirming that the second inequality on p. 148 has `≥`, not `≤`). -/
theorem polyaProb_le_succ_iff {a b m n : ℕ} (ha : 0 < a) (hb : 0 < b) (hmn : m < n) :
    polyaProb a b m n ≤ polyaProb a b (m + 1) n ↔
      ((a : ℝ) + (b : ℝ) - 2) * (m : ℝ) ≤ ((a : ℝ) - 1) * (n : ℝ) - (b : ℝ) + 1 := by
  have hab : 0 < a + b := by omega
  rw [polyaProb_eq hab hmn.le, polyaProb_eq hab hmn]
  have hden_pos : (0 : ℝ) < ((a + b).ascFactorial n : ℝ) := by
    exact_mod_cast ascFactorial_pos_of_pos hab n
  rw [div_le_div_iff_of_pos_right hden_pos]
  have hsub : n - (m + 1) + 1 = n - m := by omega
  have ha_succ : (a.ascFactorial (m + 1) : ℝ) = ((a + m : ℕ) : ℝ) * (a.ascFactorial m : ℝ) := by
    exact_mod_cast Nat.ascFactorial_succ (n := a) (k := m)
  have hb_succ : (b.ascFactorial (n - m) : ℝ) =
      ((b + (n - (m + 1)) : ℕ) : ℝ) * (b.ascFactorial (n - (m + 1)) : ℝ) := by
    have := Nat.ascFactorial_succ (n := b) (k := n - (m + 1))
    rw [Nat.succ_eq_add_one, hsub] at this
    exact_mod_cast this
  have hchoose : ((n.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) =
      (n.choose m : ℝ) * ((n - m : ℕ) : ℝ) := by
    have := Nat.choose_succ_right_eq n m
    exact_mod_cast this
  have hch_pos : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmn.le
  have ha_pos : (0 : ℝ) < (a.ascFactorial m : ℝ) := by exact_mod_cast ascFactorial_pos_of_pos ha m
  have hb_pos : (0 : ℝ) < (b.ascFactorial (n - (m + 1)) : ℝ) := by
    exact_mod_cast ascFactorial_pos_of_pos hb (n - (m + 1))
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (n.choose m : ℝ) * (a.ascFactorial m : ℝ) *
      (b.ascFactorial (n - (m + 1)) : ℝ) := by positivity
  rw [← mul_le_mul_iff_right₀ hm1_pos]
  have hlhs : ((m + 1 : ℕ) : ℝ) *
      ((n.choose m : ℝ) * (a.ascFactorial m : ℝ) * (b.ascFactorial (n - m) : ℝ)) =
      ((n.choose m : ℝ) * (a.ascFactorial m : ℝ) * (b.ascFactorial (n - (m + 1)) : ℝ)) *
        (((m + 1 : ℕ) : ℝ) * ((b + (n - (m + 1)) : ℕ) : ℝ)) := by
    rw [hb_succ]; ring
  have hrhs : ((m + 1 : ℕ) : ℝ) *
      ((n.choose (m + 1) : ℝ) * (a.ascFactorial (m + 1) : ℝ) *
        (b.ascFactorial (n - (m + 1)) : ℝ)) =
      ((n.choose m : ℝ) * (a.ascFactorial m : ℝ) * (b.ascFactorial (n - (m + 1)) : ℝ)) *
        (((n - m : ℕ) : ℝ) * ((a + m : ℕ) : ℝ)) := by
    rw [ha_succ]
    linear_combination (a.ascFactorial m : ℝ) * (b.ascFactorial (n - (m + 1)) : ℝ) *
      ((a + m : ℕ) : ℝ) * hchoose
  simp only [Nat.succ_eq_add_one]
  rw [hlhs, hrhs, mul_le_mul_iff_right₀ hfac_pos]
  have hcast1 : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn.le
  have hcast2 : ((n - (m + 1) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
    rw [Nat.cast_sub hmn]; push_cast; ring
  push_cast
  rw [hcast1, hcast2]
  constructor <;> intro h <;> nlinarith

/-- **§4, p. 148:** Markov's reverse Chebyshev bound for Pólya's urn: with
`ξ = max((a/(a+b))², (b/(a+b))²)` and `β = P(|m/n - a/(a+b)| > ε)`, we have
`ξ β > a b / ((a + b)² (a + b + 1)) - ε²`. -/
theorem polya_tail_lower_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 0 < n)
    (ε : ℝ) :
    (a : ℝ) * (b : ℝ) / (((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1)) - ε ^ 2 <
      max (((a : ℝ) / ((a : ℝ) + (b : ℝ))) ^ 2) (((b : ℝ) / ((a : ℝ) + (b : ℝ))) ^ 2) *
        ∑ m ∈ (range (n + 1)).filter
          (fun m : ℕ ↦ ε < |(m : ℝ) / (n : ℝ) - (a : ℝ) / ((a : ℝ) + (b : ℝ))|),
          polyaProb a b m n := by
  have hab : 0 < a + b := by omega
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set μ₀ := (a : ℝ) / ((a : ℝ) + (b : ℝ))
  set ξ := max (((a : ℝ) / ((a : ℝ) + (b : ℝ))) ^ 2) (((b : ℝ) / ((a : ℝ) + (b : ℝ))) ^ 2)
  set S_out := (range (n + 1)).filter (fun m : ℕ ↦ ε < |(m : ℝ) / (n : ℝ) - μ₀|)
  set S_in := (range (n + 1)).filter (fun m : ℕ ↦ ¬ (ε < |(m : ℝ) / (n : ℝ) - μ₀|))
  have hsq_le : ∀ m ∈ range (n + 1), ((m : ℝ) / (n : ℝ) - μ₀) ^ 2 ≤ ξ := by
    intro m hm
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hm)
    have h0 : 0 ≤ (m : ℝ) / (n : ℝ) := by positivity
    have h1 : (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn').2 hm_le
    have hlo : -((a : ℝ) / ((a : ℝ) + (b : ℝ))) ≤ (m : ℝ) / (n : ℝ) - μ₀ := by
      dsimp [μ₀]; linarith
    have hhi : (m : ℝ) / (n : ℝ) - μ₀ ≤ (b : ℝ) / ((a : ℝ) + (b : ℝ)) := by
      have : 1 - (a : ℝ) / ((a : ℝ) + (b : ℝ)) = (b : ℝ) / ((a : ℝ) + (b : ℝ)) := by
        field_simp; ring
      dsimp [μ₀]; linarith
    rcases le_or_gt ((m : ℝ) / (n : ℝ) - μ₀) 0 with hneg | hpos
    · have : ((m : ℝ) / (n : ℝ) - μ₀) ^ 2 ≤ ((a : ℝ) / ((a : ℝ) + (b : ℝ))) ^ 2 := by
        nlinarith
      exact this.trans (le_max_left _ _)
    · have : ((m : ℝ) / (n : ℝ) - μ₀) ^ 2 ≤ ((b : ℝ) / ((a : ℝ) + (b : ℝ))) ^ 2 := by
        nlinarith
      exact this.trans (le_max_right _ _)
  have hsplit : ∑ m ∈ range (n + 1), ((m : ℝ) / (n : ℝ) - μ₀) ^ 2 * polyaProb a b m n =
      ∑ m ∈ S_out, ((m : ℝ) / (n : ℝ) - μ₀) ^ 2 * polyaProb a b m n +
      ∑ m ∈ S_in, ((m : ℝ) / (n : ℝ) - μ₀) ^ 2 * polyaProb a b m n :=
    (sum_filter_add_sum_filter_not (range (n + 1)) _ _).symm
  have hout : ∑ m ∈ S_out, ((m : ℝ) / (n : ℝ) - μ₀) ^ 2 * polyaProb a b m n ≤
      ξ * ∑ m ∈ S_out, polyaProb a b m n := by
    rw [mul_sum]
    refine sum_le_sum fun m hm ↦ ?_
    exact mul_le_mul_of_nonneg_right (hsq_le m (mem_filter.1 hm).1) (polyaProb_nonneg a b m n)
  have hin : ∑ m ∈ S_in, ((m : ℝ) / (n : ℝ) - μ₀) ^ 2 * polyaProb a b m n ≤ ε ^ 2 := by
    calc ∑ m ∈ S_in, ((m : ℝ) / (n : ℝ) - μ₀) ^ 2 * polyaProb a b m n
        ≤ ∑ m ∈ S_in, ε ^ 2 * polyaProb a b m n := by
          refine sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right ?_ (polyaProb_nonneg a b m n)
          have hle : |(m : ℝ) / (n : ℝ) - μ₀| ≤ ε := not_lt.1 (mem_filter.1 hm).2
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = ε ^ 2 * ∑ m ∈ S_in, polyaProb a b m n := by rw [← mul_sum]
      _ ≤ ε ^ 2 * ∑ m ∈ range (n + 1), polyaProb a b m n := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ ↦
            polyaProb_nonneg a b m n
      _ = ε ^ 2 := by rw [sum_polyaProb hab n, mul_one]
  have hvar_gt :
      (a : ℝ) * (b : ℝ) / (((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1)) <
        ∑ m ∈ range (n + 1), ((m : ℝ) / (n : ℝ) - μ₀) ^ 2 * polyaProb a b m n := by
    rw [polya_scaled_variance hab hn]
    have hdiff :
        (a : ℝ) * (b : ℝ) * ((n : ℝ) + (a : ℝ) + (b : ℝ)) /
          ((n : ℝ) * ((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1)) -
        (a : ℝ) * (b : ℝ) / (((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1)) =
        (a : ℝ) * (b : ℝ) / ((n : ℝ) * ((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ) + 1)) := by
      field_simp; ring
    have hpos : 0 < (a : ℝ) * (b : ℝ) / ((n : ℝ) * ((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ) + 1)) :=
      by positivity
    linarith
  linarith

/-- **§4, pp. 147–148: failure of the law of large numbers for Pólya's urn.** Whenever `a, b ≥ 1`
and `ε² < a b / ((a + b)² (a + b + 1))`, the probability that `|m / n - a / (a + b)| ≥ ε`
stays bounded away from `0` and cannot tend to `0` as `n → ∞`. -/
theorem polya_not_lln {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {ε : ℝ}
    (hε : ε ^ 2 < (a : ℝ) * (b : ℝ) / (((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1))) :
    ¬ Tendsto (fun n : ℕ ↦ ∑ m ∈ (range (n + 1)).filter
        (fun m : ℕ ↦ ε ≤ |(m : ℝ) / (n : ℝ) - (a : ℝ) / ((a : ℝ) + (b : ℝ))|),
        polyaProb a b m n) atTop (𝓝 0) := by
  intro htend
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set ξ := max (((a : ℝ) / ((a : ℝ) + (b : ℝ))) ^ 2) (((b : ℝ) / ((a : ℝ) + (b : ℝ))) ^ 2)
  have hξ_pos : 0 < ξ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set c := ((a : ℝ) * (b : ℝ) / (((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1)) - ε ^ 2) / ξ
  have hc_pos : 0 < c := div_pos (by linarith) hξ_pos
  have hge : ∀ᶠ n : ℕ in atTop,
      c ≤ ∑ m ∈ (range (n + 1)).filter
        (fun m : ℕ ↦ ε ≤ |(m : ℝ) / (n : ℝ) - (a : ℝ) / ((a : ℝ) + (b : ℝ))|),
        polyaProb a b m n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlt := polya_tail_lower_bound ha hb (by omega : 0 < n) ε
    have hmono : ∑ m ∈ (range (n + 1)).filter
        (fun m : ℕ ↦ ε < |(m : ℝ) / (n : ℝ) - (a : ℝ) / ((a : ℝ) + (b : ℝ))|),
        polyaProb a b m n ≤
      ∑ m ∈ (range (n + 1)).filter
        (fun m : ℕ ↦ ε ≤ |(m : ℝ) / (n : ℝ) - (a : ℝ) / ((a : ℝ) + (b : ℝ))|),
        polyaProb a b m n := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ ↦ polyaProb_nonneg a b m n
      intro m hm
      simp only [mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.le⟩
    have hc_le : c ≤ ∑ m ∈ (range (n + 1)).filter
        (fun m : ℕ ↦ ε < |(m : ℝ) / (n : ℝ) - (a : ℝ) / ((a : ℝ) + (b : ℝ))|),
        polyaProb a b m n := by
      rw [div_le_iff₀' hξ_pos]
      exact hlt.le
    exact hc_le.trans hmono
  have hc_le0 : c ≤ 0 := ge_of_tendsto htend hge
  linarith

/-- **§4, p. 148:** in fact the frequency `m / n` in Pólya's urn cannot concentrate around *any*
fixed real number `g` (in particular not around the limiting mode `(a - 1)/(a + b - 2)`), since
`E((m/n - g)²) = E((m/n - a/(a+b))²) + (a/(a+b) - g)²` stays strictly above
`a b / ((a + b)² (a + b + 1))`. -/
theorem polya_not_lln_any_limit {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (g : ℝ) {ε : ℝ}
    (hε : ε ^ 2 < (a : ℝ) * (b : ℝ) / (((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1))) :
    ¬ Tendsto (fun n : ℕ ↦ ∑ m ∈ (range (n + 1)).filter
        (fun m : ℕ ↦ ε ≤ |(m : ℝ) / (n : ℝ) - g|),
        polyaProb a b m n) atTop (𝓝 0) := by
  intro htend
  have hab : 0 < a + b := by omega
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set μ₀ := (a : ℝ) / ((a : ℝ) + (b : ℝ))
  set M := (1 + |g|) ^ 2
  have hM_pos : 0 < M := by positivity
  set c := ((a : ℝ) * (b : ℝ) / (((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1)) - ε ^ 2) / M
  have hc_pos : 0 < c := div_pos (by linarith) hM_pos
  have hge : ∀ᶠ n : ℕ in atTop,
      c ≤ ∑ m ∈ (range (n + 1)).filter (fun m : ℕ ↦ ε ≤ |(m : ℝ) / (n : ℝ) - g|),
        polyaProb a b m n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn_pos
    have hmean_div : ∑ m ∈ range (n + 1), ((m : ℝ) / (n : ℝ) - μ₀) * polyaProb a b m n = 0 := by
      have hterm : ∀ m : ℕ, ((m : ℝ) / (n : ℝ) - μ₀) * polyaProb a b m n =
          (1 / (n : ℝ)) * ((m : ℝ) * polyaProb a b m n) - μ₀ * polyaProb a b m n := fun m ↦ by ring
      simp_rw [hterm, sum_sub_distrib, ← mul_sum, polya_mean hab n, sum_polyaProb hab n]
      dsimp [μ₀]
      field_simp
      ring
    have hbias : ∑ m ∈ range (n + 1), ((m : ℝ) / (n : ℝ) - g) ^ 2 * polyaProb a b m n =
        ∑ m ∈ range (n + 1), ((m : ℝ) / (n : ℝ) - μ₀) ^ 2 * polyaProb a b m n + (μ₀ - g) ^ 2 := by
      have hexp : ∀ m : ℕ, ((m : ℝ) / (n : ℝ) - g) ^ 2 * polyaProb a b m n =
          ((m : ℝ) / (n : ℝ) - μ₀) ^ 2 * polyaProb a b m n +
          2 * (μ₀ - g) * (((m : ℝ) / (n : ℝ) - μ₀) * polyaProb a b m n) +
          (μ₀ - g) ^ 2 * polyaProb a b m n := fun m ↦ by ring
      simp_rw [hexp, sum_add_distrib, ← mul_sum, hmean_div, sum_polyaProb hab n]
      ring
    set S_out := (range (n + 1)).filter (fun m : ℕ ↦ ε ≤ |(m : ℝ) / (n : ℝ) - g|)
    set S_in := (range (n + 1)).filter (fun m : ℕ ↦ ¬ (ε ≤ |(m : ℝ) / (n : ℝ) - g|))
    have hsplit : ∑ m ∈ range (n + 1), ((m : ℝ) / (n : ℝ) - g) ^ 2 * polyaProb a b m n =
        ∑ m ∈ S_out, ((m : ℝ) / (n : ℝ) - g) ^ 2 * polyaProb a b m n +
        ∑ m ∈ S_in, ((m : ℝ) / (n : ℝ) - g) ^ 2 * polyaProb a b m n :=
      (sum_filter_add_sum_filter_not (range (n + 1)) _ _).symm
    have hout : ∑ m ∈ S_out, ((m : ℝ) / (n : ℝ) - g) ^ 2 * polyaProb a b m n ≤
        M * ∑ m ∈ S_out, polyaProb a b m n := by
      rw [mul_sum]
      refine sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right ?_ (polyaProb_nonneg a b m n)
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hm).1)
      have h0 : 0 ≤ (m : ℝ) / (n : ℝ) := by positivity
      have h1 : (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn').2 hm_le
      have habs : |(m : ℝ) / (n : ℝ) - g| ≤ 1 + |g| := by
        calc |(m : ℝ) / (n : ℝ) - g| ≤ |(m : ℝ) / (n : ℝ)| + |g| := abs_sub _ _
          _ = (m : ℝ) / (n : ℝ) + |g| := by rw [abs_of_nonneg h0]
          _ ≤ 1 + |g| := by linarith
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hin : ∑ m ∈ S_in, ((m : ℝ) / (n : ℝ) - g) ^ 2 * polyaProb a b m n ≤ ε ^ 2 := by
      calc ∑ m ∈ S_in, ((m : ℝ) / (n : ℝ) - g) ^ 2 * polyaProb a b m n
          ≤ ∑ m ∈ S_in, ε ^ 2 * polyaProb a b m n := by
            refine sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right ?_ (polyaProb_nonneg a b m n)
            have hle : |(m : ℝ) / (n : ℝ) - g| ≤ ε := (not_le.1 (mem_filter.1 hm).2).le
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = ε ^ 2 * ∑ m ∈ S_in, polyaProb a b m n := by rw [← mul_sum]
        _ ≤ ε ^ 2 * ∑ m ∈ range (n + 1), polyaProb a b m n := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ ↦
              polyaProb_nonneg a b m n
        _ = ε ^ 2 := by rw [sum_polyaProb hab n, mul_one]
    have hvar_ge : (a : ℝ) * (b : ℝ) / (((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1)) ≤
        ∑ m ∈ range (n + 1), ((m : ℝ) / (n : ℝ) - μ₀) ^ 2 * polyaProb a b m n := by
      rw [polya_scaled_variance hab hn_pos]
      have hdiff :
          (a : ℝ) * (b : ℝ) * ((n : ℝ) + (a : ℝ) + (b : ℝ)) /
            ((n : ℝ) * ((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1)) -
          (a : ℝ) * (b : ℝ) / (((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1)) =
          (a : ℝ) * (b : ℝ) / ((n : ℝ) * ((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ) + 1)) := by
        field_simp; ring
      have hpos :
          0 ≤ (a : ℝ) * (b : ℝ) / ((n : ℝ) * ((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ) + 1)) :=
        by positivity
      linarith
    have hsq0 : 0 ≤ (μ₀ - g) ^ 2 := sq_nonneg _
    rw [div_le_iff₀' hM_pos]
    linarith
  have hc_le0 : c ≤ 0 := ge_of_tendsto htend hge
  linarith

/-! ## §5: quantities linked in a chain, general finite case

The possible values of the quantities are labelled by a finite type `S` (the paper's
`α, β, γ, …`), and `P α γ` is the paper's `p_{α,γ}`. The operator `T f α = ∑_γ p_{α,γ} f γ` takes
the conditional expectations one step back: `A^{(i)}_α = (T^i v) α` (p. 152), where `v α` is the
numerical value labelled `α`. -/

section Contraction

variable {S : Type*} [Fintype S]

/-- `(T f) α = ∑_γ p_{α,γ} f γ`. -/
def T (P : S → S → ℝ) (f : S → ℝ) (α : S) : ℝ := ∑ γ, P α γ * f γ

/-- The paper's `h` for the pair `α, β` (p. 153): the sum of the positive numbers among
`p_{α,γ} - p_{β,γ}`. -/
def h (P : S → S → ℝ) (α β : S) : ℝ := ∑ γ, max (P α γ - P β γ) 0

variable {P : S → S → ℝ}

/-- p. 152: each `A^{(i)}` lies between the greatest and the least of the `A^{(i-1)}`. -/
theorem T_mem (hP : ∀ α γ, 0 ≤ P α γ) (hP1 : ∀ α, ∑ γ, P α γ = 1) {f : S → ℝ} {m M : ℝ}
    (hf : ∀ γ, m ≤ f γ ∧ f γ ≤ M) (α : S) : m ≤ T P f α ∧ T P f α ≤ M := by
  constructor
  · calc m = ∑ γ, P α γ * m := by rw [← sum_mul, hP1, one_mul]
      _ ≤ _ := sum_le_sum fun γ _ ↦ mul_le_mul_of_nonneg_left (hf γ).1 (hP α γ)
  · calc T P f α ≤ ∑ γ, P α γ * M :=
          sum_le_sum fun γ _ ↦ mul_le_mul_of_nonneg_left (hf γ).2 (hP α γ)
      _ = M := by rw [← sum_mul, hP1, one_mul]

/-- p. 153: `A^{(i)}_α - A^{(i)}_β ≤ h Δ^{(i-1)}`, where `Δ^{(i-1)}` bounds the spread of the
`A^{(i-1)}`. -/
theorem T_sub_le (hP1 : ∀ α, ∑ γ, P α γ = 1) {f : S → ℝ} {m M : ℝ}
    (hf : ∀ γ, m ≤ f γ ∧ f γ ≤ M) (α β : S) :
    T P f α - T P f β ≤ h P α β * (M - m) := by
  have hsum : ∑ γ, (P α γ - P β γ) * m = 0 := by
    rw [← sum_mul, sum_sub_distrib, hP1, hP1, sub_self, zero_mul]
  calc T P f α - T P f β = ∑ γ, (P α γ - P β γ) * (f γ - m) := by
        simp only [T, mul_sub, sub_mul, sum_sub_distrib] at hsum ⊢; linarith
    _ ≤ ∑ γ, max (P α γ - P β γ) 0 * (M - m) := by
        refine sum_le_sum fun γ _ ↦ ?_
        have h0 : 0 ≤ f γ - m := by linarith [(hf γ).1]
        calc (P α γ - P β γ) * (f γ - m) ≤ max (P α γ - P β γ) 0 * (f γ - m) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) h0
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [(hf γ).2]) (le_max_right _ _)
    _ = _ := by rw [h, sum_mul]

/-- p. 153: if all `p_{α,γ}` are positive, each `h` is less than one. -/
theorem h_lt_one (hP : ∀ α γ, 0 < P α γ) (hP1 : ∀ α, ∑ γ, P α γ = 1) (α β : S) :
    h P α β < 1 := by
  rw [← hP1 α]
  have : Nonempty S := ⟨α⟩
  refine sum_lt_sum_of_nonempty univ_nonempty fun γ _ ↦ max_lt ?_ (hP α γ)
  linarith [hP β γ]

theorem h_nonneg (α β : S) : 0 ≤ h P α β := sum_nonneg fun _ _ ↦ le_max_right _ _

/-- p. 154: a constant `H < 1` bounding every `h`. -/
theorem exists_H (hP : ∀ α γ, 0 < P α γ) (hP1 : ∀ α, ∑ γ, P α γ = 1) :
    ∃ H, 0 ≤ H ∧ H < 1 ∧ ∀ α β, h P α β ≤ H := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨0, le_rfl, one_pos, fun α ↦ hS.elim α⟩
  · refine ⟨univ.sup' univ_nonempty fun ab : S × S ↦ h P ab.1 ab.2, ?_, ?_, ?_⟩
    · obtain ⟨α⟩ := hS
      exact (h_nonneg α α).trans (le_sup' (fun ab : S × S ↦ h P ab.1 ab.2) (mem_univ (α, α)))
    · exact (sup'_lt_iff _).2 fun ab _ ↦ h_lt_one hP hP1 ab.1 ab.2
    · exact fun α β ↦ le_sup' (fun ab : S × S ↦ h P ab.1 ab.2) (mem_univ (α, β))

/-- p. 154: `Δ^{(i)} ≤ H Δ^{(i-1)}`, iterated: the values of `T^i f` lie in an interval of
length `H^i (M - m)`. -/
theorem iterate_spread [Nonempty S] (hP1 : ∀ α, ∑ γ, P α γ = 1) {H : ℝ}
    (hH : ∀ α β, h P α β ≤ H) (hH0 : 0 ≤ H) {f : S → ℝ} {m M : ℝ}
    (hf : ∀ γ, m ≤ f γ ∧ f γ ≤ M) (i : ℕ) :
    ∃ lo hi, (∀ α, lo ≤ (T P)^[i] f α ∧ (T P)^[i] f α ≤ hi) ∧ hi - lo ≤ H ^ i * (M - m) := by
  induction i with
  | zero => exact ⟨m, M, hf, by simp⟩
  | succ i ih =>
    obtain ⟨lo, hi, hb, hlen⟩ := ih
    set g := (T P)^[i] f
    have hspread : 0 ≤ hi - lo := by
      obtain ⟨α⟩ := (inferInstance : Nonempty S)
      linarith [(hb α).1, (hb α).2]
    obtain ⟨β, -, hβ⟩ := exists_mem_eq_inf' (univ_nonempty (α := S)) (T P g)
    refine ⟨T P g β, T P g β + H * (hi - lo), fun α ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [Function.iterate_succ_apply', ← hβ]; exact inf'_le _ (mem_univ α)
    · rw [Function.iterate_succ_apply']
      have := T_sub_le hP1 hb α β
      have := mul_le_mul_of_nonneg_right (hH α β) hspread
      linarith
    · rw [pow_succ']
      have := mul_le_mul_of_nonneg_left hlen hH0
      linarith

/-- p. 154: all the `A^{(i)}_α` approach one limit `a`, and differ from it by at most
`C H^i` with `C = M - m`. -/
theorem iterate_tendsto [Nonempty S] (hP : ∀ α γ, 0 ≤ P α γ) (hP1 : ∀ α, ∑ γ, P α γ = 1)
    {H : ℝ} (hH : ∀ α β, h P α β ≤ H) (hH0 : 0 ≤ H) (hH1 : H < 1) {f : S → ℝ} {m M : ℝ}
    (hf : ∀ γ, m ≤ f γ ∧ f γ ≤ M) :
    ∃ a, ∀ i α, |(T P)^[i] f α - a| ≤ H ^ i * (M - m) := by
  have hstay : ∀ i lo hi, (∀ β, lo ≤ (T P)^[i] f β ∧ (T P)^[i] f β ≤ hi) →
      ∀ j β, lo ≤ (T P)^[i + j] f β ∧ (T P)^[i + j] f β ≤ hi := by
    intro i lo hi hb j
    induction j with
    | zero => exact hb
    | succ j ihj =>
      intro β
      rw [← add_assoc, Function.iterate_succ_apply']
      exact T_mem hP hP1 ihj β
  obtain ⟨α₀⟩ := (inferInstance : Nonempty S)
  set c : ℕ → ℝ := fun i ↦ (T P)^[i] f α₀
  have hstep : ∀ i, dist (c i) (c (i + 1)) ≤ (M - m) * H ^ i := by
    intro i
    obtain ⟨lo, hi, hb, hlen⟩ := iterate_spread hP1 hH hH0 hf i
    have h1 := hstay i lo hi hb 1 α₀
    rw [Real.dist_eq, abs_le]
    constructor <;> nlinarith [(hb α₀).1, (hb α₀).2]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric H (M - m) hH1 hstep)
  refine ⟨a, fun i α ↦ ?_⟩
  obtain ⟨lo, hi, hb, hlen⟩ := iterate_spread hP1 hH hH0 hf i
  have hev : ∀ᶠ j in atTop, lo ≤ c j ∧ c j ≤ hi := eventually_atTop.2 ⟨i, fun j hj ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hstay i lo hi hb k α₀⟩
  have hlo : lo ≤ a := ge_of_tendsto ha (hev.mono fun j hj ↦ hj.1)
  have hhi : a ≤ hi := le_of_tendsto ha (hev.mono fun j hj ↦ hj.2)
  rw [abs_le]
  constructor <;> linarith [(hb α).1, (hb α).2]

end Contraction

section Chain

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- **The hypotheses of §5.** `X k` is the value (the label `α, β, γ, …`) taken by the `k`-th
quantity. Given the values of `x₀, …, x_k`, the probability that `x_{k+1} = γ` is `p_{α,γ}` when
`x_k = α`, independently of the earlier values and of `k`: the identity holds for every event
`E` determined by `x₀, …, x_k`. -/
structure IsChain (μ : Measure Ω) (X : ℕ → Ω → S) (P : S → S → ℝ) : Prop where
  measurable : ∀ k, Measurable (X k)
  markov : ∀ k (E : Set Ω), MeasurableSet[past X k] E → ∀ α γ,
    μ.real (E ∩ {ω | X k ω = α} ∩ {ω | X (k + 1) ω = γ}) =
      P α γ * μ.real (E ∩ {ω | X k ω = α})

namespace IsChain

variable {X : ℕ → Ω → S} {P : S → S → ℝ}

omit [Fintype S] in
theorem past_le (hc : IsChain μ X P) (k : ℕ) : past X k ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun j _ ↦ (hc.measurable j).comap_le

omit [Fintype S] in
theorem past_mono (X : ℕ → Ω → S) {k k' : ℕ} (hk : k ≤ k') : past X k ≤ past X k' :=
  iSup₂_le fun j hj ↦ le_iSup₂ (f := fun j (_ : j ∈ Set.Iic k') ↦
    MeasurableSpace.comap (X j) (inferInstance : MeasurableSpace S)) j
    (Set.mem_Iic.2 ((Set.mem_Iic.1 hj).trans hk))

omit [Fintype S] in
theorem measurableSet_eq (hc : IsChain μ X P) (k : ℕ) (α : S) :
    MeasurableSet {ω | X k ω = α} :=
  hc.measurable k (measurableSet_singleton α)

/-- Splitting an event according to the value of `x_k`. -/
theorem measureReal_eq_sum (hc : IsChain μ X P) {F : Set Ω} (hF : MeasurableSet F) (k : ℕ) :
    μ.real F = ∑ β, μ.real (F ∩ {ω | X k ω = β}) := by
  have hU : F = ⋃ β ∈ (univ : Finset S), F ∩ {ω | X k ω = β} := by
    ext ω; simp
  conv_lhs => rw [hU]
  refine measureReal_biUnion_finset ?_ fun β _ ↦ hF.inter (hc.measurableSet_eq k β)
  intro β _ γ _ hβγ
  refine Set.disjoint_left.2 fun ω h1 h2 ↦ hβγ ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
  rw [← h1.2, h2.2]

/-- p. 152: `a_{k+i} = ∑ p^{(k)}_α A^{(i)}_α`, in the form needed below: for an event `E`
determined by `x₀, …, x_k` and any `f`,
`∑_γ P(E, x_{k+i} = γ) f γ = ∑_α P(E, x_k = α) (T^i f) α`. -/
theorem sum_prob_iterate (hc : IsChain μ X P) {k : ℕ} {E : Set Ω}
    (hE : MeasurableSet[past X k] E) (i : ℕ) (f : S → ℝ) :
    ∑ γ, μ.real (E ∩ {ω | X (k + i) ω = γ}) * f γ =
      ∑ α, μ.real (E ∩ {ω | X k ω = α}) * (T P)^[i] f α := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    have hE' : MeasurableSet[past X (k + i)] E := past_mono X (by omega) _ hE
    have hEm : MeasurableSet E := hc.past_le k _ hE
    rw [Function.iterate_succ_apply, ← ih (T P f)]
    have : ∀ γ, μ.real (E ∩ {ω | X (k + (i + 1)) ω = γ}) =
        ∑ β, P β γ * μ.real (E ∩ {ω | X (k + i) ω = β}) := by
      intro γ
      rw [hc.measureReal_eq_sum (hEm.inter (hc.measurableSet_eq _ γ)) (k + i)]
      refine sum_congr rfl fun β _ ↦ ?_
      rw [← hc.markov (k + i) E hE' β γ]
      congr 1; ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ← add_assoc]; tauto
    simp_rw [this, sum_mul, T, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun β _ ↦ sum_congr rfl fun γ _ ↦ by ring

theorem T_sub_const (hP1 : ∀ α, ∑ γ, P α γ = 1) (f : S → ℝ) (c : ℝ) (i : ℕ) :
    (T P)^[i] (fun γ ↦ f γ - c) = fun α ↦ (T P)^[i] f α - c := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext α
    simp only [T, mul_sub, sum_sub_distrib, ← sum_mul, hP1, one_mul]

theorem integral_comp (hc : IsChain μ X P) (k : ℕ) (φ : S → ℝ) :
    ∫ ω, φ (X k ω) ∂μ = ∑ α, μ.real {ω | X k ω = α} * φ α := by
  have : (fun ω ↦ φ (X k ω)) = fun ω ↦ ∑ α, φ α * {ω | X k ω = α}.indicator 1 ω := by
    funext ω
    rw [Fintype.sum_eq_single (X k ω) fun α hα ↦ by
      simp [Set.indicator, Ne.symm hα]]
    simp [Set.indicator]
  rw [this, integral_finsetSum univ (f := fun α ω ↦ φ α * {ω | X k ω = α}.indicator 1 ω)
    fun α _ ↦ by
      exact ((integrable_const (1 : ℝ)).indicator (hc.measurableSet_eq k α)).const_mul _]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [integral_const_mul, integral_indicator_one (hc.measurableSet_eq k α), mul_comm]

theorem integral_mul_comp (hc : IsChain μ X P) (l k : ℕ) (φ ψ : S → ℝ) :
    ∫ ω, φ (X l ω) * ψ (X k ω) ∂μ =
      ∑ α, ∑ γ, μ.real ({ω | X l ω = α} ∩ {ω | X k ω = γ}) * (φ α * ψ γ) := by
  have hm : ∀ α γ, MeasurableSet ({ω | X l ω = α} ∩ {ω | X k ω = γ}) := fun α γ ↦
    (hc.measurableSet_eq l α).inter (hc.measurableSet_eq k γ)
  have : (fun ω ↦ φ (X l ω) * ψ (X k ω)) = fun ω ↦ ∑ α, ∑ γ,
      φ α * ψ γ * ({ω | X l ω = α} ∩ {ω | X k ω = γ}).indicator 1 ω := by
    funext ω
    rw [Fintype.sum_eq_single (X l ω) fun α hα ↦ by
      simp [Set.indicator, Ne.symm hα]]
    rw [Fintype.sum_eq_single (X k ω) fun γ hγ ↦ by
      simp [Set.indicator, Ne.symm hγ]]
    simp [Set.indicator]
  rw [this, integral_finsetSum univ (f := fun α ω ↦ ∑ γ,
      φ α * ψ γ * ({ω | X l ω = α} ∩ {ω | X k ω = γ}).indicator 1 ω)
    fun α _ ↦ by
      exact integrable_finsetSum _ fun γ _ ↦
        ((integrable_const (1 : ℝ)).indicator (hm α γ)).const_mul _]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [integral_finsetSum univ (f := fun γ ω ↦
      φ α * ψ γ * ({ω | X l ω = α} ∩ {ω | X k ω = γ}).indicator 1 ω)
    fun γ _ ↦ by exact ((integrable_const (1 : ℝ)).indicator (hm α γ)).const_mul _]
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [integral_const_mul, integral_indicator_one (hm α γ), mul_comm]

theorem sum_prob_eq_one (hc : IsChain μ X P) (k : ℕ) : ∑ α, μ.real {ω | X k ω = α} = 1 := by
  rw [← probReal_univ (μ := μ), hc.measureReal_eq_sum MeasurableSet.univ k]
  simp

/-- p. 152: `a_{l+i} = ∑_α p^{(l)}_α A^{(i)}_α`. -/
theorem integral_eq_sum_iterate (hc : IsChain μ X P) (v : S → ℝ) (l i : ℕ) :
    ∫ ω, v (X (l + i) ω) ∂μ = ∑ α, μ.real {ω | X l ω = α} * (T P)^[i] v α := by
  rw [hc.integral_comp]
  have := hc.sum_prob_iterate (k := l) (E := Set.univ) MeasurableSet.univ i v
  simpa using this

/-- The covariance of `x_l` and `x_{l+i}`:
`E z_l z_{l+i} = ∑_α p^{(l)}_α (α - a_l) (A^{(i)}_α - a_{l+i})`. -/
theorem cov_eq (hc : IsChain μ X P) (hP1 : ∀ α, ∑ γ, P α γ = 1) (v : S → ℝ) (l i : ℕ) :
    ∫ ω, (v (X l ω) - ∫ ω', v (X l ω') ∂μ) * (v (X (l + i) ω) - ∫ ω', v (X (l + i) ω') ∂μ) ∂μ
      = ∑ α, μ.real {ω | X l ω = α} * ((v α - ∫ ω', v (X l ω') ∂μ) *
          ((T P)^[i] v α - ∫ ω', v (X (l + i) ω') ∂μ)) := by
  set al := ∫ ω', v (X l ω') ∂μ
  set ak := ∫ ω', v (X (l + i) ω') ∂μ
  rw [hc.integral_mul_comp l (l + i) (fun α ↦ v α - al) (fun γ ↦ v γ - ak)]
  refine sum_congr rfl fun α _ ↦ ?_
  have hE : MeasurableSet[past X l] {ω | X l ω = α} :=
    measurableSet_past X le_rfl (measurableSet_singleton α)
  have h1 := hc.sum_prob_iterate hE i (fun γ ↦ v γ - ak)
  rw [T_sub_const hP1] at h1
  have h2 : ∑ β, μ.real ({ω | X l ω = α} ∩ {ω | X l ω = β}) * ((T P)^[i] v β - ak) =
      μ.real {ω | X l ω = α} * ((T P)^[i] v α - ak) := by
    rw [sum_eq_single α]
    · simp
    · intro β _ hβ
      have : {ω | X l ω = α} ∩ {ω | X l ω = β} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h1 h2; exact hβ (h2 ▸ h1)
      simp [this]
    · simp
  rw [h2] at h1
  calc ∑ γ, μ.real ({ω | X l ω = α} ∩ {ω | X (l + i) ω = γ}) * ((v α - al) * (v γ - ak))
      = (v α - al) * ∑ γ, μ.real ({ω | X l ω = α} ∩ {ω | X (l + i) ω = γ}) * (v γ - ak) := by
        rw [mul_sum]; exact sum_congr rfl fun γ _ ↦ by ring
    _ = _ := by rw [h1]; ring

theorem wavg_mem {ι : Type*} [Fintype ι] {π g : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (hπ1 : ∑ i, π i = 1)
    {lo hi : ℝ} (hg : ∀ i, lo ≤ g i ∧ g i ≤ hi) : lo ≤ ∑ i, π i * g i ∧ ∑ i, π i * g i ≤ hi := by
  constructor
  · calc lo = ∑ i, π i * lo := by rw [← sum_mul, hπ1, one_mul]
      _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hg i).1 (hπ i)
  · calc ∑ i, π i * g i ≤ ∑ i, π i * hi :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hg i).2 (hπ i)
      _ = hi := by rw [← sum_mul, hπ1, one_mul]

/-- p. 155: `|E z_l z_{l+i}| ≤ D H^i`, with `D = (M - m)²` where `m ≤ α ≤ M` for all values. -/
theorem abs_cov_le [Nonempty S] (hc : IsChain μ X P)
    (hP1 : ∀ α, ∑ γ, P α γ = 1) {H : ℝ} (hH : ∀ α β, h P α β ≤ H) (hH0 : 0 ≤ H)
    {v : S → ℝ} {m M : ℝ} (hv : ∀ α, m ≤ v α ∧ v α ≤ M) (l i : ℕ) :
    |∫ ω, (v (X l ω) - ∫ ω', v (X l ω') ∂μ) * (v (X (l + i) ω) - ∫ ω', v (X (l + i) ω') ∂μ) ∂μ|
      ≤ (M - m) ^ 2 * H ^ i := by
  rw [hc.cov_eq hP1 v l i]
  set π : S → ℝ := fun α ↦ μ.real {ω | X l ω = α}
  have hπ : ∀ α, 0 ≤ π α := fun α ↦ measureReal_nonneg
  have hπ1 : ∑ α, π α = 1 := hc.sum_prob_eq_one l
  have hal := wavg_mem hπ hπ1 hv
  rw [← hc.integral_comp l v] at hal
  obtain ⟨lo, hi, hb, hlen⟩ := iterate_spread hP1 hH hH0 hv i
  have hak := wavg_mem hπ hπ1 hb
  rw [← hc.integral_eq_sum_iterate v l i] at hak
  have hMm : 0 ≤ M - m := by
    obtain ⟨α⟩ := (inferInstance : Nonempty S); linarith [(hv α).1, (hv α).2]
  calc _ ≤ ∑ α, |π α * ((v α - ∫ ω', v (X l ω') ∂μ) *
          ((T P)^[i] v α - ∫ ω', v (X (l + i) ω') ∂μ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ α, π α * ((M - m) * (H ^ i * (M - m))) := by
        refine sum_le_sum fun α _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hπ α), abs_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (abs_nonneg _) hMm) (hπ α)
        · rw [abs_le]; constructor <;> linarith [(hv α).1, (hv α).2]
        · rw [abs_le]; constructor <;> linarith [(hb α).1, (hb α).2]
    _ = _ := by rw [← sum_mul, hπ1]; ring

/-- **§5, the law of large numbers for quantities linked in a chain.** If all the transition
probabilities `p_{α,γ}` are positive, the expectations `a_k` tend to a limit `a`, and for every
`ε > 0` the probability that `(x₁ + ⋯ + xₙ)/n` differs from `a` by at least `ε` tends to zero. -/
theorem lln (hc : IsChain μ X P) (hP : ∀ α γ, 0 < P α γ) (hP1 : ∀ α, ∑ γ, P α γ = 1)
    (v : S → ℝ) : ∃ a, Tendsto (fun k ↦ ∫ ω, v (X k ω) ∂μ) atTop (𝓝 a) ∧
      ∀ ε, 0 < ε → Tendsto (fun n : ℕ ↦
        μ.real {ω | ε ≤ |(∑ i ∈ range n, v (X i ω)) / n - a|}) atTop (𝓝 0) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have : Nonempty S := ⟨X 0 (Classical.arbitrary Ω)⟩
  have hP0 : ∀ α γ, 0 ≤ P α γ := fun α γ ↦ (hP α γ).le
  obtain ⟨M, hM⟩ := Finite.exists_le v
  obtain ⟨m, hm⟩ := Finite.exists_ge v
  have hv : ∀ α, m ≤ v α ∧ v α ≤ M := fun α ↦ ⟨hm α, hM α⟩
  obtain ⟨H, hH0, hH1, hH⟩ := exists_H hP hP1
  obtain ⟨a, ha⟩ := iterate_tendsto hP0 hP1 hH hH0 hH1 hv
  have hmean : Tendsto (fun k ↦ ∫ ω, v (X k ω) ∂μ) atTop (𝓝 a) := by
    have hlim : Tendsto (fun k : ℕ ↦ H ^ k * (M - m)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hH0 hH1).mul_const (M - m)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hlim)
    have := hc.integral_eq_sum_iterate v 0 k
    rw [zero_add] at this
    rw [this, Real.norm_eq_abs, ← one_mul a, ← hc.sum_prob_eq_one 0, sum_mul, ← sum_sub_distrib]
    calc _ ≤ ∑ α, |μ.real {ω | X 0 ω = α} * (T P)^[k] v α - μ.real {ω | X 0 ω = α} * a| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ α, μ.real {ω | X 0 ω = α} * (H ^ k * (M - m)) := by
          refine sum_le_sum fun α _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
          exact mul_le_mul_of_nonneg_left (ha k α) measureReal_nonneg
      _ = _ := by rw [← sum_mul, hc.sum_prob_eq_one 0, one_mul]
  refine ⟨a, hmean, fun ε hε ↦ ?_⟩
  have hL : ∀ i, MemLp (fun ω ↦ v (X i ω)) 2 μ := fun i ↦
    MemLp.of_bound ((Measurable.of_discrete (f := v)).comp (hc.measurable i)).aestronglyMeasurable
      (|m| + |M|) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hv (X i ω), abs_nonneg m, abs_nonneg M, neg_abs_le m,
          le_abs_self M])
  refine lln_of_cov_decay (fun i ω ↦ v (X i ω)) hL (D := (M - m) ^ 2) hH0 hH1
    (fun k ↦ ?_) (fun l k hlk ↦ ?_) hmean hε
  · have := hc.abs_cov_le hP1 hH hH0 hv k 0
    simp only [add_zero, pow_zero, mul_one] at this
    simpa [sq] using (le_abs_self _).trans this
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hlk.le
    simpa using hc.abs_cov_le hP1 hH hH0 hv l i

end IsChain

end Chain

end SovietLean.Markov1906
