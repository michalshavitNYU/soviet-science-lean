module

public import SovietLean.Probability.Markov1906

/-!
# Markov (1913), *Statistical investigation of the text of "Eugene Onegin"*

Entry: `entries/probability/1913-markov-eugene-onegin/`.

A. A. Markov, «Примѣръ статистическаго изслѣдованія надъ текстомъ "Евгенія Онѣгина",
иллюстрирующій связь испытаній въ цѣпь», *Izvestiya Imperatorskoi akademii nauk*
(*Bulletin de l'Académie Impériale des Sciences de St.-Pétersbourg*), 6th series, 7 (1913),
no. 3, 153–162 (presented 23 January 1913).

## The paper

Markov applies the theory of simple and complex (second-order) Markov chains—developed in his
1906, 1907, and 1911 papers—to a sequence of 20,000 consecutive Russian letters (omitting `ъ`
and `ь`) from Pushkin's *Eugene Onegin* (Chapter 1 and 16 stanzas of Chapter 2), classifying
each letter as a vowel or a consonant.

1. **Two groupings into 200 hundreds (pp. 153–157, 160–162).** Writing each consecutive hundred
   as a $10 \times 10$ square and pairing columns $(1,6), (2,7), (3,8), (4,9), (5,10)$ across
   each block of five consecutive hundreds yields 40 small $5 \times 5$ tables (p. 155) whose
   column sums give the 200 sequential hundred-letter vowel counts (mean $43.19$, sum of squared
   deviations from $43.2$ equal to $1022.8$, empirical dispersion coefficient
   $5114 / 24537.6 \approx 0.208$) and whose row sums give 200 column-paired hundred-letter
   counts of letters spaced 5 apart (same mean $43.19$, sum of squared deviations $5788.8$,
   empirical dispersion coefficient $28944 / 24537.6 \approx 1.18$).
2. **Simple chain model (p. 158).** Counting consecutive pairs (`vowel, vowel` = 1104 out of
   8638 vowels; `vowel, consonant` = 7534; `consonant, consonant` = 3827) gives $p_1 \approx 0.128$,
   $p_0 \approx 0.663$, $\delta = p_1 - p_0 = -0.535$, and theoretical simple-chain dispersion
   coefficient $(1 + \delta)/(1 - \delta) = 465/1535 \approx 0.3$.
3. **Complex (second-order) chain model (pp. 159–160).** Counting triples (`vowel, vowel, vowel`
   = 115; `consonant, consonant, consonant` = 505) gives $p_{1,1} \approx 0.104$,
   $q_{0,0} \approx 0.132$, $\varepsilon = -24/872 \approx -0.027$,
   $\eta = -205/663 \approx -0.309$, and Markov's complex-chain dispersion formula gives $0.195$,
   closely matching the empirical $0.208$.
4. **Least squares without independence and grouping tests (pp. 157, 160–162).** Markov remarks
   that linearity of expectation preserves the unbiasedness of the weighted mean and of the
   weighted mean squared deviation even for dependent variables, while the additive weight rule
   fails. Grouping the 200 counts in sums of 2, 4, and 5 confirms approximate independence for
   the sequential hundreds ($827.6, 975.2, 1004$ vs $1022.8$) and strong within-group negative
   dependence for the column-paired hundreds ($3551.6, 3087.2$ [printed $3089.2$], $1004$ vs
   $5788.8$).

## Formal version

| Paper | Lean | Status |
|---|---|---|
| pp. 153, 158: simple chain stationary relations | `simpleChain_stationary_relations` | proved |
| p. 158: exact finite-$n$ variance of $S_n - np$ | `simpleChain_second_moment_eq` | proved |
| p. 158: exact finite-$n$ dispersion ratio | `simpleChain_dispersion_eq` | proved |
| p. 158: asymptotic dispersion ratio | `simpleChain_dispersion_tendsto` | proved |
| p. 159: second-order balance for vowels | `IsComplexChain.stationary_one` | proved |
| p. 159: parameter $\varepsilon = (p_{1,1} - p_1)/q_1$ | `IsComplexChain.eps_eq` | proved |
| p. 159: second-order balance for consonants | `IsComplexChain.stationary_zero` | proved |
| p. 159: parameter $\eta = (q_{0,0} - q_0)/p_0$ | `IsComplexChain.eta_eq` | proved |
| p. 159: equivalence of complex-chain forms | `complexDispersion_algebraic_eq` | proved |
| p. 159: reduction to simple chain | `complexDispersion_eq_simple` | proved |
| pp. 159–160: asymptotic complex dispersion | `IsComplexChain.dispersion_tendsto` | proved |
| p. 161: weighted mean without independence | `weighted_mean_expectation` | proved |
| p. 161: weighted sq. dev. without independence | `weighted_sq_dev_expectation` | proved |
| pp. 157, 162: grouped SS invariance | `grouped_sum_sq_dev_expectation` | proved |
| pp. 155–156: sequential table & SS 1022.8 | `onegin_seq_verification` | proved |
| p. 157: grouped SS for sequential hundreds | `onegin_seq_grouped_ss` | proved |
| pp. 155, 160: column-paired table & SS 5788.8 | `onegin_alt_verification` | proved |
| p. 162: grouped SS for column-paired hundreds | `onegin_alt_grouped_ss` | proved |
| pp. 157–160, 162: pair/triple & dispersion | `onegin_dispersion_estimates` | proved |

## How the formal statements match the source

* **Simple chain.** Reuses `SovietLean.Markov1906.IsSimpleChain μ X p p₁ p₀` (identifying Markov's
  1906/1907 parameters $p', p''$ or $p_1, p_2$ with the 1913 parameters $p_1, p_0$, as Markov notes
  on p. 153). The exact finite-$n$ variance formula is proved by summing the covariances
  `IsSimpleChain.cov_eq'` from `Markov1906`.
* **Complex (second-order) chain.** `IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀` encodes a
  stationary two-state sequence in which the probability of $X_{k+2} = 1$ given the entire past
  $X_0, \ldots, X_{k+1}$ depends only on $(X_k, X_{k+1})$, with probabilities
  $p_{1,1}, p_{1,0}, p_{0,1}, p_{0,0}$. The asymptotic dispersion theorem
  `IsComplexChain.dispersion_tendsto` is proved directly from this definition via an explicit
  closed-form solution of the Poisson equation $(I - P)g = f$ on the four pair states, yielding a
  martingale-difference decomposition with uniformly bounded remainder.
* **Data tables.** The entire $40 \times 5 \times 5$ array of cell counts from p. 155 is encoded
  as `oneginTables`, and all row sums, column sums, frequency histograms, sums of squared
  deviations, and numerical dispersion estimates are machine-checked over `ℕ`/`ℤ`/`ℝ`.
  In `onegin_alt_grouped_ss`, Lean confirms that the 50 four-sums of the column-paired hundreds
  have exact sum of squared deviations $3087.2$, establishing a $+2$ slip (or misprint of `7` as
  `9`) in Markov's printed value $3089.2$ on p. 162.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace SovietLean.Markov1913

open SovietLean.Markov1906

/-! ## §1. Simple two-state Markov chain: stationary relations and dispersion (pp. 153, 158) -/

section SimpleChain

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **pp. 153, 158.** Stationary probability relations for a simple two-state Markov chain
with parameters `p`, `p₁`, `p₀` (and `q = 1 - p`, `q₁ = 1 - p₁`, `q₀ = 1 - p₀`, `δ = p₁ - p₀`):
* `p = p * p₁ + q * p₀`,
* `q = p * q₁ + q * q₀`,
* `p * q₁ = q * p₀` (detailed balance),
* `p * (1 - δ) = p₀` and `q * (1 - δ) = q₁`. -/
theorem simpleChain_stationary_relations {X : ℕ → Ω → ℝ} {p p₁ p₀ : ℝ}
    (h : IsSimpleChain μ X p p₁ p₀) :
    p = p * p₁ + (1 - p) * p₀ ∧
    (1 - p) = p * (1 - p₁) + (1 - p) * (1 - p₀) ∧
    p * (1 - p₁) = (1 - p) * p₀ ∧
    p * (1 - (p₁ - p₀)) = p₀ ∧
    (1 - p) * (1 - (p₁ - p₀)) = 1 - p₁ := by
  have hp : p = p * p₁ + (1 - p) * p₀ := h.stationary
  refine ⟨hp, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Helper identity: summing `1 + 2 * ∑_{l < k} δ^(k - l)` over `k ∈ range n` when `δ ≠ 1`. -/
theorem sum_simple_corr (δ : ℝ) (hδ : δ ≠ 1) (n : ℕ) :
    ∑ k ∈ range n, (1 + 2 * ∑ l ∈ range k, δ ^ (k - l)) =
      (n : ℝ) * ((1 + δ) / (1 - δ)) - 2 * δ * (1 - δ ^ n) / (1 - δ) ^ 2 := by
  have h1 : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ.symm
  have hterm : ∀ k : ℕ, 1 + 2 * ∑ l ∈ range k, δ ^ (k - l) =
      (1 + δ) / (1 - δ) - (2 * δ / (1 - δ)) * δ ^ k := by
    intro k
    rw [sum_pow_sub, geom_sum_eq hδ]
    field_simp [h1, sub_ne_zero.mpr hδ]
    ring
  simp_rw [hterm, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, geom_sum_eq hδ]
  field_simp [h1, sub_ne_zero.mpr hδ]
  ring

/-- **p. 158 (and Markov 1907).** Exact finite-`n` variance (second central moment) of
`Sₙ = X₀ + ⋯ + X_{n-1}` in a stationary simple two-state Markov chain when `δ = p₁ - p₀ ≠ 1`:
`E (Sₙ - n p)² = p (1 - p) (n (1 + δ)/(1 - δ) - 2 δ (1 - δⁿ)/(1 - δ)²)`. -/
theorem simpleChain_second_moment_eq {X : ℕ → Ω → ℝ} {p p₁ p₀ : ℝ}
    (h : IsSimpleChain μ X p p₁ p₀) (hδ : p₁ - p₀ ≠ 1) (n : ℕ) :
    ∫ ω, dev (μ := μ) X n ω ^ 2 ∂μ =
      p * (1 - p) * ((n : ℝ) * ((1 + (p₁ - p₀)) / (1 - (p₁ - p₀)))
        - 2 * (p₁ - p₀) * (1 - (p₁ - p₀) ^ n) / (1 - (p₁ - p₀)) ^ 2) := by
  rw [integral_dev_sq X h.memLp n]
  have hterm : ∀ k ∈ range n,
      ∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ +
        2 * ∑ l ∈ range k, ∫ ω, (X l ω - ∫ ω', X l ω' ∂μ) * (X k ω - ∫ ω', X k ω' ∂μ) ∂μ =
      p * (1 - p) * (1 + 2 * ∑ l ∈ range k, (p₁ - p₀) ^ (k - l)) := by
    intro k _
    rw [h.var_eq k, sum_congr rfl fun l hl ↦ h.cov_eq' (mem_range.1 hl).le, ← mul_sum]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_simple_corr (p₁ - p₀) hδ n]

/-- **p. 158.** Exact finite-`n` dispersion coefficient `E (Sₙ - n p)² / (n p q)` for `n ≥ 1`
in a simple two-state Markov chain with `δ = p₁ - p₀ ≠ 1` and `p(1 - p) ≠ 0`. -/
theorem simpleChain_dispersion_eq {X : ℕ → Ω → ℝ} {p p₁ p₀ : ℝ}
    (h : IsSimpleChain μ X p p₁ p₀) (hpq : p * (1 - p) ≠ 0) (hδ : p₁ - p₀ ≠ 1)
    {n : ℕ} (hn : n ≠ 0) :
    (∫ ω, dev (μ := μ) X n ω ^ 2 ∂μ) / ((n : ℝ) * (p * (1 - p))) =
      (1 + (p₁ - p₀)) / (1 - (p₁ - p₀))
        - 2 * (p₁ - p₀) * (1 - (p₁ - p₀) ^ n) / ((n : ℝ) * (1 - (p₁ - p₀)) ^ 2) := by
  rw [simpleChain_second_moment_eq h hδ n]
  have hp : p ≠ 0 := left_ne_zero_of_mul hpq
  have hq : 1 - p ≠ 0 := right_ne_zero_of_mul hpq
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : 1 - (p₁ - p₀) ≠ 0 := sub_ne_zero.mpr hδ.symm
  field_simp [hp, hq, hn', h1]

/-- **p. 158.** Asymptotic theoretical dispersion coefficient of a simple two-state Markov chain:
for `|δ| < 1` and `p(1 - p) ≠ 0`,
`E (Sₙ - n p)² / (n p q) → (1 + δ) / (1 - δ)` as `n → ∞`. -/
theorem simpleChain_dispersion_tendsto {X : ℕ → Ω → ℝ} {p p₁ p₀ : ℝ}
    (h : IsSimpleChain μ X p p₁ p₀) (hpq : p * (1 - p) ≠ 0) (hδ : |p₁ - p₀| < 1) :
    Tendsto (fun n : ℕ ↦ (∫ ω, dev (μ := μ) X n ω ^ 2 ∂μ) / ((n : ℝ) * (p * (1 - p))))
      atTop (𝓝 ((1 + (p₁ - p₀)) / (1 - (p₁ - p₀)))) := by
  set δ := p₁ - p₀
  have hδ1 : δ ≠ 1 := by linarith [(abs_lt.mp hδ).2]
  have hpow : Tendsto (fun n : ℕ ↦ δ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hδ
  have hnum : Tendsto (fun n : ℕ ↦ 2 * δ * (1 - δ ^ n) / (1 - δ) ^ 2) atTop
      (𝓝 (2 * δ * (1 - 0) / (1 - δ) ^ 2)) :=
    (((tendsto_const_nhds.sub hpow).const_mul (2 * δ)).div_const ((1 - δ) ^ 2))
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hrem : Tendsto (fun n : ℕ ↦ 2 * δ * (1 - δ ^ n) / ((n : ℝ) * (1 - δ) ^ 2)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (2 * δ * (1 - δ ^ n) / (1 - δ) ^ 2) * ((1 : ℝ) / (n : ℝ)))
        atTop (𝓝 ((2 * δ * (1 - 0) / (1 - δ) ^ 2) * 0)) := hnum.mul hinv
    simp only [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    rw [div_mul_div_comm, mul_one, mul_comm ((1 - δ) ^ 2)]
  have hlim : Tendsto
      (fun n : ℕ ↦ (1 + δ) / (1 - δ) - 2 * δ * (1 - δ ^ n) / ((n : ℝ) * (1 - δ) ^ 2))
      atTop (𝓝 ((1 + δ) / (1 - δ))) := by
    have := tendsto_const_nhds (x := (1 + δ) / (1 - δ)) (f := atTop) |>.sub hrem
    simpa only [sub_zero] using this
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (simpleChain_dispersion_eq h hpq hδ1 (by omega)).symm

end SimpleChain

/-! ## §2. Complex (second-order) Markov chain and dispersion formula (pp. 153, 159–160) -/

section ComplexChain

/-- **p. 159.** The right-hand form of Markov's theoretical dispersion coefficient for a complex
(second-order) binary Markov chain:
`((1 + δ) / (1 - δ)) * ((1 + ε) / (2 * (1 - ε)) + (1 + η) / (2 * (1 - η)))
  + (q - p) * (η - ε) / ((1 - ε) * (1 - η))`, where `q = 1 - p`. -/
noncomputable def complexDispersion (p δ ε η : ℝ) : ℝ :=
  ((1 + δ) / (1 - δ)) * ((1 + ε) / (2 * (1 - ε)) + (1 + η) / (2 * (1 - η))) +
    ((1 - p) - p) * (η - ε) / ((1 - ε) * (1 - η))

/-- **p. 159.** Algebraic equivalence between the two forms of Markov's complex-chain dispersion
coefficient displayed on p. 159 (with `q = 1 - p`). -/
theorem complexDispersion_algebraic_eq {p q δ ε η : ℝ} (hpq : p + q = 1)
    (hδ : 1 - δ ≠ 0) (hε : 1 - ε ≠ 0) (hη : 1 - η ≠ 0) :
    ((q * (1 - 3 * ε) * (1 - η) + p * (1 - 3 * η) * (1 - ε) - 2 * (1 - ε) * (1 - η)) * (1 - δ)
        + 2 * (1 - ε * η)) / ((1 - δ) * (1 - ε) * (1 - η)) =
      complexDispersion p δ ε η := by
  have hq : q = 1 - p := by linarith
  subst hq
  unfold complexDispersion
  field_simp [hδ, hε, hη]
  ring

/-- When `ε = 0` and `η = 0`, the complex-chain dispersion coefficient reduces to the simple-chain
dispersion coefficient `(1 + δ) / (1 - δ)`. -/
theorem complexDispersion_eq_simple (p δ : ℝ) :
    complexDispersion p δ 0 0 = (1 + δ) / (1 - δ) := by
  unfold complexDispersion
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **pp. 153, 159.** A stationary second-order ("complex") binary Markov chain.
`X k` takes values `1` (vowel) or `0` (consonant), with constant marginal probability
`P(X k = 1) = p`, stationary pair probabilities `P(X k = 1, X (k+1) = 1) = p * p₁` and
`P(X k = 0, X (k+1) = 1) = (1 - p) * p₀`, and second-order transition probabilities
`p₁₁, p₁₀, p₀₁, p₀₀` for `X (k+2) = 1` given `(X k, X (k+1))` and any event `E` determined
by `X 0, …, X (k+1)`. -/
structure IsComplexChain (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀ : ℝ) : Prop where
  measurable : ∀ k, Measurable (X k)
  zero_or_one : ∀ k ω, X k ω = 0 ∨ X k ω = 1
  prob : ∀ k, μ.real {ω | X k ω = 1} = p
  pair_one_one : ∀ k, μ.real ({ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 1}) = p * p₁
  pair_zero_one : ∀ k, μ.real ({ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 1}) = (1 - p) * p₀
  after_one_one : ∀ k (E : Set Ω), MeasurableSet[past X (k + 1)] E →
    μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 1} ∩ {ω | X (k + 2) ω = 1}) =
      p₁₁ * μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 1})
  after_one_zero : ∀ k (E : Set Ω), MeasurableSet[past X (k + 1)] E →
    μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 0} ∩ {ω | X (k + 2) ω = 1}) =
      p₁₀ * μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 0})
  after_zero_one : ∀ k (E : Set Ω), MeasurableSet[past X (k + 1)] E →
    μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 1} ∩ {ω | X (k + 2) ω = 1}) =
      p₀₁ * μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 1})
  after_zero_zero : ∀ k (E : Set Ω), MeasurableSet[past X (k + 1)] E →
    μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 0} ∩ {ω | X (k + 2) ω = 1}) =
      p₀₀ * μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 0})

namespace IsComplexChain

variable {X : ℕ → Ω → ℝ} {p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀ : ℝ}

theorem measurableSet_eq (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀) (k : ℕ) (c : ℝ) :
    MeasurableSet {ω | X k ω = c} :=
  h.measurable k (measurableSet_singleton c)

theorem past_le (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀) (k : ℕ) :
    past X k ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun j _ ↦ (h.measurable j).comap_le

theorem zero_eq_compl (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀) (k : ℕ) :
    {ω | X k ω = 0} = {ω | X k ω = 1}ᶜ := by
  ext ω; rcases h.zero_or_one k ω with h0 | h1 <;> simp [*]

theorem prob_zero (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀) (k : ℕ) :
    μ.real {ω | X k ω = 0} = 1 - p := by
  rw [h.zero_eq_compl k, measureReal_compl (h.measurableSet_eq k 1), h.prob k, probReal_univ]

theorem inter_split (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    {S : Set Ω} (k : ℕ) :
    μ.real (S ∩ {ω | X k ω = 1}) + μ.real (S ∩ {ω | X k ω = 0}) = μ.real S := by
  have hs := measureReal_inter_add_sdiff (μ := μ) (s := S) (h.measurableSet_eq k 1)
  have hdiff : S \ {ω | X k ω = 1} = S ∩ {ω | X k ω = 0} := by
    ext ω; rcases h.zero_or_one k ω with h0 | h1 <;> simp [*]
  rw [hdiff] at hs
  exact hs

/-- First-order stationarity for a complex chain: `p = p * p₁ + (1 - p) * p₀`. -/
theorem stationary (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀) :
    p = p * p₁ + (1 - p) * p₀ := by
  have hs := h.inter_split (S := {ω | X 1 ω = 1}) 0
  rw [Set.inter_comm _ {ω | X 0 ω = 1}, Set.inter_comm _ {ω | X 0 ω = 0},
    h.pair_one_one 0, h.pair_zero_one 0, h.prob 1] at hs
  exact hs.symm

theorem pair_one_zero (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀) (k : ℕ) :
    μ.real ({ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 0}) = p * (1 - p₁) := by
  have hs := h.inter_split (S := {ω | X k ω = 1}) (k + 1)
  rw [h.pair_one_one k, h.prob k] at hs
  linarith

theorem pair_zero_zero (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀) (k : ℕ) :
    μ.real ({ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 0}) = (1 - p) * (1 - p₀) := by
  have hs := h.inter_split (S := {ω | X k ω = 0}) (k + 1)
  rw [h.pair_zero_one k, h.prob_zero k] at hs
  linarith

/-- Second-order transition probabilities for `X (k + 2) = 0`. -/
theorem after_zero_target (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (k : ℕ) (E : Set Ω) (hE : MeasurableSet[past X (k + 1)] E) :
    μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 1} ∩ {ω | X (k + 2) ω = 0}) =
      (1 - p₁₁) * μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 1}) ∧
    μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 0} ∩ {ω | X (k + 2) ω = 0}) =
      (1 - p₁₀) * μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 0}) ∧
    μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 1} ∩ {ω | X (k + 2) ω = 0}) =
      (1 - p₀₁) * μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 1}) ∧
    μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 0} ∩ {ω | X (k + 2) ω = 0}) =
      (1 - p₀₀) * μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 0}) := by
  have s11 := h.inter_split (S := E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 1}) (k + 2)
  have s10 := h.inter_split (S := E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 0}) (k + 2)
  have s01 := h.inter_split (S := E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 1}) (k + 2)
  have s00 := h.inter_split (S := E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 0}) (k + 2)
  rw [h.after_one_one k E hE] at s11
  rw [h.after_one_zero k E hE] at s10
  rw [h.after_zero_one k E hE] at s01
  rw [h.after_zero_zero k E hE] at s00
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **p. 159.** Second-order stationary balance for vowels:
`p₁ = p₁ * p₁₁ + (1 - p₁) * p₀₁` (assuming `p ≠ 0`). -/
theorem stationary_one (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀) (hp : p ≠ 0) :
    p₁ = p₁ * p₁₁ + (1 - p₁) * p₀₁ := by
  have hs := h.inter_split (S := {ω | X 1 ω = 1} ∩ {ω | X 2 ω = 1}) 0
  have e1 : ({ω | X 1 ω = 1} ∩ {ω | X 2 ω = 1}) ∩ {ω | X 0 ω = 1} =
      Set.univ ∩ {ω | X 0 ω = 1} ∩ {ω | X 1 ω = 1} ∩ {ω | X 2 ω = 1} := by ext; simp; tauto
  have e0 : ({ω | X 1 ω = 1} ∩ {ω | X 2 ω = 1}) ∩ {ω | X 0 ω = 0} =
      Set.univ ∩ {ω | X 0 ω = 0} ∩ {ω | X 1 ω = 1} ∩ {ω | X 2 ω = 1} := by ext; simp; tauto
  rw [e1, e0, h.after_one_one 0 Set.univ MeasurableSet.univ,
    h.after_zero_one 0 Set.univ MeasurableSet.univ,
    Set.univ_inter, Set.univ_inter, h.pair_one_one 0, h.pair_zero_one 0, h.pair_one_one 1] at hs
  have hstat := h.stationary
  have hmul : p * p₁ = p * (p₁ * p₁₁ + (1 - p₁) * p₀₁) := by
    linear_combination -hs - p₀₁ * hstat
  exact mul_left_cancel₀ hp hmul

/-- **p. 159.** Second-order stationary balance for consonants:
`1 - p₀ = (1 - p₀) * (1 - p₀₀) + p₀ * (1 - p₁₀)` (assuming `1 - p ≠ 0`). -/
theorem stationary_zero (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀) (hq : 1 - p ≠ 0) :
    1 - p₀ = (1 - p₀) * (1 - p₀₀) + p₀ * (1 - p₁₀) := by
  have hs := h.inter_split (S := {ω | X 1 ω = 0} ∩ {ω | X 2 ω = 0}) 0
  have e1 : ({ω | X 1 ω = 0} ∩ {ω | X 2 ω = 0}) ∩ {ω | X 0 ω = 1} =
      Set.univ ∩ {ω | X 0 ω = 1} ∩ {ω | X 1 ω = 0} ∩ {ω | X 2 ω = 0} := by ext; simp; tauto
  have e0 : ({ω | X 1 ω = 0} ∩ {ω | X 2 ω = 0}) ∩ {ω | X 0 ω = 0} =
      Set.univ ∩ {ω | X 0 ω = 0} ∩ {ω | X 1 ω = 0} ∩ {ω | X 2 ω = 0} := by ext; simp; tauto
  have ht := h.after_zero_target 0 Set.univ MeasurableSet.univ
  rw [e1, e0, ht.2.1, ht.2.2.2, Set.univ_inter, Set.univ_inter,
    h.pair_one_zero 0, h.pair_zero_zero 0, h.pair_zero_zero 1] at hs
  have hstat := h.stationary
  have hmul : (1 - p) * (1 - p₀) = (1 - p) * ((1 - p₀) * (1 - p₀₀) + p₀ * (1 - p₁₀)) := by
    linear_combination -hs + (1 - p₁₀) * hstat
  exact mul_left_cancel₀ hq hmul

/-- **p. 159.** Markov's parameter `ε = p₁₁ - p₀₁` satisfies `ε = (p₁₁ - p₁) / q₁`
(where `q₁ = 1 - p₁`). -/
theorem eps_eq (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (hp : p ≠ 0) (hq1 : 1 - p₁ ≠ 0) :
    p₁₁ - p₀₁ = (p₁₁ - p₁) / (1 - p₁) := by
  have h1 := h.stationary_one hp
  field_simp [hq1]
  linarith

/-- **p. 159.** Markov's parameter `η = q₀₀ - q₁₀ = p₁₀ - p₀₀` satisfies `η = (q₀₀ - q₀) / p₀`
(where `q₀ = 1 - p₀`, `q₀₀ = 1 - p₀₀`, `q₁₀ = 1 - p₁₀`). -/
theorem eta_eq (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (hq : 1 - p ≠ 0) (hp0 : p₀ ≠ 0) :
    (1 - p₀₀) - (1 - p₁₀) = ((1 - p₀₀) - (1 - p₀)) / p₀ := by
  have h0 := h.stationary_zero hq
  field_simp [hp0]
  linarith

/-- Parameterization of `p₁, p₀, p₁₁, p₀₁, p₀₀, p₁₀` in terms of `(p, δ, ε, η)`. -/
theorem param_identities (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (hp : p ≠ 0) (hq : 1 - p ≠ 0) :
    let δ := p₁ - p₀
    let ε := p₁₁ - p₀₁
    let η := p₁₀ - p₀₀
    p₁ = p + (1 - p) * δ ∧
    p₀ = p * (1 - δ) ∧
    p₁₁ = p₁ + (1 - p₁) * ε ∧
    p₀₁ = p₁ * (1 - ε) ∧
    p₀₀ = p₀ * (1 - η) ∧
    p₁₀ = p₀ + (1 - p₀) * η := by
  have hs := h.stationary
  have h1 := h.stationary_one hp
  have h0 := h.stationary_zero hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The four values of the explicit Poisson potential `g : {0,1}² → ℝ` solving `(I - P) g = f`
with `f(a, b) = b - p`, normalized by `g(0, 0) = 0`. -/
noncomputable def poissonG (δ ε η : ℝ) (a b : Bool) : ℝ :=
  match a, b with
  | false, false => 0
  | false, true  => 1 / ((1 - δ) * (1 - η))
  | true,  false => η / ((1 - δ) * (1 - η))
  | true,  true  => 1 / ((1 - δ) * (1 - ε)) + η / ((1 - δ) * (1 - η))

/-- The explicit potential `poissonG` solves all four Poisson equations `(I - P) g = f`. -/
theorem poissonG_eq (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (hp : p ≠ 0) (hq : 1 - p ≠ 0)
    (hδ : 1 - (p₁ - p₀) ≠ 0) (hε : 1 - (p₁₁ - p₀₁) ≠ 0) (hη : 1 - (p₁₀ - p₀₀) ≠ 0) :
    let δ := p₁ - p₀
    let ε := p₁₁ - p₀₁
    let η := p₁₀ - p₀₀
    let g := poissonG δ ε η
    (p₀₀ * g false true + (1 - p₀₀) * g false false - g false false + (0 - p) = 0) ∧
    (p₀₁ * g true true + (1 - p₀₁) * g true false - g false true + (1 - p) = 0) ∧
    (p₁₀ * g false true + (1 - p₁₀) * g false false - g true false + (0 - p) = 0) ∧
    (p₁₁ * g true true + (1 - p₁₁) * g true false - g true true + (1 - p) = 0) := by
  obtain ⟨hp1, hp0, hp11, hp01, hp00, hp10⟩ := h.param_identities hp hq
  set δ := p₁ - p₀
  set ε := p₁₁ - p₀₁
  set η := p₁₀ - p₀₀
  dsimp only [poissonG]
  have hp11' : p₁₁ = (p + (1 - p) * δ) + (1 - (p + (1 - p) * δ)) * ε := by rw [hp11, hp1]
  have hp01' : p₀₁ = (p + (1 - p) * δ) * (1 - ε) := by rw [hp01, hp1]
  have hp00' : p₀₀ = p * (1 - δ) * (1 - η) := by rw [hp00, hp0]
  have hp10' : p₁₀ = p * (1 - δ) + (1 - p * (1 - δ)) * η := by rw [hp10, hp0]
  rw [hp11', hp01', hp00', hp10']
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hδ, hε, hη] <;> ring

/-- Exact one-step martingale-difference variance for `poissonG` equals
`p * (1 - p) * complexDispersion`. -/
theorem poissonG_martingale_var (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (hp : p ≠ 0) (hq : 1 - p ≠ 0)
    (hδ : 1 - (p₁ - p₀) ≠ 0) (hε : 1 - (p₁₁ - p₀₁) ≠ 0) (hη : 1 - (p₁₀ - p₀₀) ≠ 0) :
    let δ := p₁ - p₀
    let ε := p₁₁ - p₀₁
    let η := p₁₀ - p₀₀
    let g := poissonG δ ε η
    ((1 - p) * (1 - p₀)) * (p₀₀ * (g false true - g false false + (0 - p)) ^ 2 +
        (1 - p₀₀) * (g false false - g false false + (0 - p)) ^ 2) +
    ((1 - p) * p₀) * (p₀₁ * (g true true - g false true + (1 - p)) ^ 2 +
        (1 - p₀₁) * (g true false - g false true + (1 - p)) ^ 2) +
    (p * (1 - p₁)) * (p₁₀ * (g false true - g true false + (0 - p)) ^ 2 +
        (1 - p₁₀) * (g false false - g true false + (0 - p)) ^ 2) +
    (p * p₁) * (p₁₁ * (g true true - g true true + (1 - p)) ^ 2 +
        (1 - p₁₁) * (g true false - g true true + (1 - p)) ^ 2) =
      p * (1 - p) * complexDispersion p δ ε η := by
  obtain ⟨hp1, hp0, hp11, hp01, hp00, hp10⟩ := h.param_identities hp hq
  set δ := p₁ - p₀
  set ε := p₁₁ - p₀₁
  set η := p₁₀ - p₀₀
  dsimp only [poissonG]
  have d01 : 1 / ((1 - δ) * (1 - ε)) + η / ((1 - δ) * (1 - η))
      - 1 / ((1 - δ) * (1 - η)) + (1 - p) =
      ε / ((1 - δ) * (1 - ε)) + (1 - p) := by field_simp [hδ, hε, hη]; ring
  have d02 : η / ((1 - δ) * (1 - η)) - 1 / ((1 - δ) * (1 - η)) + (1 - p) =
      -1 / (1 - δ) + (1 - p) := by field_simp [hδ, hη]; ring
  have d10 : 1 / ((1 - δ) * (1 - η)) - η / ((1 - δ) * (1 - η)) + (0 - p) =
      1 / (1 - δ) - p := by field_simp [hδ, hη]; ring
  have d11 : η / ((1 - δ) * (1 - η)) -
      (1 / ((1 - δ) * (1 - ε)) + η / ((1 - δ) * (1 - η))) + (1 - p) =
      -1 / ((1 - δ) * (1 - ε)) + (1 - p) := by ring
  have d11' : 1 / ((1 - δ) * (1 - ε)) + η / ((1 - δ) * (1 - η)) -
      (1 / ((1 - δ) * (1 - ε)) + η / ((1 - δ) * (1 - η))) + (1 - p) = 1 - p := by ring
  rw [d01, d02, d10, d11, d11']
  have hp11' : p₁₁ = (p + (1 - p) * δ) + (1 - (p + (1 - p) * δ)) * ε := by rw [hp11, hp1]
  have hp01' : p₀₁ = (p + (1 - p) * δ) * (1 - ε) := by rw [hp01, hp1]
  have hp00' : p₀₀ = p * (1 - δ) * (1 - η) := by rw [hp00, hp0]
  have hp10' : p₁₀ = p * (1 - δ) + (1 - p * (1 - δ)) * η := by rw [hp10, hp0]
  rw [hp11', hp01', hp00', hp10', hp1, hp0]
  set q := 1 - p
  set a₁ := p + q * δ
  set b₀ := 1 - p * (1 - δ)
  have t00 : q * b₀ *
      (p * (1 - δ) * (1 - η) * (1 / ((1 - δ) * (1 - η)) - 0 + (0 - p)) ^ 2 +
        (1 - p * (1 - δ) * (1 - η)) * (0 - 0 + (0 - p)) ^ 2) =
      q * b₀ * (p - p ^ 2 * (1 - δ) * (1 - η)) / ((1 - δ) * (1 - η)) := by
    field_simp [hδ, hη]; ring
  have t01 : q * (p * (1 - δ)) *
      (a₁ * (1 - ε) * (ε / ((1 - δ) * (1 - ε)) + q) ^ 2 +
        (1 - a₁ * (1 - ε)) * (-1 / (1 - δ) + q) ^ 2) =
      (q * p * a₁ * (ε + q * (1 - δ) * (1 - ε)) ^ 2 +
        q * p * (1 - a₁ * (1 - ε)) * (1 - ε) * (-1 + q * (1 - δ)) ^ 2) /
        ((1 - δ) * (1 - ε)) := by
    field_simp [hδ, hε]
  have t10 : p * (1 - a₁) *
      ((p * (1 - δ) + b₀ * η) * (1 / (1 - δ) - p) ^ 2 +
        (1 - (p * (1 - δ) + b₀ * η)) * (0 - η / ((1 - δ) * (1 - η)) + (0 - p)) ^ 2) =
      (p * q * (p * (1 - δ) + b₀ * η) * (1 - η) * (1 - p * (1 - δ)) ^ 2 +
        p * q * b₀ * (-η - p * (1 - δ) * (1 - η)) ^ 2) / ((1 - δ) * (1 - η)) := by
    have hq1 : 1 - a₁ = q * (1 - δ) := by dsimp only [a₁, q]; ring
    have hq10 : 1 - (p * (1 - δ) + b₀ * η) = b₀ * (1 - η) := by dsimp only [b₀]; ring
    rw [hq1, hq10]
    field_simp [hδ, hη]; ring
  have t11 : p * a₁ *
      ((a₁ + (1 - a₁) * ε) * q ^ 2 +
        (1 - (a₁ + (1 - a₁) * ε)) * (-1 / ((1 - δ) * (1 - ε)) + q) ^ 2) =
      p * a₁ * q * (1 - q * (1 - δ) * (1 - ε)) / ((1 - δ) * (1 - ε)) := by
    have hq11 : 1 - (a₁ + (1 - a₁) * ε) = q * (1 - δ) * (1 - ε) := by dsimp only [a₁, q]; ring
    rw [hq11]
    field_simp [hδ, hε]; ring
  rw [t00, t01, t10, t11]
  unfold complexDispersion
  dsimp only [a₁, b₀, q]
  field_simp [hδ, hε, hη]
  ring

private noncomputable def pairVal (X : ℕ → Ω → ℝ) (g : Bool → Bool → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  g false false * (1 - X k ω) * (1 - X (k + 1) ω) +
  g false true * (1 - X k ω) * X (k + 1) ω +
  g true false * X k ω * (1 - X (k + 1) ω) +
  g true true * X k ω * X (k + 1) ω

private theorem pairVal_measurable (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (g : Bool → Bool → ℝ) (k : ℕ) : Measurable (pairVal X g k) := by
  unfold pairVal
  have m0 := h.measurable k
  have m1 := h.measurable (k + 1)
  fun_prop

private theorem pairVal_bound (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (g : Bool → Bool → ℝ) (k : ℕ) (ω : Ω) :
    |pairVal X g k ω| ≤ |g false false| + |g false true| + |g true false| + |g true true| := by
  rcases h.zero_or_one k ω with h0 | h1 <;> rcases h.zero_or_one (k + 1) ω with h0' | h1' <;>
    simp [pairVal, *] <;> linarith [abs_nonneg (g false false),
      abs_nonneg (g false true), abs_nonneg (g true false), abs_nonneg (g true true)]

private noncomputable def martDiff (X : ℕ → Ω → ℝ) (p : ℝ) (g : Bool → Bool → ℝ) (k : ℕ)
    (ω : Ω) : ℝ :=
  pairVal X g (k + 1) ω - pairVal X g k ω + (X (k + 1) ω - p)

private theorem martDiff_memLp (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (g : Bool → Bool → ℝ) (k : ℕ) : MemLp (martDiff X p g k) 2 μ := by
  have hm : Measurable (martDiff X p g k) :=
    ((h.pairVal_measurable g (k + 1)).sub (h.pairVal_measurable g k)).add
      ((h.measurable (k + 1)).sub measurable_const)
  set B := |g false false| + |g false true| + |g true false| + |g true true|
  refine MemLp.of_bound hm.aestronglyMeasurable (2 * B + 1 + |p|)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, martDiff]
  have b1 := h.pairVal_bound g (k + 1) ω
  have b0 := h.pairVal_bound g k ω
  have bx : |X (k + 1) ω| ≤ 1 := by
    rcases h.zero_or_one (k + 1) ω with hx | hx <;> simp [hx]
  have htri1 := abs_add_le (pairVal X g (k + 1) ω - pairVal X g k ω) (X (k + 1) ω - p)
  have htri2 := abs_sub (pairVal X g (k + 1) ω) (pairVal X g k ω)
  have htri3 := abs_sub (X (k + 1) ω) p
  linarith

private theorem martDiff_integrable (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (g : Bool → Bool → ℝ) (k : ℕ) : Integrable (martDiff X p g k) μ :=
  (h.martDiff_memLp g k).integrable one_le_two

private theorem integrable_ind (_h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    {S : Set Ω} (hS : MeasurableSet S) : Integrable (S.indicator (1 : Ω → ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator hS

/-- Expressing `1_E * F(X k, X (k+1), X (k+2))` as a sum over the 8 binary triples. -/
private theorem integral_triple_decomp (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (k : ℕ) (E : Set Ω) (hE : MeasurableSet E)
    (F : Ω → ℝ) (v : Bool → Bool → Bool → ℝ)
    (hF : ∀ ω, F ω =
      v false false false * (1 - X k ω) * (1 - X (k + 1) ω) * (1 - X (k + 2) ω) +
      v false false true * (1 - X k ω) * (1 - X (k + 1) ω) * X (k + 2) ω +
      v false true false * (1 - X k ω) * X (k + 1) ω * (1 - X (k + 2) ω) +
      v false true true * (1 - X k ω) * X (k + 1) ω * X (k + 2) ω +
      v true false false * X k ω * (1 - X (k + 1) ω) * (1 - X (k + 2) ω) +
      v true false true * X k ω * (1 - X (k + 1) ω) * X (k + 2) ω +
      v true true false * X k ω * X (k + 1) ω * (1 - X (k + 2) ω) +
      v true true true * X k ω * X (k + 1) ω * X (k + 2) ω) :
    ∫ ω, E.indicator F ω ∂μ =
      v false false false *
        μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 0} ∩ {ω | X (k + 2) ω = 0}) +
      v false false true *
        μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 0} ∩ {ω | X (k + 2) ω = 1}) +
      v false true false *
        μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 1} ∩ {ω | X (k + 2) ω = 0}) +
      v false true true *
        μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 1} ∩ {ω | X (k + 2) ω = 1}) +
      v true false false *
        μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 0} ∩ {ω | X (k + 2) ω = 0}) +
      v true false true *
        μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 0} ∩ {ω | X (k + 2) ω = 1}) +
      v true true false *
        μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 1} ∩ {ω | X (k + 2) ω = 0}) +
      v true true true *
        μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 1} ∩ {ω | X (k + 2) ω = 1}) := by
  let S : Bool → Bool → Bool → Set Ω := fun a b c ↦
    E ∩ {ω | X k ω = if a then 1 else 0} ∩ {ω | X (k + 1) ω = if b then 1 else 0} ∩
      {ω | X (k + 2) ω = if c then 1 else 0}
  have hSm : ∀ a b c, MeasurableSet (S a b c) := fun a b c ↦
    ((hE.inter (h.measurableSet_eq k _)).inter (h.measurableSet_eq (k + 1) _)).inter
      (h.measurableSet_eq (k + 2) _)
  have heq : E.indicator F = fun ω ↦
      v false false false * (S false false false).indicator 1 ω +
      v false false true * (S false false true).indicator 1 ω +
      v false true false * (S false true false).indicator 1 ω +
      v false true true * (S false true true).indicator 1 ω +
      v true false false * (S true false false).indicator 1 ω +
      v true false true * (S true false true).indicator 1 ω +
      v true true false * (S true true false).indicator 1 ω +
      v true true true * (S true true true).indicator 1 ω := by
    funext ω
    by_cases hω : ω ∈ E
    · rcases h.zero_or_one k ω with h0 | h1 <;>
        rcases h.zero_or_one (k + 1) ω with h0' | h1' <;>
        rcases h.zero_or_one (k + 2) ω with h0'' | h1'' <;>
        simp [S, Set.indicator, hF ω, *]
    · simp [S, Set.indicator, hω]
  rw [heq]
  have hi : ∀ a b c, Integrable (fun ω ↦ v a b c * (S a b c).indicator (1 : Ω → ℝ) ω) μ :=
    fun a b c ↦ (h.integrable_ind (hSm a b c)).const_mul (v a b c)
  repeat' rw [integral_add]
  any_goals (repeat' apply Integrable.add) <;> apply hi
  simp_rw [integral_const_mul, integral_indicator_one (hSm _ _ _)]
  rfl

/-- Conditional mean zero of the martingale difference `martDiff` on every past event `E`. -/
private theorem integral_indicator_martDiff (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (hp : p ≠ 0) (hq : 1 - p ≠ 0)
    (hδ : 1 - (p₁ - p₀) ≠ 0) (hε : 1 - (p₁₁ - p₀₁) ≠ 0) (hη : 1 - (p₁₀ - p₀₀) ≠ 0)
    (k : ℕ) (E : Set Ω) (hE : MeasurableSet[past X (k + 1)] E) :
    ∫ ω, E.indicator (martDiff X p (poissonG (p₁ - p₀) (p₁₁ - p₀₁) (p₁₀ - p₀₀)) k) ω ∂μ = 0 := by
  set g := poissonG (p₁ - p₀) (p₁₁ - p₀₁) (p₁₀ - p₀₀)
  let v : Bool → Bool → Bool → ℝ := fun a b c ↦
    g b c - g a b + ((if b then (1 : ℝ) else 0) - p)
  have hF : ∀ ω, martDiff X p g k ω =
      v false false false * (1 - X k ω) * (1 - X (k + 1) ω) * (1 - X (k + 2) ω) +
      v false false true * (1 - X k ω) * (1 - X (k + 1) ω) * X (k + 2) ω +
      v false true false * (1 - X k ω) * X (k + 1) ω * (1 - X (k + 2) ω) +
      v false true true * (1 - X k ω) * X (k + 1) ω * X (k + 2) ω +
      v true false false * X k ω * (1 - X (k + 1) ω) * (1 - X (k + 2) ω) +
      v true false true * X k ω * (1 - X (k + 1) ω) * X (k + 2) ω +
      v true true false * X k ω * X (k + 1) ω * (1 - X (k + 2) ω) +
      v true true true * X k ω * X (k + 1) ω * X (k + 2) ω := by
    intro ω
    rcases h.zero_or_one k ω with h0 | h1 <;>
      rcases h.zero_or_one (k + 1) ω with h0' | h1' <;>
      rcases h.zero_or_one (k + 2) ω with h0'' | h1'' <;>
      simp [martDiff, pairVal, v, *]
  rw [h.integral_triple_decomp k E (h.past_le (k + 1) _ hE) _ v hF]
  have ht := h.after_zero_target k E hE
  rw [h.after_one_one k E hE, h.after_one_zero k E hE,
    h.after_zero_one k E hE, h.after_zero_zero k E hE,
    ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]
  obtain ⟨e00, e01, e10, e11⟩ := h.poissonG_eq hp hq hδ hε hη
  dsimp only [v]
  simp only [Bool.false_eq_true, ite_true, ite_false]
  linear_combination
    μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 0}) * e00 +
    μ.real (E ∩ {ω | X k ω = 0} ∩ {ω | X (k + 1) ω = 1}) * e01 +
    μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 0}) * e10 +
    μ.real (E ∩ {ω | X k ω = 1} ∩ {ω | X (k + 1) ω = 1}) * e11

/-- Orthogonality of martingale differences `E[M_j * M_k] = 0` for `j < k`. -/
private theorem integral_martDiff_mul (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (hp : p ≠ 0) (hq : 1 - p ≠ 0)
    (hδ : 1 - (p₁ - p₀) ≠ 0) (hε : 1 - (p₁₁ - p₀₁) ≠ 0) (hη : 1 - (p₁₀ - p₀₀) ≠ 0)
    {j k : ℕ} (hjk : j < k) :
    ∫ ω, martDiff X p (poissonG (p₁ - p₀) (p₁₁ - p₀₁) (p₁₀ - p₀₀)) j ω *
      martDiff X p (poissonG (p₁ - p₀) (p₁₁ - p₀₁) (p₁₀ - p₀₀)) k ω ∂μ = 0 := by
  set g := poissonG (p₁ - p₀) (p₁₁ - p₀₁) (p₁₀ - p₀₀)
  let v : Bool → Bool → Bool → ℝ := fun a b c ↦
    g b c - g a b + ((if b then (1 : ℝ) else 0) - p)
  let S : Bool → Bool → Bool → Set Ω := fun a b c ↦
    {ω | X j ω = if a then 1 else 0} ∩ {ω | X (j + 1) ω = if b then 1 else 0} ∩
      {ω | X (j + 2) ω = if c then 1 else 0}
  have hSpast : ∀ a b c, MeasurableSet[past X (k + 1)] (S a b c) := fun a b c ↦
    ((measurableSet_past X (by omega) (measurableSet_singleton _)).inter
      (measurableSet_past X (by omega) (measurableSet_singleton _))).inter
      (measurableSet_past X (by omega) (measurableSet_singleton _))
  have hSm : ∀ a b c, MeasurableSet (S a b c) := fun a b c ↦ h.past_le (k + 1) _ (hSpast a b c)
  have hfun : (fun ω ↦ martDiff X p g j ω * martDiff X p g k ω) = fun ω ↦
      v false false false * (S false false false).indicator (martDiff X p g k) ω +
      v false false true * (S false false true).indicator (martDiff X p g k) ω +
      v false true false * (S false true false).indicator (martDiff X p g k) ω +
      v false true true * (S false true true).indicator (martDiff X p g k) ω +
      v true false false * (S true false false).indicator (martDiff X p g k) ω +
      v true false true * (S true false true).indicator (martDiff X p g k) ω +
      v true true false * (S true true false).indicator (martDiff X p g k) ω +
      v true true true * (S true true true).indicator (martDiff X p g k) ω := by
    funext ω
    rcases h.zero_or_one j ω with h0 | h1 <;>
      rcases h.zero_or_one (j + 1) ω with h0' | h1' <;>
      rcases h.zero_or_one (j + 2) ω with h0'' | h1'' <;>
      simp [martDiff, pairVal, v, S, Set.indicator, *]
  rw [hfun]
  have hi : ∀ a b c,
      Integrable (fun ω ↦ v a b c * (S a b c).indicator (martDiff X p g k) ω) μ :=
    fun a b c ↦ ((h.martDiff_integrable g k).indicator (hSm a b c)).const_mul (v a b c)
  repeat' rw [integral_add]
  any_goals (repeat' apply Integrable.add) <;> apply hi
  simp_rw [integral_const_mul]
  have hzero : ∀ a b c, ∫ ω, (S a b c).indicator (martDiff X p g k) ω ∂μ = 0 :=
    fun a b c ↦ h.integral_indicator_martDiff hp hq hδ hε hη k (S a b c) (hSpast a b c)
  simp [hzero]

/-- Constant variance of each martingale difference `E[M_k²] = p * (1 - p) * complexDispersion`. -/
private theorem integral_martDiff_sq (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (hp : p ≠ 0) (hq : 1 - p ≠ 0)
    (hδ : 1 - (p₁ - p₀) ≠ 0) (hε : 1 - (p₁₁ - p₀₁) ≠ 0) (hη : 1 - (p₁₀ - p₀₀) ≠ 0)
    (k : ℕ) :
    ∫ ω, martDiff X p (poissonG (p₁ - p₀) (p₁₁ - p₀₁) (p₁₀ - p₀₀)) k ω ^ 2 ∂μ =
      p * (1 - p) * complexDispersion p (p₁ - p₀) (p₁₁ - p₀₁) (p₁₀ - p₀₀) := by
  set g := poissonG (p₁ - p₀) (p₁₁ - p₀₁) (p₁₀ - p₀₀)
  let v : Bool → Bool → Bool → ℝ := fun a b c ↦
    (g b c - g a b + ((if b then (1 : ℝ) else 0) - p)) ^ 2
  have hF : ∀ ω, martDiff X p g k ω ^ 2 =
      v false false false * (1 - X k ω) * (1 - X (k + 1) ω) * (1 - X (k + 2) ω) +
      v false false true * (1 - X k ω) * (1 - X (k + 1) ω) * X (k + 2) ω +
      v false true false * (1 - X k ω) * X (k + 1) ω * (1 - X (k + 2) ω) +
      v false true true * (1 - X k ω) * X (k + 1) ω * X (k + 2) ω +
      v true false false * X k ω * (1 - X (k + 1) ω) * (1 - X (k + 2) ω) +
      v true false true * X k ω * (1 - X (k + 1) ω) * X (k + 2) ω +
      v true true false * X k ω * X (k + 1) ω * (1 - X (k + 2) ω) +
      v true true true * X k ω * X (k + 1) ω * X (k + 2) ω := by
    intro ω
    rcases h.zero_or_one k ω with h0 | h1 <;>
      rcases h.zero_or_one (k + 1) ω with h0' | h1' <;>
      rcases h.zero_or_one (k + 2) ω with h0'' | h1'' <;>
      simp [martDiff, pairVal, v, *]
  have h1 : (fun ω ↦ martDiff X p g k ω ^ 2) =
      Set.univ.indicator (fun ω ↦ martDiff X p g k ω ^ 2) := by
    funext ω; simp
  rw [h1, h.integral_triple_decomp k Set.univ MeasurableSet.univ _ v hF]
  have ht := h.after_zero_target k Set.univ MeasurableSet.univ
  rw [h.after_one_one k Set.univ MeasurableSet.univ,
    h.after_one_zero k Set.univ MeasurableSet.univ,
    h.after_zero_one k Set.univ MeasurableSet.univ,
    h.after_zero_zero k Set.univ MeasurableSet.univ,
    ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]
  simp only [Set.univ_inter]
  rw [h.pair_one_one k, h.pair_one_zero k, h.pair_zero_one k, h.pair_zero_zero k]
  have hmv := h.poissonG_martingale_var hp hq hδ hε hη
  dsimp only [v]
  simp only [Bool.false_eq_true, ite_true, ite_false]
  linarith

/-- Exact second moment of the sum of `n` martingale differences. -/
private theorem integral_sum_martDiff_sq (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (hp : p ≠ 0) (hq : 1 - p ≠ 0)
    (hδ : 1 - (p₁ - p₀) ≠ 0) (hε : 1 - (p₁₁ - p₀₁) ≠ 0) (hη : 1 - (p₁₀ - p₀₀) ≠ 0)
    (n : ℕ) :
    ∫ ω, (∑ k ∈ range n, martDiff X p (poissonG (p₁ - p₀) (p₁₁ - p₀₁) (p₁₀ - p₀₀)) k ω) ^ 2 ∂μ =
      (n : ℝ) * (p * (1 - p) * complexDispersion p (p₁ - p₀) (p₁₁ - p₀₁) (p₁₀ - p₀₀)) := by
  set g := poissonG (p₁ - p₀) (p₁₁ - p₀₁) (p₁₀ - p₀₀)
  set M := martDiff X p g
  have hM_memLp : ∀ k, MemLp (M k) 2 μ := fun k ↦ h.martDiff_memLp g k
  have hexp : ∀ ω, (∑ k ∈ range n, M k ω) ^ 2 =
      ∑ k ∈ range n, (M k ω ^ 2 + 2 * ∑ l ∈ range k, M l ω * M k ω) := by
    intro ω
    rw [sq_sum_eq (fun i ↦ M i ω) n]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, sum_mul]
  simp_rw [hexp]
  have hsq : ∀ k, Integrable (fun ω ↦ M k ω ^ 2) μ := fun k ↦ (hM_memLp k).integrable_sq
  have hprod : ∀ l k, Integrable (fun ω ↦ M l ω * M k ω) μ := fun l k ↦
    (hM_memLp l).integrable_mul (hM_memLp k)
  rw [integral_finsetSum (range n)
    (f := fun k ω ↦ M k ω ^ 2 + 2 * ∑ l ∈ range k, M l ω * M k ω)
    (fun k _ ↦ (hsq k).add ((integrable_finsetSum _ fun l _ ↦ hprod l k).const_mul 2))]
  have hterm : ∀ k ∈ range n,
      ∫ ω, (M k ω ^ 2 + 2 * ∑ l ∈ range k, M l ω * M k ω) ∂μ =
      p * (1 - p) * complexDispersion p (p₁ - p₀) (p₁₁ - p₀₁) (p₁₀ - p₀₀) := by
    intro k _
    rw [integral_add (hsq k) ((integrable_finsetSum _ fun l _ ↦ hprod l k).const_mul 2),
      integral_const_mul, integral_finsetSum _ fun l _ ↦ hprod l k,
      h.integral_martDiff_sq hp hq hδ hε hη k]
    have hz : ∑ l ∈ range k, ∫ ω, M l ω * M k ω ∂μ = 0 :=
      sum_eq_zero fun l hl ↦ h.integral_martDiff_mul hp hq hδ hε hη (mem_range.1 hl)
    rw [hz]; ring
  rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]

/-- **pp. 159–160 (Markov 1911 / 1913).** Asymptotic theoretical dispersion coefficient of a
stationary complex (second-order) binary Markov chain: provided `0 < p < 1` and
`1 - δ ≠ 0`, `1 - ε ≠ 0`, `1 - η ≠ 0` (where `δ = p₁ - p₀`, `ε = p₁₁ - p₀₁`, `η = p₁₀ - p₀₀`),
`E (Sₙ - n p)² / (n p q) → complexDispersion p δ ε η` as `n → ∞`. -/
theorem dispersion_tendsto (h : IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hδ : 1 - (p₁ - p₀) ≠ 0) (hε : 1 - (p₁₁ - p₀₁) ≠ 0) (hη : 1 - (p₁₀ - p₀₀) ≠ 0) :
    Tendsto (fun n : ℕ ↦ (∫ ω, (∑ k ∈ range n, (X k ω - p)) ^ 2 ∂μ) / ((n : ℝ) * (p * (1 - p))))
      atTop (𝓝 (complexDispersion p (p₁ - p₀) (p₁₁ - p₀₁) (p₁₀ - p₀₀))) := by
  have hp : p ≠ 0 := hp0.ne'
  have hq : 1 - p ≠ 0 := by linarith
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  set g := poissonG (p₁ - p₀) (p₁₁ - p₀₁) (p₁₀ - p₀₀)
  set M := martDiff X p g
  set D := complexDispersion p (p₁ - p₀) (p₁₁ - p₀₁) (p₁₀ - p₀₀)
  set B := |g false false| + |g false true| + |g true false| + |g true true|
  set C := 2 * B + 2
  have hC : 0 ≤ C := by
    have : 0 ≤ B := by positivity
    linarith
  have hM_memLp : ∀ k, MemLp (M k) 2 μ := fun k ↦ h.martDiff_memLp g k
  -- Telescoping: ∑_{k<n} (X k - p) = ∑_{k<n} M k + R n with |R n| ≤ C.
  let A : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ range n, M k ω
  let R : ℕ → Ω → ℝ := fun n ω ↦ (X 0 ω - X n ω) - (pairVal X g n ω - pairVal X g 0 ω)
  have hdecomp : ∀ n ω, ∑ k ∈ range n, (X k ω - p) = A n ω + R n ω := by
    intro n ω
    have htele : ∑ k ∈ range n, (pairVal X g (k + 1) ω - pairVal X g k ω) =
        pairVal X g n ω - pairVal X g 0 ω := sum_range_sub (fun k ↦ pairVal X g k ω) n
    have hshift : ∑ k ∈ range n, (X (k + 1) ω - p) - ∑ k ∈ range n, (X k ω - p) =
        X n ω - X 0 ω := by
      rw [← sum_sub_distrib]
      have : ∀ k, (X (k + 1) ω - p) - (X k ω - p) = X (k + 1) ω - X k ω := fun k ↦ by ring
      simp_rw [this]
      exact sum_range_sub (fun k ↦ X k ω) n
    have hA : A n ω =
        (pairVal X g n ω - pairVal X g 0 ω) + ∑ k ∈ range n, (X (k + 1) ω - p) := by
      simp only [A, M, martDiff, sum_add_distrib, htele]
    dsimp only [R]
    linarith
  have hR_bound : ∀ n ω, |R n ω| ≤ C := by
    intro n ω
    have b0 := h.pairVal_bound g 0 ω
    have bn := h.pairVal_bound g n ω
    have hx0 : |X 0 ω| ≤ 1 := by rcases h.zero_or_one 0 ω with h0 | h1 <;> simp [*]
    have hxn : |X n ω| ≤ 1 := by rcases h.zero_or_one n ω with h0 | h1 <;> simp [*]
    have t1 := abs_sub (X 0 ω - X n ω) (pairVal X g n ω - pairVal X g 0 ω)
    have t2 := abs_sub (X 0 ω) (X n ω)
    have t3 := abs_sub (pairVal X g n ω) (pairVal X g 0 ω)
    dsimp only [R, C]; linarith
  have hA_memLp : ∀ n, MemLp (A n) 2 μ := fun n ↦ by
    have : A n = ∑ k ∈ range n, M k := by funext ω; simp [A, Finset.sum_apply]
    rw [this]; exact memLp_finsetSum' _ fun k _ ↦ hM_memLp k
  have hR_memLp : ∀ n, MemLp (R n) 2 μ := fun n ↦ by
    have hm : Measurable (R n) :=
      ((h.measurable 0).sub (h.measurable n)).sub
        ((h.pairVal_measurable g n).sub (h.pairVal_measurable g 0))
    exact MemLp.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hR_bound n ω)
  have hA_sq : ∀ n, ∫ ω, A n ω ^ 2 ∂μ = (n : ℝ) * (p * (1 - p) * D) :=
    fun n ↦ h.integral_sum_martDiff_sq hp hq hδ hε hη n
  have hD_nonneg : 0 ≤ D := by
    have h1 := hA_sq 1
    have hnn : 0 ≤ ∫ ω, A 1 ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    rw [h1, Nat.cast_one, one_mul] at hnn
    exact nonneg_of_mul_nonneg_right hnn hpq
  -- Use Young's inequality: for any t > 0, |2 a b| ≤ t a² + t⁻¹ b².
  rw [Metric.tendsto_atTop]
  intro tol htol
  set t := tol / (2 * (D + 1)) with ht_def
  have ht_pos : 0 < t := div_pos htol (by linarith)
  have htD : t * D < tol / 2 := by
    rw [ht_def, div_mul_eq_mul_div,
      div_lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (D + 1)) two_pos]
    nlinarith
  have hrem_tend : Tendsto (fun n : ℕ ↦ ((t⁻¹ + 1) * C ^ 2 / (p * (1 - p))) / (n : ℝ))
      atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hrem_tend) (tol / 2) (half_pos htol)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hR_sq : ∫ ω, R n ω ^ 2 ∂μ ≤ C ^ 2 := by
    calc ∫ ω, R n ω ^ 2 ∂μ ≤ ∫ _, C ^ 2 ∂μ := by
          refine integral_mono (hR_memLp n).integrable_sq (integrable_const _) fun ω ↦ ?_
          rw [← sq_abs (R n ω)]
          exact sq_le_sq' (by linarith [hR_bound n ω, abs_nonneg (R n ω)]) (hR_bound n ω)
      _ = C ^ 2 := by simp
  have hdiff_le : |∫ ω, (A n ω + R n ω) ^ 2 ∂μ - ∫ ω, A n ω ^ 2 ∂μ| ≤
      t * ∫ ω, A n ω ^ 2 ∂μ + (t⁻¹ + 1) * ∫ ω, R n ω ^ 2 ∂μ := by
    have hi1 : Integrable (fun ω ↦ (A n ω + R n ω) ^ 2) μ :=
      ((hA_memLp n).add (hR_memLp n)).integrable_sq
    have hi2 : Integrable (fun ω ↦ A n ω ^ 2) μ := (hA_memLp n).integrable_sq
    have hsub : ∫ ω, (A n ω + R n ω) ^ 2 ∂μ - ∫ ω, A n ω ^ 2 ∂μ =
        ∫ ω, (2 * A n ω * R n ω + R n ω ^ 2) ∂μ := by
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
    rw [hsub]
    have hint_rhs : Integrable (fun ω ↦ t * A n ω ^ 2 + (t⁻¹ + 1) * R n ω ^ 2) μ :=
      (hi2.const_mul t).add ((hR_memLp n).integrable_sq.const_mul (t⁻¹ + 1))
    have hmul_int : Integrable (fun ω ↦ 2 * A n ω * R n ω) μ := by
      have h1 := ((hA_memLp n).integrable_mul (hR_memLp n)).const_mul 2
      exact h1.congr (Eventually.of_forall fun ω ↦ (mul_assoc 2 (A n ω) (R n ω)).symm)
    have hint_lhs : Integrable (fun ω ↦ 2 * A n ω * R n ω + R n ω ^ 2) μ :=
      hmul_int.add (hR_memLp n).integrable_sq
    calc |∫ ω, (2 * A n ω * R n ω + R n ω ^ 2) ∂μ|
        ≤ ∫ ω, |2 * A n ω * R n ω + R n ω ^ 2| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (t * A n ω ^ 2 + (t⁻¹ + 1) * R n ω ^ 2) ∂μ := by
          refine integral_mono hint_lhs.abs hint_rhs fun ω ↦ ?_
          have hy1 : 2 * A n ω * R n ω ≤ t * A n ω ^ 2 + t⁻¹ * R n ω ^ 2 := by
            have hmul : 0 ≤ t⁻¹ * (t * A n ω - R n ω) ^ 2 :=
              mul_nonneg (inv_nonneg.mpr ht_pos.le) (sq_nonneg _)
            have heq : t⁻¹ * (t * A n ω - R n ω) ^ 2 =
                t * A n ω ^ 2 - 2 * A n ω * R n ω + t⁻¹ * R n ω ^ 2 := by
              field_simp [ht_pos.ne']; ring
            linarith
          have hy2 : -(2 * A n ω * R n ω) ≤ t * A n ω ^ 2 + t⁻¹ * R n ω ^ 2 := by
            have hmul : 0 ≤ t⁻¹ * (t * A n ω + R n ω) ^ 2 :=
              mul_nonneg (inv_nonneg.mpr ht_pos.le) (sq_nonneg _)
            have heq : t⁻¹ * (t * A n ω + R n ω) ^ 2 =
                t * A n ω ^ 2 + 2 * A n ω * R n ω + t⁻¹ * R n ω ^ 2 := by
              field_simp [ht_pos.ne']; ring
            linarith
          have hsqR : 0 ≤ R n ω ^ 2 := sq_nonneg _
          rw [abs_le]
          constructor <;> linarith
      _ = t * ∫ ω, A n ω ^ 2 ∂μ + (t⁻¹ + 1) * ∫ ω, R n ω ^ 2 ∂μ := by
          rw [integral_add (hi2.const_mul t) ((hR_memLp n).integrable_sq.const_mul (t⁻¹ + 1)),
            integral_const_mul, integral_const_mul]
  have hdist : dist ((∫ ω, (∑ k ∈ range n, (X k ω - p)) ^ 2 ∂μ) / ((n : ℝ) * (p * (1 - p)))) D ≤
      t * D + ((t⁻¹ + 1) * C ^ 2 / (p * (1 - p))) / (n : ℝ) := by
    rw [Real.dist_eq]
    have hD_eq : D = (∫ ω, A n ω ^ 2 ∂μ) / ((n : ℝ) * (p * (1 - p))) := by
      rw [hA_sq n]; field_simp [hn_pos.ne', hpq.ne']
    have hfun_eq : (fun ω ↦ (∑ k ∈ range n, (X k ω - p)) ^ 2) = fun ω ↦ (A n ω + R n ω) ^ 2 := by
      funext ω; rw [hdecomp n ω]
    have hnum : |∫ ω, (A n ω + R n ω) ^ 2 ∂μ - ∫ ω, A n ω ^ 2 ∂μ| ≤
        t * ((n : ℝ) * (p * (1 - p) * D)) + (t⁻¹ + 1) * C ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hR_sq (by positivity : 0 ≤ t⁻¹ + 1)
      rw [hA_sq n] at hdiff_le ⊢
      linarith
    conv_lhs => rw [hfun_eq, hD_eq]
    rw [← sub_div, abs_div, abs_of_pos (mul_pos hn_pos hpq)]
    calc |∫ ω, (A n ω + R n ω) ^ 2 ∂μ - ∫ ω, A n ω ^ 2 ∂μ| / ((n : ℝ) * (p * (1 - p)))
        ≤ (t * ((n : ℝ) * (p * (1 - p) * D)) + (t⁻¹ + 1) * C ^ 2) /
            ((n : ℝ) * (p * (1 - p))) :=
          div_le_div_of_nonneg_right hnum (mul_pos hn_pos hpq).le
      _ = t * D + ((t⁻¹ + 1) * C ^ 2 / (p * (1 - p))) / (n : ℝ) := by
          field_simp [hn_pos.ne', hpq.ne']
  have hrem_small : ((t⁻¹ + 1) * C ^ 2 / (p * (1 - p))) / (n : ℝ) < tol / 2 := by
    have := hN n hnN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  linarith

end IsComplexChain
end ComplexChain

/-! ## §3. Least squares without independence and grouping tests (pp. 157, 160–162) -/

section LeastSquares

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **p. 161, first identity.** Linearity of expectation preserves the unbiasedness of a weighted
average `∑ wᵢ Xᵢ / ∑ wᵢ` without any independence assumption among `X₀, …, X_{n-1}`. -/
theorem weighted_mean_expectation {n : ℕ} (w : ℕ → ℝ) (X : ℕ → Ω → ℝ) (a : ℝ)
    (hX : ∀ i ∈ range n, Integrable (X i) μ)
    (hmean : ∀ i ∈ range n, ∫ ω, X i ω ∂μ = a)
    (hw : ∑ i ∈ range n, w i ≠ 0) :
    ∫ ω, (∑ i ∈ range n, w i * X i ω) / (∑ i ∈ range n, w i) ∂μ = a := by
  rw [integral_div, integral_finsetSum (range n) fun i hi ↦ (hX i hi).const_mul (w i)]
  have hterm : ∀ i ∈ range n, ∫ ω, w i * X i ω ∂μ = w i * a := fun i hi ↦ by
    rw [integral_const_mul, hmean i hi]
  rw [sum_congr rfl hterm, ← sum_mul, mul_div_cancel_left₀ a hw]

/-- **p. 161, second identity.** If `wᵢ E[(Xᵢ - a)²] = k` for each `i < n`, then the weighted
mean squared deviation `(1/n) ∑ wᵢ (Xᵢ - a)²` has expectation `k`, without any independence
assumption among `X₀, …, X_{n-1}`. -/
theorem weighted_sq_dev_expectation {n : ℕ} (hn : n ≠ 0) (w : ℕ → ℝ) (X : ℕ → Ω → ℝ) (a k : ℝ)
    (hX : ∀ i ∈ range n, MemLp (X i) 2 μ)
    (hvar : ∀ i ∈ range n, w i * ∫ ω, (X i ω - a) ^ 2 ∂μ = k) :
    ∫ ω, (∑ i ∈ range n, w i * (X i ω - a) ^ 2) / (n : ℝ) ∂μ = k := by
  have hsq : ∀ i ∈ range n, Integrable (fun ω ↦ w i * (X i ω - a) ^ 2) μ := fun i hi ↦
    ((hX i hi).sub (memLp_const a)).integrable_sq.const_mul (w i)
  rw [integral_div, integral_finsetSum (range n) hsq]
  have hterm : ∀ i ∈ range n, ∫ ω, w i * (X i ω - a) ^ 2 ∂μ = k := fun i hi ↦ by
    rw [integral_const_mul, hvar i hi]
  rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel_left₀ k (Nat.cast_ne_zero.mpr hn)]

/-- **pp. 157, 162.** Mathematical principle behind Markov's grouping tests by 2, 4, and 5:
if `Y₀, …, Y_{m*r - 1}` are pairwise uncorrelated with common expectation `a` and common
variance `σ²`, then grouping them into `m` consecutive sums of `r` variables leaves the expected
sum of squared deviations from `r * a` invariant and equal to `m * r * σ²`. -/
theorem grouped_sum_sq_dev_expectation (m r : ℕ) (Y : ℕ → Ω → ℝ) (a σsq : ℝ)
    (hY : ∀ i < m * r, MemLp (Y i) 2 μ)
    (hvar : ∀ i < m * r, ∫ ω, (Y i ω - a) ^ 2 ∂μ = σsq)
    (hcov : ∀ i j, i < j → j < m * r → ∫ ω, (Y i ω - a) * (Y j ω - a) ∂μ = 0) :
    ∫ ω, ∑ j ∈ range m, (∑ t ∈ range r, (Y (j * r + t) ω - a)) ^ 2 ∂μ =
      (m : ℝ) * (r : ℝ) * σsq := by
  have hblock : ∀ j ∈ range m,
      Integrable (fun ω ↦ (∑ t ∈ range r, (Y (j * r + t) ω - a)) ^ 2) μ := by
    intro j hj
    have hj' : j < m := mem_range.1 hj
    have hmem : MemLp (fun ω ↦ ∑ t ∈ range r, (Y (j * r + t) ω - a)) 2 μ := by
      have : (fun ω ↦ ∑ t ∈ range r, (Y (j * r + t) ω - a)) =
          ∑ t ∈ range r, (fun ω ↦ Y (j * r + t) ω - a) := by
        funext ω; simp [Finset.sum_apply]
      rw [this]
      refine memLp_finsetSum' _ fun t ht ↦ ?_
      have hlt : j * r + t < m * r := by
        have ht' : t < r := mem_range.1 ht
        nlinarith
      exact (hY _ hlt).sub (memLp_const a)
    exact hmem.integrable_sq
  rw [integral_finsetSum (range m) hblock]
  have hval : ∀ j ∈ range m,
      ∫ ω, (∑ t ∈ range r, (Y (j * r + t) ω - a)) ^ 2 ∂μ = (r : ℝ) * σsq := by
    intro j hj
    have hj' : j < m := mem_range.1 hj
    let Z : ℕ → Ω → ℝ := fun t ω ↦ Y (j * r + t) ω - a
    have hZ : ∀ t ∈ range r, MemLp (Z t) 2 μ := fun t ht ↦ by
      have ht' : t < r := mem_range.1 ht
      exact (hY _ (by nlinarith)).sub (memLp_const a)
    have hexp : ∀ ω, (∑ t ∈ range r, Z t ω) ^ 2 =
        ∑ t ∈ range r, (Z t ω ^ 2 + 2 * ∑ s ∈ range t, Z s ω * Z t ω) := by
      intro ω
      rw [sq_sum_eq (fun t ↦ Z t ω) r]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [mul_assoc, sum_mul]
    simp_rw [show ∀ ω, (∑ t ∈ range r, (Y (j * r + t) ω - a)) ^ 2 = (∑ t ∈ range r, Z t ω) ^ 2
      from fun _ ↦ rfl, hexp]
    have hsq : ∀ t ∈ range r, Integrable (fun ω ↦ Z t ω ^ 2) μ :=
      fun t ht ↦ (hZ t ht).integrable_sq
    have hprod : ∀ s t, s ∈ range r → t ∈ range r → Integrable (fun ω ↦ Z s ω * Z t ω) μ :=
      fun s t hs ht ↦ (hZ s hs).integrable_mul (hZ t ht)
    rw [integral_finsetSum (range r)
      (f := fun t ω ↦ Z t ω ^ 2 + 2 * ∑ s ∈ range t, Z s ω * Z t ω)
      (fun t ht ↦ (hsq t ht).add
        ((integrable_finsetSum _ fun s hs ↦
          hprod s t (mem_range.2 (lt_trans (mem_range.1 hs) (mem_range.1 ht))) ht).const_mul 2))]
    have hinner : ∀ t ∈ range r,
        ∫ ω, (Z t ω ^ 2 + 2 * ∑ s ∈ range t, Z s ω * Z t ω) ∂μ = σsq := by
      intro t ht
      have ht' : t < r := mem_range.1 ht
      rw [integral_add (hsq t ht)
          ((integrable_finsetSum _ fun s hs ↦
            hprod s t (mem_range.2 (lt_trans (mem_range.1 hs) ht')) ht).const_mul 2),
        integral_const_mul,
        integral_finsetSum _ fun s hs ↦
          hprod s t (mem_range.2 (lt_trans (mem_range.1 hs) ht')) ht,
        hvar _ (by nlinarith)]
      have hzero : ∑ s ∈ range t, ∫ ω, Z s ω * Z t ω ∂μ = 0 :=
        sum_eq_zero fun s hs ↦ hcov _ _ (by have := mem_range.1 hs; omega) (by nlinarith)
      rw [hzero]; ring
    rw [sum_congr rfl hinner, sum_const, card_range, nsmul_eq_mul]
  rw [sum_congr rfl hval, sum_const, card_range, nsmul_eq_mul, mul_assoc]

end LeastSquares

/-! ## §4. Verification of Markov's *Eugene Onegin* tables and counts (pp. 155–162) -/

section EugeneOneginData

/-- The 40 small $5 \times 5$ tables on p. 155 (ordered row by row across the 8 rows of 5 tables).
In table `t`, entry `(r, c)` (for `r, c ∈ {0, 1, 2, 3, 4}`) is the number of vowels in columns
`(r+1, r+6)` of the `(c+1)`-th hundred within the `(t+1)`-th block of 500 letters. -/
def oneginTables : List (List (List ℕ)) := [
  -- Row 1 (tables 1–5)
  [[6,8,11,11,13],[12,11,7,7,5],[6,6,6,7,13],[8,10,11,9,4],[10,11,5,10,8]],
  [[16,11,9,8,7],[4,8,9,11,10],[9,9,9,7,10],[12,9,6,10,7],[3,8,10,8,9]],
  [[14,12,7,3,6],[5,5,11,9,11],[8,10,6,10,7],[11,11,8,3,10],[4,4,11,14,8]],
  [[5,11,10,6,10],[12,8,8,11,7],[7,7,12,10,9],[8,12,7,9,9],[12,8,10,9,8]],
  [[10,6,6,6,7],[9,12,15,6,9],[9,3,6,10,9],[9,11,8,5,6],[9,10,10,10,9]],
  -- Row 2 (tables 6–10)
  [[8,7,8,7,10],[10,9,9,8,8],[8,9,8,8,8],[10,6,13,6,12],[8,12,5,13,6]],
  [[11,11,8,7,7],[9,6,10,11,11],[12,9,9,5,6],[10,8,6,11,11],[7,6,8,9,8]],
  [[11,10,10,12,6],[4,4,9,7,9],[11,13,6,9,10],[6,7,11,8,6],[8,6,10,7,12]],
  [[12,9,8,10,10],[3,10,12,9,10],[11,11,6,11,10],[10,8,11,6,7],[6,8,7,9,6]],
  [[8,9,9,5,8],[7,9,9,11,7],[10,6,6,9,9],[7,8,15,6,9],[11,7,6,11,10]],
  -- Row 3 (tables 11–15)
  [[7,7,7,7,9],[9,13,6,8,4],[9,7,11,12,14],[7,11,8,9,7],[8,10,10,11,9]],
  [[12,7,7,6,8],[6,8,7,10,8],[9,10,10,8,7],[9,5,6,7,7],[7,11,9,13,7]],
  [[7,4,11,5,7],[11,14,9,11,9],[7,6,9,8,9],[10,9,8,10,5],[11,10,8,9,11]],
  [[5,5,7,5,9],[12,6,10,10,8],[8,14,11,11,10],[4,3,9,5,9],[13,14,9,11,7]],
  [[8,6,5,14,11],[8,12,10,7,4],[8,10,9,8,14],[9,5,9,9,6],[8,13,11,5,10]],
  -- Row 4 (tables 16–20)
  [[10,9,13,6,12],[8,8,8,9,5],[10,10,8,9,10],[7,9,10,7,10],[9,8,3,11,7]],
  [[4,11,10,12,5],[14,9,8,7,14],[4,8,9,8,4],[8,14,11,12,6],[11,6,7,4,14]],
  [[5,11,10,6,5],[8,9,8,10,10],[8,8,6,9,9],[10,6,9,7,6],[11,9,8,10,12]],
  [[4,4,10,11,5],[6,12,9,8,10],[13,4,10,8,6],[7,10,7,12,11],[9,13,8,1,8]],
  [[13,11,13,10,10],[7,10,9,6,2],[8,8,7,8,12],[9,11,9,10,6],[6,3,7,9,9]],
  -- Row 5 (tables 21–25)
  [[11,6,8,9,5],[6,10,6,8,13],[10,5,11,11,6],[9,12,6,8,10],[7,11,9,10,10]],
  [[10,10,4,7,9],[11,10,13,13,9],[10,7,5,9,6],[10,5,8,10,10],[6,13,10,5,6]],
  [[10,8,7,8,8],[6,9,9,8,7],[15,9,11,13,9],[5,10,5,4,7],[8,9,10,12,9]],
  [[10,3,11,13,5],[7,11,9,7,10],[10,10,4,7,7],[7,7,14,13,7],[11,9,9,6,15]],
  [[8,8,13,5,8],[9,10,7,14,9],[9,11,6,8,7],[7,9,12,6,9],[10,9,9,12,9]],
  -- Row 6 (tables 26–30)
  [[12,7,12,5,12],[10,8,5,13,4],[10,13,8,7,9],[9,4,12,6,9],[4,12,9,9,8]],
  [[10,14,7,6,6],[4,6,8,10,14],[13,6,12,8,5],[7,13,5,8,10],[8,5,15,10,9]],
  [[9,6,7,10,5],[11,10,7,8,9],[10,10,9,9,10],[8,6,12,10,10],[9,11,8,5,11]],
  [[12,13,5,9,11],[7,7,10,5,8],[7,7,9,14,7],[12,13,7,8,10],[4,4,12,11,9]],
  [[5,11,8,12,10],[12,8,9,8,6],[8,11,9,8,7],[8,5,7,11,8],[11,11,10,6,8]],
  -- Row 7 (tables 31–35)
  [[9,11,10,6,13],[9,8,6,8,6],[7,7,12,10,9],[12,12,6,8,8],[5,7,9,11,4]],
  [[5,9,7,10,6],[10,9,11,7,7],[11,11,11,10,8],[7,7,5,10,10],[13,8,9,8,10]],
  [[8,6,8,7,14],[8,14,13,8,4],[12,4,6,9,11],[6,8,9,10,8],[6,8,11,8,6]],
  [[7,9,8,6,7],[9,8,6,10,11],[10,9,10,8,10],[8,7,4,9,4],[11,8,10,8,9]],
  [[9,11,11,8,8],[10,8,5,9,10],[6,8,16,12,11],[12,11,5,7,8],[6,5,9,10,8]],
  -- Row 8 (tables 36–40)
  [[5,7,4,3,7],[14,10,13,9,5],[7,8,6,8,9],[7,10,9,5,9],[9,10,11,16,7]],
  [[4,7,9,11,10],[10,7,9,4,9],[8,13,9,12,10],[7,5,7,7,12],[13,10,10,9,5]],
  [[10,8,7,8,7],[10,8,11,10,7],[6,11,11,10,10],[12,8,7,6,5],[5,9,11,12,11]],
  [[12,10,11,4,5],[5,9,10,11,11],[10,8,10,7,13],[11,8,8,11,5],[4,8,8,9,11]],
  [[12,13,6,6,10],[6,3,10,10,4],[11,11,9,7,14],[5,8,8,9,9],[11,6,11,12,7]]
]

/-- The 200 sequential hundred-letter vowel counts (column sums of the 40 tables on p. 155). -/
def seqCounts : List ℕ :=
  oneginTables.flatMap fun t ↦
    (List.range 5).map fun c ↦ (t.map fun row ↦ row.getD c 0).sum

/-- The 200 column-paired hundred-letter vowel counts (row sums of the 40 tables on p. 155). -/
def altCounts : List ℕ :=
  oneginTables.flatMap fun t ↦ t.map List.sum

/-- Sum consecutive pairs in a list (structurally recursive for kernel reduction). -/
def groupSum2 : List ℕ → List ℕ
  | a :: b :: rest => (a + b) :: groupSum2 rest
  | _ => []

/-- Sum consecutive quadruples in a list (structurally recursive for kernel reduction). -/
def groupSum4 : List ℕ → List ℕ
  | a :: b :: c :: d :: rest => (a + b + c + d) :: groupSum4 rest
  | _ => []

/-- Sum consecutive quintuples in a list (structurally recursive for kernel reduction). -/
def groupSum5 : List ℕ → List ℕ
  | a :: b :: c :: d :: e :: rest => (a + b + c + d + e) :: groupSum5 rest
  | _ => []

/-- Scaled sum of squared deviations from `m / 10`:
`100 * ∑ (x - m / 10)² = ∑ (10 * x - m)²`, computed exactly in `ℤ`. -/
def scaledSS10 (xs : List ℕ) (m : ℤ) : ℤ :=
  xs.foldl (fun acc x ↦ acc + (10 * (x : ℤ) - m) ^ 2) 0

/-- Frequency histogram of `xs` over the range `[lo, lo + len)`. -/
def freqTable (xs : List ℕ) (lo len : ℕ) : List ℕ :=
  (List.range len).map fun i ↦ xs.count (lo + i)

set_option maxRecDepth 20000 in
/-- **pp. 155–156.** Exact verification of the sequential grouping:
* 200 hundreds summing to 8638 vowels (mean 43.19, `p = 8638/20000 = 0.4319`),
* exact match with Markov's frequency table on p. 156 (values 37 through 49),
* 103 counts in `[42, 44]` (p. 157: `31 + 43 + 29 = 103`),
* exact sum of squared deviations from `43.2` equals `1022.8` (`scaledSS10 = 102280`). -/
theorem onegin_seq_verification :
    seqCounts.length = 200 ∧
    seqCounts.sum = 8638 ∧
    freqTable seqCounts 37 13 = [3, 1, 6, 18, 12, 31, 43, 29, 25, 17, 12, 2, 1] ∧
    seqCounts.count 42 + seqCounts.count 43 + seqCounts.count 44 = 103 ∧
    scaledSS10 seqCounts 432 = 102280 := by
  decide

set_option maxRecDepth 20000 in
/-- **p. 157.** Exact verification of the grouped sums of squared deviations for the sequential
hundreds: grouping by 2 (around 86.4), by 4 (around 172.8), and by 5 (around 216.0) yields
`827.6`, `975.2`, and `1004.0` exactly, matching Markov's p. 157 values. -/
theorem onegin_seq_grouped_ss :
    scaledSS10 (groupSum2 seqCounts) 864 = 82760 ∧
    scaledSS10 (groupSum4 seqCounts) 1728 = 97520 ∧
    scaledSS10 (groupSum5 seqCounts) 2160 = 100400 := by
  decide

set_option maxRecDepth 20000 in
/-- **pp. 155, 160.** Exact verification of the column-paired grouping:
* 200 hundreds summing to the same 8638 vowels,
* exact match with Markov's frequency table on p. 160 (values 26 through 57),
* exact sum of squared deviations from `43.2` equals `5788.8` (`scaledSS10 = 578880`). -/
theorem onegin_alt_verification :
    altCounts.length = 200 ∧
    altCounts.sum = 8638 ∧
    freqTable altCounts 26 32 =
      [1, 0, 0, 0, 1, 2, 1, 3, 5, 1, 2, 9, 13, 12, 13, 11,
       17, 16, 15, 10, 10, 16, 10, 10, 5, 5, 3, 3, 3, 0, 1, 2] ∧
    scaledSS10 altCounts 432 = 578880 := by
  decide

set_option maxRecDepth 20000 in
/-- **p. 162.** Exact verification of the grouped sums of squared deviations for the column-paired
hundreds: grouping by 2 (around 86.4), by 4 (around 172.8), and by 5 (around 216.0) yields
`3551.6`, **`3087.2`** (note: Markov printed `3089.2`, off by `+2`), and `1004.0`. -/
theorem onegin_alt_grouped_ss :
    scaledSS10 (groupSum2 altCounts) 864 = 355160 ∧
    scaledSS10 (groupSum4 altCounts) 1728 = 308720 ∧
    scaledSS10 (groupSum5 altCounts) 2160 = 100400 := by
  decide

/-- **pp. 157–160, 162.** Exact verification of Markov's pair/triple arithmetic and dispersion
coefficient comparisons:
* pair/triple counts: `20000 - 8638 = 11362`, `8638 - 1104 = 7534`, `11361 - 7534 = 3827`,
* `δ = 0.128 - 0.663 = -0.535`, simple-chain theoretical dispersion `(1 + δ)/(1 - δ) = 465/1535`,
* `ε = (0.104 - 0.128)/0.872 = -24/872` and `η = (0.132 - 0.337)/0.663 = -205/663`,
* empirical dispersion coefficients: `0.208 < 5114 / 24537.6 < 0.209` (p. 157) and
  `1.179 < 28944 / 24537.6 < 1.180` (p. 162),
* complex-chain theoretical dispersion at Markov's rounded parameters
  `(0.432, -0.535, -0.027, -0.309)` lies in `(0.1949, 0.1950)`, matching Markov's `0.195`
  on p. 160. -/
theorem onegin_dispersion_estimates :
    (20000 - 8638 : ℤ) = 11362 ∧
    (8638 - 1104 : ℤ) = 7534 ∧
    (11361 - 7534 : ℤ) = 3827 ∧
    ((0.128 : ℝ) - 0.663 = -0.535) ∧
    ((1 + (-0.535 : ℝ)) / (1 - (-0.535 : ℝ)) = 465 / 1535) ∧
    (((0.104 : ℝ) - 0.128) / 0.872 = -24 / 872) ∧
    (((0.132 : ℝ) - 0.337) / 0.663 = -205 / 663) ∧
    ((0.432 : ℝ) * 0.568 = 0.245376) ∧
    ((0.208 : ℝ) < 5114 / 24537.6 ∧ (5114 : ℝ) / 24537.6 < 0.209) ∧
    ((1.179 : ℝ) < 28944 / 24537.6 ∧ (28944 : ℝ) / 24537.6 < 1.180) ∧
    ((0.1949 : ℝ) < complexDispersion 0.432 (-0.535) (-0.027) (-0.309) ∧
      complexDispersion 0.432 (-0.535) (-0.027) (-0.309) < 0.1950) := by
  unfold complexDispersion
  norm_num

end EugeneOneginData

end SovietLean.Markov1913
