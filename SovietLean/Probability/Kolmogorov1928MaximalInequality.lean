module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.PSeries

/-!
# Kolmogorov (1928), *Über die Summen durch den Zufall bestimmter unabhängiger Größen*

Entry: `entries/probability/1928-kolmogorov-summen/`.

This file formalizes the core inequalities and almost-sure convergence theorems from
A. N. Kolmogorov, *Über die Summen durch den Zufall bestimmter unabhängiger Größen*,
*Mathematische Annalen* 99 (1928), 309–319:

1. **Kolmogorov's maximal inequality (`maximal_inequality`).** Let `X₀, …, Xₙ` be independent,
   square-integrable, mean-zero random variables and `Sₖ = X₀ + ⋯ + Xₖ`. For every `ε > 0`,
   `P(max_{k ≤ n} |Sₖ| ≥ ε) ≤ (Var X₀ + ⋯ + Var Xₙ) / ε²`.
   Compared with Chebyshev's inequality for `Sₙ` alone, the bound is the same but controls the
   entire path `S₀, …, Sₙ`. The proof routes through Doob's maximal inequality
   (`MeasureTheory.maximal_ineq`, Mathlib) applied to the submartingale `Sₖ²`.

2. **Tail maximal inequalities (`tail_maximal_inequality_finite`, `tail_maximal_inequality`).**
   Applying `maximal_inequality` to the shifted sequence `j ↦ X (m + j)` yields the block bound
   `ε² · P(∃ k ∈ [m, n], |∑_{i=m}^{k-1} Xᵢ| ≥ ε) ≤ ∑_{i=m}^{n-1} E[Xᵢ²]`, and monotone passage
   to the limit `n → ∞` yields the infinite tail bound
   `ε² · P(∃ k ≥ m, |∑_{i=m}^{k-1} Xᵢ| ≥ ε) ≤ ∑'_{i ≥ 0} E[X_{m+i}²]`.

3. **Reverse Kolmogorov maximal inequality (`reverse_maximal_inequality`).** If `X₀, …, Xₙ` are
   independent, mean-zero, and uniformly bounded (`|Xᵢ| ≤ c`), then for `ε ≥ 0` and
   `V = ∑_{i=0}^n Var Xᵢ > 0`,
   `P(max_{k ≤ n} |Sₖ| ≥ ε) ≥ 1 - (ε + c)² / V`.
   This is proved directly by Kolmogorov's first-passage decomposition
   `Aₖ = {|Sₖ| ≥ ε, ∀ j < k, |Sⱼ| < ε}`, bounding `|Sₖ| ≤ ε + c` on `Aₖ` and using independence
   of `Aₖ` from the future block `Sₙ - Sₖ`.

4. **Kolmogorov's one-series theorem (`one_series_theorem`,
   `one_series_theorem_of_summable_variance`).** If `Xₙ` are independent, square-integrable,
   mean-zero, and `∑ E[Xₙ²] < ∞`, then the partial sums `∑_{i < n} Xᵢ` converge almost surely.
   More generally, if `∑ E[Xₙ]` converges and `∑ Var Xₙ < ∞`, then `∑ Xₙ` converges almost surely.
   Note that convergence of the real series is expressed as convergence of the partial sums
   `Tendsto (fun n ↦ ∑ i ∈ Finset.range n, X i ω) atTop (nhds s)` (conditional convergence),
   rather than Mathlib's `Summable` (which for `ℝ` means absolute convergence).

5. **Kronecker's lemma and Kolmogorov's 1928 Strong Law of Large Numbers (`kronecker_lemma`,
   `strong_law_general`, `strong_law_of_summable_variance_div_sq`,
   `strong_law_of_bounded_variance`).** Combining the deterministic Kronecker lemma with the
   one-series theorem applied to `Xᵢ / bᵢ` yields `(∑_{i < n} Xᵢ) / bₙ → 0` almost surely
   whenever `0 < bₙ ↑ ∞` and `∑ E[Xᵢ²] / bᵢ² < ∞`. Specializing to `bₙ = n + 1` gives the
   classic Kolmogorov condition `∑ E[Xᵢ²] / (i + 1)² < ∞ ⇒ (∑_{i < n} Xᵢ) / n → 0` a.s., and
   in particular the SLLN for independent mean-zero variables with uniformly bounded variances.

6. **Kolmogorov's three-series theorem (`truncate`, `three_series_sufficient`,
   `three_series_necessary`, `three_series_theorem`).** For independent measurable random
   variables `Xₙ` and any truncation threshold `c > 0`, setting
   `truncate c (X n) ω = if |X n ω| ≤ c then X n ω else 0`, the random series `∑ Xₙ` converges
   almost surely if and only if:
   (i) `∑' n, μ {ω | c < |X n ω|} < ⊤`,
   (ii) the series of truncated expectations `∑ E[truncate c (X n)]` converges, and
   (iii) `∑ Var(truncate c (X n)) < ∞`.
   Sufficiency combines the first Borel–Cantelli lemma with
   `one_series_theorem_of_summable_variance`; necessity combines the second Borel–Cantelli lemma,
   symmetrization on `(Ω × Ω, μ.prod μ)` with `reverse_maximal_inequality`, and
   `one_series_theorem`.

**Formal version.** Random variables are measurable functions `X : ℕ → Ω → ℝ` on a probability
space `(Ω, μ)`; independence is `ProbabilityTheory.iIndepFun X μ`. "Almost surely" is `∀ᵐ ω ∂μ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace SovietLean.Kolmogorov1928

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Partial sums `S k = X 0 + ⋯ + X k`. -/
def partialSum (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), X i ω

omit mΩ [IsProbabilityMeasure μ] in
theorem partialSum_eq (X : ℕ → Ω → ℝ) (k : ℕ) :
    partialSum X k = ∑ i ∈ range (k + 1), X i := by
  funext ω; simp [partialSum, Finset.sum_apply]

omit mΩ [IsProbabilityMeasure μ] in
/-- `S j = S i + ∑_{i < l ≤ j} X l`. -/
theorem partialSum_add_block (X : ℕ → Ω → ℝ) {i j : ℕ} (hij : i ≤ j) (ω : Ω) :
    partialSum X j ω = partialSum X i ω + ∑ l ∈ Ico (i + 1) (j + 1), X l ω := by
  simp only [partialSum]
  rw [Finset.sum_range_add_sum_Ico _ (by omega)]

/-- The natural filtration of the sequence. -/
noncomputable def filt (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) : Filtration ℕ mΩ :=
  Filtration.natural (fun i ↦ X i) (fun i ↦ (hmeas i).stronglyMeasurable)

omit [IsProbabilityMeasure μ] in
theorem measurable_partialSum_filt (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (k : ℕ) :
    Measurable[filt X hmeas k] (partialSum X k) := by
  change Measurable[filt X hmeas k] fun ω ↦ ∑ i ∈ range (k + 1), X i ω
  refine Finset.measurable_sum _ fun i hi ↦ ?_
  have hik : i ≤ k := by simp at hi; omega
  exact ((Filtration.stronglyAdapted_natural (fun i ↦ (hmeas i).stronglyMeasurable) i).mono
    ((filt X hmeas).mono hik)).measurable

/-- The σ-algebra generated by `X (i+1), …, X j`. -/
abbrev block (X : ℕ → Ω → ℝ) (i j : ℕ) : MeasurableSpace Ω :=
  ⨆ l ∈ Set.Ico (i + 1) (j + 1), MeasurableSpace.comap (X l) inferInstance

omit mΩ [IsProbabilityMeasure μ] in
theorem measurable_block_sum (X : ℕ → Ω → ℝ) (i j : ℕ) :
    Measurable[block X i j] (fun ω ↦ ∑ l ∈ Ico (i + 1) (j + 1), X l ω) := by
  refine Finset.measurable_sum _ fun l hl ↦ ?_
  have : MeasurableSpace.comap (X l) inferInstance ≤ block X i j :=
    le_iSup₂ (f := fun l (_ : l ∈ Set.Ico (i + 1) (j + 1)) ↦
      MeasurableSpace.comap (X l) (inferInstance : MeasurableSpace ℝ)) l (by simpa using hl)
  exact (comap_measurable (X l)).mono this le_rfl

omit [IsProbabilityMeasure μ] in
theorem indep_filt_block (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (i j : ℕ) : Indep (filt X hmeas i) (block X i j) μ := by
  have h := indep_iSup_of_disjoint (m := fun l ↦ MeasurableSpace.comap (X l) inferInstance)
    (fun l ↦ (hmeas l).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 hind)
    (S := Set.Iic i) (T := Set.Ico (i + 1) (j + 1))
    (Set.disjoint_left.2 fun l h1 h2 ↦ by simp at h1 h2; omega)
  exact h

/-- **Key step**: `S k²` is a submartingale for the natural filtration. -/
theorem submartingale_sq (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hX : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hind : iIndepFun X μ) :
    Submartingale (fun k ω ↦ partialSum X k ω ^ 2) (filt X hmeas) μ := by
  have hS : ∀ k, MemLp (partialSum X k) 2 μ := fun k ↦ by
    rw [partialSum_eq]; exact memLp_finsetSum' _ fun i _ ↦ hX i
  have hR : ∀ i j, MemLp (fun ω ↦ ∑ l ∈ Ico (i + 1) (j + 1), X l ω) 2 μ := fun i j ↦
    memLp_finsetSum _ fun l _ ↦ hX l
  refine submartingale_of_setIntegral_le ?_ (fun k ↦ (hS k).integrable_sq) ?_
  · intro k
    exact ((measurable_partialSum_filt X hmeas k).pow_const 2).stronglyMeasurable
  · intro i j hij s hs
    set R : Ω → ℝ := fun ω ↦ ∑ l ∈ Ico (i + 1) (j + 1), X l ω with hRdef
    have hsm : MeasurableSet s := (filt X hmeas).le i s hs
    -- E[R] = 0
    have hRmean : ∫ ω, R ω ∂μ = 0 := by
      rw [hRdef, integral_finsetSum _ fun l _ ↦ (hX l).integrable one_le_two]
      simp [hmean]
    -- the cross term vanishes, by independence
    have hcross : ∫ ω in s, partialSum X i ω * R ω ∂μ = 0 := by
      rw [← integral_indicator hsm]
      have hind' : IndepFun (s.indicator (partialSum X i)) R μ := by
        rw [IndepFun_iff_Indep]
        refine indep_of_indep_of_le_right
          (indep_of_indep_of_le_left (indep_filt_block X hmeas hind i j) ?_) ?_
        · exact ((measurable_partialSum_filt X hmeas i).indicator hs).comap_le
        · exact (measurable_block_sum X i j).comap_le
      have : s.indicator (fun ω ↦ partialSum X i ω * R ω) =
          s.indicator (partialSum X i) * R := by
        funext ω; by_cases hω : ω ∈ s <;> simp [hω]
      rw [this, hind'.integral_mul_eq_mul_integral, hRmean, mul_zero]
      · exact ((hS i).aestronglyMeasurable).indicator hsm
      · exact (hR i j).aestronglyMeasurable
    have hSR : Integrable (fun ω ↦ partialSum X i ω * R ω) μ := (hS i).integrable_mul (hR i j)
    have hR2 : Integrable (fun ω ↦ R ω ^ 2) μ := (hR i j).integrable_sq
    have hexp : ∀ ω, partialSum X j ω ^ 2 =
        partialSum X i ω ^ 2 + (2 * (partialSum X i ω * R ω) + R ω ^ 2) := by
      intro ω; rw [partialSum_add_block X hij ω]; ring
    have hg : Integrable (fun ω ↦ 2 * (partialSum X i ω * R ω) + R ω ^ 2) μ :=
      (hSR.const_mul 2).add hR2
    have hg2 : Integrable (fun ω ↦ 2 * (partialSum X i ω * R ω)) μ := hSR.const_mul 2
    simp_rw [hexp]
    rw [integral_add ((hS i).integrable_sq.integrableOn) hg.integrableOn,
      integral_add hg2.integrableOn hR2.integrableOn, integral_const_mul, hcross]
    have : 0 ≤ ∫ ω in s, R ω ^ 2 ∂μ := setIntegral_nonneg hsm fun ω _ ↦ sq_nonneg _
    linarith

/-- **Kolmogorov's maximal inequality.** -/
theorem maximal_inequality (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hind : iIndepFun X μ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |partialSum X k ω|)}
      ≤ (∑ i ∈ Finset.range (n + 1), variance (X i) μ) / ε ^ 2 := by
  have hsub := submartingale_sq X hmeas hX hmean hind
  set ε2 : ℝ≥0 := ⟨ε ^ 2, by positivity⟩ with hε2
  have hmax := maximal_ineq hsub (fun k ω ↦ sq_nonneg _) (ε := ε2) n
  -- the two events agree
  have hset : {ω | ε ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |partialSum X k ω|)} =
      {ω | (ε2 : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ partialSum X k ω ^ 2)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [← sq_abs (partialSum X k ω)]
    exact (sq_le_sq₀ hε.le (abs_nonneg _)).symm
  rw [← hset] at hmax
  set A := {ω | ε ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |partialSum X k ω|)}
  -- E[S_n²] = ∑ Var X_i
  have hS : MemLp (partialSum X n) 2 μ := by
    rw [partialSum_eq]; exact memLp_finsetSum' _ fun i _ ↦ hX i
  have hvar : ∫ ω, partialSum X n ω ^ 2 ∂μ = ∑ i ∈ range (n + 1), variance (X i) μ := by
    have h0 : ∫ ω, partialSum X n ω ∂μ = 0 := by
      change ∫ ω, ∑ i ∈ range (n + 1), X i ω ∂μ = 0
      rw [integral_finsetSum _ fun i _ ↦ (hX i).integrable one_le_two]
      simp [hmean]
    have := variance_of_integral_eq_zero hS.aemeasurable h0
    rw [← IndepFun.variance_sum (fun i _ ↦ hX i)
      (fun i _ j _ hij ↦ hind.indepFun hij), ← partialSum_eq, this]
  have hle : ∫ ω in A, partialSum X n ω ^ 2 ∂μ ≤ ∑ i ∈ range (n + 1), variance (X i) μ := by
    rw [← hvar]
    exact setIntegral_le_integral hS.integrable_sq (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)
  have hreal : ε ^ 2 * μ.real A ≤ ∫ ω in A, partialSum X n ω ^ 2 ∂μ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmax
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)), ENNReal.coe_toReal] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ### Tail maximal inequalities -/

/-- **Finite tail maximal inequality**: Kolmogorov's maximal inequality applied to the shifted
block `X m, …, X (n - 1)`. -/
theorem tail_maximal_inequality_finite (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hX : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hind : iIndepFun X μ)
    {m n : ℕ} (hmn : m ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ε ^ 2 * (μ {ω | ∃ k ∈ Finset.Icc m n, ε ≤ |∑ i ∈ Finset.Ico m k, X i ω|}).toReal
      ≤ ∑ i ∈ Finset.Ico m n, ∫ ω, X i ω ^ 2 ∂μ := by
  rcases hmn.eq_or_lt with rfl | hlt
  · have hemp : {ω | ∃ k ∈ Finset.Icc m m, ε ≤ |∑ i ∈ Finset.Ico m k, X i ω|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.Icc_self, Finset.mem_singleton, exists_eq_left,
        Finset.Ico_self, Finset.sum_empty, abs_zero, Set.mem_empty_iff_false, iff_false, not_le]
      exact hε
    rw [hemp]
    simp
  · set d : ℕ := n - m - 1 with hd
    have hnd : m + (d + 1) = n := by omega
    have hshift_ind : iIndepFun (fun j ↦ X (m + j)) μ :=
      hind.precomp (fun a b h ↦ by omega)
    have hmax := maximal_inequality (fun j ↦ X (m + j)) (fun j ↦ hmeas (m + j))
      (fun j ↦ hX (m + j)) (fun j ↦ hmean (m + j)) hshift_ind d hε
    have hset : {ω | ∃ k ∈ Finset.Icc m n, ε ≤ |∑ i ∈ Finset.Ico m k, X i ω|} =
        {ω | ε ≤ (Finset.range (d + 1)).sup' Finset.nonempty_range_add_one
          (fun j ↦ |partialSum (fun r ↦ X (m + r)) j ω|)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨k, ⟨hmk, hkn⟩, hk⟩
        have hmk_lt : m < k := by
          rcases hmk.eq_or_lt with rfl | hlt'
          · simp only [Finset.Ico_self, Finset.sum_empty, abs_zero] at hk
            linarith
          · exact hlt'
        refine ⟨k - m - 1, by omega, ?_⟩
        have hsum_eq : partialSum (fun r ↦ X (m + r)) (k - m - 1) ω =
            ∑ i ∈ Finset.Ico m k, X i ω := by
          rw [partialSum, Finset.sum_Ico_eq_sum_range]
          have : k - m - 1 + 1 = k - m := by omega
          rw [this]
        rwa [hsum_eq]
      · rintro ⟨j, hj, hle⟩
        refine ⟨m + j + 1, ⟨by omega, by omega⟩, ?_⟩
        have hsum_eq : ∑ i ∈ Finset.Ico m (m + j + 1), X i ω =
            partialSum (fun r ↦ X (m + r)) j ω := by
          rw [partialSum, Finset.sum_Ico_eq_sum_range]
          have : m + j + 1 - m = j + 1 := by omega
          rw [this]
        rwa [hsum_eq]
    have hvar : ∑ j ∈ Finset.range (d + 1), variance (X (m + j)) μ =
        ∑ i ∈ Finset.Ico m n, ∫ ω, X i ω ^ 2 ∂μ := by
      have h1 : ∀ j, variance (X (m + j)) μ = ∫ ω, X (m + j) ω ^ 2 ∂μ := fun j ↦
        variance_of_integral_eq_zero (hX (m + j)).aemeasurable (hmean (m + j))
      simp_rw [h1]
      rw [Finset.sum_Ico_eq_sum_range]
      have : n - m = d + 1 := by omega
      rw [this]
    rw [hset]
    rw [Measure.real, le_div_iff₀ (by positivity)] at hmax
    rw [hvar] at hmax
    linarith

/-- **Infinite tail maximal inequality**: passage to the supremum over all `k ≥ m` in the shifted
Kolmogorov maximal inequality. -/
theorem tail_maximal_inequality (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hX : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hind : iIndepFun X μ)
    (hsum : Summable (fun i ↦ ∫ ω, X i ω ^ 2 ∂μ)) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ε ^ 2 * (μ {ω | ∃ k ≥ m, ε ≤ |∑ i ∈ Finset.Ico m k, X i ω|}).toReal
      ≤ ∑' i, ∫ ω, X (m + i) ω ^ 2 ∂μ := by
  let E : ℕ → Set Ω := fun r ↦
    {ω | ∃ k ∈ Finset.Icc m (m + r), ε ≤ |∑ i ∈ Finset.Ico m k, X i ω|}
  have hmono : Monotone E := by
    intro r₁ r₂ hr ω ⟨k, hk, hle⟩
    exact ⟨k, Finset.Icc_subset_Icc_right (by omega) hk, hle⟩
  have hunion : (⋃ r, E r) = {ω | ∃ k ≥ m, ε ≤ |∑ i ∈ Finset.Ico m k, X i ω|} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc, E]
    constructor
    · rintro ⟨r, k, ⟨hmk, _⟩, hle⟩
      exact ⟨k, hmk, hle⟩
    · rintro ⟨k, hmk, hle⟩
      exact ⟨k - m, k, ⟨hmk, by omega⟩, hle⟩
  have hlim_lhs : Filter.Tendsto (fun r ↦ ε ^ 2 * (μ (E r)).toReal) Filter.atTop
      (nhds (ε ^ 2 * (μ (⋃ r, E r)).toReal)) := by
    have h1 := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ r, E r))).comp h1
    exact h2.const_mul (ε ^ 2)
  have hsum_shift : Summable (fun i ↦ ∫ ω, X (m + i) ω ^ 2 ∂μ) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff m).2 hsum
  have hlim_rhs : Filter.Tendsto (fun r ↦ ∑ i ∈ Finset.Ico m (m + r), ∫ ω, X i ω ^ 2 ∂μ)
      Filter.atTop (nhds (∑' i, ∫ ω, X (m + i) ω ^ 2 ∂μ)) := by
    have hrew : (fun r ↦ ∑ i ∈ Finset.Ico m (m + r), ∫ ω, X i ω ^ 2 ∂μ) =
        fun r ↦ ∑ j ∈ Finset.range r, ∫ ω, X (m + j) ω ^ 2 ∂μ := by
      funext r
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [hrew]
    exact hsum_shift.hasSum.tendsto_sum_nat
  rw [← hunion]
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall fun r ↦ ?_)
  exact tail_maximal_inequality_finite X hmeas hX hmean hind (Nat.le_add_right m r) hε

/-! ### Kolmogorov's one-series theorem -/

/-- **Kolmogorov's one-series theorem** (mean-zero case): if independent square-integrable
mean-zero random variables satisfy `∑ E[Xᵢ²] < ∞`, then their partial sums converge almost
surely. -/
theorem one_series_theorem (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hX : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hind : iIndepFun X μ)
    (hsum : Summable (fun i ↦ ∫ ω, X i ω ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, ∃ s : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, X i ω)
      Filter.atTop (nhds s) := by
  let B : ℕ → Set Ω := fun r ↦
    ⋂ m : ℕ, {ω | ∃ k ≥ m, (1 : ℝ) / (2 * (r + 1 : ℝ)) ≤ |∑ i ∈ Finset.Ico m k, X i ω|}
  have hsub : {ω | ¬ ∃ s : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, X i ω)
      Filter.atTop (nhds s)} ⊆ ⋃ r : ℕ, B r := by
    intro ω hω
    by_contra hnot
    apply hω
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
    have hnot_r : ω ∉ B r := fun h ↦ hnot (Set.mem_iUnion.2 ⟨r, h⟩)
    simp only [B, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_le]
      at hnot_r
    obtain ⟨m, hm⟩ := hnot_r
    refine ⟨m, fun k hk l hl ↦ ?_⟩
    have hkm : ∑ i ∈ Finset.range k, X i ω - ∑ i ∈ Finset.range m, X i ω =
        ∑ i ∈ Finset.Ico m k, X i ω := by
      linarith [Finset.sum_range_add_sum_Ico (fun i ↦ X i ω) hk]
    have hlm : ∑ i ∈ Finset.range l, X i ω - ∑ i ∈ Finset.range m, X i ω =
        ∑ i ∈ Finset.Ico m l, X i ω := by
      linarith [Finset.sum_range_add_sum_Ico (fun i ↦ X i ω) hl]
    rw [Real.dist_eq]
    have hsplit : ∑ i ∈ Finset.range k, X i ω - ∑ i ∈ Finset.range l, X i ω =
        (∑ i ∈ Finset.Ico m k, X i ω) - (∑ i ∈ Finset.Ico m l, X i ω) := by
      linarith
    rw [hsplit]
    have htri : |(∑ i ∈ Finset.Ico m k, X i ω) - (∑ i ∈ Finset.Ico m l, X i ω)| ≤
        |∑ i ∈ Finset.Ico m k, X i ω| + |∑ i ∈ Finset.Ico m l, X i ω| := abs_sub _ _
    have hk_lt := hm k hk
    have hl_lt := hm l hl
    have hhalf : (1 : ℝ) / (2 * (r + 1 : ℝ)) + (1 : ℝ) / (2 * (r + 1 : ℝ)) =
        (1 : ℝ) / (r + 1 : ℝ) := by
      have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hr1]
      ring
    linarith
  have hB_null : ∀ r : ℕ, μ (B r) = 0 := by
    intro r
    set δ : ℝ := (1 : ℝ) / (2 * (r + 1 : ℝ)) with hδ_def
    have hδ : 0 < δ := by positivity
    have hbound : ∀ m : ℕ, δ ^ 2 * (μ (B r)).toReal ≤ ∑' i, ∫ ω, X (m + i) ω ^ 2 ∂μ := by
      intro m
      have hBm : B r ⊆ {ω | ∃ k ≥ m, δ ≤ |∑ i ∈ Finset.Ico m k, X i ω|} :=
        Set.iInter_subset _ m
      have hmono : (μ (B r)).toReal ≤
          (μ {ω | ∃ k ≥ m, δ ≤ |∑ i ∈ Finset.Ico m k, X i ω|}).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hBm)
      calc δ ^ 2 * (μ (B r)).toReal
          ≤ δ ^ 2 * (μ {ω | ∃ k ≥ m, δ ≤ |∑ i ∈ Finset.Ico m k, X i ω|}).toReal :=
            mul_le_mul_of_nonneg_left hmono (sq_nonneg δ)
        _ ≤ ∑' i, ∫ ω, X (m + i) ω ^ 2 ∂μ :=
            tail_maximal_inequality X hmeas hX hmean hind hsum m hδ
    have htail_zero : Filter.Tendsto (fun m ↦ ∑' i, ∫ ω, X (m + i) ω ^ 2 ∂μ)
        Filter.atTop (nhds 0) := by
      have hsub_eq : (fun m ↦ ∑' i, ∫ ω, X (m + i) ω ^ 2 ∂μ) =
          fun m ↦ (∑' i, ∫ ω, X i ω ^ 2 ∂μ) - ∑ i ∈ Finset.range m, ∫ ω, X i ω ^ 2 ∂μ := by
        funext m
        have hadd := hsum.sum_add_tsum_nat_add m
        simp_rw [Nat.add_comm m]
        linarith
      rw [hsub_eq, ← sub_self (∑' i, ∫ ω, X i ω ^ 2 ∂μ)]
      exact tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
    have hle0 : δ ^ 2 * (μ (B r)).toReal ≤ 0 :=
      ge_of_tendsto htail_zero (Filter.Eventually.of_forall hbound)
    have hnonneg : 0 ≤ (μ (B r)).toReal := ENNReal.toReal_nonneg
    have htoReal0 : (μ (B r)).toReal = 0 := by
      nlinarith [sq_pos_of_pos hδ]
    exact (ENNReal.toReal_eq_zero_iff (μ (B r))).1 htoReal0 |>.resolve_right (measure_ne_top μ _)
  rw [Filter.Eventually, mem_ae_iff]
  exact measure_mono_null hsub (measure_iUnion_null hB_null)

/-- **Kolmogorov's one-series theorem** (general-mean corollary): if independent square-integrable
random variables have a convergent series of expectations and summable variances, then their
partial sums converge almost surely. -/
theorem one_series_theorem_of_summable_variance (X : ℕ → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hX : ∀ i, MemLp (X i) 2 μ) (hind : iIndepFun X μ)
    (hmean : ∃ m : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ∫ ω, X i ω ∂μ)
      Filter.atTop (nhds m))
    (hvar : Summable (fun i ↦ variance (X i) μ)) :
    ∀ᵐ ω ∂μ, ∃ s : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, X i ω)
      Filter.atTop (nhds s) := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ
  have hYmeas : ∀ i, Measurable (Y i) := fun i ↦ (hmeas i).sub measurable_const
  have hYLp : ∀ i, MemLp (Y i) 2 μ := fun i ↦ (hX i).sub (memLp_const _)
  have hYmean : ∀ i, ∫ ω, Y i ω ∂μ = 0 := by
    intro i
    simp only [Y]
    rw [integral_sub ((hX i).integrable one_le_two) (integrable_const _), integral_const]
    simp
  have hYind : iIndepFun Y μ :=
    hind.comp (fun i x ↦ x - ∫ ω', X i ω' ∂μ) (fun i ↦ measurable_id.sub measurable_const)
  have hYsum : Summable (fun i ↦ ∫ ω, Y i ω ^ 2 ∂μ) := by
    have heq : (fun i ↦ ∫ ω, Y i ω ^ 2 ∂μ) = fun i ↦ variance (X i) μ := by
      funext i
      exact (variance_eq_integral (hX i).aemeasurable).symm
    rw [heq]
    exact hvar
  obtain ⟨m, hm⟩ := hmean
  filter_upwards [one_series_theorem Y hYmeas hYLp hYmean hYind hYsum] with ω ⟨t, ht⟩
  refine ⟨t + m, ?_⟩
  have hsplit : (fun n ↦ ∑ i ∈ Finset.range n, X i ω) =
      fun n ↦ (∑ i ∈ Finset.range n, Y i ω) + (∑ i ∈ Finset.range n, ∫ ω', X i ω' ∂μ) := by
    funext n
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Y]
  rw [hsplit]
  exact ht.add hm

/-! ### Kronecker's lemma and Kolmogorov's 1928 Strong Law of Large Numbers -/

omit mΩ [IsProbabilityMeasure μ] in
/-- **Kronecker's lemma**: if `0 < bₙ ↑ ∞` and the series `∑ aₖ / bₖ` converges, then
`(∑_{k < n} aₖ) / bₙ → 0`. -/
theorem kronecker_lemma (a b : ℕ → ℝ) (hb_pos : ∀ n, 0 < b n) (hb_mono : Monotone b)
    (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hconv : ∃ s : ℝ, Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k / b k)
      Filter.atTop (nhds s)) :
    Filter.Tendsto (fun n ↦ (∑ k ∈ Finset.range n, a k) / b n) Filter.atTop (nhds 0) := by
  obtain ⟨s, hs⟩ := hconv
  let T : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, a k / b k
  -- Summation by parts identity: ∑_{k < n} a k = b n * T n - ∑_{k < n} (b (k+1) - b k) * T (k+1)
  have habel : ∀ n : ℕ, ∑ k ∈ Finset.range n, a k =
      b n * T n - ∑ k ∈ Finset.range n, (b (k + 1) - b k) * T (k + 1) := by
    intro n
    induction n with
    | zero => simp [T]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hTn : T (n + 1) = T n + a n / b n := Finset.sum_range_succ _ n
      have hbn : b n ≠ 0 := (hb_pos n).ne'
      rw [hTn]
      field_simp [hbn]
      ring
  -- Centered form:
  -- ∑_{k < n} a k = b n * (T n - s) + b 0 * s - ∑_{k < n} (b (k+1) - b k) * (T (k+1) - s)
  have hcentered : ∀ n : ℕ, ∑ k ∈ Finset.range n, a k =
      b n * (T n - s) + b 0 * s - ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (T (k + 1) - s) := by
    intro n
    rw [habel n]
    have htele : ∑ k ∈ Finset.range n, (b (k + 1) - b k) * s = (b n - b 0) * s := by
      rw [← Finset.sum_mul, Finset.sum_range_sub]
    have hdiff : ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (T (k + 1) - s) =
        (∑ k ∈ Finset.range n, (b (k + 1) - b k) * T (k + 1)) -
        (∑ k ∈ Finset.range n, (b (k + 1) - b k) * s) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiff, htele]
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hT_ev := (Metric.tendsto_atTop.1 hs) (ε / 4) (by linarith)
  obtain ⟨N, hN⟩ := hT_ev
  set C : ℝ := |b 0 * s| + |∑ k ∈ Finset.range N, (b (k + 1) - b k) * (T (k + 1) - s)| with hC_def
  have hdiv_zero : Filter.Tendsto (fun n ↦ C / b n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hb_top
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hdiv_zero) (ε / 4) (by linarith)
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N M) hn
  have hnM : M ≤ n := le_trans (le_max_right N M) hn
  have hbn_pos : 0 < b n := hb_pos n
  rw [Real.dist_eq, sub_zero, hcentered n]
  rw [abs_div, abs_of_pos hbn_pos]
  -- Split the sum over range n into range N and Ico N n
  have hsum_split : ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (T (k + 1) - s) =
      (∑ k ∈ Finset.range N, (b (k + 1) - b k) * (T (k + 1) - s)) +
      (∑ k ∈ Finset.Ico N n, (b (k + 1) - b k) * (T (k + 1) - s)) :=
    (Finset.sum_range_add_sum_Ico _ hnN).symm
  -- Bound the tail sum over Ico N n
  have htail_bound : |∑ k ∈ Finset.Ico N n, (b (k + 1) - b k) * (T (k + 1) - s)| ≤
      (ε / 4) * b n := by
    calc |∑ k ∈ Finset.Ico N n, (b (k + 1) - b k) * (T (k + 1) - s)|
        ≤ ∑ k ∈ Finset.Ico N n, |(b (k + 1) - b k) * (T (k + 1) - s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico N n, (b (k + 1) - b k) * (ε / 4) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkN : N ≤ k := (Finset.mem_Ico.1 hk).1
          have hdb : 0 ≤ b (k + 1) - b k := sub_nonneg.2 (hb_mono (Nat.le_succ k))
          have hTk : |T (k + 1) - s| ≤ ε / 4 := by
            have := hN (k + 1) (by omega)
            rw [Real.dist_eq] at this
            exact le_of_lt this
          rw [abs_mul, abs_of_nonneg hdb]
          exact mul_le_mul_of_nonneg_left hTk hdb
      _ = (∑ k ∈ Finset.Ico N n, (b (k + 1) - b k)) * (ε / 4) := (Finset.sum_mul _ _ _).symm
      _ = (b n - b N) * (ε / 4) := by
          rw [Finset.sum_Ico_eq_sum_range]
          have hshift : ∑ j ∈ Finset.range (n - N), (b (N + j + 1) - b (N + j)) =
              b (N + (n - N)) - b (N + 0) :=
            Finset.sum_range_sub (fun j ↦ b (N + j)) (n - N)
          have : N + (n - N) = n := Nat.add_sub_of_le hnN
          rw [hshift, this, add_zero]
      _ ≤ b n * (ε / 4) := by
          have := hb_pos N
          nlinarith
      _ = (ε / 4) * b n := mul_comm _ _
  have hTn_lt : |T n - s| < ε / 4 := by
    have := hN n hnN
    rwa [Real.dist_eq] at this
  have hC_lt : C / b n < ε / 4 := by
    have hM' := hM n hnM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) hbn_pos.le)] at hM'
    exact hM'
  have hnum_le : |b n * (T n - s) + b 0 * s -
      ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (T (k + 1) - s)| ≤
      b n * |T n - s| + C + (ε / 4) * b n := by
    rw [hsum_split]
    have h1 : |b n * (T n - s) + b 0 * s -
        ((∑ k ∈ Finset.range N, (b (k + 1) - b k) * (T (k + 1) - s)) +
         (∑ k ∈ Finset.Ico N n, (b (k + 1) - b k) * (T (k + 1) - s)))| ≤
        |b n * (T n - s)| + |b 0 * s| +
        |∑ k ∈ Finset.range N, (b (k + 1) - b k) * (T (k + 1) - s)| +
        |∑ k ∈ Finset.Ico N n, (b (k + 1) - b k) * (T (k + 1) - s)| := by
      have ha : b n * (T n - s) + b 0 * s -
          ((∑ k ∈ Finset.range N, (b (k + 1) - b k) * (T (k + 1) - s)) +
           (∑ k ∈ Finset.Ico N n, (b (k + 1) - b k) * (T (k + 1) - s))) =
          (b n * (T n - s) + b 0 * s -
           ∑ k ∈ Finset.range N, (b (k + 1) - b k) * (T (k + 1) - s)) -
          ∑ k ∈ Finset.Ico N n, (b (k + 1) - b k) * (T (k + 1) - s) := by ring
      rw [ha]
      have t1 := abs_sub
        (b n * (T n - s) + b 0 * s - ∑ k ∈ Finset.range N, (b (k + 1) - b k) * (T (k + 1) - s))
        (∑ k ∈ Finset.Ico N n, (b (k + 1) - b k) * (T (k + 1) - s))
      have t2 := abs_sub (b n * (T n - s) + b 0 * s)
        (∑ k ∈ Finset.range N, (b (k + 1) - b k) * (T (k + 1) - s))
      have t3 := abs_add_le (b n * (T n - s)) (b 0 * s)
      linarith
    rw [abs_mul, abs_of_pos hbn_pos] at h1
    linarith [hC_def, htail_bound]
  rw [div_lt_iff₀ hbn_pos]
  have hC_mul : C < (ε / 4) * b n := (div_lt_iff₀ hbn_pos).1 hC_lt
  have hTn_mul : b n * |T n - s| < (ε / 4) * b n := by nlinarith
  nlinarith

/-- **Kolmogorov's 1928 Strong Law of Large Numbers (general weights)**: if independent,
square-integrable, mean-zero random variables satisfy `∑ E[Xᵢ²] / bᵢ² < ∞` for a monotone
sequence `0 < bₙ ↑ ∞`, then `(∑_{i < n} Xᵢ) / bₙ → 0` almost surely. -/
theorem strong_law_general (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hX : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hind : iIndepFun X μ)
    (b : ℕ → ℝ) (hb_pos : ∀ n, 0 < b n) (hb_mono : Monotone b)
    (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hsum : Summable (fun i ↦ (∫ ω, X i ω ^ 2 ∂μ) / b i ^ 2)) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ (∑ i ∈ Finset.range n, X i ω) / b n)
      Filter.atTop (nhds 0) := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω / b i
  have hYmeas : ∀ i, Measurable (Y i) := fun i ↦ (hmeas i).div_const (b i)
  have hYLp : ∀ i, MemLp (Y i) 2 μ := by
    intro i
    have : Y i = (b i)⁻¹ • X i := by
      funext ω; simp [Y, div_eq_inv_mul]
    rw [this]
    exact (hX i).const_smul (b i)⁻¹
  have hYmean : ∀ i, ∫ ω, Y i ω ∂μ = 0 := by
    intro i
    simp only [Y, integral_div, hmean i, zero_div]
  have hYind : iIndepFun Y μ :=
    hind.comp (fun i x ↦ x / b i) (fun i ↦ measurable_id.div_const (b i))
  have hYsum : Summable (fun i ↦ ∫ ω, Y i ω ^ 2 ∂μ) := by
    have heq : (fun i ↦ ∫ ω, Y i ω ^ 2 ∂μ) = fun i ↦ (∫ ω, X i ω ^ 2 ∂μ) / b i ^ 2 := by
      funext i
      simp only [Y, div_pow, integral_div]
    rw [heq]
    exact hsum
  filter_upwards [one_series_theorem Y hYmeas hYLp hYmean hYind hYsum] with ω hω
  exact kronecker_lemma (fun k ↦ X k ω) b hb_pos hb_mono hb_top hω

/-- **Kolmogorov's 1928 Strong Law of Large Numbers**: if independent, square-integrable,
mean-zero random variables satisfy `∑ E[Xᵢ²] / (i + 1)² < ∞`, then `(∑_{i < n} Xᵢ) / n → 0`
almost surely. -/
theorem strong_law_of_summable_variance_div_sq (X : ℕ → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hX : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hind : iIndepFun X μ)
    (hsum : Summable (fun i ↦ (∫ ω, X i ω ^ 2 ∂μ) / (i + 1 : ℝ) ^ 2)) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  let b : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)
  have hb_pos : ∀ n, 0 < b n := fun n ↦ by positivity
  have hb_mono : Monotone b := fun i j hij ↦ by
    dsimp [b]; exact_mod_cast Nat.add_le_add_right hij 1
  have hb_top : Filter.Tendsto b Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
  have hgen := strong_law_general X hmeas hX hmean hind b hb_pos hb_mono hb_top hsum
  have hratio : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hinv
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn0]
  filter_upwards [hgen] with ω hω
  have hmul : Filter.Tendsto
      (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) * ((∑ i ∈ Finset.range n, X i ω) / ((n : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    simpa using hratio.mul hω
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]

/-- **Kolmogorov's SLLN for uniformly bounded variances**: if independent, square-integrable,
mean-zero random variables satisfy `E[Xᵢ²] ≤ C`, then `(∑_{i < n} Xᵢ) / n → 0` almost surely. -/
theorem strong_law_of_bounded_variance (X : ℕ → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hX : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hind : iIndepFun X μ)
    {C : ℝ} (hC : ∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  have hp : Summable (fun i : ℕ ↦ (1 : ℝ) / (i + 1 : ℝ) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h
  have hsum : Summable (fun i ↦ (∫ ω, X i ω ^ 2 ∂μ) / (i + 1 : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (hp.mul_left (max C 0))
    · exact div_nonneg (integral_nonneg fun ω ↦ sq_nonneg _) (sq_nonneg _)
    · calc (∫ ω, X i ω ^ 2 ∂μ) / (i + 1 : ℝ) ^ 2
          ≤ max C 0 / (i + 1 : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (le_trans (hC i) (le_max_left C 0)) (sq_nonneg _)
        _ = max C 0 * (1 / (i + 1 : ℝ) ^ 2) := by ring
  exact strong_law_of_summable_variance_div_sq X hmeas hX hmean hind hsum

/-! ### Reverse Kolmogorov maximal inequality -/

/-- **Reverse Kolmogorov maximal inequality** (uniformly bounded summands): if `X₀, …, Xₙ` are
independent, measurable, mean-zero random variables with `|Xᵢ| ≤ c` everywhere, then for `ε ≥ 0`
and `V = ∑_{i ≤ n} Var Xᵢ > 0`,
`1 - (ε + c)² / V ≤ P(max_{k ≤ n} |Sₖ| ≥ ε)`. -/
theorem reverse_maximal_inequality (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hind : iIndepFun X μ)
    {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ i ω, |X i ω| ≤ c) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : 0 < ∑ i ∈ Finset.range (n + 1), variance (X i) μ) :
    1 - (ε + c) ^ 2 / (∑ i ∈ Finset.range (n + 1), variance (X i) μ) ≤
      μ.real {ω | ε ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |partialSum X k ω|)} := by
  have hX : ∀ i, MemLp (X i) 2 μ := fun i ↦
    MemLp.of_bound (hmeas i).aestronglyMeasurable c
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbound i ω)
  have hS : ∀ k, MemLp (partialSum X k) 2 μ := fun k ↦ by
    rw [partialSum_eq]; exact memLp_finsetSum' _ fun i _ ↦ hX i
  set V : ℝ := ∑ i ∈ Finset.range (n + 1), variance (X i) μ with hV_def
  set A : Set Ω := {ω | ε ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ |partialSum X k ω|)} with hA_def
  -- First-passage decomposition A = ⋃_{k ≤ n} A_k
  let Ak : ℕ → Set Ω := fun k ↦
    {ω | ε ≤ |partialSum X k ω| ∧ ∀ j < k, |partialSum X j ω| < ε}
  have hAk_filt : ∀ k, MeasurableSet[filt X hmeas k] (Ak k) := by
    intro k
    have h1 : MeasurableSet[filt X hmeas k] {ω | ε ≤ |partialSum X k ω|} :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp (measurable_partialSum_filt X hmeas k))
    have h2 : MeasurableSet[filt X hmeas k] {ω | ∀ j < k, |partialSum X j ω| < ε} := by
      have heq : {ω | ∀ j < k, |partialSum X j ω| < ε} =
          ⋂ j ∈ Finset.range k, {ω | |partialSum X j ω| < ε} := by
        ext ω; simp [Finset.mem_range]
      rw [heq]
      refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
      have hjk : j ≤ k := by simp only [Finset.mem_range] at hj; omega
      have hmeas_j : Measurable[filt X hmeas k] (partialSum X j) :=
        (measurable_partialSum_filt X hmeas j).mono ((filt X hmeas).mono hjk) le_rfl
      exact measurableSet_lt (continuous_abs.measurable.comp hmeas_j) measurable_const
    exact h1.inter h2
  have hAk_meas : ∀ k, MeasurableSet (Ak k) := fun k ↦
    (filt X hmeas).le k (Ak k) (hAk_filt k)
  have hAk_disj : Set.PairwiseDisjoint (↑(Finset.range (n + 1))) Ak := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [h1.1, h2.2 k₁ hlt]
    · linarith [h2.1, h1.2 k₂ hgt]
  have hA_union : A = ⋃ k ∈ Finset.range (n + 1), Ak k := by
    ext ω
    simp only [A, Set.mem_ofPred_eq, Finset.le_sup'_iff, Set.mem_iUnion, Finset.mem_range, Ak]
    constructor
    · rintro ⟨k, hk, hle⟩
      classical
      have hex : ∃ j, ε ≤ |partialSum X j ω| := ⟨k, hle⟩
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun j hj ↦ lt_of_not_ge (Nat.find_min hex hj)⟩
      exact lt_of_le_of_lt (Nat.find_min' hex hle) hk
    · rintro ⟨k, hk, hle, _⟩
      exact ⟨k, hk, hle⟩
  have hA_meas : MeasurableSet A := by
    rw [hA_union]
    exact Finset.measurableSet_biUnion _ fun k _ ↦ hAk_meas k
  -- Bound |S_k| ≤ ε + c on A_k
  have hSk_bound : ∀ k ω, ω ∈ Ak k → partialSum X k ω ^ 2 ≤ (ε + c) ^ 2 := by
    intro k ω hω
    have habs : |partialSum X k ω| ≤ ε + c := by
      cases k with
      | zero =>
        simp only [partialSum, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
        linarith [hbound 0 ω]
      | succ j =>
        have hj : |partialSum X j ω| < ε := hω.2 j (Nat.lt_succ_self j)
        have hstep : partialSum X (j + 1) ω = partialSum X j ω + X (j + 1) ω := by
          simp only [partialSum]
          exact Finset.sum_range_succ _ (j + 1)
        rw [hstep]
        have htri := abs_add_le (partialSum X j ω) (X (j + 1) ω)
        linarith [hbound (j + 1) ω]
    rw [← sq_abs (partialSum X k ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  -- Estimate ∫_{A_k} S_n² ≤ ((ε + c)² + V) * μ.real A_k
  have hAk_int : ∀ k ∈ Finset.range (n + 1),
      ∫ ω in Ak k, partialSum X n ω ^ 2 ∂μ ≤ ((ε + c) ^ 2 + V) * μ.real (Ak k) := by
    intro k hk
    have hkn : k ≤ n := by simp only [Finset.mem_range] at hk; omega
    set R : Ω → ℝ := fun ω ↦ ∑ l ∈ Finset.Ico (k + 1) (n + 1), X l ω with hRdef
    have hRLp : MemLp R 2 μ := memLp_finsetSum _ fun l _ ↦ hX l
    have hRmean : ∫ ω, R ω ∂μ = 0 := by
      rw [hRdef, integral_finsetSum _ fun l _ ↦ (hX l).integrable one_le_two]
      simp [hmean]
    have hcross : ∫ ω in Ak k, partialSum X k ω * R ω ∂μ = 0 := by
      rw [← integral_indicator (hAk_meas k)]
      have hind' : IndepFun ((Ak k).indicator (partialSum X k)) R μ := by
        rw [IndepFun_iff_Indep]
        refine indep_of_indep_of_le_right
          (indep_of_indep_of_le_left (indep_filt_block X hmeas hind k n) ?_) ?_
        · exact ((measurable_partialSum_filt X hmeas k).indicator (hAk_filt k)).comap_le
        · exact (measurable_block_sum X k n).comap_le
      have : (Ak k).indicator (fun ω ↦ partialSum X k ω * R ω) =
          (Ak k).indicator (partialSum X k) * R := by
        funext ω; by_cases hω : ω ∈ Ak k <;> simp [hω]
      rw [this, hind'.integral_mul_eq_mul_integral, hRmean, mul_zero]
      · exact ((hS k).aestronglyMeasurable).indicator (hAk_meas k)
      · exact hRLp.aestronglyMeasurable
    have hR2_int : ∫ ω in Ak k, R ω ^ 2 ∂μ = μ.real (Ak k) * ∫ ω, R ω ^ 2 ∂μ := by
      rw [← integral_indicator (hAk_meas k)]
      have hind' : IndepFun ((Ak k).indicator (1 : Ω → ℝ)) (fun ω ↦ R ω ^ 2) μ := by
        rw [IndepFun_iff_Indep]
        refine indep_of_indep_of_le_right
          (indep_of_indep_of_le_left (indep_filt_block X hmeas hind k n) ?_) ?_
        · exact (measurable_const.indicator (hAk_filt k)).comap_le
        · exact ((measurable_block_sum X k n).pow_const 2).comap_le
      have : (Ak k).indicator (fun ω ↦ R ω ^ 2) =
          (Ak k).indicator (1 : Ω → ℝ) * (fun ω ↦ R ω ^ 2) := by
        funext ω; by_cases hω : ω ∈ Ak k <;> simp [hω]
      rw [this, hind'.integral_mul_eq_mul_integral]
      · rw [integral_indicator_one (hAk_meas k)]
      · exact (aestronglyMeasurable_const).indicator (hAk_meas k)
      · exact (hRLp.integrable_sq).aestronglyMeasurable
    have hR2_le_V : ∫ ω, R ω ^ 2 ∂μ ≤ V := by
      have hvar_R : ∫ ω, R ω ^ 2 ∂μ = ∑ l ∈ Finset.Ico (k + 1) (n + 1), variance (X l) μ := by
        have h1 := variance_of_integral_eq_zero hRLp.aemeasurable hRmean
        have hR_sum : R = ∑ l ∈ Finset.Ico (k + 1) (n + 1), X l := by
          funext ω; simp [R, Finset.sum_apply]
        rw [← h1, hR_sum, IndepFun.variance_sum (fun l _ ↦ hX l)
          (fun i _ j _ hij ↦ hind.indepFun hij)]
      rw [hvar_R, hV_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ ↦ variance_nonneg _ _)
      intro l hl
      simp only [Finset.mem_Ico, Finset.mem_range] at hl ⊢
      exact hl.2
    have hSk_le : ∫ ω in Ak k, partialSum X k ω ^ 2 ∂μ ≤ (ε + c) ^ 2 * μ.real (Ak k) := by
      have hle : ∫ ω in Ak k, partialSum X k ω ^ 2 ∂μ ≤ ∫ _ in Ak k, (ε + c) ^ 2 ∂μ :=
        setIntegral_mono_on (hS k).integrable_sq.integrableOn (integrableOn_const)
          (hAk_meas k) (fun ω hω ↦ hSk_bound k ω hω)
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle
    have hSR : Integrable (fun ω ↦ partialSum X k ω * R ω) μ := (hS k).integrable_mul hRLp
    have hR2 : Integrable (fun ω ↦ R ω ^ 2) μ := hRLp.integrable_sq
    have hg : Integrable (fun ω ↦ 2 * (partialSum X k ω * R ω) + R ω ^ 2) μ :=
      (hSR.const_mul 2).add hR2
    have hg2 : Integrable (fun ω ↦ 2 * (partialSum X k ω * R ω)) μ := hSR.const_mul 2
    have hexp : ∀ ω, partialSum X n ω ^ 2 =
        partialSum X k ω ^ 2 + (2 * (partialSum X k ω * R ω) + R ω ^ 2) := by
      intro ω; rw [partialSum_add_block X hkn ω]; ring
    simp_rw [hexp]
    rw [integral_add (hS k).integrable_sq.integrableOn hg.integrableOn,
      integral_add hg2.integrableOn hR2.integrableOn, integral_const_mul,
      hcross, mul_zero, zero_add, hR2_int]
    have hmu_nonneg : 0 ≤ μ.real (Ak k) := ENNReal.toReal_nonneg
    nlinarith
  -- Sum over k ∈ range (n + 1)
  have hA_int : ∫ ω in A, partialSum X n ω ^ 2 ∂μ ≤ ((ε + c) ^ 2 + V) * μ.real A := by
    rw [hA_union]
    rw [integral_biUnion_finset (Finset.range (n + 1)) (fun k _ ↦ hAk_meas k) hAk_disj
      (fun k _ ↦ (hS n).integrable_sq.integrableOn)]
    have hmeas_union : μ.real (⋃ k ∈ Finset.range (n + 1), Ak k) =
        ∑ k ∈ Finset.range (n + 1), μ.real (Ak k) := by
      simp only [Measure.real]
      rw [measure_biUnion_finset hAk_disj (fun k _ ↦ hAk_meas k),
        ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μ _)]
    rw [hmeas_union, Finset.mul_sum]
    exact Finset.sum_le_sum hAk_int
  -- On Aᶜ, |S_n| < ε ≤ ε + c, so ∫_{Aᶜ} S_n² ≤ (ε + c)² * (1 - μ.real A)
  have hAc_int : ∫ ω in Aᶜ, partialSum X n ω ^ 2 ∂μ ≤ (ε + c) ^ 2 * (1 - μ.real A) := by
    have hbound_Ac : ∀ ω ∈ Aᶜ, partialSum X n ω ^ 2 ≤ (ε + c) ^ 2 := by
      intro ω hω
      simp only [Set.mem_compl_iff, A, Set.mem_ofPred_eq, Finset.le_sup'_iff, not_exists,
        not_and, not_le] at hω
      have hSn : |partialSum X n ω| < ε := hω n (Finset.mem_range.2 (Nat.lt_succ_self n))
      rw [← sq_abs (partialSum X n ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    have hle : ∫ ω in Aᶜ, partialSum X n ω ^ 2 ∂μ ≤ ∫ _ in Aᶜ, (ε + c) ^ 2 ∂μ :=
      setIntegral_mono_on (hS n).integrable_sq.integrableOn integrableOn_const
        hA_meas.compl hbound_Ac
    have hcompl : μ.real Aᶜ = 1 - μ.real A := by
      rw [measureReal_compl hA_meas]
      simp [Measure.real]
    simpa [setIntegral_const, smul_eq_mul, mul_comm, hcompl] using hle
  -- Total variance V = ∫ S_n² = ∫_A S_n² + ∫_{Aᶜ} S_n²
  have htotal : ∫ ω, partialSum X n ω ^ 2 ∂μ = V := by
    have h0 : ∫ ω, partialSum X n ω ∂μ = 0 := by
      change ∫ ω, ∑ i ∈ Finset.range (n + 1), X i ω ∂μ = 0
      rw [integral_finsetSum _ fun i _ ↦ (hX i).integrable one_le_two]
      simp [hmean]
    have h1 := variance_of_integral_eq_zero (hS n).aemeasurable h0
    rw [hV_def, ← IndepFun.variance_sum (fun i _ ↦ hX i)
      (fun i _ j _ hij ↦ hind.indepFun hij), ← partialSum_eq, h1]
  have hsplit := integral_add_compl hA_meas (hS n).integrable_sq
  have hineq : (1 - μ.real A) * V ≤ (ε + c) ^ 2 := by
    linarith
  have hdiv : (ε + c) ^ 2 / V ≥ 1 - μ.real A := (le_div_iff₀ hvar).2 hineq
  linarith

/-! ### Truncation and Kolmogorov's three-series theorem -/

/-- Truncation of a real-valued random variable `X` at threshold `c`: equals `X ω` when
`|X ω| ≤ c` and `0` otherwise. -/
noncomputable def truncate (c : ℝ) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  if |X ω| ≤ c then X ω else 0

omit [IsProbabilityMeasure μ] in
theorem measurable_truncate (c : ℝ) {X : Ω → ℝ} (hX : Measurable X) :
    Measurable (truncate c X) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hX) measurable_const)
    hX measurable_const

omit mΩ [IsProbabilityMeasure μ] in
theorem abs_truncate_le {c : ℝ} (hc : 0 ≤ c) (X : Ω → ℝ) (ω : Ω) :
    |truncate c X ω| ≤ c := by
  unfold truncate
  split_ifs with h
  · exact h
  · simpa using hc

theorem memLp_truncate {c : ℝ} (hc : 0 ≤ c) {X : Ω → ℝ} (hX : Measurable X) :
    MemLp (truncate c X) 2 μ :=
  MemLp.of_bound (measurable_truncate c hX).aestronglyMeasurable c
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using abs_truncate_le hc X ω)

omit [IsProbabilityMeasure μ] in
theorem iIndepFun_truncate (c : ℝ) {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) :
    iIndepFun (fun i ↦ truncate c (X i)) μ := by
  have htrunc : Measurable (fun x : ℝ ↦ if |x| ≤ c then x else 0) :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const
  exact hind.comp (fun _ x ↦ if |x| ≤ c then x else 0) (fun _ ↦ htrunc)

/-- If two real sequences agree eventually, then convergence of the partial sums of one implies
convergence of the partial sums of the other. -/
private theorem tendsto_sum_range_of_eventually_eq {a b : ℕ → ℝ}
    (heq : ∃ N, ∀ n ≥ N, a n = b n)
    (hb : ∃ t : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, b i) Filter.atTop (nhds t)) :
    ∃ s : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds s) := by
  obtain ⟨N, hN⟩ := heq
  obtain ⟨t, ht⟩ := hb
  refine ⟨(∑ i ∈ Finset.range N, (a i - b i)) + t, ?_⟩
  refine (tendsto_const_nhds.add ht).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hdiff : ∑ i ∈ Finset.range n, (a i - b i) = ∑ i ∈ Finset.range N, (a i - b i) := by
    rw [← Finset.sum_range_add_sum_Ico _ hn]
    have hzero : ∑ i ∈ Finset.Ico N n, (a i - b i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ sub_eq_zero.2 (hN i (Finset.mem_Ico.1 hi).1)
    rw [hzero, add_zero]
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

/-- If `Yₙ` are independent measurable random variables on `(Ω, μ)`, then the symmetrized
variables `Zₙ(ω₁, ω₂) = Yₙ(ω₁) - Yₙ(ω₂)` are independent on `(Ω × Ω, μ.prod μ)`. -/
private theorem iIndepFun_symmetrize (Y : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) :
    iIndepFun (fun i (p : Ω × Ω) ↦ Y i p.1 - Y i p.2) (μ.prod μ) := by
  let W : ℕ → (Ω × Ω) → ℝ × ℝ := fun i p ↦ (Y i p.1, Y i p.2)
  have hWmeas : ∀ i, Measurable (W i) := fun i ↦
    ((hmeas i).comp measurable_fst).prodMk ((hmeas i).comp measurable_snd)
  let rect : Set (Set (ℝ × ℝ)) :=
    Set.image2 (fun A B : Set ℝ ↦ A ×ˢ B) {A | MeasurableSet A} {B | MeasurableSet B}
  let π : ℕ → Set (Set (Ω × Ω)) := fun i ↦ Set.preimage (W i) '' rect
  have hpi : ∀ i, IsPiSystem (π i) := by
    intro i U hU V hV _
    rcases hU with ⟨R₁, ⟨A₁, hA₁, B₁, hB₁, rfl⟩, rfl⟩
    rcases hV with ⟨R₂, ⟨A₂, hA₂, B₂, hB₂, rfl⟩, rfl⟩
    simp only [Set.mem_ofPred_eq] at hA₁ hB₁ hA₂ hB₂
    refine ⟨(A₁ ∩ A₂) ×ˢ (B₁ ∩ B₂),
      ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ ∩ B₂, hB₁.inter hB₂, rfl⟩, ?_⟩
    ext p
    simp [W, Set.mem_prod, and_assoc, and_left_comm]
  have hgen : ∀ i, MeasurableSpace.comap (W i) inferInstance =
      MeasurableSpace.generateFrom (π i) := by
    intro i
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
  have hind_sets : iIndepSets π (μ.prod μ) := by
    rw [iIndepSets_iff]
    intro s f hf
    classical
    have hex : ∀ i, ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧
        (i ∈ s → f i = (W i) ⁻¹' (A ×ˢ B)) := by
      intro i
      by_cases hi : i ∈ s
      · rcases hf i hi with ⟨R, ⟨A, hA, B, hB, rfl⟩, hfi⟩
        exact ⟨A, B, hA, hB, fun _ ↦ hfi.symm⟩
      · exact ⟨Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ,
          fun h ↦ absurd h hi⟩
    choose A B hA hB hAB using hex
    have hpre : ∀ i, (W i) ⁻¹' (A i ×ˢ B i) = ((Y i) ⁻¹' (A i)) ×ˢ ((Y i) ⁻¹' (B i)) := by
      intro i; ext ⟨ω₁, ω₂⟩; simp [W]
    have hinter : (⋂ i ∈ s, f i) =
        (⋂ i ∈ s, (Y i) ⁻¹' (A i)) ×ˢ (⋂ i ∈ s, (Y i) ⁻¹' (B i)) := by
      ext ⟨ω₁, ω₂⟩
      simp only [Set.mem_iInter, Set.mem_prod, Set.mem_preimage]
      constructor
      · intro h
        exact ⟨fun i hi ↦ by have := h i hi; rw [hAB i hi, hpre i] at this; exact this.1,
          fun i hi ↦ by have := h i hi; rw [hAB i hi, hpre i] at this; exact this.2⟩
      · intro ⟨h1, h2⟩ i hi
        rw [hAB i hi, hpre i]
        exact ⟨h1 i hi, h2 i hi⟩
    rw [hinter, Measure.prod_prod,
      hind.measure_inter_preimage_eq_mul s (fun i _ ↦ hA i),
      hind.measure_inter_preimage_eq_mul s (fun i _ ↦ hB i),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hAB i hi, hpre i, Measure.prod_prod]
  have hWind : iIndepFun W (μ.prod μ) :=
    (iIndepFun_iff_iIndep _ _ _).2
      (hind_sets.iIndep (fun i ↦ (hWmeas i).comap_le) π hpi hgen)
  exact hWind.comp (fun _ (q : ℝ × ℝ) ↦ q.1 - q.2) (fun _ ↦ measurable_fst.sub measurable_snd)

/-- **Kolmogorov's three-series theorem (sufficiency)**: if `Xₙ` are independent measurable random
variables and for some `c > 0`, the tail probabilities `∑ P(|Xₙ| > c)`, the truncated expectations
`∑ E[Xₙ · 1_{|Xₙ| ≤ c}]`, and the truncated variances `∑ Var(Xₙ · 1_{|Xₙ| ≤ c})` all converge,
then the partial sums `∑_{i < n} Xᵢ` converge almost surely. -/
theorem three_series_sufficient (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) {c : ℝ} (hc : 0 < c)
    (h1 : ∑' n, μ {ω | c < |X n ω|} < ⊤)
    (h2 : ∃ m : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ∫ ω, truncate c (X i) ω ∂μ)
      Filter.atTop (nhds m))
    (h3 : Summable (fun n ↦ variance (truncate c (X n)) μ)) :
    ∀ᵐ ω ∂μ, ∃ s : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, X i ω)
      Filter.atTop (nhds s) := by
  have hbc : μ (Filter.limsup (fun n ↦ {ω | c < |X n ω|}) Filter.atTop) = 0 :=
    MeasureTheory.measure_limsup_atTop_eq_zero h1.ne
  have hev : ∀ᵐ ω ∂μ, ∃ N, ∀ n ≥ N, X n ω = truncate c (X n) ω := by
    have hnot : ∀ᵐ ω ∂μ, ω ∉ Filter.limsup (fun n ↦ {ω | c < |X n ω|}) Filter.atTop := by
      rw [Filter.Eventually, mem_ae_iff]
      simpa [Set.compl_ofPred] using hbc
    filter_upwards [hnot] with ω hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq, not_forall, not_exists, not_lt] at hω
    obtain ⟨N, hN⟩ := hω
    refine ⟨N, fun n hn ↦ ?_⟩
    simp [truncate, hN n hn]
  have hYconv := one_series_theorem_of_summable_variance (fun n ↦ truncate c (X n))
    (fun n ↦ measurable_truncate c (hmeas n))
    (fun n ↦ memLp_truncate hc.le (hmeas n))
    (iIndepFun_truncate c hind) h2 h3
  filter_upwards [hev, hYconv] with ω hω_eq hω_conv
  exact tendsto_sum_range_of_eventually_eq hω_eq hω_conv

/-- **Kolmogorov's three-series theorem (necessity)**: if `Xₙ` are independent measurable random
variables whose partial sums `∑_{i < n} Xᵢ` converge almost surely, then for every threshold
`c > 0`, all three series converge:
(i) `∑ P(|Xₙ| > c) < ∞`,
(ii) `∑ E[truncate c (Xₙ)]` converges, and
(iii) `∑ Var(truncate c (Xₙ)) < ∞`. -/
theorem three_series_necessary (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ)
    (hconv : ∀ᵐ ω ∂μ, ∃ s : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, X i ω)
      Filter.atTop (nhds s))
    {c : ℝ} (hc : 0 < c) :
    (∑' n, μ {ω | c < |X n ω|} < ⊤) ∧
    (∃ m : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ∫ ω, truncate c (X i) ω ∂μ)
      Filter.atTop (nhds m)) ∧
    Summable (fun n ↦ variance (truncate c (X n)) μ) := by
  -- Step (i): ∑' n, μ {ω | c < |X n ω|} < ⊤ via the second Borel–Cantelli lemma
  let E : ℕ → Set Ω := fun n ↦ {ω | c < |X n ω|}
  have hEmeas : ∀ n, MeasurableSet (E n) := fun n ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hmeas n))
  have hEind : iIndepSet E μ := by
    rw [iIndepSet_iff_iIndepSets_singleton hEmeas, iIndepSets_iff]
    intro s f hf
    have hfeq : ∀ i ∈ s, f i = (X i) ⁻¹' {x : ℝ | c < |x|} := fun i hi ↦ by
      have := Set.mem_singleton_iff.1 (hf i hi)
      simpa [E] using this
    have hinter : (⋂ i ∈ s, f i) = ⋂ i ∈ s, (X i) ⁻¹' {x : ℝ | c < |x|} := by
      ext ω; simp only [Set.mem_iInter]
      exact forall₂_congr fun i hi ↦ by rw [hfeq i hi]
    rw [hinter, hind.measure_inter_preimage_eq_mul s (fun _ _ ↦
      measurableSet_lt measurable_const continuous_abs.measurable)]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [hfeq i hi]
  have hlimsup_zero : μ (Filter.limsup E Filter.atTop) = 0 := by
    have hsub : Filter.limsup E Filter.atTop ⊆
        {ω | ¬ ∃ s : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, X i ω)
          Filter.atTop (nhds s)} := by
      intro ω hω ⟨s, hs⟩
      -- If ∑ X i ω converges, then X n ω → 0, contradicting c < |X n ω| infinitely often
      have hsucc : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), X i ω)
          Filter.atTop (nhds s) :=
        hs.comp (Filter.tendsto_add_atTop_nat 1)
      have hX0 : Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds 0) := by
        have hsub' := hsucc.sub hs
        rw [sub_self] at hsub'
        refine hsub'.congr fun n ↦ ?_
        rw [Finset.sum_range_succ]
        ring
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hX0) c hc
      rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_ofPred_eq, E] at hω
      obtain ⟨n, hn, hcn⟩ := hω N
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero] at hlt
      linarith
    exact measure_mono_null hsub (by rwa [Filter.Eventually, mem_ae_iff] at hconv)
  have h1 : ∑' n, μ (E n) < ⊤ := by
    by_contra hnot
    have htop : ∑' n, μ (E n) = ⊤ := eq_top_iff.2 (le_of_not_gt hnot)
    have hone : μ (Filter.limsup E Filter.atTop) = 1 :=
      ProbabilityTheory.measure_limsup_eq_one hEmeas hEind htop
    rw [hlimsup_zero] at hone
    exact zero_ne_one hone
  -- Truncated variables Yₙ = truncate c (Xₙ) converge almost surely
  let Y : ℕ → Ω → ℝ := fun n ↦ truncate c (X n)
  have hYmeas : ∀ n, Measurable (Y n) := fun n ↦ measurable_truncate c (hmeas n)
  have hYLp : ∀ n, MemLp (Y n) 2 μ := fun n ↦ memLp_truncate hc.le (hmeas n)
  have hYind : iIndepFun Y μ := iIndepFun_truncate c hind
  have hYconv : ∀ᵐ ω ∂μ, ∃ s : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Y i ω)
      Filter.atTop (nhds s) := by
    have hnot : ∀ᵐ ω ∂μ, ω ∉ Filter.limsup E Filter.atTop := by
      rw [Filter.Eventually, mem_ae_iff]
      simpa [Set.compl_ofPred] using hlimsup_zero
    filter_upwards [hnot, hconv] with ω hω_not hω_conv
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω_not
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq, E, not_forall, not_exists, not_lt] at hω_not
    obtain ⟨N, hN⟩ := hω_not
    exact tendsto_sum_range_of_eventually_eq
      ⟨N, fun n hn ↦ by simp [Y, truncate, hN n hn]⟩ hω_conv
  -- Step (iii): Summable (fun n ↦ variance (Y n) μ) via symmetrization and reverse maximal ineq
  let Z : ℕ → (Ω × Ω) → ℝ := fun n p ↦ Y n p.1 - Y n p.2
  have hZmeas : ∀ n, Measurable (Z n) := fun n ↦
    ((hYmeas n).comp measurable_fst).sub ((hYmeas n).comp measurable_snd)
  have hZbound : ∀ n p, |Z n p| ≤ 2 * c := fun n p ↦ by
    have h1 := abs_truncate_le hc.le (X n) p.1
    have h2 := abs_truncate_le hc.le (X n) p.2
    have htri := abs_sub (Y n p.1) (Y n p.2)
    linarith
  have hZmean : ∀ n, ∫ p, Z n p ∂(μ.prod μ) = 0 := by
    intro n
    have hint1 : Integrable (fun p : Ω × Ω ↦ Y n p.1) (μ.prod μ) :=
      ((hYLp n).integrable one_le_two).comp_fst μ
    have hint2 : Integrable (fun p : Ω × Ω ↦ Y n p.2) (μ.prod μ) :=
      ((hYLp n).integrable one_le_two).comp_snd μ
    rw [integral_sub hint1 hint2]
    have h1' : ∫ p : Ω × Ω, Y n p.1 ∂(μ.prod μ) = ∫ ω, Y n ω ∂μ := by
      rw [integral_prod _ hint1]; simp [integral_const]
    have h2' : ∫ p : Ω × Ω, Y n p.2 ∂(μ.prod μ) = ∫ ω, Y n ω ∂μ := by
      rw [integral_prod _ hint2]; simp [integral_const]
    rw [h1', h2', sub_self]
  have hZind : iIndepFun Z (μ.prod μ) := iIndepFun_symmetrize Y hYmeas hYind
  have hZvar : ∀ n, variance (Z n) (μ.prod μ) = 2 * variance (Y n) μ := by
    intro n
    have hfst : (μ.prod μ).map Prod.fst = μ := by simp [Measure.map_fst_prod]
    have hsnd : (μ.prod μ).map Prod.snd = μ := by simp [Measure.map_snd_prod]
    have hLp1 : MemLp (fun p : Ω × Ω ↦ Y n p.1) 2 (μ.prod μ) :=
      MemLp.of_bound ((hYmeas n).comp measurable_fst).aestronglyMeasurable c
        (Filter.Eventually.of_forall fun p ↦ by
          simpa [Real.norm_eq_abs] using abs_truncate_le hc.le (X n) p.1)
    have hLp2 : MemLp (fun p : Ω × Ω ↦ -Y n p.2) 2 (μ.prod μ) :=
      MemLp.of_bound ((hYmeas n).neg.comp measurable_snd).aestronglyMeasurable c
        (Filter.Eventually.of_forall fun p ↦ by
          simpa [Real.norm_eq_abs] using abs_truncate_le hc.le (X n) p.2)
    have hind_p : IndepFun (fun p : Ω × Ω ↦ Y n p.1) (fun p : Ω × Ω ↦ -Y n p.2) (μ.prod μ) :=
      indepFun_prod (hYmeas n) (hYmeas n).neg
    have hZeq : Z n = (fun p : Ω × Ω ↦ Y n p.1) + (fun p : Ω × Ω ↦ -Y n p.2) := by
      funext p; simp [Z, sub_eq_add_neg]
    rw [hZeq, hind_p.variance_add hLp1 hLp2]
    have hv1 : variance (fun p : Ω × Ω ↦ Y n p.1) (μ.prod μ) = variance (Y n) μ := by
      change variance (Y n ∘ Prod.fst) (μ.prod μ) = variance (Y n) μ
      rw [← variance_map (by rw [hfst]; exact (hYmeas n).aemeasurable) measurable_fst.aemeasurable,
        hfst]
    have hv2 : variance (fun p : Ω × Ω ↦ -Y n p.2) (μ.prod μ) = variance (Y n) μ := by
      change variance (-(Y n ∘ Prod.snd)) (μ.prod μ) = variance (Y n) μ
      rw [variance_neg,
        ← variance_map (by rw [hsnd]; exact (hYmeas n).aemeasurable) measurable_snd.aemeasurable,
        hsnd]
    rw [hv1, hv2]; ring
  have hZconv : ∀ᵐ p ∂(μ.prod μ), ∃ s : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Z i p)
      Filter.atTop (nhds s) := by
    have h1' : ∀ᵐ p ∂(μ.prod μ), ∃ s : ℝ,
        Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Y i p.1) Filter.atTop (nhds s) :=
      Measure.quasiMeasurePreserving_fst.ae hYconv
    have h2' : ∀ᵐ p ∂(μ.prod μ), ∃ s : ℝ,
        Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Y i p.2) Filter.atTop (nhds s) :=
      Measure.quasiMeasurePreserving_snd.ae hYconv
    filter_upwards [h1', h2'] with p ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    refine ⟨s₁ - s₂, ?_⟩
    have hrew : (fun n ↦ ∑ i ∈ Finset.range n, Z i p) =
        fun n ↦ (∑ i ∈ Finset.range n, Y i p.1) - (∑ i ∈ Finset.range n, Y i p.2) := by
      funext n; simp [Z, Finset.sum_sub_distrib]
    rw [hrew]
    exact hs₁.sub hs₂
  -- From a.s. convergence of ∑ Zₙ, find M : ℕ with P(sup_k |S_k(Z)| ≥ M) ≤ 1/2
  let D : ℕ → Set (Ω × Ω) := fun M ↦ {p | ∃ k : ℕ, (M : ℝ) ≤ |partialSum Z k p|}
  have hDmeas : ∀ M, MeasurableSet (D M) := by
    intro M
    have heq : D M = ⋃ k : ℕ, {p | (M : ℝ) ≤ |partialSum Z k p|} := by
      ext p; simp [D]
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦ measurableSet_le measurable_const ?_
    exact continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ hZmeas i)
  have hDanti : Antitone D := by
    intro M₁ M₂ hM p ⟨k, hk⟩
    exact ⟨k, le_trans (by exact_mod_cast hM) hk⟩
  have hDinter_zero : (μ.prod μ) (⋂ M : ℕ, D M) = 0 := by
    have hsub : (⋂ M : ℕ, D M) ⊆
        {p | ¬ ∃ s : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Z i p)
          Filter.atTop (nhds s)} := by
      intro p hp ⟨s, hs⟩
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hs) 1 one_pos
      let B : ℝ := max (|s| + 1)
        ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ |partialSum Z k p|))
      obtain ⟨M, hM⟩ := exists_nat_gt B
      have hpM := Set.mem_iInter.1 hp M
      obtain ⟨k, hk⟩ := hpM
      have hle_B : |partialSum Z k p| ≤ B := by
        by_cases hkN : k ≤ N
        · exact le_trans
            (Finset.le_sup' (f := fun j ↦ |partialSum Z j p|)
              (Finset.mem_range.2 (by omega)))
            (le_max_right _ _)
        · have hdist := hN (k + 1) (by omega)
          rw [Real.dist_eq] at hdist
          have htri : |partialSum Z k p| ≤ |partialSum Z k p - s| + |s| := by
            simpa [sub_add_cancel] using abs_add_le (partialSum Z k p - s) s
          have hps : partialSum Z k p = ∑ i ∈ Finset.range (k + 1), Z i p := rfl
          rw [hps] at htri ⊢
          exact le_trans (by linarith) (le_max_left _ _)
      linarith
    exact measure_mono_null hsub (by rwa [Filter.Eventually, mem_ae_iff] at hZconv)
  have hDtend : Filter.Tendsto (fun M : ℕ ↦ (μ.prod μ).real (D M)) Filter.atTop (nhds 0) := by
    have h1' := MeasureTheory.tendsto_measure_iInter_atTop
      (fun M ↦ (hDmeas M).nullMeasurableSet) hDanti ⟨0, measure_ne_top (μ.prod μ) _⟩
    rw [hDinter_zero] at h1'
    have h2' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1'
    simpa [Measure.real, Function.comp_def] using h2'
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hDtend) (1 / 2) (by norm_num)
  have hM_half : (μ.prod μ).real (D M) ≤ 1 / 2 := by
    have hlt := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt
    exact le_of_lt hlt
  -- Apply reverse_maximal_inequality to Z to bound partial sums of variance (Y i)
  have hvar_bound : ∀ n : ℕ, ∑ i ∈ Finset.range n, variance (Y i) μ ≤ ((M : ℝ) + 2 * c) ^ 2 := by
    intro n
    cases n with
    | zero => simp; positivity
    | succ m =>
      set V : ℝ := ∑ i ∈ Finset.range (m + 1), variance (Z i) (μ.prod μ) with hV_def
      have hV_eq : V = 2 * ∑ i ∈ Finset.range (m + 1), variance (Y i) μ := by
        rw [hV_def]
        simp_rw [hZvar]
        rw [← Finset.mul_sum]
      have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ variance_nonneg _ _
      rcases hV_nonneg.eq_or_lt with hV0 | hVpos
      · have : ∑ i ∈ Finset.range (m + 1), variance (Y i) μ = 0 := by linarith
        rw [this]; positivity
      · have hrev := reverse_maximal_inequality Z hZmeas hZmean hZind (by positivity : 0 ≤ 2 * c)
          hZbound m (Nat.cast_nonneg M) hVpos
        have hsub_DM :
            {p | (M : ℝ) ≤ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
              (fun k ↦ |partialSum Z k p|)} ⊆ D M := by
          intro p hp
          simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff] at hp
          obtain ⟨k, _, hk⟩ := hp
          exact ⟨k, hk⟩
        have hprob_le : (μ.prod μ).real
            {p | (M : ℝ) ≤ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
              (fun k ↦ |partialSum Z k p|)} ≤ 1 / 2 :=
          le_trans (measureReal_mono hsub_DM) hM_half
        have hdiv : 1 / 2 ≤ ((M : ℝ) + 2 * c) ^ 2 / V := by linarith
        have hV_le : V ≤ 2 * ((M : ℝ) + 2 * c) ^ 2 := by
          have := (le_div_iff₀ hVpos).1 hdiv
          linarith
        linarith
  have h3 : Summable (fun n ↦ variance (Y n) μ) :=
    summable_of_sum_range_le (fun n ↦ variance_nonneg _ _) hvar_bound
  -- Step (ii): convergence of ∑ E[Yₙ] by subtracting ∑ (Yₙ - E[Yₙ]) from ∑ Yₙ
  let U : ℕ → Ω → ℝ := fun n ω ↦ Y n ω - ∫ ω', Y n ω' ∂μ
  have hUmeas : ∀ n, Measurable (U n) := fun n ↦ (hYmeas n).sub measurable_const
  have hULp : ∀ n, MemLp (U n) 2 μ := fun n ↦ (hYLp n).sub (memLp_const _)
  have hUmean : ∀ n, ∫ ω, U n ω ∂μ = 0 := by
    intro n
    simp only [U]
    rw [integral_sub ((hYLp n).integrable one_le_two) (integrable_const _), integral_const]
    simp
  have hUind : iIndepFun U μ :=
    hYind.comp (fun n x ↦ x - ∫ ω', Y n ω' ∂μ) (fun _ ↦ measurable_id.sub measurable_const)
  have hUsum : Summable (fun n ↦ ∫ ω, U n ω ^ 2 ∂μ) := by
    have heq : (fun n ↦ ∫ ω, U n ω ^ 2 ∂μ) = fun n ↦ variance (Y n) μ := by
      funext n
      exact (variance_eq_integral (hYLp n).aemeasurable).symm
    rw [heq]
    exact h3
  have hUconv := one_series_theorem U hUmeas hULp hUmean hUind hUsum
  have hboth : ∀ᵐ ω ∂μ,
      (∃ s : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Y i ω) Filter.atTop (nhds s)) ∧
      (∃ t : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, U i ω) Filter.atTop (nhds t)) := by
    filter_upwards [hYconv, hUconv] with ω h1' h2'
    exact ⟨h1', h2'⟩
  obtain ⟨ω₀, ⟨s, hs⟩, ⟨t, ht⟩⟩ := hboth.exists
  have h2 : ∃ m : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ∫ ω, Y i ω ∂μ)
      Filter.atTop (nhds m) := by
    refine ⟨s - t, ?_⟩
    have hrew : (fun n ↦ ∑ i ∈ Finset.range n, ∫ ω, Y i ω ∂μ) =
        fun n ↦ (∑ i ∈ Finset.range n, Y i ω₀) - (∑ i ∈ Finset.range n, U i ω₀) := by
      funext n
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [U]
    rw [hrew]
    exact hs.sub ht
  exact ⟨h1, h2, h3⟩

/-- **Kolmogorov's three-series theorem**: for independent measurable random variables `Xₙ` and
any threshold `c > 0`, the partial sums `∑_{i < n} Xᵢ` converge almost surely if and only if
(i) `∑ P(|Xₙ| > c) < ∞`,
(ii) the series of truncated expectations `∑ E[truncate c (Xₙ)]` converges, and
(iii) the series of truncated variances `∑ Var(truncate c (Xₙ))` converges. -/
theorem three_series_theorem (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) {c : ℝ} (hc : 0 < c) :
    (∀ᵐ ω ∂μ, ∃ s : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, X i ω)
      Filter.atTop (nhds s)) ↔
      (∑' n, μ {ω | c < |X n ω|} < ⊤) ∧
      (∃ m : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ∫ ω, truncate c (X i) ω ∂μ)
        Filter.atTop (nhds m)) ∧
      Summable (fun n ↦ variance (truncate c (X n)) μ) :=
  ⟨fun hconv ↦ three_series_necessary X hmeas hind hconv hc,
    fun ⟨h1, h2, h3⟩ ↦ three_series_sufficient X hmeas hind hc h1 h2 h3⟩

end SovietLean.Kolmogorov1928
