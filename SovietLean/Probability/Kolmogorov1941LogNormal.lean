module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Kolmogorov (1941), *On the logarithmically normal law of distribution of particle sizes
under grinding*

Entry: `entries/probability/1941-kolmogorov-lognormal-grinding/`.

**The question.** Crushed rock, ore and sand show particle sizes whose *logarithms* are close
to normally distributed (data collected by N. K. Razumovsky, 1940). Kolmogorov explains why:
if particles break repeatedly, and each break shrinks a particle by a random factor whose law
does not depend on the particle's size, then sizes become asymptotically log-normal.

**Lineage mechanism.** Along one line of descent, after `n` breaks a particle has size
`rₙ = r₀ · k₁ ⋯ kₙ` with independent, identically distributed ratios `kᵢ ∈ (0, 1]`. Taking
logarithms turns the product into a sum, `log(rₙ/r₀) = log k₁ + ⋯ + log kₙ`, and the central
limit theorem makes the sum asymptotically normal.

* `log_size`, `log_size_mean`, `log_size_variance`: the log-size is a sum of i.i.d. terms, so
  its mean and variance grow linearly in `n`.
* `lognormal_limit`: `(log rₙ - n·m)/√n` converges in distribution to `N(0, v)`, where
  `m = E[log k]` and `v = Var[log k]`.

**Population statement (Kolmogorov's 1941 branching breakage model).** Kolmogorov's note works
with the whole population of particles in discrete time `t = 0, 1, 2, …`: at each step, every
existing particle of size `r > 0` independently splits into a random collection of fragments
whose relative sizes `k > 0` have expected-count (intensity) measure `Q` independent of `r`
(self-similarity). Letting `N(r, t)` be the expected number of particles of size `≤ r` at step
`t`, and `N(t)` the total expected number of particles at step `t`:

* `expectedCountLE_succ`, `logCountMeasure_Iic_succ`: `N(r, t + 1) = ∫ N(r / k, t) dQ(k)`, and
  in log-size coordinates `T(x, t) = N(eˣ, t)` satisfies `T(x, t + 1) = ∫ T(x - u, t) dQ̃(u)`.
* `totalExpectedCount_eq`: the total expected particle count grows exponentially,
  `N(t) = N(0) · Q(ℝ)^t`.
* `spine_identity`, `spine_random_walk_identity`: the normalized expected log-size distribution
  `N(eˣ, t) / N(t)` equals the cumulative distribution function of `μ₀ ∗ ν^{*t}`, where
  `μ₀` is the normalized initial log-size law and `ν = Q̃ / Q(ℝ)` is the normalized single-step
  log-size probability law — equivalently, the CDF of `X₀ + ∑_{j=0}^{t-1} ξⱼ` for `X₀ ~ μ₀`
  and i.i.d. `ξⱼ ~ ν` independent of `X₀`.
* `expectedPopMeasure_stepPop`, `expectedPopMeasure_popDist`: a concrete discrete-time
  multiplicative branching fragmentation process on `PMF (List ℝ)` in which each particle in a
  finite population independently produces scaled daughters according to an offspring distribution
  `offspring : PMF (List ℝ)`; its expected particle-count measure satisfies Kolmogorov's exact
  multiplicative convolution recurrence.
* `population_lognormal_limit`, `population_lognormal_limit_single_particle`,
  `branching_population_lognormal_limit`: for any finite nonzero initial size distribution `Λ₀`
  and step intensity `Q` supported on `(0, ∞)` with finite nonzero log-size variance `B > 0`
  and mean `A`,
  `N(exp(A·t + x·√(B·t)), t) / N(t) → Φ(x) = (√(2π))⁻¹ ∫_{-∞}^x exp(-u²/2) du`
  as `t → ∞` for every `x : ℝ`.

The lineage CLT uses Mathlib's `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`;
the population limit theorem uses Mathlib's characteristic-function CLT lemma
`ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow`, Lévy's convergence theorem
(`MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun`), and the Portmanteau theorem
(`MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace SovietLean.Kolmogorov1941

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Size after `n` breaks, in units of the initial size: `rₙ = k₀ ⋯ k_{n-1}`. -/
noncomputable def size (k : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∏ i ∈ range n, k i ω

omit [MeasurableSpace Ω] in
/-- The logarithm turns the product of ratios into a sum. -/
theorem log_size (k : ℕ → Ω → ℝ) (hpos : ∀ i ω, 0 < k i ω) (n : ℕ) (ω : Ω) :
    Real.log (size k n ω) = ∑ i ∈ range n, Real.log (k i ω) :=
  Real.log_prod (fun i _ ↦ (hpos i ω).ne')

/-- **Mean of the log-size grows linearly**: `E[log rₙ] = n · E[log k]`. -/
theorem log_size_mean (k : ℕ → Ω → ℝ) (hpos : ∀ i ω, 0 < k i ω)
    (hident : ∀ i, IdentDistrib (k i) (k 0) P P)
    (hint : Integrable (fun ω ↦ Real.log (k 0 ω)) P) (n : ℕ) :
    ∫ ω, Real.log (size k n ω) ∂P = n * ∫ ω, Real.log (k 0 ω) ∂P := by
  have hid : ∀ i, IdentDistrib (fun ω ↦ Real.log (k i ω)) (fun ω ↦ Real.log (k 0 ω)) P P :=
    fun i ↦ (hident i).comp Real.measurable_log
  simp_rw [log_size k hpos]
  rw [integral_finsetSum _ fun i _ ↦ (hid i).integrable_iff.2 hint]
  simp [fun i ↦ (hid i).integral_eq]

/-- **Variance of the log-size grows linearly**: `Var[log rₙ] = n · Var[log k]`. -/
theorem log_size_variance (k : ℕ → Ω → ℝ) (hpos : ∀ i ω, 0 < k i ω)
    (hind : iIndepFun k P) (hident : ∀ i, IdentDistrib (k i) (k 0) P P)
    (hL2 : MemLp (fun ω ↦ Real.log (k 0 ω)) 2 P) (n : ℕ) :
    Var[fun ω ↦ Real.log (size k n ω); P] = n * Var[fun ω ↦ Real.log (k 0 ω); P] := by
  have hid : ∀ i, IdentDistrib (fun ω ↦ Real.log (k i ω)) (fun ω ↦ Real.log (k 0 ω)) P P :=
    fun i ↦ (hident i).comp Real.measurable_log
  have hind' : iIndepFun (fun i ω ↦ Real.log (k i ω)) P :=
    hind.comp (fun _ x ↦ Real.log x) (fun _ ↦ Real.measurable_log)
  have heq : (fun ω ↦ Real.log (size k n ω)) = ∑ i ∈ range n, fun ω ↦ Real.log (k i ω) := by
    funext ω; simp [log_size k hpos, Finset.sum_apply]
  rw [heq, IndepFun.variance_sum (fun i _ ↦ (hid i).memLp_iff.2 hL2)
    (fun i _ j _ hij ↦ hind'.indepFun hij)]
  simp [fun i ↦ (hid i).variance_eq]

/-- **Kolmogorov's log-normal law** (lineage form). If a particle breaks repeatedly by
independent, identically distributed ratios `kᵢ > 0` with `log kᵢ` square-integrable, then
`(log rₙ - n·E[log k]) / √n` converges in distribution to a centred normal law with variance
`Var[log k]`. -/
theorem lognormal_limit [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
    (k : ℕ → Ω → ℝ) (hpos : ∀ i ω, 0 < k i ω)
    (hind : iIndepFun k P) (hident : ∀ i, IdentDistrib (k i) (k 0) P P)
    (hL2 : MemLp (fun ω ↦ Real.log (k 0 ω)) 2 P)
    (hY : HasLaw Y (gaussianReal 0 Var[fun ω ↦ Real.log (k 0 ω); P].toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√n)⁻¹ * (Real.log (size k n ω) - n * ∫ ω, Real.log (k 0 ω) ∂P))
      atTop Y (fun _ ↦ P) P' := by
  have hid : ∀ i, IdentDistrib (fun ω ↦ Real.log (k i ω)) (fun ω ↦ Real.log (k 0 ω)) P P :=
    fun i ↦ (hident i).comp Real.measurable_log
  have hind' : iIndepFun (fun i ω ↦ Real.log (k i ω)) P :=
    hind.comp (fun _ x ↦ Real.log x) (fun _ ↦ Real.measurable_log)
  simp_rw [log_size k hpos]
  exact tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i ω ↦ Real.log (k i ω)) hY hL2
    hind' hid

section PopulationModel

open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Part 1: Expected-count breakage dynamics and the spine / many-to-one identity -/

/-- Expected particle-size count measure at step `t` in Kolmogorov's discrete-time breakage
process, starting from initial expected count measure `Λ₀` with single-step relative-size
intensity measure `Q`: `Λ_{t+1} = Λ_t ∗ₘ Q`. -/
noncomputable def sizeCountMeasure (Λ₀ Q : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Λ₀
  | t + 1 => sizeCountMeasure Λ₀ Q t ∗ₘ Q

/-- Kolmogorov's `N(r, t)`: expected number of particles at step `t` of size `≤ r`. -/
noncomputable def expectedCountLE (Λ₀ Q : Measure ℝ) (r : ℝ) (t : ℕ) : ℝ :=
  (sizeCountMeasure Λ₀ Q t).real (Set.Iic r)

/-- Kolmogorov's `N(t)`: total expected number of particles at step `t`. -/
noncomputable def totalExpectedCount (Λ₀ Q : Measure ℝ) (t : ℕ) : ℝ :=
  (sizeCountMeasure Λ₀ Q t).real Set.univ

/-- Expected log-size count measure at step `t`: `Λlog_{t+1} = Λlog_t ∗ Qlog`. -/
noncomputable def logCountMeasure (Λlog₀ Qlog : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Λlog₀
  | t + 1 => logCountMeasure Λlog₀ Qlog t ∗ Qlog

/-- The `t`-fold additive convolution power `ν^{*t}` of a measure `ν` on `ℝ`, with `ν^{*0} = δ₀`. -/
noncomputable def convPow (ν : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | t + 1 => convPow ν t ∗ ν

/-- Normalize a measure `μ` on `ℝ` by its total mass: `(μ univ)⁻¹ • μ`. When `μ` is finite and
nonzero, this is a probability measure. -/
noncomputable def normalizeMeasure (μ : Measure ℝ) : Measure ℝ :=
  (μ Set.univ)⁻¹ • μ

/-- Mean log-size increment per step: `A = ∫ u dν(u)` where `ν = normalizeMeasure (Q.map log)`. -/
noncomputable def logStepMean (Q : Measure ℝ) : ℝ :=
  ∫ u, u ∂(normalizeMeasure (Q.map Real.log))

/-- Variance of the log-size increment per step: `B = ∫ (u - A)² dν(u)` where
`ν = normalizeMeasure (Q.map log)` and `A = logStepMean Q`. -/
noncomputable def logStepVar (Q : Measure ℝ) : ℝ :=
  ∫ u, (u - logStepMean Q) ^ 2 ∂(normalizeMeasure (Q.map Real.log))

/-- Standard normal cumulative distribution function `Φ(x) = (gaussianReal 0 1).real (-∞, x]`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Iic x)

/-- Explicit integral formula for the standard normal CDF:
`Φ(x) = ∫ u in (-∞, x], (√(2π))⁻¹ * exp(-u² / 2)`. -/
theorem stdNormalCDF_eq_integral (x : ℝ) :
    stdNormalCDF x = ∫ u in Set.Iic x, (√(2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := by
  rw [stdNormalCDF, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic x),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      fun u _ ↦ gaussianPDFReal_nonneg 0 1 u)]
  refine setIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
  simp [gaussianPDFReal]

instance isFiniteMeasure_sizeCountMeasure (Λ₀ Q : Measure ℝ)
    [IsFiniteMeasure Λ₀] [IsFiniteMeasure Q] :
    ∀ t, IsFiniteMeasure (sizeCountMeasure Λ₀ Q t)
  | 0 => ‹IsFiniteMeasure Λ₀›
  | t + 1 => by
      have := isFiniteMeasure_sizeCountMeasure Λ₀ Q t
      change IsFiniteMeasure (sizeCountMeasure Λ₀ Q t ∗ₘ Q)
      infer_instance

instance isFiniteMeasure_logCountMeasure (Λlog₀ Qlog : Measure ℝ)
    [IsFiniteMeasure Λlog₀] [IsFiniteMeasure Qlog] :
    ∀ t, IsFiniteMeasure (logCountMeasure Λlog₀ Qlog t)
  | 0 => ‹IsFiniteMeasure Λlog₀›
  | t + 1 => by
      have := isFiniteMeasure_logCountMeasure Λlog₀ Qlog t
      change IsFiniteMeasure (logCountMeasure Λlog₀ Qlog t ∗ Qlog)
      infer_instance

instance isProbabilityMeasure_convPow (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∀ t, IsProbabilityMeasure (convPow ν t)
  | 0 => by change IsProbabilityMeasure (Measure.dirac 0); infer_instance
  | t + 1 => by
      have := isProbabilityMeasure_convPow ν t
      change IsProbabilityMeasure (convPow ν t ∗ ν)
      infer_instance

lemma isProbabilityMeasure_normalizeMeasure (μ : Measure ℝ)
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    IsProbabilityMeasure (normalizeMeasure μ) := by
  constructor
  rw [normalizeMeasure, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ Set.univ)]

lemma ae_pos_of_Iic_zero {μ : Measure ℝ} (hμ : μ (Set.Iic 0) = 0) :
    ∀ᵐ x ∂μ, 0 < x := by
  have hset : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp [not_lt]
  rw [ae_iff, hset, hμ]

lemma map_log_ne_zero {μ : Measure ℝ} (hμ : μ ≠ 0) : μ.map Real.log ≠ 0 := by
  intro h
  have h0 : (μ.map Real.log) Set.univ = 0 := by rw [h]; rfl
  rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ] at h0
  exact hμ (Measure.measure_univ_eq_zero.mp h0)

lemma mconv_univ (μ ν : Measure ℝ) [SFinite ν] :
    (μ ∗ₘ ν) Set.univ = μ Set.univ * ν Set.univ := by
  rw [Measure.mconv, Measure.map_apply measurable_mul MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod]

lemma conv_univ (μ ν : Measure ℝ) [SFinite ν] :
    (μ ∗ ν) Set.univ = μ Set.univ * ν Set.univ := by
  rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod]

lemma sizeCountMeasure_univ (Λ₀ Q : Measure ℝ) [IsFiniteMeasure Q] :
    ∀ t, (sizeCountMeasure Λ₀ Q t) Set.univ = Λ₀ Set.univ * (Q Set.univ) ^ t
  | 0 => by simp [sizeCountMeasure]
  | t + 1 => by
      rw [sizeCountMeasure, mconv_univ, sizeCountMeasure_univ Λ₀ Q t, pow_succ, mul_assoc]

/-- **Exponential growth of total expected particle count**:
`N(t) = N(0) · Q(ℝ)^t`. -/
theorem totalExpectedCount_eq (Λ₀ Q : Measure ℝ)
    [IsFiniteMeasure Λ₀] [IsFiniteMeasure Q] (t : ℕ) :
    totalExpectedCount Λ₀ Q t = Λ₀.real Set.univ * (Q.real Set.univ) ^ t := by
  rw [totalExpectedCount, measureReal_def, sizeCountMeasure_univ Λ₀ Q t,
    ENNReal.toReal_mul, ENNReal.toReal_pow]
  rfl

lemma mconv_Iic_eq_lintegral (μ Q : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure Q]
    (hQ : Q (Set.Iic 0) = 0) (r : ℝ) :
    (μ ∗ₘ Q) (Set.Iic r) = ∫⁻ k, μ (Set.Iic (r / k)) ∂Q := by
  have hQpos : ∀ᵐ k ∂Q, 0 < k := ae_pos_of_Iic_zero hQ
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (Set.Iic r).indicator (1 : ℝ → ℝ≥0∞) (p.1 * p.2)) :=
    (measurable_one.indicator measurableSet_Iic).comp measurable_mul
  rw [← lintegral_indicator_one measurableSet_Iic,
    Measure.lintegral_mconv (measurable_one.indicator measurableSet_Iic),
    lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hQpos] with k hk
  have hpre : (fun y ↦ (Set.Iic r).indicator (1 : ℝ → ℝ≥0∞) (y * k)) =
      (Set.Iic (r / k)).indicator (1 : ℝ → ℝ≥0∞) := by
    ext y
    by_cases hy : y * k ≤ r
    · have hy' : y ≤ r / k := (le_div_iff₀ hk).mpr hy
      simp [Set.indicator_of_mem, hy, hy']
    · have hy' : ¬ y ≤ r / k := by rwa [le_div_iff₀ hk]
      simp [Set.indicator_of_notMem, hy, hy']
  rw [hpre, lintegral_indicator_one measurableSet_Iic]

/-- **Kolmogorov's multiplicative integral recurrence** for the expected particle-size count:
`N(r, t + 1) = ∫ N(r / k, t) dQ(k)`. -/
theorem expectedCountLE_succ (Λ₀ Q : Measure ℝ)
    [IsFiniteMeasure Λ₀] [IsFiniteMeasure Q]
    (hQ : Q (Set.Iic 0) = 0) (r : ℝ) (t : ℕ) :
    expectedCountLE Λ₀ Q r (t + 1) = ∫ k, expectedCountLE Λ₀ Q (r / k) t ∂Q := by
  have hmono : Monotone (fun x : ℝ ↦ (sizeCountMeasure Λ₀ Q t).real (Set.Iic x)) :=
    fun a b hab ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hab)
  have hmeas : Measurable (fun k : ℝ ↦ (sizeCountMeasure Λ₀ Q t).real (Set.Iic (r / k))) :=
    hmono.measurable.comp (measurable_const.div measurable_id)
  unfold expectedCountLE
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ measureReal_nonneg) hmeas.aestronglyMeasurable]
  simp_rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← mconv_Iic_eq_lintegral (sizeCountMeasure Λ₀ Q t) Q hQ r]
  rfl

lemma conv_Iic_eq_lintegral (μ Qlog : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure Qlog]
    (x : ℝ) :
    (μ ∗ Qlog) (Set.Iic x) = ∫⁻ u, μ (Set.Iic (x - u)) ∂Qlog := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (Set.Iic x).indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2)) :=
    (measurable_one.indicator measurableSet_Iic).comp measurable_add
  rw [← lintegral_indicator_one measurableSet_Iic,
    Measure.lintegral_conv (measurable_one.indicator measurableSet_Iic),
    lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  have hpre : (fun y ↦ (Set.Iic x).indicator (1 : ℝ → ℝ≥0∞) (y + u)) =
      (Set.Iic (x - u)).indicator (1 : ℝ → ℝ≥0∞) := by
    ext y
    by_cases hy : y + u ≤ x
    · have hy' : y ≤ x - u := le_sub_iff_add_le.mpr hy
      simp [Set.indicator_of_mem, hy, hy']
    · have hy' : ¬ y ≤ x - u := by rwa [le_sub_iff_add_le]
      simp [Set.indicator_of_notMem, hy, hy']
  rw [hpre, lintegral_indicator_one measurableSet_Iic]

/-- **Additive integral recurrence in log-size coordinates**:
`T(x, t + 1) = ∫ T(x - u, t) dQ̃(u)`. -/
theorem logCountMeasure_Iic_succ (Λlog₀ Qlog : Measure ℝ)
    [IsFiniteMeasure Λlog₀] [IsFiniteMeasure Qlog] (x : ℝ) (t : ℕ) :
    (logCountMeasure Λlog₀ Qlog (t + 1)).real (Set.Iic x) =
      ∫ u, (logCountMeasure Λlog₀ Qlog t).real (Set.Iic (x - u)) ∂Qlog := by
  have hmono : Monotone (fun y : ℝ ↦ (logCountMeasure Λlog₀ Qlog t).real (Set.Iic y)) :=
    fun a b hab ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hab)
  have hmeas : Measurable (fun u : ℝ ↦ (logCountMeasure Λlog₀ Qlog t).real (Set.Iic (x - u))) :=
    hmono.measurable.comp (measurable_const.sub measurable_id)
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ measureReal_nonneg) hmeas.aestronglyMeasurable]
  simp_rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← conv_Iic_eq_lintegral (logCountMeasure Λlog₀ Qlog t) Qlog x]
  rfl

lemma mconv_Iic_zero (μ Q : Measure ℝ) [SFinite Q]
    (hμ : μ (Set.Iic 0) = 0) (hQ : Q (Set.Iic 0) = 0) :
    (μ ∗ₘ Q) (Set.Iic 0) = 0 := by
  have hμpos : ∀ᵐ x ∂μ, 0 < x := ae_pos_of_Iic_zero hμ
  have hQpos : ∀ᵐ y ∂Q, 0 < y := ae_pos_of_Iic_zero hQ
  rw [← lintegral_indicator_one measurableSet_Iic,
    Measure.lintegral_mconv (measurable_one.indicator measurableSet_Iic)]
  refine (lintegral_eq_zero_iff (Measurable.lintegral_prod_right'
    ((measurable_one.indicator measurableSet_Iic).comp measurable_mul))).mpr ?_
  filter_upwards [hμpos] with x hx
  refine (lintegral_eq_zero_iff
    ((measurable_one.indicator measurableSet_Iic).comp
      (measurable_const.mul measurable_id))).mpr ?_
  filter_upwards [hQpos] with y hy
  simp [Set.indicator_of_notMem, not_le.mpr (mul_pos hx hy)]

lemma sizeCountMeasure_Iic_zero (Λ₀ Q : Measure ℝ) [IsFiniteMeasure Q]
    (hΛ₀ : Λ₀ (Set.Iic 0) = 0) (hQ : Q (Set.Iic 0) = 0) :
    ∀ t, (sizeCountMeasure Λ₀ Q t) (Set.Iic 0) = 0
  | 0 => hΛ₀
  | t + 1 => mconv_Iic_zero (sizeCountMeasure Λ₀ Q t) Q
      (sizeCountMeasure_Iic_zero Λ₀ Q hΛ₀ hQ t) hQ

lemma map_log_mconv (μ Q : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure Q]
    (hμ : μ (Set.Iic 0) = 0) (hQ : Q (Set.Iic 0) = 0) :
    (μ ∗ₘ Q).map Real.log = (μ.map Real.log) ∗ (Q.map Real.log) := by
  have hμpos : ∀ᵐ x ∂μ, 0 < x := ae_pos_of_Iic_zero hμ
  have hQpos : ∀ᵐ y ∂Q, 0 < y := ae_pos_of_Iic_zero hQ
  refine Measure.ext fun s hs ↦ ?_
  have hinner_meas :
      Measurable (fun x : ℝ ↦ ∫⁻ y, s.indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂(Q.map Real.log)) :=
    Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2))
      ((measurable_one.indicator hs).comp measurable_add)
  rw [Measure.map_apply Real.measurable_log hs,
    ← lintegral_indicator_one (hs.preimage Real.measurable_log),
    Measure.lintegral_mconv (measurable_one.indicator (hs.preimage Real.measurable_log)),
    ← lintegral_indicator_one hs,
    Measure.lintegral_conv (measurable_one.indicator hs),
    lintegral_map hinner_meas Real.measurable_log]
  refine lintegral_congr_ae ?_
  filter_upwards [hμpos] with x hx
  have hadd_meas : Measurable (fun y : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (Real.log x + y)) :=
    (measurable_one.indicator hs).comp (measurable_const.add measurable_id)
  rw [lintegral_map hadd_meas Real.measurable_log]
  refine lintegral_congr_ae ?_
  filter_upwards [hQpos] with y hy
  by_cases h : Real.log (x * y) ∈ s
  · have h' : Real.log x + Real.log y ∈ s := by rwa [Real.log_mul hx.ne' hy.ne'] at h
    simp [Set.indicator_of_mem, h, h']
  · have h' : Real.log x + Real.log y ∉ s := by rwa [Real.log_mul hx.ne' hy.ne'] at h
    simp [Set.indicator_of_notMem, h, h']

/-- Pushing the size-space breakage evolution forward by `Real.log` yields the additive
convolution evolution in log-size space. -/
theorem sizeCountMeasure_map_log (Λ₀ Q : Measure ℝ)
    [IsFiniteMeasure Λ₀] [IsFiniteMeasure Q]
    (hΛ₀ : Λ₀ (Set.Iic 0) = 0) (hQ : Q (Set.Iic 0) = 0) :
    ∀ t, (sizeCountMeasure Λ₀ Q t).map Real.log =
      logCountMeasure (Λ₀.map Real.log) (Q.map Real.log) t
  | 0 => rfl
  | t + 1 => by
      rw [sizeCountMeasure, logCountMeasure,
        map_log_mconv (sizeCountMeasure Λ₀ Q t) Q (sizeCountMeasure_Iic_zero Λ₀ Q hΛ₀ hQ t) hQ,
        sizeCountMeasure_map_log Λ₀ Q hΛ₀ hQ t]

lemma map_log_Iic_eq_Iic_exp {μ : Measure ℝ} (hμ : μ (Set.Iic 0) = 0) (x : ℝ) :
    (μ.map Real.log) (Set.Iic x) = μ (Set.Iic (Real.exp x)) := by
  rw [Measure.map_apply Real.measurable_log measurableSet_Iic]
  refine measure_congr ?_
  filter_upwards [ae_pos_of_Iic_zero hμ] with r hr
  simp [Set.mem_preimage, Set.mem_Iic, Real.log_le_iff_le_exp hr]

lemma logCountMeasure_eq_smul_convPow (Λlog₀ Qlog : Measure ℝ)
    [IsFiniteMeasure Λlog₀] [IsFiniteMeasure Qlog]
    (hΛ₀ : Λlog₀ ≠ 0) (hQ : Qlog ≠ 0) :
    ∀ t, logCountMeasure Λlog₀ Qlog t =
      (Λlog₀ Set.univ * (Qlog Set.univ) ^ t) •
        (normalizeMeasure Λlog₀ ∗ convPow (normalizeMeasure Qlog) t)
  | 0 => by
      have := isProbabilityMeasure_normalizeMeasure Λlog₀ hΛ₀
      simp only [logCountMeasure, pow_zero, mul_one, convPow, Measure.conv_dirac_zero,
        normalizeMeasure, smul_smul,
        ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.mpr hΛ₀)
          (measure_ne_top Λlog₀ Set.univ), one_smul]
  | t + 1 => by
      have := isProbabilityMeasure_normalizeMeasure Λlog₀ hΛ₀
      have := isProbabilityMeasure_normalizeMeasure Qlog hQ
      have hQ_eq : Qlog = Qlog Set.univ • normalizeMeasure Qlog := by
        rw [normalizeMeasure, smul_smul,
          ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.mpr hQ)
            (measure_ne_top Qlog Set.univ), one_smul]
      calc
        logCountMeasure Λlog₀ Qlog (t + 1)
          = logCountMeasure Λlog₀ Qlog t ∗ Qlog := rfl
        _ = ((Λlog₀ Set.univ * (Qlog Set.univ) ^ t) •
              (normalizeMeasure Λlog₀ ∗ convPow (normalizeMeasure Qlog) t)) ∗
              (Qlog Set.univ • normalizeMeasure Qlog) := by
              rw [logCountMeasure_eq_smul_convPow Λlog₀ Qlog hΛ₀ hQ t, ← hQ_eq]
        _ = (Λlog₀ Set.univ * (Qlog Set.univ) ^ (t + 1)) •
              (normalizeMeasure Λlog₀ ∗ convPow (normalizeMeasure Qlog) (t + 1)) := by
              rw [Measure.conv_smul_left, Measure.conv_smul_right, smul_smul,
                Measure.conv_assoc, convPow, pow_succ]
              congr 1
              ring

/-- **Spine / many-to-one identity** for the normalized expected log-size distribution:
`N(eˣ, t) / N(t) = (μ₀ ∗ ν^{*t})((-∞, x])`, where `μ₀` is the normalized initial log-size
distribution and `ν` is the normalized single-step log-size probability measure. -/
theorem spine_identity (Λ₀ Q : Measure ℝ)
    [IsFiniteMeasure Λ₀] [IsFiniteMeasure Q]
    (hΛ₀_ne : Λ₀ ≠ 0) (hQ_ne : Q ≠ 0)
    (hΛ₀_pos : Λ₀ (Set.Iic 0) = 0) (hQ_pos : Q (Set.Iic 0) = 0)
    (x : ℝ) (t : ℕ) :
    expectedCountLE Λ₀ Q (Real.exp x) t / totalExpectedCount Λ₀ Q t =
      (normalizeMeasure (Λ₀.map Real.log) ∗
        convPow (normalizeMeasure (Q.map Real.log)) t).real (Set.Iic x) := by
  have hΛlog_ne : Λ₀.map Real.log ≠ 0 := map_log_ne_zero hΛ₀_ne
  have hQlog_ne : Q.map Real.log ≠ 0 := map_log_ne_zero hQ_ne
  have hΛlog_univ : (Λ₀.map Real.log) Set.univ = Λ₀ Set.univ := by
    rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  have hQlog_univ : (Q.map Real.log) Set.univ = Q Set.univ := by
    rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  have hnum : expectedCountLE Λ₀ Q (Real.exp x) t =
      (logCountMeasure (Λ₀.map Real.log) (Q.map Real.log) t).real (Set.Iic x) := by
    rw [expectedCountLE, measureReal_def, measureReal_def,
      ← sizeCountMeasure_map_log Λ₀ Q hΛ₀_pos hQ_pos t,
      map_log_Iic_eq_Iic_exp (sizeCountMeasure_Iic_zero Λ₀ Q hΛ₀_pos hQ_pos t) x]
  have hden_pos : 0 < totalExpectedCount Λ₀ Q t := by
    rw [totalExpectedCount_eq Λ₀ Q t]
    have h1 : 0 < Λ₀.real Set.univ :=
      ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hΛ₀_ne) (measure_ne_top Λ₀ Set.univ)
    have h2 : 0 < Q.real Set.univ :=
      ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hQ_ne) (measure_ne_top Q Set.univ)
    positivity
  rw [hnum, logCountMeasure_eq_smul_convPow (Λ₀.map Real.log) (Q.map Real.log) hΛlog_ne hQlog_ne t,
    measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    hΛlog_univ, hQlog_univ, ← sizeCountMeasure_univ Λ₀ Q t]
  change (totalExpectedCount Λ₀ Q t *
      (normalizeMeasure (Λ₀.map Real.log) ∗
        convPow (normalizeMeasure (Q.map Real.log)) t).real (Set.Iic x)) /
      totalExpectedCount Λ₀ Q t = _
  exact mul_div_cancel_left₀ _ hden_pos.ne'

lemma charFun_convPow (ν : Measure ℝ) [IsFiniteMeasure ν] (s : ℝ) :
    ∀ t, charFun (convPow ν t) s = (charFun ν s) ^ t
  | 0 => by simp [convPow, charFun_dirac]
  | t + 1 => by
      have : IsFiniteMeasure (convPow ν t) := by
        induction t with
        | zero => change IsFiniteMeasure (Measure.dirac 0); infer_instance
        | succ k ih => change IsFiniteMeasure (convPow ν k ∗ ν); infer_instance
      rw [convPow, charFun_conv, charFun_convPow ν s t, pow_succ]

/-- **Spine random-walk representation**: if `X₀` has the normalized initial log-size law and
`ξ₀, ξ₁, …` are i.i.d. with the normalized single-step log-size law (with `X₀` independent of
`∑_{j < t} ξⱼ`), then Kolmogorov's normalized expected particle histogram `N(eˣ, t) / N(t)`
equals `P(X₀ + ∑_{j < t} ξⱼ ≤ x)`. -/
theorem spine_random_walk_identity [IsProbabilityMeasure P]
    (Λ₀ Q : Measure ℝ) [IsFiniteMeasure Λ₀] [IsFiniteMeasure Q]
    (hΛ₀_ne : Λ₀ ≠ 0) (hQ_ne : Q ≠ 0)
    (hΛ₀_pos : Λ₀ (Set.Iic 0) = 0) (hQ_pos : Q (Set.Iic 0) = 0)
    (X₀ : Ω → ℝ) (ξ : ℕ → Ω → ℝ) (t : ℕ)
    (hX₀ : HasLaw X₀ (normalizeMeasure (Λ₀.map Real.log)) P)
    (hξ_ind : iIndepFun ξ P)
    (hξ_law : ∀ i, HasLaw (ξ i) (normalizeMeasure (Q.map Real.log)) P)
    (hX₀_ind : IndepFun X₀ (fun ω ↦ ∑ i ∈ range t, ξ i ω) P)
    (x : ℝ) :
    expectedCountLE Λ₀ Q (Real.exp x) t / totalExpectedCount Λ₀ Q t =
      P.real {ω | X₀ ω + ∑ i ∈ range t, ξ i ω ≤ x} := by
  have := isProbabilityMeasure_normalizeMeasure (Λ₀.map Real.log) (map_log_ne_zero hΛ₀_ne)
  have := isProbabilityMeasure_normalizeMeasure (Q.map Real.log) (map_log_ne_zero hQ_ne)
  have hmS : AEMeasurable (fun ω ↦ ∑ i ∈ range t, ξ i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hξ_law i).aemeasurable
  have hmSum : AEMeasurable (fun ω ↦ X₀ ω + ∑ i ∈ range t, ξ i ω) P :=
    hX₀.aemeasurable.add hmS
  have hlaw : P.map (fun ω ↦ X₀ ω + ∑ i ∈ range t, ξ i ω) =
      normalizeMeasure (Λ₀.map Real.log) ∗ convPow (normalizeMeasure (Q.map Real.log)) t := by
    refine Measure.ext_of_charFun ?_
    ext s
    have h1 := congr_fun (hX₀_ind.charFun_map_fun_add_eq_mul hX₀.aemeasurable hmS) s
    simp only [Pi.mul_apply] at h1
    rw [h1, hX₀.map_eq,
      (hξ_ind.restrict (range t)).charFun_map_fun_finsetSum_eq_prod
        (fun i _ ↦ (hξ_law i).aemeasurable),
      charFun_conv, charFun_convPow]
    simp [fun i ↦ (hξ_law i).map_eq]
  rw [spine_identity Λ₀ Q hΛ₀_ne hQ_ne hΛ₀_pos hQ_pos x t, ← hlaw,
    measureReal_def, Measure.map_apply_of_aemeasurable hmSum measurableSet_Iic, ← measureReal_def]
  rfl

/-! ### Part 2: Concrete discrete-time multiplicative branching fragmentation process -/

/-- Empirical particle-count measure of a finite population `pop : List ℝ`:
each particle of size `r ∈ pop` contributes a unit Dirac mass `δᵣ`. -/
noncomputable def popMeasure (pop : List ℝ) : Measure ℝ :=
  (pop.map Measure.dirac).sum

/-- One step of Kolmogorov's discrete-time multiplicative branching breakage process:
each particle `r` in `pop` independently splits into a random list of daughters whose relative
sizes are drawn from `offspring : PMF (List ℝ)`, scaled by `r`. -/
noncomputable def stepPop (offspring : PMF (List ℝ)) : List ℝ → PMF (List ℝ)
  | [] => PMF.pure []
  | r :: rs =>
      offspring.bind fun daughters ↦
        (stepPop offspring rs).bind fun rest ↦
          PMF.pure ((daughters.map (r * ·)) ++ rest)

/-- Law of the random particle population at generation `t`, starting from initial population
law `init : PMF (List ℝ)` with single-step offspring distribution `offspring : PMF (List ℝ)`. -/
noncomputable def popDist (offspring init : PMF (List ℝ)) : ℕ → PMF (List ℝ)
  | 0 => init
  | t + 1 => (popDist offspring init t).bind (stepPop offspring)

/-- Expected particle-count measure of a random finite population `P : PMF (List ℝ)`.
For every measurable set `s`, `(expectedPopMeasure P) s = ∑' pop, P pop * popMeasure pop s`. -/
noncomputable def expectedPopMeasure (P : PMF (List ℝ)) : Measure ℝ :=
  Measure.sum fun pop : List ℝ ↦ P pop • popMeasure pop

lemma popMeasure_nil : popMeasure [] = 0 := rfl

lemma popMeasure_cons (r : ℝ) (rs : List ℝ) :
    popMeasure (r :: rs) = Measure.dirac r + popMeasure rs := rfl

lemma popMeasure_append (a b : List ℝ) :
    popMeasure (a ++ b) = popMeasure a + popMeasure b := by
  induction a with
  | nil => simp [popMeasure]
  | cons x xs ih => simp [popMeasure_cons, ih, add_assoc]

lemma popMeasure_map_mul (r : ℝ) (pop : List ℝ) :
    popMeasure (pop.map (r * ·)) = (popMeasure pop).map (r * ·) := by
  induction pop with
  | nil => simp [popMeasure]
  | cons x xs ih =>
      rw [List.map_cons, popMeasure_cons, popMeasure_cons, ih,
        Measure.map_add _ _ (by fun_prop), Measure.map_dirac' (by fun_prop)]

instance isFiniteMeasure_popMeasure (pop : List ℝ) : IsFiniteMeasure (popMeasure pop) := by
  induction pop with
  | nil => rw [popMeasure_nil]; infer_instance
  | cons x xs ih => rw [popMeasure_cons]; infer_instance

lemma popMeasure_univ (pop : List ℝ) : popMeasure pop Set.univ = (pop.length : ℝ≥0∞) := by
  induction pop with
  | nil => simp [popMeasure]
  | cons x xs ih =>
      simp [popMeasure_cons, ih, add_comm]

/-- Total expected particle count of a random population `P : PMF (List ℝ)` equals
`∑' pop, P pop * pop.length`. -/
theorem expectedPopMeasure_univ (P : PMF (List ℝ)) :
    expectedPopMeasure P Set.univ = ∑' pop : List ℝ, P pop * (pop.length : ℝ≥0∞) := by
  rw [expectedPopMeasure, Measure.sum_apply _ MeasurableSet.univ]
  refine tsum_congr fun pop ↦ ?_
  rw [Measure.smul_apply, smul_eq_mul, popMeasure_univ]

lemma expectedPopMeasure_pure (pop : List ℝ) :
    expectedPopMeasure (PMF.pure pop) = popMeasure pop := by
  refine Measure.ext fun s hs ↦ ?_
  rw [expectedPopMeasure, Measure.sum_apply _ hs]
  simp only [Measure.smul_apply, smul_eq_mul, PMF.pure_apply]
  rw [tsum_eq_single pop]
  · simp
  · intro b hb; simp [hb]

lemma expectedPopMeasure_bind {α : Type*} (p : PMF α) (f : α → PMF (List ℝ)) :
    expectedPopMeasure (p.bind f) = Measure.sum fun a ↦ p a • expectedPopMeasure (f a) := by
  refine Measure.ext fun s hs ↦ ?_
  simp only [expectedPopMeasure, Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul,
    PMF.bind_apply]
  calc
    ∑' L, (∑' a, p a * f a L) * popMeasure L s
      = ∑' L, ∑' a, p a * (f a L * popMeasure L s) :=
          tsum_congr fun L ↦ by
            rw [← ENNReal.tsum_mul_right]
            exact tsum_congr fun a ↦ mul_assoc _ _ _
    _ = ∑' a, ∑' L, p a * (f a L * popMeasure L s) := ENNReal.tsum_comm
    _ = ∑' a, p a * ∑' L, f a L * popMeasure L s :=
          tsum_congr fun a ↦ ENNReal.tsum_mul_left

lemma sum_mconv {ι : Type*} (μ : ι → Measure ℝ) (Q : Measure ℝ) [SFinite Q] :
    (Measure.sum μ) ∗ₘ Q = Measure.sum fun i ↦ μ i ∗ₘ Q := by
  refine Measure.ext fun s hs ↦ ?_
  rw [← lintegral_indicator_one hs,
    Measure.lintegral_mconv (measurable_one.indicator hs),
    lintegral_sum_measure, Measure.sum_apply _ hs]
  refine tsum_congr fun i ↦ ?_
  rw [← lintegral_indicator_one hs, Measure.lintegral_mconv (measurable_one.indicator hs)]

/-- **One-step branching expectation theorem**: after one generation of independent multiplicative
splitting from a deterministic population `pop`, the expected particle-count measure is the
multiplicative convolution `(popMeasure pop) ∗ₘ (expectedPopMeasure offspring)`. -/
theorem expectedPopMeasure_stepPop (offspring : PMF (List ℝ))
    [IsFiniteMeasure (expectedPopMeasure offspring)] (pop : List ℝ) :
    expectedPopMeasure (stepPop offspring pop) =
      popMeasure pop ∗ₘ expectedPopMeasure offspring := by
  induction pop with
  | nil =>
      rw [stepPop, expectedPopMeasure_pure, popMeasure_nil, Measure.zero_mconv]
  | cons r rs ih =>
      rw [stepPop, expectedPopMeasure_bind]
      have hinner : ∀ daughters : List ℝ,
          expectedPopMeasure ((stepPop offspring rs).bind fun rest ↦
            PMF.pure ((daughters.map (r * ·)) ++ rest)) =
          (popMeasure daughters).map (r * ·) + (popMeasure rs ∗ₘ expectedPopMeasure offspring) := by
        intro daughters
        rw [expectedPopMeasure_bind]
        refine Measure.ext fun s hs ↦ ?_
        rw [Measure.sum_apply _ hs, Measure.add_apply, ← ih]
        simp only [expectedPopMeasure_pure, popMeasure_append, popMeasure_map_mul,
          Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_add, ENNReal.tsum_add,
          ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        congr 1
        rw [expectedPopMeasure, Measure.sum_apply _ hs]
        simp [Measure.smul_apply, smul_eq_mul]
      simp_rw [hinner]
      refine Measure.ext fun s hs ↦ ?_
      have hmr : Measurable (fun y : ℝ ↦ r * y) := by fun_prop
      rw [Measure.sum_apply _ hs, popMeasure_cons, Measure.add_mconv, Measure.dirac_mconv,
        Measure.add_apply, Measure.map_apply hmr hs]
      simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_add, ENNReal.tsum_add,
        ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      congr 1
      rw [expectedPopMeasure, Measure.sum_apply _ (hs.preimage hmr)]
      refine tsum_congr fun d ↦ ?_
      rw [Measure.map_apply hmr hs, Measure.smul_apply, smul_eq_mul]

/-- **Exact link from concrete branching populations to Kolmogorov's recurrence**:
the expected particle-count measure of the concrete discrete-time multiplicative branching
process `popDist offspring init t` equals `sizeCountMeasure (expectedPopMeasure init)
(expectedPopMeasure offspring) t` for every generation `t : ℕ`. -/
theorem expectedPopMeasure_popDist (offspring init : PMF (List ℝ))
    [IsFiniteMeasure (expectedPopMeasure offspring)] (t : ℕ) :
    expectedPopMeasure (popDist offspring init t) =
      sizeCountMeasure (expectedPopMeasure init) (expectedPopMeasure offspring) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [popDist, expectedPopMeasure_bind]
      simp_rw [expectedPopMeasure_stepPop offspring]
      rw [sizeCountMeasure, ← ih]
      have hsmul : (fun pop ↦ popDist offspring init t pop •
            (popMeasure pop ∗ₘ expectedPopMeasure offspring)) =
          (fun pop ↦ (popDist offspring init t pop • popMeasure pop) ∗ₘ
            expectedPopMeasure offspring) := by
        ext pop : 1
        rw [Measure.mconv_smul_left]
      rw [hsmul, ← sum_mconv]
      rfl

/-! ### Part 3: Kolmogorov's Population Log-Normal Limit Theorem -/

lemma tendsto_inv_sqrt_mul_nat_mul (B : ℝ) (hB : 0 < B) (s : ℝ) :
    Tendsto (fun t : ℕ ↦ (√(B * t))⁻¹ * s) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℕ ↦ B * (t : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hB tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun t : ℕ ↦ (√(B * t))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)
  simpa using h2.mul_const s

/-- The standard normal distribution `N(0, 1)` as a `ProbabilityMeasure ℝ`. -/
noncomputable def stdNormalProb : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 1, inferInstance⟩

/-- Standardized expected log-size probability measure at step `t` for `μ₀ ∗ ν^{*t}`. -/
noncomputable def standardizedConvPowProb (μ₀ ν : Measure ℝ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] (t : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(μ₀ ∗ convPow ν t).map
    (fun y ↦ (y - (∫ v, v ∂ν) * t) / √((∫ u, (u - ∫ v, v ∂ν) ^ 2 ∂ν) * t)),
    inferInstance⟩

/-- **Weak convergence of the standardized expected log-size distribution** to the standard normal
law `N(0, 1)`, for an arbitrary initial log-size probability distribution `μ₀` and a single-step
log-size probability distribution `ν` with finite nonzero variance `B > 0`. -/
theorem standardized_convPow_weak_limit (μ₀ ν : Measure ℝ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (hL2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hB_pos : 0 < ∫ u, (u - ∫ v, v ∂ν) ^ 2 ∂ν) :
    Tendsto (standardizedConvPowProb μ₀ ν) atTop (𝓝 stdNormalProb) := by
  set A : ℝ := ∫ v, v ∂ν
  set B : ℝ := ∫ u, (u - A) ^ 2 ∂ν
  have hInt : Integrable (fun u : ℝ ↦ u) ν := hL2.integrable one_le_two
  set f_std : ℝ → ℝ := fun u ↦ (u - A) / √B
  set ν_std : Measure ℝ := ν.map f_std
  have hf_std_meas : Measurable f_std := by fun_prop
  have hmean0 : ∫ u, u ∂ν_std = 0 := by
    dsimp only [ν_std]
    rw [integral_map hf_std_meas.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun u : ℝ ↦ u) _)]
    simp only [f_std]
    rw [integral_div, integral_sub hInt (integrable_const A)]
    simp [A]
  have hvar1 : ∫ u, u ^ 2 ∂ν_std = 1 := by
    dsimp only [ν_std]
    rw [integral_map hf_std_meas.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun u : ℝ ↦ u ^ 2) _)]
    simp only [f_std, div_pow, Real.sq_sqrt hB_pos.le]
    rw [integral_div]
    exact div_self hB_pos.ne'
  have hchar_std (u : ℝ) :
      charFun ν_std u = charFun ν ((√B)⁻¹ * u) * Complex.exp ((-A * ((√B)⁻¹ * u)) * Complex.I) := by
    have hf_comp : f_std = (fun z ↦ (√B)⁻¹ * z) ∘ (fun z ↦ z + (-A)) := by
      ext z; simp [f_std, div_eq_inv_mul, sub_eq_add_neg]
    rw [show ν_std = (ν.map (· + (-A))).map ((√B)⁻¹ * ·) by
      rw [Measure.map_map (by fun_prop) (by fun_prop), ← hf_comp]]
    rw [charFun_map_mul, charFun_map_add_const]
    simp [RCLike.inner_apply, mul_comm]
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun s ↦ ?_
  have hchar_t (t : ℕ) :
      charFun ((μ₀ ∗ convPow ν t).map (fun y ↦ (y - A * t) / √(B * t))) s =
        charFun μ₀ ((√(B * t))⁻¹ * s) * (charFun ν_std ((√t)⁻¹ * s)) ^ t := by
    have hg_comp : (fun y : ℝ ↦ (y - A * t) / √(B * t)) =
        (fun z ↦ (√(B * t))⁻¹ * z) ∘ (fun z ↦ z + (-(A * t))) := by
      ext y; simp [div_eq_inv_mul, sub_eq_add_neg]
    rw [show (μ₀ ∗ convPow ν t).map (fun y ↦ (y - A * t) / √(B * t)) =
        ((μ₀ ∗ convPow ν t).map (· + (-(A * t)))).map ((√(B * t))⁻¹ * ·) by
      rw [Measure.map_map (by fun_prop) (by fun_prop), ← hg_comp]]
    rw [charFun_map_mul, charFun_map_add_const, charFun_conv, charFun_convPow, hchar_std]
    have hsqrt : (√(B * (t : ℝ)))⁻¹ = (√B)⁻¹ * (√(t : ℝ))⁻¹ := by
      rw [Real.sqrt_mul hB_pos.le, mul_inv]
    have hexp :
        Complex.exp (⟪-(A * (t : ℝ)), (√(B * (t : ℝ)))⁻¹ * s⟫ * Complex.I) =
          (Complex.exp ((-A * ((√B)⁻¹ * ((√(t : ℝ))⁻¹ * s))) * Complex.I)) ^ t := by
      rw [← Complex.exp_nat_mul]
      congr 1
      simp only [RCLike.inner_apply, conj_trivial, hsqrt]
      push_cast
      ring
    rw [hexp, mul_assoc, ← mul_pow, hsqrt, mul_assoc]
    push_cast
    rfl
  change Tendsto (fun t : ℕ ↦ charFun ((μ₀ ∗ convPow ν t).map (fun y ↦ (y - A * t) / √(B * t))) s)
    atTop (𝓝 (charFun (gaussianReal 0 1) s))
  simp_rw [hchar_t]
  have hlim1 : Tendsto (fun t : ℕ ↦ charFun μ₀ ((√(B * t))⁻¹ * s)) atTop (𝓝 1) := by
    have h0 : charFun μ₀ 0 = 1 := by simp [charFun_zero]
    rw [← h0]
    exact (continuous_charFun (μ := μ₀)).continuousAt.tendsto.comp
      (tendsto_inv_sqrt_mul_nat_mul B hB_pos s)
  have hlim2 : Tendsto (fun t : ℕ ↦ (charFun ν_std ((√t)⁻¹ * s)) ^ t) atTop
      (𝓝 (Complex.exp (-s ^ 2 / 2))) := by
    simpa [Measure.map_id] using
      ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow (P := ν_std) (X := id)
        aemeasurable_id hmean0 hvar1 s
  have hgauss : charFun (gaussianReal 0 1) s = Complex.exp (-s ^ 2 / 2) := by
    simp [charFun_gaussianReal, neg_div]
  rw [hgauss, ← one_mul (Complex.exp (-s ^ 2 / 2))]
  exact hlim1.mul hlim2

/-- **Kolmogorov's (1941) Population Log-Normal Limit Theorem** (general initial size
distribution): in the discrete-time self-similar breakage process with finite nonzero initial
particle-size measure `Λ₀` and single-step relative-size intensity `Q` supported on `(0, ∞)`,
if the normalized single-step log-size distribution `ν = normalizeMeasure (Q.map log)` has
finite second moment and positive variance `B = logStepVar Q > 0` with mean `A = logStepMean Q`,
then for every `x : ℝ`,
`N(exp(A · t + x · √(B · t)), t) / N(t) → Φ(x)` as `t → ∞`. -/
theorem population_lognormal_limit (Λ₀ Q : Measure ℝ)
    [IsFiniteMeasure Λ₀] [IsFiniteMeasure Q]
    (hΛ₀_ne : Λ₀ ≠ 0) (hQ_ne : Q ≠ 0)
    (hΛ₀_pos : Λ₀ (Set.Iic 0) = 0) (hQ_pos : Q (Set.Iic 0) = 0)
    (hL2 : MemLp (id : ℝ → ℝ) 2 (normalizeMeasure (Q.map Real.log)))
    (hB_pos : 0 < logStepVar Q) (x : ℝ) :
    Tendsto (fun t : ℕ ↦
        expectedCountLE Λ₀ Q
          (Real.exp (logStepMean Q * t + x * √(logStepVar Q * t))) t /
          totalExpectedCount Λ₀ Q t)
      atTop (𝓝 (stdNormalCDF x)) := by
  set μ₀ : Measure ℝ := normalizeMeasure (Λ₀.map Real.log)
  set ν : Measure ℝ := normalizeMeasure (Q.map Real.log)
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_normalizeMeasure _ (map_log_ne_zero hΛ₀_ne)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_normalizeMeasure _ (map_log_ne_zero hQ_ne)
  have hweak := standardized_convPow_weak_limit μ₀ ν hL2 hB_pos
  have hnull : (gaussianReal 0 1) (frontier (Set.Iic x)) = 0 := by
    rw [frontier_Iic]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
  have hmeas_lim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hnull
  have hreal_lim : Tendsto
      (fun t : ℕ ↦ ((μ₀ ∗ convPow ν t).map
        (fun y ↦ (y - logStepMean Q * t) / √(logStepVar Q * t))).real (Set.Iic x))
      atTop (𝓝 (stdNormalCDF x)) := by
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmeas_lim
  refine hreal_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hden_pos : 0 < √(logStepVar Q * t) := Real.sqrt_pos.mpr (mul_pos hB_pos ht_pos)
  rw [spine_identity Λ₀ Q hΛ₀_ne hQ_ne hΛ₀_pos hQ_pos _ t,
    measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, ← measureReal_def]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_Iic, div_le_iff₀ hden_pos, sub_le_iff_le_add']

/-- **Kolmogorov's (1941) Population Log-Normal Limit Theorem** starting from a single initial
particle of size `r₀ > 0`:
`N(exp(A · t + x · √(B · t)), t) / Q(ℝ)^t → Φ(x)` as `t → ∞`. -/
theorem population_lognormal_limit_single_particle (r₀ : ℝ) (hr₀ : 0 < r₀) (Q : Measure ℝ)
    [IsFiniteMeasure Q] (hQ_ne : Q ≠ 0) (hQ_pos : Q (Set.Iic 0) = 0)
    (hL2 : MemLp (id : ℝ → ℝ) 2 (normalizeMeasure (Q.map Real.log)))
    (hB_pos : 0 < logStepVar Q) (x : ℝ) :
    Tendsto (fun t : ℕ ↦
        expectedCountLE (Measure.dirac r₀) Q
          (Real.exp (logStepMean Q * t + x * √(logStepVar Q * t))) t /
          (Q.real Set.univ) ^ t)
      atTop (𝓝 (stdNormalCDF x)) := by
  have hdirac_ne : Measure.dirac r₀ ≠ 0 := by simp
  have hdirac_pos : Measure.dirac r₀ (Set.Iic 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    simp [Set.indicator_of_notMem, not_le.mpr hr₀]
  have h := population_lognormal_limit (Measure.dirac r₀) Q hdirac_ne hQ_ne hdirac_pos hQ_pos
    hL2 hB_pos x
  simpa [totalExpectedCount_eq] using h

/-- **Population Log-Normal Limit Theorem for the concrete branching fragmentation process**:
for `popDist offspring init t`, the expected fraction of particles at generation `t` with size
`≤ exp(A · t + x · √(B · t))` converges to `Φ(x)` as `t → ∞`. -/
theorem branching_population_lognormal_limit (offspring init : PMF (List ℝ))
    [IsFiniteMeasure (expectedPopMeasure init)]
    [IsFiniteMeasure (expectedPopMeasure offspring)]
    (hinit_ne : expectedPopMeasure init ≠ 0)
    (hoff_ne : expectedPopMeasure offspring ≠ 0)
    (hinit_pos : expectedPopMeasure init (Set.Iic 0) = 0)
    (hoff_pos : expectedPopMeasure offspring (Set.Iic 0) = 0)
    (hL2 : MemLp (id : ℝ → ℝ) 2 (normalizeMeasure ((expectedPopMeasure offspring).map Real.log)))
    (hB_pos : 0 < logStepVar (expectedPopMeasure offspring)) (x : ℝ) :
    Tendsto (fun t : ℕ ↦
        (expectedPopMeasure (popDist offspring init t)).real
          (Set.Iic (Real.exp (logStepMean (expectedPopMeasure offspring) * t +
            x * √(logStepVar (expectedPopMeasure offspring) * t)))) /
          (expectedPopMeasure (popDist offspring init t)).real Set.univ)
      atTop (𝓝 (stdNormalCDF x)) := by
  simpa [expectedPopMeasure_popDist offspring init, expectedCountLE, totalExpectedCount] using
    population_lognormal_limit (expectedPopMeasure init) (expectedPopMeasure offspring)
      hinit_ne hoff_ne hinit_pos hoff_pos hL2 hB_pos x

end PopulationModel

end SovietLean.Kolmogorov1941
