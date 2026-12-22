module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Subadditive
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProductMeasure

/-!
# Kolmogorov (1958), *A new metric invariant of transitive dynamical systems*

Entry: `entries/probability/1958-kolmogorov-metric-invariant/`.

**Background and results in the source.**
In 1958, A. N. Kolmogorov introduced a new metric (measure-theoretic isomorphism) invariant for
measure-preserving dynamical systems, motivated by Shannon's entropy of a finite partition and
designed to resolve von Neumann's long-standing question of whether Bernoulli shifts with
different base distributions (in particular the uniform 2-shift and 3-shift) can be metrically
isomorphic.

Given a probability space `(X, μ)`, a measure-preserving transformation `T : X → X`, and a finite
measurable partition `α` of `X`, the Shannon entropy of `α` is
$$H(\alpha) = \sum_{i} \eta(\mu(\alpha^{-1}(i))), \quad \eta(x) = -x \log x \ (\eta(0) = 0).$$
Forming the dynamical $n$-step refinement $\alpha^{(n)} = \bigvee_{k=0}^{n-1} T^{-k}\alpha$, the
sequence $a_n = H(\alpha^{(n)})$ is nonnegative and subadditive, so by Fekete's lemma the limit
$$h(T, \alpha) = \lim_{n \to \infty} \frac{1}{n} H\!\left(\bigvee_{k=0}^{n-1} T^{-k}\alpha\right)
  = \inf_{n \ge 1} \frac{1}{n} H\!\left(\bigvee_{k=0}^{n-1} T^{-k}\alpha\right)$$
exists. Taking the supremum over all finite measurable partitions gives the **Kolmogorov–Sinai
metric entropy** (the formulation as a supremum over all finite measurable partitions was
clarified by Ya. G. Sinai in 1959, removing a gap in Kolmogorov's 1958 definition):
$$h(T) = \sup_{\alpha} h(T, \alpha) \in [0, \infty].$$

**How the formal version matches the source.**
- A finite measurable partition of `(X, μ)` is represented by a map `α : X → ι` into a finite type
  `[Fintype ι]` whose fibers `α ⁻¹' {i}` are measurable (`IsMeasurablePartition α`). Joins
  `α ∨ β` are pairing maps `partJoin α β := fun x ↦ (α x, β x)`, pullbacks under `T` are
  compositions `α ∘ T`, and the $n$-step dynamical refinement is
  `dynJoin T α n : X → (Fin n → ι) := fun x k ↦ α (T^[k] x)`.
- To avoid universe polymorphism issues in the supremum defining `ksEntropy μ T : ℝ≥0∞`, the
  supremum is taken over all `k : ℕ` and measurable maps `α : X → Fin k`. Because partition
  entropy is invariant under relabeling by bijections (`partEntropy_comp_equiv`), every finite
  measurable partition into any finite type `ι` in any universe is accounted for
  (`dynEntropyRate_le_ksEntropy`).
- We use natural logarithms (`Real.negMulLog` in Mathlib, by Rémy Degenne) rather than base-2
  logarithms; this scales all entropies by the positive constant `log 2` and leaves all
  equalities, inequalities, and non-isomorphism conclusions unchanged.
- Convergence of `dynEntropy μ T α n / n` uses Mathlib's Fekete lemma (`Subadditive.tendsto_lim`,
  by Sébastien Gouëzel). The two-sided Bernoulli shift uses Mathlib's infinite product measure
  `Measure.infinitePi` (`Mathlib.Probability.ProductMeasure`).
- Beyond Kolmogorov's 1958 invariance theorem (`ksEntropy_eq_of_conjugate`), we prove:
  - **Mod-0 (almost-everywhere) conjugacy invariance** (`ksEntropy_eq_of_modZeroConjugate`) and
    factor monotonicity (`ksEntropy_le_of_modZeroSemiconjugate`);
  - the **Kolmogorov–Sinai generator theorem** (`ksEntropy_eq_of_generator`);
  - the exact entropy of arbitrary finite-state two-sided Bernoulli shifts
    (`ksEntropy_bernoulliShift`) and uniform $k$-shifts (`ksEntropy_uniformBernoulliShift`),
    deducing that the uniform $k$-shift and uniform $\ell$-shift ($k \ne \ell$) are not even
    mod-0 conjugate (`not_modZeroConjugate_uniformBernoulliShift`);
  - the exact $n$-step entropy (`dynEntropy_markov`), dynamical entropy rate
    (`dynEntropyRate_markov`), and full Kolmogorov–Sinai metric entropy (`ksEntropy_markovShift`,
    `ksEntropy_twoSidedMarkovShift`) of stationary finite-state Markov shifts, including an explicit
    construction of the two-sided stationary Markov measure `markovMeasure` on `ℤ → ι` via the
    Ionescu–Tulcea theorem (`ProbabilityTheory.Kernel.traj`).
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped Topology ENNReal BigOperators symmDiff

namespace SovietLean.Kolmogorov1958

/-! ### Section 1: Elementary inequalities for `η(x) = -x log x` -/

/-- Subadditivity of `Real.negMulLog` on finite sums of nonnegative reals:
`η(∑ q_i) ≤ ∑ η(q_i)`. -/
lemma negMulLog_sum_le_sum_negMulLog {ι : Type*} (s : Finset ι) {q : ι → ℝ}
    (hq : ∀ i ∈ s, 0 ≤ q i) :
    Real.negMulLog (∑ i ∈ s, q i) ≤ ∑ i ∈ s, Real.negMulLog (q i) := by
  rw [Real.negMulLog, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Real.negMulLog, neg_mul]
  rcases eq_or_lt_of_le (hq i hi) with h0 | hpos
  · simp [← h0]
  · have hle : q i ≤ ∑ j ∈ s, q j := Finset.single_le_sum hq hi
    have hlog : Real.log (q i) ≤ Real.log (∑ j ∈ s, q j) := Real.log_le_log hpos hle
    nlinarith

/-- Upper bound for Shannon entropy via Jensen's inequality on `Real.negMulLog`:
if `p_i ≥ 0` and `∑_{i ∈ s} p_i = 1`, then `∑_{i ∈ s} η(p_i) ≤ log |s|`. -/
lemma sum_negMulLog_le_log_card {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {p : ι → ℝ}
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, Real.negMulLog (p i) ≤ Real.log s.card := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := s)
    (w := fun _ ↦ (s.card : ℝ)⁻¹) (p := p)
    (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
    (by simp [hcard_ne])
    (fun i hi ↦ hp0 i hi)
  simp only [smul_eq_mul, ← Finset.mul_sum, hp1, mul_one] at hjensen
  have hval : Real.negMulLog (s.card : ℝ)⁻¹ = (s.card : ℝ)⁻¹ * Real.log s.card := by
    rw [Real.negMulLog, Real.log_inv]
    ring
  rw [hval] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hcard_pos.le
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul, one_mul] at hmul
  exact hmul

/-- Scaled entropy upper bound for nonnegative numbers `x_i` on a finset `s`:
`∑_{i ∈ s} η(x_i) ≤ η(∑ x_i) + (∑ x_i) * log |s|`. -/
lemma sum_negMulLog_le_add_mul_log_card {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, Real.negMulLog (x i) ≤
      Real.negMulLog (∑ i ∈ s, x i) + (∑ i ∈ s, x i) * Real.log s.card := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg hx) with hS0 | hSpos
  · have hzero : ∀ i ∈ s, x i = 0 := fun i hi ↦
      le_antisymm (by linarith [Finset.single_le_sum hx hi]) (hx i hi)
    rw [← hS0, Real.negMulLog_zero, zero_mul, add_zero]
    exact le_of_eq (Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, Real.negMulLog_zero])
  · have hs : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hSpos
    have hS_ne : (∑ i ∈ s, x i) ≠ 0 := hSpos.ne'
    have hsplit : ∑ i ∈ s, Real.negMulLog (x i) =
        Real.negMulLog (∑ i ∈ s, x i) +
          (∑ i ∈ s, x i) * ∑ i ∈ s, Real.negMulLog (x i / ∑ j ∈ s, x j) := by
      have hterm : ∀ i ∈ s, Real.negMulLog (x i) =
          (x i / ∑ j ∈ s, x j) * Real.negMulLog (∑ j ∈ s, x j) +
            (∑ j ∈ s, x j) * Real.negMulLog (x i / ∑ j ∈ s, x j) := fun i _ ↦ by
        conv_lhs => rw [← mul_div_cancel₀ (x i) hS_ne]
        exact Real.negMulLog_mul (∑ j ∈ s, x j) (x i / ∑ j ∈ s, x j)
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_div, div_self hS_ne, one_mul, ← Finset.mul_sum]
    rw [hsplit]
    gcongr
    exact sum_negMulLog_le_log_card s hs
      (fun i hi ↦ div_nonneg (hx i hi) hSpos.le)
      (by rw [← Finset.sum_div, div_self hS_ne])

/-- Entropy of an `n`-fold product distribution equals `n` times the single-coordinate entropy. -/
lemma sum_negMulLog_prod_eq {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp1 : ∑ i : ι, p i = 1) :
    ∀ n : ℕ, ∑ w : Fin n → ι, Real.negMulLog (∏ k : Fin n, p (w k)) =
      (n : ℝ) * ∑ i : ι, Real.negMulLog (p i)
  | 0 => by simp
  | n + 1 => by
    have ih := sum_negMulLog_prod_eq hp1 n
    have hsum_prod : ∑ w : Fin n → ι, ∏ k : Fin n, p (w k) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (i : ι) ↦ p i)]
      simp [hp1]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ι)).sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ (a : ι) (w : Fin n → ι),
        Real.negMulLog (∏ k : Fin (n + 1), p (Fin.consEquiv (fun _ ↦ ι) (a, w) k)) =
          (∏ k : Fin n, p (w k)) * Real.negMulLog (p a) +
            p a * Real.negMulLog (∏ k : Fin n, p (w k)) := fun a w ↦ by
      rw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      exact Real.negMulLog_mul (p a) (∏ k : Fin n, p (w k))
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum_prod, one_mul, ih, ← Finset.sum_mul, hp1, one_mul]
    push_cast
    ring

/-! ### Section 2: Finite measurable partitions, entropy, and conditional entropy -/

section PartitionEntropy

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {ι κ τ : Type*}

/-- A map `α : X → ι` defines a measurable partition of `X` if every fiber `α ⁻¹' {i}` is
measurable. -/
def IsMeasurablePartition (α : X → ι) : Prop :=
  ∀ i : ι, MeasurableSet (α ⁻¹' {i})

lemma IsMeasurablePartition.of_measurable [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {α : X → ι} (hα : Measurable α) : IsMeasurablePartition α :=
  fun i ↦ hα (measurableSet_singleton i)

lemma IsMeasurablePartition.comp_measurable {T : Y → X} {α : X → ι}
    (hα : IsMeasurablePartition α) (hT : Measurable T) :
    IsMeasurablePartition (α ∘ T) :=
  fun i ↦ hT (hα i)

lemma IsMeasurablePartition.comp_left [Finite ι] {α : X → ι} (hα : IsMeasurablePartition α)
    (g : ι → κ) : IsMeasurablePartition (g ∘ α) := by
  classical
  have := Fintype.ofFinite ι
  intro k
  have hpre : (g ∘ α) ⁻¹' {k} = ⋃ i ∈ Finset.univ.filter (fun i ↦ g i = k), α ⁻¹' {i} := by
    ext x
    simp [eq_comm]
  rw [hpre]
  exact Finset.measurableSet_biUnion _ fun i _ ↦ hα i

/-- The join `α ∨ β` of two partitions, represented by pairing. -/
def partJoin (α : X → ι) (β : X → κ) : X → ι × κ :=
  fun x ↦ (α x, β x)

lemma IsMeasurablePartition.partJoin {α : X → ι} {β : X → κ}
    (hα : IsMeasurablePartition α) (hβ : IsMeasurablePartition β) :
    IsMeasurablePartition (SovietLean.Kolmogorov1958.partJoin α β) := by
  rintro ⟨i, j⟩
  have hpre : SovietLean.Kolmogorov1958.partJoin α β ⁻¹' {(i, j)} = α ⁻¹' {i} ∩ β ⁻¹' {j} := by
    ext x
    simp [SovietLean.Kolmogorov1958.partJoin]
  rw [hpre]
  exact (hα i).inter (hβ j)

/-- Helper: probabilities of a finite measurable partition sum to `1`. -/
lemma sum_measureReal_preimage_eq_one (μ : Measure X) [IsProbabilityMeasure μ] [Fintype ι]
    {α : X → ι} (hα : IsMeasurablePartition α) :
    ∑ i : ι, μ.real (α ⁻¹' {i}) = 1 := by
  have hdisj : Pairwise (Disjoint on fun i : ι ↦ α ⁻¹' {i}) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hxi hxj ↦ hij (hxi.symm.trans hxj)
  have huniv : (⋃ i : ι, α ⁻¹' {i}) = Set.univ := by
    ext x
    simp
  have hsum : ∑ i : ι, μ (α ⁻¹' {i}) = 1 := by
    rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hα i)]
    have huniv' : (⋃ i ∈ (Finset.univ : Finset ι), α ⁻¹' {i}) = Set.univ := by ext x; simp
    rw [huniv', measure_univ]
  simp_rw [Measure.real]
  rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ _), hsum, ENNReal.toReal_one]

/-- Helper: decomposing the measure of a set `A` across the fibers of a finite measurable
partition `α`. -/
lemma sum_measureReal_inter_preimage (μ : Measure X) [IsFiniteMeasure μ] [Fintype ι]
    {α : X → ι} (hα : IsMeasurablePartition α) (A : Set X) :
    ∑ i : ι, μ.real (A ∩ α ⁻¹' {i}) = μ.real A := by
  have hmeas : ∀ i : ι, μ (A ∩ α ⁻¹' {i}) = (μ.restrict A) (α ⁻¹' {i}) := fun i ↦ by
    rw [Measure.restrict_apply (hα i), Set.inter_comm]
  have hsum : ∑ i : ι, μ (A ∩ α ⁻¹' {i}) = μ A := by
    simp_rw [hmeas]
    rw [← measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦
      hij (hxi.symm.trans hxj)) (fun i _ ↦ hα i)]
    have huniv : (⋃ i ∈ (Finset.univ : Finset ι), α ⁻¹' {i}) = Set.univ := by ext x; simp
    rw [huniv, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  simp_rw [Measure.real]
  rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ _), hsum]

/-- The Shannon entropy `H_μ(α) = ∑_i η(μ(α⁻¹(i)))` of a finite partition `α : X → ι`. -/
noncomputable def partEntropy (μ : Measure X) [Fintype ι] (α : X → ι) : ℝ :=
  ∑ i : ι, Real.negMulLog (μ.real (α ⁻¹' {i}))

/-- The conditional entropy `H_μ(β | α)` of a finite partition `β` given a finite partition `α`. -/
noncomputable def condEntropy (μ : Measure X) [Fintype ι] [Fintype κ]
    (β : X → κ) (α : X → ι) : ℝ :=
  ∑ i : ι, μ.real (α ⁻¹' {i}) *
    ∑ j : κ, Real.negMulLog (μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j}) / μ.real (α ⁻¹' {i}))

/-- Nonnegativity of partition entropy: `0 ≤ H(α)`. -/
theorem partEntropy_nonneg (μ : Measure X) [IsProbabilityMeasure μ] [Fintype ι] (α : X → ι) :
    0 ≤ partEntropy μ α := by
  refine Finset.sum_nonneg fun i _ ↦ Real.negMulLog_nonneg measureReal_nonneg ?_
  calc μ.real (α ⁻¹' {i}) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := by simp [Measure.real]

/-- Upper bound on partition entropy: `H(α) ≤ log |ι|`. -/
theorem partEntropy_le_log_card (μ : Measure X) [IsProbabilityMeasure μ] [Fintype ι]
    {α : X → ι} (hα : IsMeasurablePartition α) :
    partEntropy μ α ≤ Real.log (Fintype.card ι) := by
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : μ Set.univ = 0 := by rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), measure_empty]
    simp at this
  have hι : (Finset.univ : Finset ι).Nonempty := ⟨α (Classical.arbitrary X), Finset.mem_univ _⟩
  simpa [partEntropy, Finset.card_univ] using
    sum_negMulLog_le_log_card Finset.univ hι
      (fun i _ ↦ measureReal_nonneg)
      (sum_measureReal_preimage_eq_one μ hα)

/-- Invariance of partition entropy under relabeling by a bijection `e : ι ≃ κ`. -/
theorem partEntropy_comp_equiv (μ : Measure X) [Fintype ι] [Fintype κ]
    (α : X → ι) (e : ι ≃ κ) :
    partEntropy μ (e ∘ α) = partEntropy μ α := by
  unfold partEntropy
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpre : (e ∘ α) ⁻¹' {e i} = α ⁻¹' {i} := by
    ext x
    simp
  rw [hpre]

/-- Invariance of partition entropy under a measure-preserving map `T : X → Y`. -/
theorem partEntropy_comp_measurePreserving {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hT : MeasurePreserving T μ ν) [Fintype ι] {α : Y → ι} (hα : IsMeasurablePartition α) :
    partEntropy μ (α ∘ T) = partEntropy ν α := by
  unfold partEntropy
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.preimage_comp, hT.measureReal_preimage (hα i).nullMeasurableSet]

/-- Invariance of partition entropy under a measure-preserving measurable equivalence
(requires no measurability assumption on `α`). -/
lemma partEntropy_comp_measurableEquiv {μ : Measure X} {ν : Measure Y} (φ : X ≃ᵐ Y)
    (hφ : MeasurePreserving φ μ ν) [Fintype ι] (α : Y → ι) :
    partEntropy μ (α ∘ φ) = partEntropy ν α := by
  unfold partEntropy
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.preimage_comp, Measure.real, Measure.real, ← hφ.map_eq, φ.map_apply]

/-- Partition entropy depends only on the almost-everywhere equivalence class of a partition. -/
lemma partEntropy_congr_ae {μ : Measure X} [Fintype ι] {α β : X → ι} (h : α =ᵐ[μ] β) :
    partEntropy μ α = partEntropy μ β := by
  unfold partEntropy
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hset : (α ⁻¹' {i} : Set X) =ᵐ[μ] β ⁻¹' {i} := by
    filter_upwards [h] with x hx
    simp [hx]
  rw [Measure.real, Measure.real, measure_congr hset]

/-- Monotonicity under refinement: if `β` refines `α` (i.e. `α = g ∘ β`), then `H(α) ≤ H(β)`. -/
theorem partEntropy_comp_le (μ : Measure X) [IsFiniteMeasure μ] [Fintype ι] [Fintype κ]
    {β : X → κ} (hβ : IsMeasurablePartition β) (g : κ → ι) :
    partEntropy μ (g ∘ β) ≤ partEntropy μ β := by
  classical
  unfold partEntropy
  have hfiber : ∀ i : ι, μ.real ((g ∘ β) ⁻¹' {i}) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ g j = i), μ.real (β ⁻¹' {j}) := fun i ↦ by
    have hpre : (g ∘ β) ⁻¹' {i} = ⋃ j ∈ Finset.univ.filter (fun j ↦ g j = i), β ⁻¹' {j} := by
      ext x
      simp [eq_comm]
    rw [hpre, Measure.real]
    rw [measure_biUnion_finset (fun j₁ _ j₂ _ hne ↦ Set.disjoint_left.mpr fun x h₁ h₂ ↦
      hne (h₁.symm.trans h₂)) (fun j _ ↦ hβ j)]
    rw [ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ _)]
    rfl
  calc ∑ i : ι, Real.negMulLog (μ.real ((g ∘ β) ⁻¹' {i}))
      = ∑ i : ι, Real.negMulLog
          (∑ j ∈ Finset.univ.filter (fun j ↦ g j = i), μ.real (β ⁻¹' {j})) := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hfiber i]
    _ ≤ ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ g j = i),
          Real.negMulLog (μ.real (β ⁻¹' {j})) :=
        Finset.sum_le_sum fun i _ ↦
          negMulLog_sum_le_sum_negMulLog _ fun j _ ↦ measureReal_nonneg
    _ = ∑ j : κ, Real.negMulLog (μ.real (β ⁻¹' {j})) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Chain rule for partition entropy: `H(α ∨ β) = H(α) + H(β | α)`. -/
theorem partEntropy_join_eq_add_condEntropy (μ : Measure X) [IsFiniteMeasure μ]
    [Fintype ι] [Fintype κ] {α : X → ι} {β : X → κ} (hβ : IsMeasurablePartition β) :
    partEntropy μ (partJoin α β) = partEntropy μ α + condEntropy μ β α := by
  unfold partEntropy condEntropy
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpre : ∀ j : κ, partJoin α β ⁻¹' {(i, j)} = α ⁻¹' {i} ∩ β ⁻¹' {j} := fun j ↦ by
    ext x
    simp [partJoin]
  simp_rw [hpre]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := α ⁻¹' {i})) with h0 | hpos
  · have hzero : ∀ j : κ, μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j}) = 0 := fun j ↦
      le_antisymm (by rw [h0]; exact measureReal_mono Set.inter_subset_left) measureReal_nonneg
    simp [← h0, hzero]
  · have hne : μ.real (α ⁻¹' {i}) ≠ 0 := hpos.ne'
    have hsumj : ∑ j : κ, μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j}) = μ.real (α ⁻¹' {i}) :=
      sum_measureReal_inter_preimage μ hβ (α ⁻¹' {i})
    have hterm : ∀ j : κ,
        Real.negMulLog (μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j})) =
          (μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j}) / μ.real (α ⁻¹' {i})) *
            Real.negMulLog (μ.real (α ⁻¹' {i})) +
          μ.real (α ⁻¹' {i}) *
            Real.negMulLog (μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j}) / μ.real (α ⁻¹' {i})) := fun j ↦ by
      conv_lhs => rw [← mul_div_cancel₀ (μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j})) hne]
      exact Real.negMulLog_mul (μ.real (α ⁻¹' {i}))
        (μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j}) / μ.real (α ⁻¹' {i}))
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_div, hsumj, div_self hne, one_mul, ← Finset.mul_sum]

/-- Nonnegativity of conditional entropy: `0 ≤ H(β | α)`. -/
lemma condEntropy_nonneg (μ : Measure X) [IsFiniteMeasure μ] [Fintype ι] [Fintype κ]
    (β : X → κ) (α : X → ι) :
    0 ≤ condEntropy μ β α := by
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg measureReal_nonneg <| Finset.sum_nonneg fun j _ ↦ ?_
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := α ⁻¹' {i})) with h0 | hpos
  · simp [← h0]
  · refine Real.negMulLog_nonneg (div_nonneg measureReal_nonneg hpos.le) ?_
    exact (div_le_one hpos).mpr (measureReal_mono Set.inter_subset_left)

/-- Conditioning on a finer partition reduces conditional entropy:
`H(β | α) ≤ H(β | g ∘ α)`. -/
lemma condEntropy_le_comp (μ : Measure X) [IsFiniteMeasure μ]
    [Fintype ι] [Fintype κ] [Fintype τ]
    {β : X → κ} {α : X → ι} (hα : IsMeasurablePartition α) (g : ι → τ) :
    condEntropy μ β α ≤ condEntropy μ β (g ∘ α) := by
  classical
  unfold condEntropy
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  let F : Finset ι := Finset.univ.filter (fun i ↦ g i = t)
  have hpre_t : (g ∘ α) ⁻¹' {t} = ⋃ i ∈ F, α ⁻¹' {i} := by
    ext x
    simp [F, eq_comm]
  have hr : μ.real ((g ∘ α) ⁻¹' {t}) = ∑ i ∈ F, μ.real (α ⁻¹' {i}) := by
    rw [hpre_t, Measure.real,
      measure_biUnion_finset (fun i₁ _ i₂ _ hne ↦ Set.disjoint_left.mpr fun x h₁ h₂ ↦
        hne (h₁.symm.trans h₂)) (fun i _ ↦ hα i),
      ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ _)]
    rfl
  have hrj : ∀ j : κ, μ.real ((g ∘ α) ⁻¹' {t} ∩ β ⁻¹' {j}) =
      ∑ i ∈ F, μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j}) := fun j ↦ by
    have hpre_tj : (g ∘ α) ⁻¹' {t} ∩ β ⁻¹' {j} = ⋃ i ∈ F, α ⁻¹' {i} ∩ β ⁻¹' {j} := by
      ext x
      simp [F, eq_comm]
    rw [hpre_tj, Measure.real]
    have hmeas : ∀ i ∈ F, μ (α ⁻¹' {i} ∩ β ⁻¹' {j}) = (μ.restrict (β ⁻¹' {j})) (α ⁻¹' {i}) :=
      fun i _ ↦ by rw [Measure.restrict_apply (hα i)]
    have hsum : μ (⋃ i ∈ F, α ⁻¹' {i} ∩ β ⁻¹' {j}) = ∑ i ∈ F, μ (α ⁻¹' {i} ∩ β ⁻¹' {j}) := by
      have hunion_eq : (⋃ i ∈ F, α ⁻¹' {i} ∩ β ⁻¹' {j}) = (⋃ i ∈ F, α ⁻¹' {i}) ∩ β ⁻¹' {j} := by
        ext x; simp
      rw [hunion_eq, ← Measure.restrict_apply (Finset.measurableSet_biUnion F fun i _ ↦ hα i),
        measure_biUnion_finset (fun i₁ _ i₂ _ hne ↦ Set.disjoint_left.mpr fun x h₁ h₂ ↦
          hne (h₁.symm.trans h₂)) (fun i _ ↦ hα i)]
      exact Finset.sum_congr rfl fun i hi ↦ (hmeas i hi).symm
    rw [hsum, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ _)]
    rfl
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := (g ∘ α) ⁻¹' {t})) with hrt0 | hrt_pos
  · have hpi0 : ∀ i ∈ F, μ.real (α ⁻¹' {i}) = 0 := fun i hi ↦
      le_antisymm (by
        rw [hrt0, hr]
        exact Finset.single_le_sum (f := fun i ↦ μ.real (α ⁻¹' {i}))
          (fun _ _ ↦ measureReal_nonneg) hi) measureReal_nonneg
    rw [← hrt0, zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun i hi ↦ by rw [hpi0 i hi, zero_mul])
  · have hrt_ne : μ.real ((g ∘ α) ⁻¹' {t}) ≠ 0 := hrt_pos.ne'
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let Fpos : Finset ι := F.filter (fun i ↦ 0 < μ.real (α ⁻¹' {i}))
    have hsum_Fpos : ∑ i ∈ Fpos, μ.real (α ⁻¹' {i}) = μ.real ((g ∘ α) ⁻¹' {t}) := by
      rw [hr]
      refine Finset.sum_subset (Finset.filter_subset _ F) fun i hi hnot ↦ ?_
      simp only [Fpos, Finset.mem_filter, hi, true_and, not_lt] at hnot
      exact le_antisymm hnot measureReal_nonneg
    have hsum_Fpos_j : ∑ i ∈ Fpos, μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j}) =
        μ.real ((g ∘ α) ⁻¹' {t} ∩ β ⁻¹' {j}) := by
      rw [hrj j]
      refine Finset.sum_subset (Finset.filter_subset _ F) fun i hi hnot ↦ ?_
      simp only [Fpos, Finset.mem_filter, hi, true_and, not_lt] at hnot
      have hpi0 : μ.real (α ⁻¹' {i}) = 0 := le_antisymm hnot measureReal_nonneg
      exact le_antisymm (by rw [← hpi0]; exact measureReal_mono Set.inter_subset_left)
        measureReal_nonneg
    have hlhs : ∑ i ∈ F, μ.real (α ⁻¹' {i}) *
          Real.negMulLog (μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j}) / μ.real (α ⁻¹' {i})) =
        ∑ i ∈ Fpos, μ.real (α ⁻¹' {i}) *
          Real.negMulLog (μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j}) / μ.real (α ⁻¹' {i})) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ F) fun i hi hnot ↦ ?_
      simp only [Fpos, Finset.mem_filter, hi, true_and, not_lt] at hnot
      have hpi0 : μ.real (α ⁻¹' {i}) = 0 := le_antisymm hnot measureReal_nonneg
      simp [hpi0]
    rw [hlhs]
    have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := Fpos)
      (w := fun i ↦ μ.real (α ⁻¹' {i}) / μ.real ((g ∘ α) ⁻¹' {t}))
      (p := fun i ↦ μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j}) / μ.real (α ⁻¹' {i}))
      (fun i _ ↦ div_nonneg measureReal_nonneg hrt_pos.le)
      (by rw [← Finset.sum_div, hsum_Fpos, div_self hrt_ne])
      (fun i _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
    simp only [smul_eq_mul] at hjensen
    have hinside : ∑ i ∈ Fpos,
        μ.real (α ⁻¹' {i}) / μ.real ((g ∘ α) ⁻¹' {t}) *
          (μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j}) / μ.real (α ⁻¹' {i})) =
        μ.real ((g ∘ α) ⁻¹' {t} ∩ β ⁻¹' {j}) / μ.real ((g ∘ α) ⁻¹' {t}) := by
      have hterm : ∀ i ∈ Fpos,
          μ.real (α ⁻¹' {i}) / μ.real ((g ∘ α) ⁻¹' {t}) *
            (μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j}) / μ.real (α ⁻¹' {i})) =
          μ.real (α ⁻¹' {i} ∩ β ⁻¹' {j}) / μ.real ((g ∘ α) ⁻¹' {t}) := fun i hi ↦ by
        have hpi : μ.real (α ⁻¹' {i}) ≠ 0 := (Finset.mem_filter.mp hi).2.ne'
        field_simp [hpi, hrt_ne]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hsum_Fpos_j]
    rw [hinside] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hrt_pos.le
    rw [Finset.mul_sum] at hmul
    refine (le_of_eq ?_).trans hmul
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hrt_ne]

/-- Conditioning reduces entropy: `H(β | α) ≤ H(β)`. -/
theorem condEntropy_le (μ : Measure X) [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ]
    {β : X → κ} {α : X → ι} (hα : IsMeasurablePartition α) :
    condEntropy μ β α ≤ partEntropy μ β := by
  have h := condEntropy_le_comp μ hα (fun _ : ι ↦ ()) (β := β)
  refine h.trans_eq ?_
  unfold condEntropy partEntropy
  simp only [Fintype.sum_unique]
  have huniv : ((fun _ : ι ↦ ()) ∘ α) ⁻¹' {()} = Set.univ := by ext x; simp
  rw [huniv]
  simp [Measure.real]

/-- Subadditivity of partition entropy: `H(α ∨ β) ≤ H(α) + H(β)`. -/
theorem partEntropy_join_le (μ : Measure X) [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ]
    {α : X → ι} {β : X → κ} (hα : IsMeasurablePartition α) (hβ : IsMeasurablePartition β) :
    partEntropy μ (partJoin α β) ≤ partEntropy μ α + partEntropy μ β := by
  rw [partEntropy_join_eq_add_condEntropy μ hβ]
  linarith [condEntropy_le μ hα (β := β)]

/-- Chain rule for conditional entropy: `H(β₁ ∨ β₂ | γ) = H(β₁ | γ) + H(β₂ | γ ∨ β₁)`. -/
lemma condEntropy_join_eq (μ : Measure X) [IsFiniteMeasure μ]
    [Fintype ι] [Fintype κ] [Fintype τ]
    {β₁ : X → ι} {β₂ : X → κ} {γ : X → τ}
    (hβ₁ : IsMeasurablePartition β₁) (hβ₂ : IsMeasurablePartition β₂) :
    condEntropy μ (partJoin β₁ β₂) γ = condEntropy μ β₁ γ + condEntropy μ β₂ (partJoin γ β₁) := by
  have h1 := partEntropy_join_eq_add_condEntropy μ (α := γ) (β := partJoin β₁ β₂) (hβ₁.partJoin hβ₂)
  have h2 := partEntropy_join_eq_add_condEntropy μ (α := partJoin γ β₁) (β := β₂) hβ₂
  have h3 := partEntropy_join_eq_add_condEntropy μ (α := γ) (β := β₁) hβ₁
  have hassoc : partEntropy μ (partJoin γ (partJoin β₁ β₂)) =
      partEntropy μ (partJoin (partJoin γ β₁) β₂) := by
    have heq : partJoin (partJoin γ β₁) β₂ =
        (Equiv.prodAssoc τ ι κ).symm ∘ partJoin γ (partJoin β₁ β₂) := rfl
    rw [heq, partEntropy_comp_equiv]
  linarith

/-- Subadditivity of conditional entropy with respect to joins:
`H(β₁ ∨ β₂ | α₁ ∨ α₂) ≤ H(β₁ | α₁) + H(β₂ | α₂)`. -/
lemma condEntropy_join_le {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (μ : Measure X) [IsFiniteMeasure μ]
    {β₁ : X → κ₁} {β₂ : X → κ₂} {α₁ : X → ι₁} {α₂ : X → ι₂}
    (hβ₁ : IsMeasurablePartition β₁) (hβ₂ : IsMeasurablePartition β₂)
    (hα₁ : IsMeasurablePartition α₁) (hα₂ : IsMeasurablePartition α₂) :
    condEntropy μ (partJoin β₁ β₂) (partJoin α₁ α₂) ≤
      condEntropy μ β₁ α₁ + condEntropy μ β₂ α₂ := by
  rw [condEntropy_join_eq μ hβ₁ hβ₂]
  have h1 : condEntropy μ β₁ (partJoin α₁ α₂) ≤ condEntropy μ β₁ α₁ :=
    condEntropy_le_comp μ (hα₁.partJoin hα₂) Prod.fst
  have h2 : condEntropy μ β₂ (partJoin (partJoin α₁ α₂) β₁) ≤ condEntropy μ β₂ α₂ :=
    condEntropy_le_comp μ ((hα₁.partJoin hα₂).partJoin hβ₁) (fun p ↦ p.1.2)
  linarith

/-- Invariance of conditional entropy under a measure-preserving map. -/
lemma condEntropy_comp_measurePreserving {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hT : MeasurePreserving T μ ν) [Fintype ι] [Fintype κ]
    {β : Y → κ} {α : Y → ι} (hβ : IsMeasurablePartition β) (hα : IsMeasurablePartition α) :
    condEntropy μ (β ∘ T) (α ∘ T) = condEntropy ν β α := by
  unfold condEntropy
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.preimage_comp, hT.measureReal_preimage (hα i).nullMeasurableSet]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinter : T ⁻¹' (α ⁻¹' {i}) ∩ (β ∘ T) ⁻¹' {j} = T ⁻¹' (α ⁻¹' {i} ∩ β ⁻¹' {j}) := rfl
  rw [hinter, hT.measureReal_preimage ((hα i).inter (hβ j)).nullMeasurableSet]

/-- Additivity of partition entropy for independent partitions:
if `α` and `β` are independent (`IndepFun α β μ`), then `H(α ∨ β) = H(α) + H(β)`. -/
theorem partEntropy_join_eq_add_of_indepFun (μ : Measure X) [IsProbabilityMeasure μ]
    [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
    [MeasurableSingletonClass ι] [MeasurableSingletonClass κ]
    {α : X → ι} {β : X → κ} (hα : IsMeasurablePartition α) (hβ : IsMeasurablePartition β)
    (hind : ProbabilityTheory.IndepFun α β μ) :
    partEntropy μ (partJoin α β) = partEntropy μ α + partEntropy μ β := by
  unfold partEntropy
  rw [Fintype.sum_prod_type]
  have hmul : ∀ (i : ι) (j : κ),
      μ.real (partJoin α β ⁻¹' {(i, j)}) = μ.real (α ⁻¹' {i}) * μ.real (β ⁻¹' {j}) := fun i j ↦ by
    have hpre : partJoin α β ⁻¹' {(i, j)} = α ⁻¹' {i} ∩ β ⁻¹' {j} := by ext x; simp [partJoin]
    rw [hpre, Measure.real, Measure.real, Measure.real,
      hind.measure_inter_preimage_eq_mul {i} {j} (measurableSet_singleton i)
        (measurableSet_singleton j),
      ENNReal.toReal_mul]
  simp_rw [hmul, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_measureReal_preimage_eq_one μ hβ, one_mul,
    ← Finset.sum_mul, sum_measureReal_preimage_eq_one μ hα, one_mul]

/-- Fano's inequality for partitions into `Fin m`: if `ε = μ({x | γ x ≠ β x})`, then
`H(γ | β) ≤ η(1 - ε) + η(ε) + ε * log m`. -/
theorem condEntropy_le_fano (μ : Measure X) [IsProbabilityMeasure μ] {m : ℕ}
    {γ β : X → Fin m} (hγ : IsMeasurablePartition γ) (hβ : IsMeasurablePartition β) :
    condEntropy μ γ β ≤
      Real.negMulLog (1 - μ.real {x | γ x ≠ β x}) +
        Real.negMulLog (μ.real {x | γ x ≠ β x}) +
        μ.real {x | γ x ≠ β x} * Real.log m := by
  classical
  have hdiag : ∑ j : Fin m, μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {j}) = 1 - μ.real {x | γ x ≠ β x} := by
    have hdisj : Pairwise (Disjoint on fun j : Fin m ↦ β ⁻¹' {j} ∩ γ ⁻¹' {j}) :=
      fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun x ⟨h₁, _⟩ ⟨h₂, _⟩ ↦ hne (h₁.symm.trans h₂)
    have hunion : (⋃ j : Fin m, β ⁻¹' {j} ∩ γ ⁻¹' {j}) = {x | γ x ≠ β x}ᶜ := by
      ext x
      simp [eq_comm]
    have hmeas_eq : MeasurableSet {x | γ x ≠ β x}ᶜ := by
      rw [← hunion]
      exact MeasurableSet.iUnion fun j ↦ (hβ j).inter (hγ j)
    have hmeas_ne : MeasurableSet {x | γ x ≠ β x} := by
      simpa using hmeas_eq.compl
    have hsum : ∑ j : Fin m, μ (β ⁻¹' {j} ∩ γ ⁻¹' {j}) = μ {x | γ x ≠ β x}ᶜ := by
      rw [← measure_biUnion_finset (fun j₁ _ j₂ _ hne ↦ hdisj hne)
        (fun j _ ↦ (hβ j).inter (hγ j))]
      have hunion' : (⋃ j ∈ (Finset.univ : Finset (Fin m)), β ⁻¹' {j} ∩ γ ⁻¹' {j}) =
          {x | γ x ≠ β x}ᶜ := by
        ext x; simp [eq_comm]
      rw [hunion']
    simp_rw [Measure.real]
    rw [← ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ _), hsum,
      prob_compl_eq_one_sub hmeas_ne,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hoff : ∑ j : Fin m, ∑ i ∈ Finset.univ.erase j, μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {i}) =
      μ.real {x | γ x ≠ β x} := by
    have htot : ∀ j : Fin m,
        μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {j}) +
          ∑ i ∈ Finset.univ.erase j, μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {i}) =
        μ.real (β ⁻¹' {j}) := fun j ↦ by
      rw [Finset.add_sum_erase Finset.univ (fun i ↦ μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {i}))
        (Finset.mem_univ j)]
      exact sum_measureReal_inter_preimage μ hγ (β ⁻¹' {j})
    have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ htot j
    rw [Finset.sum_add_distrib, sum_measureReal_preimage_eq_one μ hβ, hdiag] at hsum
    linarith
  unfold condEntropy
  have hsplit : ∀ j : Fin m,
      μ.real (β ⁻¹' {j}) *
        ∑ i : Fin m, Real.negMulLog (μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {i}) / μ.real (β ⁻¹' {j})) =
      μ.real (β ⁻¹' {j}) *
        Real.negMulLog (μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {j}) / μ.real (β ⁻¹' {j})) +
      μ.real (β ⁻¹' {j}) *
        ∑ i ∈ Finset.univ.erase j,
          Real.negMulLog (μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {i}) / μ.real (β ⁻¹' {j})) := fun j ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), mul_add]
  rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib]
  let Jpos : Finset (Fin m) := Finset.univ.filter (fun j ↦ 0 < μ.real (β ⁻¹' {j}))
  have hsum_Jpos : ∑ j ∈ Jpos, μ.real (β ⁻¹' {j}) = 1 := by
    rw [← sum_measureReal_preimage_eq_one μ hβ]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
    simp only [Jpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact le_antisymm hnot measureReal_nonneg
  have hdiag_le :
      ∑ j : Fin m, μ.real (β ⁻¹' {j}) *
        Real.negMulLog (μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {j}) / μ.real (β ⁻¹' {j})) ≤
      Real.negMulLog (1 - μ.real {x | γ x ≠ β x}) := by
    have hred : ∑ j : Fin m, μ.real (β ⁻¹' {j}) *
          Real.negMulLog (μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {j}) / μ.real (β ⁻¹' {j})) =
        ∑ j ∈ Jpos, μ.real (β ⁻¹' {j}) *
          Real.negMulLog (μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {j}) / μ.real (β ⁻¹' {j})) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
      simp only [Jpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hj0 : μ.real (β ⁻¹' {j}) = 0 := le_antisymm hnot measureReal_nonneg
      simp [hj0]
    rw [hred]
    have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := Jpos)
      (w := fun j ↦ μ.real (β ⁻¹' {j}))
      (p := fun j ↦ μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {j}) / μ.real (β ⁻¹' {j}))
      (fun j _ ↦ measureReal_nonneg) hsum_Jpos
      (fun j _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
    simp only [smul_eq_mul] at hjensen
    refine hjensen.trans_eq ?_
    congr 1
    have hcancel : ∀ j ∈ Jpos,
        μ.real (β ⁻¹' {j}) * (μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {j}) / μ.real (β ⁻¹' {j})) =
          μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {j}) := fun j hj ↦
      mul_div_cancel₀ _ (Finset.mem_filter.mp hj).2.ne'
    rw [Finset.sum_congr rfl hcancel, ← hdiag]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
    simp only [Jpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    have hj0 : μ.real (β ⁻¹' {j}) = 0 := le_antisymm hnot measureReal_nonneg
    exact le_antisymm (by rw [← hj0]; exact measureReal_mono Set.inter_subset_left)
      measureReal_nonneg
  have hoff_le :
      ∑ j : Fin m, μ.real (β ⁻¹' {j}) *
        ∑ i ∈ Finset.univ.erase j,
          Real.negMulLog (μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {i}) / μ.real (β ⁻¹' {j})) ≤
      Real.negMulLog (μ.real {x | γ x ≠ β x}) +
        μ.real {x | γ x ≠ β x} * Real.log m := by
    let r : Fin m → ℝ := fun j ↦
      (∑ i ∈ Finset.univ.erase j, μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {i})) / μ.real (β ⁻¹' {j})
    have hstep1 : ∀ j : Fin m,
        μ.real (β ⁻¹' {j}) *
          ∑ i ∈ Finset.univ.erase j,
            Real.negMulLog (μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {i}) / μ.real (β ⁻¹' {j})) ≤
        μ.real (β ⁻¹' {j}) * Real.negMulLog (r j) +
          (∑ i ∈ Finset.univ.erase j, μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {i})) * Real.log m := fun j ↦ by
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := β ⁻¹' {j})) with hj0 | hjpos
      · have hzero : ∀ i ∈ Finset.univ.erase j, μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {i}) = 0 := fun i _ ↦
          le_antisymm (by rw [hj0]; exact measureReal_mono Set.inter_subset_left) measureReal_nonneg
        simp [← hj0, Finset.sum_eq_zero hzero]
      · have hbound := sum_negMulLog_le_add_mul_log_card (Finset.univ.erase j)
          (x := fun i ↦ μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {i}) / μ.real (β ⁻¹' {j}))
          (fun i _ ↦ div_nonneg measureReal_nonneg hjpos.le)
        rw [← Finset.sum_div] at hbound
        have hcard_le : Real.log ((Finset.univ.erase j).card : ℝ) ≤ Real.log (m : ℝ) := by
          rcases Nat.eq_zero_or_pos (Finset.univ.erase j).card with hc0 | hcpos
          · rw [hc0, Nat.cast_zero, Real.log_zero]
            exact Real.log_nonneg (by
              have hm1 : 1 ≤ m := Fin.pos j
              exact_mod_cast hm1)
          · refine Real.log_le_log (Nat.cast_pos.mpr hcpos) ?_
            have hle : (Finset.univ.erase j).card ≤ m := by
              calc (Finset.univ.erase j).card ≤ (Finset.univ : Finset (Fin m)).card :=
                    Finset.card_le_card (Finset.erase_subset _ _)
                _ = m := by simp
            exact_mod_cast hle
        have hmul := mul_le_mul_of_nonneg_left hbound hjpos.le
        refine hmul.trans ?_
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hjpos.ne']
        have hnonneg : 0 ≤ ∑ i ∈ Finset.univ.erase j, μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {i}) :=
          Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
        nlinarith [mul_le_mul_of_nonneg_left hcard_le hnonneg]
    calc ∑ j : Fin m, μ.real (β ⁻¹' {j}) *
            ∑ i ∈ Finset.univ.erase j,
              Real.negMulLog (μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {i}) / μ.real (β ⁻¹' {j}))
        ≤ ∑ j : Fin m, (μ.real (β ⁻¹' {j}) * Real.negMulLog (r j) +
            (∑ i ∈ Finset.univ.erase j, μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {i})) * Real.log m) :=
          Finset.sum_le_sum fun j _ ↦ hstep1 j
      _ = (∑ j : Fin m, μ.real (β ⁻¹' {j}) * Real.negMulLog (r j)) +
            μ.real {x | γ x ≠ β x} * Real.log m := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hoff]
      _ ≤ Real.negMulLog (μ.real {x | γ x ≠ β x}) +
            μ.real {x | γ x ≠ β x} * Real.log m := by
          gcongr
          have hred : ∑ j : Fin m, μ.real (β ⁻¹' {j}) * Real.negMulLog (r j) =
              ∑ j ∈ Jpos, μ.real (β ⁻¹' {j}) * Real.negMulLog (r j) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
            simp only [Jpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            have hj0 : μ.real (β ⁻¹' {j}) = 0 := le_antisymm hnot measureReal_nonneg
            simp [hj0]
          rw [hred]
          have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := Jpos)
            (w := fun j ↦ μ.real (β ⁻¹' {j})) (p := r)
            (fun j _ ↦ measureReal_nonneg) hsum_Jpos
            (fun j _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
              measureReal_nonneg)
          simp only [smul_eq_mul] at hjensen
          refine hjensen.trans_eq ?_
          congr 1
          have hcancel : ∀ j ∈ Jpos,
              μ.real (β ⁻¹' {j}) * r j =
                ∑ i ∈ Finset.univ.erase j, μ.real (β ⁻¹' {j} ∩ γ ⁻¹' {i}) := fun j hj ↦
            mul_div_cancel₀ _ (Finset.mem_filter.mp hj).2.ne'
          rw [Finset.sum_congr rfl hcancel, ← hoff]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
          simp only [Jpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          have hj0 : μ.real (β ⁻¹' {j}) = 0 := le_antisymm hnot measureReal_nonneg
          exact Finset.sum_eq_zero fun i _ ↦
            le_antisymm (by rw [← hj0]; exact measureReal_mono Set.inter_subset_left)
              measureReal_nonneg
  linarith

end PartitionEntropy

/-! ### Section 3: Dynamical entropy `h(T, α)` and Kolmogorov–Sinai metric entropy `h(T)` -/

section DynamicalEntropy

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {ι κ : Type*}

/-- The `n`-step dynamical join `⋁_{k < n} T⁻ᵏ α`, represented as a map `X → (Fin n → ι)`. -/
def dynJoin (T : X → X) (α : X → ι) (n : ℕ) : X → (Fin n → ι) :=
  fun x k ↦ α (T^[k] x)

lemma IsMeasurablePartition.dynJoin {T : X → X} (hT : Measurable T)
    {α : X → ι} (hα : IsMeasurablePartition α) (n : ℕ) :
    IsMeasurablePartition (SovietLean.Kolmogorov1958.dynJoin T α n) := by
  intro w
  have hpre : SovietLean.Kolmogorov1958.dynJoin T α n ⁻¹' {w} =
      ⋂ k : Fin n, (T^[k]) ⁻¹' (α ⁻¹' {w k}) := by
    ext x
    simp [SovietLean.Kolmogorov1958.dynJoin, funext_iff]
  rw [hpre]
  exact MeasurableSet.iInter fun k ↦ (hT.iterate k) (hα (w k))

/-- The `n`-step dynamical partition entropy `a_n = H_μ(⋁_{k < n} T⁻ᵏ α)`. -/
noncomputable def dynEntropy (μ : Measure X) (T : X → X) [Fintype ι] (α : X → ι) (n : ℕ) : ℝ :=
  partEntropy μ (dynJoin T α n)

/-- The dynamical entropy rate `h_μ(T, α) = inf_{n ≥ 1} H_μ(⋁_{k < n} T⁻ᵏ α) / n`. -/
noncomputable def dynEntropyRate (μ : Measure X) (T : X → X) [Fintype ι] (α : X → ι) : ℝ :=
  sInf ((fun n : ℕ ↦ dynEntropy μ T α n / (n : ℝ)) '' Set.Ici 1)

/-- The **Kolmogorov–Sinai metric entropy** `h_μ(T) = sup_α h_μ(T, α) ∈ [0, ∞]`, where the
supremum is taken over all finite measurable partitions `α : X → Fin k`. -/
noncomputable def ksEntropy (μ : Measure X) (T : X → X) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (α : X → Fin k) (_ : IsMeasurablePartition α),
    ENNReal.ofReal (dynEntropyRate μ T α)

lemma dynEntropy_zero (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) [Fintype ι]
    (α : X → ι) : dynEntropy μ T α 0 = 0 := by
  unfold dynEntropy partEntropy
  simp only [Fintype.sum_unique]
  have huniv : dynJoin T α 0 ⁻¹' {default} = Set.univ := by
    ext x
    simp [funext_iff]
  rw [huniv]
  simp [Measure.real]

lemma dynEntropy_one (μ : Measure X) (T : X → X) [Fintype ι] (α : X → ι) :
    dynEntropy μ T α 1 = partEntropy μ α := by
  unfold dynEntropy
  let e : (Fin 1 → ι) ≃ ι := Equiv.funUnique (Fin 1) ι
  have hcomp : α = e ∘ dynJoin T α 1 := by
    ext x
    simp [e, dynJoin]
  exact (partEntropy_comp_equiv μ (dynJoin T α 1) e).symm.trans (by rw [← hcomp])

lemma dynEntropy_nonneg (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) [Fintype ι]
    (α : X → ι) (n : ℕ) : 0 ≤ dynEntropy μ T α n :=
  partEntropy_nonneg μ (dynJoin T α n)

lemma dynEntropy_comp_equiv (μ : Measure X) (T : X → X) [Fintype ι] [Fintype κ]
    (α : X → ι) (e : ι ≃ κ) (n : ℕ) :
    dynEntropy μ T (e ∘ α) n = dynEntropy μ T α n := by
  unfold dynEntropy
  have hcomp : dynJoin T (e ∘ α) n = (Equiv.piCongrRight fun _ : Fin n ↦ e) ∘ dynJoin T α n :=
    rfl
  rw [hcomp, partEntropy_comp_equiv]

lemma dynEntropyRate_comp_equiv (μ : Measure X) (T : X → X) [Fintype ι] [Fintype κ]
    (α : X → ι) (e : ι ≃ κ) :
    dynEntropyRate μ T (e ∘ α) = dynEntropyRate μ T α := by
  unfold dynEntropyRate
  simp_rw [dynEntropy_comp_equiv]

/-- Subadditivity of `n ↦ H_μ(⋁_{k < n} T⁻ᵏ α)` for a measure-preserving map `T`. -/
theorem dynEntropy_subadditive {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) [Fintype ι] {α : X → ι} (hα : IsMeasurablePartition α) :
    Subadditive (dynEntropy μ T α) := by
  intro m n
  let e : (Fin m → ι) × (Fin n → ι) ≃ (Fin (m + n) → ι) :=
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) ι).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl ι))
  have hcomp : dynJoin T α (m + n) = e ∘ partJoin (dynJoin T α m) (dynJoin T α n ∘ T^[m]) := by
    ext x k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [e, dynJoin, partJoin]
    · simp only [e, Function.comp_apply, Equiv.trans_apply, Equiv.arrowCongr_apply,
        Equiv.refl_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumArrowEquivProdArrow_symm_apply_inr, partJoin, dynJoin]
      rw [← Function.iterate_add_apply]
      simp only [Fin.val_natAdd, add_comm m j.1]
  unfold dynEntropy
  rw [hcomp, partEntropy_comp_equiv]
  have hjoin_le := partEntropy_join_le μ (hα.dynJoin hT.measurable m)
    ((hα.dynJoin hT.measurable n).comp_measurable (hT.measurable.iterate m))
  have hshift : partEntropy μ (dynJoin T α n ∘ T^[m]) = partEntropy μ (dynJoin T α n) :=
    partEntropy_comp_measurePreserving (hT.iterate m) (hα.dynJoin hT.measurable n)
  linarith

/-- Existence of the dynamical entropy rate `h(T, α) = lim_{n → ∞} H(⋁_{k < n} T⁻ᵏ α) / n`
via Fekete's subadditive lemma (`Subadditive.tendsto_lim`). -/
theorem tendsto_dynEntropy_div {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) [Fintype ι] {α : X → ι} (hα : IsMeasurablePartition α) :
    Tendsto (fun n : ℕ ↦ dynEntropy μ T α n / (n : ℝ)) atTop (𝓝 (dynEntropyRate μ T α)) := by
  have hsub := dynEntropy_subadditive hT hα
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ dynEntropy μ T α n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (dynEntropy_nonneg μ T α n) (Nat.cast_nonneg n)
  have hlim := hsub.tendsto_lim hbdd
  rw [Subadditive.lim] at hlim
  exact hlim

/-- Nonnegativity of the dynamical entropy rate: `0 ≤ h(T, α)`. -/
theorem dynEntropyRate_nonneg (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    [Fintype ι] (α : X → ι) :
    0 ≤ dynEntropyRate μ T α := by
  unfold dynEntropyRate
  refine Real.sInf_nonneg ?_
  rintro _ ⟨n, _, rfl⟩
  exact div_nonneg (dynEntropy_nonneg μ T α n) (Nat.cast_nonneg n)

/-- The dynamical entropy rate is bounded above by the single-step entropy: `h(T, α) ≤ H(α)`. -/
theorem dynEntropyRate_le_partEntropy (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    [Fintype ι] (α : X → ι) :
    dynEntropyRate μ T α ≤ partEntropy μ α := by
  unfold dynEntropyRate
  have hbdd : BddBelow ((fun n : ℕ ↦ dynEntropy μ T α n / (n : ℝ)) '' Set.Ici 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact div_nonneg (dynEntropy_nonneg μ T α n) (Nat.cast_nonneg n)
  calc sInf ((fun n : ℕ ↦ dynEntropy μ T α n / (n : ℝ)) '' Set.Ici 1)
      ≤ dynEntropy μ T α 1 / (1 : ℕ) := csInf_le hbdd ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩
    _ = partEntropy μ α := by simp [dynEntropy_one]

/-- Every finite measurable partition into any finite type `ι` (in any universe) has its
dynamical entropy rate bounded by the Kolmogorov–Sinai entropy `h(T)`. -/
theorem dynEntropyRate_le_ksEntropy (μ : Measure X) (T : X → X) [Fintype ι]
    {α : X → ι} (hα : IsMeasurablePartition α) :
    ENNReal.ofReal (dynEntropyRate μ T α) ≤ ksEntropy μ T := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hα' : IsMeasurablePartition (e ∘ α) := hα.comp_left e
  rw [← dynEntropyRate_comp_equiv μ T α e]
  exact le_iSup_of_le (Fintype.card ι) (le_iSup_of_le (e ∘ α) (le_iSup_of_le hα' le_rfl))

/-- Continuity/triangle bound for dynamical entropy rate:
`h(T, γ) ≤ h(T, β) + H(γ | β)`. -/
theorem dynEntropyRate_le_add_condEntropy {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) [Fintype ι] [Fintype κ]
    {γ : X → ι} {β : X → κ} (hγ : IsMeasurablePartition γ) (hβ : IsMeasurablePartition β) :
    dynEntropyRate μ T γ ≤ dynEntropyRate μ T β + condEntropy μ γ β := by
  have hcond_step : ∀ n : ℕ,
      condEntropy μ (dynJoin T γ n) (dynJoin T β n) ≤ (n : ℝ) * condEntropy μ γ β := by
    intro n
    induction n with
    | zero =>
      have h0 : condEntropy μ (dynJoin T γ 0) (dynJoin T β 0) = 0 := by
        have h1 := partEntropy_join_eq_add_condEntropy μ (α := dynJoin T β 0)
          (β := dynJoin T γ 0) (hγ.dynJoin hT.measurable 0)
        have hj0 : partEntropy μ (partJoin (dynJoin T β 0) (dynJoin T γ 0)) = 0 := by
          unfold partEntropy
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_unique]
          have huniv : partJoin (dynJoin T β 0) (dynJoin T γ 0) ⁻¹' {(default, default)} =
              Set.univ := by
            ext x
            exact ⟨fun _ ↦ trivial, fun _ ↦
              Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
          rw [huniv]
          simp [Measure.real]
        have hb0 : partEntropy μ (dynJoin T β 0) = 0 := dynEntropy_zero μ T β
        linarith
      rw [h0, Nat.cast_zero, zero_mul]
    | succ n ih =>
      let eγ : ι × (Fin n → ι) ≃ (Fin (n + 1) → ι) := Fin.consEquiv (fun _ ↦ ι)
      let eβ : κ × (Fin n → κ) ≃ (Fin (n + 1) → κ) := Fin.consEquiv (fun _ ↦ κ)
      have hγ_eq : dynJoin T γ (n + 1) = eγ ∘ partJoin γ (dynJoin T γ n ∘ T) := by
        ext x k
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · simp [eγ, dynJoin, partJoin]
        · simp [eγ, dynJoin, partJoin, Function.iterate_succ_apply]
      have hβ_eq : dynJoin T β (n + 1) = eβ ∘ partJoin β (dynJoin T β n ∘ T) := by
        ext x k
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · simp [eβ, dynJoin, partJoin]
        · simp [eβ, dynJoin, partJoin, Function.iterate_succ_apply]
      have hrelabel : condEntropy μ (dynJoin T γ (n + 1)) (dynJoin T β (n + 1)) =
          condEntropy μ (partJoin γ (dynJoin T γ n ∘ T)) (partJoin β (dynJoin T β n ∘ T)) := by
        have h1 := partEntropy_join_eq_add_condEntropy μ
          (α := dynJoin T β (n + 1)) (β := dynJoin T γ (n + 1))
          (hγ.dynJoin hT.measurable (n + 1))
        have h2 := partEntropy_join_eq_add_condEntropy μ
          (α := partJoin β (dynJoin T β n ∘ T)) (β := partJoin γ (dynJoin T γ n ∘ T))
          (hγ.partJoin ((hγ.dynJoin hT.measurable n).comp_measurable hT.measurable))
        have hjoin_eq : partEntropy μ (partJoin (dynJoin T β (n + 1)) (dynJoin T γ (n + 1))) =
            partEntropy μ (partJoin (partJoin β (dynJoin T β n ∘ T))
              (partJoin γ (dynJoin T γ n ∘ T))) := by
          have hpair : partJoin (dynJoin T β (n + 1)) (dynJoin T γ (n + 1)) =
              (Equiv.prodCongr eβ eγ) ∘
                partJoin (partJoin β (dynJoin T β n ∘ T)) (partJoin γ (dynJoin T γ n ∘ T)) := by
            ext x
            · exact congrFun (congrFun hβ_eq x) _
            · exact congrFun (congrFun hγ_eq x) _
          rw [hpair, partEntropy_comp_equiv]
        have hβ_part : partEntropy μ (dynJoin T β (n + 1)) =
            partEntropy μ (partJoin β (dynJoin T β n ∘ T)) := by
          rw [hβ_eq, partEntropy_comp_equiv]
        linarith
      rw [hrelabel]
      have hle := condEntropy_join_le μ hγ
        ((hγ.dynJoin hT.measurable n).comp_measurable hT.measurable)
        hβ ((hβ.dynJoin hT.measurable n).comp_measurable hT.measurable)
      have hshift : condEntropy μ (dynJoin T γ n ∘ T) (dynJoin T β n ∘ T) =
          condEntropy μ (dynJoin T γ n) (dynJoin T β n) :=
        condEntropy_comp_measurePreserving hT (hγ.dynJoin hT.measurable n)
          (hβ.dynJoin hT.measurable n)
      push_cast
      linarith
  have hdiv_le : ∀ᶠ n : ℕ in atTop,
      dynEntropy μ T γ n / (n : ℝ) ≤ dynEntropy μ T β n / (n : ℝ) + condEntropy μ γ β := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : dynEntropy μ T γ n ≤ partEntropy μ (partJoin (dynJoin T β n) (dynJoin T γ n)) :=
      partEntropy_comp_le μ ((hβ.dynJoin hT.measurable n).partJoin (hγ.dynJoin hT.measurable n))
        Prod.snd
    rw [partEntropy_join_eq_add_condEntropy μ (hγ.dynJoin hT.measurable n)] at h1
    have h2 : dynEntropy μ T γ n ≤ dynEntropy μ T β n + (n : ℝ) * condEntropy μ γ β := by
      unfold dynEntropy at h1 ⊢
      linarith [hcond_step n]
    calc dynEntropy μ T γ n / (n : ℝ)
        ≤ (dynEntropy μ T β n + (n : ℝ) * condEntropy μ γ β) / (n : ℝ) :=
          div_le_div_of_nonneg_right h2 hn_pos.le
      _ = dynEntropy μ T β n / (n : ℝ) + condEntropy μ γ β := by
          rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
  exact le_of_tendsto_of_tendsto (tendsto_dynEntropy_div hT hγ)
    ((tendsto_dynEntropy_div hT hβ).add tendsto_const_nhds) hdiv_le

/-- Helper for metric isomorphism invariance: a measure-preserving conjugacy `φ : X ≃ᵐ Y`
implies `h_ν(S) ≤ h_μ(T)`. -/
private lemma ksEntropy_le_of_conjugate {μ : Measure X} {ν : Measure Y}
    {T : X → X} {S : Y → Y} (φ : X ≃ᵐ Y)
    (hφ : MeasurePreserving φ μ ν) (hconj : ∀ x, φ (T x) = S (φ x)) :
    ksEntropy ν S ≤ ksEntropy μ T := by
  have hiter : ∀ (n : ℕ) (x : X), φ (T^[n] x) = S^[n] (φ x) := fun n ↦ by
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hconj, ih]
  refine iSup_le fun k ↦ iSup_le fun β ↦ iSup_le fun hβ ↦ ?_
  have hpart_eq : ∀ n : ℕ, dynEntropy μ T (β ∘ φ) n = dynEntropy ν S β n := fun n ↦ by
    unfold dynEntropy
    have hdyn_eq : dynJoin T (β ∘ φ) n = dynJoin S β n ∘ φ := by
      ext x j
      simp [dynJoin, hiter]
    rw [hdyn_eq]
    exact partEntropy_comp_measurableEquiv φ hφ (dynJoin S β n)
  have hrate_eq : dynEntropyRate μ T (β ∘ φ) = dynEntropyRate ν S β := by
    unfold dynEntropyRate
    simp_rw [hpart_eq]
  rw [← hrate_eq]
  exact le_iSup_of_le k (le_iSup_of_le (β ∘ φ) (le_iSup_of_le (hβ.comp_measurable φ.measurable)
    le_rfl))

/-- **Kolmogorov's Main Theorem (1958) — Metric Isomorphism Invariance of Entropy.**
If `(X, μ, T)` and `(Y, ν, S)` are metrically isomorphic via a measure-preserving measurable
equivalence `φ : X ≃ᵐ Y` conjugating `T` and `S` (`φ ∘ T = S ∘ φ`), then their
Kolmogorov–Sinai entropies coincide: `h_μ(T) = h_ν(S)`. -/
theorem ksEntropy_eq_of_conjugate {μ : Measure X} {ν : Measure Y}
    {T : X → X} {S : Y → Y} (φ : X ≃ᵐ Y)
    (hφ : MeasurePreserving φ μ ν) (hconj : ∀ x, φ (T x) = S (φ x)) :
    ksEntropy μ T = ksEntropy ν S := by
  have hconj_symm : ∀ y, φ.symm (S y) = T (φ.symm y) := fun y ↦ by
    apply φ.injective
    simp [hconj]
  exact le_antisymm (ksEntropy_le_of_conjugate φ.symm (hφ.symm φ) hconj_symm)
    (ksEntropy_le_of_conjugate φ hφ hconj)

/-- Two measure-preserving systems `(X, μ, T)` and `(Y, ν, S)` are **mod-0 conjugate**
(almost-everywhere metrically isomorphic) if there exist measure-preserving maps `φ : X → Y`
and `ψ : Y → X` that are almost-everywhere mutual inverses and intertwine `T` and `S` almost
everywhere. -/
def IsModZeroConjugate (μ : Measure X) (T : X → X) (ν : Measure Y) (S : Y → Y) : Prop :=
  ∃ (φ : X → Y) (ψ : Y → X),
    MeasurePreserving φ μ ν ∧
    MeasurePreserving ψ ν μ ∧
    ψ ∘ φ =ᵐ[μ] id ∧
    φ ∘ ψ =ᵐ[ν] id ∧
    φ ∘ T =ᵐ[μ] S ∘ φ ∧
    ψ ∘ S =ᵐ[ν] T ∘ ψ

lemma IsModZeroConjugate.symm {μ : Measure X} {T : X → X} {ν : Measure Y} {S : Y → Y}
    (h : IsModZeroConjugate μ T ν S) : IsModZeroConjugate ν S μ T := by
  rcases h with ⟨φ, ψ, hφ, hψ, hψφ, hφψ, hφT, hψS⟩
  exact ⟨ψ, φ, hψ, hφ, hφψ, hψφ, hψS, hφT⟩

lemma IsModZeroConjugate.of_measurableEquiv {μ : Measure X} {ν : Measure Y}
    {T : X → X} {S : Y → Y} (φ : X ≃ᵐ Y) (hφ : MeasurePreserving φ μ ν)
    (hconj : ∀ x, φ (T x) = S (φ x)) :
    IsModZeroConjugate μ T ν S := by
  refine ⟨φ, φ.symm, hφ, hφ.symm φ,
    Filter.Eventually.of_forall fun x ↦ by simp,
    Filter.Eventually.of_forall fun y ↦ by simp,
    Filter.Eventually.of_forall fun x ↦ hconj x,
    Filter.Eventually.of_forall fun y ↦ ?_⟩
  apply φ.injective
  simp [hconj]

/-- **Factor monotonicity of Kolmogorov–Sinai entropy (mod-0 semiconjugacy).**
If `φ : (X, μ, T) → (Y, ν, S)` is a measure-preserving map intertwining `T` and `S` almost
everywhere (`φ ∘ T =ᵐ[μ] S ∘ φ`), where `T` is measure-preserving and `S` is measurable, then
`h_ν(S) ≤ h_μ(T)`. -/
theorem ksEntropy_le_of_modZeroSemiconjugate {μ : Measure X} {ν : Measure Y}
    {T : X → X} {S : Y → Y} {φ : X → Y}
    (hT : MeasurePreserving T μ μ) (hS : Measurable S)
    (hφ : MeasurePreserving φ μ ν) (hconj : φ ∘ T =ᵐ[μ] S ∘ φ) :
    ksEntropy ν S ≤ ksEntropy μ T := by
  have hiter : ∀ n : ℕ, φ ∘ T^[n] =ᵐ[μ] S^[n] ∘ φ := by
    intro n
    induction n with
    | zero => exact Filter.EventuallyEq.rfl
    | succ n ih =>
      have hshift : (φ ∘ T^[n]) ∘ T =ᵐ[μ] (S^[n] ∘ φ) ∘ T :=
        hT.quasiMeasurePreserving.ae_eq_comp ih
      filter_upwards [hshift, hconj] with x hx1 hx2
      simp only [Function.comp_apply, Function.iterate_succ_apply] at hx1 hx2 ⊢
      rw [hx1, hx2]
  refine iSup_le fun k ↦ iSup_le fun β ↦ iSup_le fun hβ ↦ ?_
  have hpart_eq : ∀ n : ℕ, dynEntropy μ T (β ∘ φ) n = dynEntropy ν S β n := fun n ↦ by
    unfold dynEntropy
    have hdyn_ae : dynJoin T (β ∘ φ) n =ᵐ[μ] dynJoin S β n ∘ φ := by
      have hall : ∀ᵐ x ∂μ, ∀ j : Fin n, φ (T^[j.1] x) = S^[j.1] (φ x) :=
        ae_all_iff.mpr fun j ↦ hiter j.1
      filter_upwards [hall] with x hx
      ext j
      simp [dynJoin, hx j]
    rw [partEntropy_congr_ae hdyn_ae]
    exact partEntropy_comp_measurePreserving hφ (hβ.dynJoin hS n)
  have hrate_eq : dynEntropyRate μ T (β ∘ φ) = dynEntropyRate ν S β := by
    unfold dynEntropyRate
    simp_rw [hpart_eq]
  rw [← hrate_eq]
  exact le_iSup_of_le k (le_iSup_of_le (β ∘ φ)
    (le_iSup_of_le (hβ.comp_measurable hφ.measurable) le_rfl))

/-- **Mod-0 (Almost-Everywhere) Conjugacy Invariance of Kolmogorov–Sinai Entropy.**
If `(X, μ, T)` and `(Y, ν, S)` are mod-0 conjugate measure-preserving systems, then their
Kolmogorov–Sinai entropies coincide: `h_μ(T) = h_ν(S)`. -/
theorem ksEntropy_eq_of_modZeroConjugate {μ : Measure X} {ν : Measure Y}
    {T : X → X} {S : Y → Y}
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hconj : IsModZeroConjugate μ T ν S) :
    ksEntropy μ T = ksEntropy ν S := by
  rcases hconj with ⟨φ, ψ, hφ, hψ, _, _, hφT, hψS⟩
  exact le_antisymm
    (ksEntropy_le_of_modZeroSemiconjugate hS hT.measurable hψ hψS)
    (ksEntropy_le_of_modZeroSemiconjugate hT hS.measurable hφ hφT)

end DynamicalEntropy

/-! ### Section 4: The Kolmogorov–Sinai Generator Theorem -/

section GeneratorTheorem

variable {X : Type*} [mX : MeasurableSpace X] {ι : Type*}

/-- The two-sided dynamical join `⋁_{j = -M}^{M} T⁻ʲ α` of an invertible transformation
`T : X ≃ᵐ X`, indexed by `Fin (2 * M + 1)`. -/
def twoSidedJoin (T : X ≃ᵐ X) (α : X → ι) (M : ℕ) : X → (Fin (2 * M + 1) → ι) :=
  fun x k ↦ α ((T.toEquiv ^ ((k : ℤ) - (M : ℤ))) x)

/-- A finite measurable partition `α : X → ι` is a **two-sided generator** for an invertible
transformation `T : X ≃ᵐ X` if the σ-algebra generated by `{α ∘ T^z | z ∈ ℤ}` equals the
ambient σ-algebra on `X`. -/
def IsGenerator (T : X ≃ᵐ X) (α : X → ι) : Prop :=
  ⨆ z : ℤ, MeasurableSpace.comap (fun x ↦ α ((T.toEquiv ^ z) x)) ⊤ = ‹MeasurableSpace X›

lemma measurable_zpow_toEquiv (T : X ≃ᵐ X) (z : ℤ) :
    Measurable (fun x ↦ (T.toEquiv ^ z) x) := by
  induction z using Int.induction_on with
  | zero =>
    simp only [zpow_zero, Equiv.Perm.coe_one, id_eq]
    exact measurable_id
  | succ n ih =>
    have h : (fun x ↦ (T.toEquiv ^ ((n : ℤ) + 1)) x) = T ∘ (fun x ↦ (T.toEquiv ^ (n : ℤ)) x) := by
      ext x
      rw [add_comm, zpow_add, zpow_one]
      rfl
    rw [h]
    exact T.measurable.comp ih
  | pred n ih =>
    have h : (fun x ↦ (T.toEquiv ^ (-(n : ℤ) - 1)) x) =
        T.symm ∘ (fun x ↦ (T.toEquiv ^ (-(n : ℤ))) x) := by
      ext x
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
      rfl
    rw [h]
    exact T.symm.measurable.comp ih

lemma measurePreserving_zpow_toEquiv {μ : Measure X} (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (z : ℤ) :
    MeasurePreserving (fun x ↦ (T.toEquiv ^ z) x) μ μ := by
  induction z using Int.induction_on with
  | zero =>
    simp only [zpow_zero, Equiv.Perm.coe_one, id_eq]
    exact MeasurePreserving.id μ
  | succ n ih =>
    have h : (fun x ↦ (T.toEquiv ^ ((n : ℤ) + 1)) x) = T ∘ (fun x ↦ (T.toEquiv ^ (n : ℤ)) x) := by
      ext x
      rw [add_comm, zpow_add, zpow_one]
      rfl
    rw [h]
    exact hT.comp ih
  | pred n ih =>
    have h : (fun x ↦ (T.toEquiv ^ (-(n : ℤ) - 1)) x) =
        T.symm ∘ (fun x ↦ (T.toEquiv ^ (-(n : ℤ))) x) := by
      ext x
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
      rfl
    rw [h]
    exact (hT.symm T).comp ih

lemma IsMeasurablePartition.twoSidedJoin (T : X ≃ᵐ X) {α : X → ι}
    (hα : IsMeasurablePartition α) (M : ℕ) :
    IsMeasurablePartition (SovietLean.Kolmogorov1958.twoSidedJoin T α M) := by
  intro w
  have hpre : SovietLean.Kolmogorov1958.twoSidedJoin T α M ⁻¹' {w} =
      ⋂ k : Fin (2 * M + 1),
        (fun x ↦ (T.toEquiv ^ ((k : ℤ) - (M : ℤ))) x) ⁻¹' (α ⁻¹' {w k}) := by
    ext x
    simp [SovietLean.Kolmogorov1958.twoSidedJoin, funext_iff]
  rw [hpre]
  exact MeasurableSet.iInter fun k ↦ (measurable_zpow_toEquiv T _) (hα (w k))

/-- If a partition `β` factors through the finite two-sided join `twoSidedJoin T α M`, then
`h(T, β) ≤ h(T, α)`. -/
lemma dynEntropyRate_le_of_twoSidedJoin {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) [Fintype ι] {κ : Type*} [Fintype κ]
    {α : X → ι} (hα : IsMeasurablePartition α) (M : ℕ) (g : (Fin (2 * M + 1) → ι) → κ) :
    dynEntropyRate μ T (g ∘ twoSidedJoin T α M) ≤ dynEntropyRate μ T α := by
  have hβ : IsMeasurablePartition (g ∘ twoSidedJoin T α M) :=
    (hα.twoSidedJoin T M).comp_left g
  have hstep : ∀ n : ℕ, 1 ≤ n →
      dynEntropy μ T (g ∘ twoSidedJoin T α M) n ≤ dynEntropy μ T α (n + 2 * M) := by
    intro n hn
    let F : (Fin (n + 2 * M) → ι) → (Fin n → κ) :=
      fun w j ↦ g (fun k ↦ w ⟨j.1 + k.1, by omega⟩)
    have hcomp : dynJoin T (g ∘ twoSidedJoin T α M) n =
        F ∘ (dynJoin T α (n + 2 * M) ∘ (fun x ↦ (T.toEquiv ^ (-(M : ℤ))) x)) := by
      ext x j
      simp only [F, dynJoin, Function.comp_apply]
      congr 1
      ext k
      have hiter : ∀ (m : ℕ) (y : X), T^[m] y = (T.toEquiv ^ (m : ℤ)) y := fun m ↦ by
        induction m with
        | zero => intro y; simp
        | succ m ih =>
          intro y
          rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_comm, zpow_add, zpow_one]
          rfl
      rw [hiter j.1 x, hiter (j.1 + k.1)]
      have hpow : (T.toEquiv ^ ((k : ℤ) - (M : ℤ))) ((T.toEquiv ^ (j.1 : ℤ)) x) =
          (T.toEquiv ^ (((j.1 + k.1 : ℕ) : ℤ))) ((T.toEquiv ^ (-(M : ℤ))) x) := by
        change ((T.toEquiv ^ ((k : ℤ) - (M : ℤ))) * (T.toEquiv ^ (j.1 : ℤ))) x =
          ((T.toEquiv ^ (((j.1 + k.1 : ℕ) : ℤ))) * (T.toEquiv ^ (-(M : ℤ)))) x
        rw [← zpow_add, ← zpow_add]
        congr 2
        push_cast
        ring
      unfold twoSidedJoin
      rw [hpow]
    unfold dynEntropy
    rw [hcomp]
    have hshift_meas : IsMeasurablePartition
        (dynJoin T α (n + 2 * M) ∘ (fun x ↦ (T.toEquiv ^ (-(M : ℤ))) x)) :=
      (hα.dynJoin T.measurable (n + 2 * M)).comp_measurable (measurable_zpow_toEquiv T _)
    calc partEntropy μ (F ∘ (dynJoin T α (n + 2 * M) ∘ (fun x ↦ (T.toEquiv ^ (-(M : ℤ))) x)))
        ≤ partEntropy μ (dynJoin T α (n + 2 * M) ∘ (fun x ↦ (T.toEquiv ^ (-(M : ℤ))) x)) :=
          partEntropy_comp_le μ hshift_meas F
      _ = partEntropy μ (dynJoin T α (n + 2 * M)) :=
          partEntropy_comp_measurePreserving (measurePreserving_zpow_toEquiv T hT (-(M : ℤ)))
            (hα.dynJoin T.measurable (n + 2 * M))
  have hdiv_le : ∀ᶠ n : ℕ in atTop,
      dynEntropy μ T (g ∘ twoSidedJoin T α M) n / (n : ℝ) ≤
        (dynEntropy μ T α (n + 2 * M) / ((n + 2 * M : ℕ) : ℝ)) *
          (((n + 2 * M : ℕ) : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnm_pos : (0 : ℝ) < (n + 2 * M : ℕ) := by positivity
    rw [div_mul_div_cancel₀ hnm_pos.ne']
    exact div_le_div_of_nonneg_right (hstep n hn) hn_pos.le
  have hshift_tendsto :
      Tendsto (fun n : ℕ ↦ dynEntropy μ T α (n + 2 * M) / ((n + 2 * M : ℕ) : ℝ))
        atTop (𝓝 (dynEntropyRate μ T α)) :=
    (tendsto_dynEntropy_div hT hα).comp (tendsto_add_atTop_nat (2 * M))
  have hratio_tendsto :
      Tendsto (fun n : ℕ ↦ ((n + 2 * M : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((2 * M : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    push_cast
    field_simp [hn_ne]
  have hrhs := hshift_tendsto.mul hratio_tendsto
  rw [mul_one] at hrhs
  exact le_of_tendsto_of_tendsto (tendsto_dynEntropy_div hT hβ) hrhs hdiv_le

/-- A set `A ⊆ X` belongs to the cylinder algebra generated by `α` and `T` if it is a preimage
under `twoSidedJoin T α M` for some `M : ℕ`. -/
def IsTwoSidedCylinder (T : X ≃ᵐ X) (α : X → ι) (A : Set X) : Prop :=
  ∃ (M : ℕ) (U : Set (Fin (2 * M + 1) → ι)), A = twoSidedJoin T α M ⁻¹' U

lemma isTwoSidedCylinder_mono (T : X ≃ᵐ X) (α : X → ι) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (U : Set (Fin (2 * M₁ + 1) → ι)) :
    ∃ V : Set (Fin (2 * M₂ + 1) → ι),
      twoSidedJoin T α M₁ ⁻¹' U = twoSidedJoin T α M₂ ⁻¹' V := by
  let res : (Fin (2 * M₂ + 1) → ι) → (Fin (2 * M₁ + 1) → ι) :=
    fun w k ↦ w ⟨k.1 + (M₂ - M₁), by omega⟩
  refine ⟨res ⁻¹' U, ?_⟩
  ext x
  simp only [Set.mem_preimage]
  have hcomp : res (twoSidedJoin T α M₂ x) = twoSidedJoin T α M₁ x := by
    ext k
    simp only [res, twoSidedJoin]
    have hcast : ((k.1 + (M₂ - M₁) : ℕ) : ℤ) - (M₂ : ℤ) = (k.1 : ℤ) - (M₁ : ℤ) := by omega
    rw [hcast]
  rw [hcomp]

lemma isTwoSidedCylinder_measurableSet (T : X ≃ᵐ X) [Finite ι] {α : X → ι}
    (hα : IsMeasurablePartition α) {A : Set X} (hA : IsTwoSidedCylinder T α A) :
    MeasurableSet A := by
  classical
  have := Fintype.ofFinite ι
  rcases hA with ⟨M, U, rfl⟩
  have hU : twoSidedJoin T α M ⁻¹' U =
      ⋃ w ∈ Finset.univ.filter (fun w ↦ w ∈ U), twoSidedJoin T α M ⁻¹' {w} := by
    ext x
    simp
  rw [hU]
  exact Finset.measurableSet_biUnion _ fun w _ ↦ (hα.twoSidedJoin T M) w

/-- The σ-algebra of measurable sets approximable arbitrarily closely in symmetric difference
by two-sided cylinders of `(T, α)`. -/
@[instance_reducible]
private def approxMeasurableSpace (μ : Measure X) [IsFiniteMeasure μ]
    (T : X ≃ᵐ X) (α : X → ι) : MeasurableSpace X where
  MeasurableSet' S :=
    MeasurableSet S ∧ ∀ δ : ℝ≥0∞, 0 < δ → ∃ B, IsTwoSidedCylinder T α B ∧ μ (S ∆ B) < δ
  measurableSet_empty := ⟨MeasurableSet.empty, fun δ hδ ↦ ⟨∅, ⟨0, ∅, by simp⟩, by simpa⟩⟩
  measurableSet_compl S hS := ⟨hS.1.compl, fun δ hδ ↦ by
    obtain ⟨B, ⟨M, U, rfl⟩, hlt⟩ := hS.2 δ hδ
    exact ⟨(twoSidedJoin T α M ⁻¹' U)ᶜ, ⟨M, Uᶜ, rfl⟩, by simpa [compl_symmDiff_compl] using hlt⟩⟩
  measurableSet_iUnion f hf := ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, fun δ hδ ↦ by
    have hcyl_empty : IsTwoSidedCylinder T α ∅ := ⟨0, ∅, by simp⟩
    have hcyl_union : ∀ {B₁ B₂}, IsTwoSidedCylinder T α B₁ → IsTwoSidedCylinder T α B₂ →
        IsTwoSidedCylinder T α (B₁ ∪ B₂) := by
      rintro B₁ B₂ ⟨M₁, U₁, rfl⟩ ⟨M₂, U₂, rfl⟩
      obtain ⟨V₁, hV₁⟩ := isTwoSidedCylinder_mono T α (le_max_left M₁ M₂) U₁
      obtain ⟨V₂, hV₂⟩ := isTwoSidedCylinder_mono T α (le_max_right M₁ M₂) U₂
      exact ⟨max M₁ M₂, V₁ ∪ V₂, by rw [hV₁, hV₂]; rfl⟩
    have hcyl_finset_biUnion : ∀ (s : Finset ℕ) (B : ℕ → Set X),
        (∀ n ∈ s, IsTwoSidedCylinder T α (B n)) → IsTwoSidedCylinder T α (⋃ n ∈ s, B n) := by
      intro s B hB
      classical
      induction s using Finset.induction_on with
      | empty => simpa using hcyl_empty
      | insert a s ha ih =>
        simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
        exact hcyl_union (hB a (Finset.mem_insert_self a s))
          (ih fun n hn ↦ hB n (Finset.mem_insert_of_mem hn))
    by_cases hδ_top : δ = ⊤
    · exact ⟨∅, hcyl_empty, hδ_top ▸ measure_lt_top μ _⟩
    have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top
    have hδ2_ne_top : δ / 2 ≠ ⊤ := ENNReal.div_ne_top hδ_top (by norm_num)
    let acc : ℕ → Set X := fun N ↦ ⋃ n < N, f n
    have hmono : Monotone acc := fun N₁ N₂ hN x hx ↦ by
      simp only [acc, Set.mem_iUnion] at hx ⊢
      rcases hx with ⟨n, hn, hxn⟩
      exact ⟨n, lt_of_lt_of_le hn hN, hxn⟩
    have hunion_acc : (⋃ N, acc N) = ⋃ n, f n := by
      ext x
      simp only [acc, Set.mem_iUnion]
      exact ⟨fun ⟨_, n, _, hx⟩ ↦ ⟨n, hx⟩, fun ⟨n, hx⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, hx⟩⟩
    have htend := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hunion_acc] at htend
    have hne_top : μ (⋃ n, f n) ≠ ∞ := measure_ne_top μ _
    have hN_exists : ∃ N : ℕ, μ ((⋃ n, f n) \ acc N) < δ / 2 := by
      have hsub_tend : Tendsto (fun N ↦ μ (⋃ n, f n) - μ (acc N)) atTop (𝓝 0) := by
        simpa [tsub_self] using
          ENNReal.Tendsto.sub tendsto_const_nhds htend (Or.inl hne_top)
      have hev := hsub_tend.eventually (Iio_mem_nhds hδ2)
      obtain ⟨N, hN⟩ := hev.exists
      refine ⟨N, ?_⟩
      have hacc_sub : acc N ⊆ ⋃ n, f n := fun x hx ↦ by
        simp only [acc, Set.mem_iUnion] at hx ⊢
        rcases hx with ⟨n, _, hxn⟩
        exact ⟨n, hxn⟩
      have hacc_meas : MeasurableSet (acc N) :=
        MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ (hf n).1
      rw [measure_sdiff hacc_sub hacc_meas.nullMeasurableSet (measure_ne_top μ _)]
      exact hN
    obtain ⟨N, hN⟩ := hN_exists
    have hδstep : 0 < (δ / 2) / (N + 1 : ℕ) :=
      ENNReal.div_pos hδ2.ne' (ENNReal.natCast_ne_top (N + 1))
    choose B hBcyl hBlt using fun n ↦ (hf n).2 ((δ / 2) / (N + 1 : ℕ)) hδstep
    refine ⟨⋃ n ∈ Finset.range N, B n, hcyl_finset_biUnion _ _ fun n _ ↦ hBcyl n, ?_⟩
    have hacc_eq : acc N = ⋃ n ∈ Finset.range N, f n := by
      ext x; simp [acc]
    have htri : μ ((⋃ n, f n) ∆ (⋃ n ∈ Finset.range N, B n)) ≤
        μ ((⋃ n, f n) ∆ acc N) + μ (acc N ∆ (⋃ n ∈ Finset.range N, B n)) :=
      measure_symmDiff_le _ _ _
    have hpart1 : μ ((⋃ n, f n) ∆ acc N) < δ / 2 := by
      have hsub : acc N ⊆ ⋃ n, f n := fun x hx ↦ by
        simp only [acc, Set.mem_iUnion] at hx ⊢
        rcases hx with ⟨n, _, hxn⟩
        exact ⟨n, hxn⟩
      have hsd : (⋃ n, f n) ∆ acc N = (⋃ n, f n) \ acc N := by
        ext x
        simp only [Set.mem_symmDiff, Set.mem_sdiff]
        exact ⟨fun h ↦ h.elim id fun ⟨hx, hnot⟩ ↦ (hnot (hsub hx)).elim, Or.inl⟩
      rw [hsd]
      exact hN
    have hpart2 : μ (acc N ∆ (⋃ n ∈ Finset.range N, B n)) ≤ δ / 2 := by
      have hsub_sd : acc N ∆ (⋃ n ∈ Finset.range N, B n) ⊆
          ⋃ n ∈ Finset.range N, (f n ∆ B n) := by
        rw [hacc_eq]
        intro x hx
        simp only [Set.mem_symmDiff, Set.mem_iUnion, Finset.mem_range, not_exists] at hx ⊢
        rcases hx with ⟨⟨n, hn, hfn⟩, hnotB⟩ | ⟨⟨n, hn, hBn⟩, hnotf⟩
        · exact ⟨n, hn, Or.inl ⟨hfn, hnotB n hn⟩⟩
        · exact ⟨n, hn, Or.inr ⟨hBn, hnotf n hn⟩⟩
      calc μ (acc N ∆ (⋃ n ∈ Finset.range N, B n))
          ≤ μ (⋃ n ∈ Finset.range N, (f n ∆ B n)) := measure_mono hsub_sd
        _ ≤ ∑ n ∈ Finset.range N, μ (f n ∆ B n) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _n ∈ Finset.range N, ((δ / 2) / (N + 1 : ℕ)) :=
            Finset.sum_le_sum fun n _ ↦ (hBlt n).le
        _ = (N : ℝ≥0∞) * ((δ / 2) / (N + 1 : ℕ)) := by simp
        _ ≤ (N + 1 : ℕ) * ((δ / 2) / (N + 1 : ℕ)) := by
            gcongr
            exact_mod_cast Nat.le_succ N
        _ ≤ δ / 2 := ENNReal.mul_div_le
    calc μ ((⋃ n, f n) ∆ (⋃ n ∈ Finset.range N, B n))
        ≤ μ ((⋃ n, f n) ∆ acc N) + μ (acc N ∆ (⋃ n ∈ Finset.range N, B n)) := htri
      _ < δ / 2 + δ / 2 := ENNReal.add_lt_add_of_lt_of_le
          (ne_top_of_le_ne_top hδ2_ne_top hpart2) hpart1 hpart2
      _ = δ := ENNReal.add_halves δ⟩

/-- If `α` is a two-sided generator for `T`, then every measurable set `A` can be approximated
arbitrarily closely in symmetric difference by a two-sided cylinder. -/
lemma exists_twoSidedCylinder_approx {μ : Measure X} [IsFiniteMeasure μ]
    (T : X ≃ᵐ X) [Finite ι] {α : X → ι} (hα : IsMeasurablePartition α)
    (hgen : IsGenerator T α) {A : Set X} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B, IsTwoSidedCylinder T α B ∧ μ (A ∆ B) < ε := by
  have hle_gen : (⨆ z : ℤ, MeasurableSpace.comap (fun x ↦ α ((T.toEquiv ^ z) x)) ⊤) ≤
      approxMeasurableSpace μ T α := by
    refine iSup_le fun z ↦ ?_
    intro S hS
    rcases hS with ⟨U, -, rfl⟩
    have hcyl : IsTwoSidedCylinder T α ((fun x ↦ α ((T.toEquiv ^ z) x)) ⁻¹' U) := by
      let M : ℕ := z.natAbs
      have hk_lt : (z + M).toNat < 2 * M + 1 := by omega
      refine ⟨M, {w | w ⟨(z + M).toNat, hk_lt⟩ ∈ U}, ?_⟩
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, twoSidedJoin]
      have hz_eq : ((z + M).toNat : ℤ) - (M : ℤ) = z := by omega
      rw [hz_eq]
    exact ⟨isTwoSidedCylinder_measurableSet T hα hcyl, fun δ hδ ↦
      ⟨(fun x ↦ α ((T.toEquiv ^ z) x)) ⁻¹' U, hcyl, by simpa [symmDiff_self] using hδ⟩⟩
  have hle_approx : mX ≤ approxMeasurableSpace μ T α := le_of_eq_of_le hgen.symm hle_gen
  exact (hle_approx A hA).2 ε hε

/-- **Kolmogorov–Sinai Generator Theorem (Kolmogorov 1958 / Sinai 1959).**
If `T : X ≃ᵐ X` is an invertible measure-preserving transformation of a probability space `(X, μ)`
and `α : X → ι` is a finite measurable two-sided generator for `T`, then the Kolmogorov–Sinai
entropy of `T` equals the dynamical entropy rate of `α`:
`h_μ(T) = ENNReal.ofReal (h_μ(T, α))`. -/
theorem ksEntropy_eq_of_generator {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) [Fintype ι] {α : X → ι}
    (hα : IsMeasurablePartition α) (hgen : IsGenerator T α) :
    ksEntropy μ T = ENNReal.ofReal (dynEntropyRate μ T α) := by
  classical
  refine le_antisymm ?_ (dynEntropyRate_le_ksEntropy μ T hα)
  refine iSup_le fun m ↦ iSup_le fun γ ↦ iSup_le fun hγ ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hne : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : μ Set.univ = 0 := by rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), measure_empty]
      simp at this
    exact Fin.elim0 (γ (Classical.arbitrary X))
  refine ENNReal.ofReal_le_ofReal ?_
  -- Show `dynEntropyRate μ T γ ≤ dynEntropyRate μ T α + η` for every `η > 0`
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  -- Continuity of the Fano error function `f(t) = η(1 - t) + η(t) + t * log m` at `t = 0`
  let fano : ℝ → ℝ := fun t ↦
    Real.negMulLog (1 - t) + Real.negMulLog t + t * Real.log m
  have hfano_cont : ContinuousAt fano 0 := by
    have h1 : ContinuousAt (fun t : ℝ ↦ Real.negMulLog (1 - t)) 0 :=
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).continuousAt
    have h2 : ContinuousAt Real.negMulLog 0 := Real.continuous_negMulLog.continuousAt
    have h3 : ContinuousAt (fun t : ℝ ↦ t * Real.log m) 0 :=
      (continuous_id.mul continuous_const).continuousAt
    exact (h1.add h2).add h3
  have hfano_zero : fano 0 = 0 := by simp [fano]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), fano t < η := by
    have hmem : Set.Iio η ∈ 𝓝 (fano 0) := Iio_mem_nhds (by rwa [hfano_zero])
    exact hfano_cont.eventually hmem
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := hev
  -- Approximate each atom `γ ⁻¹' {i}` by a two-sided cylinder within `δ / (m + 1)`
  have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / (m + 1 : ℕ)) :=
    ENNReal.ofReal_pos.mpr (div_pos hδ_pos (by positivity))
  choose B hBcyl hBlt using fun i : Fin m ↦
    exists_twoSidedCylinder_approx (μ := μ) T hα hgen (hγ i) hε_pos
  -- Place all `m` cylinders `B i` at a single window size `M`
  choose M_i U_i hU_i using hBcyl
  let M : ℕ := Finset.univ.sup M_i
  have hVM : ∀ i : Fin m, ∃ V : Set (Fin (2 * M + 1) → ι), B i = twoSidedJoin T α M ⁻¹' V := by
    intro i
    obtain ⟨V, hV⟩ := isTwoSidedCylinder_mono T α (Finset.le_sup (Finset.mem_univ i)) (U_i i)
    exact ⟨V, (hU_i i).trans hV⟩
  choose V hV using hVM
  -- Disjointify `V i` on `Fin (2 * M + 1) → ι` to define `g` and `β = g ∘ twoSidedJoin`
  let g : (Fin (2 * M + 1) → ι) → Fin m := fun w ↦
    if h : ∃ i : Fin m, w ∈ V i then Classical.choose h else ⟨0, hm⟩
  let β : X → Fin m := g ∘ twoSidedJoin T α M
  have hβ_meas : IsMeasurablePartition β := (hα.twoSidedJoin T M).comp_left g
  -- On `{x | γ x ≠ β x}`, `x` must lie in `⋃ i, ((γ ⁻¹' {i}) ∆ B i)`
  have hsub_err : {x | γ x ≠ β x} ⊆ ⋃ i : Fin m, ((γ ⁻¹' {i}) ∆ B i) := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_symmDiff, not_exists, not_or, not_and,
      not_not] at hnot
    have hmem_self : x ∈ B (γ x) := (hnot (γ x)).1 rfl
    have hnot_other : ∀ j : Fin m, j ≠ γ x → x ∉ B j := fun j hne hxj ↦
      hne ((hnot j).2 hxj).symm
    have hex : ∃ i : Fin m, twoSidedJoin T α M x ∈ V i :=
      ⟨γ x, by simpa [hV (γ x)] using hmem_self⟩
    have hchoose : Classical.choose hex = γ x := by
      by_contra hne
      have hmem_c : x ∈ B (Classical.choose hex) := by
        simpa [hV (Classical.choose hex)] using Classical.choose_spec hex
      exact hnot_other _ hne hmem_c
    have hβx : β x = γ x := by
      simp only [β, Function.comp_apply, g, dite_eq_left, hex, hchoose]
    exact hx hβx.symm
  have herr_lt : μ.real {x | γ x ≠ β x} < δ := by
    have hlt_enn : μ {x | γ x ≠ β x} < ENNReal.ofReal δ := by
      calc μ {x | γ x ≠ β x}
          ≤ μ (⋃ i : Fin m, ((γ ⁻¹' {i}) ∆ B i)) := measure_mono hsub_err
        _ ≤ ∑ i : Fin m, μ ((γ ⁻¹' {i}) ∆ B i) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _i : Fin m, ENNReal.ofReal (δ / (m + 1 : ℕ)) :=
            Finset.sum_le_sum fun i _ ↦ (hBlt i).le
        _ = (m : ℝ≥0∞) * ENNReal.ofReal (δ / (m + 1 : ℕ)) := by simp
        _ = ENNReal.ofReal ((m : ℝ) * (δ / (m + 1 : ℕ))) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
        _ < ENNReal.ofReal δ := by
            refine (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr ?_
            have h1 : (m : ℝ) < (m + 1 : ℕ) := by push_cast; linarith
            have h2 : (m : ℝ) / (m + 1 : ℕ) < 1 := (div_lt_one (by positivity)).mpr h1
            calc (m : ℝ) * (δ / (m + 1 : ℕ)) = ((m : ℝ) / (m + 1 : ℕ)) * δ := by ring
              _ < 1 * δ := mul_lt_mul_of_pos_right h2 hδ_pos
              _ = δ := one_mul δ
    rw [Measure.real, ← ENNReal.toReal_ofReal hδ_pos.le]
    exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt_enn
  have hfano_lt : fano (μ.real {x | γ x ≠ β x}) < η := by
    refine hδ_ball ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact herr_lt
  have h1 := dynEntropyRate_le_add_condEntropy hT hγ hβ_meas
  have h2 := dynEntropyRate_le_of_twoSidedJoin T hT hα M g
  have h3 := condEntropy_le_fano μ hγ hβ_meas
  linarith

end GeneratorTheorem

/-! ### Section 5: Independent shifts, Bernoulli shifts, and the 2- and 3-shifts -/

section BernoulliShifts

variable {X : Type*} [MeasurableSpace X] {ι : Type*}

/-- If `T` is measure-preserving and the iterates `k ↦ α ∘ T^[k]` are mutually independent,
then the `n`-step dynamical entropy grows linearly: `H(⋁_{k < n} T⁻ᵏ α) = n * H(α)`. -/
theorem dynEntropy_of_iIndepFun {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ)
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {α : X → ι} (hα : IsMeasurablePartition α)
    (hind : ProbabilityTheory.iIndepFun (fun k : ℕ ↦ α ∘ T^[k]) μ) (n : ℕ) :
    dynEntropy μ T α n = (n : ℝ) * partEntropy μ α := by
  unfold dynEntropy partEntropy
  have hprod : ∀ w : Fin n → ι,
      μ.real (dynJoin T α n ⁻¹' {w}) = ∏ k : Fin n, μ.real (α ⁻¹' {w k}) := by
    intro w
    have hpre : dynJoin T α n ⁻¹' {w} =
        ⋂ k ∈ Finset.range n, (α ∘ T^[k]) ⁻¹'
          (if hk : k < n then {w ⟨k, hk⟩} else Set.univ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_range,
        dynJoin, Function.comp_apply, funext_iff]
      constructor
      · intro hx k hk
        simp [hk, hx ⟨k, hk⟩]
      · intro hx k
        simpa [k.isLt] using hx k.1 k.isLt
    have hmeas_sets : ∀ k ∈ Finset.range n,
        MeasurableSet (if hk : k < n then ({w ⟨k, hk⟩} : Set ι) else Set.univ) := fun k _ ↦ by
      split_ifs
      · exact measurableSet_singleton _
      · exact MeasurableSet.univ
    have hmul := hind.measure_inter_preimage_eq_mul (Finset.range n) hmeas_sets
    rw [Measure.real, hpre, hmul, ENNReal.toReal_prod]
    refine Finset.prod_bij
      (fun (k : ℕ) (hk : k ∈ Finset.range n) ↦ (⟨k, Finset.mem_range.mp hk⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ by simpa using congrArg Fin.val h)
      (fun k _ ↦ ⟨k.1, Finset.mem_range.mpr k.isLt, by ext; rfl⟩)
      (fun k hk ↦ ?_)
    have hklt : k < n := Finset.mem_range.mp hk
    simp only [hklt, ↓reduceDIte]
    rw [Set.preimage_comp, ← Measure.real,
      (hT.iterate k).measureReal_preimage (hα (w ⟨k, hklt⟩)).nullMeasurableSet]
  simp_rw [hprod]
  exact sum_negMulLog_prod_eq (sum_measureReal_preimage_eq_one μ hα) n

/-- If `T` is measure-preserving and the iterates `k ↦ α ∘ T^[k]` are mutually independent,
then `h(T, α) = H(α)`. -/
theorem dynEntropyRate_of_iIndepFun {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ)
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {α : X → ι} (hα : IsMeasurablePartition α)
    (hind : ProbabilityTheory.iIndepFun (fun k : ℕ ↦ α ∘ T^[k]) μ) :
    dynEntropyRate μ T α = partEntropy μ α := by
  have hconst : ∀ᶠ n : ℕ in atTop, dynEntropy μ T α n / (n : ℝ) = partEntropy μ α := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [dynEntropy_of_iIndepFun hT hα hind n, mul_div_cancel_left₀ _ hn_ne]
  exact tendsto_nhds_unique (tendsto_dynEntropy_div hT hα)
    (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))

/-- The two-sided Bernoulli product measure `μ^⊗ℤ` on `ℤ → ι`. -/
noncomputable def bernoulliMeasure [MeasurableSpace ι] (μ : Measure ι)
    [IsProbabilityMeasure μ] : Measure (ℤ → ι) :=
  Measure.infinitePi (fun _ : ℤ ↦ μ)

instance instIsProbabilityMeasure_bernoulliMeasure [MeasurableSpace ι] (μ : Measure ι)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (bernoulliMeasure μ) := by
  unfold bernoulliMeasure
  infer_instance

/-- The two-sided left shift `T(ω)(n) = ω(n + 1)` on `ℤ → ι`, as a measurable equivalence. -/
def bernoulliShift (ι : Type*) [MeasurableSpace ι] : (ℤ → ι) ≃ᵐ (ℤ → ι) :=
  MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ ι) (Equiv.subRight (1 : ℤ))

@[simp]
lemma bernoulliShift_apply [MeasurableSpace ι] (ω : ℤ → ι) (n : ℤ) :
    bernoulliShift ι ω n = ω (n + 1) := by
  simp [bernoulliShift, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']

lemma bernoulliShift_zpow_apply [MeasurableSpace ι] (z : ℤ) (ω : ℤ → ι) (n : ℤ) :
    ((bernoulliShift ι).toEquiv ^ z) ω n = ω (n + z) := by
  induction z using Int.induction_on generalizing n with
  | zero => simp
  | succ k ih =>
    have h : ((bernoulliShift ι).toEquiv ^ ((k : ℤ) + 1)) ω =
        bernoulliShift ι (((bernoulliShift ι).toEquiv ^ (k : ℤ)) ω) := by
      rw [add_comm, zpow_add, zpow_one]
      rfl
    rw [h, bernoulliShift_apply, ih]
    congr 1
    ring
  | pred k ih =>
    have h : ((bernoulliShift ι).toEquiv ^ (-(k : ℤ) - 1)) ω =
        (bernoulliShift ι).symm (((bernoulliShift ι).toEquiv ^ (-(k : ℤ))) ω) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
      rfl
    rw [h]
    have hsymm : ∀ (η : ℤ → ι) (m : ℤ), (bernoulliShift ι).symm η m = η (m - 1) := fun η m ↦ by
      have := congrFun ((bernoulliShift ι).apply_symm_apply η) (m - 1)
      rw [bernoulliShift_apply, sub_add_cancel] at this
      exact this
    rw [hsymm, ih]
    congr 1
    ring

lemma bernoulliShift_iterate_apply [MeasurableSpace ι] (k : ℕ) (ω : ℤ → ι) (n : ℤ) :
    (bernoulliShift ι)^[k] ω n = ω (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', bernoulliShift_apply, ih]
    congr 1
    push_cast
    ring

/-- The two-sided Bernoulli shift preserves the product measure `bernoulliMeasure μ`. -/
lemma measurePreserving_bernoulliShift [MeasurableSpace ι] (μ : Measure ι)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (bernoulliShift ι) (bernoulliMeasure μ) (bernoulliMeasure μ) where
  measurable := (bernoulliShift ι).measurable
  map_eq := by
    unfold bernoulliMeasure bernoulliShift
    simpa using Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℤ ↦ μ) (Equiv.subRight (1 : ℤ))

/-- The time-zero coordinate partition `ω ↦ ω 0` on `ℤ → ι`. -/
def bernoulliCoord (ι : Type*) : (ℤ → ι) → ι :=
  fun ω ↦ ω 0

lemma isGenerator_bernoulliCoord (ι : Type*) [MeasurableSpace ι] [DiscreteMeasurableSpace ι] :
    IsGenerator (bernoulliShift ι) (bernoulliCoord ι) := by
  unfold IsGenerator
  have htop : (⊤ : MeasurableSpace ι) = ‹MeasurableSpace ι› := by
    ext s
    exact ⟨fun _ ↦ MeasurableSet.of_discrete, fun _ ↦ trivial⟩
  rw [htop]
  have hfun : ∀ z : ℤ,
      (fun ω : ℤ → ι ↦ bernoulliCoord ι (((bernoulliShift ι).toEquiv ^ z) ω)) =
        (fun ω : ℤ → ι ↦ ω z) := fun z ↦ by
    ext ω
    simp [bernoulliCoord, bernoulliShift_zpow_apply]
  simp_rw [hfun]
  rfl

lemma iIndepFun_bernoulliCoord [MeasurableSpace ι] (μ : Measure ι) [IsProbabilityMeasure μ] :
    ProbabilityTheory.iIndepFun
      (fun k : ℕ ↦ bernoulliCoord ι ∘ (bernoulliShift ι)^[k]) (bernoulliMeasure μ) := by
  classical
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hfun : ∀ k : ℕ, bernoulliCoord ι ∘ (bernoulliShift ι)^[k] = fun ω : ℤ → ι ↦ ω (k : ℤ) :=
    fun k ↦ by
      ext ω
      simp [bernoulliCoord, bernoulliShift_iterate_apply]
  simp_rw [hfun]
  let SZ : Finset ℤ := S.image (Nat.cast : ℕ → ℤ)
  let setsZ : ℤ → Set ι := fun z ↦
    if h : ∃ k ∈ S, (k : ℤ) = z then sets (Classical.choose h) else Set.univ
  have hsetsZ_nat : ∀ k ∈ S, setsZ (k : ℤ) = sets k := fun k hkS ↦ by
    have hex : ∃ k' ∈ S, (k' : ℤ) = (k : ℤ) := ⟨k, hkS, rfl⟩
    have hch : Classical.choose hex = k := Nat.cast_injective (Classical.choose_spec hex).2
    simp only [setsZ, hex, ↓reduceDIte, hch]
  have hpi_eq : (⋂ k ∈ S, (fun ω : ℤ → ι ↦ ω (k : ℤ)) ⁻¹' sets k) =
      (SZ : Set ℤ).pi setsZ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, SZ,
      Finset.mem_image]
    constructor
    · rintro h z ⟨k, hkS, rfl⟩
      rw [hsetsZ_nat k hkS]
      exact h k hkS
    · intro h k hkS
      have hmem := h (k : ℤ) ⟨k, hkS, rfl⟩
      rwa [hsetsZ_nat k hkS] at hmem
  have hmeasZ : ∀ z ∈ SZ, MeasurableSet (setsZ z) := by
    intro z hz
    simp only [SZ, Finset.mem_image] at hz
    rcases hz with ⟨k, hkS, rfl⟩
    rw [hsetsZ_nat k hkS]
    exact hsets k hkS
  rw [hpi_eq, bernoulliMeasure, Measure.infinitePi_pi _ hmeasZ]
  rw [Finset.prod_image (fun a _ b _ hab ↦ Nat.cast_injective hab)]
  refine Finset.prod_congr rfl fun k hkS ↦ ?_
  rw [hsetsZ_nat k hkS]
  exact ((measurePreserving_eval_infinitePi (fun _ : ℤ ↦ μ) (k : ℤ)).measure_preimage
    (hsets k hkS).nullMeasurableSet).symm

/-- **Exact Kolmogorov–Sinai Entropy of a Finite-State Two-Sided Bernoulli Shift
(Kolmogorov 1958 / Sinai 1959).**
For any probability measure `μ` on a finite discrete measurable space `ι`, the Kolmogorov–Sinai
entropy of the two-sided Bernoulli shift on `(ℤ → ι, μ^⊗ℤ)` is
`h(T) = ∑_{i : ι} η(μ({i}))`. -/
theorem ksEntropy_bernoulliShift [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (μ : Measure ι) [IsProbabilityMeasure μ] :
    ksEntropy (bernoulliMeasure μ) (bernoulliShift ι) =
      ENNReal.ofReal (∑ i : ι, Real.negMulLog (μ.real {i})) := by
  have hcoord : IsMeasurablePartition (bernoulliCoord ι) :=
    IsMeasurablePartition.of_measurable (measurable_pi_apply 0)
  rw [ksEntropy_eq_of_generator (bernoulliShift ι) (measurePreserving_bernoulliShift μ)
        hcoord (isGenerator_bernoulliCoord ι),
      dynEntropyRate_of_iIndepFun (measurePreserving_bernoulliShift μ) hcoord
        (iIndepFun_bernoulliCoord μ)]
  congr 1
  unfold partEntropy
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℤ ↦ μ) (0 : ℤ)
  have heq : (bernoulliMeasure μ).real (bernoulliCoord ι ⁻¹' {i}) = μ.real {i} :=
    hmp.measureReal_preimage (measurableSet_singleton i).nullMeasurableSet
  rw [heq]

/-- The uniform probability measure on `Fin k` (for `k ≥ 1`). -/
noncomputable def uniformMeasure (k : ℕ) [NeZero k] : Measure (Fin k) :=
  ((k : ℝ≥0∞)⁻¹) • Measure.count

instance instIsProbabilityMeasure_uniformMeasure (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (uniformMeasure k) where
  measure_univ := by
    unfold uniformMeasure
    simp only [Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne k)) (ENNReal.natCast_ne_top k)

/-- **Kolmogorov–Sinai Entropy of the Uniform `k`-Shift.**
The two-sided Bernoulli shift with uniform weights `(1/k, …, 1/k)` on `Fin k` (`k ≥ 1`) has
metric entropy `log k`. -/
theorem ksEntropy_uniformBernoulliShift (k : ℕ) [NeZero k] :
    ksEntropy (bernoulliMeasure (uniformMeasure k)) (bernoulliShift (Fin k)) =
      ENNReal.ofReal (Real.log k) := by
  rw [ksEntropy_bernoulliShift]
  congr 1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hsingle : ∀ i : Fin k, (uniformMeasure k).real {i} = (k : ℝ)⁻¹ := fun i ↦ by
    unfold uniformMeasure
    simp [Measure.real]
  simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.negMulLog, Real.log_inv]
  field_simp [hk_pos.ne']

/-- **Kolmogorov's Resolution of von Neumann's Isomorphism Problem (1958).**
For any `k ≠ l` (`k, l ≥ 1`), the uniform `k`-shift and uniform `l`-shift are not metrically
isomorphic: there is no measure-preserving measurable equivalence
`φ : (ℤ → Fin k) ≃ᵐ (ℤ → Fin l)` conjugating the two shifts.
In particular, the uniform 2-shift and uniform 3-shift are non-isomorphic. -/
theorem not_conjugate_uniformBernoulliShift {k l : ℕ} [NeZero k] [NeZero l] (hkl : k ≠ l) :
    ¬ ∃ φ : (ℤ → Fin k) ≃ᵐ (ℤ → Fin l),
        MeasurePreserving φ
          (bernoulliMeasure (uniformMeasure k))
          (bernoulliMeasure (uniformMeasure l)) ∧
        ∀ ω, φ (bernoulliShift (Fin k) ω) = bernoulliShift (Fin l) (φ ω) := by
  rintro ⟨φ, hφ, hconj⟩
  have hent := ksEntropy_eq_of_conjugate φ hφ hconj
  rw [ksEntropy_uniformBernoulliShift k, ksEntropy_uniformBernoulliShift l] at hent
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.pos l
  have hlog : Real.log k = Real.log l :=
    (ENNReal.ofReal_eq_ofReal_iff (Real.log_nonneg hk1) (Real.log_nonneg hl1)).mp hent
  have hcast : (k : ℝ) = (l : ℝ) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (NeZero.pos k)))
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (NeZero.pos l))) hlog
  exact hkl (Nat.cast_injective hcast)

/-- **Non-isomorphism of the uniform 2-shift and 3-shift (Kolmogorov 1958).**
The two-sided Bernoulli shift with uniform weights `(1/2, 1/2)` and the two-sided Bernoulli shift
with uniform weights `(1/3, 1/3, 1/3)` are not metrically isomorphic. -/
theorem not_conjugate_two_three_shift :
    ¬ ∃ φ : (ℤ → Fin 2) ≃ᵐ (ℤ → Fin 3),
        MeasurePreserving φ
          (bernoulliMeasure (uniformMeasure 2))
          (bernoulliMeasure (uniformMeasure 3)) ∧
        ∀ ω, φ (bernoulliShift (Fin 2) ω) = bernoulliShift (Fin 3) (φ ω) :=
  not_conjugate_uniformBernoulliShift (by decide : (2 : ℕ) ≠ 3)

/-- **Mod-0 Non-Isomorphism of Uniform Bernoulli Shifts (Kolmogorov 1958).**
For any `k ≠ l` (`k, l ≥ 1`), the uniform `k`-shift and uniform `l`-shift are not even
mod-0 (almost-everywhere) conjugate. -/
theorem not_modZeroConjugate_uniformBernoulliShift {k l : ℕ} [NeZero k] [NeZero l]
    (hkl : k ≠ l) :
    ¬ IsModZeroConjugate
        (bernoulliMeasure (uniformMeasure k)) (bernoulliShift (Fin k))
        (bernoulliMeasure (uniformMeasure l)) (bernoulliShift (Fin l)) := by
  intro hconj
  have hent := ksEntropy_eq_of_modZeroConjugate
    (measurePreserving_bernoulliShift (uniformMeasure k))
    (measurePreserving_bernoulliShift (uniformMeasure l)) hconj
  rw [ksEntropy_uniformBernoulliShift k, ksEntropy_uniformBernoulliShift l] at hent
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.pos l
  have hlog : Real.log k = Real.log l :=
    (ENNReal.ofReal_eq_ofReal_iff (Real.log_nonneg hk1) (Real.log_nonneg hl1)).mp hent
  have hcast : (k : ℝ) = (l : ℝ) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (NeZero.pos k)))
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (NeZero.pos l))) hlog
  exact hkl (Nat.cast_injective hcast)

/-- **Mod-0 non-isomorphism of the uniform 2-shift and 3-shift (Kolmogorov 1958).** -/
theorem not_modZeroConjugate_two_three_shift :
    ¬ IsModZeroConjugate
        (bernoulliMeasure (uniformMeasure 2)) (bernoulliShift (Fin 2))
        (bernoulliMeasure (uniformMeasure 3)) (bernoulliShift (Fin 3)) :=
  not_modZeroConjugate_uniformBernoulliShift (by decide : (2 : ℕ) ≠ 3)

end BernoulliShifts

/-! ### Section 6: Finite-state Markov shifts and their exact metric entropy -/

section MarkovShifts

variable {X : Type*} [MeasurableSpace X] {ι : Type*}

/-- A transition matrix `P : ι → ι → ℝ≥0∞` on a finite state space is **stochastic** if every
row sums to `1`. -/
def IsStochasticMatrix [Fintype ι] (P : ι → ι → ℝ≥0∞) : Prop :=
  ∀ i : ι, ∑ j : ι, P i j = 1

/-- A distribution `π : ι → ℝ≥0∞` is **stationary** for `P` if `∑ i, π i = 1` and
`∑ i, π i * P i j = π j` for every state `j`. -/
def IsStationaryDist [Fintype ι] (π : ι → ℝ≥0∞) (P : ι → ι → ℝ≥0∞) : Prop :=
  (∑ i : ι, π i = 1) ∧ ∀ j : ι, ∑ i : ι, π i * P i j = π j

lemma IsStochasticMatrix.le_one [Fintype ι] {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (i j : ι) : P i j ≤ 1 := by
  rw [← hP i]
  exact Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ j)

lemma IsStochasticMatrix.ne_top [Fintype ι] {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (i j : ι) : P i j ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (hP.le_one i j)

lemma IsStochasticMatrix.sum_toReal [Fintype ι] {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (i : ι) : ∑ j : ι, (P i j).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun j _ ↦ hP.ne_top i j), hP i, ENNReal.toReal_one]

lemma IsStationaryDist.le_one [Fintype ι] {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hπ : IsStationaryDist π P) (i : ι) : π i ≤ 1 := by
  rw [← hπ.1]
  exact Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i)

lemma IsStationaryDist.ne_top [Fintype ι] {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hπ : IsStationaryDist π P) (i : ι) : π i ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (hπ.le_one i)

lemma IsStationaryDist.sum_toReal [Fintype ι] {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hπ : IsStationaryDist π P) : ∑ i : ι, (π i).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun i _ ↦ hπ.ne_top i), hπ.1, ENNReal.toReal_one]

/-- The Shannon–Markov entropy rate `h(π, P) = -∑_{i, j} π_i P_{ij} log P_{ij}` of a stationary
Markov chain with stationary distribution `π` and transition matrix `P`. -/
noncomputable def markovEntropyRate [Fintype ι] (π : ι → ℝ≥0∞) (P : ι → ι → ℝ≥0∞) : ℝ :=
  ∑ i : ι, ∑ j : ι, (π i).toReal * Real.negMulLog (P i j).toReal

/-- Nonnegativity of the Markov entropy rate: `0 ≤ h(π, P)`. -/
theorem markovEntropyRate_nonneg [Fintype ι] {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) :
    0 ≤ markovEntropyRate π P := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.negMulLog_nonneg ENNReal.toReal_nonneg ?_)
  exact (ENNReal.toReal_le_toReal (hP.ne_top i j) ENNReal.one_ne_top).mpr (hP.le_one i j)

/-- Upper bound on the Markov entropy rate: `h(π, P) ≤ log |ι|`. -/
theorem markovEntropyRate_le_log_card [Fintype ι] {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P) :
    markovEntropyRate π P ≤ Real.log (Fintype.card ι) := by
  have huniv_ne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := hπ.1
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  unfold markovEntropyRate
  calc ∑ i : ι, ∑ j : ι, (π i).toReal * Real.negMulLog (P i j).toReal
      = ∑ i : ι, (π i).toReal * ∑ j : ι, Real.negMulLog (P i j).toReal := by
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i : ι, (π i).toReal * Real.log (Fintype.card ι) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        simpa [Finset.card_univ] using
          sum_negMulLog_le_log_card (Finset.univ : Finset ι) huniv_ne
            (fun j _ ↦ ENNReal.toReal_nonneg) (hP.sum_toReal i)
    _ = (∑ i : ι, (π i).toReal) * Real.log (Fintype.card ι) := (Finset.sum_mul _ _ _).symm
    _ = Real.log (Fintype.card ι) := by rw [hπ.sum_toReal, one_mul]

/-- Bernoulli shifts are the special case of Markov shifts with state-independent rows
`P i j = p j`: `markovEntropyRate π (fun _ j ↦ p j) = ∑ j, η(p j)`. -/
theorem markovEntropyRate_bernoulli [Fintype ι] {π p : ι → ℝ≥0∞} (hπ1 : ∑ i : ι, π i = 1) :
    markovEntropyRate π (fun _ j ↦ p j) = ∑ j : ι, Real.negMulLog (p j).toReal := by
  have hne : ∀ i : ι, π i ≠ ⊤ := fun i ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top <| by
      rw [← hπ1]
      exact Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i)
  have hsum : ∑ i : ι, (π i).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ ↦ hne i), hπ1, ENNReal.toReal_one]
  unfold markovEntropyRate
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]

/-- Markov cylinder weight `π(w 0) * ∏_{m < n} P(w m, w (m + 1))` of a length-`n + 1` word. -/
noncomputable def markovWordProb (π : ι → ℝ≥0∞) (P : ι → ι → ℝ≥0∞) {n : ℕ}
    (w : Fin (n + 1) → ι) : ℝ≥0∞ :=
  π (w 0) * ∏ m : Fin n, P (w m.castSucc) (w m.succ)

lemma markovWordProb_snoc (π : ι → ℝ≥0∞) (P : ι → ι → ℝ≥0∞) {n : ℕ}
    (w : Fin (n + 1) → ι) (a : ι) :
    markovWordProb π P (Fin.snoc (α := fun _ : Fin (n + 2) ↦ ι) w a) =
      markovWordProb π P w * P (w (Fin.last n)) a := by
  unfold markovWordProb
  have h0 : Fin.snoc (α := fun _ : Fin (n + 2) ↦ ι) w a 0 = w 0 := by
    have h : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h, Fin.snoc_castSucc]
  rw [h0, Fin.prod_univ_castSucc, mul_assoc]
  congr 1
  congr 1
  · refine Finset.prod_congr rfl fun m _ ↦ ?_
    have h2 : (m.castSucc : Fin (n + 1)).succ = m.succ.castSucc := by ext; simp
    rw [Fin.snoc_castSucc, h2, Fin.snoc_castSucc]
  · have hlast : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
    rw [Fin.snoc_castSucc, hlast, Fin.snoc_last]

lemma markovWordProb_cons (π : ι → ℝ≥0∞) (P : ι → ι → ℝ≥0∞) {n : ℕ}
    (a : ι) (w : Fin (n + 1) → ι) :
    markovWordProb π P (Fin.cons (α := fun _ : Fin (n + 2) ↦ ι) a w) =
      π a * P a (w 0) * ∏ m : Fin n, P (w m.castSucc) (w m.succ) := by
  unfold markovWordProb
  rw [Fin.cons_zero, Fin.prod_univ_succ, ← mul_assoc]
  have h0 : (0 : Fin (n + 1)).castSucc = 0 := rfl
  rw [h0, Fin.cons_zero, Fin.cons_succ]
  congr 1

lemma markovWordProb_ne_top [Fintype ι] {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P) {n : ℕ}
    (w : Fin (n + 1) → ι) : markovWordProb π P w ≠ ⊤ := by
  unfold markovWordProb
  exact ENNReal.mul_ne_top (hπ.ne_top _) (ENNReal.prod_ne_top fun m _ ↦ hP.ne_top _ _)

lemma sum_markovWordProb_snoc [Fintype ι] {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) {n : ℕ} (w : Fin (n + 1) → ι) :
    ∑ a : ι, markovWordProb π P (Fin.snoc (α := fun _ : Fin (n + 2) ↦ ι) w a) =
      markovWordProb π P w := by
  simp_rw [markovWordProb_snoc, ← Finset.mul_sum]
  rw [hP (w (Fin.last n)), mul_one]

lemma sum_markovWordProb_cons [Fintype ι] {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hπ : IsStationaryDist π P) {n : ℕ} (w : Fin (n + 1) → ι) :
    ∑ a : ι, markovWordProb π P (Fin.cons (α := fun _ : Fin (n + 2) ↦ ι) a w) =
      markovWordProb π P w := by
  simp_rw [markovWordProb_cons, ← Finset.sum_mul, hπ.2]
  rfl

lemma sum_markovWordProb_last_ennreal [Fintype ι] [DecidableEq ι]
    {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞} (hπ : IsStationaryDist π P) :
    ∀ (n : ℕ) (i : ι),
      ∑ w : Fin (n + 1) → ι, (if w (Fin.last n) = i then markovWordProb π P w else 0) = π i
  | 0, i => by
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [markovWordProb]
  | n + 1, i => by
    have ih := sum_markovWordProb_last_ennreal hπ n
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ ι)).sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ (a : ι) (w : Fin (n + 1) → ι),
        (if Fin.snocEquiv (fun _ : Fin (n + 2) ↦ ι) (a, w) (Fin.last (n + 1)) = i
          then markovWordProb π P (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ ι) (a, w)) else 0) =
        (if a = i then markovWordProb π P w * P (w (Fin.last n)) a else 0) := fun a w ↦ by
      change (if Fin.snoc (α := fun _ : Fin (n + 2) ↦ ι) w a (Fin.last (n + 1)) = i
        then markovWordProb π P (Fin.snoc (α := fun _ : Fin (n + 2) ↦ ι) w a) else 0) = _
      rw [Fin.snoc_last, markovWordProb_snoc]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc ∑ w : Fin (n + 1) → ι, markovWordProb π P w * P (w (Fin.last n)) i
        = ∑ w : Fin (n + 1) → ι,
            ∑ k : ι, (if w (Fin.last n) = k then markovWordProb π P w * P k i else 0) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sum_ite_eq (b := fun k ↦ markovWordProb π P w * P k i)]
          simp
      _ = ∑ k : ι, ∑ w : Fin (n + 1) → ι,
            (if w (Fin.last n) = k then markovWordProb π P w else 0) * P k i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ k : ι, π k * P k i := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_mul, ih k]
      _ = π i := hπ.2 i

lemma sum_negMulLog_markovWordProb [Fintype ι] {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P) :
    ∀ n : ℕ,
      ∑ w : Fin (n + 1) → ι, Real.negMulLog (markovWordProb π P w).toReal =
        (∑ i : ι, Real.negMulLog (π i).toReal) + (n : ℝ) * markovEntropyRate π P
  | 0 => by
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [markovWordProb]
  | n + 1 => by
    classical
    have ih := sum_negMulLog_markovWordProb hP hπ n
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ ι)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    have hstep : ∀ (w : Fin (n + 1) → ι) (a : ι),
        Real.negMulLog
          (markovWordProb π P (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ ι) (a, w))).toReal =
        (P (w (Fin.last n)) a).toReal * Real.negMulLog (markovWordProb π P w).toReal +
          (markovWordProb π P w).toReal * Real.negMulLog (P (w (Fin.last n)) a).toReal := by
      intro w a
      change Real.negMulLog
        (markovWordProb π P (Fin.snoc (α := fun _ : Fin (n + 2) ↦ ι) w a)).toReal = _
      rw [markovWordProb_snoc, ENNReal.toReal_mul, Real.negMulLog_mul]
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul, hP.sum_toReal, one_mul,
      ← Finset.mul_sum, ih]
    have hsecond :
        ∑ w : Fin (n + 1) → ι,
          (markovWordProb π P w).toReal * ∑ a : ι, Real.negMulLog (P (w (Fin.last n)) a).toReal =
        markovEntropyRate π P := by
      calc ∑ w : Fin (n + 1) → ι,
              (markovWordProb π P w).toReal *
                ∑ a : ι, Real.negMulLog (P (w (Fin.last n)) a).toReal
          = ∑ w : Fin (n + 1) → ι, ∑ k : ι,
              (if w (Fin.last n) = k
                then (markovWordProb π P w).toReal * ∑ a : ι, Real.negMulLog (P k a).toReal
                else 0) := by
            refine Finset.sum_congr rfl fun w _ ↦ by simp
        _ = ∑ k : ι, (∑ w : Fin (n + 1) → ι,
              (if w (Fin.last n) = k then markovWordProb π P w else 0).toReal) *
              ∑ a : ι, Real.negMulLog (P k a).toReal := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            split_ifs <;> simp
        _ = ∑ k : ι, (π k).toReal * ∑ a : ι, Real.negMulLog (P k a).toReal := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1
            rw [← ENNReal.toReal_sum (fun w _ ↦ by
              split_ifs
              · exact markovWordProb_ne_top hP hπ w
              · exact ENNReal.zero_ne_top),
              sum_markovWordProb_last_ennreal hπ n k]
        _ = markovEntropyRate π P := by
            unfold markovEntropyRate
            refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    rw [hsecond]
    push_cast
    ring

/-- A finite partition `α : X → ι` has stationary Markov finite-dimensional distributions with
stationary law `π` and transition matrix `P` under `T` if every `(n + 1)`-step dynamical cylinder
has measure `π(w 0) * ∏_{m < n} P(w m, w (m + 1))`. -/
def IsMarkovPartition (μ : Measure X) (T : X → X) (α : X → ι)
    (π : ι → ℝ≥0∞) (P : ι → ι → ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (w : Fin (n + 1) → ι),
    μ (dynJoin T α (n + 1) ⁻¹' {w}) = markovWordProb π P w

/-- **Exact `n`-step dynamical partition entropy of a finite-state Markov shift.**
For every `n ≥ 1`,
`H_μ(⋁_{k < n} T⁻ᵏ α) = H(π) + (n - 1) * h(π, P)`. -/
theorem dynEntropy_markov {μ : Measure X} {T : X → X} [Fintype ι]
    {α : X → ι} {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P)
    (hM : IsMarkovPartition μ T α π P) {n : ℕ} (hn : 1 ≤ n) :
    dynEntropy μ T α n =
      (∑ i : ι, Real.negMulLog (π i).toReal) + ((n : ℝ) - 1) * markovEntropyRate π P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold dynEntropy partEntropy
  simp_rw [Measure.real, hM m]
  rw [sum_negMulLog_markovWordProb hP hπ m]
  push_cast
  ring

/-- **Dynamical entropy rate of a finite-state Markov shift.**
`h_μ(T, α) = -∑_{i, j} π_i P_{ij} log P_{ij}`. -/
theorem dynEntropyRate_markov {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) [Fintype ι] {α : X → ι} (hα : IsMeasurablePartition α)
    {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P)
    (hM : IsMarkovPartition μ T α π P) :
    dynEntropyRate μ T α = markovEntropyRate π P := by
  let Hπ : ℝ := ∑ i : ι, Real.negMulLog (π i).toReal
  let hR : ℝ := markovEntropyRate π P
  have htend : Tendsto (fun n : ℕ ↦ (Hπ - hR) / (n : ℝ) + hR) atTop (𝓝 (0 + hR)) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  rw [zero_add] at htend
  have hcongr : ∀ᶠ n : ℕ in atTop,
      dynEntropy μ T α n / (n : ℝ) = (Hπ - hR) / (n : ℝ) + hR := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [dynEntropy_markov hP hπ hM hn]
    change (Hπ + ((n : ℝ) - 1) * hR) / (n : ℝ) = (Hπ - hR) / (n : ℝ) + hR
    field_simp [hn_ne]
    ring
  exact tendsto_nhds_unique (tendsto_dynEntropy_div hT hα) (htend.congr' (hcongr.mono fun _ h ↦ h.symm))

/-- **Kolmogorov–Sinai metric entropy of a finite-state Markov shift with generator `α`.**
If `T : X ≃ᵐ X` is invertible and measure-preserving and `α` is a generating stationary Markov
partition with stationary law `π` and transition matrix `P`, then
`h_μ(T) = ENNReal.ofReal (markovEntropyRate π P)`. -/
theorem ksEntropy_markovShift {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) [Fintype ι] {α : X → ι}
    (hα : IsMeasurablePartition α) (hgen : IsGenerator T α)
    {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P)
    (hM : IsMarkovPartition μ T α π P) :
    ksEntropy μ T = ENNReal.ofReal (markovEntropyRate π P) := by
  rw [ksEntropy_eq_of_generator T hT hα hgen, dynEntropyRate_markov hT hα hP hπ hM]

/-! #### Explicit construction of the two-sided stationary finite-state Markov shift -/

section TwoSidedMarkovConstruction

variable [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- One-step Markov kernel on finite prefixes `Finset.Iic n → ι`, reading the last coordinate. -/
noncomputable def markovStepKernel (P : ι → ι → ℝ≥0∞) (n : ℕ) :
    ProbabilityTheory.Kernel ((i : Finset.Iic n) → ι) ι where
  toFun x := ∑ j : ι, P (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) j • Measure.dirac j
  measurable' := Measurable.of_discrete

lemma isMarkovKernel_markovStepKernel {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (markovStepKernel P n) where
  isProbabilityMeasure x := ⟨by
    change (∑ j : ι, P (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) j • Measure.dirac j) Set.univ = 1
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact hP _⟩

/-- One-sided Markov trajectory measure on `ℕ → ι` starting from state `a : ι`, constructed via
the Ionescu–Tulcea theorem (`ProbabilityTheory.Kernel.traj`). -/
noncomputable def oneSidedMarkovMeasure (P : ι → ι → ℝ≥0∞)
    (hP : IsStochasticMatrix P) (a : ι) : Measure (ℕ → ι) :=
  letI := fun n ↦ isMarkovKernel_markovStepKernel hP n
  ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ι) (markovStepKernel P) 0 (fun _ ↦ a)

private lemma isProbabilityMeasure_oneSidedMarkovMeasure (P : ι → ι → ℝ≥0∞)
    (hP : IsStochasticMatrix P) (a : ι) :
    IsProbabilityMeasure (oneSidedMarkovMeasure P hP a) := by
  unfold oneSidedMarkovMeasure
  let _ := fun n ↦ isMarkovKernel_markovStepKernel hP n
  infer_instance

private lemma partialTraj_markovStepKernel_singleton [DecidableEq ι]
    {P : ι → ι → ℝ≥0∞} (hP : IsStochasticMatrix P) (a : ι) :
    ∀ (n : ℕ) (v : (i : Finset.Iic n) → ι),
      ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ι)
          (markovStepKernel P) 0 n (fun _ ↦ a) {v} =
        (if v ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩ = a then 1 else 0) *
          ∏ m : Fin n, P (v ⟨m.1, Finset.mem_Iic.mpr (by omega)⟩)
                         (v ⟨m.1 + 1, Finset.mem_Iic.mpr (by omega)⟩)
  | 0, v => by
    rw [ProbabilityTheory.Kernel.partialTraj_self, ProbabilityTheory.Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton v)]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Set.indicator_apply,
      Set.mem_singleton_iff]
    have hiff : (fun _ : Finset.Iic 0 ↦ a) = v ↔ v ⟨0, Finset.mem_Iic.mpr le_rfl⟩ = a := by
      constructor
      · intro h
        exact (congrFun h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).symm
      · intro h
        ext ⟨k, hk⟩
        have hk0 : k = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hk)
        subst hk0
        exact h.symm
    by_cases hv : v ⟨0, Finset.mem_Iic.mpr le_rfl⟩ = a
    · simp [hv, hiff.mpr hv]
    · simp [hv, mt hiff.mp hv]
  | n + 1, v => by
    let _ := fun k ↦ isMarkovKernel_markovStepKernel hP k
    have ih := partialTraj_markovStepKernel_singleton hP a n
    rw [← ProbabilityTheory.Kernel.partialTraj_comp_partialTraj (X := fun _ : ℕ ↦ ι)
          (Nat.zero_le n) (Nat.le_succ n),
      ProbabilityTheory.Kernel.comp_apply,
      Measure.bind_apply (measurableSet_singleton v)
        (ProbabilityTheory.Kernel.measurable _).aemeasurable,
      lintegral_fintype]
    let vpre : (i : Finset.Iic n) → ι := fun i ↦ v ⟨i.1, Finset.mem_Iic.mpr (by
      have := Finset.mem_Iic.mp i.2; omega)⟩
    let vlast : ι := v ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
    have hstep : ∀ y : (i : Finset.Iic n) → ι,
        ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ι)
            (markovStepKernel P) n (n + 1) y {v} =
          (if y = vpre then P (v ⟨n, Finset.mem_Iic.mpr (by omega)⟩) vlast else 0) := by
      intro y
      rw [ProbabilityTheory.Kernel.partialTraj_succ_self (X := fun _ : ℕ ↦ ι),
        ProbabilityTheory.Kernel.map_apply _ (measurable_IicProdIoc (X := fun _ : ℕ ↦ ι)),
        Measure.map_apply (measurable_IicProdIoc (X := fun _ : ℕ ↦ ι)) (measurableSet_singleton v),
        ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply]
      have hpre : IicProdIoc (X := fun _ : ℕ ↦ ι) n (n + 1) ⁻¹' {v} =
          ({vpre} : Set ((i : Finset.Iic n) → ι)) ×ˢ
            ({MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ι) n vlast} :
              Set ((i : Finset.Ioc n (n + 1)) → ι)) := by
        ext ⟨p, q⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, funext_iff]
        constructor
        · intro h
          refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
          · have hi := h ⟨i.1, Finset.mem_Iic.mpr (by have := Finset.mem_Iic.mp i.2; omega)⟩
            rw [IicProdIoc_def] at hi
            have hle : i.1 ≤ n := Finset.mem_Iic.mp i.2
            simpa [hle, vpre] using hi
          · have hj_mem := Finset.mem_Ioc.mp j.2
            have hj_eq : j.1 = n + 1 := by omega
            have hj := h ⟨j.1, Finset.mem_Iic.mpr (by omega)⟩
            rw [IicProdIoc_def] at hj
            have hnotle : ¬ j.1 ≤ n := by omega
            have hq : q j = v ⟨j.1, Finset.mem_Iic.mpr (by omega)⟩ := by simpa [hnotle] using hj
            rw [hq]
            have hsing : MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ι) n vlast j = vlast := by
              simp [MeasurableEquiv.piSingleton]
            rw [hsing]
            congr 1
            exact Subtype.ext hj_eq
        · rintro ⟨hp, hq⟩ ⟨k, hk⟩
          rw [IicProdIoc_def]
          by_cases hkn : k ≤ n
          · simpa [hkn, vpre] using hp ⟨k, Finset.mem_Iic.mpr hkn⟩
          · have hk_mem := Finset.mem_Iic.mp hk
            have hk_eq : k = n + 1 := by omega
            have hq' := hq ⟨k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
            have hsing : MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ι) n vlast
                ⟨k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩ = vlast := by
              simp [MeasurableEquiv.piSingleton]
            simp only [hkn, ↓reduceDIte]
            rw [hq', hsing]
            exact congrArg v (Subtype.ext hk_eq.symm)
      rw [hpre, Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton vpre),
        ProbabilityTheory.Kernel.map_apply _
          (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ι) n).measurable,
        Measure.map_apply (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ι) n).measurable
          (measurableSet_singleton _)]
      have hsing_pre : (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ι) n) ⁻¹'
          {MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ι) n vlast} = {vlast} := by
        ext x
        simp
      rw [hsing_pre]
      simp only [Set.indicator_apply, Set.mem_singleton_iff]
      by_cases hyv : y = vpre
      · subst hyv
        simp only [↓reduceIte, Pi.one_apply, one_mul]
        change (∑ j : ι, P (vpre ⟨n, Finset.mem_Iic.mpr le_rfl⟩) j • Measure.dirac j) {vlast} = _
        simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton vlast), Set.indicator_apply,
          Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, vpre]
      · simp [hyv]
    simp_rw [hstep]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hmul_comm :
        ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ι)
            (markovStepKernel P) 0 n (fun _ ↦ a) {vpre} *
          P (v ⟨n, Finset.mem_Iic.mpr (by omega)⟩) vlast =
        (if v ⟨0, Finset.mem_Iic.mpr (Nat.zero_le (n + 1))⟩ = a then 1 else 0) *
          ∏ m : Fin (n + 1), P (v ⟨m.1, Finset.mem_Iic.mpr (by omega)⟩)
                               (v ⟨m.1 + 1, Finset.mem_Iic.mpr (by omega)⟩) := by
      rw [ih vpre, mul_assoc, Fin.prod_univ_castSucc]
      rfl
    rw [mul_comm]
    simpa [ite_mul] using hmul_comm

private lemma oneSidedMarkovMeasure_prefix [DecidableEq ι] {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (a : ι) (n : ℕ) (w : Fin (n + 1) → ι) :
    oneSidedMarkovMeasure P hP a {f : ℕ → ι | ∀ k : Fin (n + 1), f k = w k} =
      (if w 0 = a then 1 else 0) * ∏ m : Fin n, P (w m.castSucc) (w m.succ) := by
  let _ := fun k ↦ isMarkovKernel_markovStepKernel hP k
  let v : (i : Finset.Iic n) → ι := fun i ↦ w ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩
  have hpre : {f : ℕ → ι | ∀ k : Fin (n + 1), f k = w k} =
      Preorder.frestrictLe n ⁻¹' ({v} : Set ((i : Finset.Iic n) → ι)) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      Preorder.frestrictLe]
    constructor
    · intro h i
      exact h ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩
    · intro h k
      exact h ⟨k.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.isLt)⟩
  rw [hpre]
  have hmap := ProbabilityTheory.Kernel.traj_map_frestrictLe (X := fun _ : ℕ ↦ ι)
    (κ := markovStepKernel P) 0 n
  have hmap_apply := congrArg (fun K ↦ K (fun _ : Finset.Iic 0 ↦ a) {v}) hmap
  rw [ProbabilityTheory.Kernel.map_apply _ (Preorder.measurable_frestrictLe n),
    Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton v)] at hmap_apply
  unfold oneSidedMarkovMeasure
  rw [hmap_apply, partialTraj_markovStepKernel_singleton hP a n v]
  rfl

/-- Time-reversed transition matrix `P*(i, j) = π(j) P(j, i) / π(i)` (with fallback `P i j` when
`π i = 0`). -/
noncomputable def revMatrix (π : ι → ℝ≥0∞) (P : ι → ι → ℝ≥0∞) (i j : ι) : ℝ≥0∞ :=
  if π i = 0 then P i j else π j * P j i / π i

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
lemma isStochasticMatrix_revMatrix {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P) :
    IsStochasticMatrix (revMatrix π P) := by
  intro i
  unfold revMatrix
  by_cases hi : π i = 0
  · simp [hi, hP i]
  · simp only [hi, ↓reduceIte, div_eq_mul_inv]
    rw [← Finset.sum_mul, hπ.2 i, ← div_eq_mul_inv]
    exact ENNReal.div_self hi (hπ.ne_top i)

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private lemma mul_revMatrix {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hπ : IsStationaryDist π P) (i j : ι) :
    π i * revMatrix π P i j = π j * P j i := by
  unfold revMatrix
  by_cases hi : π i = 0
  · simp only [hi, ↓reduceIte, zero_mul]
    have hle : π j * P j i ≤ ∑ k : ι, π k * P k i :=
      Finset.single_le_sum (f := fun k ↦ π k * P k i) (fun _ _ ↦ bot_le) (Finset.mem_univ j)
    rw [hπ.2 i, hi] at hle
    exact (le_antisymm hle bot_le).symm
  · simp only [hi, ↓reduceIte]
    exact ENNReal.mul_div_cancel hi (hπ.ne_top i)

/-- Gluing a forward trajectory `ℕ → ι` and a backward trajectory `ℕ → ι` into a two-sided
sequence `ℤ → ι`. -/
def glueTwoSided (p : (ℕ → ι) × (ℕ → ι)) : ℤ → ι :=
  fun z ↦ if 0 ≤ z then p.1 z.toNat else p.2 (-z).toNat

omit [Fintype ι] [DiscreteMeasurableSpace ι] in
private lemma measurable_glueTwoSided : Measurable (glueTwoSided (ι := ι)) := by
  refine measurable_pi_iff.mpr fun z ↦ ?_
  by_cases hz : 0 ≤ z
  · have h : (fun p : (ℕ → ι) × (ℕ → ι) ↦ glueTwoSided p z) = fun p ↦ p.1 z.toNat := by
      ext p; simp [glueTwoSided, hz]
    rw [h]
    exact (measurable_pi_apply z.toNat).comp measurable_fst
  · have h : (fun p : (ℕ → ι) × (ℕ → ι) ↦ glueTwoSided p z) = fun p ↦ p.2 (-z).toNat := by
      ext p; simp [glueTwoSided, hz]
    rw [h]
    exact (measurable_pi_apply (-z).toNat).comp measurable_snd

/-- The stationary two-sided Markov measure on `ℤ → ι` with stationary law `π` and transition
matrix `P`, constructed by gluing forward (`P`) and time-reversed (`revMatrix π P`) Ionescu–Tulcea
trajectories conditioned on the time-0 state. -/
noncomputable def markovMeasure (π : ι → ℝ≥0∞) (P : ι → ι → ℝ≥0∞)
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P) : Measure (ℤ → ι) :=
  ∑ a : ι, π a •
    ((oneSidedMarkovMeasure P hP a).prod
      (oneSidedMarkovMeasure (revMatrix π P) (isStochasticMatrix_revMatrix hP hπ) a)).map
      glueTwoSided

instance instIsProbabilityMeasure_markovMeasure (π : ι → ℝ≥0∞) (P : ι → ι → ℝ≥0∞)
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P) :
    IsProbabilityMeasure (markovMeasure π P hP hπ) where
  measure_univ := by
    unfold markovMeasure
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    have h1 : ∀ a : ι,
        (((oneSidedMarkovMeasure P hP a).prod
          (oneSidedMarkovMeasure (revMatrix π P) (isStochasticMatrix_revMatrix hP hπ) a)).map
          glueTwoSided) Set.univ = 1 := fun a ↦ by
      have := isProbabilityMeasure_oneSidedMarkovMeasure P hP a
      have := isProbabilityMeasure_oneSidedMarkovMeasure (revMatrix π P)
        (isStochasticMatrix_revMatrix hP hπ) a
      rw [Measure.map_apply measurable_glueTwoSided MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    simp_rw [h1, mul_one]
    exact hπ.1

/-- Contiguous integer block cylinder `{ω : ℤ → ι | ∀ k : Fin (n + 1), ω (a + k) = w k}`. -/
private def intBlock (a : ℤ) (n : ℕ) (w : Fin (n + 1) → ι) : Set (ℤ → ι) :=
  {ω | ∀ k : Fin (n + 1), ω (a + k) = w k}

private lemma measurableSet_intBlock (a : ℤ) (n : ℕ) (w : Fin (n + 1) → ι) :
    MeasurableSet (intBlock a n w) := by
  have h : intBlock a n w = ⋂ k : Fin (n + 1), (fun ω : ℤ → ι ↦ ω (a + k)) ⁻¹' {w k} := by
    ext ω; simp [intBlock]
  rw [h]
  exact MeasurableSet.iInter fun k ↦ (measurable_pi_apply (a + k)) (measurableSet_singleton _)

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private lemma telescope_revMatrix {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hπ : IsStationaryDist π P) :
    ∀ (L : ℕ) (u : Fin (L + 1) → ι),
      π (u (Fin.last L)) *
          ∏ m : Fin L, revMatrix π P (u ⟨L - m.1, by omega⟩) (u ⟨L - (m.1 + 1), by omega⟩) =
        π (u 0) * ∏ m : Fin L, P (u m.castSucc) (u m.succ)
  | 0, u => by simp
  | L + 1, u => by
    let u' : Fin (L + 1) → ι := fun k ↦ u k.castSucc
    have ih := telescope_revMatrix hπ L u'
    rw [Fin.prod_univ_succ, ← mul_assoc]
    have h0 : (⟨L + 1 - (0 : Fin (L + 1)).1, by omega⟩ : Fin (L + 2)) = Fin.last (L + 1) := by
      ext; simp
    have h1 : (⟨L + 1 - ((0 : Fin (L + 1)).1 + 1), by omega⟩ : Fin (L + 2)) =
        (Fin.last L).castSucc := by
      ext; simp
    rw [h0, h1, mul_revMatrix hπ]
    have htail :
        ∏ m : Fin L, revMatrix π P (u ⟨L + 1 - m.succ.1, by omega⟩)
          (u ⟨L + 1 - (m.succ.1 + 1), by omega⟩) =
        ∏ m : Fin L, revMatrix π P (u' ⟨L - m.1, by omega⟩)
          (u' ⟨L - (m.1 + 1), by omega⟩) := by
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      congr 1 <;> (simp only [u', Fin.castSucc]; congr 1; ext; dsimp; omega)
    rw [htail]
    calc (π (u (Fin.last L).castSucc) * P (u (Fin.last L).castSucc) (u (Fin.last (L + 1)))) *
            ∏ m : Fin L, revMatrix π P (u' ⟨L - m.1, by omega⟩) (u' ⟨L - (m.1 + 1), by omega⟩)
        = (π (u' (Fin.last L)) *
            ∏ m : Fin L, revMatrix π P (u' ⟨L - m.1, by omega⟩) (u' ⟨L - (m.1 + 1), by omega⟩)) *
            P (u (Fin.last L).castSucc) (u (Fin.last (L + 1))) := by
          simp only [u']; ring
      _ = (π (u' 0) * ∏ m : Fin L, P (u' m.castSucc) (u' m.succ)) *
            P (u (Fin.last L).castSucc) (u (Fin.last (L + 1))) := by rw [ih]
      _ = π (u 0) * ∏ m : Fin (L + 1), P (u m.castSucc) (u m.succ) := by
          rw [mul_assoc, Fin.prod_univ_castSucc]
          rfl

private lemma markovMeasure_block_containing_zero [DecidableEq ι]
    {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P)
    (L R n : ℕ) (hLR : L + R = n) (w : Fin (n + 1) → ι) :
    markovMeasure π P hP hπ (intBlock (-(L : ℤ)) n w) = markovWordProb π P w := by
  subst hLR
  let wf : Fin (R + 1) → ι := fun k ↦ w ⟨L + k.1, by omega⟩
  let Af : Set (ℕ → ι) := {f | ∀ k : Fin (R + 1), f k = wf k}
  let Bb : Set (ℕ → ι) := {g | ∀ k : Fin L, g (k.1 + 1) = w ⟨L - (k.1 + 1), by omega⟩}
  have hpre : glueTwoSided ⁻¹' intBlock (-(L : ℤ)) (L + R) w = Af ×ˢ Bb := by
    ext ⟨f, g⟩
    simp only [Set.mem_preimage, intBlock, Set.mem_ofPred_eq, Set.mem_prod, Af, Bb, wf]
    constructor
    · intro h
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · have hk := h ⟨L + k.1, by omega⟩
        have hz : 0 ≤ -(L : ℤ) + ((L + k.1 : ℕ) : ℤ) := by omega
        have hnat : (-(L : ℤ) + ((L + k.1 : ℕ) : ℤ)).toNat = k.1 := by omega
        dsimp only [glueTwoSided] at hk
        simp only [hz, ↓reduceIte, hnat] at hk
        exact hk
      · have hk := h ⟨L - (k.1 + 1), by omega⟩
        have hz : ¬ (0 ≤ -(L : ℤ) + ((L - (k.1 + 1) : ℕ) : ℤ)) := by omega
        have hnat : (-(-(L : ℤ) + ((L - (k.1 + 1) : ℕ) : ℤ))).toNat = k.1 + 1 := by omega
        dsimp only [glueTwoSided] at hk
        simp only [hz, ↓reduceIte, hnat] at hk
        exact hk
    · rintro ⟨hf, hg⟩ k
      by_cases hkL : L ≤ k.1
      · have hz : 0 ≤ -(L : ℤ) + (k.1 : ℤ) := by omega
        have hnat : (-(L : ℤ) + (k.1 : ℤ)).toNat = k.1 - L := by omega
        dsimp only [glueTwoSided]
        simp only [hz, ↓reduceIte, hnat]
        have := hf ⟨k.1 - L, by omega⟩
        convert this using 2
        ext; dsimp; omega
      · have hz : ¬ (0 ≤ -(L : ℤ) + (k.1 : ℤ)) := by omega
        have hnat : (-(-(L : ℤ) + (k.1 : ℤ))).toNat = (L - k.1 - 1) + 1 := by omega
        dsimp only [glueTwoSided]
        simp only [hz, ↓reduceIte, hnat]
        have := hg ⟨L - k.1 - 1, by omega⟩
        convert this using 2
        ext; dsimp; omega
  have hBb_meas : ∀ a : ι,
      oneSidedMarkovMeasure (revMatrix π P) (isStochasticMatrix_revMatrix hP hπ) a Bb =
        ∏ m : Fin L, revMatrix π P
          (if m.1 = 0 then a else w ⟨L - m.1, by omega⟩)
          (w ⟨L - (m.1 + 1), by omega⟩) := by
    intro a
    let wb : ι → Fin (L + 1) → ι := fun b k ↦
      if k.1 = 0 then b else w ⟨L - k.1, by omega⟩
    have hsplit : Bb = ⋃ b : ι, {g : ℕ → ι | ∀ k : Fin (L + 1), g k = wb b k} := by
      ext g
      simp only [Bb, Set.mem_ofPred_eq, Set.mem_iUnion, wb]
      constructor
      · intro hg
        refine ⟨g 0, fun k ↦ ?_⟩
        by_cases hk0 : k.1 = 0
        · simp [hk0]
        · simp only [hk0, ↓reduceIte]
          have hk1 : (k.1 - 1) + 1 = k.1 := by omega
          have hgw := hg ⟨k.1 - 1, by omega⟩
          have hidx : (⟨L - ((k.1 - 1) + 1), by omega⟩ : Fin (L + R + 1)) =
              ⟨L - k.1, by omega⟩ := Fin.ext (by simp [hk1])
          exact (congrArg g hk1.symm).trans (hgw.trans (congrArg w hidx))
      · rintro ⟨b, hb⟩ k
        have := hb ⟨k.1 + 1, by omega⟩
        simpa using this
    have hdisj : Pairwise (Disjoint on fun b : ι ↦
        {g : ℕ → ι | ∀ k : Fin (L + 1), g k = wb b k}) := by
      intro b₁ b₂ hne
      refine Set.disjoint_left.mpr fun g h₁ h₂ ↦ hne ?_
      have e1 := h₁ 0
      have e2 := h₂ 0
      simp only [wb, Fin.val_zero, ↓reduceIte] at e1 e2
      exact e1.symm.trans e2
    have hmeas_b : ∀ b : ι, MeasurableSet {g : ℕ → ι | ∀ k : Fin (L + 1), g k = wb b k} :=
      fun b ↦ by
        have h : {g : ℕ → ι | ∀ k : Fin (L + 1), g k = wb b k} =
            ⋂ k : Fin (L + 1), (fun g : ℕ → ι ↦ g k) ⁻¹' {wb b k} := by
          ext g; simp
        rw [h]
        exact MeasurableSet.iInter fun k ↦ (measurable_pi_apply _) (measurableSet_singleton _)
    rw [hsplit, measure_iUnion hdisj hmeas_b, tsum_fintype]
    simp_rw [oneSidedMarkovMeasure_prefix]
    have hwb0 : ∀ b : ι, wb b 0 = b := fun b ↦ by simp [wb]
    simp_rw [hwb0]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    simp only [wb, Fin.val_castSucc, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte]
  unfold markovMeasure
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  have hterm : ∀ a : ι,
      π a * (((oneSidedMarkovMeasure P hP a).prod
        (oneSidedMarkovMeasure (revMatrix π P) (isStochasticMatrix_revMatrix hP hπ) a)).map
        glueTwoSided) (intBlock (-(L : ℤ)) (L + R) w) =
      if w ⟨L, by omega⟩ = a then
        π (w ⟨L, by omega⟩) *
          (∏ m : Fin R, P (wf m.castSucc) (wf m.succ)) *
          (∏ m : Fin L, revMatrix π P (w ⟨L - m.1, by omega⟩) (w ⟨L - (m.1 + 1), by omega⟩))
      else 0 := by
    intro a
    have := isProbabilityMeasure_oneSidedMarkovMeasure P hP a
    have := isProbabilityMeasure_oneSidedMarkovMeasure (revMatrix π P)
      (isStochasticMatrix_revMatrix hP hπ) a
    rw [Measure.map_apply measurable_glueTwoSided (measurableSet_intBlock _ _ _),
      hpre, Measure.prod_prod, oneSidedMarkovMeasure_prefix hP a R wf, hBb_meas a]
    have hwf0 : wf 0 = w ⟨L, by omega⟩ := by simp [wf]
    rw [hwf0]
    by_cases ha : w ⟨L, by omega⟩ = a
    · subst ha
      simp only [↓reduceIte, one_mul, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      split_ifs with hm0
      · simp [hm0]
      · rfl
    · simp [ha]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let u : Fin (L + 1) → ι := fun k ↦ w ⟨k.1, by omega⟩
  have htel := telescope_revMatrix hπ L u
  have hmul :
      π (w ⟨L, by omega⟩) * (∏ m : Fin R, P (wf m.castSucc) (wf m.succ)) *
          (∏ m : Fin L, revMatrix π P (w ⟨L - m.1, by omega⟩) (w ⟨L - (m.1 + 1), by omega⟩)) =
        (π (u (Fin.last L)) *
          ∏ m : Fin L, revMatrix π P (u ⟨L - m.1, by omega⟩) (u ⟨L - (m.1 + 1), by omega⟩)) *
          ∏ m : Fin R, P (wf m.castSucc) (wf m.succ) := by
    simp only [u, Fin.last]
    ring
  rw [hmul, htel, mul_assoc]
  unfold markovWordProb
  congr 1
  rw [Fin.prod_univ_add (a := L) (b := R) (fun m : Fin (L + R) ↦ P (w m.castSucc) (w m.succ))]
  rfl

private lemma markovMeasure_block_strip_left {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P) {a : ℤ} {n : ℕ}
    (hprev : ∀ v : Fin (n + 2) → ι,
      markovMeasure π P hP hπ (intBlock (a - 1) (n + 1) v) = markovWordProb π P v)
    (w : Fin (n + 1) → ι) :
    markovMeasure π P hP hπ (intBlock a n w) = markovWordProb π P w := by
  have hunion : intBlock a n w =
      ⋃ b : ι, intBlock (a - 1) (n + 1) (Fin.cons (α := fun _ : Fin (n + 2) ↦ ι) b w) := by
    ext ω
    simp only [intBlock, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨ω (a - 1), fun k ↦ ?_⟩
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp
      · have hj : a - 1 + ((j.succ : Fin (n + 2)) : ℤ) = a + (j : ℤ) := by
          simp only [Fin.val_succ]; push_cast; ring
        rw [hj, Fin.cons_succ]
        exact h j
    · rintro ⟨b, hb⟩ j
      have hj := hb j.succ
      have hidx : a - 1 + ((j.succ : Fin (n + 2)) : ℤ) = a + (j : ℤ) := by
        simp only [Fin.val_succ]; push_cast; ring
      rwa [hidx, Fin.cons_succ] at hj
  have hdisj : Pairwise (Disjoint on fun b : ι ↦
      intBlock (a - 1) (n + 1) (Fin.cons (α := fun _ : Fin (n + 2) ↦ ι) b w)) := by
    intro b₁ b₂ hne
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
    have e1 := h₁ 0
    have e2 := h₂ 0
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.cons_zero] at e1 e2
    exact e1.symm.trans e2
  rw [hunion, measure_iUnion hdisj (fun b ↦ measurableSet_intBlock _ _ _), tsum_fintype]
  simp_rw [hprev]
  exact sum_markovWordProb_cons hπ w

private lemma markovMeasure_block_strip_right {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P) {a : ℤ} {n : ℕ}
    (hprev : ∀ v : Fin (n + 2) → ι,
      markovMeasure π P hP hπ (intBlock a (n + 1) v) = markovWordProb π P v)
    (w : Fin (n + 1) → ι) :
    markovMeasure π P hP hπ (intBlock a n w) = markovWordProb π P w := by
  have hunion : intBlock a n w =
      ⋃ b : ι, intBlock a (n + 1) (Fin.snoc (α := fun _ : Fin (n + 2) ↦ ι) w b) := by
    ext ω
    simp only [intBlock, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨ω (a + (n + 1 : ℕ)), fun k ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp
      · simp only [Fin.val_castSucc, Fin.snoc_castSucc]
        exact h j
    · rintro ⟨b, hb⟩ j
      have hj := hb j.castSucc
      simpa [Fin.snoc_castSucc] using hj
  have hdisj : Pairwise (Disjoint on fun b : ι ↦
      intBlock a (n + 1) (Fin.snoc (α := fun _ : Fin (n + 2) ↦ ι) w b)) := by
    intro b₁ b₂ hne
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
    have e1 := h₁ (Fin.last (n + 1))
    have e2 := h₂ (Fin.last (n + 1))
    simp only [Fin.snoc_last] at e1 e2
    exact e1.symm.trans e2
  rw [hunion, measure_iUnion hdisj (fun b ↦ measurableSet_intBlock _ _ _), tsum_fintype]
  simp_rw [hprev]
  exact sum_markovWordProb_snoc hP w

/-- Exact finite-dimensional cylinder formula for `markovMeasure` on every contiguous block
`[a, a + n]` in `ℤ` (independent of the starting index `a`). -/
theorem markovMeasure_block {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P)
    (a : ℤ) (n : ℕ) (w : Fin (n + 1) → ι) :
    markovMeasure π P hP hπ {ω | ∀ k : Fin (n + 1), ω (a + k) = w k} = markovWordProb π P w := by
  classical
  change markovMeasure π P hP hπ (intBlock a n w) = markovWordProb π P w
  by_cases ha0 : 0 ≤ a
  · have hstep : ∀ (m : ℕ) (k : ℕ) (v : Fin (k + 1) → ι),
        markovMeasure π P hP hπ (intBlock (m : ℤ) k v) = markovWordProb π P v := by
      intro m
      induction m with
      | zero =>
        intro k v
        simpa using markovMeasure_block_containing_zero hP hπ 0 k k (zero_add k) v
      | succ m ih =>
        intro k v
        apply markovMeasure_block_strip_left hP hπ (fun u ↦ ?_) v
        have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
        rw [hsub]
        exact ih (k + 1) u
    have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
    rw [← ha_eq]
    exact hstep a.toNat n w
  · by_cases han : 0 ≤ a + (n : ℤ)
    · let L : ℕ := (-a).toNat
      let R : ℕ := (a + (n : ℤ)).toNat
      have hL : -(L : ℤ) = a := by omega
      have hLR : L + R = n := by omega
      rw [← hL]
      exact markovMeasure_block_containing_zero hP hπ L R n hLR w
    · have hstep : ∀ (d : ℕ) (k : ℕ) (hd : a + ((k + d : ℕ) : ℤ) = 0) (v : Fin (k + 1) → ι),
          markovMeasure π P hP hπ (intBlock a k v) = markovWordProb π P v := by
        intro d
        induction d with
        | zero =>
          intro k hd v
          have hL : -(k : ℤ) = a := by omega
          rw [← hL]
          exact markovMeasure_block_containing_zero hP hπ k 0 k (add_zero k) v
        | succ d ih =>
          intro k hd v
          apply markovMeasure_block_strip_right hP hπ (fun u ↦ ?_) v
          exact ih (k + 1) (by omega) u
      exact hstep (-(a + (n : ℤ))).toNat n (by omega) w

/-- The two-sided shift `bernoulliShift ι` preserves the stationary Markov measure
`markovMeasure π P hP hπ`. -/
theorem measurePreserving_bernoulliShift_markovMeasure {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P) :
    MeasurePreserving (bernoulliShift ι) (markovMeasure π P hP hπ) (markovMeasure π P hP hπ) where
  measurable := (bernoulliShift ι).measurable
  map_eq := by
    classical
    refine Measure.ext_of_generateFrom_of_iUnion
      (measurableCylinders (fun _ : ℤ ↦ ι))
      (fun _ ↦ Set.univ)
      generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders
      (Set.iUnion_const Set.univ)
      (fun _ ↦ univ_mem_measurableCylinders _)
      (fun _ ↦ measure_ne_top _ _)
      fun S hS ↦ ?_
    rw [mem_measurableCylinders] at hS
    rcases hS with ⟨J, E, _, rfl⟩
    let M : ℕ := J.sup Int.natAbs
    have hJM : ∀ z ∈ J, -(M : ℤ) ≤ z ∧ z ≤ (M : ℤ) := fun z hz ↦ by
      have hle : z.natAbs ≤ M := Finset.le_sup hz
      omega
    let res : (Fin (2 * M + 1) → ι) → ((j : J) → ι) := fun w j ↦
      w ⟨(j.1 + (M : ℤ)).toNat, by have := hJM j.1 j.2; omega⟩
    let W : Finset (Fin (2 * M + 1) → ι) := Finset.univ.filter (fun w ↦ res w ∈ E)
    have hcyl_eq : cylinder (α := fun _ : ℤ ↦ ι) J E =
        ⋃ w ∈ W, intBlock (-(M : ℤ)) (2 * M) w := by
      ext ω
      simp only [cylinder, Set.mem_preimage, Set.mem_iUnion, W, Finset.mem_filter,
        Finset.mem_univ, true_and, intBlock, Set.mem_ofPred_eq]
      constructor
      · intro hω
        let w : Fin (2 * M + 1) → ι := fun k ↦ ω (-(M : ℤ) + k)
        refine ⟨w, ?_, fun _ ↦ rfl⟩
        have hres : res w = J.restrict ω := by
          ext j
          have := hJM j.1 j.2
          have hidx : -(M : ℤ) + (((j.1 + (M : ℤ)).toNat : ℕ) : ℤ) = j.1 := by omega
          change ω (-(M : ℤ) + (((j.1 + (M : ℤ)).toNat : ℕ) : ℤ)) = ω j.1
          rw [hidx]
        rwa [hres]
      · rintro ⟨w, hwE, hω⟩
        have hres : J.restrict ω = res w := by
          ext j
          have := hJM j.1 j.2
          have hidx : -(M : ℤ) + (((j.1 + (M : ℤ)).toNat : ℕ) : ℤ) = j.1 := by omega
          have hwj := hω ⟨(j.1 + (M : ℤ)).toNat, by omega⟩
          change ω j.1 = w ⟨(j.1 + (M : ℤ)).toNat, by omega⟩
          exact (congrArg ω hidx.symm).trans hwj
        rwa [hres]
    have hdisj : Pairwise (Disjoint on fun w : Fin (2 * M + 1) → ι ↦
        intBlock (-(M : ℤ)) (2 * M) w) := by
      intro w₁ w₂ hne
      refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
      ext k
      exact (h₁ k).symm.trans (h₂ k)
    have hmeas_cyl : MeasurableSet (cylinder (α := fun _ : ℤ ↦ ι) J E) := by
      rw [hcyl_eq]
      exact Finset.measurableSet_biUnion W fun w _ ↦ measurableSet_intBlock _ _ _
    rw [Measure.map_apply (bernoulliShift ι).measurable hmeas_cyl, hcyl_eq, Set.preimage_iUnion₂]
    have hshift_block : ∀ w : Fin (2 * M + 1) → ι,
        bernoulliShift ι ⁻¹' intBlock (-(M : ℤ)) (2 * M) w =
          intBlock (-(M : ℤ) + 1) (2 * M) w := fun w ↦ by
      ext ω
      simp only [Set.mem_preimage, intBlock, Set.mem_ofPred_eq, bernoulliShift_apply]
      refine forall_congr' fun k ↦ ?_
      have hidx : -(M : ℤ) + (k : ℤ) + 1 = -(M : ℤ) + 1 + (k : ℤ) := by ring
      rw [hidx]
    simp_rw [hshift_block]
    have hdisj' : Pairwise (Disjoint on fun w : Fin (2 * M + 1) → ι ↦
        intBlock (-(M : ℤ) + 1) (2 * M) w) := by
      intro w₁ w₂ hne
      refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
      ext k
      exact (h₁ k).symm.trans (h₂ k)
    rw [measure_biUnion_finset (fun w₁ _ w₂ _ hne ↦ hdisj' hne)
          (fun w _ ↦ measurableSet_intBlock _ _ _),
        measure_biUnion_finset (fun w₁ _ w₂ _ hne ↦ hdisj hne)
          (fun w _ ↦ measurableSet_intBlock _ _ _)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    change markovMeasure π P hP hπ {ω | ∀ k : Fin (2 * M + 1), ω (-(M : ℤ) + 1 + k) = w k} =
      markovMeasure π P hP hπ {ω | ∀ k : Fin (2 * M + 1), ω (-(M : ℤ) + k) = w k}
    rw [markovMeasure_block hP hπ, markovMeasure_block hP hπ]

/-- The time-zero coordinate partition `bernoulliCoord ι` on `(ℤ → ι, markovMeasure π P hP hπ)`
satisfies the Markov cylinder formula `IsMarkovPartition`. -/
theorem isMarkovPartition_bernoulliCoord_markovMeasure {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P) :
    IsMarkovPartition (markovMeasure π P hP hπ) (bernoulliShift ι) (bernoulliCoord ι) π P := by
  intro n w
  have hpre : dynJoin (bernoulliShift ι) (bernoulliCoord ι) (n + 1) ⁻¹' {w} =
      {ω : ℤ → ι | ∀ k : Fin (n + 1), ω (0 + k) = w k} := by
    ext ω
    simp [dynJoin, bernoulliCoord, bernoulliShift_iterate_apply, funext_iff]
  rw [hpre]
  exact markovMeasure_block hP hπ 0 n w

/-- **Exact Kolmogorov–Sinai Metric Entropy of a Finite-State Two-Sided Markov Shift.**
For any stochastic transition matrix `P` and stationary distribution `π` on a finite discrete
measurable space `ι`, the two-sided stationary Markov shift
`(ℤ → ι, markovMeasure π P hP hπ, bernoulliShift ι)` has Kolmogorov–Sinai metric entropy
`h(T) = -∑_{i, j} π_i P_{ij} log P_{ij}`. -/
theorem ksEntropy_twoSidedMarkovShift {π : ι → ℝ≥0∞} {P : ι → ι → ℝ≥0∞}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryDist π P) :
    ksEntropy (markovMeasure π P hP hπ) (bernoulliShift ι) =
      ENNReal.ofReal (markovEntropyRate π P) :=
  ksEntropy_markovShift (bernoulliShift ι)
    (measurePreserving_bernoulliShift_markovMeasure hP hπ)
    (IsMeasurablePartition.of_measurable (measurable_pi_apply 0))
    (isGenerator_bernoulliCoord ι)
    hP hπ
    (isMarkovPartition_bernoulliCoord_markovMeasure hP hπ)

end TwoSidedMarkovConstruction

end MarkovShifts

end SovietLean.Kolmogorov1958
