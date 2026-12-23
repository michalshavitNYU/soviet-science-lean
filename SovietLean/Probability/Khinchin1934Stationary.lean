module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Khinchin (1934), *Correlation theory of stationary stochastic processes*

Entry: `entries/probability/1934-khinchin-stationary-processes/`.

A. Ya. Khinchin, *Korrelationstheorie der stationären stochastischen Prozesse*,
*Mathematische Annalen* **109** (1934), 604–615 (Russian exposition: *Uspekhi Mat. Nauk* **5**
(1938), 42–51).

## The paper

Khinchin founded the $L^2$ (wide-sense) correlation theory of stationary stochastic processes by
isolating the autocorrelation function $R(\tau) = \mathbb{E}[\overline{X(t)} X(t + \tau)]$ (in
both discrete time $\tau \in \mathbb{Z}$ and continuous time $\tau \in \mathbb{R}$) and showing
that stationarity makes $R$ positive-definite. He established:

1. **Spectral representation (Wiener–Khinchin / Herglotz–Khinchin, Theorem 1):** A sequence
   $R : \mathbb{Z} \to \mathbb{C}$ is positive-definite if and only if it is the Fourier–Stieltjes
   transform $R(k) = \int_{\mathbb{T}} e^{2\pi i k \theta}\, d\nu(\theta)$ of a unique finite
   nonnegative Borel measure $\nu$ on the circle $\mathbb{T} = \mathbb{R}/\mathbb{Z}$. When $R$ is
   summable ($\ell^1$), $\nu$ has a continuous, nonnegative, $1$-periodic spectral density
   $S(\theta) = \sum_{k \in \mathbb{Z}} R(k) e^{-2\pi i k \theta}$ with exact inversion
   $R(k) = \int_0^1 S(\theta) e^{2\pi i k \theta}\, d\theta$.
2. **$L^2$ Mean Ergodic Theorem and Ergodicity Criterion (Theorem 2 / §3):** For every wide-sense
   stationary process $X : \mathbb{Z} \to H$ in a Hilbert space $H$, the Cesàro time averages
   $A_N = \frac{1}{N} \sum_{k=0}^{N-1} X_k$ converge in $H$ to a limit $\bar{X}$ satisfying
   $\|\bar{X}\|^2 = \nu(\{0\})$. Consequently, $A_N \to 0$ in $L^2$ if and only if $\nu(\{0\}) = 0$,
   equivalently $\frac{1}{N}\sum_{k=0}^{N-1} R(k) \to 0$, and in particular whenever $R(k) \to 0$.
3. **Continuous-time correlation theory (§1–§2):** Positive-definiteness and autocorrelation bounds
   for continuous-time wide-sense stationary processes $X : \mathbb{R} \to H$, together with the
   continuous-time $L^1$ Wiener–Khinchin theorem establishing continuity, nonnegativity, and
   Fourier inversion of the spectral density $S(\xi) = \int_{\mathbb{R}} e^{-2\pi i \tau \xi} R(\tau)\, d\tau$.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Finset Function
open scoped Topology ENNReal BigOperators ComplexInnerProductSpace

namespace SovietLean.Khinchin1934

/-! ### Section 1: Positive-definite sequences and wide-sense stationary processes (§1) -/

/-- A sequence `R : ℤ → ℂ` is positive-definite (Bochner–Herglotz condition) if every Hermitian
quadratic form `∑_{i,j ∈ s} conj (c i) * c j * R (j - i)` is real and nonnegative. -/
def IsPositiveDefinite (R : ℤ → ℂ) : Prop :=
  ∀ (s : Finset ℤ) (c : ℤ → ℂ),
    (∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * R (j - i)).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * R (j - i)).re

/-- Evaluation of a positive-definite sequence at `0` has zero imaginary part. -/
lemma IsPositiveDefinite.zero_im {R : ℤ → ℂ} (hR : IsPositiveDefinite R) :
    (R 0).im = 0 := by
  have h := (hR {0} (fun _ ↦ 1)).1
  simpa using h

/-- Evaluation of a positive-definite sequence at `0` has nonnegative real part. -/
lemma IsPositiveDefinite.zero_nonneg {R : ℤ → ℂ} (hR : IsPositiveDefinite R) :
    0 ≤ (R 0).re := by
  have h := (hR {0} (fun _ ↦ 1)).2
  simpa using h

/-- Evaluation of a positive-definite sequence at `0` equals its real part cast to `ℂ`. -/
lemma IsPositiveDefinite.zero_eq_re {R : ℤ → ℂ} (hR : IsPositiveDefinite R) :
    R 0 = ((R 0).re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using hR.zero_im

/-- Hermitian symmetry of any positive-definite sequence: `R (-k) = conj (R k)`. -/
theorem IsPositiveDefinite.hermitian {R : ℤ → ℂ} (hR : IsPositiveDefinite R) (k : ℤ) :
    R (-k) = starRingEnd ℂ (R k) := by
  by_cases hk : k = 0
  · subst hk
    apply Complex.ext <;> simp [hR.zero_im]
  · have hpair : ∀ a b : ℂ,
        (starRingEnd ℂ a * a * R 0 + starRingEnd ℂ a * b * R k +
         starRingEnd ℂ b * a * R (-k) + starRingEnd ℂ b * b * R 0).im = 0 := by
      intro a b
      let c : ℤ → ℂ := fun n ↦ if n = 0 then a else b
      have h := (hR {0, k} c).1
      have h0k : (0 : ℤ) ≠ k := Ne.symm hk
      rw [Finset.sum_pair h0k] at h
      simp only [Finset.sum_pair h0k, c, ↓reduceIte, h0k.symm, sub_self, sub_zero, zero_sub] at h
      convert h using 2
      ring
    have h1 := hpair 1 1
    have h0im : (R 0).im = 0 := hR.zero_im
    simp only [map_one, one_mul, mul_one, Complex.add_im, h0im, add_zero, zero_add] at h1
    have hI' : (R k).re - (R (-k)).re = 0 := by
      have htmp := hpair 1 Complex.I
      have hsimp : (R 0 + Complex.I * R k + -Complex.I * R (-k) + R 0).im = 0 := by
        simp only [map_one, Complex.conj_I, one_mul, mul_one, neg_mul, Complex.I_mul_I, neg_neg] at htmp
        convert htmp using 2
        ring
      simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re,
        Complex.I_re, Complex.I_im, h0im] at hsimp
      linarith
    apply Complex.ext
    · simp only [Complex.conj_re]
      linarith
    · simp only [Complex.conj_im]
      linarith

/-- Cauchy–Schwarz bound for any positive-definite sequence: `‖R k‖ ≤ (R 0).re`. -/
theorem IsPositiveDefinite.norm_le {R : ℤ → ℂ} (hR : IsPositiveDefinite R) (k : ℤ) :
    ‖R k‖ ≤ (R 0).re := by
  by_cases hnorm : ‖R k‖ = 0
  · rw [hnorm]; exact hR.zero_nonneg
  · have hpos : 0 < ‖R k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)
    by_cases hk : k = 0
    · subst hk
      rw [hR.zero_eq_re, Complex.norm_real, Real.norm_of_nonneg hR.zero_nonneg, Complex.ofReal_re]
    · have h0k : (0 : ℤ) ≠ k := Ne.symm hk
      let c : ℤ → ℂ := fun n ↦ if n = 0 then (‖R k‖ : ℂ) else -(starRingEnd ℂ (R k))
      have h := (hR {0, k} c).2
      rw [Finset.sum_pair h0k] at h
      simp only [Finset.sum_pair h0k, c, ↓reduceIte, h0k.symm, sub_self, sub_zero, zero_sub] at h
      have hsym := hR.hermitian k
      rw [hsym] at h
      have hmul : starRingEnd ℂ (R k) * R k = ((‖R k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hmul' : R k * starRingEnd ℂ (R k) = ((‖R k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hcalc :
          ((starRingEnd ℂ (‖R k‖ : ℂ) * (‖R k‖ : ℂ) * R 0 +
            starRingEnd ℂ (‖R k‖ : ℂ) * -starRingEnd ℂ (R k) * R k) +
           (starRingEnd ℂ (-starRingEnd ℂ (R k)) * (‖R k‖ : ℂ) * starRingEnd ℂ (R k) +
            starRingEnd ℂ (-starRingEnd ℂ (R k)) * -starRingEnd ℂ (R k) * R 0)).re
          = 2 * ‖R k‖ ^ 2 * ((R 0).re - ‖R k‖) := by
        simp only [Complex.conj_ofReal, map_neg, RingHomCompTriple.comp_apply,
          RingHom.id_apply, mul_neg, neg_mul, neg_neg]
        have h1 : (‖R k‖ : ℂ) * (‖R k‖ : ℂ) * R 0 = ((‖R k‖ ^ 2 : ℝ) : ℂ) * R 0 := by
          push_cast; ring
        have h2 : (‖R k‖ : ℂ) * (starRingEnd ℂ (R k) * R k) = ((‖R k‖ ^ 3 : ℝ) : ℂ) := by
          rw [hmul]; push_cast; ring
        have h3 : R k * (‖R k‖ : ℂ) * starRingEnd ℂ (R k) = ((‖R k‖ ^ 3 : ℝ) : ℂ) := by
          calc R k * (‖R k‖ : ℂ) * starRingEnd ℂ (R k)
              = (‖R k‖ : ℂ) * (R k * starRingEnd ℂ (R k)) := by ring
            _ = (‖R k‖ : ℂ) * ((‖R k‖ ^ 2 : ℝ) : ℂ) := by rw [hmul']
            _ = ((‖R k‖ ^ 3 : ℝ) : ℂ) := by push_cast; ring
        have h4 : R k * starRingEnd ℂ (R k) * R 0 = ((‖R k‖ ^ 2 : ℝ) : ℂ) * R 0 := by
          rw [hmul']
        have hsum :
            ((‖R k‖ : ℂ) * (‖R k‖ : ℂ) * R 0 + -((‖R k‖ : ℂ) * starRingEnd ℂ (R k) * R k)) +
            (-(R k * (‖R k‖ : ℂ) * starRingEnd ℂ (R k)) + R k * starRingEnd ℂ (R k) * R 0)
            = ((2 * ‖R k‖ ^ 2 : ℝ) : ℂ) * R 0 - ((2 * ‖R k‖ ^ 3 : ℝ) : ℂ) := by
          rw [show (‖R k‖ : ℂ) * starRingEnd ℂ (R k) * R k = (‖R k‖ : ℂ) * (starRingEnd ℂ (R k) * R k) by ring]
          rw [h1, h2, h3, h4]
          push_cast; ring
        rw [hsum]
        simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
        ring
      rw [hcalc] at h
      have hsq : 0 < 2 * ‖R k‖ ^ 2 := by positivity
      nlinarith

/-- A discrete-time wide-sense stationary process in a complex inner product space `H`:
the inner product `⟪X n, X (n + k)⟫_ℂ` depends only on the lag `k`. -/
structure WideSenseStationary (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The process values indexed by discrete time `ℤ`. -/
  process : ℤ → H
  /-- Wide-sense stationarity: `⟪X n, X (n + k)⟫_ℂ = ⟪X 0, X k⟫_ℂ`. -/
  stationary : ∀ n k : ℤ, inner ℂ (process n) (process (n + k)) = inner ℂ (process 0) (process k)

namespace WideSenseStationary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The autocorrelation function `R(k) = ⟪X 0, X k⟫_ℂ` of a wide-sense stationary process. -/
def autocorr (X : WideSenseStationary H) (k : ℤ) : ℂ :=
  inner ℂ (X.process 0) (X.process k)

/-- For any times `m, n ∈ ℤ`, `⟪X m, X n⟫_ℂ = R(n - m)`. -/
theorem inner_eq_autocorr (X : WideSenseStationary H) (m n : ℤ) :
    inner ℂ (X.process m) (X.process n) = X.autocorr (n - m) := by
  have h := X.stationary m (n - m)
  rw [add_sub_cancel] at h
  exact h

/-- Quadratic form identity: `∑_{i,j ∈ s} conj (c i) * c j * R(j - i) = ‖∑_{i ∈ s} c i • X i‖^2`. -/
theorem quadraticForm_eq_norm_sq (X : WideSenseStationary H) (s : Finset ℤ) (c : ℤ → ℂ) :
    ∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * X.autocorr (j - i)
      = ((‖∑ i ∈ s, c i • X.process i‖ ^ 2 : ℝ) : ℂ) := by
  have hinner :
      inner ℂ (∑ i ∈ s, c i • X.process i) (∑ j ∈ s, c j • X.process j)
        = ∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * X.autocorr (j - i) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, X.inner_eq_autocorr i j]
    ring
  rw [← hinner, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- The autocorrelation of any wide-sense stationary process is positive-definite. -/
theorem autocorr_isPositiveDefinite (X : WideSenseStationary H) :
    IsPositiveDefinite X.autocorr := by
  intro s c
  rw [X.quadraticForm_eq_norm_sq s c]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact sq_nonneg _⟩

/-- Hermitian symmetry of the autocorrelation: `R(-k) = conj (R k)`. -/
theorem autocorr_hermitian (X : WideSenseStationary H) (k : ℤ) :
    X.autocorr (-k) = starRingEnd ℂ (X.autocorr k) :=
  X.autocorr_isPositiveDefinite.hermitian k

/-- The variance/second moment `R(0)` is real (`(R 0).im = 0`). -/
theorem autocorr_zero_im (X : WideSenseStationary H) :
    (X.autocorr 0).im = 0 :=
  X.autocorr_isPositiveDefinite.zero_im

/-- The variance/second moment `R(0)` is nonnegative (`0 ≤ (R 0).re`). -/
theorem autocorr_zero_nonneg (X : WideSenseStationary H) :
    0 ≤ (X.autocorr 0).re :=
  X.autocorr_isPositiveDefinite.zero_nonneg

/-- `R(0).re = ‖X 0‖^2`. -/
theorem autocorr_zero_eq_norm_sq (X : WideSenseStationary H) :
    (X.autocorr 0).re = ‖X.process 0‖ ^ 2 := by
  rw [autocorr, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Cauchy–Schwarz bound for autocorrelation: `‖R k‖ ≤ (R 0).re`. -/
theorem norm_autocorr_le (X : WideSenseStationary H) (k : ℤ) :
    ‖X.autocorr k‖ ≤ (X.autocorr 0).re :=
  X.autocorr_isPositiveDefinite.norm_le k

/-- Even symmetry for real-valued autocorrelation functions: `R(-k) = R k`. -/
theorem autocorr_even_of_real (X : WideSenseStationary H)
    (hreal : ∀ k : ℤ, (X.autocorr k).im = 0) (k : ℤ) :
    X.autocorr (-k) = X.autocorr k := by
  rw [X.autocorr_hermitian k]
  apply Complex.ext
  · simp
  · simp [hreal k]

end WideSenseStationary

/-- A square-integrable wide-sense stationary stochastic process on a probability space `(Ω, μ)`,
realizing `WideSenseStationary (Lp ℂ 2 μ)`. -/
structure SquareIntegrableStationary {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] where
  /-- The random variables `X_n : Ω → ℂ`. -/
  process : ℤ → Ω → ℂ
  /-- Each `X_n` is square-integrable (`L²(μ)`). -/
  memLp : ∀ n : ℤ, MemLp (process n) 2 μ
  /-- Wide-sense stationarity of the second-moment correlation `E[conj(X_n) X_{n+k}]`. -/
  stationary : ∀ n k : ℤ,
    ∫ ω, starRingEnd ℂ (process n ω) * process (n + k) ω ∂μ =
      ∫ ω, starRingEnd ℂ (process 0 ω) * process k ω ∂μ

/-- Canonical embedding of a square-integrable stationary process into `WideSenseStationary (Lp ℂ 2 μ)`. -/
noncomputable def SquareIntegrableStationary.toWideSenseStationary {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : SquareIntegrableStationary μ) :
    WideSenseStationary (Lp ℂ 2 μ) where
  process n := (X.memLp n).toLp (X.process n)
  stationary n k := by
    rw [L2.inner_def, L2.inner_def]
    have h1 :
        (fun ω ↦ inner ℂ ((X.memLp n).toLp (X.process n) ω)
            ((X.memLp (n + k)).toLp (X.process (n + k)) ω))
        =ᵐ[μ] (fun ω ↦ starRingEnd ℂ (X.process n ω) * X.process (n + k) ω) := by
      filter_upwards [(X.memLp n).coeFn_toLp, (X.memLp (n + k)).coeFn_toLp] with ω hω1 hω2
      rw [hω1, hω2, RCLike.inner_apply]
      ring
    have h2 :
        (fun ω ↦ inner ℂ ((X.memLp 0).toLp (X.process 0) ω)
            ((X.memLp k).toLp (X.process k) ω))
        =ᵐ[μ] (fun ω ↦ starRingEnd ℂ (X.process 0 ω) * X.process k ω) := by
      filter_upwards [(X.memLp 0).coeFn_toLp, (X.memLp k).coeFn_toLp] with ω hω1 hω2
      rw [hω1, hω2, RCLike.inner_apply]
      ring
    rw [integral_congr_ae h1, integral_congr_ae h2]
    exact X.stationary n k

/-- The Hilbert-space autocorrelation of `X.toWideSenseStationary` equals `E[conj(X_0) X_k]`. -/
theorem SquareIntegrableStationary.autocorr_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : SquareIntegrableStationary μ) (k : ℤ) :
    X.toWideSenseStationary.autocorr k =
      ∫ ω, starRingEnd ℂ (X.process 0 ω) * X.process k ω ∂μ := by
  rw [WideSenseStationary.autocorr, SquareIntegrableStationary.toWideSenseStationary, L2.inner_def]
  have h :
      (fun ω ↦ inner ℂ ((X.memLp 0).toLp (X.process 0) ω)
          ((X.memLp k).toLp (X.process k) ω))
      =ᵐ[μ] (fun ω ↦ starRingEnd ℂ (X.process 0 ω) * X.process k ω) := by
    filter_upwards [(X.memLp 0).coeFn_toLp, (X.memLp k).coeFn_toLp] with ω hω1 hω2
    rw [hω1, hω2, RCLike.inner_apply]
    ring
  exact integral_congr_ae h

/-! ### Section 2: Fejér polynomials and the discrete `ℓ¹` Wiener–Khinchin theorem -/

/-- Orthogonality of Fourier characters on `AddCircle (1 : ℝ)` with respect to Haar measure. -/
lemma integral_fourier_haarAddCircle (m : ℤ) :
    ∫ x : AddCircle (1 : ℝ), fourier m x ∂AddCircle.haarAddCircle =
      if m = 0 then (1 : ℂ) else 0 := by
  have h := congr_fun (fourierCoeff_fourier (T := (1 : ℝ)) 0) (-m)
  rw [fourierCoeff] at h
  simp only [fourier_zero, smul_eq_mul, mul_one, neg_neg] at h
  rw [h, Pi.single_apply]
  simp only [neg_eq_zero]

/-- Product integral of two Fourier characters on `AddCircle (1 : ℝ)`. -/
lemma integral_fourier_mul_fourier (m n : ℤ) :
    ∫ x : AddCircle (1 : ℝ), fourier m x * fourier n x ∂AddCircle.haarAddCircle =
      if m + n = 0 then (1 : ℂ) else 0 := by
  have h : (fun x : AddCircle (1 : ℝ) ↦ fourier m x * fourier n x) =
      fun x ↦ fourier (m + n) x := by
    ext x; exact (fourier_add (T := (1 : ℝ))).symm
  rw [h, integral_fourier_haarAddCircle]

/-- Counting lemma for the Fejér tent weight: for `k ∈ (-N, N)`, there are exactly `N - |k|`
pairs `(i, j) ∈ {0, …, N-1}²` with `(j : ℤ) - i = k`. -/
lemma card_filter_sub_eq (N : ℕ) (k : ℤ) (hk : k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ)) :
    (((Finset.range N) ×ˢ (Finset.range N)).filter (fun p : ℕ × ℕ ↦ (p.2 : ℤ) - p.1 = k)).card
      = N - k.natAbs := by
  rw [Finset.mem_Ioo] at hk
  rcases hk with ⟨hk_lo, hk_hi⟩
  by_cases hkn : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hkn
    have hmN : m < N := by omega
    have hnat : (m : ℤ).natAbs = m := Int.natAbs_natCast m
    rw [hnat, ← Finset.card_range (N - m)]
    refine Finset.card_bij (fun (p : ℕ × ℕ) _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ h1
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      ext
      · exact h1
      · omega
    · intro i hi
      rw [Finset.mem_range] at hi
      refine ⟨(i, i + m), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
  · push Not at hkn
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨k.natAbs, by omega⟩
    subst hm
    have hmN : m < N := by omega
    have hnat : (-(m : ℤ)).natAbs = m := by simp
    rw [hnat, ← Finset.card_range (N - m)]
    refine Finset.card_bij (fun (p : ℕ × ℕ) _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      ext
      · omega
      · exact h2
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨(j + m, j), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega

/-- Double-sum to tent-sum reindexing:
`∑_{i,j < N} f(j - i) = ∑_{k ∈ (-N, N)} (N - |k|) * f(k)`. -/
lemma double_sum_sub_eq_tent_sum (N : ℕ) (f : ℤ → ℂ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f ((j : ℤ) - i) =
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), ((N - k.natAbs : ℕ) : ℂ) * f k := by
  rw [← Finset.sum_product']
  have hmaps : ∀ p ∈ (Finset.range N) ×ˢ (Finset.range N),
      ((p.2 : ℤ) - p.1) ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ioo] at hp ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hconst : ∑ p ∈ ((Finset.range N) ×ˢ (Finset.range N)).filter (fun p : ℕ × ℕ ↦ (p.2 : ℤ) - p.1 = k),
      f ((p.2 : ℤ) - p.1) =
      ∑ _p ∈ ((Finset.range N) ×ˢ (Finset.range N)).filter (fun p : ℕ × ℕ ↦ (p.2 : ℤ) - p.1 = k),
      f k := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, card_filter_sub_eq N k hk]

/-- The `N`-th Fejér–Cesàro trigonometric polynomial associated to `R : ℤ → ℂ` on `AddCircle (1 : ℝ)`. -/
noncomputable def fejerPoly (R : ℤ → ℂ) (N : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    R ((j : ℤ) - i) * fourier (-((j : ℤ) - i)) x

/-- The Fejér polynomial is continuous on `AddCircle (1 : ℝ)`. -/
lemma continuous_fejerPoly (R : ℤ → ℂ) (N : ℕ) : Continuous (fejerPoly R N) := by
  unfold fejerPoly
  refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_)
  exact continuous_const.mul (fourier (-((j : ℤ) - i))).continuous

/-- The Fejér polynomial of a positive-definite sequence is real-valued and nonnegative. -/
lemma fejerPoly_real_nonneg {R : ℤ → ℂ} (hR : IsPositiveDefinite R) (N : ℕ)
    (x : AddCircle (1 : ℝ)) :
    (fejerPoly R N x).im = 0 ∧ 0 ≤ (fejerPoly R N x).re := by
  unfold fejerPoly
  let s : Finset ℤ := (Finset.range N).image (fun n : ℕ ↦ (n : ℤ))
  let c : ℤ → ℂ := fun n ↦ fourier (-n) x
  have hsum :
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, R ((j : ℤ) - i) * fourier (-((j : ℤ) - i)) x
        = ∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * R (j - i) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfour : starRingEnd ℂ (c i) * c j = fourier (-((j : ℤ) - i)) x := by
      simp only [c, ← fourier_neg, neg_neg, ← fourier_add]
      have hidx : (i : ℤ) + -(j : ℤ) = -((j : ℤ) - i) := by ring
      rw [hidx]
    rw [hfour, mul_comm]
  rw [hsum]
  obtain ⟨him, hre⟩ := hR s c
  have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  constructor
  · rw [Complex.im_ofReal_mul, him, mul_zero]
  · rw [Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) hre

/-- Tent-weighted Fourier expansion of the Fejér polynomial (`0 < N`). -/
lemma fejerPoly_eq_sum_tent (R : ℤ → ℂ) {N : ℕ} (hN : 0 < N) (x : AddCircle (1 : ℝ)) :
    fejerPoly R N x =
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (((1 - (k.natAbs : ℝ) / N : ℝ) : ℂ) * R k * fourier (-k) x) := by
  unfold fejerPoly
  rw [double_sum_sub_eq_tent_sum N (fun k ↦ R k * fourier (-k) x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ioo] at hk
  have hle : k.natAbs ≤ N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcoef : ((N : ℂ)⁻¹) * ((N - k.natAbs : ℕ) : ℂ) = ((1 - (k.natAbs : ℝ) / N : ℝ) : ℂ) := by
    have hreal : (N : ℝ)⁻¹ * ((N - k.natAbs : ℕ) : ℝ) = 1 - (k.natAbs : ℝ) / N := by
      rw [Nat.cast_sub hle]
      field_simp [hN0]
    rw [← hreal]
    push_cast
    rfl
  calc ((N : ℂ)⁻¹) * (((N - k.natAbs : ℕ) : ℂ) * (R k * fourier (-k) x))
      = (((N : ℂ)⁻¹) * ((N - k.natAbs : ℕ) : ℂ)) * R k * fourier (-k) x := by ring
    _ = ((1 - (k.natAbs : ℝ) / N : ℝ) : ℂ) * R k * fourier (-k) x := by rw [hcoef]

/-- Exact Fourier coefficients of the Fejér polynomial with respect to Haar measure on `AddCircle 1`. -/
lemma integral_fourier_mul_fejerPoly (R : ℤ → ℂ) {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ∫ x : AddCircle (1 : ℝ), fourier k x * fejerPoly R N x ∂AddCircle.haarAddCircle =
      if k.natAbs < N then ((1 - (k.natAbs : ℝ) / N : ℝ) : ℂ) * R k else 0 := by
  have hfun : (fun x : AddCircle (1 : ℝ) ↦ fourier k x * fejerPoly R N x) =
      fun x ↦ ∑ m ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (((1 - (m.natAbs : ℝ) / N : ℝ) : ℂ) * R m) * (fourier k x * fourier (-m) x) := by
    ext x
    rw [fejerPoly_eq_sum_tent R hN x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hfun, integral_finsetSum]
  · have hterm : ∀ m ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ∫ x : AddCircle (1 : ℝ),
          (((1 - (m.natAbs : ℝ) / N : ℝ) : ℂ) * R m) * (fourier k x * fourier (-m) x)
            ∂AddCircle.haarAddCircle =
        if m = k then ((1 - (m.natAbs : ℝ) / N : ℝ) : ℂ) * R m else 0 := by
      intro m _
      rw [integral_const_mul, integral_fourier_mul_fourier]
      have hiff : k + -m = 0 ↔ m = k := by omega
      simp [hiff]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) ↔ k.natAbs < N := by
      rw [Finset.mem_Ioo]; omega
    simp [hmem]
  · intro m _
    exact (continuous_const.mul ((fourier k).continuous.mul (fourier (-m)).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The spectral density `S(x) = ∑' k : ℤ, R k * fourier (-k) x` on `AddCircle (1 : ℝ)` for an
`ℓ¹`-summable sequence `R : ℤ → ℂ`. -/
noncomputable def spectralDensity (R : ℤ → ℂ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑' k : ℤ, R k * fourier (-k) x

/-- The `1`-periodic spectral density on `ℝ`: `S(θ) = ∑' k : ℤ, R k * exp (-2π i k θ)`. -/
noncomputable def spectralDensityReal (R : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑' k : ℤ, R k * Complex.exp (-(2 * Real.pi * Complex.I * k * θ))

/-- Agreement between `spectralDensityReal` on `ℝ` and `spectralDensity` on `AddCircle (1 : ℝ)`. -/
lemma spectralDensityReal_eq_spectralDensity (R : ℤ → ℂ) (θ : ℝ) :
    spectralDensityReal R θ = spectralDensity R (θ : AddCircle (1 : ℝ)) := by
  unfold spectralDensityReal spectralDensity
  refine tsum_congr fun k ↦ ?_
  congr 1
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- `spectralDensityReal R` is `1`-periodic. -/
theorem spectralDensityReal_periodic (R : ℤ → ℂ) (θ : ℝ) :
    spectralDensityReal R (θ + 1) = spectralDensityReal R θ := by
  rw [spectralDensityReal_eq_spectralDensity, spectralDensityReal_eq_spectralDensity]
  congr 1
  exact QuotientAddGroup.eq.mpr (by
    rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨-1, by simp⟩)

/-- Summability of the defining Fourier series of `spectralDensity` at every point `x`. -/
lemma summable_spectralDensity_term {R : ℤ → ℂ} (hR : Summable R) (x : AddCircle (1 : ℝ)) :
    Summable (fun k : ℤ ↦ R k * fourier (-k) x) := by
  refine Summable.of_norm_bounded (g := fun k ↦ ‖R k‖) hR.norm fun k ↦ ?_
  rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]

/-- The spectral density of an `ℓ¹`-summable sequence is continuous on `AddCircle (1 : ℝ)`. -/
theorem continuous_spectralDensity {R : ℤ → ℂ} (hR : Summable R) :
    Continuous (spectralDensity R) := by
  refine continuous_tsum (fun k ↦ continuous_const.mul (fourier (-k)).continuous) hR.norm ?_
  intro k x
  rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]

/-- Pointwise convergence of the Fejér polynomials `fejerPoly R N x` to `spectralDensity R x`
for every `ℓ¹`-summable sequence `R`. -/
theorem tendsto_fejerPoly_spectralDensity {R : ℤ → ℂ} (hR : Summable R)
    (x : AddCircle (1 : ℝ)) :
    Tendsto (fun N ↦ fejerPoly R N x) atTop (nhds (spectralDensity R x)) := by
  let g : ℕ → ℤ → ℂ := fun N k ↦
    if k.natAbs < N then ((1 - (k.natAbs : ℝ) / N : ℝ) : ℂ) * R k * fourier (-k) x else 0
  have heq : ∀ᶠ N in atTop, fejerPoly R N x = ∑' k : ℤ, g N k := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [fejerPoly_eq_sum_tent R (by omega) x]
    symm
    rw [tsum_eq_sum (s := Finset.Ioo (-(N : ℤ)) (N : ℤ))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ioo] at hk
      have hlt : k.natAbs < N := by omega
      simp [g, hlt]
    · intro k hk
      rw [Finset.mem_Ioo] at hk
      have hnot : ¬ k.natAbs < N := by omega
      simp [g, hnot]
  rw [tendsto_congr' heq]
  refine tendsto_tsum_of_dominated_convergence hR.norm (fun k ↦ ?_) ?_
  · have hlim : Tendsto (fun N : ℕ ↦ ((1 - (k.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun N : ℕ ↦ (k.natAbs : ℝ) / (N : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun N : ℕ ↦ 1 - (k.natAbs : ℝ) / (N : ℝ)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub h1
      rw [sub_zero] at h2
      simpa only [Function.comp_def, Complex.ofReal_one] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp h2
    have hmul : Tendsto (fun N : ℕ ↦ ((1 - (k.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ) * R k * fourier (-k) x)
        atTop (nhds (1 * R k * fourier (-k) x)) :=
      (hlim.mul_const (R k)).mul_const (fourier (-k) x)
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop k.natAbs] with N hN
    simp [g, hN]
  · filter_upwards [eventually_ge_atTop 1] with N hN k
    by_cases hk : k.natAbs < N
    · simp only [g, hk, ↓reduceIte, norm_mul, fourier_apply, Circle.norm_coe, mul_one,
        Complex.norm_real]
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hdiv_le : (k.natAbs : ℝ) / N ≤ 1 := by
        rw [div_le_one hNpos]; exact_mod_cast hk.le
      have hdiv_nn : 0 ≤ (k.natAbs : ℝ) / N := by positivity
      have hnn : 0 ≤ 1 - (k.natAbs : ℝ) / N := sub_nonneg.mpr hdiv_le
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    · simp [g, hk]

/-- For an `ℓ¹`-summable positive-definite sequence, the spectral density is real and nonnegative. -/
theorem spectralDensity_real_nonneg {R : ℤ → ℂ} (hR : IsPositiveDefinite R)
    (hsum : Summable R) (x : AddCircle (1 : ℝ)) :
    (spectralDensity R x).im = 0 ∧ 0 ≤ (spectralDensity R x).re := by
  have hlim := tendsto_fejerPoly_spectralDensity hsum x
  constructor
  · have him : Tendsto (fun N ↦ (fejerPoly R N x).im) atTop (nhds (spectralDensity R x).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hlim
    have hconst : (fun N ↦ (fejerPoly R N x).im) = fun _ ↦ (0 : ℝ) := by
      ext N; exact (fejerPoly_real_nonneg hR N x).1
    rw [hconst] at him
    exact tendsto_nhds_unique him tendsto_const_nhds
  · have hre : Tendsto (fun N ↦ (fejerPoly R N x).re) atTop (nhds (spectralDensity R x).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hlim
    exact ge_of_tendsto' hre (fun N ↦ (fejerPoly_real_nonneg hR N x).2)

/-- Discrete `ℓ¹` Wiener–Khinchin spectral inversion formula on `AddCircle (1 : ℝ)`:
`R k = ∫ x, fourier k x * S x ∂haarAddCircle`. -/
theorem wiener_khinchin_l1_circle {R : ℤ → ℂ} (hsum : Summable R) (k : ℤ) :
    R k = ∫ x : AddCircle (1 : ℝ), fourier k x * spectralDensity R x ∂AddCircle.haarAddCircle := by
  have hfun : (fun x : AddCircle (1 : ℝ) ↦ fourier k x * spectralDensity R x) =
      fun x ↦ ∑' m : ℤ, (R m * (fourier k x * fourier (-m) x)) := by
    ext x
    rw [spectralDensity, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    ring
  rw [hfun]
  have hint : ∀ m : ℤ, Integrable (fun x : AddCircle (1 : ℝ) ↦ R m * (fourier k x * fourier (-m) x))
      AddCircle.haarAddCircle := fun m ↦
    (continuous_const.mul ((fourier k).continuous.mul (fourier (-m)).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound : Summable (fun m : ℤ ↦ ∫ x : AddCircle (1 : ℝ),
      ‖R m * (fourier k x * fourier (-m) x)‖ ∂AddCircle.haarAddCircle) := by
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_ hsum.norm
    intro m
    have hnorm : (fun x : AddCircle (1 : ℝ) ↦ ‖R m * (fourier k x * fourier (-m) x)‖) =
        fun _ ↦ ‖R m‖ := by
      ext x
      rw [norm_mul, norm_mul, fourier_apply, fourier_apply, Circle.norm_coe, Circle.norm_coe,
        mul_one, mul_one]
    rw [hnorm, integral_const]
    simp
  rw [← integral_tsum_of_summable_integral_norm hint hbound]
  have heval : ∀ m : ℤ,
      ∫ x : AddCircle (1 : ℝ), R m * (fourier k x * fourier (-m) x) ∂AddCircle.haarAddCircle =
        if m = k then R k else 0 := by
    intro m
    rw [integral_const_mul, integral_fourier_mul_fourier]
    by_cases hmk : m = k
    · subst hmk; simp
    · have hne : k + -m ≠ 0 := by omega
      simp [hmk, hne]
  simp_rw [heval]
  rw [tsum_ite_eq]

/-- Discrete `ℓ¹` Wiener–Khinchin spectral inversion formula on `[0, 1]`:
`R k = ∫ θ in 0..1, S(θ) * exp (2π i k θ) dθ`. -/
theorem wiener_khinchin_l1_interval {R : ℤ → ℂ} (hsum : Summable R) (k : ℤ) :
    R k = ∫ θ in (0 : ℝ)..1,
      spectralDensityReal R θ * Complex.exp (2 * Real.pi * Complex.I * k * θ) := by
  rw [wiener_khinchin_l1_circle hsum k]
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  have hper := AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) (0 : ℝ)
    (fun x : AddCircle (1 : ℝ) ↦ fourier k x * spectralDensity R x)
  rw [zero_add] at hper
  rw [← hper]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [spectralDensityReal_eq_spectralDensity, fourier_coe_apply]
  have h1 : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ) / ((1 : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ) := by simp
  rw [h1, mul_comm]

/-! ### Section 3: Full Herglotz–Khinchin spectral representation theorem (Theorem 1) -/

/-- Converse of Herglotz–Khinchin: the Fourier–Stieltjes coefficients of any finite Borel measure
on `AddCircle (1 : ℝ)` form a positive-definite sequence. -/
theorem isPositiveDefinite_of_spectralMeasure (ν : Measure (AddCircle (1 : ℝ)))
    [IsFiniteMeasure ν] :
    IsPositiveDefinite (fun k : ℤ ↦ ∫ x : AddCircle (1 : ℝ), fourier k x ∂ν) := by
  intro s c
  have hint : ∀ k : ℤ, Integrable (fun x : AddCircle (1 : ℝ) ↦ fourier k x) ν := fun k ↦
    (fourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hquad :
      ∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * ∫ x : AddCircle (1 : ℝ), fourier (j - i) x ∂ν
        = ∫ x : AddCircle (1 : ℝ), ((‖∑ j ∈ s, c j * fourier j x‖ ^ 2 : ℝ) : ℂ) ∂ν := by
    have hinner :
        ∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * ∫ x : AddCircle (1 : ℝ), fourier (j - i) x ∂ν
          = ∫ x : AddCircle (1 : ℝ),
              (∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * fourier (j - i) x) ∂ν := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul]
        · intro j _
          exact (hint (j - i)).const_mul _
      · intro i _
        exact integrable_finsetSum _ fun j _ ↦ (hint (j - i)).const_mul _
    rw [hinner]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hfac :
        ∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * fourier (j - i) x
          = starRingEnd ℂ (∑ i ∈ s, c i * fourier i x) * (∑ j ∈ s, c j * fourier j x) := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, ← fourier_neg, sub_eq_add_neg, fourier_add]
      ring
    rw [hfac, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hquad]
  have hofReal :
      ∫ x : AddCircle (1 : ℝ), ((‖∑ j ∈ s, c j * fourier j x‖ ^ 2 : ℝ) : ℂ) ∂ν =
        ((∫ x : AddCircle (1 : ℝ), ‖∑ j ∈ s, c j * fourier j x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    have hcont_sq : Continuous (fun x : AddCircle (1 : ℝ) ↦ ‖∑ j ∈ s, c j * fourier j x‖ ^ 2) :=
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (fourier (T := (1 : ℝ)) j).continuous).norm.pow 2
    simpa using Complex.ofRealCLM.integral_comp_comm
      (hcont_sq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hofReal]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact integral_nonneg fun _ ↦ sq_nonneg _⟩

/-- Uniqueness of the spectral measure on `AddCircle (1 : ℝ)`: two finite Borel measures with the
same Fourier coefficients are equal. -/
theorem spectralMeasure_unique {ν₁ ν₂ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : ∀ k : ℤ, ∫ x : AddCircle (1 : ℝ), fourier k x ∂ν₁ =
        ∫ x : AddCircle (1 : ℝ), fourier k x ∂ν₂) :
    ν₁ = ν₂ := by
  -- Step 1: Agreement on the ℂ-linear span of Fourier characters
  let S : Set C(AddCircle (1 : ℝ), ℂ) :=
    {f | ∫ x, f x ∂ν₁ = ∫ x, f x ∂ν₂}
  have hint₁ : ∀ f : C(AddCircle (1 : ℝ), ℂ), Integrable f ν₁ := fun f ↦
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint₂ : ∀ f : C(AddCircle (1 : ℝ), ℂ), Integrable f ν₂ := fun f ↦
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hspan : (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) : Set C(AddCircle (1 : ℝ), ℂ)) ⊆ S := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨k, rfl⟩; exact h k
    · simp [S]
    · intro g₁ g₂ _ _ hg₁ hg₂
      change ∫ x, (g₁ x + g₂ x) ∂ν₁ = ∫ x, (g₁ x + g₂ x) ∂ν₂
      rw [integral_add (hint₁ g₁) (hint₁ g₂), integral_add (hint₂ g₁) (hint₂ g₂), hg₁, hg₂]
    · intro a g _ hg
      change ∫ x, (a * g x) ∂ν₁ = ∫ x, (a * g x) ∂ν₂
      rw [integral_const_mul, integral_const_mul, hg]
  -- Step 2: Continuity of `f ↦ ∫ f ∂ν` on `C(AddCircle 1, ℂ)` implies `S` is closed
  have hcont : ∀ (ν : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure ν],
      Continuous (fun f : C(AddCircle (1 : ℝ), ℂ) ↦ ∫ x, f x ∂ν) := by
    intro ν _
    rw [Metric.continuous_iff]
    intro f ε hε
    let M : ℝ := ν.real Set.univ
    have hMnn : 0 ≤ M := ENNReal.toReal_nonneg
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun g hgf ↦ ?_⟩
    rw [dist_eq_norm] at hgf ⊢
    have hdiff : ∫ x, g x ∂ν - ∫ x, f x ∂ν = ∫ x, (g x - f x) ∂ν := by
      rw [← integral_sub (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    rw [hdiff]
    have hle : ‖∫ x, (g x - f x) ∂ν‖ ≤ ‖g - f‖ * M := by
      calc ‖∫ x, (g x - f x) ∂ν‖
          ≤ ∫ x, ‖g x - f x‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, ‖g - f‖ ∂ν := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun x ↦ ?_)
            exact ContinuousMap.norm_coe_le_norm (g - f) x
        _ = ‖g - f‖ * M := by rw [integral_const, smul_eq_mul, mul_comm]
    have hM1 : 0 < M + 1 := by linarith
    calc ‖∫ x, (g x - f x) ∂ν‖
        ≤ ‖g - f‖ * M := hle
      _ ≤ ‖g - f‖ * (M + 1) := by nlinarith [norm_nonneg (g - f)]
      _ < (ε / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hgf hM1
      _ = ε := div_mul_cancel₀ ε hM1.ne'
  have hclosed : IsClosed S := isClosed_eq (hcont ν₁) (hcont ν₂)
  -- Step 3: Density of trigonometric polynomials (`span_fourier_closure_eq_top`)
  have hallC : ∀ f : C(AddCircle (1 : ℝ), ℂ), ∫ x, f x ∂ν₁ = ∫ x, f x ∂ν₂ := by
    intro f
    have hmem : f ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
      rw [span_fourier_closure_eq_top]; trivial
    exact (hclosed.closure_subset_iff.mpr hspan) hmem
  -- Step 4: Restrict to real bounded continuous functions and apply `FiniteMeasure.ext_of_forall_integral_eq`
  have hfin : (⟨ν₁, inferInstance⟩ : FiniteMeasure (AddCircle (1 : ℝ))) =
      ⟨ν₂, inferInstance⟩ := by
    refine FiniteMeasure.ext_of_forall_integral_eq fun g ↦ ?_
    let f : C(AddCircle (1 : ℝ), ℂ) := ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
    have hfg := hallC f
    change ∫ x, (g x : ℂ) ∂ν₁ = ∫ x, (g x : ℂ) ∂ν₂ at hfg
    have hg1 : Integrable (fun x ↦ g x) ν₁ :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg2 : Integrable (fun x ↦ g x) ν₂ :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : ∫ x, (g x : ℂ) ∂ν₁ = ((∫ x, g x ∂ν₁ : ℝ) : ℂ) := by
      simpa using Complex.ofRealCLM.integral_comp_comm hg1
    have h2 : ∫ x, (g x : ℂ) ∂ν₂ = ((∫ x, g x ∂ν₂ : ℝ) : ℂ) := by
      simpa using Complex.ofRealCLM.integral_comp_comm hg2
    rw [h1, h2] at hfg
    exact Complex.ofReal_injective hfg
  exact congrArg Subtype.val hfin

/-- **Herglotz–Khinchin Spectral Representation Theorem (Existence):**
Every positive-definite sequence `R : ℤ → ℂ` is the Fourier–Stieltjes transform of a finite
nonnegative Borel measure `ν` on `AddCircle (1 : ℝ)`. -/
theorem herglotz_khinchin_exists {R : ℤ → ℂ} (hR : IsPositiveDefinite R) :
    ∃ ν : Measure (AddCircle (1 : ℝ)), IsFiniteMeasure ν ∧
      ∀ k : ℤ, R k = ∫ x : AddCircle (1 : ℝ), fourier k x ∂ν := by
  by_cases h0 : (R 0).re = 0
  · refine ⟨0, inferInstance, fun k ↦ ?_⟩
    simp only [integral_zero_measure]
    have hle := hR.norm_le k
    rw [h0] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · have hc0 : 0 < (R 0).re := lt_of_le_of_ne hR.zero_nonneg (Ne.symm h0)
    set c₀ : ℝ := (R 0).re
    -- Normalized nonnegative Fejér densities on AddCircle 1
    let p : ℕ → AddCircle (1 : ℝ) → ℝ := fun n x ↦ (fejerPoly R (n + 1) x).re / c₀
    have hp_cont : ∀ n, Continuous (p n) := fun n ↦
      (Complex.continuous_re.comp (continuous_fejerPoly R (n + 1))).div_const c₀
    have hp_nonneg : ∀ n x, 0 ≤ p n x := fun n x ↦
      div_nonneg (fejerPoly_real_nonneg hR (n + 1) x).2 hc0.le
    have hp_coe : ∀ n x, ((p n x : ℝ) : ℂ) = fejerPoly R (n + 1) x / (c₀ : ℂ) := by
      intro n x
      have him := (fejerPoly_real_nonneg hR (n + 1) x).1
      apply Complex.ext
      · simp [p, Complex.div_ofReal_re]
      · simp [Complex.div_ofReal_im, him]
    have hp_int_one : ∀ n, ∫ x : AddCircle (1 : ℝ), p n x ∂AddCircle.haarAddCircle = 1 := by
      intro n
      have h := integral_fourier_mul_fejerPoly R (Nat.succ_pos n) 0
      simp only [fourier_zero, one_mul, Int.natAbs_zero, Nat.succ_pos, ↓reduceIte, Nat.cast_zero,
        zero_div, sub_zero, Complex.ofReal_one, one_mul] at h
      have hre : ∫ x : AddCircle (1 : ℝ), (fejerPoly R (n + 1) x).re ∂AddCircle.haarAddCircle = c₀ := by
        have hint : Integrable (fejerPoly R (n + 1)) AddCircle.haarAddCircle :=
          (continuous_fejerPoly R (n + 1)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hcomm : ∫ x : AddCircle (1 : ℝ), (fejerPoly R (n + 1) x).re ∂AddCircle.haarAddCircle =
            (∫ x : AddCircle (1 : ℝ), fejerPoly R (n + 1) x ∂AddCircle.haarAddCircle).re :=
          Complex.reCLM.integral_comp_comm hint
        rw [hcomm]
        exact congrArg Complex.re h
      change ∫ x, (fejerPoly R (n + 1) x).re / c₀ ∂AddCircle.haarAddCircle = 1
      rw [integral_div, hre, div_self hc0.ne']
    -- Define the sequence of approximating probability measures μ_n
    let μ : ℕ → Measure (AddCircle (1 : ℝ)) := fun n ↦
      AddCircle.haarAddCircle.withDensity (fun x ↦ ENNReal.ofReal (p n x))
    have hprob : ∀ n, IsProbabilityMeasure (μ n) := by
      intro n
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hint : Integrable (p n) AddCircle.haarAddCircle :=
        (hp_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (hp_nonneg n)),
        hp_int_one n, ENNReal.ofReal_one]
    let P : ℕ → ProbabilityMeasure (AddCircle (1 : ℝ)) := fun n ↦ ⟨μ n, hprob n⟩
    -- Extract a weak cluster point P_lim via Prokhorov compactness of ProbabilityMeasure (AddCircle 1)
    have hcomp : IsCompact (Set.univ : Set (ProbabilityMeasure (AddCircle (1 : ℝ)))) :=
      isCompact_univ
    obtain ⟨P_lim, _, hclust⟩ := hcomp.exists_mapClusterPt (f := atTop) (u := P) (by simp)
    -- Convert cluster point into a non-trivial filter F ≤ atTop along which P → P_lim
    let F : Filter ℕ := atTop ⊓ Filter.comap P (nhds P_lim)
    have hF_neBot : F.NeBot := by
      rw [Filter.inf_neBot_iff]
      intro s hs t ht
      obtain ⟨u, hu, hut⟩ := Filter.mem_comap.mp ht
      have hne : (u ∩ P '' s).Nonempty :=
        hclust.neBot.nonempty_of_mem (Filter.inter_mem_inf hu (Filter.image_mem_map hs))
      obtain ⟨_, hyu, n, hns, rfl⟩ := hne
      exact ⟨n, hns, hut hyu⟩
    have hF_le : F ≤ atTop := inf_le_left
    have hPF : Tendsto P F (nhds P_lim) :=
      Filter.tendsto_comap.mono_left inf_le_right
    -- Compute the Fourier integrals of P_n and pass to the limit along F
    have hint_Plim : ∀ k : ℤ,
        ∫ x : AddCircle (1 : ℝ), fourier k x ∂(P_lim : Measure (AddCircle (1 : ℝ))) =
          R k / (c₀ : ℂ) := by
      intro k
      let fk : BoundedContinuousFunction (AddCircle (1 : ℝ)) ℂ :=
        BoundedContinuousFunction.mkOfCompact (fourier k)
      have hlim1 : Tendsto (fun n ↦ ∫ x, fk x ∂(P n : Measure (AddCircle (1 : ℝ)))) F
          (nhds (∫ x, fk x ∂(P_lim : Measure (AddCircle (1 : ℝ))))) :=
        (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hPF fk
      have hPn_eval : ∀ n, ∫ x, fk x ∂(P n : Measure (AddCircle (1 : ℝ))) =
          (if k.natAbs < n + 1 then ((1 - (k.natAbs : ℝ) / (n + 1 : ℕ) : ℝ) : ℂ) * R k else 0) /
            (c₀ : ℂ) := by
        intro n
        change ∫ x, fourier k x ∂(AddCircle.haarAddCircle.withDensity (fun x ↦ ENNReal.ofReal (p n x))) = _
        rw [integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal (p n x))
          (ENNReal.continuous_ofReal.measurable.comp (hp_cont n).measurable)
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        have hsmul :
            (fun x : AddCircle (1 : ℝ) ↦ (ENNReal.ofReal (p n x)).toReal • fourier k x) =
              fun x ↦ (fourier k x * fejerPoly R (n + 1) x) / (c₀ : ℂ) := by
          ext x
          rw [ENNReal.toReal_ofReal (hp_nonneg n x), Complex.real_smul, hp_coe n x]
          ring
        rw [hsmul, integral_div, integral_fourier_mul_fejerPoly R (Nat.succ_pos n) k]
      have hlim2 : Tendsto (fun n ↦ ∫ x, fk x ∂(P n : Measure (AddCircle (1 : ℝ)))) atTop
          (nhds (R k / (c₀ : ℂ))) := by
        simp_rw [hPn_eval]
        have h1 : Tendsto (fun n : ℕ ↦ ((1 - (k.natAbs : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))
            atTop (nhds 1) := by
          have hd : Tendsto (fun n : ℕ ↦ (k.natAbs : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          have hs : Tendsto (fun n : ℕ ↦ 1 - (k.natAbs : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds (1 - 0)) :=
            tendsto_const_nhds.sub hd
          rw [sub_zero] at hs
          simpa only [Function.comp_def, Complex.ofReal_one] using
            Complex.continuous_ofReal.continuousAt.tendsto.comp hs
        have hm : Tendsto (fun n : ℕ ↦
            (((1 - (k.natAbs : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * R k) / (c₀ : ℂ))
            atTop (nhds ((1 * R k) / (c₀ : ℂ))) :=
          (h1.mul_const (R k)).div_const (c₀ : ℂ)
        rw [one_mul] at hm
        refine hm.congr' ?_
        filter_upwards [eventually_ge_atTop k.natAbs] with n hn
        have hlt : k.natAbs < n + 1 := Nat.lt_succ_of_le hn
        simp [hlt]
      exact tendsto_nhds_unique hlim1 (hlim2.mono_left hF_le)
    -- Scale P_lim by c₀ = (R 0).re to obtain the spectral measure ν
    let ν : Measure (AddCircle (1 : ℝ)) := ENNReal.ofReal c₀ • (P_lim : Measure (AddCircle (1 : ℝ)))
    have hfin : IsFiniteMeasure ν := by
      refine ⟨?_⟩
      simp only [ν, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    refine ⟨ν, hfin, fun k ↦ ?_⟩
    simp only [ν, integral_smul_measure, ENNReal.toReal_ofReal hc0.le, Complex.real_smul]
    rw [hint_Plim k]
    have hc0C : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
    exact (mul_div_cancel₀ (R k) hc0C).symm

/-- **Herglotz–Khinchin Spectral Representation Theorem (Theorem 1 of Khinchin 1934):**
Every positive-definite sequence `R : ℤ → ℂ` admits a unique finite nonnegative Borel measure `ν`
on `AddCircle (1 : ℝ)` such that `R k = ∫ x, fourier k x ∂ν` for all `k : ℤ`. -/
theorem herglotz_khinchin_representation {R : ℤ → ℂ} (hR : IsPositiveDefinite R) :
    ∃! ν : Measure (AddCircle (1 : ℝ)), IsFiniteMeasure ν ∧
      ∀ k : ℤ, R k = ∫ x : AddCircle (1 : ℝ), fourier k x ∂ν := by
  obtain ⟨ν, hfin, hrep⟩ := herglotz_khinchin_exists hR
  refine ⟨ν, ⟨hfin, hrep⟩, ?_⟩
  rintro ν' ⟨hfin', hrep'⟩
  have := hfin
  have := hfin'
  exact spectralMeasure_unique fun k ↦ by rw [← hrep' k, ← hrep k]

/-- Total mass of the spectral measure equals `R(0).re`. -/
theorem spectralMeasure_univ {R : ℤ → ℂ} {ν : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure ν]
    (hν : ∀ k : ℤ, R k = ∫ x : AddCircle (1 : ℝ), fourier k x ∂ν) :
    ν Set.univ = ENNReal.ofReal (R 0).re := by
  have h0 := hν 0
  simp only [fourier_zero, integral_const, Complex.real_smul, mul_one] at h0
  have hre : (R 0).re = ν.real Set.univ := by
    simpa using congrArg Complex.re h0
  rw [hre, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν Set.univ)]

/-- For a real-valued positive-definite sequence (`∀ k, (R k).im = 0`), the spectral measure is
symmetric under negation `x ↦ -x` on `AddCircle (1 : ℝ)`. -/
theorem spectralMeasure_map_neg_eq_self {R : ℤ → ℂ} (hR : IsPositiveDefinite R)
    (hreal : ∀ k : ℤ, (R k).im = 0) {ν : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure ν]
    (hν : ∀ k : ℤ, R k = ∫ x : AddCircle (1 : ℝ), fourier k x ∂ν) :
    ν.map (fun x : AddCircle (1 : ℝ) ↦ -x) = ν := by
  have hfin_map : IsFiniteMeasure (ν.map (fun x : AddCircle (1 : ℝ) ↦ -x)) := by
    refine ⟨?_⟩
    rw [Measure.map_apply continuous_neg.measurable MeasurableSet.univ]
    exact measure_lt_top ν _
  refine spectralMeasure_unique fun k ↦ ?_
  rw [integral_map continuous_neg.measurable.aemeasurable
    (fourier k).continuous.aestronglyMeasurable]
  have hneg : (fun x : AddCircle (1 : ℝ) ↦ fourier k (-x)) = fun x ↦ fourier (-k) x := by
    ext x
    simp only [fourier_apply, neg_zsmul, zsmul_neg]
  rw [hneg, ← hν (-k), ← hν k, hR.hermitian k]
  apply Complex.ext
  · simp
  · simp [hreal k]

/-- Spectral representation theorem directly for any wide-sense stationary process `X : ℤ → H`. -/
theorem WideSenseStationary.existsUnique_spectralMeasure {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (X : WideSenseStationary H) :
    ∃! ν : Measure (AddCircle (1 : ℝ)), IsFiniteMeasure ν ∧
      ∀ k : ℤ, X.autocorr k = ∫ x : AddCircle (1 : ℝ), fourier k x ∂ν :=
  herglotz_khinchin_representation X.autocorr_isPositiveDefinite

/-! ### Section 4: Khinchin's L² Mean Ergodic Theorem and Ergodicity Criterion (Theorem 2 / §3) -/

/-- Spectral isometry for finite linear combinations of a wide-sense stationary process:
`‖∑_{i ∈ s} c_i • X_i‖² = ∫ |∑_{j ∈ s} c_j e^{2π i j x}|² dν(x)`. -/
theorem WideSenseStationary.norm_sum_sq_eq_integral {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (X : WideSenseStationary H)
    {ν : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure ν]
    (hν : ∀ k : ℤ, X.autocorr k = ∫ x : AddCircle (1 : ℝ), fourier k x ∂ν)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    ‖∑ i ∈ s, c i • X.process i‖ ^ 2 =
      ∫ x : AddCircle (1 : ℝ), ‖∑ j ∈ s, c j * fourier j x‖ ^ 2 ∂ν := by
  have hint : ∀ k : ℤ, Integrable (fun x : AddCircle (1 : ℝ) ↦ fourier k x) ν := fun k ↦
    (fourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 := X.quadraticForm_eq_norm_sq s c
  have h2 :
      ∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * X.autocorr (j - i) =
        ((∫ x : AddCircle (1 : ℝ), ‖∑ j ∈ s, c j * fourier j x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    simp_rw [hν]
    have hinner :
        ∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * ∫ x : AddCircle (1 : ℝ), fourier (j - i) x ∂ν
          = ∫ x : AddCircle (1 : ℝ),
              (∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * fourier (j - i) x) ∂ν := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul]
        · intro j _
          exact (hint (j - i)).const_mul _
      · intro i _
        exact integrable_finsetSum _ fun j _ ↦ (hint (j - i)).const_mul _
    rw [hinner]
    have hpt :
        ∫ x : AddCircle (1 : ℝ),
            (∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * fourier (j - i) x) ∂ν
          = ∫ x : AddCircle (1 : ℝ), ((‖∑ j ∈ s, c j * fourier j x‖ ^ 2 : ℝ) : ℂ) ∂ν := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hfac :
          ∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * fourier (j - i) x
            = starRingEnd ℂ (∑ i ∈ s, c i * fourier i x) * (∑ j ∈ s, c j * fourier j x) := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, ← fourier_neg, sub_eq_add_neg, fourier_add]
        ring
      rw [hfac, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hpt]
    have hcont_sq : Continuous (fun x : AddCircle (1 : ℝ) ↦ ‖∑ j ∈ s, c j * fourier j x‖ ^ 2) :=
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (fourier (T := (1 : ℝ)) j).continuous).norm.pow 2
    simpa using Complex.ofRealCLM.integral_comp_comm
      (hcont_sq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  exact Complex.ofReal_injective (h1.symm.trans h2)

/-- Cesàro time average `A_N = (1 / N) ∑_{k=0}^{N-1} X_k` of a wide-sense stationary process. -/
noncomputable def WideSenseStationary.cesaroAvg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (X : WideSenseStationary H) (N : ℕ) : H :=
  ((N : ℂ)⁻¹) • ∑ k ∈ Finset.range N, X.process (k : ℤ)

/-- Normalized Dirichlet kernel `D_N(x) = (1 / N) ∑_{k=0}^{N-1} e^{2π i k x}` on `AddCircle (1 : ℝ)`. -/
noncomputable def dirichletAvg (N : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, fourier (k : ℤ) x

/-- Continuity of `dirichletAvg N` on `AddCircle (1 : ℝ)`. -/
lemma continuous_dirichletAvg (N : ℕ) : Continuous (dirichletAvg N) :=
  continuous_const.mul (continuous_finsetSum _ fun k _ ↦ (fourier (k : ℤ)).continuous)

/-- Uniform bound `‖dirichletAvg N x‖ ≤ 1`. -/
lemma norm_dirichletAvg_le_one (N : ℕ) (x : AddCircle (1 : ℝ)) :
    ‖dirichletAvg N x‖ ≤ 1 := by
  unfold dirichletAvg
  by_cases hN : N = 0
  · subst hN; simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, fourier (k : ℤ) x‖
        ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖fourier (k : ℤ) x‖ := by
          gcongr; exact norm_sum_le _ _
      _ = (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, (1 : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [fourier_apply, Circle.norm_coe]
      _ = (N : ℝ)⁻¹ * N := by simp
      _ = 1 := inv_mul_cancel₀ hNpos.ne'

/-- On `AddCircle (1 : ℝ)`, the character `fourier 1 x` equals `1` if and only if `x = 0`. -/
lemma fourier_one_eq_one_iff (x : AddCircle (1 : ℝ)) :
    fourier (1 : ℤ) x = 1 ↔ x = 0 := by
  constructor
  · intro hx
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [fourier_coe_apply] at hx
    have hsimp : (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ)) =
        (t : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsimp, Complex.exp_eq_one_iff] at hx
    obtain ⟨n, hn⟩ := hx
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have ht : (t : ℂ) = (n : ℂ) := mul_right_cancel₀ h2pi hn
    have htr : t = (n : ℝ) := by exact_mod_cast ht
    rw [htr]
    change QuotientAddGroup.mk (n : ℝ) = QuotientAddGroup.mk (0 : ℝ)
    exact QuotientAddGroup.eq.mpr (by
      rw [AddSubgroup.mem_zmultiples_iff]
      exact ⟨-n, by simp⟩)
  · rintro rfl
    exact fourier_eval_zero 1

/-- Powers of `fourier 1`: `fourier (k : ℤ) x = (fourier 1 x) ^ k`. -/
lemma fourier_natCast_eq_pow (k : ℕ) (x : AddCircle (1 : ℝ)) :
    fourier (k : ℤ) x = (fourier (1 : ℤ) x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, fourier_add, ih, pow_succ]

/-- Pointwise convergence of the Dirichlet Cesàro kernel `dirichletAvg N x` to the indicator
`1_{x = 0}` on `AddCircle (1 : ℝ)`. -/
theorem tendsto_dirichletAvg (x : AddCircle (1 : ℝ)) :
    Tendsto (fun N ↦ dirichletAvg N x) atTop (nhds (if x = 0 then (1 : ℂ) else 0)) := by
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    unfold dirichletAvg
    have hsum : ∑ k ∈ Finset.range N, fourier (k : ℤ) (0 : AddCircle (1 : ℝ)) = (N : ℂ) := by
      simp
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  · simp only [hx, ↓reduceIte]
    set z : ℂ := fourier (1 : ℤ) x
    have hz1 : z ≠ 1 := fun h ↦ hx ((fourier_one_eq_one_iff x).mp h)
    have hz_norm : ‖z‖ = 1 := by simp [z, fourier_apply]
    have hbound : ∀ N : ℕ, ‖dirichletAvg N x‖ ≤ (2 / ‖z - 1‖) / (N : ℝ) := by
      intro N
      by_cases hN : N = 0
      · subst hN; simp [dirichletAvg]
      · unfold dirichletAvg
        have hsum : ∑ k ∈ Finset.range N, fourier (k : ℤ) x = (z ^ N - 1) / (z - 1) := by
          have hpow : ∀ k ∈ Finset.range N, fourier (k : ℤ) x = z ^ k := fun k _ ↦
            fourier_natCast_eq_pow k x
          rw [Finset.sum_congr rfl hpow, geom_sum_eq hz1]
        rw [hsum, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
        have hnum : ‖z ^ N - 1‖ ≤ 2 := by
          calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = ‖z‖ ^ N + 1 := by rw [norm_pow, norm_one]
            _ = 2 := by rw [hz_norm, one_pow]; norm_num
        have hNnn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
        have hdnn : (0 : ℝ) ≤ ‖z - 1‖ := norm_nonneg _
        calc (N : ℝ)⁻¹ * (‖z ^ N - 1‖ / ‖z - 1‖)
            ≤ (N : ℝ)⁻¹ * (2 / ‖z - 1‖) := by gcongr
          _ = (2 / ‖z - 1‖) / (N : ℝ) := by ring
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun N ↦ norm_nonneg _) hbound ?_
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Exact variance/norm identity for Cesàro averages in terms of the autocorrelation `R`. -/
theorem WideSenseStationary.norm_cesaroAvg_sq_eq_sum {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (X : WideSenseStationary H) (N : ℕ) :
    ‖X.cesaroAvg N‖ ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        X.autocorr ((j : ℤ) - i)).re := by
  let s : Finset ℤ := (Finset.range N).image (fun k : ℕ ↦ (k : ℤ))
  let c : ℤ → ℂ := fun _ ↦ (N : ℂ)⁻¹
  have hces : X.cesaroAvg N = ∑ i ∈ s, c i • X.process i := by
    unfold cesaroAvg
    rw [Finset.smul_sum, Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
  rw [hces]
  have hq := congrArg Complex.re (X.quadraticForm_eq_norm_sq s c)
  simp only [Complex.ofReal_re] at hq
  rw [← hq]
  have hsum :
      ∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * X.autocorr (j - i) =
        (((N : ℝ) ^ 2)⁻¹ : ℝ) *
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, X.autocorr ((j : ℤ) - i) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
    have hconj : starRingEnd ℂ ((N : ℂ)⁻¹) * (N : ℂ)⁻¹ = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
      simp only [map_inv₀, map_natCast]
      push_cast
      ring
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [c, hconj]
  rw [hsum, Complex.re_ofReal_mul]

/-- Spectral norm formula for Cesàro time averages: `‖A_N‖² = ∫ |D_N(x)|² dν(x)`. -/
theorem WideSenseStationary.norm_cesaroAvg_sq_eq_integral {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (X : WideSenseStationary H)
    {ν : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure ν]
    (hν : ∀ k : ℤ, X.autocorr k = ∫ x : AddCircle (1 : ℝ), fourier k x ∂ν)
    (N : ℕ) :
    ‖X.cesaroAvg N‖ ^ 2 = ∫ x : AddCircle (1 : ℝ), ‖dirichletAvg N x‖ ^ 2 ∂ν := by
  let s : Finset ℤ := (Finset.range N).image (fun k : ℕ ↦ (k : ℤ))
  let c : ℤ → ℂ := fun _ ↦ (N : ℂ)⁻¹
  have hces : X.cesaroAvg N = ∑ i ∈ s, c i • X.process i := by
    unfold cesaroAvg
    rw [Finset.smul_sum, Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
  rw [hces, X.norm_sum_sq_eq_integral hν s c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  unfold dirichletAvg
  rw [Finset.mul_sum, Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]

/-- Spectral distance formula between two Cesàro time averages:
`‖A_N - A_M‖² = ∫ |D_N(x) - D_M(x)|² dν(x)`. -/
theorem WideSenseStationary.norm_cesaroAvg_sub_sq_eq_integral {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (X : WideSenseStationary H)
    {ν : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure ν]
    (hν : ∀ k : ℤ, X.autocorr k = ∫ x : AddCircle (1 : ℝ), fourier k x ∂ν)
    (N M : ℕ) :
    ‖X.cesaroAvg N - X.cesaroAvg M‖ ^ 2 =
      ∫ x : AddCircle (1 : ℝ), ‖dirichletAvg N x - dirichletAvg M x‖ ^ 2 ∂ν := by
  let K : ℕ := max N M
  let s : Finset ℤ := (Finset.range K).image (fun k : ℕ ↦ (k : ℤ))
  let c : ℤ → ℂ := fun k ↦
    (if k < (N : ℤ) then (N : ℂ)⁻¹ else 0) - (if k < (M : ℤ) then (M : ℂ)⁻¹ else 0)
  have hdiff : X.cesaroAvg N - X.cesaroAvg M = ∑ i ∈ s, c i • X.process i := by
    rw [Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
    simp only [c, sub_smul, Finset.sum_sub_distrib, Nat.cast_lt]
    have hsplit : ∀ L : ℕ, L ≤ K →
        ∑ k ∈ Finset.range K, (if k < L then (L : ℂ)⁻¹ else 0) • X.process (k : ℤ) =
          X.cesaroAvg L := by
      intro L hLK
      have hite :
          ∑ k ∈ Finset.range K, (if k < L then (L : ℂ)⁻¹ else 0) • X.process (k : ℤ) =
            ∑ k ∈ (Finset.range K).filter (fun k ↦ k < L), ((L : ℂ)⁻¹) • X.process (k : ℤ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> simp
      rw [hite]
      have hfilt : (Finset.range K).filter (fun k ↦ k < L) = Finset.range L := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, WideSenseStationary.cesaroAvg, Finset.smul_sum]
    rw [hsplit N (le_max_left N M), hsplit M (le_max_right N M)]
  rw [hdiff, X.norm_sum_sq_eq_integral hν s c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  rw [Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
  simp only [c, sub_mul, Finset.sum_sub_distrib, Nat.cast_lt]
  have hsplitD : ∀ L : ℕ, L ≤ K →
      ∑ k ∈ Finset.range K, (if k < L then (L : ℂ)⁻¹ else 0) * fourier (k : ℤ) x =
        dirichletAvg L x := by
    intro L hLK
    have hite :
        ∑ k ∈ Finset.range K, (if k < L then (L : ℂ)⁻¹ else 0) * fourier (k : ℤ) x =
          ∑ k ∈ (Finset.range K).filter (fun k ↦ k < L), ((L : ℂ)⁻¹) * fourier (k : ℤ) x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hite]
    have hfilt : (Finset.range K).filter (fun k ↦ k < L) = Finset.range L := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, dirichletAvg, Finset.mul_sum]
  rw [hsplitD N (le_max_left N M), hsplitD M (le_max_right N M)]

/-- Cesàro average of the autocorrelation converges to the spectral atom at zero frequency:
`(1 / N) ∑_{k=0}^{N-1} R(k) → ν({0})`. -/
theorem WideSenseStationary.tendsto_cesaroAvg_autocorr {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (X : WideSenseStationary H)
    {ν : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure ν]
    (hν : ∀ k : ℤ, X.autocorr k = ∫ x : AddCircle (1 : ℝ), fourier k x ∂ν) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, X.autocorr (k : ℤ))
      atTop (nhds (((ν ({0} : Set (AddCircle (1 : ℝ)))).toReal : ℝ) : ℂ)) := by
  have heq : ∀ N : ℕ, ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, X.autocorr (k : ℤ) =
      ∫ x : AddCircle (1 : ℝ), dirichletAvg N x ∂ν := by
    intro N
    simp_rw [hν]
    rw [← integral_finsetSum (s := Finset.range N) (f := fun k x ↦ fourier (k : ℤ) x)
      (fun k _ ↦ (fourier (k : ℤ)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      ← integral_const_mul]
    rfl
  simp_rw [heq]
  have hlim_int :
      ∫ x : AddCircle (1 : ℝ), (if x = 0 then (1 : ℂ) else 0) ∂ν =
        (((ν ({0} : Set (AddCircle (1 : ℝ)))).toReal : ℝ) : ℂ) := by
    have hind : (fun x : AddCircle (1 : ℝ) ↦ if x = 0 then (1 : ℂ) else 0) =
        Set.indicator ({0} : Set (AddCircle (1 : ℝ))) (fun _ ↦ (1 : ℂ)) := by
      ext x; simp [Set.indicator]
    rw [hind, integral_indicator_const (1 : ℂ) (measurableSet_singleton 0), Complex.real_smul,
      mul_one, Measure.real]
  rw [← hlim_int]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
  · intro N
    exact (continuous_dirichletAvg N).aestronglyMeasurable
  · intro N
    exact Filter.Eventually.of_forall fun x ↦ norm_dirichletAvg_le_one N x
  · exact Filter.Eventually.of_forall fun x ↦ tendsto_dirichletAvg x

/-- **Khinchin's L² Mean Ergodic Theorem (Theorem 2 / §3 of Khinchin 1934):**
For every wide-sense stationary process `X : ℤ → H` in a Hilbert space `H` with spectral measure `ν`,
the Cesàro averages `A_N = (1 / N) ∑_{k=0}^{N-1} X_k` converge in `H` to a limit `Xbar` satisfying
`‖Xbar‖² = ν({0})`. -/
theorem WideSenseStationary.mean_ergodic_theorem {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : WideSenseStationary H)
    {ν : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure ν]
    (hν : ∀ k : ℤ, X.autocorr k = ∫ x : AddCircle (1 : ℝ), fourier k x ∂ν) :
    ∃ Xbar : H, Tendsto X.cesaroAvg atTop (nhds Xbar) ∧
      ‖Xbar‖ ^ 2 = (ν ({0} : Set (AddCircle (1 : ℝ)))).toReal := by
  let ind0 : AddCircle (1 : ℝ) → ℂ := fun x ↦ if x = 0 then 1 else 0
  have hind0_meas : AEStronglyMeasurable ind0 ν := by
    have h : ind0 = Set.indicator ({0} : Set (AddCircle (1 : ℝ))) (fun _ ↦ (1 : ℂ)) := by
      ext x; simp [ind0, Set.indicator]
    rw [h]
    exact (aestronglyMeasurable_const).indicator (measurableSet_singleton 0)
  have hind0_norm : ∀ x, ‖ind0 x‖ ≤ 1 := by
    intro x; simp only [ind0]; split_ifs <;> simp
  -- Error integral I(N) = ∫ ‖D_N(x) - 1_{0}(x)‖² dν(x) → 0 by dominated convergence
  let errInt : ℕ → ℝ := fun N ↦ ∫ x : AddCircle (1 : ℝ), ‖dirichletAvg N x - ind0 x‖ ^ 2 ∂ν
  have herr_tendsto : Tendsto errInt atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _x : AddCircle (1 : ℝ), (0 : ℝ) ∂ν := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (4 : ℝ)) ?_ (integrable_const 4) ?_ ?_
    · intro N
      exact (((continuous_dirichletAvg N).aestronglyMeasurable.sub hind0_meas).norm).pow 2
    · intro N
      refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : ‖dirichletAvg N x - ind0 x‖ ≤ 2 := by
        calc ‖dirichletAvg N x - ind0 x‖
            ≤ ‖dirichletAvg N x‖ + ‖ind0 x‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_dirichletAvg_le_one N x) (hind0_norm x)
          _ = 2 := by norm_num
      nlinarith [norm_nonneg (dirichletAvg N x - ind0 x)]
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have h1 : Tendsto (fun N ↦ dirichletAvg N x - ind0 x) atTop (nhds (ind0 x - ind0 x)) :=
        (tendsto_dirichletAvg x).sub tendsto_const_nhds
      rw [sub_self] at h1
      simpa using (h1.norm).pow 2
  -- Show that `X.cesaroAvg` is Cauchy in `H`
  have hCauchy : CauchySeq X.cesaroAvg := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε ^ 2 / 4 := by positivity
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp herr_tendsto) (ε ^ 2 / 4) hδ
    refine ⟨N₀, fun N hN M hM ↦ ?_⟩
    rw [dist_eq_norm]
    have hdist_sq : ‖X.cesaroAvg N - X.cesaroAvg M‖ ^ 2 ≤ 2 * errInt N + 2 * errInt M := by
      rw [X.norm_cesaroAvg_sub_sq_eq_integral hν N M]
      have hintN : Integrable (fun x : AddCircle (1 : ℝ) ↦ ‖dirichletAvg N x - ind0 x‖ ^ 2) ν := by
        refine Integrable.mono' (integrable_const (4 : ℝ))
          (((continuous_dirichletAvg N).aestronglyMeasurable.sub hind0_meas).norm.pow 2) ?_
        refine Filter.Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : ‖dirichletAvg N x - ind0 x‖ ≤ 2 := by
          calc ‖dirichletAvg N x - ind0 x‖
              ≤ ‖dirichletAvg N x‖ + ‖ind0 x‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (norm_dirichletAvg_le_one N x) (hind0_norm x)
            _ = 2 := by norm_num
        nlinarith [norm_nonneg (dirichletAvg N x - ind0 x)]
      have hintM : Integrable (fun x : AddCircle (1 : ℝ) ↦ ‖dirichletAvg M x - ind0 x‖ ^ 2) ν := by
        refine Integrable.mono' (integrable_const (4 : ℝ))
          (((continuous_dirichletAvg M).aestronglyMeasurable.sub hind0_meas).norm.pow 2) ?_
        refine Filter.Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : ‖dirichletAvg M x - ind0 x‖ ≤ 2 := by
          calc ‖dirichletAvg M x - ind0 x‖
              ≤ ‖dirichletAvg M x‖ + ‖ind0 x‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (norm_dirichletAvg_le_one M x) (hind0_norm x)
            _ = 2 := by norm_num
        nlinarith [norm_nonneg (dirichletAvg M x - ind0 x)]
      calc ∫ x, ‖dirichletAvg N x - dirichletAvg M x‖ ^ 2 ∂ν
          ≤ ∫ x, (2 * ‖dirichletAvg N x - ind0 x‖ ^ 2 + 2 * ‖dirichletAvg M x - ind0 x‖ ^ 2) ∂ν := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
              ((hintN.const_mul 2).add (hintM.const_mul 2)) (Filter.Eventually.of_forall fun x ↦ ?_)
            have htri : ‖dirichletAvg N x - dirichletAvg M x‖ ≤
                ‖dirichletAvg N x - ind0 x‖ + ‖dirichletAvg M x - ind0 x‖ := by
              have hsub : dirichletAvg N x - dirichletAvg M x =
                  (dirichletAvg N x - ind0 x) - (dirichletAvg M x - ind0 x) := by ring
              rw [hsub]
              exact norm_sub_le _ _
            nlinarith [sq_nonneg (‖dirichletAvg N x - ind0 x‖ - ‖dirichletAvg M x - ind0 x‖),
              norm_nonneg (dirichletAvg N x - dirichletAvg M x)]
        _ = 2 * errInt N + 2 * errInt M := by
            rw [integral_add (hintN.const_mul 2) (hintM.const_mul 2),
              integral_const_mul, integral_const_mul]
    have hEN : errInt N < ε ^ 2 / 4 := by
      have h := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h
      exact h
    have hEM : errInt M < ε ^ 2 / 4 := by
      have h := hN₀ M hM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h
      exact h
    have hsq_lt : ‖X.cesaroAvg N - X.cesaroAvg M‖ ^ 2 < ε ^ 2 := by linarith
    nlinarith [norm_nonneg (X.cesaroAvg N - X.cesaroAvg M)]
  -- Extract the limit Xbar by completeness of H
  obtain ⟨Xbar, hXbar⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨Xbar, hXbar, ?_⟩
  -- Identify ‖Xbar‖² = ν({0}).toReal
  have hnorm_lim1 : Tendsto (fun N ↦ ‖X.cesaroAvg N‖ ^ 2) atTop (nhds (‖Xbar‖ ^ 2)) :=
    (hXbar.norm).pow 2
  have hnorm_lim2 : Tendsto (fun N ↦ ‖X.cesaroAvg N‖ ^ 2) atTop
      (nhds ((ν ({0} : Set (AddCircle (1 : ℝ)))).toReal)) := by
    simp_rw [X.norm_cesaroAvg_sq_eq_integral hν]
    have htarget :
        (ν ({0} : Set (AddCircle (1 : ℝ)))).toReal =
          ∫ x : AddCircle (1 : ℝ), ‖ind0 x‖ ^ 2 ∂ν := by
      have hind : (fun x : AddCircle (1 : ℝ) ↦ ‖ind0 x‖ ^ 2) =
          Set.indicator ({0} : Set (AddCircle (1 : ℝ))) (fun _ ↦ (1 : ℝ)) := by
        ext x
        simp only [ind0, Set.indicator, Set.mem_singleton_iff]
        split_ifs <;> simp
      rw [hind, integral_indicator_const (1 : ℝ) (measurableSet_singleton 0), smul_eq_mul,
        mul_one, Measure.real]
    rw [htarget]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro N
      exact ((continuous_dirichletAvg N).norm.pow 2).aestronglyMeasurable
    · intro N
      refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_dirichletAvg_le_one N x, norm_nonneg (dirichletAvg N x)]
    · exact Filter.Eventually.of_forall fun x ↦ ((tendsto_dirichletAvg x).norm).pow 2
  exact tendsto_nhds_unique hnorm_lim1 hnorm_lim2

/-- **Khinchin's Ergodicity Criterion (Spectral form):**
The Cesàro time averages `A_N` converge to `0` in `H` if and only if the spectral measure has no
atom at zero frequency (`ν({0}) = 0`). -/
theorem WideSenseStationary.mean_ergodic_zero_iff_measure_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : WideSenseStationary H)
    {ν : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure ν]
    (hν : ∀ k : ℤ, X.autocorr k = ∫ x : AddCircle (1 : ℝ), fourier k x ∂ν) :
    Tendsto X.cesaroAvg atTop (nhds 0) ↔ ν ({0} : Set (AddCircle (1 : ℝ))) = 0 := by
  obtain ⟨Xbar, hXbar, hnorm⟩ := X.mean_ergodic_theorem hν
  constructor
  · intro h0
    have hX0 : Xbar = 0 := tendsto_nhds_unique hXbar h0
    rw [hX0, norm_zero, zero_pow two_ne_zero] at hnorm
    exact (ENNReal.toReal_eq_zero_iff _).mp hnorm.symm |>.resolve_right
      (measure_ne_top ν _)
  · intro hμ0
    rw [hμ0, ENNReal.toReal_zero] at hnorm
    have hX0 : Xbar = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    rwa [hX0] at hXbar

/-- **Khinchin's Ergodicity Criterion (Autocorrelation Cesàro form, §3):**
The Cesàro time averages `A_N` converge to `0` in `H` if and only if
`(1 / N) ∑_{k=0}^{N-1} R(k) → 0`. -/
theorem WideSenseStationary.mean_ergodic_zero_iff_cesaro_autocorr {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : WideSenseStationary H) :
    Tendsto X.cesaroAvg atTop (nhds 0) ↔
      Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, X.autocorr (k : ℤ))
        atTop (nhds 0) := by
  obtain ⟨ν, ⟨hfin, hν⟩, _⟩ := X.existsUnique_spectralMeasure
  have := hfin
  rw [X.mean_ergodic_zero_iff_measure_zero hν]
  have hces := X.tendsto_cesaroAvg_autocorr hν
  constructor
  · intro h0
    simpa [h0] using hces
  · intro hlim0
    have heq : (((ν ({0} : Set (AddCircle (1 : ℝ)))).toReal : ℝ) : ℂ) = 0 :=
      tendsto_nhds_unique hces hlim0
    have hreal : (ν ({0} : Set (AddCircle (1 : ℝ)))).toReal = 0 :=
      Complex.ofReal_injective heq
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top ν _)

/-- Elementary Cesàro mean lemma: if `a : ℕ → ℂ` tends to `0`, then `(1 / N) ∑_{k < N} a k → 0`. -/
lemma tendsto_cesaro_zero_of_tendsto_zero {a : ℕ → ℂ} (ha : Tendsto a atTop (nhds 0)) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, a k) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp ha) (ε / 2) (by linarith)
  let B : ℝ := ∑ k ∈ Finset.range M, ‖a k‖
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * B / ε)
  refine ⟨max (M + 1) N₁, fun N hN ↦ ?_⟩
  have hNM : M < N := lt_of_lt_of_le (Nat.lt_succ_self M) (le_trans (le_max_left _ _) hN)
  have hNN₁ : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_natCast]
  have hsplit : ∑ k ∈ Finset.range N, a k =
      (∑ k ∈ Finset.range M, a k) + ∑ k ∈ Finset.Ico M N, a k := by
    rw [← Finset.sum_union (Finset.disjoint_iff_ne.mpr fun i hi j hj ↦ by
      rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hj; omega)]
    congr 1
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hnorm_sum : ‖∑ k ∈ Finset.range N, a k‖ ≤ B + (N : ℝ) * (ε / 2) := by
    rw [hsplit]
    calc ‖(∑ k ∈ Finset.range M, a k) + ∑ k ∈ Finset.Ico M N, a k‖
        ≤ ‖∑ k ∈ Finset.range M, a k‖ + ‖∑ k ∈ Finset.Ico M N, a k‖ := norm_add_le _ _
      _ ≤ (∑ k ∈ Finset.range M, ‖a k‖) + ∑ k ∈ Finset.Ico M N, ‖a k‖ :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ B + ∑ _k ∈ Finset.Ico M N, (ε / 2) := by
          gcongr with k hk
          rw [Finset.mem_Ico] at hk
          have := hM k hk.1
          rw [dist_zero_right] at this
          exact this.le
      _ = B + ((N - M : ℕ) : ℝ) * (ε / 2) := by
          simp [Nat.card_Ico]
      _ ≤ B + (N : ℝ) * (ε / 2) := by
          gcongr
          exact_mod_cast Nat.sub_le N M
  have hBdiv : (N : ℝ)⁻¹ * B < ε / 2 := by
    have hgt : 2 * B / ε < (N : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hNN₁)
    have hmul : 2 * B < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
    rw [inv_mul_eq_div, div_lt_iff₀ hNpos]
    linarith
  calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, a k‖
      ≤ (N : ℝ)⁻¹ * (B + (N : ℝ) * (ε / 2)) := by gcongr
    _ = (N : ℝ)⁻¹ * B + ε / 2 := by field_simp [hNpos.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- **Khinchin's Decay Ergodicity Corollary (§3):**
If the autocorrelation decays (`R(n) → 0` as `n → ∞`), then the Cesàro time averages converge to
`0` in `H` (`L²` law of large numbers for stationary processes). -/
theorem WideSenseStationary.mean_ergodic_zero_of_autocorr_tendsto_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : WideSenseStationary H)
    (hR : Tendsto (fun n : ℕ ↦ X.autocorr (n : ℤ)) atTop (nhds 0)) :
    Tendsto X.cesaroAvg atTop (nhds 0) :=
  (X.mean_ergodic_zero_iff_cesaro_autocorr).mpr (tendsto_cesaro_zero_of_tendsto_zero hR)

/-! ### Section 5: Continuous-time correlation theory and L¹ Wiener–Khinchin theorem (§1–§2) -/

/-- A function `R : ℝ → ℂ` is positive-definite if every finite Hermitian quadratic form
`∑_{s,t} conj(c s) * c t * R(t - s)` is real and nonnegative. -/
def IsPositiveDefiniteCont (R : ℝ → ℂ) : Prop :=
  ∀ (s : Finset ℝ) (c : ℝ → ℂ),
    (∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * R (j - i)).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * R (j - i)).re

/-- A continuous-time wide-sense stationary process `X : ℝ → H` in a complex inner product space. -/
structure ContinuousWideSenseStationary (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- Process values indexed by continuous time `ℝ`. -/
  process : ℝ → H
  /-- Wide-sense stationarity: `⟪X t, X (t + τ)⟫_ℂ = ⟪X 0, X τ⟫_ℂ`. -/
  stationary : ∀ t τ : ℝ, inner ℂ (process t) (process (t + τ)) = inner ℂ (process 0) (process τ)

namespace ContinuousWideSenseStationary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Continuous-time autocorrelation `R(τ) = ⟪X 0, X τ⟫_ℂ`. -/
def autocorr (X : ContinuousWideSenseStationary H) (τ : ℝ) : ℂ :=
  inner ℂ (X.process 0) (X.process τ)

/-- For any times `s, t ∈ ℝ`, `⟪X s, X t⟫_ℂ = R(t - s)`. -/
theorem inner_eq_autocorr (X : ContinuousWideSenseStationary H) (s t : ℝ) :
    inner ℂ (X.process s) (X.process t) = X.autocorr (t - s) := by
  have h := X.stationary s (t - s)
  rw [add_sub_cancel] at h
  exact h

/-- Continuous-time autocorrelation is positive-definite. -/
theorem autocorr_isPositiveDefiniteCont (X : ContinuousWideSenseStationary H) :
    IsPositiveDefiniteCont X.autocorr := by
  intro s c
  have hinner :
      inner ℂ (∑ i ∈ s, c i • X.process i) (∑ j ∈ s, c j • X.process j)
        = ∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * X.autocorr (j - i) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, X.inner_eq_autocorr i j]
    ring
  rw [← hinner, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_im,
    Complex.ofReal_re]
  exact ⟨trivial, sq_nonneg _⟩

/-- Hermitian symmetry of continuous-time autocorrelation: `R(-τ) = conj (R τ)`. -/
theorem autocorr_hermitian (X : ContinuousWideSenseStationary H) (τ : ℝ) :
    X.autocorr (-τ) = starRingEnd ℂ (X.autocorr τ) := by
  rw [autocorr, autocorr, ← inner_conj_symm, X.inner_eq_autocorr (-τ) 0, zero_sub, neg_neg, autocorr]

/-- Cauchy–Schwarz bound for continuous-time autocorrelation: `‖R τ‖ ≤ (R 0).re`. -/
theorem norm_autocorr_le (X : ContinuousWideSenseStationary H) (τ : ℝ) :
    ‖X.autocorr τ‖ ≤ (X.autocorr 0).re := by
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (X.process 0) (X.process τ)
  have hnorm_eq : ‖X.process τ‖ = ‖X.process 0‖ := by
    have hsq : ‖X.process τ‖ ^ 2 = ‖X.process 0‖ ^ 2 := by
      have h1 : (inner ℂ (X.process τ) (X.process τ)).re = (inner ℂ (X.process 0) (X.process 0)).re := by
        rw [X.inner_eq_autocorr τ τ, sub_self, autocorr]
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at h1
      exact h1
    nlinarith [norm_nonneg (X.process τ), norm_nonneg (X.process 0)]
  rw [autocorr, autocorr, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  calc ‖inner ℂ (X.process 0) (X.process τ)‖
      ≤ ‖X.process 0‖ * ‖X.process τ‖ := hcs
    _ = ‖X.process 0‖ ^ 2 := by rw [hnorm_eq, sq]

end ContinuousWideSenseStationary

/-- Continuous-time spectral density `S(ξ) = ∫_ℝ e^{-2π i τ ξ} R(τ) dτ` via Mathlib's Fourier transform. -/
noncomputable def contSpectralDensity (R : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  FourierTransform.fourier R ξ

/-- Explicit integral formula for `contSpectralDensity`. -/
lemma contSpectralDensity_eq_integral (R : ℝ → ℂ) (ξ : ℝ) :
    contSpectralDensity R ξ =
      ∫ τ : ℝ, Complex.exp (↑(-2 * Real.pi * τ * ξ) * Complex.I) * R τ := by
  unfold contSpectralDensity
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp [smul_eq_mul]

/-- The continuous-time spectral density of an integrable function `R : ℝ → ℂ` is continuous. -/
theorem continuous_contSpectralDensity {R : ℝ → ℂ} (hR : Integrable R volume) :
    Continuous (contSpectralDensity R) := by
  unfold contSpectralDensity
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner hR

/-- Continuous Fejér double integral identity: for continuous `h : ℝ → ℂ` and `T > 0`,
`∫ u in 0..T, ∫ v in 0..T, h (v - u) = ∫ τ in (-T)..T, ((T - |τ| : ℝ) : ℂ) * h τ`. -/
lemma double_intervalIntegral_sub_eq_tent {h : ℝ → ℂ} (hh : Continuous h) {T : ℝ} (hT : 0 < T) :
    ∫ u in (0 : ℝ)..T, ∫ v in (0 : ℝ)..T, h (v - u) =
      ∫ τ in (-T)..T, ((T - |τ| : ℝ) : ℂ) * h τ := by
  have hTT : -T ≤ T := by linarith
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hTT]
  let K : ℝ → ℝ → ℂ := fun u τ ↦ if -u < τ ∧ τ ≤ T - u then h τ else 0
  have hinner : ∀ u ∈ Set.Ioc (0 : ℝ) T,
      ∫ v in (0 : ℝ)..T, h (v - u) = ∫ τ in Set.Ioc (-T) T, K u τ := by
    intro u hu
    rw [intervalIntegral.integral_comp_sub_right h u, zero_sub,
      intervalIntegral.integral_of_le (by linarith)]
    have hsub : Set.Ioc (-u) (T - u) ⊆ Set.Ioc (-T) T := by
      intro τ hτ
      simp only [Set.mem_Ioc] at hu hτ ⊢
      constructor <;> linarith
    have hind :
        ∫ τ in Set.Ioc (-T) T, K u τ =
          ∫ τ in Set.Ioc (-T) T, (Set.Ioc (-u) (T - u)).indicator h τ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
      simp [K, Set.indicator, Set.mem_Ioc]
    rw [hind, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  rw [setIntegral_congr_fun measurableSet_Ioc hinner]
  -- Swap integrals via Fubini on the finite product measure (Ioc 0 T) × (Ioc (-T) T)
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod (volume.restrict (Set.Ioc (-T) T))) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := h) (s := Set.Icc (-T) T) hh.continuousOn
    have hmeas_set : MeasurableSet {p : ℝ × ℝ | -p.1 < p.2 ∧ p.2 ≤ T - p.1} :=
      (isOpen_lt continuous_fst.neg continuous_snd).measurableSet.inter
        (isClosed_le continuous_snd (continuous_const.sub continuous_fst)).measurableSet
    have hK_meas : AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod (volume.restrict (Set.Ioc (-T) T))) := by
      have hind : Function.uncurry K =
          Set.indicator {p : ℝ × ℝ | -p.1 < p.2 ∧ p.2 ≤ T - p.1} (fun p ↦ h p.2) := by
        ext ⟨u, τ⟩; simp [K, Set.indicator]
      rw [hind]
      exact (hh.comp continuous_snd).aestronglyMeasurable.indicator hmeas_set
    have hfin1 : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    have hfin2 : IsFiniteMeasure (volume.restrict (Set.Ioc (-T) T)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    refine Integrable.mono' (integrable_const (max M 0)) hK_meas ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (0 : ℝ) T)).prod
        (volume.restrict (Set.Ioc (-T) T))), p.2 ∈ Set.Ioc (-T) T := by
      rw [ae_iff]
      have hcompl : {p : ℝ × ℝ | ¬ p.2 ∈ Set.Ioc (-T) T} = Set.univ ×ˢ (Set.Ioc (-T) T)ᶜ := by
        ext p; simp
      rw [hcompl, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl,
        Set.compl_inter_self, measure_empty, mul_zero]
    filter_upwards [hae] with p hp
    simp only [Function.uncurry, K]
    split_ifs
    · exact le_trans (hM p.2 ⟨hp.1.le, hp.2⟩) (le_max_left M 0)
    · simp [le_max_right M 0]
  rw [MeasureTheory.integral_integral_swap hK_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
  have hslice :
      ∫ u in Set.Ioc (0 : ℝ) T, K u τ =
        ∫ u in Set.Ioc (0 : ℝ) T, (Set.Ioc (max 0 (-τ)) (min T (T - τ))).indicator (fun _ ↦ h τ) u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    simp only [K, Set.indicator, Set.mem_Ioc, max_lt_iff, le_min_iff]
    simp only [Set.mem_Ioc] at hu
    by_cases hcond : -u < τ ∧ τ ≤ T - u
    · have hcond' : (0 < u ∧ -τ < u) ∧ (u ≤ T ∧ u ≤ T - τ) := by
        constructor <;> constructor <;> linarith
      simp [hcond, hcond']
    · have hcond' : ¬ ((0 < u ∧ -τ < u) ∧ (u ≤ T ∧ u ≤ T - τ)) := by
        intro hc; apply hcond; constructor <;> linarith
      simp [hcond, hcond']
  rw [hslice, setIntegral_indicator measurableSet_Ioc]
  have hsub' : Set.Ioc (max 0 (-τ)) (min T (T - τ)) ⊆ Set.Ioc (0 : ℝ) T := by
    intro u hu
    simp only [Set.mem_Ioc, max_lt_iff, le_min_iff] at hu ⊢
    exact ⟨hu.1.1, hu.2.1⟩
  rw [Set.inter_eq_right.mpr hsub', setIntegral_const, Measure.real, Real.volume_Ioc]
  have hlen : min T (T - τ) - max 0 (-τ) = T - |τ| := by
    rcases le_total 0 τ with hτ0 | hτ0
    · rw [abs_of_nonneg hτ0, min_eq_right (by linarith), max_eq_left (by linarith), sub_zero]
    · rw [abs_of_nonpos hτ0, min_eq_left (by linarith), max_eq_right (by linarith)]
  have hlen_nn : 0 ≤ T - |τ| := by
    simp only [Set.mem_Ioc] at hτ
    have : |τ| ≤ T := abs_le.mpr ⟨hτ.1.le, hτ.2⟩
    linarith
  rw [hlen, ENNReal.toReal_ofReal hlen_nn, Complex.real_smul]

/-- **Continuous-time `L¹` Wiener–Khinchin Theorem (Nonnegativity of Spectral Density):**
For a continuous, integrable, positive-definite autocorrelation `R : ℝ → ℂ`, its spectral density
`S(ξ) = 𝓕 R ξ` is real and nonnegative (`(S ξ).im = 0 ∧ 0 ≤ (S ξ).re`). -/
theorem contSpectralDensity_real_nonneg {R : ℝ → ℂ} (hcont : Continuous R)
    (hint : Integrable R volume) (hpd : IsPositiveDefiniteCont R) (ξ : ℝ) :
    (contSpectralDensity R ξ).im = 0 ∧ 0 ≤ (contSpectralDensity R ξ).re := by
  let h : ℝ → ℂ := fun τ ↦ Complex.exp (↑(-2 * Real.pi * τ * ξ) * Complex.I) * R τ
  have hh_cont : Continuous h := by
    refine (Complex.continuous_exp.comp ?_).mul hcont
    exact (Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const
  -- Step 1: For every T > 0, the double integral ∫_{0..T} ∫_{0..T} h(v - u) dv du is real and ≥ 0
  have hdouble_nonneg : ∀ T : ℝ, 0 < T →
      (∫ u in (0 : ℝ)..T, ∫ v in (0 : ℝ)..T, h (v - u)).im = 0 ∧
      0 ≤ (∫ u in (0 : ℝ)..T, ∫ v in (0 : ℝ)..T, h (v - u)).re := by
    intro T hT
    -- Approximate by uniform Riemann sums on the N × N grid over [0, T]²
    let rsum : ℕ → ℂ := fun N ↦
      (((T / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          h ((j : ℝ) * (T / N) - (i : ℝ) * (T / N))
    have hrsum_nonneg : ∀ N : ℕ, (rsum N).im = 0 ∧ 0 ≤ (rsum N).re := by
      intro N
      by_cases hN : N = 0
      · subst hN; simp [rsum]
      · have hstep : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
        let grid : ℕ → ℝ := fun n ↦ (n : ℝ) * (T / (N : ℝ))
        have hgrid_inj : Set.InjOn grid (Finset.range N : Set ℕ) := by
          intro a _ b _ hab
          exact Nat.cast_injective (mul_right_cancel₀ hstep.ne' hab)
        let s : Finset ℝ := (Finset.range N).image grid
        let c : ℝ → ℂ := fun t ↦ Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I)
        have hsum_eq :
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, h (grid j - grid i) =
              ∑ u ∈ s, ∑ v ∈ s, starRingEnd ℂ (c u) * c v * R (v - u) := by
          rw [Finset.sum_image hgrid_inj]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_image hgrid_inj]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hconj_c : starRingEnd ℂ (c (grid i)) * c (grid j) =
              Complex.exp (↑(-2 * Real.pi * (grid j - grid i) * ξ) * Complex.I) := by
            simp only [c, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
              ← Complex.exp_add]
            congr 1
            push_cast
            ring
          rw [hconj_c]
        have hpd_s := hpd s c
        dsimp only [rsum]
        rw [hsum_eq]
        constructor
        · rw [Complex.im_ofReal_mul, hpd_s.1, mul_zero]
        · rw [Complex.re_ofReal_mul]
          exact mul_nonneg (sq_nonneg _) hpd_s.2
    -- Show rsum N → ∫ u in 0..T, ∫ v in 0..T, h (v - u) using uniform continuity on [0, T]²
    have hrsum_tendsto :
        Tendsto rsum atTop (nhds (∫ u in (0 : ℝ)..T, ∫ v in (0 : ℝ)..T, h (v - u))) := by
      let F : ℝ × ℝ → ℂ := fun p ↦ h (p.2 - p.1)
      have hF_cont : Continuous F := hh_cont.comp (continuous_snd.sub continuous_fst)
      have hK_comp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
        isCompact_Icc.prod isCompact_Icc
      have hF_uc : UniformContinuousOn F (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
        hK_comp.uniformContinuousOn_of_continuous hF_cont.continuousOn
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε' : 0 < ε / (T ^ 2 + 1) := div_pos hε (by positivity)
      rw [Metric.uniformContinuousOn_iff] at hF_uc
      obtain ⟨δ, hδ, hδ_bound⟩ := hF_uc (ε / (T ^ 2 + 1)) hε'
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / δ)
      refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN))
      have hstep_pos : 0 < T / (N : ℝ) := div_pos hT hNpos
      have hstep_lt : T / (N : ℝ) < δ := by
        have h1 : T / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
        rw [div_lt_iff₀ hNpos]
        have h2 := (div_lt_iff₀ hδ).mp h1
        linarith
      let pt : ℕ → ℝ := fun k ↦ (k : ℝ) * (T / (N : ℝ))
      have hpt0 : pt 0 = 0 := by simp [pt]
      have hptN : pt N = T := by simp [pt, mul_div_cancel₀ T hNpos.ne']
      -- Split outer and inner integrals over the N subintervals [pt k, pt (k+1)]
      have houter :
          ∫ u in (0 : ℝ)..T, ∫ v in (0 : ℝ)..T, h (v - u) =
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              ∫ u in pt i..pt (i + 1), ∫ v in pt j..pt (j + 1), h (v - u) := by
        rw [← hpt0, ← hptN, ← intervalIntegral.sum_integral_adjacent_intervals (a := pt)]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hinner_eq : ∀ u : ℝ,
              ∫ v in pt 0..pt N, h (v - u) =
                ∑ j ∈ Finset.range N, ∫ v in pt j..pt (j + 1), h (v - u) := fun u ↦
            (intervalIntegral.sum_integral_adjacent_intervals (a := pt)
              fun j _ ↦ (hh_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _).symm
          simp_rw [hinner_eq]
          rw [intervalIntegral.integral_finsetSum]
          intro j _
          have hcont_u : Continuous (fun u : ℝ ↦ ∫ v in pt j..pt (j + 1), h (v - u)) := by
            have h1 : Continuous (fun u : ℝ ↦ ∫ v in pt j..pt (j + 1), F (u, v)) :=
              intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont _ _
            exact h1
          exact hcont_u.intervalIntegrable _ _
        · intro i _
          have hcont_u : Continuous (fun u : ℝ ↦ ∫ v in pt 0..pt N, h (v - u)) :=
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont _ _
          exact hcont_u.intervalIntegrable _ _
      have hrsum_int :
          rsum N =
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              ∫ _u in pt i..pt (i + 1), ∫ _v in pt j..pt (j + 1), h (pt j - pt i) := by
        dsimp only [rsum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlen : pt (j + 1) - pt j = T / (N : ℝ) := by
          simp only [pt, Nat.cast_add, Nat.cast_one]; ring
        have hlen' : pt (i + 1) - pt i = T / (N : ℝ) := by
          simp only [pt, Nat.cast_add, Nat.cast_one]; ring
        simp only [intervalIntegral.integral_const, hlen, hlen', Complex.real_smul]
        push_cast; ring
      rw [dist_eq_norm, hrsum_int, houter, ← Finset.sum_sub_distrib]
      calc ‖∑ i ∈ Finset.range N,
              ((∑ j ∈ Finset.range N, ∫ _u in pt i..pt (i + 1), ∫ _v in pt j..pt (j + 1), h (pt j - pt i)) -
               (∑ j ∈ Finset.range N, ∫ u in pt i..pt (i + 1), ∫ v in pt j..pt (j + 1), h (v - u)))‖
          ≤ ∑ i ∈ Finset.range N,
              ∑ j ∈ Finset.range N,
                ‖(∫ _u in pt i..pt (i + 1), ∫ _v in pt j..pt (j + 1), h (pt j - pt i)) -
                 (∫ u in pt i..pt (i + 1), ∫ v in pt j..pt (j + 1), h (v - u))‖ := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [← Finset.sum_sub_distrib]
            exact norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range N, ∑ _j ∈ Finset.range N,
              (ε / (T ^ 2 + 1)) * (T / (N : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_range] at hi hj
            have hpt_le : ∀ k : ℕ, pt k ≤ pt (k + 1) := fun k ↦ by
              simp only [pt, Nat.cast_add, Nat.cast_one]; linarith
            have hpt_mem : ∀ k : ℕ, k ≤ N → pt k ∈ Set.Icc (0 : ℝ) T := fun k hk ↦ by
              refine ⟨by positivity, ?_⟩
              calc pt k = (k : ℝ) * (T / (N : ℝ)) := rfl
                _ ≤ (N : ℝ) * (T / (N : ℝ)) := by gcongr
                _ = T := mul_div_cancel₀ T hNpos.ne'
            have hsub_u :
                (∫ _u in pt i..pt (i + 1), ∫ _v in pt j..pt (j + 1), h (pt j - pt i)) -
                (∫ u in pt i..pt (i + 1), ∫ v in pt j..pt (j + 1), h (v - u)) =
                ∫ u in pt i..pt (i + 1),
                  ∫ v in pt j..pt (j + 1), (h (pt j - pt i) - h (v - u)) := by
              rw [← intervalIntegral.integral_sub
                (intervalIntegrable_const)
                ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont _ _).intervalIntegrable _ _)]
              refine intervalIntegral.integral_congr fun u _ ↦ ?_
              have hint_v : IntervalIntegrable (fun v : ℝ ↦ h (v - u)) volume (pt j) (pt (j + 1)) :=
                (hh_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
              exact (intervalIntegral.integral_sub intervalIntegrable_const hint_v).symm
            rw [hsub_u]
            have hlen_i : |pt (i + 1) - pt i| = T / (N : ℝ) := by
              have : pt (i + 1) - pt i = T / (N : ℝ) := by
                simp only [pt, Nat.cast_add, Nat.cast_one]; ring
              rw [this, abs_of_pos hstep_pos]
            have hlen_j : |pt (j + 1) - pt j| = T / (N : ℝ) := by
              have : pt (j + 1) - pt j = T / (N : ℝ) := by
                simp only [pt, Nat.cast_add, Nat.cast_one]; ring
              rw [this, abs_of_pos hstep_pos]
            have hinner_bd : ∀ u ∈ Set.uIoc (pt i) (pt (i + 1)),
                ‖∫ v in pt j..pt (j + 1), (h (pt j - pt i) - h (v - u))‖ ≤
                  (ε / (T ^ 2 + 1)) * (T / (N : ℝ)) := by
              intro u hu
              rw [Set.uIoc_of_le (hpt_le i)] at hu
              have hu_mem : u ∈ Set.Icc (0 : ℝ) T :=
                ⟨le_trans (hpt_mem i hi.le).1 hu.1.le, le_trans hu.2 (hpt_mem (i + 1) hi).2⟩
              calc ‖∫ v in pt j..pt (j + 1), (h (pt j - pt i) - h (v - u))‖
                  ≤ (ε / (T ^ 2 + 1)) * |pt (j + 1) - pt j| := by
                    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ ?_
                    rw [Set.uIoc_of_le (hpt_le j)] at hv
                    have hv_mem : v ∈ Set.Icc (0 : ℝ) T :=
                      ⟨le_trans (hpt_mem j hj.le).1 hv.1.le, le_trans hv.2 (hpt_mem (j + 1) hj).2⟩
                    have hdist : dist (pt i, pt j) (u, v) < δ := by
                      rw [Prod.dist_eq, max_lt_iff]
                      constructor
                      · rw [Real.dist_eq, abs_lt]
                        have hlen : pt (i + 1) - pt i = T / (N : ℝ) := by
                          simp only [pt, Nat.cast_add, Nat.cast_one]; ring
                        constructor <;> linarith [hu.1, hu.2]
                      · rw [Real.dist_eq, abs_lt]
                        have hlen : pt (j + 1) - pt j = T / (N : ℝ) := by
                          simp only [pt, Nat.cast_add, Nat.cast_one]; ring
                        constructor <;> linarith [hv.1, hv.2]
                    have hbd := hδ_bound (pt i, pt j) ⟨hpt_mem i hi.le, hpt_mem j hj.le⟩
                      (u, v) ⟨hu_mem, hv_mem⟩ hdist
                    rw [dist_eq_norm] at hbd
                    exact hbd.le
                _ = (ε / (T ^ 2 + 1)) * (T / (N : ℝ)) := by rw [hlen_j]
            calc ‖∫ u in pt i..pt (i + 1),
                    ∫ v in pt j..pt (j + 1), (h (pt j - pt i) - h (v - u))‖
                ≤ ((ε / (T ^ 2 + 1)) * (T / (N : ℝ))) * |pt (i + 1) - pt i| :=
                  intervalIntegral.norm_integral_le_of_norm_le_const hinner_bd
              _ = (ε / (T ^ 2 + 1)) * (T / (N : ℝ)) ^ 2 := by rw [hlen_i]; ring
        _ = (ε / (T ^ 2 + 1)) * T ^ 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hNpos.ne']
        _ < ε := by
            have hT1 : 0 < T ^ 2 + 1 := by positivity
            rw [div_mul_eq_mul_div, div_lt_iff₀ hT1]
            nlinarith
    constructor
    · have him := Complex.continuous_im.continuousAt.tendsto.comp hrsum_tendsto
      rw [Function.comp_def] at him
      simp_rw [show ∀ N, (rsum N).im = 0 from fun N ↦ (hrsum_nonneg N).1] at him
      exact tendsto_nhds_unique him tendsto_const_nhds
    · have hre := Complex.continuous_re.continuousAt.tendsto.comp hrsum_tendsto
      exact ge_of_tendsto' hre fun N ↦ (hrsum_nonneg N).2
  -- Step 2: Divide by T > 0 and pass to T → ∞ via dominated convergence
  have hfejer_nonneg : ∀ T : ℝ, 0 < T →
      (((T⁻¹ : ℝ) : ℂ) * ∫ τ in (-T)..T, ((T - |τ| : ℝ) : ℂ) * h τ).im = 0 ∧
      0 ≤ (((T⁻¹ : ℝ) : ℂ) * ∫ τ in (-T)..T, ((T - |τ| : ℝ) : ℂ) * h τ).re := by
    intro T hT
    rw [← double_intervalIntegral_sub_eq_tent hh_cont hT]
    obtain ⟨him, hre⟩ := hdouble_nonneg T hT
    exact ⟨by rw [Complex.im_ofReal_mul, him, mul_zero],
      by rw [Complex.re_ofReal_mul]; exact mul_nonneg (inv_nonneg.mpr hT.le) hre⟩
  let g : ℕ → ℝ → ℂ := fun n τ ↦
    if |τ| ≤ (n + 1 : ℝ) then ((1 - |τ| / (n + 1 : ℝ) : ℝ) : ℂ) * h τ else 0
  have hg_eq : ∀ n : ℕ,
      ∫ τ : ℝ, g n τ =
        ((((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) *
          ∫ τ in (-(n + 1 : ℝ))..(n + 1 : ℝ), (((n + 1 : ℝ) - |τ| : ℝ) : ℂ) * h τ) := by
    intro n
    set T : ℝ := (n + 1 : ℝ)
    have hT : 0 < T := by positivity
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul,
      ← integral_indicator measurableSet_Ioc]
    have hcongr : g n =ᵐ[volume]
        (Set.Ioc (-T) T).indicator (fun τ ↦ (((T⁻¹ : ℝ) : ℂ) * (((T - |τ| : ℝ) : ℂ) * h τ))) := by
      have hne : ∀ᵐ τ : ℝ ∂volume, τ ≠ -T := by
        rw [ae_iff]; simp
      filter_upwards [hne] with τ hτ
      simp only [g, Set.indicator, Set.mem_Ioc]
      by_cases hle : |τ| ≤ T
      · have hmem : -T < τ ∧ τ ≤ T := by
          rw [abs_le] at hle
          exact ⟨lt_of_le_of_ne hle.1 (Ne.symm hτ), hle.2⟩
        have hle' : |τ| ≤ (n : ℝ) + 1 := hle
        simp only [hle', ↓reduceIte, hmem, and_self]
        have hcoef : ((1 - |τ| / T : ℝ) : ℂ) = ((T⁻¹ : ℝ) : ℂ) * ((T - |τ| : ℝ) : ℂ) := by
          have hr : 1 - |τ| / T = T⁻¹ * (T - |τ|) := by field_simp [hT.ne']
          rw [hr]; push_cast; rfl
        change ((1 - |τ| / T : ℝ) : ℂ) * h τ = ((T⁻¹ : ℝ) : ℂ) * (((T - |τ| : ℝ) : ℂ) * h τ)
        rw [hcoef, mul_assoc]
      · have hnot : ¬ (-T < τ ∧ τ ≤ T) := by
          intro hm; apply hle; rw [abs_le]; exact ⟨hm.1.le, hm.2⟩
        have hle' : ¬ |τ| ≤ (n : ℝ) + 1 := hle
        simp [hle', hnot]
    exact integral_congr_ae hcongr
  have hg_tendsto : Tendsto (fun n ↦ ∫ τ : ℝ, g n τ) atTop (nhds (contSpectralDensity R ξ)) := by
    rw [contSpectralDensity_eq_integral]
    refine tendsto_integral_of_dominated_convergence (fun τ ↦ ‖R τ‖) ?_ hint.norm ?_ ?_
    · intro n
      have hmeas : MeasurableSet {τ : ℝ | |τ| ≤ (n + 1 : ℝ)} :=
        (isClosed_le continuous_abs continuous_const).measurableSet
      have hcont_body : Continuous (fun τ : ℝ ↦ ((1 - |τ| / (n + 1 : ℝ) : ℝ) : ℂ) * h τ) :=
        (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const _))).mul hh_cont
      have hgn : g n = Set.indicator {τ : ℝ | |τ| ≤ (n + 1 : ℝ)}
          (fun τ : ℝ ↦ ((1 - |τ| / (n + 1 : ℝ) : ℝ) : ℂ) * h τ) := by
        ext τ; simp [g, Set.indicator]
      rw [hgn]
      exact hcont_body.aestronglyMeasurable.indicator hmeas
    · intro n
      refine Filter.Eventually.of_forall fun τ ↦ ?_
      dsimp only [g]
      split_ifs with hle
      · have hTpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hdiv_le : |τ| / (n + 1 : ℝ) ≤ 1 := (div_le_one hTpos).mpr hle
        have hdiv_nn : 0 ≤ |τ| / (n + 1 : ℝ) := by positivity
        have hexp_norm : ‖Complex.exp (↑(-2 * Real.pi * τ * ξ) * Complex.I)‖ = 1 :=
          Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, norm_mul, hexp_norm, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hdiv_le)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      · simp [norm_nonneg]
    · refine Filter.Eventually.of_forall fun τ ↦ ?_
      have hlim : Tendsto (fun n : ℕ ↦ ((1 - |τ| / ((n : ℝ) + 1) : ℝ) : ℂ) * h τ)
          atTop (nhds (1 * h τ)) := by
        have hd : Tendsto (fun n : ℕ ↦ |τ| / ((n : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hs : Tendsto (fun n : ℕ ↦ 1 - |τ| / ((n : ℝ) + 1)) atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub hd
        rw [sub_zero] at hs
        have hC : Tendsto (fun n : ℕ ↦ ((1 - |τ| / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (nhds 1) := by
          simpa only [Function.comp_def, Complex.ofReal_one] using
            Complex.continuous_ofReal.continuousAt.tendsto.comp hs
        exact hC.mul_const (h τ)
      rw [one_mul] at hlim
      refine hlim.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |τ|
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : |τ| ≤ (n + 1 : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      simp [g, hle]
  constructor
  · have him := Complex.continuous_im.continuousAt.tendsto.comp hg_tendsto
    rw [Function.comp_def] at him
    have hzero : ∀ n, (∫ τ : ℝ, g n τ).im = 0 := fun n ↦ by
      rw [hg_eq n]; exact (hfejer_nonneg (n + 1 : ℝ) (by positivity)).1
    simp_rw [hzero] at him
    exact tendsto_nhds_unique him tendsto_const_nhds
  · have hre := Complex.continuous_re.continuousAt.tendsto.comp hg_tendsto
    exact ge_of_tendsto' hre fun n ↦ by
      dsimp only [Function.comp_def]
      rw [hg_eq n]; exact (hfejer_nonneg (n + 1 : ℝ) (by positivity)).2

/-- **Continuous-time `L¹` Wiener–Khinchin Inversion Theorem (§2 of Khinchin 1934):**
If `R : ℝ → ℂ` is continuous and integrable with integrable spectral density `S = contSpectralDensity R`,
then `R(τ) = ∫_ℝ e^{2π i τ ξ} S(ξ) dξ` for all `τ ∈ ℝ`. -/
theorem wiener_khinchin_cont_l1 {R : ℝ → ℂ} (hcont : Continuous R)
    (hint : Integrable R volume) (hS_int : Integrable (contSpectralDensity R) volume) (τ : ℝ) :
    R τ = ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * τ * ξ) * Complex.I) * contSpectralDensity R ξ := by
  have hinv := congr_fun (hcont.fourierInv_fourier_eq hint hS_int) τ
  rw [← hinv, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [smul_eq_mul, contSpectralDensity]
  congr 2
  push_cast
  ring

end SovietLean.Khinchin1934
