## Background

Following A. N. Kolmogorov's 1933 axiomatization of probability theory and Norbert Wiener's 1930
*Generalized Harmonic Analysis*, A. Ya. Khinchin introduced the second-order (wide-sense)
correlation theory of stationary stochastic processes in his 1934 *Mathematische Annalen* paper
*Korrelationstheorie der stationären stochastischen Prozesse* (later summarized in Russian in
*Uspekhi Mat. Nauk* 5 (1938), 42–51).

Earlier ergodic theory—including von Neumann's mean ergodic theorem (1932) and Birkhoff's pointwise
ergodic theorem (1931)—studied strictly stationary measure-preserving flows. Khinchin observed that
many of the deepest statistical and spectral phenomena of stationary time series depend only on
second moments: invariance of the two-point correlation
$R(\tau) = \mathbb{E}[\overline{X(t)} X(t + \tau)]$ under time shifts. This insight created modern
stationary time-series analysis, spectral estimation, and Wiener–Kolmogorov prediction theory.

## What the paper does

Khinchin defines a (wide-sense) stationary stochastic process $X(t)$ of finite second moment by the
condition that its autocorrelation function
$$R(\tau) = \mathbb{E}[\overline{X(t)} X(t + \tau)]$$
depends only on the lag $\tau$ (rather than $t$). From this single hypothesis he develops three
interlocking pillars:

1. **Autocorrelation structure and positive-definiteness (§1).** Because
   $\sum_{i,j} \overline{c_i} c_j R(t_j - t_i) = \mathbb{E}\bigl|\sum_i c_i X(t_i)\bigr|^2 \ge 0$,
   the autocorrelation $R$ is **positive-definite** (in the sense of Herglotz and Bochner),
   Hermitian ($R(-\tau) = \overline{R(\tau)}$, hence even for real processes), nonnegative at
   $\tau = 0$, and bounded by $|R(\tau)| \le R(0)$.
2. **Spectral representation — Wiener–Khinchin / Herglotz–Khinchin theorem (Theorem 1 / §2).**
   A sequence $R : \mathbb{Z} \to \mathbb{C}$ is positive-definite if and only if there exists a
   unique finite nonnegative Borel measure $\nu$ on the circle $\mathbb{T} = \mathbb{R}/\mathbb{Z}$
   (equivalently a bounded nondecreasing spectral distribution function on $[0, 1]$) such that
   $$R(k) = \int_{\mathbb{T}} e^{2\pi i k \theta}\, d\nu(\theta) \qquad (k \in \mathbb{Z}).$$
   When $R \in \ell^1(\mathbb{Z})$, $\nu$ is absolutely continuous with continuous, nonnegative,
   $1$-periodic spectral density $S(\theta) = \sum_{k \in \mathbb{Z}} R(k) e^{-2\pi i k \theta}$
   satisfying $R(k) = \int_0^1 S(\theta) e^{2\pi i k \theta}\, d\theta$. In continuous time
   ($\tau \in \mathbb{R}$), when $R$ is continuous, integrable, and positive-definite, its Fourier
   transform $S(\xi) = \int_{\mathbb{R}} e^{-2\pi i \tau \xi} R(\tau)\, d\tau$ is continuous,
   real-valued, and nonnegative, with inversion
   $R(\tau) = \int_{\mathbb{R}} e^{2\pi i \tau \xi} S(\xi)\, d\xi$ whenever $S \in L^1(\mathbb{R})$.
3. **$L^2$ Mean Ergodic Theorem and Ergodicity Criterion (Theorem 2 / §3).** The Cesàro time
   averages $A_N = \frac{1}{N} \sum_{k=0}^{N-1} X_k$ converge in $L^2$ to a limit $\bar{X}$ whose
   second moment equals the spectral mass at zero frequency: $\|\bar{X}\|^2 = \nu(\{0\})$.
   Furthermore, $\frac{1}{N}\sum_{k=0}^{N-1} R(k) \to \nu(\{0\})$, yielding Khinchin's ergodicity
   criterion:
   $$A_N \xrightarrow{L^2} 0 \iff \nu(\{0\}) = 0 \iff \frac{1}{N}\sum_{k=0}^{N-1} R(k) \to 0.$$
   In particular, asymptotic decorrelation $R(n) \to 0$ as $n \to \infty$ suffices for the $L^2$
   law of large numbers $A_N \to 0$.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| Hermitian symmetry $R(-k) = \overline{R(k)}$ | `IsPositiveDefinite.hermitian`, `WideSenseStationary.autocorr_hermitian` | proved |
| Cauchy–Schwarz bound $\|R(k)\| \le R(0)$ | `IsPositiveDefinite.norm_le`, `WideSenseStationary.norm_autocorr_le` | proved |
| Positive-definiteness of stationary autocorrelation (§1) | `WideSenseStationary.autocorr_isPositiveDefinite` | proved |
| Even symmetry for real-valued autocorrelations | `WideSenseStationary.autocorr_even_of_real` | proved |
| Probability-space realization in $L^2(\Omega, \mu)$ | `SquareIntegrableStationary.toWideSenseStationary`, `SquareIntegrableStationary.autocorr_eq` | proved |
| Discrete $\ell^1$ spectral density continuity & $1$-periodicity | `continuous_spectralDensity`, `spectralDensityReal_periodic` | proved |
| Nonnegativity of discrete $\ell^1$ spectral density via Fejér sums | `tendsto_fejerPoly_spectralDensity`, `spectralDensity_real_nonneg` | proved |
| Discrete $\ell^1$ Wiener–Khinchin inversion on $\mathbb{T}$ and $[0, 1]$ | `wiener_khinchin_l1_circle`, `wiener_khinchin_l1_interval` | proved |
| Converse: finite Borel measure $\implies$ positive-definite | `isPositiveDefinite_of_spectralMeasure` | proved |
| Uniqueness of the spectral measure on $\mathbb{T}$ | `spectralMeasure_unique` | proved |
| Herglotz–Khinchin spectral representation theorem (Theorem 1) | `herglotz_khinchin_representation`, `WideSenseStationary.existsUnique_spectralMeasure` | proved |
| Total spectral mass $\nu(\mathbb{T}) = R(0)$ and real-case symmetry | `spectralMeasure_univ`, `spectralMeasure_map_neg_eq_self` | proved |
| Spectral isometry $\|\sum c_i X_i\|^2 = \int \|\sum c_j e^{2\pi i j x}\|^2\, d\nu$ | `WideSenseStationary.norm_sum_sq_eq_integral` | proved |
| Variance identity and spectral norm for Cesàro averages $A_N$ | `WideSenseStationary.norm_cesaroAvg_sq_eq_sum`, `norm_cesaroAvg_sq_eq_integral` | proved |
| Cesàro mean of autocorrelation $\frac{1}{N}\sum_{k<N} R(k) \to \nu(\{0\})$ | `WideSenseStationary.tendsto_cesaroAvg_autocorr` | proved |
| Khinchin's $L^2$ Mean Ergodic Theorem (Theorem 2 / §3) | `WideSenseStationary.mean_ergodic_theorem` | proved |
| Khinchin's Ergodicity Criteria ($A_N \to 0 \iff \nu(\{0\}) = 0 \iff \frac{1}{N}\sum R(k) \to 0$) | `WideSenseStationary.mean_ergodic_zero_iff_measure_zero`, `mean_ergodic_zero_iff_cesaro_autocorr` | proved |
| Decay corollary ($R(n) \to 0 \implies A_N \to 0$ in $L^2$) | `WideSenseStationary.mean_ergodic_zero_of_autocorr_tendsto_zero` | proved |
| Continuous-time stationary autocorrelation positive-definiteness (§1) | `ContinuousWideSenseStationary.autocorr_isPositiveDefiniteCont` | proved |
| Continuous-time $L^1$ Wiener–Khinchin theorem (§2) | `continuous_contSpectralDensity`, `contSpectralDensity_real_nonneg`, `wiener_khinchin_cont_l1` | proved |

## How the formal statements match the paper

- **Hilbert-space and $L^2(\mu)$ formulations.** A discrete-time wide-sense stationary process is
  modeled abstractly as `WideSenseStationary H` for any complex inner product space `H`
  (`inner ℂ (process n) (process (n + k)) = inner ℂ (process 0) (process k)`), matching
  Mathlib's conjugate-linear-in-first-argument inner product convention so that
  `⟪X i, X j⟫_ℂ = R(j - i)` and `∑_{i,j} conj(c_i) c_j R(j - i) = ‖∑ c_i X_i‖²`. For concrete
  probability spaces `(Ω, μ)`, `SquareIntegrableStationary μ` packages `L²(μ)` random variables
  and embeds canonically into `WideSenseStationary (Lp ℂ 2 μ)`.
- **Full Herglotz–Khinchin proof without $\ell^1$ assumptions.** Given any positive-definite
  sequence `R : ℤ → ℂ` with `(R 0).re > 0` (the case `R 0 = 0` gives `ν = 0` by Cauchy–Schwarz),
  the Fejér trigonometric polynomials
  $F_N(x) = \frac{1}{N}\sum_{i,j<N} R(j-i) e^{-2\pi i (j-i) x}$ are continuous, real, and
  nonnegative by positive-definiteness, with exact Haar Fourier coefficients
  $(1 - |k|/N) R(k)$ for $|k| < N$. Normalizing by $R(0)$ yields a sequence of Borel probability
  measures on the compact group `AddCircle (1 : ℝ)`. Weak compactness of
  `ProbabilityMeasure (AddCircle 1)` (Mathlib's Prokhorov compactness instance) yields a weak
  cluster point `P_lim` via `IsCompact.exists_mapClusterPt`, whose rescaling
  `ν = ENNReal.ofReal (R 0).re • P_lim` satisfies `∫ fourier k ∂ν = R k` for all `k : ℤ`.
  Uniqueness (`spectralMeasure_unique`) follows from density of trigonometric polynomials
  (`span_fourier_closure_eq_top`) and `FiniteMeasure.ext_of_forall_integral_eq`.
- **Spectral proof of Khinchin's $L^2$ Mean Ergodic Theorem.** Using the spectral isometry
  `‖A_N - A_M‖² = ∫ |D_N(x) - D_M(x)|² dν(x)` for the normalized Dirichlet kernel
  $D_N(x) = \frac{1}{N}\sum_{k=0}^{N-1} e^{2\pi i k x}$, pointwise convergence
  $D_N(x) \to \mathbf{1}_{\{0\}}(x)$ and dominated convergence imply that `A_N` is Cauchy in the
  complete Hilbert space `H`, hence converges to a limit `Xbar` with `‖Xbar‖² = ν({0})`. The same
  dominated convergence argument gives $\frac{1}{N}\sum_{k<N} R(k) = \int D_N\, d\nu \to \nu(\{0\})$,
  immediately yielding both forms of Khinchin's ergodicity criterion and the decay corollary.
- **Continuous-time $L^1$ Wiener–Khinchin theorem.** For continuous, integrable, positive-definite
  `R : ℝ → ℂ`, nonnegativity of the Fourier transform `contSpectralDensity R ξ = 𝓕 R ξ` is proved
  directly via the continuous Fejér double integral
  $\frac{1}{T}\int_0^T\int_0^T e^{-2\pi i (v-u)\xi} R(v-u)\, dv\, du = \int_{-T}^T (1 - |\tau|/T) e^{-2\pi i \tau \xi} R(\tau)\, d\tau$,
  using uniform Riemann sums on $[0, T]^2$ (nonnegative by `IsPositiveDefiniteCont R`), Fubini's
  theorem, and dominated convergence as $T \to \infty$. Inversion then follows from Mathlib's
  `Continuous.fourierInv_fourier_eq`.

## To check

- Exact section, page, and theorem numbering in the 1934 *Mathematische Annalen* paper
  (vol. 109, pp. 604–615) and its 1938 *Uspekhi Mat. Nauk* exposition (vol. 5, pp. 42–51) against
  scans of the originals.
- Whether a published English translation of the 1934 paper exists (e.g., in an anthology of
  classic papers on stochastic processes) to record in `existing_translations`.
- Full continuous-time Bochner–Khinchin theorem (existence and uniqueness of a finite spectral
  measure on $\mathbb{R}$ for every continuous positive-definite $R : \mathbb{R} \to \mathbb{C}$
  without $L^1$ integrability) as a future extension.
