## Background

In January 1933, at the age of twenty-four, Vladimir Aleksandrovich Kotelnikov (1908–2005)
submitted a report to the First All-Union Congress on Questions of the Technical Reconstruction
of Communications and the Development of the Weak-Current Industry in Moscow titled
*On the transmission capacity of the "ether" and wire in electrocommunications*
(«О пропускной способности «эфира» и проволоки в электросвязи»). Although the congress itself
was postponed, the proceedings volume was printed in 1933 in a small run and circulated among
Soviet radio and electrical engineers.

Building on classical interpolation ideas (E. T. Whittaker's 1915 cardinal series and J. M.
Whittaker's 1929 interpolation theory) and motivated directly by Harry Nyquist's 1928 telegraphy
work and practical problems of radio transmission, Kotelnikov gave the first explicit
statement and proof in communications engineering of the **sampling theorem for band-limited
signals** (independently rediscovered and popularized in the West by Claude Shannon in 1949,
and today known as the **Whittaker–Kotelnikov–Shannon sampling theorem**). Its central message
is that a continuous-time signal containing no frequencies above $B$ hertz carries at most
$2B$ independent degrees of freedom per second: its values at the uniform grid $t_n = n/(2B)$
determine the signal everywhere on $\mathbb{R}$ via the cardinal series
$$f(t) = \sum_{n = -\infty}^{\infty} f\!\left(\frac{n}{2B}\right) \operatorname{sinc}(2Bt - n),
\qquad \operatorname{sinc}(x) = \frac{\sin(\pi x)}{\pi x}.$$
The paper was later reprinted in *Uspekhi Fizicheskikh Nauk* **176** (2006), no. 7, 762–770,
and translated into English by V. E. Katsnelson in *Modern Sampling Theory* (Birkhäuser, 2001).

## What the paper does

1. **Finite-duration Fourier analysis and band-limited signals.** Kotelnikov first analyzes
   periodic and finite-duration signals of maximum frequency $B$ (Theorem I) and then passes
   to non-periodic continuous-time signals on $(-\infty, \infty)$ whose Fourier spectrum
   vanishes outside $[-B, B]$.
2. **The Sampling Theorem (Theorem II).** Kotelnikov proves that any function $f(t)$ whose
   spectrum contains no frequencies exceeding $B$ is uniquely determined by its discrete values
   $f(n / (2B))$ taken at spacing $\Delta t = 1/(2B)$ and is reconstructed continuously by the
   cardinal expansion $\sum_{n = -\infty}^{\infty} f(n / (2B)) \frac{\sin(\pi (2Bt - n))}{\pi(2Bt - n)}$.
3. **Energy / channel capacity and transmission consequences.** Using the orthogonality of the
   cardinal functions $\operatorname{sinc}(2Bt - n)$ and frequency-band partitioning, Kotelnikov
   derives the discrete-to-spectral energy correspondence, discusses modulation, filtering, and
   bandpass sampling, and establishes $2B$ samples per second as the sharp transmission capacity
   barrier for a channel of bandwidth $B$.

## What the Lean file proves

`SovietLean/Analysis/Kotelnikov1933Sampling.lean` formalizes Kotelnikov's sampling theorem and
its harmonic-analytic companions in full $L^2((-B, B]; \mathbb{C})$ generality (no smoothness
assumptions on the spectrum $F$ beyond square-integrability):

| Paper / Topic | Lean | Status |
|---|---|---|
| Normalized cardinal sine $\operatorname{sinc}(x) = \sin(\pi x)/(\pi x)$: parity, integer Kronecker delta, $|\operatorname{sinc}(x)| \le 1$, continuity | `sinc`, `sinc_zero`, `sinc_of_ne_zero`, `sinc_neg`, `sinc_int`, `abs_sinc_le_one`, `continuous_sinc` | def / proved |
| Exact inverse Fourier integral $\frac{1}{2B}\int_{-B}^{B} e^{2\pi i \omega t}\,d\omega = \operatorname{sinc}(2Bt)$ and shifted basis $\varphi_n(t) = \operatorname{sinc}(2Bt - n)$ | `intervalIntegral_exp_eq_sinc`, `kotelnikovBasis`, `continuous_kotelnikovBasis`, `kotelnikovBasis_sample`, `intervalIntegral_exp_shifted_eq_kotelnikovBasis` | def / proved |
| Band-limited signal $f(t) = \int_{-B}^{B} F(\omega) e^{2\pi i \omega t}\,d\omega$, linearity, and identification of samples $f(n/(2B))$ with Fourier coefficients on $[-B, B]$ | `bandlimitedSignal`, `bandlimitedSignal_zero`, `bandlimitedSignal_smul`, `bandlimitedSignal_add`, `bandlimitedSignal_sub`, `kotelnikovBasis_eq_bandlimitedSignal`, `bandlimitedSignal_sample_eq_fourierCoeffOn` | def / proved |
| Paley–Wiener $L^\infty$ bound $\|f(t)\| \le \sqrt{2B}\,\|F\|_{L^2([-B, B])}$ | `norm_bandlimitedSignal_sq_le`, `norm_bandlimitedSignal_le` | proved |
| Kotelnikov's Sampling Theorem (1933, Theorem II): unconditional `HasSum`, `tsum`, and real-part cardinal expansion | `kotelnikov_sampling_hasSum`, `kotelnikov_sampling_tsum`, `kotelnikov_sampling_re_hasSum` | proved |
| Kotelnikov–Parseval energy identity $\frac{1}{2B}\sum |f(n/(2B))|^2 = \int_{-B}^{B} |F(\omega)|^2\,d\omega$ and polarized inner-product identity | `kotelnikov_parseval_hasSum`, `kotelnikov_parseval`, `kotelnikov_parseval_inner` | proved |
| Sharp quantitative truncation error bound, uniform unconditional convergence, uniform convergence of symmetric sums $\sum_{n=-N}^{N}$ on $\mathbb{R}$, continuity, and uniqueness | `kotelnikov_truncation_error_sq_le`, `kotelnikov_sampling_uniform_finset`, `kotelnikov_sampling_tendstoUniformly`, `continuous_bandlimitedSignal`, `kotelnikov_uniqueness`, `kotelnikov_eq_of_samples_eq` | proved |
| Spectral basis orthogonality, cardinal reproducing kernel $\sum \operatorname{sinc}(x-n)\operatorname{sinc}(y-n) = \operatorname{sinc}(x-y)$, unit-energy identity $\sum \operatorname{sinc}(x-n)^2 = 1$, and discrete orthonormality | `kotelnikov_spectral_basis_orthogonality`, `sinc_reproducing_kernel`, `hasSum_sinc_sq`, `tsum_sinc_sq`, `kotelnikovBasis_reproducing_kernel`, `kotelnikovBasis_discrete_orthonormal` | proved |
| Critical-rate boundary vanishing ($\sin(2\pi B t)$ at $k/(2B)$) and strict sub-Nyquist non-uniqueness in $PW_B$ for every $0 < f_s < 2B$ | `critical_rate_boundary_vanishing`, `sub_nyquist_sinusoid_vanishing`, `sub_nyquist_bandlimited_nonuniqueness` | proved |
| Frequency aliasing / baseband folding modulo $2B$ for complex exponentials, cosines, and sines | `aliasing_exp_shift`, `aliasing_cos_shift`, `aliasing_sin_shift`, `foldedFreq`, `foldedFreq_mem_Icc`, `aliasing_folding_exp`, `exists_aliased_frequency` | def / proved |

## How the formal statements match the paper

- **Paley–Wiener $L^2$ formulation.** Kotelnikov's 1933 paper works informally with Fourier
  integrals and series of signals whose frequency content vanishes outside $[-B, B]$. The Lean
  formalization models this rigorously as the image of $L^2((-B, B]; \mathbb{C})$ under the
  inverse Fourier integral
  `bandlimitedSignal B F t = ∫ ω in (-B)..B, F ω * Complex.exp (2 * π * I * ω * t)`.
- **Proof via `AddCircle (2 * B)` Hilbert-basis duality.** Lifting both $F$ and the modulation
  kernel $\omega \mapsto e^{-2\pi i \omega t}$ from $(-B, B]$ to the circle
  `AddCircle (2 * B)` equipped with normalized Haar measure `AddCircle.haarAddCircle`, we obtain
  `inner ℂ e_t F_lp = (1 / (2 * B)) * bandlimitedSignal B F t`. Applying Mathlib's Hilbert-basis
  Parseval expansion `HilbertBasis.hasSum_inner_mul_inner` to `fourierBasis (T := 2 * B)` yields:
  - **Unconditional pointwise reconstruction (`kotelnikov_sampling_hasSum`)** directly, because
    `inner ℂ (fourierBasis (-n)) F_lp = (1 / (2 * B)) * f(n / (2 * B))` and
    `inner ℂ e_t (fourierBasis (-n)) = sinc (2 * B * t - n)`.
  - **Sharp uniform convergence on all of $\mathbb{R}$ (`kotelnikov_truncation_error_sq_le`,
    `kotelnikov_sampling_tendstoUniformly`)** via Cauchy–Schwarz against the unit-norm vector
    `e_t` ($\|e_t\|_{L^2(\mathbb{T})} = 1$ independently of $t$) and Pythagorean orthogonality
    of finite Fourier projections $P_s F$, immediately implying continuity of every band-limited
    signal (`continuous_bandlimitedSignal`).
  - **Strict optimality of the Kotelnikov rate $2B$ inside $PW_B$
    (`sub_nyquist_bandlimited_nonuniqueness`)**: rather than exhibiting only an infinite-energy
    pure sine wave, for any $0 < f_s < 2B$ we explicitly construct a bounded step-function
    spectrum $F \in L^2((-B, B]; \mathbb{C})$ supported on
    $[\pm f_s/2 - \delta, \pm f_s/2 + \delta] \subset [-B, B]$ (with
    $\delta = \min(f_s/2, B - f_s/2) > 0$), whose band-limited signal
    $f(t) = \operatorname{sinc}(2\delta t)\sin(\pi f_s t)$ vanishes at every sample $k / f_s$
    yet is strictly nonzero at $t = 1 / (2 f_s)$.

## To check

- Exact theorem and section numbering in the original 1933 Moscow printing (versus the 2006
  *Uspekhi Fizicheskikh Nauk* **176**(7) reprint and Katsnelson's 2001 English translation).
