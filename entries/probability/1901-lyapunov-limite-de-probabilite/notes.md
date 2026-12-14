## Background

Aleksandr Mikhailovich Lyapunov (1857–1918), a student of P. L. Chebyshev at St Petersburg
University and later professor in Kharkov and academician in St Petersburg, is celebrated both
for his theory of stability of motion and for putting the Central Limit Theorem on a modern
analytic footing.

Chebyshev (1887) had sketched a proof of the Central Limit Theorem for independent, non-identically
distributed variables using the method of moments, assuming uniform bounds on all moments; Markov
(1898) filled in the missing lower-growth hypothesis $n / (a_1 + \cdots + a_n) = O(1)$ and repaired
the proof. In 1900 (*Bulletin de l'Académie Impériale des Sciences de St.-Pétersbourg*, vol. 13),
Lyapunov introduced the method of characteristic functions combined with Gaussian smoothing
($e^{-\kappa^2 t^2}$) to bypass the method of moments altogether and require only a finite
$(2+\delta)$-th moment. After announcing an improvement in a *Comptes rendus* note of 21 January
1901, he presented this 24-page memoir to the St Petersburg Academy on 25 April 1901, giving the
definitive "Lyapunov condition" for the Central Limit Theorem.

## What the paper does

Let $x_1, x_2, \ldots$ be independent real random variables with expectations $\alpha_i$, variances
$a_i = \mathbb{E}[(x_i - \alpha_i)^2]$, and $(2+\delta)$-th central absolute moments
$d_i = \mathbb{E}[|x_i - \alpha_i|^{2+\delta}]$ ($\delta > 0$). Put $A = a_1 + \cdots + a_n$ and
$D = d_1 + \cdots + d_n$.

1. **§1 (pp. 1–3): Lyapunov's moment inequality.** For positive numbers $x', x'', \ldots$, positive
   weights $f(x)$, and $l > m > n \ge 0$,
   $$\left(\sum f(x)\, x^m\right)^{l-n} \le \left(\sum f(x)\, x^n\right)^{l-m} \left(\sum f(x)\, x^l\right)^{m-n},$$
   with the probability-weight corollary $(\sum f(x)\, x^m)^l \le (\sum f(x)\, x^l)^m$ ($0 < m < l$).
   Lyapunov sketches the proof via AM–GM for integer exponents, then rationals, then arbitrary reals.
2. **§2 (pp. 3–5): The main theorem and comparison with uncentered moments.** Whenever there exists
   $\delta > 0$ such that
   $$\frac{(d_1 + d_2 + \cdots + d_n)^2}{(a_1 + a_2 + \cdots + a_n)^{2+\delta}} \to 0 \qquad (n \to \infty),$$
   the probability $P$ that
   $$z_1 < \frac{x_1 - \alpha_1 + \cdots + x_n - \alpha_n}{\sqrt{2(a_1 + \cdots + a_n)}} < z_2$$
   converges to $\frac{1}{\sqrt{\pi}} \int_{z_1}^{z_2} e^{-z^2}\,dz$ **uniformly** for all
   $z_1 < z_2$. Comparing with his January 1901 *Comptes rendus* note, Lyapunov proves
   $d_i \le 2^{2+\delta} d'_i$ (where $d'_i = \mathbb{E}[|x_i|^{2+\delta}]$), so replacing $d_i$
   by uncentered moments $d'_i$ yields a strictly stronger hypothesis.
3. **§3 (p. 5): Monotonicity in $\delta$.** Applying the lemma to $0 < \beta < \delta$ and
   $b_i = \mathbb{E}[|x_i - \alpha_i|^{2+\beta}]$ gives
   $(b_1 + \cdots + b_n)^\delta \le (a_1 + \cdots + a_n)^{\delta - \beta} (d_1 + \cdots + d_n)^\beta$,
   so $((b_1 + \cdots + b_n)^2 / A^{2+\beta})^{1/\beta} \le ((d_1 + \cdots + d_n)^2 / A^{2+\delta})^{1/\delta}$.
   Thus one may assume $0 < \delta \le 1$ without loss of generality.
4. **§§4–8 (pp. 6–18): Characteristic-function proof and explicit error bound.** Writing the
   characteristic function of $x_i - \alpha_i$ in polar form $\rho_i e^{i\sigma_i}$, Lyapunov
   recalls from his 1900 memoir the Gaussian-smoothed Fourier inversion bound (3) and extends it to
   all $z_1 < z_2$ in (4). In §6 he proves the trigonometric bounds (5)–(6),
   $$\cos z \le 1 - \frac{1}{2} z^2 + \frac{1}{2^\delta}|z|^{2+\delta}, \qquad |\sin z - z| \le \frac{1}{2}|z|^{2+\delta} \qquad (0 < \delta \le 1),$$
   deduces $\rho_1 \cdots \rho_n \le e^{-\frac{1}{2}At^2 + 2Dt^{2+\delta}}$ (Eq. (7)), and bounds
   $|\rho_1 \cdots \rho_n - e^{-\frac{1}{2}At^2}|$ and $|\sigma_1 + \cdots + \sigma_n|$ on
   $(0, \tau)$. Optimizing the four auxiliary parameters $\kappa, \lambda, \tau, \tau_1$ in §§7–8
   yields an explicit uniform error bound $|\Delta| < \Omega \to 0$.
5. **§9 (pp. 18–20): Rate of convergence and optimal choice of $\delta$.** Setting
   $\varepsilon^{3\delta} = D / \sqrt{A^{2+\delta}}$, the bound $\Omega$ is $O(\varepsilon^{3\delta})$
   for $\delta < 1$ and $O(\varepsilon^3 \log(E/\varepsilon))$ for $\delta = 1$. From
   $A^{2+\delta} \le D^2 n^\delta$ (a consequence of the lemma), $\varepsilon^3 \ge 1/\sqrt{n}$, so
   the bound can never beat $\log n / \sqrt{n}$ (attained for $\delta = 1$ under uniform moment
   bounds and non-vanishing average variance). An explicit 5-point example (pp. 19–20) shows that
   even when the condition holds for $\delta = 1$ (indeed for all $\delta < 4/3$), the optimal
   choice of $\delta$ can be strictly less than $1$ (here $\delta = 1/2$, giving $n^{-1/4}\log n$
   versus $n^{-1/10}$ at $\delta = 1$).
6. **§§10–12 (pp. 20–24): Three applications.**
   - **§10:** For i.i.d. variables with variance $a > 0$ and finite $(2+\delta)$-th moment $d$,
     $D^2 / A^{2+\delta} = (d^2 / a^{2+\delta}) n^{-\delta} \to 0$.
   - **§11:** In Chebyshev's setting where all moments $\mathbb{E}|x_i - \alpha_i|^m$ are uniformly
     bounded in $i$, Markov's condition $n / A = O(1)$ can be relaxed to $n^\beta / A \to 0$ for
     some $\beta \in (0, 1)$, by taking $\delta = 2(1 - \beta)/\beta$. Lyapunov notes that
     P. A. Nekrasov's claim that $A \to \infty$ alone suffices is false in general, as Markov
     already observed.
   - **§12:** For Poisson trials ($x_i \in \{0, 1\}$ with probabilities $p_i$), $a_i = p_i(1 - p_i)$
     and $d_i \le a_i$, so $D^2 / A^{2+\delta} \le A^{-\delta}$; thus divergence of
     $\sum p_i(1 - p_i)$ alone suffices for the uniform CLT, with error at most
     $O(\log A / \sqrt{A})$.

## What the Lean file proves

Every listed result in `SovietLean/Probability/Lyapunov1901.lean` is proved with no `sorry` and
only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Paper | Lean | Status |
|---|---|---|
| §1, Lemma (p. 2): Lyapunov's moment inequality (finite sums) | `lyapunov_moment_ineq_finset` | proved |
| §1, p. 3: special case with $\sum f(x) = 1$ | `lyapunov_moment_ineq_finset_prob` | proved |
| §1, Lemma (p. 2): general integral form | `lyapunov_moment_ineq` | proved |
| §1, p. 3: $(\mathbb{E}\|X\|^m)^l \le (\mathbb{E}\|X\|^l)^m$ | `moment_pow_le` | proved |
| §3, Footnote 1 (p. 5): integrability of $\|X\|^l$ implies $\|X\|^m$ for $0 \le m \le l$ | `integrable_rpow_of_le` | proved |
| §6, p. 12: $a_i^{2+\delta} \le d_i^2$ | `var_pow_le_moment_sq` | proved |
| §2, p. 4: $d_i \le 2^{2+\delta} d'_i$ | `centered_moment_le_uncentered` | proved |
| §2, pp. 4–5: uncentered Lyapunov condition implies centered | `lyapunov_condition_of_uncentered` | proved |
| §3, p. 5: $(\sum b_i)^\delta \le (\sum a_i)^{\delta-\beta} (\sum d_i)^\beta$ | `lyapunov_sum_moment_ineq` | proved |
| §3, p. 5: monotonicity of the Lyapunov ratio in $\delta$ | `lyapunov_ratio_mono` | proved |
| §3, p. 5: condition for $\delta$ implies condition for $0 < \beta \le \delta$ | `lyapunov_condition_mono` | proved |
| §9, p. 19: $A_n^{2+\delta} \le D_n^2 n^\delta$ | `sum_var_pow_le` | proved |
| Uniform asymptotic negligibility: $\max_{i < n} a_i / A_n \to 0$ | `max_var_div_sum_tendsto_zero` | proved |
| §6, Eq. (5) (p. 11): $\cos z \le 1 - z^2/2 + 2^{-\delta}\|z\|^{2+\delta}$ | `cos_le_one_sub_sq_add_rpow` | proved |
| §6, Eq. (6) (p. 11): $\|\sin z - z\| \le \frac{1}{2}\|z\|^{2+\delta}$ | `abs_sin_sub_le_rpow` | proved |
| §6, Eqs. (5)–(6): $\|e^{iz} - (1 + iz - z^2/2)\| \le 2\|z\|^{2+\delta}$ | `norm_cexp_I_mul_sub_le` | proved |
| Characteristic-function convergence $\varphi_{S_n}(t) \to e^{-t^2/4}$ | `lyapunov_charFun_tendsto` | proved |
| §2: weak convergence to `gaussianReal 0 (1/2)` | `lyapunov_clt_tendsto_probabilityMeasure` | proved |
| §2: `TendstoInDistribution` form | `lyapunov_clt_tendstoInDistribution` | proved |
| §2, p. 3: pointwise interval CLT | `lyapunov_clt_interval` | proved |
| §2, p. 3: **Main Theorem** (uniform CLT over all $z_1 < z_2$) | `lyapunov_clt_uniform` | proved |
| §10, p. 21: i.i.d. uniform CLT | `lyapunov_clt_iid` | proved |
| §11, p. 22: Chebyshev–Markov uniform CLT with $n^\beta / A_n \to 0$ | `lyapunov_clt_chebyshev_markov` | proved |
| §12, pp. 23–24: Poisson trials uniform CLT | `lyapunov_clt_poisson_trials` | proved |

How the formal statements match the paper:

- **Probability space and indexing.** Random variables are indexed from `0` (`X : ℕ → Ω → ℝ`) on a
  probability space `(Ω, μ)` with `[IsProbabilityMeasure μ]`. Expectations are Bochner integrals
  against `μ`, and probabilities are `μ.real`. Independence is Mathlib's `iIndepFun X μ`.
- **Normalization and Gaussian limit.** Lyapunov normalizes by $\sqrt{2(a_1 + \cdots + a_n)}$
  rather than $\sqrt{a_1 + \cdots + a_n}$, so the limiting distribution is `gaussianReal 0 (1/2)`,
  whose density is literally `(√π)⁻¹ * Real.exp (-z ^ 2)` and whose characteristic function is
  `exp (-t ^ 2 / 4)`. The formalization preserves this exact normalization (`normSum μ X n`) and
  exact limiting integral `(√π)⁻¹ * ∫ z in z₁..z₂, Real.exp (-z ^ 2)`.
- **Explicit measurability, integrability, and positivity.** Where Lyapunov assumes "the
  mathematical expectations $\alpha_i, a_i, d_i$ exist" and divides by $\sqrt{2A}$, we assume
  `∀ i, AEMeasurable (X i) μ`, `∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ)) μ`
  (or the uncentered version in §2), and `∀ᶠ n in atTop, 0 < sumVar μ X n`.
- **Strict vs. non-strict inequalities.** Following 19th-century usage, Lyapunov writes `<` in
  inequalities where equality holds in degenerate cases (e.g. constant variables in §1, $z = 0$ in
  Eqs. (5)–(6), $p_i \in \{0, 1\}$ in §12). All are proved in their sharp non-strict (`≤`) form.
- **Proof method and Mathlib credit.** The formalization proves Lyapunov's moment inequality (§1)
  via Hölder's inequality (`Real.inner_le_Lp_mul_Lq_of_nonneg` and
  `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`), deduces monotonicity in $\delta$ (§3)
  directly from §1, proves Eqs. (5)–(6) (§6) from scratch by elementary calculus, and establishes
  pointwise convergence of characteristic functions (`lyapunov_charFun_tendsto`) via a telescoping
  product bound in the closed unit disk without needing complex logarithms. To pass from
  characteristic functions to weak convergence of probability measures, we use Mathlib's Lévy
  continuity theorem (`ProbabilityMeasure.tendsto_of_tendsto_charFun`, by Thomas Zhu, Etienne
  Marion, and Rémy Degenne) and Portmanteau theorem
  (`ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto`), rather than Lyapunov's
  quantitative Gaussian-smoothing inversion bound (§§4–8, which cites his 1900 *Bulletin* memoir).
  Uniformity over all $z_1 < z_2$ (`lyapunov_clt_uniform`) is then proved from scratch via a
  Pólya-type grid argument using the 1-Lipschitz continuity of the Gaussian CDF.
- **What is not formalized.** Lyapunov's explicit quantitative Berry–Esseen-type error bound
  $|\Delta| < \Omega$ of order $\varepsilon^{3\delta}$ (for $\delta < 1$) and
  $\varepsilon^3 \log(E/\varepsilon)$ (for $\delta = 1$) in §§4–9, and the 5-point example on
  pp. 19–20 showing $\delta = 1/2$ can outperform $\delta = 1$, are left open in `help_wanted`.

## Remarks on the text

- **Author spelling and date.** The title page prints the author's name in French transliteration as
  "A. Liapounoff" and notes "(Lu le 25 avril 1901)" (Old Style, corresponding to 8 May 1901 New
  Style).
- **Relation to the 1900 memoir.** In §4 (p. 7), Lyapunov explicitly invokes inequality (3) from
  no. 10 of his 1900 *Bulletin* memoir (*Sur une proposition de la théorie des probabilités*,
  *Bull. Acad. Imp. Sci. St.-Pétersbourg*, 5th series, 13 (1900), 359–386) and notes in Footnote 1
  that $\sigma_i$ and $g$ have been shifted by $\alpha_i t$ and $\alpha_1 + \cdots + \alpha_n$
  respectively to center the variables.
- **The St Petersburg–Moscow polemic (§11).** Footnote 1 on p. 23 cites P. A. Nekrasov's 1901
  *Matematicheskii Sbornik* memoir claiming that $\sum a_i \to \infty$ alone suffices in
  Chebyshev's theorem. Lyapunov politely notes that this fails in general (as Markov pointed out),
  while §12 immediately exhibits an important case (Poisson trials) where divergence of $\sum a_i$
  really *is* sufficient.

## Errata in the original

- **p. 9, bottom line.** Printed *la pemière inégalité* (misprint for *la première inégalité*).
- **p. 16, line 7 (mathematical misprint).** Following Eq. (9), $k$ is described as the positive
  root of $k^{2+\delta} = 8(1 - k^2)$. This is a misprint for $k^{2-\delta} = 8(1 - k^2)$, which
  is the equation $\frac{k^{2-\delta}}{2(1 - k^2)} = 4$ defining $k$ on p. 12 and needed for the
  bound $\frac{a_i^2 t^4}{2(1 - a_i t^2)} < \frac{k^{2-\delta}}{2(1 - k^2)}(a_i t^2)^{(2+\delta)/2}$
  there. (Since $k \in (0, 1)$, the root of $k^{2+\delta} = 8(1 - k^2)$ is strictly larger than the
  root of $k^{2-\delta} = 8(1 - k^2)$ and would violate the inequality on p. 12.)
- **p. 18, line 15.** Printed *Ou voit donc que* (misprint for *On voit donc que*).
- **p. 19, line 15.** Printed *valeurs dé $\delta$* (misprint for *valeurs de $\delta$*).
- **p. 24, line 1.** The denominator of the left-hand side is printed as
  $a_1 + a_2 + \ldots + a_n)^{2+\delta}$ with the opening parenthesis missing.
- **Strict inequalities.** As noted above, strict `$<$` is written throughout (pp. 2–5, 11–14, 19,
  23–24) where `≤` is required in degenerate boundary cases.

## To check

- **Citation and scan.** *Mémoires de l'Académie Impériale des Sciences de St.-Pétersbourg*, VIIIe
  série, Classe physico-mathématique, vol. 12, no. 5 (1901), pp. 1–24, read 25 April 1901: verified
  directly on the title page (`leaf361.jpg`) and all 24 printed pages (`leaf363.jpg`–`leaf386.jpg`)
  of the Internet Archive / BHL scan.
- **Second reader for the translation.** The complete translation of §§1–12 (`translation.md`) is an
  AI draft read from the scan and has not yet been checked by a second reader.
- **Cross-references to earlier papers.** Lyapunov's references to his 1900 *Bulletin* memoir
  (vol. XIII, no. 10), his 21 January 1901 *Comptes rendus* note, and Nekrasov's 1901
  *Matematicheskii Sbornik* memoir (vols. XXI–XXII, pp. 292–293) were transcribed from the scan
  and not independently checked against those originals.
- **Existing translations.** No published complete English translation of this 1901 memoir was
  verified, so `existing_translations` is left empty. (A Russian translation appears in Lyapunov's
  *Collected Works*, vol. 1, 1954; not verified against the original.)
