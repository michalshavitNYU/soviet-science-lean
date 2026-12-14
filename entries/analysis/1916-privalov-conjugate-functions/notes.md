## Background

Ivan Ivanovich Privalov (1891–1941) was a leading member of the Moscow school of function theory
(a student of D. F. Egorov and N. N. Luzin) known for his fundamental work on boundary properties
of analytic and harmonic functions. This four-page note in the *Bulletin de la Société
Mathématique de France* (t. 44, 1916, pp. 100–103), signed with the German-influenced French
transliteration "I. Priwaloff" (and "J. Priwaloff" on the NUMDAM cover), proves what is now known
as **Privalov's theorem**: the periodic Hilbert transform (harmonic conjugation on the unit
circle) maps $\mathrm{Lip}_\alpha$ into itself for every $0 < \alpha < 1$, maps $\mathrm{Lip}_1$
into the logarithmic Zygmund-type class $O(h \log(1/h)) \subset \bigcap_{\eta > 0} \mathrm{Lip}_{1-\eta}$,
and does **not** map $\mathrm{Lip}_1$ into $\mathrm{Lip}_1$.

In his 1906 memoir (*Séries trigonométriques et séries de Taylor*, *Acta Mathematica* 30,
pp. 335–400, specifically p. 361), Pierre Fatou had proved that if $f \in \mathrm{Lip}_\alpha$
then its conjugate $g$ satisfies a Lipschitz condition of some smaller exponent (and established
the boundary singular integral representation of $g$). Privalov sharpens Fatou's estimate to show
that the *exact same* exponent $\alpha$ is preserved whenever $0 < \alpha < 1$, and pins down the
borderline case $\alpha = 1$.

## What the paper does

Let $F(z) = U(x, y) + i V(x, y)$ be holomorphic on the open unit disk, with boundary values
$f(\theta)$ and $g(\theta)$ on the unit circle $C$ (normalized by $V(0, 0) = 0$).

1. **Fatou's formula (p. 100).** Privalov starts from Fatou's singular integral representation
   $$g(\theta) = -\frac{1}{2\pi} \int_{-\pi}^{+\pi} [f(t) - f(\theta)] \cot\frac{t - \theta}{2}\, dt,$$
   which converges absolutely whenever $f$ satisfies condition (L):
   $|f(\theta + \delta) - f(\theta)| < K |\delta|^\alpha$ with $\alpha > 0$.
2. **Decomposition of $g(\theta + \Delta\theta) - g(\theta)$ (pp. 101–102).** Writing the
   difference as a single integral (1), Privalov rewrites the integrand as the sum (2) of two
   terms:
   $$\frac{f(t) - f(\theta + \Delta\theta)}{\sin\frac{t-\theta}{2}\sin\frac{t-\theta-\Delta\theta}{2}} \sin\frac{\Delta\theta}{2} + \frac{f(\theta) - f(\theta + \Delta\theta)}{\tan\frac{t-\theta}{2}}.$$
   With cutoff $\varepsilon = 3|\Delta\theta|$, the integral over the outer region
   $|t - \theta| \ge \varepsilon$ splits as follows:
   - The second term integrates to $0$ by oddness and $2\pi$-periodicity of $\cot\frac{t-\theta}{2}$ (p. 102).
   - The first term is bounded pointwise by $K_2 |\Delta\theta| / |t - \theta|^{2-\alpha}$ (since
     $|1 - \Delta\theta / (t - \theta)| \ge 2/3$ outside $|t - \theta| < 3|\Delta\theta|$), which
     integrates to $O(|\Delta\theta|^\alpha)$ when $0 < \alpha < 1$ and to
     $O(|\Delta\theta|\log\frac{1}{|\Delta\theta|})$ when $\alpha = 1$ (p. 101).
   - Footnote (¹) on p. 101 notes that $\alpha > 1$ is excluded because condition (L) with
     $\alpha > 1$ forces $f$ to be constant.
3. **Inner integral and conclusion (p. 102).** On the inner interval $[\theta - \varepsilon, \theta + \varepsilon]$,
   applying (L) directly to both terms of (1) gives a bound $C_2 |\Delta\theta|^\alpha$ for every
   $\alpha > 0$. Combining inner and outer bounds proves:
   - $|g(\theta + \Delta\theta) - g(\theta)| < (C_1 + C_2) |\Delta\theta|^\alpha$ for $0 < \alpha < 1$,
   - $|g(\theta + \Delta\theta) - g(\theta)| < C_1' |\Delta\theta| \log\frac{1}{|\Delta\theta|} + C_2 |\Delta\theta| < C |\Delta\theta|^{1-\eta}$ for $\alpha = 1$ and every $\eta > 0$.
4. **Counterexample for $\alpha = 1$ (pp. 102–103).** Take $a_1 > a_2 > \dots > 0$ with
   $a_n \to 0$ and $\sum_{n=1}^\infty a_n / n = +\infty$, and set
   $$f(\theta) = \sum_{n=1}^{\infty} \frac{a_n \cos n\theta}{n^2}.$$
   The formally differentiated sine series $f'(\theta) = -\sum_{n=1}^\infty \frac{a_n \sin n\theta}{n}$
   converges uniformly (a criterion independently published the same year by Chaundy and
   Jolliffe, 1916), so $f \in C^1 \subset \mathrm{Lip}_1$. Yet its conjugate function
   $g(\theta) = \sum_{n=1}^\infty \frac{a_n \sin n\theta}{n^2}$ cannot be $\mathrm{Lip}_1$,
   because its derivative would be bounded while its cosine Fourier series
   $\sum_{n=1}^\infty \frac{a_n \cos n\theta}{n}$ diverges to $+\infty$ at $\theta = 0$.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| Poisson & conjugate Poisson kernels: $P_r > 0$, $\frac{1}{2\pi}\int P_r = 1$, $\int Q_r = 0$, Schwarz kernel $\frac{1+re^{i\theta}}{1-re^{i\theta}} = P_r + i Q_r$ | `poissonKernel_pos`, `integral_poissonKernel`, `integral_conjPoissonKernel`, `schwarzKernel_eq` | proved |
| Fatou's formula (p. 100): $v(r, \theta) \to g(\theta)$ as $r \to 1^-$ with uniform rate $O((1-r)^\alpha)$ | `conjPoissonIntegral_sub_conjugateFunction_bound`, `conjPoissonIntegral_tendsto_conjugateFunction` | proved |
| $2\pi$-periodicity of the conjugate function $g$ | `conjugateFunction_periodic` | proved |
| Footnote (1), p. 101: $\alpha > 1 \implies f$ is constant | `const_of_holder_gt_one` | proved |
| Eq. (2), p. 101: algebraic splitting of the integrand of (1) | `privalov_integrand_identity` | proved |
| p. 102: the second term of (2) integrates to $0$ | `integral_cot_outer_eq_zero` | proved |
| Main Theorem, $0 < \alpha < 1$ (pp. 100, 102) | `privalov_theorem_holder` | proved |
| Main Theorem, $\alpha = 1$, logarithmic bound (p. 102) | `privalov_theorem_lipschitz_log` | proved |
| Main Theorem, $\alpha = 1$, exponent $1 - \eta$ for all $\eta \in (0, 1)$ (pp. 100, 102) | `privalov_theorem_lipschitz_holder` | proved |
| Counterexample (p. 102): uniform convergence of $f'$, $f \in C^1$, and $f \in \mathrm{Lip}_1$ | `counterexampleFDeriv_tendstoUniformly`, `counterexampleF_hasDerivAt`, `counterexampleF_lipschitz` | proved |
| Counterexample (p. 102): exact conjugate formula $g(\theta) = \sum \frac{a_n}{n^2}\sin n\theta$ | `counterexample_conjugateFunction_eq` | proved |
| Counterexample (pp. 102–103): $g \notin \mathrm{Lip}_1$ for any $a_n \downarrow 0$ with $\sum a_n/n = \infty$, plus explicit witness $a_n = 1/\log(n+3)$ | `counterexample_conjugate_not_lipschitz`, `exists_lipschitz_conjugate_not_lipschitz` | proved |

How the formal statements match the paper:

- **Circle functions.** Functions on the unit circle $C$ are represented as $2\pi$-periodic
  functions `f : ℝ → ℝ` (`Function.Periodic f (2 * Real.pi)`).
- **Condition (L).** The paper prints strict inequality `<` in (L), which cannot hold at
  $\delta = 0$; we state the standard non-strict bound `|f (θ + δ) - f θ| ≤ K * |δ| ^ α` for all
  `θ, δ : ℝ`.
- **Cotangent.** We define `cot x := Real.cos x / Real.sin x` and prove `cot_eq_tan_inv : cot x = (Real.tan x)⁻¹` everywhere on `ℝ`. This avoids spurious discontinuities of `Real.tan` at $\pm \pi / 2$.
- **Disk-to-boundary bridge (Fatou's formula).** Privalov quotes Fatou's integral formula on
  p. 100 without re-proving it. We formalize the Poisson kernel $P_r$, conjugate Poisson kernel
  $Q_r$, the complex Schwarz kernel identity, the normalization $\frac{1}{2\pi}\int_{-\pi}^\pi P_r = 1$
  (via the explicit antiderivative $2\arctan(\frac{1+r}{1-r}\tan(\theta/2))$), and the exact
  kernel-difference identity
  $$Q_r(-u) + \cot\frac{u}{2} = \frac{(1 - r)^2 \cot(u/2)}{(1 - r)^2 + 4r\sin^2(u/2)},$$
  which yields not only Fatou's limit $\lim_{r \to 1^-} v(r, \theta) = g(\theta)$ but a uniform
  rate $O((1 - r)^\alpha)$ for all $0 < \alpha \le 1$.
- **Privalov's proof (pp. 101–102).** Our proof of `privalov_theorem_holder`,
  `privalov_theorem_lipschitz_log`, and `privalov_theorem_lipschitz_holder` follows Privalov's
  exact 1916 singular-integral argument: centering the period interval at $\theta$ by
  $2\pi$-periodicity (`conjugateFunction_eq_centered`), splitting at $\varepsilon = 3|\Delta\theta|$,
  applying `privalov_integrand_identity` (Eq. (2)) and `integral_cot_outer_eq_zero` on the outer
  region, and bounding the inner region directly from (L). Combining this with the uniform bound
  $|g(\theta)| \le \frac{2\pi^\alpha}{\alpha} K$ for large $|\Delta\theta|$ gives explicit global
  constants valid for all $\theta, \Delta \in \mathbb{R}$.
- **Counterexample (pp. 102–103).** Because $\sum a_n / n = +\infty$, the sine series for $f'$
  converges uniformly (proved via Abel summation by parts, `abs_sum_Ico_deriv_le`) but only
  conditionally; hence `counterexampleFDeriv` is defined as the ordered limit of partial sums
  (`limUnder atTop`) rather than an unconditional `tsum`. To identify
  `conjugateFunction (counterexampleF a)` with `counterexampleG a`, we evaluate
  `conjugateFunction (fun t ↦ cos ((n + 1) * t)) θ = sin ((n + 1) * θ)` by trigonometric
  induction and justify term-by-term integration via `integral_tsum_of_summable_integral_norm`
  using the $L^1$-dominating bound $|\cos(nu) - \cos 0| \le 2 n^{1/2} |u|^{1/2}$ (so the series
  is dominated by $n^{-3/2} |u|^{-1/2}$). To prove $g \notin \mathrm{Lip}_1$ directly without
  invoking Fejér's theorem on Fourier series of bounded functions, we evaluate the difference
  quotient $g(\delta)/\delta$ at $\delta = \pi / (2M)$, which is bounded below by
  $\frac{2}{\pi}\sum_{n=1}^M \frac{a_n}{n} - \frac{2 a_1}{\pi} \to +\infty$. Finally,
  `exists_lipschitz_conjugate_not_lipschitz` exhibits the explicit sequence $a_n = 1 / \log(n + 3)$.
- **Mathlib status.** Mathlib v4.35.0 has no harmonic conjugate / Hilbert transform / Privalov
  theorem library; all kernel identities, Fatou's formula, Privalov's theorems, and the
  counterexample are proved from scratch using Mathlib's interval integration, special functions,
  and calculus API.

## Remarks on the text

- **"Nombres dérivés bornés" (p. 100).** In early 20th-century French real analysis (Lebesgue,
  Denjoy, Fatou), *nombres dérivés* are the four Dini derivatives; having bounded Dini derivatives
  is equivalent to satisfying a Lipschitz condition of exponent $\alpha = 1$.
- **"Limite supérieure" (p. 102).** As in Egorov (1911) and other French texts of the period,
  *limite supérieure* means "upper bound" (or supremum), not $\limsup$.
- **Footnote numbering.** The printed paper restarts footnote numbering on each page: p. 100 has
  footnote (¹) citing Fatou (*Acta Mathematica* 30, p. 361), and p. 101 has a second footnote (¹)
  explaining why $\alpha > 1$ is excluded.

## Errata and subtleties in the original

- **Implicit centering of the period interval (p. 101).** Privalov splits $[-\pi, \pi]$ into
  $[-\pi, \theta - \varepsilon]$, $[\theta - \varepsilon, \theta + \varepsilon]$, and
  $[\theta + \varepsilon, \pi]$, and then bounds $1 / |\sin\frac{t - \theta}{2}|$ by a multiple
  of $1 / |t - \theta|$ on the outer intervals. That bound requires $|t - \theta|$ to be bounded
  away from $2\pi$, i.e., implicitly requires shifting the fundamental domain $[-\pi, \pi]$ to
  $[\theta - \pi, \theta + \pi]$ (valid by $2\pi$-periodicity of the integrands).
- **Sign of $g(\theta)$ in the counterexample (p. 102).** With Fatou's formula on p. 100,
  $g(\theta) = -\frac{1}{2\pi}\int_{-\pi}^{\pi} [f(t) - f(\theta)] \cot\frac{t-\theta}{2}\, dt$,
  the conjugate of $f(\theta) = \cos n\theta$ is $+\sin n\theta$ (matching
  $F(z) = z^n = r^n \cos n\theta + i r^n \sin n\theta$). Thus the conjugate of
  $f(\theta) = \sum_{n=1}^\infty \frac{a_n \cos n\theta}{n^2}$ is
  $+\sum_{n=1}^\infty \frac{a_n \sin n\theta}{n^2}$, whereas p. 102 prints a leading minus sign
  $g(\theta) = -\sum_{n=1}^\infty \frac{a_n \sin n\theta}{n^2}$. On p. 103 the differentiated
  series is written $+\sum_{n=1}^\infty \frac{a_n \cos n\theta}{n}$ without the minus sign. The
  sign slip has no effect on the conclusion that $g$ fails to satisfy a Lipschitz condition of
  exponent $1$.
- **Logarithmic bound for $|\Delta\theta|$ near $1$ (p. 101–102).** The bound
  $C_1' |\Delta\theta| \log \frac{1}{|\Delta\theta|}$ requires $|\Delta\theta|$ sufficiently small
  (e.g. $|\Delta\theta| \le 1/2$, since $\int_{3|\Delta\theta|}^\pi \frac{du}{u} = \log\frac{\pi}{3|\Delta\theta|}$
  and $\log\frac{1}{|\Delta\theta|} \le 0$ for $|\Delta\theta| \ge 1$). In Lean we state
  `privalov_theorem_lipschitz_log` for $0 < |\Delta\theta| \le 1/2$ and deduce the global
  `privalov_theorem_lipschitz_holder` for all $\Delta\theta \in \mathbb{R}$.

## To check

- **Author's initial on the NUMDAM cover.** The article itself (p. 100) prints "M. I. Priwaloff"
  (Ivan Privalov), while the NUMDAM cover sheet prints "J. Priwaloff" (a common Latinization of
  Cyrillic "И." in early 20th-century French/German bibliographies). Verified against the scan.
- **Fatou citation.** Footnote (¹) on p. 100 cites *Acta mathematica*, t. XXX, p. 361; the page
  number in Fatou's 1906 memoir was transcribed from the scan and not independently checked.
- **Published English translation.** No published English translation of this 1916 note was found;
  not searched exhaustively.
