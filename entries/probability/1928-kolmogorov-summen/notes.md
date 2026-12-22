## Background

A. N. Kolmogorov's 1928 *Mathematische Annalen* paper *Über die Summen durch den Zufall bestimmter
unabhängiger Größen* (Vol. 99, pp. 309–319; with a short follow-up note in *Math. Ann.* 102, 1930,
pp. 484–488) is one of the founding papers of modern probability theory. Building on his 1925 joint
paper with A. Ya. Khinchin, Kolmogorov establishes sharp two-sided maximal inequalities for partial
sums of independent random variables and uses them to obtain almost-sure convergence criteria for
random series and the Strong Law of Large Numbers (SLLN) for independent, non-identically
distributed summands.

## What the paper does

1. **Maximal inequalities.** For independent random variables $X_0, \dots, X_n$ with mean zero and
   finite variance, and partial sums $S_k = X_0 + \dots + X_k$, Kolmogorov proves that for every
   $\varepsilon > 0$,
   $$\mathbb P\Big(\max_{0\le k\le n} |S_k| \ge \varepsilon\Big) \le \frac{1}{\varepsilon^2}\sum_{i=0}^{n} \operatorname{Var} X_i.$$
   Chebyshev's inequality gives the same bound for the single event $|S_n| \ge \varepsilon$;
   Kolmogorov's insight is that the bound controls the entire path $S_0, \dots, S_n$ at no extra
   cost. When the summands are uniformly bounded ($|X_i| \le c$), he also proves the reverse bound
   $$\mathbb P\Big(\max_{0\le k\le n} |S_k| \ge \varepsilon\Big) \ge 1 - \frac{(\varepsilon + c)^2}{\sum_{i=0}^{n} \operatorname{Var} X_i}.$$

2. **Almost-sure convergence of random series (one-series theorem).** Applying the maximal
   inequality to shifted blocks $S_k - S_m = \sum_{i=m}^{k-1} X_i$ and passing to $k \to \infty$
   yields tail bounds that imply the Cauchy criterion almost surely: if the $X_n$ are independent,
   mean-zero, and $\sum_{n=0}^\infty \mathbb E[X_n^2] < \infty$, then $\sum_{n=0}^\infty X_n$
   converges almost surely. More generally, if $\sum \mathbb E[X_n]$ converges and
   $\sum \operatorname{Var} X_n < \infty$, then $\sum X_n$ converges almost surely.

3. **Strong Law of Large Numbers.** Combining the one-series theorem with Kronecker's lemma gives
   Kolmogorov's SLLN for independent (not necessarily identically distributed) variables: if
   $0 < b_n \uparrow \infty$ and $\sum \mathbb E[X_n^2] / b_n^2 < \infty$, then
   $(\sum_{i < n} X_i) / b_n \to 0$ almost surely. In particular, if
   $\sum_{i=0}^\infty \mathbb E[X_i^2] / (i + 1)^2 < \infty$ (and a fortiori if the variances are
   uniformly bounded), then $\frac{1}{n} \sum_{i < n} X_i \to 0$ almost surely.

4. **Kolmogorov's three-series theorem.** For independent random variables $X_n$ and any truncation
   threshold $c > 0$, define $Y_n = X_n \mathbf{1}_{|X_n| \le c}$. Then $\sum_{n=0}^\infty X_n$
   converges almost surely if and only if all three deterministic series converge:
   (i) $\sum_{n=0}^\infty \mathbb P(|X_n| > c) < \infty$,
   (ii) $\sum_{n=0}^\infty \mathbb E[Y_n]$ converges, and
   (iii) $\sum_{n=0}^\infty \operatorname{Var}(Y_n) < \infty$.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| Kolmogorov's maximal inequality | `SovietLean.Kolmogorov1928.maximal_inequality` | proved |
| Shifted block maximal inequality ($m \le k \le n$) | `SovietLean.Kolmogorov1928.tail_maximal_inequality_finite` | proved |
| Infinite tail maximal inequality ($k \ge m$) | `SovietLean.Kolmogorov1928.tail_maximal_inequality` | proved |
| Reverse maximal inequality ($|X_i| \le c$) | `SovietLean.Kolmogorov1928.reverse_maximal_inequality` | proved |
| One-series theorem (mean zero) | `SovietLean.Kolmogorov1928.one_series_theorem` | proved |
| One-series theorem (general mean) | `SovietLean.Kolmogorov1928.one_series_theorem_of_summable_variance` | proved |
| Kronecker's lemma | `SovietLean.Kolmogorov1928.kronecker_lemma` | proved |
| Strong Law of Large Numbers (general weights $b_n \uparrow \infty$) | `SovietLean.Kolmogorov1928.strong_law_general` | proved |
| Strong Law of Large Numbers ($\sum \mathbb E[X_i^2]/(i+1)^2 < \infty$) | `SovietLean.Kolmogorov1928.strong_law_of_summable_variance_div_sq` | proved |
| Strong Law of Large Numbers (uniformly bounded variances) | `SovietLean.Kolmogorov1928.strong_law_of_bounded_variance` | proved |
| Three-series theorem (sufficiency) | `SovietLean.Kolmogorov1928.three_series_sufficient` | proved |
| Three-series theorem (necessity) | `SovietLean.Kolmogorov1928.three_series_necessary` | proved |
| Kolmogorov's three-series theorem (full equivalence) | `SovietLean.Kolmogorov1928.three_series_theorem` | proved |

## How the Lean proofs go

- **Maximal inequality (`maximal_inequality`).** Kolmogorov's own argument splits the event
  according to the first time $k$ at which $|S_k| \ge \varepsilon$. The Lean proof packages the
  same idea through martingale theory, citing Mathlib's Doob maximal inequality
  (`MeasureTheory.maximal_ineq`):
  1. $S_k^2$ is a submartingale for the natural filtration $\mathcal G_k = \sigma(X_0,\dots,X_k)$.
     For $i \le j$ and $s \in \mathcal G_i$, writing $S_j = S_i + R$ with
     $R = X_{i+1} + \dots + X_j$ gives
     $$\int_s S_j^2 = \int_s S_i^2 + 2\,\mathbb E[\mathbf 1_s S_i \cdot R] + \int_s R^2,$$
     where the cross term vanishes by independence and $\mathbb E R = 0$, and the last term is
     nonnegative.
  2. Doob's maximal inequality gives
     $\varepsilon^2\, \mathbb P(\max_k S_k^2 \ge \varepsilon^2) \le \mathbb E[S_n^2]$.
  3. $\mathbb E[S_n^2] = \sum_i \operatorname{Var} X_i$ by independence (`IndepFun.variance_sum`)
     and mean zero.

- **Tail maximal inequalities (`tail_maximal_inequality_finite`, `tail_maximal_inequality`).**
  Applying `maximal_inequality` to the shifted independent sequence $j \mapsto X_{m+j}$ gives the
  finite-horizon bound for $k \in [m, n]$. Since the events
  $E_r = \{\exists k \in [m, m+r],\; |\sum_{i=m}^{k-1} X_i| \ge \varepsilon\}$ increase to
  $\{\exists k \ge m,\; |\sum_{i=m}^{k-1} X_i| \ge \varepsilon\}$, continuity from below
  (`MeasureTheory.tendsto_measure_iUnion_atTop`) passes to the infinite tail bound.

- **Reverse maximal inequality (`reverse_maximal_inequality`).** This proof directly implements
  Kolmogorov's first-passage decomposition into disjoint events
  $A_k = \{|S_k| \ge \varepsilon,\; \forall j < k,\; |S_j| < \varepsilon\} \in \mathcal G_k$.
  Because $|X_i| \le c$, on each $A_k$ we have $|S_k| \le \varepsilon + c$, and independence of
  $A_k$ from the future block $R_k = S_n - S_k$ gives
  $$\int_{A_k} S_n^2 = \int_{A_k} S_k^2 + \mathbb P(A_k)\,\mathbb E[R_k^2] \le \big((\varepsilon + c)^2 + V\big)\,\mathbb P(A_k),$$
  where $V = \sum_{i=0}^n \operatorname{Var} X_i$. Combining this with
  $\int_{A^c} S_n^2 \le (\varepsilon + c)^2 (1 - \mathbb P(A))$ yields
  $V \le (\varepsilon + c)^2 + V\,\mathbb P(A)$, hence
  $\mathbb P(A) \ge 1 - (\varepsilon + c)^2 / V$.

- **One-series theorem (`one_series_theorem`, `one_series_theorem_of_summable_variance`).**
  For each $r \in \mathbb N$, set $\delta_r = \frac{1}{2(r+1)}$ and
  $B_r = \bigcap_{m=0}^\infty \{\exists k \ge m,\; |\sum_{i=m}^{k-1} X_i| \ge \delta_r\}$.
  By `tail_maximal_inequality`, $\delta_r^2\,\mathbb P(B_r) \le \sum_{i=m}^\infty \mathbb E[X_i^2] \to 0$
  as $m \to \infty$, so $\mathbb P(B_r) = 0$. Outside the null union $\bigcup_r B_r$, the partial
  sums are Cauchy in $\mathbb R$ and therefore converge. The general-mean corollary follows by
  centering $Y_i = X_i - \mathbb E[X_i]$.

- **Kronecker's lemma and SLLN (`kronecker_lemma`, `strong_law_general`,
  `strong_law_of_summable_variance_div_sq`, `strong_law_of_bounded_variance`).**
  Kronecker's lemma is proved via the summation-by-parts identity
  $$\sum_{k < n} a_k = b_n (T_n - s) + b_0 s - \sum_{k < n} (b_{k+1} - b_k)(T_{k+1} - s),$$
  where $T_n = \sum_{k < n} a_k / b_k \to s$. Applying `one_series_theorem` to $Y_i = X_i / b_i$
  and invoking `kronecker_lemma` pathwise gives `strong_law_general`. Choosing $b_n = n + 1$
  (and multiplying by $(n + 1)/n \to 1$) yields `strong_law_of_summable_variance_div_sq`, and
  bounding $\mathbb E[X_i^2] \le C$ against the $p$-series $\sum (i+1)^{-2}$
  (`Real.summable_one_div_nat_pow`, Mathlib) yields `strong_law_of_bounded_variance`.

- **Three-series theorem (`three_series_sufficient`, `three_series_necessary`,
  `three_series_theorem`).** Setting `truncate c X ω = if |X ω| ≤ c then X ω else 0`:
  - *Sufficiency (`three_series_sufficient`).* Condition (i) and the first Borel–Cantelli lemma
    (`MeasureTheory.measure_limsup_atTop_eq_zero`) imply that $X_n = Y_n$ eventually almost
    surely. Conditions (ii)–(iii) feed into `one_series_theorem_of_summable_variance` to give
    almost-sure convergence of $\sum Y_n$, hence of $\sum X_n$.
  - *Necessity (`three_series_necessary`).* Almost-sure convergence of $\sum X_n$ forces
    $X_n \to 0$ almost surely, so $\mathbb P(\limsup \{|X_n| > c\}) = 0$; by independence and
    the second Borel–Cantelli lemma (`ProbabilityTheory.measure_limsup_eq_one`), this gives
    (i) and hence almost-sure convergence of $\sum Y_n$. To obtain (iii), we symmetrize on the
    product space $(\Omega \times \Omega, \mu \times \mu)$ via
    $Z_n(\omega_1, \omega_2) = Y_n(\omega_1) - Y_n(\omega_2)$. The $Z_n$ are independent (proved
    from the $\pi$-system of measurable rectangles via `iIndepSets.iIndep`), mean-zero, bounded
    by $2c$, have $\operatorname{Var}(Z_n) = 2\operatorname{Var}(Y_n)$, and satisfy
    $\sum Z_n$ converges almost surely; continuity from above gives $M \in \mathbb N$ with
    $\mathbb P(\sup_k |S_k(Z)| \ge M) \le 1/2$, and `reverse_maximal_inequality` bounds
    $\sum_{i < n} \operatorname{Var}(Y_i) \le (M + 2c)^2$ uniformly in $n$, yielding (iii).
    Finally, `one_series_theorem` applied to $Y_n - \mathbb E[Y_n]$ gives almost-sure
    convergence of $\sum (Y_n - \mathbb E[Y_n])$; subtracting from $\sum Y_n$ at any sample point
    where both converge yields (ii).
  - *Equivalence (`three_series_theorem`).* Combines `three_series_necessary` and
    `three_series_sufficient` into the full $\leftrightarrow$ characterization for every $c > 0$.

## Notes on formalization choices

- **Measurability.** The Lean statements assume each $X_i$ is `Measurable` (the standard setting;
  Doob's theorem and filtration construction require genuine measurability rather than a.e.
  measurability).
- **Conditional vs. unconditional series convergence.** In Mathlib, `Summable f` for
  $f : \mathbb N \to \mathbb R$ means unconditional (hence absolute) convergence. Because a random
  series satisfying Kolmogorov's criterion (for instance $\sum \pm 1/n$) typically converges only
  conditionally, `one_series_theorem` and `one_series_theorem_of_summable_variance` state
  convergence of the ordered partial sums
  `∃ s : ℝ, Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, X i ω) Filter.atTop (nhds s)`, while
  using `Summable` for the nonnegative series of second moments and variances.

## To check

- Verify the exact section, page, and theorem numbers for each result against a scan of the
  original 1928 *Mathematische Annalen* 99 (pp. 309–319) article, so the labels in `meta.yaml`
  can cite Kolmogorov's original numbering directly.
- Verify the exact page numbers of the English translation in *Selected Works of A. N. Kolmogorov*,
  Vol. II: *Probability Theory and Mathematical Statistics* (ed. A. N. Shiryayev, Kluwer, 1992).
