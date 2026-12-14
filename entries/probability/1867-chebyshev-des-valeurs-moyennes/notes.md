## Background

Pafnuty Lvovich Chebyshev (1821–1894), founder of the St Petersburg school of mathematics and
probability, published this eight-page memoir simultaneously in Russian in *Matematicheskii
Sbornik* (vol. 2, 1867, cited on p. 177 as *Recueil des Sciences mathématiques*) and in French in
Joseph Liouville's *Journal de mathématiques pures et appliquées* (June 1867), translated by
Nikolai Vladimirovich Khanykov (N. de Khanikof).

The paper is one of the founding documents of modern probability theory. Earlier proofs of
Bernoulli's theorem and Poisson's law of large numbers relied on Stirling's formula or intricate
combinatorial estimates for binomial and Poisson-binomial probabilities. Chebyshev replaced all of
that with an elementary, completely general variance argument — now known as the **Bienaymé–Chebyshev
inequality** (I. J. Bienaymé had used a closely related quadratic bound in 1853, which Chebyshev
later acknowledged in 1874) — and obtained the general weak law of large numbers for sums of
independent random variables with uniformly bounded second moments in a single page.

Forty years later, Chebyshev's student A. A. Markov opened his landmark 1906 paper introducing
Markov chains ([1906-markov-law-large-numbers-dependent](1906-markov-law-large-numbers-dependent.html))
by citing this memoir directly ("Works of P. L. Chebyshev, vol. I. On mean values") and observing
that Chebyshev's proof needs only $\mathbb{E}[(\sum x_i - \sum a_i)^2]/n^2 \to 0$, not
independence.

## What the paper does

1. **Theorem 1 (pp. 177–182): Chebyshev's inequality for a sum.** Let $x, y, z, \ldots$ be
   quantities with mathematical expectations $a, b, c, \ldots$ (Eq. (1)) and second moments
   $a_1, b_1, c_1, \ldots$ (Eq. (2)). Chebyshev takes each quantity to range over finitely many
   values ($x_1, \ldots, x_l$; $y_1, \ldots, y_m$; $z_1, \ldots, z_n$; $\ldots$) with
   probabilities summing to $1$ (Eq. (3)), and multiplies their probabilities
   $p_\lambda q_\mu r_\nu \cdots$ (implicitly assuming independence). Summing sequentially over
   $\lambda, \mu, \nu, \ldots$ (pp. 179–181), he computes the exact identity
   $$\sum (x_\lambda + y_\mu + z_\nu + \cdots - a - b - c - \cdots)^2 p_\lambda q_\mu r_\nu \cdots
     = a_1 + b_1 + c_1 + \cdots - a^2 - b^2 - c^2 - \cdots.$$
   Dividing by $\alpha^2(a_1 + b_1 + c_1 + \cdots - a^2 - b^2 - c^2 - \cdots)$ gives a sum equal
   to $1/\alpha^2$. Discarding all terms where the ratio is not $> 1$ and replacing the ratio by
   $1$ where it is $> 1$ (Eq. (4)) yields $1 - P < 1/\alpha^2$, hence
   $$P > 1 - \frac{1}{\alpha^2},$$
   where $P$ is the probability that $x + y + z + \cdots$ stays within
   $\alpha\sqrt{a_1 + b_1 + c_1 + \cdots - a^2 - b^2 - c^2 - \cdots}$ of $a + b + c + \cdots$.

2. **Theorem 2 (pp. 182–183): quantitative bound for the arithmetic mean.** For $N$ quantities,
   substituting $\alpha = \sqrt{N}/t$ and dividing by $N$ gives that the arithmetic mean of
   $x, y, z, \ldots$ differs from the arithmetic mean of $a, b, c, \ldots$ by at most
   $$\frac{1}{t}\sqrt{\frac{a_1 + b_1 + c_1 + \cdots}{N} - \frac{a^2 + b^2 + c^2 + \cdots}{N}}$$
   with probability strictly greater than $1 - t^2/N$.

3. **Theorem 3 (p. 183): Chebyshev's Weak Law of Large Numbers.** If the expectations of
   $U_1, U_2, U_3, \ldots$ and of $U_1^2, U_2^2, U_3^2, \ldots$ remain below a finite bound, then
   the square root in Theorem 2 stays bounded uniformly in $N$. Choosing $t$ large enough makes
   the deviation bound smaller than any prescribed $\varepsilon > 0$, after which letting
   $N \to \infty$ sends $t^2/N \to 0$, so the probability that the sample mean differs from the
   average expectation by less than $\varepsilon$ tends to $1$.

4. **Poisson's and Bernoulli's theorems (pp. 183–184).** Taking $U_k \in \{0, 1\}$ to be the
   indicator of an event $E$ in the $k$-th trial with probability $P_k$, both $\mathbb{E}[U_k]$
   and $\mathbb{E}[U_k^2]$ equal $P_k \le 1$. Theorem 3 immediately gives Poisson's law of large
   numbers (the frequency $\frac{1}{N}\sum_{k=1}^N U_k$ approaches the mean probability
   $\frac{1}{N}\sum_{k=1}^N P_k$ in probability) and, when all $P_k = p$ coincide, Bernoulli's
   theorem.

## What the Lean file proves

Every listed result is proved with no `sorry` and only Lean's standard axioms.

| Paper | Lean | Status |
|---|---|---|
| pp. 179–181 (discrete): exact variance of a sum of independent discrete quantities | `discrete_sum_sq_dev_eq` | proved |
| Theorem 1 (pp. 177–182, discrete product space): $P > 1 - 1/\alpha^2$ | `discrete_theorem_sum` | proved |
| General strict Chebyshev inequality (closed interval) | `chebyshev_ineq` | proved |
| pp. 179–181 (general): $\mathbb{E}[(\sum X_i - \sum a_i)^2] = \sum (a_{1,i} - a_i^2)$ | `integral_sq_sub_sum_eq` | proved |
| Theorem 1 (p. 177, general probability space): $P > 1 - 1/\alpha^2$ | `theorem_sum` | proved |
| Theorem 2 (p. 183): mean deviation bound with probability $> 1 - t^2/N$ | `theorem_mean_ineq` | proved |
| Theorem 3 (p. 183): Chebyshev's weak law of large numbers | `theorem_wlln` | proved |
| p. 184: Poisson's law of large numbers for events | `poisson_lln` | proved |
| p. 184: Bernoulli's theorem | `bernoulli_theorem` | proved |

How the formal statements match the paper:

- **Two-level formalization.** Because Chebyshev's proof of Theorem 1 on pp. 177–182 works
  explicitly on a finite product space with weights $p_\lambda q_\mu r_\nu \cdots$, we formalize
  Theorem 1 first in that exact discrete setting (`discrete_sum_sq_dev_eq` and
  `discrete_theorem_sum`), mirroring Eqs. (1)–(4) directly. We then formalize the general
  inequality and all four main results (`theorem_sum`, `theorem_mean_ineq`, `theorem_wlln`,
  `poisson_lln`, `bernoulli_theorem`) on an arbitrary probability space `(Ω, μ)`.
- **Strict inequality.** Chebyshev states $P > 1 - 1/\alpha^2$ and $P > 1 - t^2/N$ strictly, for
  the *closed* interval ("n'est pas $> 1$", p. 182; "ne surpassera pas", p. 183). Because the
  complementary event is the *strict* inequality $(Y - a)^2 > \alpha^2 V$, the strict bound
  $P > 1 - 1/\alpha^2$ holds unconditionally for every $\alpha > 0$: if the tail event has
  probability $0$ (in particular whenever $V = 0$), then $P = 1 > 1 - 1/\alpha^2$; if the tail
  event has positive probability, integrating $(Y - a)^2 - \alpha^2 V > 0$ over it gives a
  strictly positive integral, forcing $\mu(\text{tail}) < 1/\alpha^2$. Both `discrete_theorem_sum`
  and `chebyshev_ineq` (hence `theorem_sum` and `theorem_mean_ineq`) prove Chebyshev's exact
  strict inequalities without requiring $V > 0$.
- **Independence.** As is well known historically, Chebyshev never states "independent" in the
  verbal theorem statements; independence enters implicitly on p. 179 when he writes the joint
  probability of $(x_\lambda, y_\mu, z_\nu, \ldots)$ as the product $p_\lambda q_\mu r_\nu \cdots$.
  In the measure-theoretic results we assume pairwise independence (`IndepFun` / `IndepSet`),
  which is strictly weaker than mutual independence and suffices for the variance identity.
- **Parameter signs and sample size.** Chebyshev writes "whatever $\alpha$ may be" and "whatever
  $t$ may be"; we explicitly assume $0 < \alpha$ and $0 < t$, and $1 \le N$ in Theorem 2 (so that
  dividing by $N$ is well-defined).
- **Moment bound in Theorem 3.** Chebyshev assumes that both $\mathbb{E}[U_k]$ and
  $\mathbb{E}[U_k^2]$ remain below a finite limit. In `theorem_wlln` we assume only the uniform
  second-moment bound $\forall k, \int U_k^2\,d\mu \le M$, which already implies
  $|\mathbb{E}[U_k]| \le \sqrt{M}$ and bounds the radicand in Theorem 2 by $M$.
- **Convergence in probability.** Chebyshev's phrasing on pp. 183–184 ("the probability that the
  difference ... will be less than a given quantity, reduces to unity when $N$ becomes infinite")
  is formalized directly as
  `Tendsto (fun N ↦ μ.real {ω | |(∑ k ∈ range N, U k ω) / N - ...| < ε}) atTop (𝓝 1)`.
  Sequences are indexed from $0$ rather than $1$.
- **Mathlib usage.** The proofs use Mathlib's Bochner integral, `MemLp`, `IndepFun.integral_mul_eq_mul_integral`,
  `integral_pos_iff_support_of_nonneg_ae`, `setIntegral_le_integral`, and `measureReal_compl₀`.

## Remarks on the text

- **Proof gaps on p. 181.** Two minor gaps appear in Chebyshev's verbal proof of Theorem 1:
  1. Dividing by $a_1 + b_1 + c_1 + \cdots - a^2 - b^2 - c^2 - \cdots$ tacitly assumes the total
     variance is strictly positive (when it is zero, $P = 1 > 1 - 1/\alpha^2$ holds trivially).
  2. When reducing the sum equal to $1/\alpha^2$, Chebyshev says to discard all terms where the
     factor is $< 1$ and replace it by $1$ wherever it is $> 1$, omitting to mention that terms
     where the factor equals $1$ must also be discarded so that only terms satisfying Eq. (4)
     ($> 1$) remain. Discarding non-negative terms still decreases the sum, so the conclusion
     stands.
- **Russian original vs. French text.** The title page (p. 177) states that this is a translation
  from the Russian by N. de Khanikof, extracted from *Recueil des Sciences mathématiques*, t. II
  (*Matematicheskii Sbornik*, vol. 2, 1867).

## Errata in the original (1867 French printing)

- **p. 179.** In the summation ranges, printed $\nu + 1, 2, 3, \ldots, n\ldots$ instead of
  $\nu = 1, 2, 3, \ldots, n, \ldots$.
- **p. 180.** In line 3 of the display obtained after summing over $\lambda$ and substituting
  $a, a_1, 1$, the term $-2(a + b + c + \ldots) q_\mu r_\nu \ldots y_\mu$ is omitted; its summed
  counterpart $-2(a + b + c + \ldots) b r_\nu \ldots$ reappears after summing over $\mu$.
- **p. 182.** In the middle display giving the two limits of $x + y + z \ldots$, the second line
  prints italic $a$ instead of $\alpha$:
  $a + b + c + \ldots - a\sqrt{a_1 + b_1 + c_1 + \ldots - a^2 - b^2 - c^2 - \ldots}$.
- **p. 183.** Prints "les moyennes des quantités $a_1, b_1, c_1, \ldots$ et $a_1^2, b_1^2, c_1^2 \ldots$";
  the second list should read $a^2, b^2, c^2, \ldots$.
- **p. 184.** Prints "les espérances mathématiques des quantités $U_1 + U_2 + U_3 + \ldots + U_N$"
  (with plus signs) instead of the comma-separated list $U_1, U_2, U_3, \ldots, U_N$.

## To check

- **Russian original.** Compare the 1867 Russian text in *Matematicheskii Sbornik* vol. 2 (1867),
  pp. 1–9 («О средних величинах») against Khanikof's French text to see which of the five
  misprints above were introduced in the French typesetting and whether the Russian text differs
  in any wording.
- **Collected works.** Verify the reprint citation in Chebyshev's *Œuvres* / *Polnoe sobranie
  sochinenii* (cited in Markov 1906 as *Works of P. L. Chebyshev*, vol. I).
- **Existing English translations.** Check whether a published English translation (for example in
  D. E. Smith, *A Source Book in Mathematics*, 1929) exists and record its bibliographic details
  in `existing_translations` if verified.
