## Background

Sergei Natanovich Bernstein (1880–1968), born in Odessa and trained in Paris and Göttingen before
teaching at Kharkov University (and later in Leningrad and Moscow), was a founding figure of
constructive approximation theory and made major contributions to partial differential equations and
probability theory.

Weierstrass proved in 1885 that every continuous function on a compact real interval is a uniform
limit of polynomials, using convolution with the heat kernel. Over the next quarter-century many
other proofs appeared (Runge, Picard, Volterra, Lebesgue, Landau, de la Vallée Poussin). In this
celebrated two-page French note published in the *Communications of the Société mathématique de
Kharkow* (1912), Bernstein gave the first **explicit, completely constructive polynomial operator**
producing approximating polynomials directly from the sample values of $f$, and derived its
convergence from a single elementary fact of probability theory: Bernoulli's weak law of large
numbers.

The polynomials introduced in this note—now called **Bernstein polynomials**—subsequently became
central objects in approximation theory (positive linear operators, Korovkin's theorem, saturation
theory) and, decades later, the mathematical foundation of **Bézier curves** in computer-aided
geometric design.

## What the paper does

Let $f$ be a bounded (in particular, continuous) real-valued function on $[0, 1]$.

1. **Probabilistic construction of $B_n(f)$.** Consider $n$ independent Bernoulli trials, each
   having success probability $x \in [0, 1]$. The probability of observing $k$ successes is
   $$p_{n,k}(x) = \binom{n}{k} x^k (1 - x)^{n - k}.$$
   If a player receives payoff $f(k/n)$ when $k$ successes occur, the expected payoff is the
   polynomial of degree at most $n$
   $$B_n(f)(x) = \sum_{k=0}^n f\!\left(\frac{k}{n}\right) \binom{n}{k} x^k (1 - x)^{n - k}.$$

2. **Binomial moments and Bernoulli's theorem (Chebyshev step).** The binomial weights satisfy
   $$\sum_{k=0}^n p_{n,k}(x) = 1, \qquad
     \sum_{k=0}^n \frac{k}{n}\, p_{n,k}(x) = x, \qquad
     \sum_{k=0}^n \left(\frac{k}{n} - x\right)^2 p_{n,k}(x) = \frac{x(1 - x)}{n} \le \frac{1}{4n}.$$
   By Chebyshev's inequality, for every $\delta > 0$, the probability that the empirical frequency
   $k/n$ deviates from $x$ by at least $\delta$ satisfies
   $$\sum_{|k/n - x| \ge \delta} p_{n,k}(x) \le \frac{x(1 - x)}{n \delta^2} \le \frac{1}{4 n \delta^2}.$$

3. **Splitting the expectation.** Writing
   $B_n(f)(x) - f(x) = \sum_{k=0}^n (f(k/n) - f(x))\, p_{n,k}(x)$ and splitting the sum into
   $|k/n - x| < \delta$ and $|k/n - x| \ge \delta$:
   - On the near terms, $|f(k/n) - f(x)| < \varepsilon$, contributing at most $\varepsilon$.
   - On the tail terms, $|f(k/n) - f(x)| \le 2M$ (where $M = \sup_{[0,1]} |f|$), contributing at
     most $2M \cdot \frac{1}{4 n \delta^2} = \frac{M}{2 n \delta^2}$.
   Hence
   $$|B_n(f)(x) - f(x)| \le \varepsilon + \frac{M}{2 n \delta^2}.$$

4. **Weierstrass's theorem and extensions.** When $f$ is continuous on $[0, 1]$, it is bounded and
   uniformly continuous, so given $\varepsilon > 0$ we may choose $\delta > 0$ independent of $x$
   for $\varepsilon/2$ and then take $n$ large enough that $M/(2 n \delta^2) < \varepsilon/2$,
   proving uniform convergence $B_n(f) \to f$ on $[0, 1]$. The same argument yields pointwise
   convergence at any point of continuity of a bounded function, and affine rescaling extends
   Weierstrass's theorem to any compact interval $[a, b]$.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| $B_n(f)$ as an algebraic polynomial in $\mathbb{R}[X]$ | `bernsteinPoly_eval` | proved |
| Equivalence with Mathlib's `bernsteinApproximation` | `bernsteinOp_eq_bernsteinApproximation` | proved |
| Partition of unity $\sum_{k=0}^n p_{n,k}(x) = 1$ | `binomial_sum_eq_one` | proved |
| Mean $\sum_{k=0}^n (k/n)\, p_{n,k}(x) = x$ ($n > 0$) | `binomial_mean` | proved |
| Variance $\sum_{k=0}^n (k/n - x)^2 p_{n,k}(x) = x(1-x)/n$ ($n > 0$) | `binomial_variance` | proved |
| Uniform variance bound $\le 1/(4n)$ | `binomial_variance_le` | proved |
| Bernoulli / Chebyshev tail bound $\le x(1-x)/(n\delta^2)$ | `bernoulli_tail_bound` | proved |
| Uniform tail bound $\le 1/(4n\delta^2)$ | `bernoulli_tail_bound_uniform` | proved |
| Pointwise quantitative error bound $\varepsilon + M/(2n\delta^2)$ | `bernsteinOp_sub_abs_le` | proved |
| Uniform quantitative bound on $[0, 1]$ | `bernsteinOp_sub_abs_le_uniform` | proved |
| Pointwise convergence at any continuity point of a bounded function | `bernsteinOp_tendsto_at_continuousWithinAt` | proved |
| Main theorem: $B_n(f) \to f$ uniformly on $[0, 1]$ (`TendstoUniformlyOn`) | `bernstein_weierstrass_unit_interval` | proved |
| Main theorem: $\varepsilon$–$N$ uniform convergence on $[0, 1]$ | `bernstein_weierstrass_unit_interval_eps` | proved |
| Weierstrass approximation on any compact interval $[a, b]$ | `weierstrass_approximation_Icc` | proved |
| Positivity: $f \ge 0 \implies B_n(f) \ge 0$ on $[0, 1]$ | `bernsteinOp_nonneg` | proved |
| Monotonicity: $f \le g \implies B_n(f) \le B_n(g)$ on $[0, 1]$ | `bernsteinOp_mono` | proved |
| Endpoint interpolation $B_n(f)(0) = f(0)$ | `bernsteinOp_zero` | proved |
| Endpoint interpolation $B_n(f)(1) = f(1)$ ($n > 0$) | `bernsteinOp_one` | proved |

### How the formal statements match the paper

- **Bernstein operator and polynomial representation.** The Lean file defines both the polynomial
  `bernsteinPoly f n : ℝ[X]` (via Mathlib's `bernsteinPolynomial`, by Kim Morrison in
  `Mathlib/RingTheory/Polynomial/Bernstein.lean`) and the explicit real sum `bernsteinOp f n x`,
  proves they agree everywhere (`bernsteinPoly_eval`), and proves that on the unit interval
  `bernsteinOp` coincides with Mathlib's `bernsteinApproximation` (by Kim Morrison in
  `Mathlib/Analysis/SpecialFunctions/Bernstein.lean`).
- **Algebraic identities vs. probabilistic proof.** The three binomial moment identities
  (`binomial_sum_eq_one`, `binomial_mean`, `binomial_variance`) are derived from Mathlib's
  polynomial identities `bernsteinPolynomial.sum`, `bernsteinPolynomial.sum_smul`, and
  `bernsteinPolynomial.variance`. Because they are polynomial identities, they hold for all
  $x \in \mathbb{R}$; the probabilistic interpretation (nonnegative weights summing to $1$) applies
  when $x \in [0, 1]$.
- **Direct formalization of Bernstein's proof.** Rather than merely re-exporting Mathlib's
  `bernsteinApproximation_uniform` or `exists_polynomial_near_of_continuousOn`, the Lean file
  formalizes each step of Bernstein's 1912 argument directly: the Chebyshev tail bound, the
  splitting of the sum into near and far indices to obtain $\varepsilon + M/(2n\delta^2)$,
  pointwise convergence at continuity points of bounded functions, uniform convergence on $[0, 1]$,
  and affine rescaling to an arbitrary compact interval $[a, b]$.
- **The $n = 0$ edge case.** Because division by zero in Lean satisfies `0 / 0 = 0`, we have
  `bernsteinOp f 0 x = f 0` for all $x$. Thus `bernsteinOp_zero` holds for all $n \in \mathbb{N}$,
  while `binomial_mean`, `binomial_variance`, `bernoulli_tail_bound`, and `bernsteinOp_one`
  explicitly require $0 < n$.
- **Shape-preserving properties.** Although not emphasized as separate theorems in the two-page
  note, positivity (`bernsteinOp_nonneg`), monotonicity (`bernsteinOp_mono`), and endpoint
  interpolation (`bernsteinOp_zero`, `bernsteinOp_one`) are immediate structural properties of
  Bernstein's operator and are included for completeness.

## To check

- **Original notation and exact wording.** This entry was written without consulting a scan of the
  1912 original (no scan is hosted because the work remains in copyright in Russia). In particular,
  verify against a physical copy or Bernstein's *Sobranie sochinenii* (vol. 1, 1952, pp. 105–106)
  whether Bernstein denotes the function by $F(x)$ and the approximating polynomial by $E_n(x)$ or
  $B_n(x)$, whether the summation index is $m$ or $k$, and the exact form in which he invokes
  Bernoulli's theorem (Chebyshev's bound vs. an appeal to the qualitative law of large numbers
  uniform in $x$).
- **Publication year / volume span.** Volume 13 of the 2nd series of *Communications de la Société
  mathématique de Kharkow* spanned 1912–1913; verify the exact issue date and pagination (pp. 1–2)
  on a scan.
- **Multivariate remark.** Verify the exact scope of Bernstein's closing remark about extending the
  proof to continuous functions of several variables.
- **English translations.** Check whether a published English translation exists (for example in
  expository or historical collections on approximation theory).
