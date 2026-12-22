## Background

Ivan Matveyevich Vinogradov (1891–1983), director of the Steklov Mathematical Institute from 1934
until his death, transformed analytic number theory through his method of trigonometric sums. His
four-page announcement *«Представление нечетного числа суммой трех простых чисел»* (*Doklady
Akademii Nauk SSSR* **15** (1937), no. 6–7, 291–294; expanded later that year in *Matematicheskii
Sbornik* **2(44)**, 179–195) resolved the **ternary Goldbach problem** for all sufficiently large
odd integers — a problem open since Christian Goldbach's 1742 letter to Euler.

Two earlier milestones framed Vinogradov's breakthrough:
- **Hardy and Littlewood (1923)** introduced the circle method and proved the asymptotic formula
  for the number of representations of a large odd integer $N$ as a sum of three primes, but only
  *conditionally* on the Generalized Riemann Hypothesis (GRH), which they needed to control the
  prime exponential sum $S(\alpha) = \sum_{p \le N} e(p\alpha)$ away from rationals of small
  denominator.
- **Schnirelmann (1930)** (see the companion entry
  `1930-schnirelmann-additive-properties-numbers`) achieved the first *unconditional* advance by
  proving via Brun's sieve and lower asymptotic density that every integer $\ge 2$ is a sum of at
  most $L$ primes for some absolute constant $L$.

Vinogradov eliminated GRH completely by inventing a new method for estimating exponential sums over
primes $\sum_{p \le N} e(p\alpha)$ on the minor arcs: decomposing prime indicator sums into
Type I (linear) and Type II (bilinear) sums via the sieve of Eratosthenes and bounding general
bilinear sums $\sum_{m \le M} \sum_{n \le N} a_m b_n e(\alpha m n)$ by Cauchy–Schwarz and
rational-approximation spacing. (In 2013, Harald Helfgott sharpened the circle-method estimates and
combined them with finite verification to settle the ternary Goldbach conjecture for *all* odd
integers $N \ge 7$.)

## What the paper does

1. **Circle-method integral and singular series (§1).**
   Setting $e(x) = e^{2\pi i x}$ and $S(\alpha) = \sum_{p \le N} e(p\alpha)$ (or the von Mangoldt
   sum $S_\Lambda(\alpha) = \sum_{n \le N} \Lambda(n) e(n\alpha)$), orthogonality on $[0, 1]$ gives
   the exact identity
   $$
     r_3(N) = \int_0^1 S(\alpha)^3 e(-N\alpha)\, d\alpha,
   $$
   together with Parseval's identity $\int_0^1 |S(\alpha)|^2\, d\alpha = \pi(N)$. Dissecting
   $[0, 1]$ into **major arcs** around rationals $a/q$ with small $q$ and **minor arcs** where
   $|\alpha - r/q| \le 1/q^2$ for an intermediate denominator $q$, the major arcs contribute the main
   term $\frac{1}{2} \mathfrak{S}(N) N^2 / (\ln N)^3$ (or $\frac{1}{2} \mathfrak{S}(N) N^2$ for the
   $\Lambda$-weighted count), where the **ternary Goldbach singular series** is
   $$
     \mathfrak{S}(N) = \sum_{q=1}^{\infty} \frac{\mu(q)}{\varphi(q)^3}\, c_q(-N)
       = \prod_{p \mid N} \left(1 - \frac{1}{(p-1)^2}\right)
         \prod_{p \nmid N} \left(1 + \frac{1}{(p-1)^3}\right),
   $$
   expressed via Ramanujan sums $c_q(n) = \sum_{(a, q) = 1} e(an/q)$. The factor at $p = 2$ forces
   $\mathfrak{S}(N) = 0$ for every even $N$ and $\mathfrak{S}(N) > 1$ for every odd $N$.
2. **Bilinear exponential-sum bounds and minor-arc savings (§2).**
   To bound $S(\alpha)$ on the minor arcs without GRH, Vinogradov splits the prime sum (using
   sieve / Möbius-style decompositions, later streamlined by Vaughan's 1977 identity) into linear
   sums and bilinear sums $\sum_{m \le M} \sum_{n \le N} a_m b_n e(\alpha m n)$. Applying
   Cauchy–Schwarz, expanding the inner geometric series via
   $|\sum_{n=1}^N e(n\theta)| \le \min(N, (2\|\theta\|)^{-1})$, and using the well-spacing of
   $\{\alpha d\}$ modulo $1$ when $|\alpha - r/q| \le 1/q^2$ yields a power-saving bound in
   $(q^{-1} + M^{-1} + N^{-1} + q/(MN))^{1/2} \sqrt{\ln q}$. Combined with Parseval's identity
   on the minor arcs and the Siegel–Walfisz theorem on the major arcs, this yields
   $r_3(N) = \frac{1}{2} \mathfrak{S}(N) \frac{N^2}{(\ln N)^3} + O\!\left(\frac{N^2}{(\ln N)^{3+c}}\right)$,
   so $r_3(N) > 0$ for all sufficiently large odd $N$.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| §1: Orthogonality $\int_0^1 e(k\alpha)\, d\alpha = [k = 0]$ | `integral_e_int` | proved |
| §1: Exact ternary circle-method identities ($r_3(N)$ and $R_3(N)$) | `circle_method_ternary_weighted`, `circle_method_goldbach3`, `circle_method_mangoldt3` | proved |
| §1: Parseval / mean-square identities ($\int_0^1 |S(\alpha)|^2 = \pi(N)$) | `expSum_parseval`, `primeSum_parseval`, `mangoldtSum_parseval` | proved |
| Exact Dirichlet-kernel & Jordan bounds ($\min(N, 1/(2\|\alpha\|))$) | `norm_one_sub_e`, `four_mul_distInt_le_norm_one_sub_e`, `norm_geom_sum_le_inv_sin`, `norm_geom_sum_le_min` | proved |
| Ramanujan sums $c_q(n)$: symmetry, reality, prime & prime-power formulas | `ramanujanSum_neg`, `ramanujanSum_im_eq_zero`, `ramanujanSum_prime_pow`, `ramanujanSum_prime`, `ramanujanSum_prime_pow_sq_zero` | proved |
| Ramanujan sums: multiplicativity, squarefree product, Kluyver formula, $\gcd$ bound | `ramanujanSum_mul_of_coprime`, `ramanujanSum_of_squarefree`, `ramanujanSum_kluyver_of_squarefree`, `norm_ramanujanSum_le_gcd` | proved |
| §1: Multiplicativity & prime evaluation of singular-series terms $A(N, q)$ | `singularTerm_eq_zero_of_not_squarefree`, `singularTerm_prime`, `singularTerm_mul_of_coprime`, `singularTerm_of_squarefree` | proved |
| §1: Unconditional absolute convergence of $\mathfrak{S}(N)$ | `summable_abs_singularTerm`, `summable_singularTerm` | proved |
| §1: Exact Euler product theorem $\prod_{p \le M} \text{eulerFactor}(N, p) \to \mathfrak{S}(N)$ | `singularSeries_eq_euler_product` | proved |
| §1: Parity dichotomy ($\mathfrak{S}(N) = 0$ for even $N$; $\mathfrak{S}(N) \ge 75/64 > 1$ for odd $N$) | `singularSeries_even_eq_zero`, `singularSeries_odd_ge`, `singularSeries_odd_gt_one`, `singularSeries_odd_pos` | proved |
| §2: Vinogradov reciprocal spacing sum bound (harmonic and $\log$ forms) | `vinogradov_spacing_sum`, `vinogradov_spacing_sum_log` | proved |
| §2: Vinogradov's bilinear exponential-sum inequality (harmonic and $\log$ forms) | `vinogradov_bilinear_bound`, `vinogradov_bilinear_bound_log` | proved |

### Notes on the formalization

- **Circle method and Parseval (§1).** Both `circle_method_goldbach3` and `circle_method_mangoldt3`
  are derived as direct corollaries of the general weighted identity `circle_method_ternary_weighted`,
  and `primeSum_parseval` / `mangoldtSum_parseval` follow from the general `expSum_parseval`.
- **Dirichlet kernel via Jordan's inequality.** `norm_one_sub_e` proves
  $\|1 - e(\alpha)\| = 2|\sin(\pi\alpha)|$ directly from Euler's formula, and
  `four_mul_distInt_le_norm_one_sub_e` combines integer periodicity of $|\sin(\pi\alpha)|$ with
  Mathlib's `Real.mul_le_sin` to obtain $4\|\alpha\| \le \|1 - e(\alpha)\|$ and hence
  $\|\sum_{n=1}^N e(n\alpha)\| \le \min(N, (2\|\alpha\|)^{-1})$ (`norm_geom_sum_le_min`).
- **Ramanujan sums.** Multiplicativity (`ramanujanSum_mul_of_coprime`) is proved via the Chinese
  Remainder Theorem map $(a_1, a_2) \mapsto (a_1 q_2 + a_2 q_1) \bmod q_1 q_2$, avoiding manual
  surjectivity by matching cardinalities $\varphi(q_1)\varphi(q_2) = \varphi(q_1 q_2)$ with
  `Finset.surjOn_of_injOn_of_card_le`. The exact prime-power identity `ramanujanSum_prime_pow`
  yields `ramanujanSum_prime`, `ramanujanSum_prime_pow_sq_zero`, the squarefree Kluyver/Hölder
  formula `ramanujanSum_kluyver_of_squarefree`, and the universal bound
  $\|c_q(n)\| \le \gcd(q, |n|)$ (`norm_ramanujanSum_le_gcd`).
- **Singular series convergence, Euler product, and explicit positivity.** Absolute summability
  (`summable_abs_singularTerm`) is proved without needing lower bounds on $\varphi(q)$, by
  expressing the sum of $|A(N, q)|$ over squarefree $q$ with prime factors $\le M$ as the finite
  Euler product $\prod_{p \le M}(1 + |A(N, p)|) \le \exp(\sum_{m=1}^\infty 1/m^2)$. The same
  squarefree bijection gives the exact Euler product limit `singularSeries_eq_euler_product` via
  `HasSum.comp` on $D'(M) = \{q \text{ squarefree} : P^+(q) \le M\} \cup \{0, \ldots, M\}$. For
  odd $N$, isolating $p = 2, 3, 5$ and bounding $\prod_{7 \le p \le M}(1 - (p-1)^{-2})$ below by
  the telescoping product $\prod_{m=6}^M (1 - m^{-2}) = \frac{5}{6}\frac{M+1}{M} \ge \frac{5}{6}$
  yields the explicit uniform bound $\mathfrak{S}(N) \ge 2 \cdot \frac{3}{4} \cdot \frac{15}{16}
  \cdot \frac{5}{6} = \frac{75}{64} > 1$ (`singularSeries_odd_ge`, `singularSeries_odd_gt_one`).
- **Bilinear exponential-sum bound (§2).** Centering the error $\theta j$ around $(q - 1)/2$ inside
  each block of length $q$ keeps $|\beta + \alpha j - (b + r j)/q| < 1/q$, so the reciprocal
  spacing sum is bounded cleanly by $(\lfloor M/q \rfloor + 1)(3N + q H_q)$ (`vinogradov_spacing_sum`,
  with logarithmic form via Mathlib's `harmonic_le_one_add_log`). In `vinogradov_bilinear_bound`,
  Cauchy–Schwarz over $n \in \{1, \ldots, N\}$, expansion of the $L^2$ mean over $m_1, m_2$, and
  AM-GM decoupling $\|a_{m_1}\|\|a_{m_2}\| \le (\|a_{m_1}\|^2 + \|a_{m_2}\|^2)/2$ yield
  $$
    \left\|\sum_{m=1}^M \sum_{n=1}^N a_m b_n e(\alpha m n)\right\|^2
      \le \left(\sum_{m=1}^M |a_m|^2\right)\left(\sum_{n=1}^N |b_n|^2\right)
          \left(N + 2\left(\left\lfloor\frac{M}{q}\right\rfloor + 1\right)(3N + q H_q)\right).
  $$

## What is not formalized

- **Siegel–Walfisz theorem and major-arc asymptotic:** Evaluating the major-arc integral
  $\int_{\mathfrak{M}} S_\Lambda(\alpha)^3 e(-N\alpha)\, d\alpha = \frac{1}{2}\mathfrak{S}(N) N^2 + O(N^2 (\ln N)^{-A})$
  requires the Siegel–Walfisz theorem on primes in arithmetic progressions modulo $q \le (\ln N)^B$
  (uniform zero-free regions for Dirichlet $L$-functions and Siegel's ineffective bound).
- **Sieve / Vaughan combinatorial decomposition of $S_\Lambda(\alpha)$ on the minor arcs:**
  Decomposing $\sum_{n \le N} \Lambda(n) e(n\alpha)$ into Type I and Type II bilinear sums and
  assembling the full minor-arc saving $\sup_{\alpha \in \mathfrak{m}} |S_\Lambda(\alpha)| \ll N (\ln N)^{-A}$
  to deduce the final existence theorem $r_3(N) > 0$ for all sufficiently large odd $N$.
- **Copyright status:** Because I. M. Vinogradov died in 1983, the 1937 Russian paper remains in
  copyright, so no `translation.md` is included.
