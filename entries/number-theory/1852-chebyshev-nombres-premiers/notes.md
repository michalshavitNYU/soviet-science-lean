## Background

Pafnuty Lvovich Chebyshev (1821–1894) presented this memoir to the Imperial Academy of Sciences of
Saint Petersburg in 1850; it appeared in the *Mémoires présentés à l'Académie Impériale des
Sciences de Saint-Pétersbourg par divers savants* (t. VII, 1854, pp. 15–33) and in Joseph
Liouville's *Journal de Mathématiques Pures et Appliquées* (1re série, t. 17, 1852, pp. 366–390,
signed "M. Tchebichef"). Together with Chebyshev's earlier 1848 memoir (published 1851/1852), it
founded the quantitative theory of the distribution of prime numbers, establishing the true order of
magnitude $\pi(x) \asymp x / \log x$ forty-four years before Hadamard and de la Vallée Poussin
proved the Prime Number Theorem (1896), and giving the first rigorous proof of Joseph Bertrand's
1845 conjecture (*postulatum*, *Journal de l'École Polytechnique*, cahier 30, 1845).

## What the paper does

1. **§ I (pp. 366–369).** Frames the memoir around three problems: Bertrand's postulate ($a < p < 2a - 2$
   for $a > 3$), a convergence criterion and remainder estimation method for prime series
   $\sum_p F(p)$ (contrasting $\sum_p \frac{1}{p \log p} \le 1.73$ with the divergent
   $\sum_n \frac{1}{n \log n}$), and explicit two-sided bounds on the prime-counting function
   $\pi(x)$.
2. **§ II (pp. 369–371).** Introduces $\theta(z) = \sum_{p \le z} \log p$,
   $\psi(z) = \sum_{m \ge 1} \theta(z^{1/m})$, and $T(x) = \log([x]!)$ (Eq. (3)), and proves the
   fundamental identity $T(x) = \sum_{n \ge 1} \psi(x/n)$ (Eq. (2)) by comparing the exponent of
   every prime $a$ dividing $[x]!$.
3. **§ III (pp. 371–374).** Expands the linear combination
   $T(x) + T(x/30) - T(x/2) - T(x/3) - T(x/5) = \sum_{n \ge 1} A_n \psi(x/n)$ (Eq. (4)). Because
   the $30$-periodic coefficients $A_n$ take only the values $1, 0, -1$ with nonzero values strictly
   alternating $+1, -1, +1, -1, \ldots$ starting at $n = 1, 6, 7, 10, \ldots$, monotonicity of $\psi$
   immediately yields
   $$\psi(x) - \psi(x/6) \le T(x) + T(x/30) - T(x/2) - T(x/3) - T(x/5) \le \psi(x).$$
4. **§ IV (pp. 374–376).** Applies Stirling's two-sided inequalities for $\log([x]!)$ and
   $\log(([x]+1)!)$ to obtain
   $$\log\sqrt{2\pi} + x\log x - x - \frac{1}{2}\log x < T(x) < \log\sqrt{2\pi} + x\log x - x + \frac{1}{2}\log x + \frac{1}{12}$$
   for $x \ge 1$. Because $1 + \frac{1}{30} = \frac{1}{2} + \frac{1}{3} + \frac{1}{5} = \frac{31}{30}$,
   the $x\log x$ and $-x$ terms cancel identically in the $30$-combination, leaving the linear main
   term $A x$ with Chebyshev's constant
   $$A = \log\frac{2^{1/2} 3^{1/3} 5^{1/5}}{30^{1/30}} \approx 0.92129202$$
   (Eq. (5)). Simplifying the error terms yields bounds valid for all $x \ge 1$:
   $$A x - \frac{5}{2}\log x - 1 < T(x) + T(x/30) - T(x/2) - T(x/3) - T(x/5) < A x + \frac{5}{2}\log x.$$
5. **§ V (pp. 377–379).** Combines §§ III–IV to get $\psi(x) > A x - \frac{5}{2}\log x - 1$ and
   $\psi(x) - \psi(x/6) < A x + \frac{5}{2}\log x$. Introduces the auxiliary function
   $f(x) = \frac{6}{5}Ax + \frac{5}{4\log 6}\log^2 x + \frac{5}{4}\log x$, which satisfies the
   exact functional equation $f(x) - f(x/6) = A x + \frac{5}{2}\log x$, and telescopes $x \mapsto x/6$
   down to $[1/6, 1)$ to deduce $\psi(x) < f(x) + 1$. Using
   $\psi(x) - 2\psi(\sqrt{x}) \le \theta(x) \le \psi(x) - \psi(\sqrt{x})$ (Eq. (6)), Chebyshev
   obtains explicit bounds $\theta_2(x) < \theta(x) < \theta_1(x)$ for all $x \ge 1$ (Eq. (7)).
6. **§ VI (pp. 379–382).** Uses $m \log l < \theta(L) - \theta(l) < m \log L$ to guarantee more
   than $k$ primes in $(l, L]$ whenever $l = \frac{5}{6}L - 2\sqrt{L} - \frac{25\log^2 L}{16\log 6 \cdot A}
   - \frac{5}{6A}(\frac{25}{4} + k)\log L - \frac{25}{6A} \ge 1$. For $k = 0$ and $L = 2a - 3$, the
   condition $a < l$ holds for all $a > 160$ (the largest root lies between $159$ and $160$),
   proving Bertrand's postulate $a < p < 2a - 2$ for $a > 160$; values $3 < a \le 160$ are checked
   directly from prime tables.
7. **§ VII (pp. 382–386).** Expresses $U = \sum_{l \le p \le L} F(p)$ via
   $\frac{\theta(x) - \theta(x-1)}{\log x}$, sums by parts, and substitutes Eq. (8)
   ($\theta_2 < \theta < \theta_1$) when $F(x)/\log x$ is positive and decreasing, obtaining
   Eq. (9). Deduces that $\sum_p F(p)$ converges if and only if $\sum_n F(n)/\log n$ converges
   (*Théorème*, p. 384), and applies it to $\sum_p \frac{1}{p\log p}$,
   $\sum_p \frac{1}{p\log^2(\log p)}$ (convergent) and $\sum_p \frac{1}{p}$,
   $\sum_p \frac{1}{p\log(\log p)}$ (divergent).
8. **§ VIII (pp. 387–389).** Lets $L \to \infty$ in Eq. (9) to obtain remainder bounds (Eq. (10))
   and evaluates $\sum_p \frac{1}{p\log p} \approx 1.63$ to within $0.1$ (modern value
   $\approx 1.636616$).
9. **§ IX (pp. 389–390).** Specializes Eq. (9) to $F(x) = 1$, $l = 2$, obtaining explicit lower
   and upper bounds on $\pi(L)$ (Eq. (11)) whose half-difference divided by half-sum tends to
   $\frac{1}{11} < \frac{1}{10}$ as $L \to \infty$.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| § II, Eq. (3): $\psi(x) = \sum_{m \ge 1} \theta(x^{1/m})$ | `psi_eq_sum_theta` | proved |
| § II, Eq. (2): $T(x) = \sum_{n \ge 1} \psi(x / n)$ | `T_eq_sum_psi` | proved |
| § III, Eq. (4): 30-combination $= \sum A_n \psi(x / n)$ | `T_combination_eq_sum_coeffA_psi` | proved |
| § III (pp. 372–373): $30$-periodicity of $A_n$ | `coeffA_periodic` | proved |
| § III (p. 374): $\psi(x) - \psi(x/6) \le \dots \le \psi(x)$ | `T_combination_bounds_psi` | proved |
| § IV (p. 374): Stirling two-sided bounds on $T(x)$ | `T_stirling_bounds` | proved |
| § IV, Eq. (5): $A = \log\frac{2^{1/2}3^{1/3}5^{1/5}}{30^{1/30}}$ and $0.92129202 < A < 0.92129203$ | `chebyshevA_eq_log`, `chebyshevA_bounds` | proved |
| § IV (pp. 375–376): bounds on the 30-combination ($x \ge 30$ and $x \ge 1$) | `T_combination_bounds_large`, `T_combination_bounds` | proved |
| § V (pp. 377–378): explicit lower and upper bounds on $\psi(x)$ | `psi_gt`, `psi_lt` | proved |
| § V, Eq. (6): $\psi(x) - 2\psi(\sqrt{x}) \le \theta(x) \le \psi(x) - \psi(\sqrt{x})$ | `theta_bounds_psi` | proved |
| § V, Eq. (7): $\theta_2(x) < \theta(x) < \theta_1(x)$ for all $x \ge 1$ | `theta_bounds_eq7` | proved |
| § VI (pp. 380–381): primes in $(l, L]$ for Chebyshev's $l(L, k)$ | `card_primes_Ioc_gt`, `exists_prime_in_chebyshev_interval` | proved |
| § I & § VI (pp. 366, 381–382): Bertrand's postulate ($a < p < 2a - 2$ for $a > 3$, and $n < p \le 2n$ for $n \ge 1$) | `bertrand_postulate_sharp`, `bertrand_postulate` | proved |
| § VII, Eq. (9): summation-by-parts bounds for $\sum_{l \le p \le L} F(p)$ | `sum_primes_bounds` | proved |
| § VII, *Théorème* (p. 384): $\sum_p F(p)$ converges iff $\sum_n F(n)/\log n$ converges | `summable_primes_iff` | proved |
| § VII (p. 386): $\sum_p \frac{1}{p\log p}$ converges; $\sum_p \frac{1}{p}$ diverges | `summable_one_div_prime_mul_log`, `not_summable_one_div_prime` | proved |
| § IX, Eq. (11) (pp. 389–390): explicit bounds on $\pi(L)$ and $1/11$ ratio limit | `primeCounting_bounds_eq11`, `piUpper_piLower_ratio_tendsto` | proved |
| § IX (pp. 389–390): $A \frac{x}{\log x} \lesssim \pi(x) \lesssim \frac{6}{5} A \frac{x}{\log x}$ | `primeCounting_chebyshev_bounds` | proved |

### How the formal statements match the paper

- **Definitions and Mathlib connections.** We use Mathlib's `Chebyshev.theta` and `Chebyshev.psi`
  (`Mathlib.NumberTheory.Chebyshev`, by Alastair Irving, Terry Tao, and Ruben Van de Velde),
  which agree identically with Chebyshev's $\theta(x)$ and $\psi(x)$ (and vanish for $x < 2$).
  Chebyshev's $T(x) = \log([x]!)$ is defined as `T x := Real.log (Nat.factorial ⌊x⌋₊)`, which
  automatically vanishes for $x < 2$, matching Chebyshev's remark on p. 371.
- **Faithfulness to the 1852 proof.** Every major result is proved following Chebyshev's actual
  1852 architecture rather than modern shortcuts:
  - `T_eq_sum_psi` (Eq. (2)) is proved by double-counting divisors via `vonMangoldt_sum`;
  - `T_combination_bounds_psi` (§ III) sums blocks of $30$ using the exact sign alternation of
    $A_n \pmod{30}$;
  - `T_stirling_bounds` (§ IV) derives Chebyshev's two-sided Stirling bounds on $\log(a!)$ from
    Mathlib's `Stirling.le_log_factorial_stirling` and Robbins' stepwise bound
    `Stirling.log_stirlingSeq_sdiff_le` (`Mathlib.Analysis.SpecialFunctions.Stirling`, by Moritz
    Firsching, Fabian Kruse, and Nikolas Kuhn);
  - `T_combination_bounds` verifies the $1 \le x < 30$ range via exact integer inequalities on
    `Fin 30` (using $\frac{5}{2} < e^A < \frac{13}{5}$, verified by $30$th powers) plus convexity;
  - `psi_lt` (§ V) telescopes Chebyshev's exact auxiliary function $f(x)$ via $x \mapsto x/6$;
  - `bertrand_postulate_sharp` (§ VI) applies Chebyshev's exact interval bound at $L = 2a - 3$ for
    $a > 160$ (avoiding Mathlib's Erdős-style `Nat.bertrand`) and checks $4 \le a \le 160$ using
    the eight-prime ladder $5, 7, 11, 13, 23, 43, 83, 163$;
  - `summable_primes_iff`, `primeCounting_bounds_eq11`, and `piUpper_piLower_ratio_tendsto`
    follow §§ VII and IX verbatim via summation by parts with $\theta_1$ and $\theta_2$.
  - Only `primeCounting_chebyshev_bounds` invokes Mathlib's Abel summation identity
    `Chebyshev.primeCounting_eq_theta_div_log_add_integral` and remainder estimate
    `Chebyshev.integral_theta_div_log_sq_isLittleO` to convert Eq. (7) into the sharp asymptotic
    constants $A \approx 0.92129$ and $\frac{6}{5}A \approx 1.10555$ (improving on Mathlib's
    $\log 2 \approx 0.693$ and $\log 4 \approx 1.386$).
- **Subtlety in § IV (p. 375).** Chebyshev asserts that $a \le x < a + 1$ with $a \ge 1$
  "evidently implies" $g(x) \le g(a + 1)$ for $g(t) = t\log t - t - \frac{1}{2}\log t$. In fact
  $g'(1) = -\frac{1}{2} < 0$, so $g$ is *not* monotone on $[1, 2]$ (it has a minimum near
  $t \approx 1.4296$). However, $g''(t) = \frac{1}{t} + \frac{1}{2t^2} > 0$, so $g$ is strictly
  convex on $(0, \infty)$; since $g(1) = -1 < \frac{3}{2}\log 2 - 2 = g(2)$ and $g' > 0$ on
  $[2, \infty)$, the inequality $g(x) \le g(a + 1)$ holds for all $x \ge 1$ nonetheless. Our
  helper lemma `lower_stirling_le` proves this rigorously via convexity.
- **Explicit monotonicity hypothesis in § VII (p. 384).** In the bold statement of the *Théorème*
  on p. 384, Chebyshev omits the hypothesis that $F(x)/\log x$ is decreasing, though he
  immediately adds it in the first sentence of the *Démonstration*. Without monotonicity the
  statement is false (e.g., take $F(n) = 1$ on primes and $0$ on composites). In
  `summable_primes_iff` we state the nonincreasing hypothesis explicitly.

## Remarks on the text and errata in the 1852 print

- **p. 370 (below Eq. (1)).** Printed `θ z)` (missing opening parenthesis) and `ou z ≦ a`
  (missing grave accent on `où`, and printed $\leqq$ instead of $\geqq$; $\theta(z)$ contains
  $\log a$ iff $z \geqq a$).
- **p. 371, line 1.** Printed `les deux nombres de notre équation` instead of `les deux membres`.
- **p. 371, Eq. (3), first line.** The leading $\theta$ is omitted in print, reading
  `(z) + \theta(z)^{1/2} + \cdots = \psi(z)`.
- **p. 375, line 2.** Printed `a ≦ x > a + 1` instead of `a ≦ x < a + 1`.
- **p. 377 & p. 384.** Chebyshev occasionally omits parentheses around function arguments
  (`fx` on p. 377, `Fx` on p. 384, and `θ₂ L`, `θ₁ L` on p. 383).
- **p. 380, second display.** Printed `(\log^2 L + \log^2 l)` without the factor $2$ before
  $\log^2 l$; the correct factor `(\log^2 L + 2\log^2 l)` appears two lines below in the lower
  bound for $m$.
- **p. 386, $\log(\log 2)$ term.** In the two doubly-logarithmic example series, the leading term
  for $p = 2$ involves $\log(\log 2) \approx -0.3665 < 0$, which is real and finite (positive from
  $p = 3$ onward since $\log 3 > 1$).
- **p. 388, first display for $U$.** The numerator inside the infinite sum is printed
  $\theta_2(x) - \theta_1(x - 1)$ instead of $\theta_2(x) - \theta_2(x - 1)$.

## To check

- **Second-reader review** of the 25-page English translation against the NUMDAM scan of
  *J. Math. Pures Appl.* (1) 17 (1852), pp. 366–390.
- **Comparison with the St. Petersburg printing** (*Mém. sav. étrang. Acad. St.-Pétersbourg* 7,
  1854, pp. 15–33) and *Œuvres de P. L. Tchebychef* (t. I, 1899, pp. 51–70) to check whether the
  1852 Liouville misprints listed above were corrected there.
- **Existing English translations:** Portions of this memoir are summarized or translated in
  textbooks and anthologies, though no complete, freely licensed line-by-line English translation
  of the 1852 *JMPA* text was identified; this was not searched exhaustively.
