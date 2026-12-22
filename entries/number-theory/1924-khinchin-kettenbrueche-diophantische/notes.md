## Background

Aleksandr Yakovlevich Khinchin (1894–1959), trained in the Moscow school of metric function theory
under N. N. Luzin, brought the methods of Lebesgue measure theory and probability into number
theory. His 1924 *Mathematische Annalen* paper *Einige Sätze über Kettenbrüche, mit Anwendungen auf
die Theorie der Diophantischen Approximationen* (vol. 92, pp. 115–125) is universally regarded as
the founding document of **metric Diophantine approximation**.

Before 1924, classical Diophantine approximation — from Dirichlet (1842) and Hurwitz (1891) to
Thue (1909) — studied universal or individual bounds on $|x - p/q|$, while Émile Borel (1909) and
Felix Bernstein (1912) had begun investigating the Lebesgue measure of sets defined by continued
fractions (showing in particular that almost every real number has unbounded partial quotients and
satisfies $|x - p/q| < q^{-(2+\varepsilon)}$ only finitely often). Khinchin unified and sharpened
this picture into a complete metric dichotomy (*Satz I*, now known as **Khinchin's theorem**): for
any positive function $\psi(q)$, the set $W(\psi)$ of real numbers admitting infinitely many
approximations $|q x - p| < \psi(q)$ (equivalently $|x - p/q| < \psi(q)/q$) has Lebesgue measure
$0$ whenever $\sum_{q=1}^\infty \psi(q) < \infty$, and full Lebesgue measure (complement of measure
$0$) whenever $\psi(q)$ is non-increasing and $\sum_{q=1}^\infty \psi(q) = \infty$.

Khinchin later extended the theory in his 1926 paper on simultaneous Diophantine approximation, his
1935 discovery of Khinchin's constant for the geometric mean of partial quotients, and his classic
monograph *Continued Fractions* (*Цепные дроби*, 1935).

## What the paper does

1. **Metric properties of continued fractions (§1–§2).**
   Writing an irrational $x \in (0, 1)$ as a simple continued fraction $x = [0; a_1, a_2, \ldots]$
   with convergents $p_n / q_n$, Khinchin analyzes the Lebesgue measure of fundamental cylinder
   intervals and establishes almost-everywhere growth bounds on the partial quotients $a_n$ and
   convergent denominators $q_n$ (including an exponential upper bound $q_n < e^{C n}$ a.e., later
   refined to the exact Khinchin–Lévy constant $\pi^2 / (12 \ln 2)$ by Lévy in 1936).
2. **Khinchin's Convergence–Divergence Theorem (*Satz I*).**
   Given a positive sequence $f(q)$ (or $\psi(q) = q f(q)$):
   - **Convergence half:** If $\sum_{q=1}^\infty q f(q) = \sum_{q=1}^\infty \psi(q) < \infty$ (with
     no monotonicity assumption), then for almost every $x \in \mathbb{R}$ the inequality
     $|x - p/q| < f(q) = \psi(q)/q$ has only finitely many solutions $(p, q)$ with $q \ge 1$. The
     proof bounds the measure of the $q$-th approximating set in $[0, 1]$ by $2 \psi(q)$ and
     applies the first Borel–Cantelli lemma, then extends from $[0, 1]$ to $\mathbb{R}$ by integer
     periodicity.
   - **Divergence half:** If $\psi(q) = q f(q)$ is non-increasing and $\sum_{q=1}^\infty \psi(q) =
     \infty$, then for almost every $x \in \mathbb{R}$ the inequality $|x - p/q| < \psi(q)/q$ has
     infinitely many solutions. Khinchin proves this via the continued-fraction machinery of §1–§2.
3. **Sharp logarithmic Diophantine approximation (*Theorem II*) and partial-quotient bounds.**
   Specializing *Satz I* to $\psi(q) = 1 / (q (\ln q)^{1+\varepsilon})$ versus
   $\psi(q) = 1 / (q \ln q)$ identifies the exact almost-everywhere approximation order: for every
   $\varepsilon > 0$, almost every real number has only finitely many rational approximations with
   $$
     \left|x - \frac{p}{q}\right| < \frac{1}{q^2 (\ln q)^{1 + \varepsilon}},
   $$
   whereas $|x - p/q| < 1 / (q^2 \ln q)$ has infinitely many solutions a.e. Combined with Dirichlet's
   universal $1/q^2$ bound for irrationals, this implies that the irrationality exponent $\mu(x)$ is
   equal to $2$ for almost every $x \in \mathbb{R}$ (and in particular Liouville numbers form a null
   set). Via the continued-fraction inequality $|x - p_n/q_n| \le 1 / (a_{n+1} q_n^2)$, any
   positive function $\varphi$ with $\sum 1/(q \varphi(q)) < \infty$ (in particular
   $\sum 1/\varphi(q) < \infty$) yields the almost-everywhere eventual bound $a_{n+1} \le \varphi(q_n)$.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| Equivalence of $\|x - p/q\| < \psi(q)/q$ and $\|q x - p\| < \psi(q)$ | `wellApprox_iff_mul` | proved |
| $\mathbb{Z}$-periodicity and monotonicity of `WellApprox` | `wellApprox_add_int`, `wellApprox_mono` | proved |
| Sharp per-denominator measure bound $\lambda(A_q \cap [0,1]) \le 2\psi(q)$ | `volume_approxSet_le` | proved |
| *Satz I* (convergence half on $[0, 1]$ and $\mathbb{R}$, both $\psi$ and $\varphi$ forms) | `khinchin_convergence_Icc`, `khinchin_convergence`, `khinchin_convergence_mul` | proved |
| Power-law bound $\|x - p/q\| < q^{-(2+\varepsilon)}$ finitely often a.e. | `ae_diophantine_power` | proved |
| Cauchy condensation for $\sum_{q \ge 2} 1 / (q (\ln q)^{1+\varepsilon})$ | `summable_one_div_mul_log_rpow` | proved |
| *Theorem II*: sharp logarithmic bound $1 / (q^2 (\ln q)^{1+\varepsilon})$ a.e. | `ae_diophantine_log` | proved |
| Liouville numbers have Lebesgue measure $0$ | `ae_not_liouville` | proved |
| Dirichlet's approximation theorem and infinitely many $1/q^2$ approximations | `dirichlet_approximation`, `dirichlet_infinite_approx` | proved |
| Exact almost-everywhere irrationality exponent $\mu(x) = 2$ | `ae_irrationality_measure_two`, `volume_irrationalityExponent_ne_two` | proved |
| Continued-fraction convergent bound $\|x - p_n/q_n\| \le 1/(a_{n+1} q_n^2)$ | `cf_convergent_approx_bound` | proved |
| §2: partial-quotient growth bounds $a_{n+1} \le \varphi(q_n)$ a.e. | `ae_partial_quotient_bound_sharp`, `ae_partial_quotient_bound` | proved |
| §2: logarithmic partial-quotient bounds $(\ln q_n)^{1+\varepsilon}$ and $q_n (\ln q_n)^{1+\varepsilon}$ | `ae_partial_quotient_log_bound`, `ae_partial_quotient_mul_log_bound` | proved |
| Quadratic badly approximable contrast: $\frac{1}{4 q^2} \le \|\sqrt{2} - p/q\|$ | `sqrt_two_abs_sub_ge`, `sqrt_two_badly_approximable`, `sqrt_two_not_mem_wellApprox` | proved |

### Notes on the formalization

- **Sharp factor of $2$ in `volume_approxSet_le`.** When $2\psi(q) \ge 1$, the bound follows
  immediately from $\lambda([0, 1]) = 1 \le 2\psi(q)$. When $2\psi(q) < 1$, we have
  $\delta = \psi(q)/q < 1/q$, so only numerators $0 \le p \le q$ can intersect $[0, 1]$; the two
  endpoints $p = 0$ and $p = q$ contribute half-intervals $[0, \delta)$ and $(1 - \delta, 1]$ of
  length $\delta$ each, while the $q - 1$ interior rationals contribute $(p/q - \delta, p/q + \delta)$
  of length $2\delta$ each, summing to exactly $2\delta + (q - 1)(2\delta) = 2 q \delta = 2\psi(q)$.
- **Borel–Cantelli and translation invariance.** `wellApproxIcc_eq_limsup` identifies
  `WellApproxIcc ψ` with `Filter.limsup (approxSetIcc ψ) Filter.atTop`, allowing a direct call to
  Mathlib's `MeasureTheory.measure_limsup_atTop_eq_zero`. `khinchin_convergence` covers
  `WellApprox ψ` by integer translates of `WellApproxIcc ψ` using `wellApprox_add_int` and
  translation invariance of Lebesgue measure (`measure_preimage_add_right`).
- **Logarithmic series via Cauchy condensation.** `summable_one_div_mul_log_rpow` proves
  convergence of $\sum_{q \ge 2} 1/(q (\ln q)^{1+\varepsilon})$ from Mathlib's
  `summable_condensed_iff_of_nonneg` and `Real.summable_one_div_nat_rpow`, avoiding integral-test
  overhead.
- **Continued fractions.** We connect directly to Mathlib's simple continued fraction
  `GenContFract.of x`, proving `exists_int_num_nat_den_of_gcf` (integrality of convergent numerators
  and denominators) and `cf_convergent_approx_bound` via `GenContFract.abs_sub_convergents_le'`,
  `GenContFract.succ_nth_fib_le_of_nth_den`, and `GenContFract.terminates_iff_rat`. Because
  $|x - p_n/q_n| \le 1/(a_{n+1} q_n^2)$, `ae_partial_quotient_bound_sharp` requires only
  $\sum 1/(q \varphi(q)) < \infty$, which immediately implies both `ae_partial_quotient_bound`
  (under $\sum 1/\varphi(q) < \infty$) and the sharper logarithmic bound
  $a_{n+1} \le (\ln q_n)^{1+\varepsilon}$ (`ae_partial_quotient_log_bound`).
- **Badly approximable contrast.** `sqrt_two_abs_sub_ge` gives the explicit elementary bound
  $(1/4)/q^2 \le |\sqrt{2} - p/q|$ for all $p \in \mathbb{Z}$, $q \ge 1$ using the integrality of
  $|2 q^2 - p^2| \ge 1$ and irrationality of $\sqrt{2}$, highlighting the exact borderline
  $\psi(q) = c/q$ between universal Dirichlet approximation and metric divergence.

## What is not formalized

- **Divergence half of *Satz I*:** The converse statement that when $\psi(q)$ is non-increasing and
  $\sum_{q=1}^\infty \psi(q) = \infty$, `WellApprox ψ` has full Lebesgue measure (complement of
  measure $0$). This requires quasi-independence / Duffin–Schaeffer–style overlap estimates on
  reduced fractions or Gauss-measure mixing for continued fractions. (Note that Mathlib's
  `Mathlib.NumberTheory.WellApproximable` already proves Cassels's zero–one law on the circle,
  reducing the divergence half to showing positive measure.)
- **Exponential upper bound on convergent denominators ($q_n < e^{C n}$ a.e.)** and the Gauss
  measure / cylinder-set probability calculations of §1 of Khinchin (1924).
- **Copyright status:** Because A. Ya. Khinchin died in 1959, the 1924 German paper remains under
  copyright in Russia (though public domain in the United States as a pre-1931 publication), so no
  `translation.md` is included.
