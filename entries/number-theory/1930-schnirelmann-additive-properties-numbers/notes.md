## Background

Lev Genrikhovich Schnirelmann (1905–1938), a student of N. N. Luzin at Moscow State University,
worked initially in algebraic topology (co-developing Lusternik–Schnirelmann category with L. A.
Lusternik) before moving in 1929 to the Don Polytechnic Institute in Novocherkassk. There he wrote
this paper, published in the *Izvestiya Donskogo Politekhnicheskogo Instituta v Novocherkasske*
(vol. XIV, 1930, pp. 3–27) and reprinted posthumously in *Uspekhi Matematicheskikh Nauk* (issue 6,
1939, pp. 9–25), the source read for this entry.

It contains the first unconditional breakthrough toward Goldbach's conjecture: every integer
$x \ge 2$ is a sum of at most $L$ prime numbers, where $L$ is an absolute constant (later called
*Schnirelmann's constant*). It also launched additive combinatorics of dense sets of integers and
proved a generalized Waring's theorem for $p$-th powers of any positive-density sequence.

A crucial historical point visible immediately on p. 9 of the 1930 paper: **this paper does not
yet use what is now called "Schnirelmann density"** $\sigma(A) = \inf_{n \ge 1} N(n)/n$ (nor the
subadditivity inequality $\sigma(A + B) \ge \sigma(A) + \sigma(B) - \sigma(A)\sigma(B)$). Instead,
Schnirelmann defines density $> \alpha$ in 1930 as **lower asymptotic density**
$\liminf_{k \to \infty} k/n_k > \alpha$, and consequently proves all of his general lemmas up to an
additive bounded remainder $A$. The modern Schnirelmann density $\inf_{n \ge 1} N(n)/n$ (which
avoids the remainder $A$ and produces the $\sigma(A) + \sigma(B) - \sigma(A)\sigma(B)$ inequality)
appeared in Edmund Landau's 1930 Göttingen lecture on Schnirelmann's result and in Schnirelmann's
expanded 1933 German memoir *Über additive Eigenschaften von Zahlen* (*Math. Ann.* 107, 649–690).

## What the paper does

1. **Lower asymptotic density and First Main Lemma (pp. 9–10).**
   A sequence $n_1, n_2, \ldots$ of natural numbers has density $> \alpha > 0$ if
   $\liminf k/n_k > \alpha$. If $N(x) > x/2$, a pigeonhole argument on $\{n_i\}$ and $\{x - n_j\}$
   decomposes $x$ into (at most) two terms of the sequence. When $N(x) \le x/2$, let $p$ be large
   enough that $N(m) \ge (\alpha - \sigma)m$ for $m \ge p$, and let $R(x)$ be the sum of gaps
   $n_{i+1} - n_i > p$ up to $x$. If $R(x) \le x/2$, thickening the sequence by $\le (p+1)/2$
   produces $> x/2$ integers up to $x$, decomposing $x$ into two terms plus a remainder $\le p+1$.
   If $R(x) > x/2$, inserting translates $n_i + n_j$ into each gap $> p$ increases the counting
   function by at least $\frac{1}{2}(\alpha - \sigma)x$. Repeating at most $\lfloor 1/\alpha \rfloor - 1$
   times pushes the density past $1/2$, showing every $x$ is a sum of at most $2\lfloor 1/\alpha \rfloor$
   terms plus a remainder $\le A$.
2. **Second-moment sumset criterion: Lemma Two (pp. 10–12).**
   If $n_j < C j \varphi(j)$ with $\varphi$ increasing, $\varphi(x) = o(\sqrt{x})$, and
   $T(x, s) = \sum_{u=1}^s A^2(u, x) < k s x^2 / \varphi^4(x)$ (where $A(u, x)$ counts solutions of
   $n_j - n_i = u$ with $n_i < n_j \le x$), then forming the double-entry sum table of rows
   $n_j + n_i$ ($j \le \alpha \varphi(x)$) and applying Cauchy–Schwarz shows that the set of sums
   $n_i + n_j$ has positive lower density $\ge (1-\eta)^2 / (4 k C^4)$. The First Main Lemma then
   gives bounded representations up to a bounded remainder $A$.
3. **Primes and Goldbach's problem: Lemmas 3–4 and Theorems 1–2 (pp. 12–13).**
   Lemma 3 cites Viggo Brun's sieve bound $A(u, x) < \frac{100 x}{\ln^2 x} S(u)$ for primes, where
   $S(u) = \prod_{p \mid u,\, p \text{ odd}} \frac{p - 1}{p - 2}$. Lemma 4 proves
   $\sum_{u=1}^r S^2(u) < k r$ by comparing $S(u)$ with $P(u) = \prod_{p \mid u,\, p \text{ odd}} (1 + 1/p)$
   and averaging $P^2(u)$. Together with Lemma 2 this yields **Theorem 1** (every integer is a sum
   of at most $L$ primes), **Theorem 2** (any prime subsequence of positive relative density has
   bounded representations up to a bounded remainder), and its **Corollary** (primes in an
   arithmetic progression $at + b$).
4. **Multiplicative representations via $n^n$ and $n!$ (pp. 13–15).**
   Taking logarithms reduces multiplicative representation to the additive sequence $p_n = n \ln n$.
   Estimating solutions of $[n \ln n] - [m \ln m] = u$ for $\ln^3 x \le u \le \ln^4 x$ gives
   density $\ge 1/6.4$ for sums $p_i + p_j$, hence every $x > 0$ has the form
   $x = x_0 n_1^{n_1} \cdots n_{26}^{n_{26}}$ (and similarly $x = x_0 n_1! \cdots n_{26}!$) with
   $1 \le x_0 < A$.
5. **Exponential-sum criterion: Second Main Lemma and Corollary (pp. 15–17).**
   For $f_x(t) = \sum_{n_j \le x} e^{2\pi i n_j t}$, Parseval's identity expresses
   $\sum A_j^2$ as the $L^{2u}$ mean of $f_x$, where $A_j$ counts $u$-fold representations of $j$.
   Bounding this mean by $C [N(x/u)]^{2u} / x$ (or replacing the integral by the discrete average
   $\frac{1}{x} \sum_{a=0}^{x-1} |f_x(a/x)|^{2u}$) and applying Cauchy–Schwarz shows the set of
   $u$-fold sums has density $\ge 1/C$, so the First Main Lemma gives bounded representations.
6. **Generalized Waring's theorem (pp. 17–25).**
   After proving van der Corput's lemma (via the Bernoulli series for $z/(e^z - 1)$) and Weyl's
   differencing lemma (pp. 17–18), Schnirelmann adapts I. M. Vinogradov's major/minor arc estimates
   for $\sum_{n=1}^{x^{1/p}} e^{2\pi i \frac{a}{x} n^p}$ (pp. 19–24) to bound the discrete
   $2u$-th moment by $K'(u, p) x^{2u/p} / x$ for $u \ge 3 p 2^p$. For any sequence of positive
   density $> \alpha$, its $p$-th powers have $N(x) > \frac{\alpha}{2} x^{1/p}$ and fewer
   representations $A'_j \le A_j$, so the Corollary to the Second Main Lemma implies every $x$ is
   a bounded sum of $p$-th powers of terms of the sequence up to a bounded remainder (pp. 24–25).

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| p. 9: density $> \alpha$ ($\liminf k / n_k > \alpha$) | `hasLowerDensityGt_iff_liminf_seq` | proved |
| p. 9: pigeonhole lemma ($N(x) > x/2$) | `pigeonhole_two_sum`, `pigeonhole_sum_of_notMem` | proved |
| pp. 9–10: First Main Lemma ($2\lfloor 1/\alpha \rfloor$ terms + remainder) | `first_main_lemma` | proved |
| pp. 10–12: Lemma Two (sumset density and bounded representation) | `lemma_two_sumset_density`, `lemma_two` | proved |
| pp. 12–13: Lemma Four ($\sum_{u=1}^r S^2(u) < k r$) | `lemma_four` | proved |
| p. 12: Chebyshev upper bound $p_j \le C j \ln j$ | `nth_prime_le_mul_log` | proved |
| p. 13: Theorem 1 (Goldbach–Schnirelmann, conditional on Lemma 3) | `theorem_one_of_brun` | proved |
| p. 13: Theorem 2 (positive-density prime subsequences, conditional on Lemma 3) | `theorem_two_of_brun` | proved |
| pp. 15–16: Parseval identity for $[f_x(t)]^u$ (period $[0, 1]$) | `parseval_expSum` | proved |
| pp. 15–16: Second Main Lemma (continuous exponential-sum criterion) | `second_main_lemma` | proved |
| pp. 16–17: Corollary to Second Main Lemma (discrete mean criterion) | `discrete_mean_ge_sum_sq`, `second_main_lemma_discrete` | proved |
| pp. 18, 24–25: Generalized Waring's theorem (conditional on Vinogradov bound) | `generalized_waring_of_vinogradov_bound` | proved |

How the formal statements match the paper:

- **Density vs. Mathlib's `schnirelmannDensity`.** Mathlib's `Mathlib/Combinatorics/Schnirelmann.lean`
  (by Yaël Dillies, Bhavik Mehta, and Doga Can Sertbas) formalizes the *later* 1933 Schnirelmann
  density $\inf_{n > 0} |A \cap \{1, \ldots, n\}|/n$ and proves the two-set pigeonhole theorem
  (`add_eq_univ_of_one_le_schirelmannDensity_add_schnirelmannDensity`), leaving Schnirelmann's
  additive theorem as a `TODO`. Because the 1930 paper itself works with *lower asymptotic density*
  $\liminf_{k \to \infty} k/n_k > \alpha$, our Lean file defines `countingFn S x` and
  `HasLowerDensityGt S α` directly and proves `hasLowerDensityGt_iff_liminf_seq` showing exact
  equivalence with Schnirelmann's p. 9 definition (with 0-based sequence indexing `k ↦ n k`).
- **Pigeonhole lemma (p. 9).** When $x \in S$ is odd and $N(x) = (x+1)/2$ (e.g. $x = 3$,
  $S = \{1, 3\}$), $x - x = 0$ falls outside $\{1, \ldots, x\}$, and $x$ is already a single term
  of $S$ rather than a sum of two terms. `pigeonhole_two_sum` states the true disjunction
  `x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, x = a + b`, while `pigeonhole_sum_of_notMem` gives the pure two-term
  sum when `x ∉ S` (under the weaker hypothesis `x / 2 ≤ N(x)` for `1 ≤ x`).
- **First Main Lemma (pp. 9–10).** Stated with Schnirelmann's exact bound `2 * ⌊1 / α⌋₊` terms of
  `S` plus a nonnegative remainder `r ≤ A` (`HasBoundedRepr S (2 * ⌊1 / α⌋₊) A`). In Case 1 of the
  induction we use one-sided nonnegative remainders $y = t + r$ ($0 \le r \le p$) rather than
  two-sided signed remainders $|y - t| \le (p+1)/2$, yielding $A = 2p$ and keeping all remainders
  in $\mathbb{N}$. We also include the final gap $x - a_r$ in $R(x)$ and enforce $p \ge s_0$ so the
  initial gap $a_1 \le s_0 \le p$ never contributes to large gaps.
- **Lemma Two (pp. 10–12).** We count distinct entries in rows $1, \ldots, l$ (omitting row $0$ of
  the paper's table), which makes the double-intersection identity
  $\sum_{j' < j < l} A(n_j - n_{j'}, x) = \sum_{u=1}^{n_{l-1}} A(u, x) A(u, n_{l-1})$ exact
  without needing an artificial $n_0 = 0$. In the Cauchy–Schwarz estimate we bound $\varphi(n_{l-1})$
  from *below* using $n_{l-1} \ge l$ (giving $n_{l-1}/\varphi(n_{l-1}) \le C l \le C \alpha \varphi(x)$),
  avoiding the source's upward substitution into $\varphi(n_l)$ in the denominator. The case of
  bounded $\varphi$ is handled separately (where $S$ already has positive density). Growth and
  $T(x, s)$ bounds are stated eventually so $\varphi(x) = \ln(\max(x, 1))$ applies directly.
- **Lemma Four (pp. 12–13) and Theorems 1–2 (p. 13).** `lemma_four` is proved unconditionally,
  retaining the $2^\mu$ factor via the exact finite-subset identity
  $\sum_{T_1, T_2 \subseteq F} (\prod_{T_1} f)(\prod_{T_2} f)(\prod_{T_1 \cup T_2} f) = \prod_{p \in F}(1 + 2 f(p)^2 + f(p)^3)$
  and bounding products by $\exp(\sum c/n^2)$ via Mathlib's `Real.summable_one_div_nat_pow`.
  `nth_prime_le_mul_log` derives $p_j \le C (j+1) \ln(j+1)$ unconditionally from Mathlib's
  `Chebyshev.pi_ge` (`Mathlib/NumberTheory/Chebyshev.lean`, by Alastair Irving, Terry Tao, and
  Ruben Van de Velde). `theorem_one_of_brun` and `theorem_two_of_brun` take only Viggo Brun's
  sieve bound (Lemma 3, which Schnirelmann himself cites without proof) as an explicit hypothesis;
  in `theorem_one_of_brun` the remainder $r \le A$ is eliminated by decomposing $x - 2$ and writing
  $r + 2 \ge 2$ as a sum of $2$s and $3$s, so every integer $x \ge 2$ is an exact sum of at most
  $L$ primes.
- **Second Main Lemma, Corollary, and Generalized Waring (pp. 15–18, 24–25).** The continuous
  criterion uses the corrected integration interval $\int_0^1 |f_x(t)|^{2u}\, dt$ matching the
  period-$1$ exponential sum $f_x(t) = \sum e^{2\pi i n_j t}$. Both `parseval_expSum` and
  `discrete_mean_ge_sum_sq` are proved directly from orthogonality of complex exponentials and
  roots of unity. `generalized_waring_of_vinogradov_bound` formalizes the deduction on pp. 24–25
  conditional on Vinogradov's discrete $2u$-th moment bound for $p$-th powers.

## What is not formalized

- Viggo Brun's sieve bound (Lemma 3, p. 12), which is cited without proof in the 1930 paper
  itself, is taken as an explicit hypothesis in `theorem_one_of_brun` and `theorem_two_of_brun`.
- Dirichlet's theorem on primes in arithmetic progressions (used for the Corollary on p. 13).
- The theorem on $26$ factors of the form $n^n$ or $n!$ (pp. 13–15).
- van der Corput's lemma (p. 17), Weyl's differencing lemma (pp. 17–18), and the Vinogradov
  major/minor-arc estimation of the discrete $2u$-th moment of $p$-th powers (pp. 19–24); that
  moment bound is taken as an explicit hypothesis in `generalized_waring_of_vinogradov_bound`.

## Errata and mathematical remarks on the 1939 reprint

The 1939 *Uspekhi Matematicheskikh Nauk* reprint contains numerous typographical errors and a few
minor mathematical slips, all flagged in `[Translator's note: ...]` in `translation.md`:

- **p. 9 (pigeonhole lemma):** If $x = n_k$ is itself in the sequence, $x - n_k = 0$, and for odd
  $x$ with $N(x) = (x+1)/2$ (e.g. $x = 3$, $\{n_i\} = \{1, 3, \ldots\}$), $x$ is a single term
  rather than a sum of two terms.
- **p. 10 (First Main Lemma):** $R_1(x)$ is defined as the sum of differences $m_{i+1} - m_i$ "not
  exceeding $p$" (*не превосходящих $p$*), a misprint for "greater than $p$" (*превосходящих $p$*);
  and the next sentence omits the bounded remainder $\le p + 1$ in Case 1.
- **p. 11 (Lemma Two):** Prints $A(n, x)$ for $A(n_1, x)$; prints upper limit $n$ for $n_l$ in
  $\sum_{u=1}^n A(u, x) A(u, n_l)$ and drops the $j = 0$ term from $\sum_{j=1}^l$; substitutes the
  upper bound on $n_l$ into $\varphi^2(n_l)$ in the denominator (wrong direction for increasing
  $\varphi$, though $n_l \ge l \implies \varphi(n_l) \ge \varphi(l)$ recovers the exact same bound);
  and omits the factor $C$ inside the parenthetical inequality at the bottom of p. 11.
- **pp. 12–13 (Lemma Four):** At the bottom of p. 12, the factor $2^\mu$ is dropped when passing to
  $r \prod_{u=1}^\infty (1 + 1/p_u^{3/2})$ (keeping $2^\mu$ directly gives the convergent product
  $r \prod_{p \ge 3}(1 + 2/p^2 + 1/p^3)$). On p. 13 top, prints $S_2(u)$ for $S^2(u)$ and
  $(k_1 k_2)^2$ for $k_1^2 k_2$.
- **pp. 13–14 ($n^n$ theorem):** Missing opening `[` before $\Theta$ on p. 13; outer sum starts at
  $v = 1$ on p. 13 and $v = 0$ on p. 14 with upper limit printed $\alpha \ln x$ for $\varepsilon \ln x$;
  bottom of p. 14 prints $3.2 x \frac{x}{\ln x}$ for $3.2 \frac{x}{\ln^2 x}$.
- **pp. 15–17 (Second Main Lemma and Corollary):** With $f_x(t) = \sum e^{2\pi i n_j t}$ (period
  $1$), Parseval's identity holds for $\int_0^1 |f_x(t)|^{2u}\, dt$, not
  $\frac{1}{2\pi} \int_0^{2\pi} |f_x(t)|^{2u}\, dt$. Also on pp. 15–16 the off-diagonal double sums
  print $\sum_{j=1}^{u n_k} \sum_{k=1}^{u n_k}$ without $j < k$, p. 16 omits $\frac{1}{x}$ before
  the cosine sum, and p. 17 prints $>$ for $\ge$.
- **p. 17 (van der Corput's lemma):** Missing `[g` at the start of line 7; power series starts at
  $k = 1$ instead of $k = 0$ ($a_0 = 1$); Abel summation bounds introduce a factor of $2$; final
  display omits absolute value bars around $\sum_{v=1}^n e^{g(v)i}$.
- **pp. 17–18 (Weyl's lemma):** Statement prints $n^{2^{p-1}}$ whereas the proof derives
  $n^{2^{p-1}-1}$; p. 18 prints $(2n)^{2^{p-2}}$ for $(2n)^{2^{p-4}}$ in the iterated Schwarz step.
- **pp. 19–24 (Vinogradov estimates):** Numerous typesetting slips: p. 19 index $u = 1$ with
  summand $n^p$; p. 20 $y^{p-1}{u'}^{p-1}$ for $y^{p-1}{u'}^p$, $\frac{a}{p}$ for $\frac{a}{x}$,
  and $a^{1/p}$ for ${a'}^{1/p}$; p. 21 "modulo $q$" for "modulo $y$"; p. 22 missing $\sum$, wrong
  exponents in the summary line, item 1 prints $a \ge \frac{x^{1/p}}{3p}$ for $a < \frac{x^{1/p}}{3p}$,
  and item 2 prints $q'$ for $a'$; p. 23 prints $|(a', y)| > \min[\ldots]$ for $<$ and exponent
  $2 + \ldots$ for $1 + \ldots$; p. 24 prints $\frac{1}{5p}$ for $\frac{1}{5^p}$, omits the
  exponent $u$ on $(\Sigma_a)$, and prints $u^p$ for $n^p$ inside the main sum.

## To check

- **Original 1930 printing vs. 1939 UMN reprint.** This entry was translated from the 1939
  *Uspekhi Matematicheskikh Nauk* issue 6 (pp. 9–25) reprint on Math-Net.Ru, not directly from the
  rare 1930 Novocherkassk volume (*Izv. Donskogo Politekhn. Inst.* 14, 3–27). A second reader with
  access to the 1930 original should check whether any of the misprints listed above were introduced
  during the 1939 re-typesetting or were already present in 1930.
- **Second-reader review of `translation.md`.** All 17 pages were translated directly from the scan
  images by Gemini (AI) and await human second-reader verification against the Russian text.
- **Existing English translations.** No complete published English translation of the 1930
  Novocherkassk paper was located; this was not searched exhaustively.
