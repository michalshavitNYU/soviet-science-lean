## Background

Yuri Vladimirovich Linnik (1915–1972) — one of the towering figures of twentieth-century Soviet
number theory and probability theory, later renowned for Linnik's theorem on the least prime in an
arithmetic progression (1944) and the dispersion method — published his three-page announcement
*«Большое решето»* ("The large sieve") in *Doklady Akademii Nauk SSSR* **30** (1941), no. 4,
292–294, just months before the outbreak of war on the Eastern Front.

Classical combinatorial sieves, initiated by Viggo Brun (1915–1920) and later refined by Atle
Selberg, remove a *small* (typically bounded) number $\omega(p)$ of residue classes modulo each
prime $p \le Q$. Motivated by I. M. Vinogradov's conjecture on the least quadratic nonresidue
modulo a prime $p$, Linnik needed to sift out a *large* (growing, e.g., proportional to $p$)
number of residue classes modulo primes $p$. His radical idea was to shift from inclusion–exclusion
to **harmonic analysis**: detecting missing residue classes via the $L^2$ variance of exponential
sums $S(a/p) = \sum_{n \in A} e(an/p)$ at rational points and bounding the aggregate energy over
all small denominators simultaneously.

Over the next three decades, Linnik's method was dramatically sharpened and abstracted:
- **Rényi (1948–1950)** cast the large sieve in probabilistic and $L^2$-orthogonality language and
  used it to prove the first "almost-Goldbach" theorem ($2N = p + P_K$).
- **Roth (1965)** and **Bombieri (1965)** replaced Linnik's original exponent by the near-optimal
  analytic inequality, enabling Bombieri (independently of A. I. Vinogradov) to prove the
  **Bombieri–Vinogradov theorem** on primes in arithmetic progressions on average — often serving
  as an unconditional substitute for the Generalized Riemann Hypothesis.
- **Davenport–Halberstam (1966)** and **Gallagher (1967)** discovered the remarkably short
  Sobolev-inequality proof of the analytic large sieve inequality with constant $\delta^{-1} + \pi N$
  (later tightened to the sharp constant $\delta^{-1} + N - 1$ by Montgomery–Vaughan and Selberg).
- **Montgomery (1968)** extended the arithmetic deduction from prime moduli to all squarefree
  moduli $q \le Q$, yielding the full multiplicative denominator
  $L(Q) = \sum_{q \le Q,\, \mu^2(q)=1} \prod_{p \mid q} \frac{\omega(p)}{p - \omega(p)}$ and
  explicit Brun–Titchmarsh bounds directly from the large sieve.

## What the paper does

1. **Sifting a large number of residue classes.**
   Given a finite set of integers $A \subseteq (M, M + N]$ and a collection of primes $p \le Q$ for
   each of which $A$ omits at least $\omega(p)$ residue classes modulo $p$, Linnik measures the
   non-uniformity of $A \bmod p$ via the finite Fourier transform $S(\alpha) = \sum_{n \in A} e(n\alpha)$
   at the nonzero rationals $a/p$ ($1 \le a < p$). By finite Parseval on $\mathbb{Z}/p\mathbb{Z}$
   and Cauchy–Schwarz over the $p - \omega(p)$ surviving classes,
   $$
     \sum_{a=1}^{p-1} \left|S\!\left(\frac{a}{p}\right)\right|^2
       = p \sum_{r=0}^{p-1} |A_r|^2 - |A|^2
       \ge \frac{\omega(p)}{p - \omega(p)} |A|^2.
   $$
2. **Upper-bounding exponential sums at well-spaced / Farey rationals.**
   Because the reduced fractions $a/q$ ($1 \le q \le Q$, $0 \le a < q$, $(a, q) = 1$) are separated
   by at least $1/Q^2$ modulo $1$, the mean-square sum of any trigonometric polynomial
   $S(\alpha) = \sum_{n=M+1}^{M+N} a_n e(n\alpha)$ over all Farey fractions of denominator $\le Q$
   cannot exceed $(Q^2 + \pi N) \sum |a_n|^2$ (in Gallagher's clean analytic formulation). Combining
   this upper bound with the prime or squarefree arithmetic lower bound yields
   $$
     |A| \le \frac{Q^2 + \pi N}{L(Q)}, \qquad
     L(Q) = \sum_{\substack{1 \le q \le Q \\ q \text{ squarefree}}}
            \prod_{p \mid q} \frac{\omega(p)}{p - \omega(p)}.
   $$
3. **Arithmetic consequences.**
   When $\omega(p) \ge c p$ (Linnik's "large" regime), $L(Q)$ grows linearly in $Q$, forcing
   $|A| \ll N / Q$ and implying that only very few primes $p \le X$ can have a large least
   quadratic nonresidue. Even in the "small" regime $\omega(p) = 1$ (sifting out $0 \bmod p$ to
   count primes) or $\omega(p) = 2$ (twin primes), the squarefree denominator satisfies
   $L(Q) = \sum_{q \le Q,\, \mu^2(q) = 1} 1/\varphi(q) \ge H_Q \ge \log(Q + 1)$, giving explicit
   Brun–Titchmarsh and twin-prime bounds directly.

## What the Lean file proves

| Topic / Result | Lean | Status |
|---|---|---|
| Duality principle for finite bilinear forms | `large_sieve_duality`, `large_sieve_duality_of_nonempty` | proved |
| Gallagher's Sobolev inequalities ($L^1$ and $L^2$ forms) | `gallagher_sobolev_lemma`, `gallagher_sobolev_sq` | proved |
| Orthogonality & Parseval (standard and frequency-shifted) | `integral_e_int`, `expSum_parseval`, `shifted_expSum_parseval` | proved |
| Disjointness mod $1$ & periodic integral bound on well-spaced points | `wellSpaced_intervals_disjoint_mod_one`, `sum_integral_wellSpaced_le` | proved |
| Analytic Large Sieve inequality & dual form | `analytic_large_sieve`, `analytic_large_sieve_dual` | proved |
| Farey fraction $1/Q^2$-spacing & Farey Large Sieve | `farey_wellSpaced`, `large_sieve_farey` | proved |
| Weighted finite Fourier Parseval & prime residue variance | `weighted_mod_fourier_parseval`, `prime_residue_variance_identity`, `prime_residue_variance_lower_bound` | proved |
| Montgomery's CRT multiplicative bound for squarefree moduli | `primitiveEnergy_mul_prime_ge`, `primitiveEnergy_squarefree_ge` | proved |
| Linnik's Arithmetic Large Sieve (prime & squarefree moduli) | `arithmetic_large_sieve_primes`, `arithmetic_large_sieve_squarefree` | proved |
| Harmonic & logarithmic lower bounds on $\sum_{\mu^2(q)=1} 1/\varphi(q)$ | `log_add_one_le_harmonic`, `harmonic_le_sum_squarefree_inv_totient` | proved |
| Large-sieve Brun–Titchmarsh prime bound & twin-prime bound | `brun_titchmarsh_large_sieve_gt`, `brun_titchmarsh_large_sieve`, `twin_primes_large_sieve` | proved |

### Notes on the formalization

- **Finite bilinear duality.** `large_sieve_duality` proves the equivalence between the primal
  and transpose $\ell^2$ bounds for any complex kernel $c : \iota \to \kappa \to \mathbb{C}$ and
  $\Delta \ge 0$ in ~30 lines by setting $a_n = \overline{\sum_r c_{rn} b_r}$ and applying
  Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`); `large_sieve_duality_of_nonempty` deduces
  $\Delta \ge 0$ automatically when both index sets are nonempty.
- **Gallagher's Sobolev inequality without Fubini.** In `gallagher_sobolev_lemma`, bounding
  $\int_x^t \|f'(u)\|\,du \le \int_x^{x+\delta/2} \|f'(u)\|\,du$ on $[x, x+\delta/2]$ and
  symmetrically on $[x-\delta/2, x]$, integrating over both half-intervals, and dividing by
  $\delta$ yields the exact constant $1/2$ directly from the Fundamental Theorem of Calculus.
  Applying this to $g(t) = \|f(t)\|^2 = (\operatorname{Re} f)^2 + (\operatorname{Im} f)^2$ gives
  `gallagher_sobolev_sq`.
- **Analytic Large Sieve (`analytic_large_sieve`).** To bound the sum of integrals of a
  nonnegative $1$-periodic continuous function over well-spaced intervals
  $(\alpha_r - \delta/2, \alpha_r + \delta/2)$, `sum_integral_wellSpaced_le` reduces each
  $\alpha_r$ to its fractional part $\beta_r \in [0, 1)$, sorts $\beta$ via `Tuple.sort`, fits
  all $R$ intervals sequentially inside $[\gamma_0 - \delta/2, \gamma_0 - \delta/2 + 1]$ by
  induction, and invokes periodicity (`Function.Periodic.intervalIntegral_add_eq`). Centering
  `trigPoly M N a` around $c_0 = M + (N + 1)/2$ gives
  $\int_0^1 \|S'\|^2 \le (\pi N)^2 \sum \|a_n\|^2$, and pointwise AM–GM with $\lambda = \pi N$
  yields $\sum_r \|S(\alpha_r)\|^2 \le (\delta^{-1} + \pi N)\sum \|a_n\|^2$ without needing $L^2$
  Cauchy–Schwarz for interval integrals.
- **Farey and Arithmetic Large Sieves.** `large_sieve_farey` handles $Q = 0$, $Q = 1$ (by direct
  Cauchy–Schwarz), and $Q \ge 2$ (where $\delta = 1/Q^2 \le 1/4 \le 1/2$ fits `analytic_large_sieve`).
  Proving `weighted_mod_fourier_parseval` once for arbitrary complex weights $w : \mathbb{N} \to
  \mathbb{C}$ simultaneously gives the prime residue-class variance bound ($w \equiv 1$) and
  Montgomery's CRT induction step `primitiveEnergy_mul_prime_ge` ($w(n) = e(nb/d)$), leading to
  both `arithmetic_large_sieve_primes` and `arithmetic_large_sieve_squarefree`.
- **Brun–Titchmarsh and Twin Primes.** Grouping $n \in \{1, \ldots, Q\}$ by squarefree radical
  $\operatorname{rad}(n) = \prod_{p \mid n} p$ and expanding the finite prime-power geometric
  product $\prod_{p \mid q} \sum_{k=1}^Q p^{-k} \le 1/\varphi(q)$ proves
  `harmonic_le_sum_squarefree_inv_totient` purely combinatorially. Combined with
  $\log(Q + 1) \le H_Q$ (`log_add_one_le_harmonic`), this gives the explicit prime bound
  `brun_titchmarsh_large_sieve` and the twin-prime bound `twin_primes_large_sieve`.

## What is not formalized

- **Linnik's original 1941 application to least quadratic nonresidues:** Showing that the number
  of primes $p \le X$ whose least quadratic nonresidue exceeds $p^\varepsilon$ is $O_\varepsilon(\log\log X)$
  combines the large sieve with Burgess/Vinogradov multiplicative-character estimates over smooth
  numbers.
- **Sharp Montgomery–Vaughan constant $\delta^{-1} + N - 1$:** Replacing $\pi N$ by the optimal
  $N - 1$ uses Beurling–Selberg extremal majorants of the interval indicator function rather than
  Gallagher's elementary Sobolev inequality.
- **Bombieri–Vinogradov theorem:** Deducing the equidistribution of primes in arithmetic
  progressions on average up to $Q = X^{1/2}/(\log X)^B$ requires combining the multiplicative
  large sieve for Dirichlet characters with Vaughan's identity and the Siegel–Walfisz theorem.
- **Copyright status:** Because Yu. V. Linnik died in 1972, the 1941 Russian paper remains in
  copyright, so no `translation.md` is included.
