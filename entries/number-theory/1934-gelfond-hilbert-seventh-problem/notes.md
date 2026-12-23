## Background

In his celebrated 1900 Paris address to the International Congress of Mathematicians, David Hilbert
posed his **Seventh Problem**: if $\alpha \notin \{0, 1\}$ is algebraic and $\beta$ is an
irrational algebraic number, must $\alpha^\beta$ always be transcendental (or at least irrational)?
Hilbert singled out $2^{\sqrt{2}}$ and $e^\pi = (-1)^{-i}$ as concrete test cases and remarked
that this problem seemed even more difficult than the Riemann Hypothesis or Fermat's Last Theorem.

Progress came in three rapid steps centered in the Soviet school of transcendence theory:
- **A. O. Gelfond (1929)** proved the transcendence of $\alpha^\beta$ whenever $\beta$ is an
  *imaginary quadratic* irrationality, immediately establishing the transcendence of **Gelfond's
  constant** $e^\pi = (-1)^{-i}$.
- **R. O. Kuzmin (1930)** extended Gelfond's interpolation method to *real quadratic*
  irrationalities $\beta$, thereby proving the transcendence of $2^{\sqrt{2}}$.
- **A. O. Gelfond (1934)** (*«Sur le septième problème de D. Hilbert»* / *«О седьмой проблеме
  Гильберта»*, *Doklady Akademii Nauk SSSR* **2** (1934), no. 1, 1–6; full proof in *Izvestiya
  Akademii Nauk SSSR* **7** (1934), no. 4, 623–634) solved Hilbert's Seventh Problem in complete
  generality for every irrational algebraic $\beta$ (proved independently later the same year by
  Theodor Schneider, giving the **Gelfond–Schneider theorem**).

Gelfond's 1934 method — combining Siegel's pigeonhole lemma, an auxiliary exponential polynomial
with high-order zeros, analytic extrapolation via the maximum modulus principle, and a norm lower
bound for nonzero algebraic integers — became the template for much of twentieth-century
transcendence theory, culminating in Baker's theory of linear forms in logarithms.

## What the paper does

Assume for contradiction that $\alpha, \beta, \gamma \in \mathbb{C}$ are algebraic over
$\mathbb{Q}$, with $\exp(\log \alpha) = \alpha$, $\log \alpha \ne 0$, $\beta \notin \mathbb{Q}$,
and $\gamma = \exp(\beta \log \alpha)$ also algebraic. Let $K = \mathbb{Q}(\alpha, \beta, \gamma)$
have degree $d = [K : \mathbb{Q}]$, and choose a common positive integer denominator $D$ such that
$D\alpha, D\beta, D\gamma$ are algebraic integers.

1. **Construction of an auxiliary exponential polynomial (Siegel's Lemma).**
   For a large integer parameter $N$, choose $M_0 = N$, $L = N^4$, and $K_0 = N^6$, and form
   $$
     f(z) = \sum_{\lambda_1 = 0}^{L-1} \sum_{\lambda_2 = 0}^{L-1}
       p_{\lambda_1, \lambda_2}\, \exp\!\big((\lambda_1 + \lambda_2 \beta)(\log\alpha)\, z\big)
   $$
   with integer coefficients $p_{\lambda_1, \lambda_2}$. For each $0 \le m < M_0$ and
   $0 \le k < K_0$, the condition $f^{(k)}(m) = 0$ is equivalent to the vanishing of the algebraic
   expression $\sum_{\lambda_1, \lambda_2} p_{\lambda_1, \lambda_2} (\lambda_1 + \lambda_2 \beta)^k
   \alpha^{\lambda_1 m} \gamma^{\lambda_2 m}$. Clearing $D^{k + 2 L m}$ and reducing powers of
   $D\alpha, D\beta, D\gamma$ to a monomial spanning set of size $d_{\mathrm{span}}$ yields
   $d_{\mathrm{span}} M_0 K_0 = d_{\mathrm{span}} N^7$ homogeneous integer linear equations in
   $L^2 = N^8$ unknowns. By Siegel's pigeonhole lemma, for large $N$ there is a nonzero integer
   solution with $|p_{\lambda_1, \lambda_2}| \le (C_{\mathrm{mat}} N)^{12 d_{\mathrm{span}} N^5}$.
2. **Nonvanishing and maximal order of vanishing.**
   Because $\beta \notin \mathbb{Q}$ and $\log\alpha \ne 0$, the $L^2$ frequencies
   $(\lambda_1 + \lambda_2 \beta)\log\alpha$ are pairwise distinct. Evaluating the derivatives
   $f^{(k)}(0)$ for $0 \le k < L^2$ yields a nonsingular Vandermonde system, so $f$ cannot have all
   derivatives vanish at $0$. Let $K \ge K_0 = N^6$ be the smallest order for which some
   $0 \le m_0 < M_0$ satisfies $f^{(K)}(m_0) \ne 0$.
3. **Algebraic lower bound (Norm Inequality).**
   Clearing $D^{K + 2 L m_0}$ from $(\log\alpha)^{-K} f^{(K)}(m_0)$ produces a nonzero algebraic
   integer $\xi \in K$. Its norm $N_{K/\mathbb{Q}}(\xi) = \prod_{\sigma : K \hookrightarrow
   \mathbb{C}} \sigma(\xi)$ is a nonzero rational integer, hence $|N_{K/\mathbb{Q}}(\xi)| \ge 1$.
   Bounding every conjugate $|\sigma(\xi)| \le (C_{\mathrm{alg}} N^6)^K$ gives
   $$
     1 \le |f^{(K)}(m_0)| \cdot \big(C_{\mathrm{low}}\, N^{6d}\big)^K.
   $$
4. **Complex-analytic upper bound (Zero-Factorization + Maximum Modulus Principle).**
   Since $f$ is entire and vanishes to order $\ge K$ at $0, 1, \ldots, M_0 - 1$, it factors as
   $f(z) = \big(\prod_{m=0}^{M_0 - 1} (z - m)^K\big) g(z)$ for an entire function $g$, with
   $f^{(K)}(m_0) = K!\, g(m_0) \prod_{m \ne m_0} (m_0 - m)^K$. Applying the maximum modulus
   principle to $g$ on the circle $|w| = R := K / N^4$ (where $L R = K$ and $R - M_0 \ge R/2$)
   yields
   $$
     |f^{(K)}(m_0)| \cdot (R - M_0)^{K M_0}
       \le K!\, M_0^{K M_0} \sup_{|w|=R} |f(w)|
       \le K^K N^{K N} \big(C_{\mathrm{mat}} e^{C_{\mathrm{exp}}} N^2\big)^K.
   $$
5. **Contradiction.**
   Combining the algebraic lower bound and analytic upper bound, taking $K$-th roots, and using
   $K \ge N^6$ gives $N^{N - 6d - 8} \le C_{\mathrm{tot}} \cdot 2^N$, which is impossible for
   $N \ge \max(12 d_{\mathrm{span}}, 12 d + 20, 4, \lceil C_{\mathrm{tot}} \rceil + 1)$.

## What the Lean file proves

| Paper / Component | Lean | Status |
|---|---|---|
| Siegel's Lemma (integer pigeonhole & real-exponent forms) | `siegel_lemma`, `siegel_lemma_real` | proved |
| Clearing denominators of algebraic numbers to algebraic integers | `exists_nat_mul_isIntegral`, `exists_common_denom_isIntegral` | proved |
| Monomial power reduction for algebraic integers ($|c_{r,i}| \le C^r$) | `exists_power_reduction_bound` | proved |
| Fundamental norm lower bound $1 \le \|\xi\| M^{d-1}$ | `algebraic_int_norm_lower_bound`, `algebraic_int_norm_lower_bound_div` | proved |
| Vandermonde derivative nonvanishing for exponential polynomials | `iteratedDeriv_exp_mul`, `iteratedDeriv_expSum`, `exists_iteratedDeriv_expSum_ne_zero` | proved |
| Complex zero-factorization via iterated `dslope` | `differentiable_dslope_entire`, `exists_entire_mul_pow_sub`, `exists_entire_mul_prod_pow_sub` | proved |
| Exact evaluation of $f^{(K)}(m_0)$ & Schwarz / maximum-modulus bound | `iteratedDeriv_eq_factorial_mul_of_zeros`, `schwarz_max_modulus_deriv_bound` | proved |
| Auxiliary exponential polynomial construction | `exists_auxiliary_expPoly` | proved |
| **Gelfond–Schneider Theorem** ($\exp(\beta \log\alpha)$, `Complex.cpow`, `Real.rpow`) | `gelfond_schneider`, `gelfond_schneider_cpow`, `gelfond_schneider_rpow` | proved |
| Transcendence of **Gelfond's constant** $e^\pi$ (in $\mathbb{C}$ and $\mathbb{R}$) | `transcendental_exp_pi_complex`, `transcendental_exp_pi` | proved |
| Transcendence of **Hilbert's example** $2^{\sqrt{2}}$ | `transcendental_two_rpow_sqrt_two` | proved |
| Transcendence of irrational ratios of logarithms $\log\gamma / \log\alpha$ | `transcendental_log_ratio` | proved |

### Notes on the formalization

- **Zero `sorry`, standard axioms only.** The entire proof of the Gelfond–Schneider theorem and all
  corollaries is completely formalized in `SovietLean.NumberTheory.Gelfond1934Hilbert7` with zero
  `sorry` and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Basis-free Siegel reduction.** Rather than inverting a change-of-basis matrix for
  $K = \mathbb{Q}(\alpha, \beta, \gamma)$, `exists_power_reduction_bound` reduces powers of the
  algebraic integers $D\alpha, D\beta, D\gamma$ directly onto the finite monomial spanning family
  $\{(D\alpha)^{i_1}(D\beta)^{i_2}(D\gamma)^{i_3}\}$ with an elementary inductive bound
  $|c(r, i)| \le C^r$. Requiring all $d_1 d_2 d_3$ spanning coordinates to vanish is sufficient to
  force $f^{(k)}(m) = 0$ and keeps the integer matrix height completely explicit.
- **No contour integration needed.** Complex-analytic zero-factorization uses Mathlib's
  `Complex.differentiableOn_dslope` iteratively, exact derivative evaluation at a zero of order $K$
  uses `iteratedDeriv_mul_pow_sub_of_analytic`, and the analytic extrapolation bound uses only the
  Maximum Modulus Principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`) on the circle
  $|w| = R = K / N^4$.
- **Logarithm-free final comparison.** Because the Siegel height is bounded by an explicit natural
  number power $H = (C_{\mathrm{mat}} N)^{12 d_{\mathrm{span}} N^5} \le (C_{\mathrm{mat}} N)^K$
  and $L R = K$, both the algebraic lower bound and analytic upper bound are pure $K$-th powers.
  Canceling the $K$-th root reduces the final contradiction to comparing $N^{N - 6d - 8}$ against
  $C_{\mathrm{tot}} \cdot 2^N$ without taking logarithms or real powers.

## What is not formalized

- **Quantitative transcendence measures:** Gelfond's subsequent effective lower bounds on
  $|\beta \log\alpha - \log\gamma|$ and transcendence measures for $\alpha^\beta$ (developed in
  Gelfond's 1935–1949 papers and 1952 monograph *Transcendental and Algebraic Numbers*) are beyond
  the scope of the 1934 theorem formalized here.
- **Copyright status:** Because A. O. Gelfond died in 1968, the 1934 papers remain in copyright, so
  no `translation.md` is included.
