## Background

In a celebrated four-part series in *Matematicheskii Sbornik* (1937–1938), Aleksandr Danilovich
Alexandrov (1912–1999) revolutionized the Brunn–Minkowski theory of convex bodies by proving the
**Alexandrov–Fenchel inequality** for mixed volumes—independently of W. Fenchel's announcement
(1936) and with the first complete published proofs. In the fourth memoir,
*"К теории смешанных объёмов выпуклых тел. IV. Смешанные дискриминанты и смешанные объёмы"*
(*Matematicheskii Sbornik* (N.S.) **3(45)**, 1938, no. 2, 227–251), Alexandrov gave a second,
remarkably transparent proof built on an algebraic theorem of independent depth and wide reach:
**Alexandrov's Mixed Discriminant Inequality**.

Alexandrov's 1938 algebraic method—establishing that a family of symmetric bilinear forms has exact
**Lorentzian signature** $(1, d - 1)$ by proving nondegeneracy inductively and deforming continuously
to a canonical identity form—has become one of the most influential proof architectures in modern
mathematics. Specialized to diagonal matrices, mixed discriminants reduce directly to matrix
**permanents**, making Alexandrov's inequality the decisive tool in Egorychev's (1981) and
Falikman's (1981) independent resolutions of the **van der Waerden permanent conjecture**, as well as
a direct ancestor of the theory of **Lorentzian polynomials** (Brändén–Huh, 2020) and Hodge–Riemann
relations in combinatorics and convex geometry.

Because the 1938 paper is still in copyright, this entry hosts no translation or scan; it provides
mathematical notes and a complete Lean 4 formalization of Alexandrov's Lorentzian signature lemma,
the full algebraic calculus of mixed discriminants, Alexandrov's original 1938 signature-continuity
proof of the Mixed Discriminant Inequality (including the exact equality criterion), and its
principal corollaries (log-concavity, Minkowski's determinant inequality, and Loewner monotonicity).

## Mathematical summary

### 1. Alexandrov's Lorentzian signature lemma (§1)

Let $V$ be a real vector space and $B : V \times V \to \mathbb{R}$ a symmetric bilinear form. Call
$B$ **Lorentzian** (at most one positive square) if there exists $e \in V$ with $B(e, e) > 0$ such
that $B(v, v) \le 0$ for all $v \in e^\perp = \{v \in V : B(e, v) = 0\}$, and **strictly Lorentzian**
if $B(v, v) < 0$ for all nonzero $v \in e^\perp$.

- **Reversed Cauchy–Schwarz inequality (`alexandrov_lorentzian_ineq`):** Whenever $B$ is Lorentzian
  and $B(y, y) \ge 0$,
  $$B(x, x)\, B(y, y) \le B(x, y)^2 \qquad (\forall x \in V).$$
  The proof is a three-line orthogonal decomposition: for $B(y, y) > 0$ we have $B(e, y) \ne 0$, and
  setting $w = x - \frac{B(x, y)}{B(y, y)} y$ and $v = B(e, w)\, y - B(e, y)\, w \in e^\perp$ gives
  $$0 \ge B(v, v) = B(e, w)^2\, B(y, y) + B(e, y)^2\, B(w, w),$$
  whence $B(w, w) = B(x, x) - B(x, y)^2 / B(y, y) \le 0$.
- **Equality case (`alexandrov_lorentzian_eq_iff`):** If $B$ is strictly Lorentzian and $B(y, y) > 0$,
  then $B(x, y)^2 = B(x, x)\, B(y, y)$ if and only if $x = t y$ for some $t \in \mathbb{R}$.
- **Matrix eigenvalue criterion (`isLorentzian_of_eigenvalues`, `isStrictlyLorentzian_of_eigenvalues`):**
  A real symmetric $m \times m$ matrix with one strictly positive eigenvalue and all remaining
  eigenvalues $\le 0$ (resp. $< 0$) induces a (strictly) Lorentzian bilinear form on $\mathbb{R}^m$.
- **Homotopy invariance (`isStrictlyLorentzian_homotopy`):** If $t \mapsto B_t$ ($t \in [0, 1]$) is a
  continuous path of symmetric **nondegenerate** bilinear forms on a finite-dimensional real normed
  space $W$ and $B_0$ is strictly Lorentzian, then $B_t$ is strictly Lorentzian for every
  $t \in [0, 1]$. Both openness and closedness of the strictly Lorentzian locus follow directly from
  compactness of the unit sphere in $W$ and the nondegeneracy hypothesis (without requiring
  continuity of individual eigenvalues).

### 2. Mixed discriminants $D(A_1, \dots, A_n)$ (§§1–2)

For an $n$-tuple of $n \times n$ real matrices $A_1, \dots, A_n$, the **mixed discriminant** is the
normalized average over all permutations $\sigma \in S_n$ of the column-mixed determinants:
$$D(A_1, \dots, A_n) = \frac{1}{n!} \sum_{\sigma \in S_n} \det\!\bigl(A_{\sigma(1)}^{(\cdot, 1)}, \dots, A_{\sigma(n)}^{(\cdot, n)}\bigr).$$
Equivalently, $D$ is the unique symmetric multilinear form polarizing the determinant:

- **Polarization and multinomial expansion (`mixedDisc_const`, `det_sum_eq_sum_mixedDisc`, `det_smul_add_smul`):**
  $D(A, \dots, A) = \det A$, and for any matrices $A_1, \dots, A_m$ and scalars $t_1, \dots, t_m$,
  $$\det\!\left(\sum_{k=1}^m t_k A_k\right) = \sum_{j_1, \dots, j_n} t_{j_1} \cdots t_{j_n}\, D(A_{j_1}, \dots, A_{j_n}).$$
  In particular, for two matrices $A, B$,
  $$\det(t A + s B) = \sum_{k=0}^n \binom{n}{k} t^k s^{n-k}\, D(\underbrace{A, \dots, A}_{k}, \underbrace{B, \dots, B}_{n-k}).$$
- **Symmetry, multilinearity, transpose invariance, and congruence covariance:** $D$ is symmetric
  under permutations of its arguments, linear in each slot, invariant under transposing all matrices,
  and satisfies $D(P^\mathsf{T} A_1 P, \dots, P^\mathsf{T} A_n P) = (\det P)^2\, D(A_1, \dots, A_n)$.
- **Laplace-type diagonal expansion (`mixedDisc_snoc_diagonal`):** When the last argument is a
  diagonal matrix $\operatorname{diag}(d_1, \dots, d_{n+1})$,
  $$D(A_1, \dots, A_n, \operatorname{diag}(d)) = \frac{1}{n + 1} \sum_{i=1}^{n+1} d_i\, D\bigl(A_1^{(i)}, \dots, A_n^{(i)}\bigr),$$
  where $A^{(i)}$ denotes the $n \times n$ principal submatrix obtained by deleting row $i$ and
  column $i$.
- **Positivity (`mixedDisc_pos_of_posDef`, `mixedDisc_nonneg_of_posSemidef`):** By induction on the
  dimension—congruently reducing the last matrix to $I$ and applying the diagonal expansion—$D(A_1, \dots, A_n) > 0$
  whenever all $A_k$ are symmetric positive definite, and $D(A_1, \dots, A_n) \ge 0$ by continuity
  whenever all $A_k$ are positive semidefinite.
- **Permanent specialization (`mixedDisc_diagonal_eq_permanent`):** For any $n \times n$ matrix $M$,
  setting $A_k = \operatorname{diag}(M_{1k}, \dots, M_{nk})$ yields
  $$D(A_1, \dots, A_n) = \frac{1}{n!}\,\operatorname{perm}(M).$$

### 3. Alexandrov's Mixed Discriminant Inequality (1938, Theorem I)

Let $n \ge 2$ (written $m = n + 2$), and fix $n$ symmetric positive-definite matrices
$C_1, \dots, C_n \in \mathrm{Sym}_{n+2}(\mathbb{R})$. Consider the symmetric bilinear form on
$\mathrm{Sym}_{n+2}(\mathbb{R})$ defined by
$$\Phi_C(X, Y) = D(X, Y, C_1, \dots, C_n).$$

- **Inductive Signature Theorem (`mixedDiscBilin_isStrictlyLorentzian`):** For every $n \ge 0$ and
  every tuple $C_1, \dots, C_n$ of positive-definite $(n + 2) \times (n + 2)$ matrices, $\Phi_C$ is
  **strictly Lorentzian** on $\mathrm{Sym}_{n+2}(\mathbb{R})$.
  Alexandrov's induction proceeds in three steps:
  1. *Canonical identity form (`mixedDisc_tuple2_ones`):* When $C_1 = \dots = C_n = I$,
     $$D(X, Y, I, \dots, I) = \frac{\operatorname{tr}(X)\operatorname{tr}(Y) - \operatorname{tr}(XY)}{(n + 2)(n + 1)},$$
     which is positive at $X = Y = I$ (giving $1 > 0$) and strictly negative definite on the
     trace-zero hyperplane $\operatorname{tr}(X) = 0$ (where it equals $-\operatorname{tr}(X^2) / ((n+2)(n+1)) < 0$).
     This immediately handles the base case $n = 0$ (dimension $2$) and gives the starting point
     $t = 0$ of the homotopy in every dimension.
  2. *Nondegeneracy in dimension $n + 3$:* Suppose $\Phi_D(X, Y) = 0$ for all symmetric $Y$.
     Congruently reduce $D_{n+1}$ to $I$, transforming $X \mapsto X'$ and $D_k \mapsto D'_k$. Testing
     against $Y' = E_{ii}$ via `mixedDisc_snoc_single` gives
     $D(X'^{(i)}, I, D'^{(i)}_1, \dots, D'^{(i)}_n) = 0$ for every $i$. By the induction hypothesis
     in dimension $n + 2$, each $D(X'^{(i)}, X'^{(i)}, D'^{(i)}_1, \dots, D'^{(i)}_n) \le 0$.
     Meanwhile testing against $Y' = X'$ via `mixedDisc_snoc_one` says the sum over all $i$ vanishes;
     hence every term vanishes, so by the inductive equality criterion $X'^{(i)} = 0$ for every $i$.
     Since $n + 3 \ge 3$, every entry $(r, c)$ lies in some principal minor, forcing $X' = 0$ and
     hence $X = 0$.
  3. *Homotopy on $[0, 1]$:* Along the path $C_k(t) = (1 - t) I + t C_k$ ($t \in [0, 1]$), every
     $C_k(t)$ is positive definite, so $\Phi_{C(t)}$ is nondegenerate for all $t \in [0, 1]$ and
     strictly Lorentzian at $t = 0$. By `isStrictlyLorentzian_homotopy`, $\Phi_C = \Phi_{C(1)}$ is
     strictly Lorentzian.
- **Main Inequality and Equality Case (`alexandrov_mixed_discriminant_ineq`, `alexandrov_mixed_discriminant_eq_iff`):**
  For every symmetric $A$ and positive-definite $B, C_1, \dots, C_n$,
  $$D(A, A, C_1, \dots, C_n)\, D(B, B, C_1, \dots, C_n) \le D(A, B, C_1, \dots, C_n)^2,$$
  with equality if and only if $A = t B$ for some $t \in \mathbb{R}$. Passing to the limit
  $B + \varepsilon I, C_k + \varepsilon I$ ($\varepsilon \to 0^+$) yields the positive-semidefinite
  extension (`alexandrov_mixed_discriminant_ineq_posSemidef`).

### 4. Corollaries

1. **Log-concavity (`mixedDisc_log_concave`):** For positive-semidefinite $A, B$, the sequence
   $d_k = D(A^k, B^{n-k})$ satisfies $d_{k-1} d_{k+1} \le d_k^2$ for $1 \le k \le n - 1$.
2. **Minkowski's determinant inequality (`minkowski_det_ineq`, `minkowski_det_ineq_posSemidef`):**
   Log-concavity forces $d_k^n \ge (\det A)^k (\det B)^{n-k}$ for every $0 \le k \le n$; substituting
   into $\det(A + B) = \sum_{k=0}^n \binom{n}{k} d_k$ and applying the binomial theorem gives
   $$(\det A)^{1/n} + (\det B)^{1/n} \le \bigl(\det(A + B)\bigr)^{1/n}.$$
   Geometrically, this is the Brunn–Minkowski inequality for centered ellipsoids.
3. **Loewner monotonicity (`mixedDisc_mono`, `mixedDisc_strictMono`):** If $B - A$ is positive
   (semi)definite and $C_1, \dots, C_n$ are positive (semi)definite, then
   $D(A, C_1, \dots, C_n) \le D(B, C_1, \dots, C_n)$ (strictly when all are positive definite).

## What the Lean file proves

| Paper / Topic | Lean declaration | Status |
|---|---|---|
| §1: Reversed Cauchy–Schwarz for Lorentzian forms & equality case | `alexandrov_lorentzian_ineq`, `alexandrov_lorentzian_eq_iff` | proved |
| §1: Lorentzian signature from symmetric matrix eigenvalues | `isLorentzian_of_eigenvalues`, `isStrictlyLorentzian_of_eigenvalues` | proved |
| §1: Homotopy invariance of strict Lorentzian signature on $[0, 1]$ | `isStrictlyLorentzian_homotopy` | proved |
| §1: Polarization $D(A, \dots, A) = \det A$, symmetry, multilinearity | `mixedDisc_const`, `mixedDisc_comp_perm`, `mixedDisc_update_add`, `mixedDisc_update_smul` | proved |
| §1: Multinomial and two-matrix binomial determinant expansions | `det_sum_eq_sum_mixedDisc`, `det_smul_add_smul` | proved |
| §1: Transpose invariance and left/right/congruence covariance | `mixedDisc_transpose`, `mixedDisc_mul_left`, `mixedDisc_mul_right`, `mixedDisc_conj` | proved |
| §2: Laplace-type diagonal expansion along principal minors | `mixedDisc_snoc_diagonal`, `mixedDisc_snoc_one`, `mixedDisc_snoc_single` | proved |
| §2: Strict positivity ($A_k \succ 0$) and nonnegativity ($A_k \succeq 0$) | `mixedDisc_pos_of_posDef`, `mixedDisc_nonneg_of_posSemidef` | proved |
| §1: Permanent specialization $D(\operatorname{diag}(\mathrm{col}_k M)) = \operatorname{perm}(M)/n!$ | `mixedDisc_diagonal_eq_permanent` | proved |
| §2: Exact trace formula for $D(X, Y, I, \dots, I)$ | `mixedDisc_tuple2_ones` | proved |
| Theorem I: Strict Lorentzian signature of $\Phi_C$ on $\mathrm{Sym}_{n+2}(\mathbb{R})$ | `mixedDiscBilin_isStrictlyLorentzian` | proved |
| Theorem I: Alexandrov's Mixed Discriminant Inequality & equality case | `alexandrov_mixed_discriminant_ineq`, `alexandrov_mixed_discriminant_eq_iff` | proved |
| Theorem I: Positive-semidefinite extension | `alexandrov_mixed_discriminant_ineq_posSemidef` | proved |
| Corollary: Log-concavity of mixed-discriminant coefficients | `mixedDisc_log_concave` | proved |
| Corollary: Minkowski determinant inequality (PosDef & PosSemidef) | `minkowski_det_ineq`, `minkowski_det_ineq_posSemidef` | proved |
| Corollary: Monotonicity in the Loewner partial order | `mixedDisc_mono`, `mixedDisc_strictMono` | proved |

## How the formal statements match the paper

- **Faithfulness to Alexandrov's 1938 proof:** The Lean formalization follows Alexandrov's original
  argument in §§1–2 almost step for step: the Lorentzian reversed Cauchy–Schwarz lemma, the diagonal
  minor expansion, the inductive nondegeneracy theorem in dimension $n + 3$ via testing against
  $E_{ii}$ and $X'$, and continuous deformation from $(I, \dots, I)$ to $(C_1, \dots, C_n)$.
- **Signature continuity without spectral tracking:** Rather than tracking individual eigenvalues of
  the $\binom{n+3}{2} \times \binom{n+3}{2}$ Gram matrix of $\Phi_{C(t)}$ along $[0, 1]$,
  `isStrictlyLorentzian_homotopy` proves directly that the strictly Lorentzian set is clopen in
  $[0, 1]$ using only compactness of the unit sphere in finite dimensions and nondegeneracy. This
  captures the exact topological content of Sylvester's inertia constancy in a completely
  elementary, coordinate-free form.
- **Dimension indexing:** To avoid index casts for $n - 2$, Theorem I and `tuple2` are stated for
  matrices of size $(n + 2) \times (n + 2)$ with $n$ background matrices `C : Fin n → ...`, covering
  every dimension $\ge 2$ uniformly.
- **Scope:** Part IV of Alexandrov's 1938 series also uses the Mixed Discriminant Inequality to
  deduce the geometric Alexandrov–Fenchel inequality for mixed volumes of polytopes and general
  convex bodies via support-function Hessians and polyhedral approximation (§§3–5). The present
  formalization covers the complete algebraic core (§§1–2, Theorem I, and its matrix-analytic
  corollaries).
