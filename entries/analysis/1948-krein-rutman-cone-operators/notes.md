## Background

M. G. Krein and M. A. Rutman's landmark 93-page memoir *Линейные операторы, оставляющие
инвариантным конус в пространстве Банаха* (*Linear operators leaving invariant a cone in a Banach
space*, *Uspekhi Matematicheskikh Nauk* **3** (1948), no. 1(23), 3–95; English translation in
*Amer. Math. Soc. Transl.*, Ser. 1, No. 26 (1950), reprinted in Vol. 10 (1962), 199–325)
created the systematic geometric and spectral theory of cones in Banach spaces. Building on
O. Perron's (1907) and G. Frobenius's (1912) theorems for positive matrices, R. Jentzsch's (1912)
theorem for integral operators with positive kernels, and M. G. Krein's pre-war Odessa school work
on positive functionals and ordered Banach spaces, Krein and Rutman replaced coordinatewise
positivity with invariance of an abstract closed convex cone $K \subset E$.

The memoir became one of the most cited references in twentieth-century functional analysis,
underpinning positive operator semigroups, elliptic PDE principal eigenvalues (via the Hopf
boundary-point lemma), Markov chains and dynamical systems, mathematical economics, and ordered
Banach space theory.

## What the paper does

1. **Cones, induced order, and dual cones (§1–§2).** A closed convex subset $K$ of a real Banach
   space $E$ is a *proper (pointed) cone* if $t K \subseteq K$ for all $t \ge 0$, $K + K \subseteq K$,
   and $K \cap (-K) = \{0\}$; it is *solid* if $\operatorname{int}(K) \ne \emptyset$. The cone
   induces a partial order $x \le_K y \iff y - x \in K$ (and strict interior order
   $x <_K y \iff y - x \in \operatorname{int}(K)$), in which every interior point $u \in \operatorname{int}(K)$
   acts as an order unit: for every $x \in E$, there exists $t > 0$ with $-t u \le_K x \le_K t u$.
   Every $K$-positive linear functional on a solid cone is automatically continuous. By Hahn–Banach
   separation, $K$ is recovered from its dual cone $K^* = \{f \in E^* \mid \forall x \in K,\, f(x) \ge 0\}$
   as $K = \{x \in E \mid \forall f \in K^*,\, f(x) \ge 0\}$.
2. **Krein's extension theorem (Theorem 1.1) and strictly positive functionals (§2).**
   Generalizing the Riesz–Kantorovich extension principle, Krein and Rutman prove that if a
   subspace $M \subseteq E$ meets $\operatorname{int}(K)$, any $K$-positive linear functional
   $f_0 : M \to \mathbb R$ extends to a continuous $K$-positive functional $f \in K^*$ on all of
   $E$. Moreover, in every separable normed space (and in particular every finite-dimensional space)
   with a proper closed solid cone $K$, there exists a strictly positive functional $\varphi \in K^*$
   satisfying $\varphi(x) > 0$ for all $x \in K \setminus \{0\}$; in finite dimensions these are
   precisely the interior points of $K^*$, making $K^*$ itself a proper closed solid cone.
3. **Strong Krein–Rutman theorem (§6).** If $T : E \to E$ is *strongly positive*
   ($T(K \setminus \{0\}) \subseteq \operatorname{int}(K)$) on a nontrivial finite-dimensional
   space (or compact strongly positive in Banach spaces), then:
   - the spectral radius $r > 0$ is a simple eigenvalue with an interior eigenvector
     $v \in \operatorname{int}(K)$ ($T v = r v$);
   - $v$ is the unique positive eigenvector up to positive scaling, and $\ker(T - r I) = \mathbb R v$;
   - $r$ strictly dominates the modulus of every other eigenvalue: $|\mu| < r$ for every real
     eigenvalue $\mu \ne r$, and $\sqrt{a^2 + b^2} < r$ for every non-real eigenvalue $a + i b$;
   - the Banach adjoint $T^*$ has a unique (up to scaling) strictly positive eigenvector
     $f \in \operatorname{int}(K^*)$ with $T^* f = r f$;
   - $r$ satisfies the Collatz–Wielandt minimax identities
     $$r = \sup \{t \ge 0 \mid \exists x \in K \setminus \{0\},\; t x \le_K T x\}
         = \inf \{t \ge 0 \mid \exists x \in \operatorname{int}(K),\; T x \le_K t x\}$$
     and the dual-functional ratio minimax identities.
4. **Weak Krein–Rutman theorem (Theorem 6.1).** Even when $T$ is merely cone-preserving
   ($T(K) \subseteq K$), approximating $T$ by the strongly positive rank-one perturbations
   $T_\varepsilon x = T x + \varepsilon \varphi(x) u$ ($\varepsilon \to 0^+$) yields a
   non-negative spectral-radius eigenvalue $r \ge 0$ admitting both a primal eigenvector
   $v \in K \setminus \{0\}$ ($T v = r v$) and a dual eigenvector $f \in K^* \setminus \{0\}$
   ($T^* f = r f$), with $|\mu| \le r$ and $\sqrt{a^2 + b^2} \le r$ for all real and complex
   eigenvalues of $T$.
5. **Perron–Frobenius theorems.** Specializing to $E = \mathbb R^n$ ($n > 0$) with the
   non-negative orthant $K = \mathbb R_+^n$ recovers Perron's theorem (1907) for strictly positive
   matrices and Frobenius's non-negative spectral-radius theorem directly from the Strong and Weak
   Krein–Rutman theorems.

## What the Lean file proves

| Result | Lean | Status |
|---|---|---|
| Cone partial order (reflexivity, transitivity, antisymmetry) | `SovietLean.KreinRutman1948.cone_le_refl`, `cone_le_trans`, `cone_le_antisymm` | proved |
| Interior stability $K + \operatorname{int}(K) \subseteq \operatorname{int}(K)$ and scaling | `SovietLean.KreinRutman1948.add_interior_mem_interior`, `smul_mem_interior` | proved |
| Order-unit property of interior points | `SovietLean.KreinRutman1948.exists_le_smul_of_mem_interior`, `exists_abs_le_smul_of_mem_interior` | proved |
| Dual cone $K^*$: closed, convex, pointed, positive on $\operatorname{int}(K)$ | `SovietLean.KreinRutman1948.dualCone`, `pointed_dualCone`, `dualCone_pos_of_mem_interior` | proved |
| Bipolar / Hahn–Banach separation characterization of $K$ | `SovietLean.KreinRutman1948.mem_cone_iff_dualCone`, `exists_dualCone_pos` | proved |
| Automatic continuity of $K$-positive linear functionals | `SovietLean.KreinRutman1948.continuous_of_nonneg_on_cone` | proved |
| Krein's extension theorem (1948, Theorem 1.1) | `SovietLean.KreinRutman1948.krein_extension_theorem` | proved |
| Krein's strictly positive functional theorem (separable & finite-dim) | `SovietLean.KreinRutman1948.krein_exists_strictly_positive_functional_separable`, `krein_exists_strictly_positive_functional` | proved |
| Characterization of $\operatorname{int}(K^*)$ and `dualProperSolidCone` | `SovietLean.KreinRutman1948.mem_interior_dualCone_iff`, `dualProperSolidCone` | proved |
| Master real & complex spectral bounds from $T v \le_K r v$ | `SovietLean.KreinRutman1948.real_eigenvalue_abs_le_of_le_smul`, `complex_eigenvalue_norm_le_of_le_smul` | proved |
| Strong Krein–Rutman existence (Collatz–Wielandt proof) | `SovietLean.KreinRutman1948.strong_krein_rutman_exists` | proved |
| Uniqueness of the positive eigenvector & simplicity of $\ker(T - r I)$ | `SovietLean.KreinRutman1948.strong_krein_rutman_unique_positive_eigenvector`, `strong_krein_rutman_eigenspace_simple` | proved |
| Strict real & complex spectral gaps ($|\mu| < r$, $\sqrt{a^2 + b^2} < r$) | `SovietLean.KreinRutman1948.strong_krein_rutman_real_eigenvalue_strict`, `strong_krein_rutman_complex_spectral_gap` | proved |
| Dual Strong Krein–Rutman theorem ($T^* f = r f$, $f \in \operatorname{int}(K^*)$) | `SovietLean.KreinRutman1948.dualOp_isStronglyPositive`, `strong_krein_rutman_dual` | proved |
| Collatz–Wielandt minimax (cone-order and dual-ratio forms) | `SovietLean.KreinRutman1948.collatz_wielandt_cone_minimax`, `collatz_wielandt_dual_minimax` | proved |
| Weak Krein–Rutman theorem (1948, Theorem 6.1, primal + dual) | `SovietLean.KreinRutman1948.weak_krein_rutman`, `weak_krein_rutman_primal`, `weak_krein_rutman_dual` | proved |
| Upper Collatz–Wielandt infimum for cone-preserving operators | `SovietLean.KreinRutman1948.weak_krein_rutman_spectral_radius_inf` | proved |
| Non-negative orthant $\mathbb R_+^n$ and its interior | `SovietLean.KreinRutman1948.nonnegOrthant`, `mem_interior_nonnegOrthant_iff` | proved |
| Perron's theorem (1907) for strictly positive matrices | `SovietLean.KreinRutman1948.perron_positive_matrix` | proved |
| Frobenius's theorem for non-negative matrices | `SovietLean.KreinRutman1948.frobenius_nonneg_matrix` | proved |

## How the formal statements match the paper

- **Infinite-dimensional vs. finite-dimensional scope.** Sections 1 and 2 (`ProperSolidCone`,
  bipolar separation `mem_cone_iff_dualCone`, automatic continuity `continuous_of_nonneg_on_cone`,
  Krein's extension theorem `krein_extension_theorem`, and the separable strictly positive
  functional theorem `krein_exists_strictly_positive_functional_separable`), as well as the
  uniqueness, simplicity, and real/complex spectral-gap theorems for strongly positive operators
  (`strong_krein_rutman_unique_positive_eigenvector`,
  `strong_krein_rutman_simple_and_real_spectral_gap`,
  `strong_krein_rutman_complex_spectral_gap`), are proved in **arbitrary** (possibly
  infinite-dimensional) real normed spaces. Existence of the spectral-radius eigenvector
  (`strong_krein_rutman_exists`, `strong_krein_rutman_dual`, `weak_krein_rutman`) is formalized in
  finite-dimensional real normed spaces, where compactness of the cone unit sphere
  $S_K = K \cap S(0, 1)$ replaces the compactness hypothesis on $T$ in Krein–Rutman's
  infinite-dimensional Banach-space setting.
- **Complex eigenvalues without complexification boilerplate.** A non-real eigenvalue
  $\lambda = a + i b$ ($b \ne 0$) of a real linear operator $T : E \to E$ is expressed directly
  in $E$ via its 2-dimensional real invariant plane: $T x = a x - b y$, $T y = b x + a y$ with
  $(x, y) \ne (0, 0)$, which is algebraically equivalent to $T_{\mathbb C}(x + i y) = (a + i b)(x + i y)$
  in $E \otimes_{\mathbb R} \mathbb C$.
- **Mathlib dependencies.** The file relies only on standard Mathlib foundations—geometric and
  analytic Hahn–Banach (`geometric_hahn_banach_point_closed`, `exists_extension_of_le_sublinear`,
  `exists_dual_vector`), compactness and the generalized tube lemma (`generalized_tube_lemma`),
  Lindelöf subcovers (`TopologicalSpace.isOpen_iUnion_countable`), and `Matrix.mulVecLin`. All
  cone geometry, Krein extension, strictly positive functionals, Strong and Weak Krein–Rutman
  theorems, Collatz–Wielandt minimax identities, and Perron–Frobenius corollaries are proved from
  scratch in `SovietLean/Analysis/KreinRutman1948Cone.lean`.

## Idea of the proofs

- **Krein's extension theorem (Theorem 1.1).** Given $u \in M \cap \operatorname{int}(K)$, define
  the positively homogeneous subadditive functional $N(x) = \inf \{f_0(y) \mid y \in M,\, x \le_K y\}$,
  which is finite everywhere by the order-unit property of $u$. Applying Hahn–Banach
  (`exists_extension_of_le_sublinear`) gives a linear extension $g : E \to \mathbb R$ dominated by
  $N$; for every $x \in K$, $-x \le_K 0 \in M$ yields $g(-x) \le N(-x) \le 0$, so $g$ is
  $K$-positive, and hence automatically continuous on the normed space $E$.
- **Strictly positive functionals in separable spaces.** Every $x \in K \setminus \{0\}$ admits a
  unit-norm functional $g_x \in K^*$ with $g_x(x) > 0$. Since a separable normed space is second
  countable, the open cover $\{U_x\}_{x \in K \setminus \{0\}}$ where $U_x = \{y \mid g_x(y) > 0\}$
  admits a countable subcover $\{U_{x_n}\}_{n \in \mathbb N}$. The absolutely convergent series
  $\varphi = \sum_{n=0}^\infty 2^{-n} g_{x_n} \in E^*$ belongs to $K^*$ and is strictly positive
  on $K \setminus \{0\}$.
- **Brouwer-free Strong Krein–Rutman existence.** Define
  $r = \sup \{t \ge 0 \mid \exists x \in K \setminus \{0\},\; t x \le_K T x\}$.
  Strong positivity gives $r > 0$, while a strictly positive functional $\varphi \in K^*$
  (bounded below on the compact cone sphere $S_K$) yields a uniform upper bound. Taking a
  maximizing sequence $x_n \in S_K$ with $t_n \to r$ and passing to a convergent subsequence
  $x_{\varphi(n)} \to v \in S_K$ yields $r v \le_K T v$. If $T v - r v \ne 0$, then strong
  positivity sends $T(T v - r v)$ into $\operatorname{int}(K)$, so the order-unit property gives
  $s > 0$ with $(r + s^{-1}) T v \le_K T(T v)$, contradicting the maximality of $r$. Hence
  $T v = r v$ and $v = r^{-1} T v \in \operatorname{int}(K)$.
- **Simplicity and strict real/complex spectral gaps.** For a real eigenvector $T w = \mu w$, set
  $t_0 = \inf \{t \ge 0 \mid -t v \le_K w \le_K t v\} > 0$. If $t_0 v \pm w$ are both nonzero,
  strong positivity maps both into $\operatorname{int}(K)$, allowing $t_0 r / |\mu|$ to be
  strictly decreased while keeping $-s v \le_K w \le_K s v$, forcing $|\mu| < r$; otherwise
  $w = \pm t_0 v$ and $\mu = r$. For a complex eigenplane $T x = a x - b y$, $T y = b x + a y$
  ($b \ne 0$, $\rho = \sqrt{a^2 + b^2}$), the rotated vectors $w(\theta) = \cos\theta\, x + \sin\theta\, y$
  satisfy $T w(\theta) = \rho\, w(\theta - \alpha)$ with $\sin\alpha = b/\rho \ne 0$. Letting
  $t_0 = \inf \{t \ge 0 \mid \forall \theta,\, w(\theta) \le_K t v\} > 0$, the non-vanishing
  determinant $-\sin\alpha \ne 0$ rules out $t_0 v - w(\theta) = 0$ for every $\theta$; applying
  $T$ maps all $(t_0 r / \rho) v - w(\theta)$ into $\operatorname{int}(K)$, and the tube lemma on
  $\{t_0 r / \rho\} \times [0, 2\pi]$ uniformly decreases $t_0 r / \rho$, proving $\rho < r$.
- **Weak Krein–Rutman via rank-one perturbation.** For cone-preserving $T$, pick
  $u \in \operatorname{int}(K)$ and strictly positive $\varphi \in K^*$ and form
  $T_n x = T x + \frac{1}{n+1} \varphi(x) u$. Each $T_n$ is strongly positive, with normalized
  primal and dual eigenvectors $v_n \in S_K \cap \operatorname{int}(K)$, $f_n \in S_{K^*}$ for
  eigenvalue $r_n > 0$. Since $T v_n \le_K T_n v_n = r_n v_n$, the master cone-comparison lemmas
  immediately bound every real and complex eigenvalue of $T$ by $r_n$. Passing to a convergent
  subsequence in the compact product $[0, M] \times S_K \times S_{K^*}$ yields $(r, v, f)$
  simultaneously satisfying $T v = r v$, $T^* f = r f$, and spectral-radius dominance.

## To check

- Exact section and theorem numbering in the original 1948 *Uspekhi Matematicheskikh Nauk*
  **3**(1) scan for Theorem 1.1 (Krein's extension theorem) and Theorem 6.1 (Weak Krein–Rutman
  theorem), as well as Krein–Rutman's numbering for the strong-positivity theorem (Theorem 6.3).
