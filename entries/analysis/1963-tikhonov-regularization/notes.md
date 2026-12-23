## Background

In Jacques Hadamard's classical classification (1902), a mathematical problem $A x = y$ is
**well-posed** if a solution exists, is unique, and depends continuously on the data $y$; problems
failing any of these three conditions are **ill-posed** (*некорректно поставленные*). Throughout
the first half of the twentieth century, ill-posed problems—such as Fredholm integral equations of
the first kind, numerical differentiation, analytic continuation, and geophysical inversion—were
widely regarded as unphysical or numerically intractable, because arbitrarily small measurement
errors $\delta$ in $y_\delta$ get amplified without bound by a discontinuous inverse $A^{-1}$.

Andrei Nikolaevich Tikhonov (1906–1993) had already observed in 1943 that restricting $x$ to a
compact set restores continuous dependence (conditional well-posedness). In this four-page 1963
*Doklady* note—and its companion paper later the same year—Tikhonov took the decisive constructive
step: rather than requiring an explicit compact constraint a priori, he replaced the unregularized
equation $A x = y$ by minimizing a one-parameter family of **smoothing functionals**
$$M^\alpha[x, y] = \|A x - y\|^2 + \alpha \Omega[x] \qquad (\alpha > 0),$$
and proved that coordinating the regularization parameter $\alpha = \alpha(\delta)$ with the data
noise level $\delta$ yields a **regularizing algorithm** whose output converges to the exact
solution as $\delta \to 0^+$. This variational principle—known universally as **Tikhonov
regularization** (and in finite-dimensional statistics as **ridge regression**, later independently
popularized by Hoerl and Kennard in 1970)—founded the modern mathematical theory of inverse and
ill-posed problems.

## What the paper does

1. **Regularizing operators and smoothing functionals (§1).** Tikhonov considers Fredholm integral
   equations of the first kind $A z = u$ with noisy right-hand side $\tilde{u}$ satisfying
   $\|u - \tilde{u}\| \le \delta$. He introduces the smoothing functional
   $M^\alpha[z, \tilde{u}] = \|A z - \tilde{u}\|^2 + \alpha \Omega[z]$ (taking $\Omega[z]$ to be
   a quadratic stabilizing functional such as $\|z\|_{H^1}^2$ or $\|z\|_{L^2}^2$) and shows that
   for every $\alpha > 0$, $M^\alpha[\cdot, \tilde{u}]$ attains a unique minimizer $z_\alpha$
   characterized by its Euler–Lagrange equation and depending continuously on the data $\tilde{u}$.
2. **Stability and parameter-choice convergence theorem (§2).** Tikhonov establishes that if the
   regularization parameter $\alpha(\delta) > 0$ is chosen in coordination with the noise level
   $\delta$ so that $\alpha(\delta) \to 0$ while $\delta^2 / \alpha(\delta)$ remains controlled
   (in particular $\delta^2 / \alpha(\delta) \to 0$), then the regularized solutions
   $z_{\alpha(\delta)}(\tilde{u}_\delta)$ converge to the exact solution as $\delta \to 0^+$.

## What the Lean file proves

`SovietLean/Analysis/Tikhonov1963Regularization.lean` formalizes the complete Hilbert-space theory
of linear Tikhonov regularization for an arbitrary bounded linear operator $A : H_1 \to_L H_2$
between arbitrary real Hilbert spaces $H_1, H_2$ and any $\alpha > 0$:

| Paper / Topic | Lean | Status |
|---|---|---|
| Tikhonov smoothing functional $M^\alpha[x, y] = \|Ax - y\|^2 + \alpha \|x\|^2$ | `tikhonovFunctional` | def |
| Normal operator $A^* A + \alpha I$: exact quadratic form, symmetry, coercivity | `normalOp_inner_self`, `normalOp_symmetric`, `normalOp_coercive` | proved |
| Lax–Milgram invertibility of $A^* A + \alpha I$ and inverse bound $\le 1/\alpha$ | `normalBilin_isCoercive`, `normalOp_equiv`, `normalOpEquiv_symm_norm_le` | proved |
| Exact Euler–Lagrange normal equation $(A^* A + \alpha I) x_\alpha(y) = A^* y$ | `tikhonovSol_normal_eq` | proved |
| Exact quadratic excess identity $M^\alpha[x,y] - M^\alpha[x_\alpha,y] = \|A(x-x_\alpha)\|^2 + \alpha\|x-x_\alpha\|^2$ | `tikhonovFunctional_excess` | proved |
| Existence & uniqueness of the global minimizer (1963, §1) | `tikhonov_unique_minimizer` | proved |
| Automatic orthogonality $x_\alpha(y) \in (\ker A)^\perp$ | `tikhonovSol_mem_ker_orthogonal` | proved |
| Sharp stability $\|x_\alpha(y_1) - x_\alpha(y_2)\| \le \|y_1 - y_2\|/(2\sqrt{\alpha})$ and $\|A(\cdot)\| \le \|y_1 - y_2\|$ | `tikhonov_stability_sharp` | proved |
| Operator-norm bounds $\|R_\alpha\| \le 1/(2\sqrt{\alpha})$ and $\|A R_\alpha\| \le 1$ | `tikhonovOperator_norm_le`, `comp_tikhonovOperator_norm_le` | proved |
| Minimum-norm solution $x^\dagger$: $(\ker A)^\perp$ characterization, existence, uniqueness | `minNorm_solution_iff`, `minNorm_solution_unique`, `exists_minNorm_solution` | proved |
| Uniform energy bounds $\|x_\alpha(y)\| \le \|x^\dagger\|$ and $\|A x_\alpha(y) - y\| \le \sqrt{\alpha}\|x^\dagger\|$ | `tikhonovSol_norm_le_exact` | proved |
| Uniform bias contraction $\|x_\alpha(A u) - u\| \le \|u\|$ | `tikhonovSol_error_le_norm` | proved |
| Sharp source-condition rate $\|x_\alpha(A x^\dagger) - x^\dagger\| \le (\sqrt{\alpha}/2)\|w\|$ ($x^\dagger = A^* w$) | `tikhonov_source_condition_rate` | proved |
| Duality $(\operatorname{ran} A^*)^\perp = \ker A$ and density $\overline{\operatorname{ran} A^*} = (\ker A)^\perp$ | `orthogonal_range_adjoint`, `topologicalClosure_range_adjoint` | proved |
| General noiseless convergence $x_\alpha(A x^\dagger) \to x^\dagger$ as $\alpha \to 0^+$ for all $x^\dagger \in (\ker A)^\perp$ | `tikhonov_convergence_noiseless` | proved |
| Tikhonov's noisy convergence theorem under $\alpha(\delta) \to 0$, $\delta^2 / \alpha(\delta) \to 0$ (1963, §2) | `tikhonov_convergence_noisy` | proved |
| Optimal $O(\sqrt{\delta})$ rate under source condition ($\alpha = c\delta$) and balanced $c = 1/\|w\|$ | `tikhonov_optimal_rate`, `tikhonov_optimal_rate_balanced` | proved |
| Singular-value / ridge-regression filter $\sigma / (\sigma^2 + \alpha)$, limit $\to \sigma^{-1}$, and sharpness at $\sigma = \sqrt{\alpha}$ | `tikhonov_singular_mode`, `tikhonov_diagonal_filter`, `tikhonovFilter_tendsto_inv`, `tikhonovFilter_zero`, `tikhonovFilter_abs_le`, `tikhonovFilter_sqrt_eq` | proved |

## How the formal statements match the paper

- **Hilbert-space formulation vs. $W^{1,2}$ integral equations.** Tikhonov's 1963 note focuses on
  Fredholm integral equations of the first kind with $H^1$ stabilizer $\Omega[z] = \int (p z'^2 + q z^2)\,ds$,
  which embeds compactly into $C([a,b])$ so that uniform convergence follows from boundedness in
  the stabilizer norm. The modern Hilbert-space formulation formalized here uses $\Omega[x] = \|x\|_{H_1}^2$
  on arbitrary real Hilbert spaces $H_1, H_2$ (which subsumes any quadratic Hilbert stabilizer by
  choosing $H_1$ to carry the stabilizer inner product) and establishes **strong** $H_1$-norm
  convergence without assuming compactness of $A$ or injectivity of $A$ (selecting automatically the
  unique minimum-norm solution $x^\dagger \in (\ker A)^\perp$).
- **Proof methods.**
  - **Invertibility of $A^* A + \alpha I$ (`normalOpEquiv`)** is deduced directly from Mathlib's
    Lax–Milgram theorem (`IsCoercive.continuousLinearEquivOfBilin`) applied to the coercive
    bilinear form $B(u, v) = \langle (A^* A + \alpha I) u, v \rangle$.
  - **Exact variational optimality (`tikhonovFunctional_excess`, `tikhonov_unique_minimizer`)**
    avoids differential calculus altogether via the exact algebraic excess identity
    $M^\alpha[x, y] - M^\alpha[x_\alpha, y] = \|A(x - x_\alpha)\|^2 + \alpha \|x - x_\alpha\|^2$,
    which simultaneously proves global optimality, strict uniqueness, and strong convexity.
  - **Sharp stability (`tikhonov_stability_sharp`)** and **sharp source-condition bias
    (`tikhonov_source_condition_rate`)** both follow in a few lines by completing the square on
    the normal energy identity $\|A e\|^2 + \alpha \|e\|^2 = \langle \cdot, A e \rangle$, giving
    the exact unimprovable constants $1/(2\sqrt{\alpha})$ and $\sqrt{\alpha}/2$ (verified as
    sharp at the critical singular value $\sigma = \sqrt{\alpha}$ in `tikhonovFilter_sqrt_eq`).
  - **General noiseless convergence without source conditions (`tikhonov_convergence_noiseless`)**
    combines the Hilbert-space density $\overline{\operatorname{ran} A^*} = (\ker A)^\perp$
    (`topologicalClosure_range_adjoint`) with `tikhonov_source_condition_rate` on the dense
    subspace $\operatorname{ran} A^*$ and the uniform contraction
    $\|x_\alpha(A r) - r\| \le \|r\|$ (`tikhonovSol_error_le_norm`) on the approximation tail.
  - **Noisy convergence (`tikhonov_convergence_noisy`)** splits total error into
    data-perturbation error ($\le \frac{1}{2}\sqrt{\delta^2 / \alpha(\delta)}$) plus bias error
    ($\|x_{\alpha(\delta)}(A x^\dagger) - x^\dagger\|$), closing immediately via the squeeze
    theorem.

## To check

- Exact section and theorem numbering in the 1963 Russian original (*Dokl. Akad. Nauk SSSR*
  **151**, no. 3, pp. 501–504) and the *Soviet Math. Dokl.* **4** (1963), pp. 1035–1038
  translation.
