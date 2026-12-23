## Background

Sofya Vasilyevna Kovalevskaya (1850–1891) studied privately in Berlin under Karl Weierstrass from
1870 to 1874, since women were barred from enrolling at Prussian universities. In July 1874 she
submitted three memoirs to the University of Göttingen and was awarded the doctorate *summa cum
laude* in absentia—the first woman in modern Europe to earn a doctorate in mathematics. The
present paper, dated "Berlin, im Juli 1874" and published as the opening article of volume 80
(1875) of Crelle's *Journal für die reine und angewandte Mathematik*, is the published version of
her principal dissertation memoir (as noted in the footnote on p. 1).

Augustin-Louis Cauchy had earlier proved existence of analytic solutions for first-order systems
in 1842 via his *calcul des limites*, a fact Weierstrass and Kovalevskaya were unaware of at the
time of writing; Darboux gave an independent proof in 1875. Kovalevskaya's memoir is celebrated
not only for its clean, general proof for arbitrary normal systems of algebraic and analytic PDEs
(now the **Cauchy–Kovalevskaya theorem**), but also for discovering—in § III, pp. 21–24—that the
normality condition is sharp: even for the simplest non-normal equation, the one-dimensional heat
equation $\partial_x \varphi = \partial_y^2 \varphi$, analytic initial data on the characteristic
hyperplane $x = 0$ generally produce an everywhere-divergent formal power series.

## What the paper does

1. **Introduction (pp. 1–5).** Recalls Weierstrass's formulation of analytic existence and
   uniqueness for a single algebraic ODE $G(x, y, y', \ldots, y^{(n)}) = 0$ (Eqs. (1.)–(3.)) and
   for a system of ODEs in Jacobi's canonical form (Eqs. (5.)–(7.)), including the role of
   singular solutions where $G' = 0$. States the goal of the memoir: determining to what extent
   these theorems extend to partial differential equations.
2. **§ I (pp. 5–12): First-order quasilinear systems and the method of majorants.** Considers
   the homogeneous quasilinear system (1.) for $\varphi_1, \ldots, \varphi_n$ in $(x, x_1, \ldots,
   x_r)$ with analytic initial data vanishing at $0$.
   - **Theorem A** (p. 5–7): formal power series (4.) are uniquely determined by recursive
     differentiation, with every coefficient obtained from those of $G_{\alpha,\beta}^{(\gamma)}$
     and $\varphi_{\alpha,0}$ solely by addition and multiplication.
   - **Theorem B and the Majorant Lemma** (pp. 7–10): replacing $G_{\alpha,\beta}^{(\gamma)}$ and
     $\varphi_{\alpha,0}$ by power series with larger nonnegative coefficients yields a majorant
     system (5.). By the **geometric-series majorant lemma** (p. 8), if all
     $G_{\alpha,\beta}^{(\gamma)}$ converge at $\varphi_1 = \cdots = \varphi_n = g > 0$ and all
     $\varphi_{\alpha,0}$ converge at $x_1 = \cdots = x_r = \rho > 0$, one can dominate them by
     $$\overline{G}(\psi_1, \ldots, \psi_n) = \frac{G}{1 - \frac{\psi_1 + \cdots + \psi_n}{g}},
       \qquad
       \psi(x_1, \ldots, x_r)_0 = \frac{g'(x_1 + \cdots + x_r)}{1 - \frac{x_1 + \cdots + x_r}{\rho}}.$$
     By symmetry, the majorant system collapses to the single scalar PDE (6.) on p. 9,
     $$\frac{\partial \psi}{\partial x} = \frac{a}{1 - \psi}\frac{\partial \psi}{\partial y},
       \qquad \psi|_{x=0} = \frac{by}{1 - y},$$
     which Kovalevskaya integrates explicitly via $(1 - \psi) y + a x = \frac{1 - \psi}{b + \psi}\psi$
     to obtain the convergent algebraic branch
     $$\psi = \frac{1 - (1 - b) y - a x - \sqrt{(1 - (1 + b) y - a x)^2 - 4 a b x}}{2(1 - y)}.$$
   - **Addenda A–D** (pp. 10–12): remove the vanishing-at-$0$ assumption, add inhomogeneous terms
     $G_{0,0}^{(\gamma)}$ (Eq. ($1^a.$)), allow quotients of power series, and handle leading
     factors $G^{(\gamma)} \partial_x \varphi_\gamma$ (Eq. ($1^b.$)).
3. **§ II (pp. 12–18): Single $n$-th order PDE in normal form.** Assumes $\partial^n \varphi /
   \partial x^n$ actually appears in $G = 0$, constructs the unique formal series from $n$
   arbitrary initial power series $\overset{(0)}{\varphi}, \ldots, \overset{(n-1)}{\varphi}$ on
   $x = a$, and proves convergence by reducing all partial derivatives of order $\le n$ to a
   first-order system of type § I, Addendum D.
4. **§ III (pp. 18–24): Linear reduction to normal form and the heat-equation counterexample.**
   - *pp. 18–21*: shows that any single $n$-th order PDE can be put into normal form by a generic
     linear change of independent variables.
   - *pp. 21–24*: asks whether this change of variables is truly necessary when $\partial^m
     \varphi / \partial x^m$ appears for some $0 < m < n$ and all other derivatives have $x$-order
     $< m$. Although a unique formal power series still exists, it generally diverges everywhere!
     Kovalevskaya proves this with the **heat equation** $\partial_x \varphi = \partial_y^2
     \varphi$:
     - With $\varphi_0(y) = \frac{1}{1 - y}$, the formal series is
       $\sum_{\nu=0}^\infty \frac{(2\nu)!}{\nu!} \frac{x^\nu}{(1 - y)^{2\nu+1}}$, which diverges
       no matter how small $x \ne 0$ and $y$ are taken (p. 22).
     - Viewing the heat equation in normal form with respect to $y$, she expands the general
       analytic solution in powers of $y - b$ (p. 23) and evaluates at $x = a$, proving that the
       coefficients of $(y - b)^{2\nu}$ and $(y - b)^{2\nu+1}$ in $\varphi_0(y | b)$ must decay
       at least like $\frac{\nu!}{(2\nu)!} g \rho^{-\nu}$ and $\frac{\nu!}{(2\nu+1)!} g \rho^{-\nu}$
       (pp. 23–24). Consequently $\varphi_0$ must be an **entire function** (infinite radius of
       convergence).
     - Finally, she shows that even entireness is not sufficient: the entire function
       $\varphi_0(y | b) = \sum_{\nu=0}^\infty \frac{(y - b)^\nu}{(\nu!)^{1/3}}$ still violates
       these coefficient bounds and produces an everywhere-divergent heat series (p. 24).
5. **§ IV (pp. 24–32): General normal systems.** Extends the theorem to systems of $m$ algebraic
   PDEs of orders $n_1, \ldots, n_m$ in normal form using a primitive linear combination
   $\varphi_0 = \sum c_\lambda \partial_x^{n_\lambda} \varphi_\lambda$, and concludes (p. 32)
   that the results extend to transcendental equations with entire power-series coefficients.

## What the Lean file proves

Every listed result is proved; there is no `sorry` and no custom axiom.

| Paper | Lean | Status |
|---|---|---|
| § I, p. 8: homogeneous degree-$k$ expansion of $G / (1 - (\psi_1 + \cdots + \psi_n)/g)$ | `majorant_homogeneous_expansion` | proved |
| § I, p. 8: convergence of geometric majorant on $\sum \|\psi_i\| < g$ | `majorant_hasSum` | proved |
| § I, p. 8: **Kovalevskaya's Majorant Lemma** (strict coefficient domination and absolute convergence bound) | `cauchy_kovalevskaya_majorant` | proved |
| § I, p. 8: second geometric majorant $g'(x_1 + \cdots + x_r)/(1 - (x_1 + \cdots + x_r)/\rho)$ | `cauchy_kovalevskaya_initial_majorant` | proved |
| § I, p. 7: majorization preserved under addition, Cauchy product, and partial differentiation | `majorizes_add`, `majorizes_mul`, `majorizes_partialDeriv` | proved |
| § I, p. 9: initial condition $\psi(0, y) = by/(1 - y)$ of the explicit majorant branch | `majorantSol_initial` | proved |
| § I, p. 9: implicit equation $(b + \psi)((1 - \psi) y + a x) = (1 - \psi)\psi$ | `majorantSol_implicit` | proved |
| § I, p. 9, Eq. (6.): explicit branch solves $\partial_x \psi = \frac{a}{1 - \psi}\partial_y \psi$ | `majorantSol_pde` | proved |
| § I, pp. 5–7, Theorem A: existence and uniqueness of the recursive formal solution `ckSol F G` | `ckSol_isFormalSolution`, `ckSol_unique` | proved |
| § I, pp. 7–8, Theorem B: bivariate majorization ($+, \cdot, (\cdot)^q, \partial_y$, composition) & comparison | `bivMajorizes_{add,mul,pow,derivY,comp}`, `ckSol_majorized`, `ckSolReal_le_of_supersolution` | proved |
| § I, pp. 8–10: explicit algebraic Catalan majorant $V(x, y) = \frac{1 - \sqrt{1 - 2 A(y + c x)}}{A}$ | `majorantV_{pde_exact,supersolution_scalar,summable,eq_algebraic}` | proved |
| § I, pp. 7–10: bivariate analytic composition & termwise complex differentiation | `fpsComp_bivEval`, `bivEval_hasDerivAt_x`, `bivEval_hasDerivAt_y` | proved |
| § I, pp. 5–10, **Theorems A & B (Cauchy–Kovalevskaya theorem)**: absolute convergence & analytic PDE solution | `cauchy_kovalevskaya_converges`, `cauchy_kovalevskaya_analytic_solution` | proved |
| § I, pp. 7–11, Addenda A–B: arbitrary analytic initial datum $u(0, y) = \varphi(y)$ via shift $u = v + \varphi$ | `ckSol_with_initial_unique`, `cauchy_kovalevskaya_with_initial_data` | proved |
| § I, Eqs. (1.), ($1^a.$), **Theorems A & B for $r$-component systems**: recursive solution, symmetry reduction, and analytic PDE existence | `ckSysSol_{isFormalSolution,unique,majorized}`, `cauchy_kovalevskaya_system_analytic_solution` | proved |
| § III, p. 22: uniqueness and closed form $a_{m,k} = \frac{(k+2m)!}{k!\,m!} a_{0,k+2m}$ for formal heat solutions | `formal_heat_solution_unique` | proved |
| § III, p. 22: formal heat coefficients for $\varphi_0(y) = \frac{1}{1-y}$ ($a_{m,0} = \frac{(2m)!}{m!}$) | `formal_heat_solution_geometric` | proved |
| § III, p. 22: $\frac{d^n}{dy^n}\frac{1}{1-y} = \frac{n!}{(1-y)^{n+1}}$ | `iteratedDeriv_inv_one_sub` | proved |
| § III, p. 22: heat-series term $\frac{(2\nu)!}{\nu!}\frac{x^\nu}{(1-y)^{2\nu+1}}$ | `heat_series_geometric_term` | proved |
| § III, p. 22: **Heat-equation counterexample** — $\sum \frac{(2\nu)!}{\nu!}\frac{x^\nu}{(1-y)^{2\nu+1}}$ diverges for all $x \ne 0$, $y \ne 1$ | `heat_series_geometric_not_summable` | proved |
| § III, pp. 23–24: necessary coefficient bounds on $\varphi_0(y)$ from Cauchy data on $y = 0$ | `heat_necessary_coeff_bound` | proved |
| § III, p. 24: any initial datum $\varphi_0(y)$ admitting a convergent heat solution must be entire | `heat_initial_data_entire` | proved |
| § III, p. 24: second counterexample $\varphi_0(y) = \sum y^k/(k!)^{1/3}$ is entire | `entire_counterexample_summable` | proved |
| § III, p. 24: second counterexample violates Kovalevskaya's necessary bound | `entire_counterexample_violates_bound` | proved |
| § III, p. 24: formal heat series for $\sum y^k/(k!)^{1/3}$ diverges at $y = 0$ for every $x \ne 0$ | `entire_counterexample_heat_not_summable` | proved |

### How the formal statements match the paper

- **Variable names.** In § III (pp. 22–24), Kovalevskaya writes the heat equation as
  $\frac{\partial \varphi}{\partial x} = \frac{\partial^2 \varphi}{\partial y^2}$ (not
  $\partial_t \varphi = \partial_x^2 \varphi$), with $x$ as the first-order variable and $y$ as
  the second-order variable. The Lean file keeps her exact variable names `x` and `y`.
- **Formal power series.** Multivariate power series in $n$ variables are represented by their
  coefficient maps `c : (Fin n → ℕ) → ℂ`, and bivariate power series $\sum_{m,k} a_{m,k} x^m y^k$
  by `a : ℕ → ℕ → ℂ`. The heat equation $\partial_x \varphi = \partial_y^2 \varphi$ becomes the
  exact coefficient recurrence `(m + 1) * a (m + 1) k = (k + 2) * (k + 1) * a m (k + 2)`
  (`IsFormalHeatSolution`).
- **Geometric majorant lemma (§ I, p. 8).** Convergence of $\sum_\alpha c_\alpha \varphi_1^{\alpha_1}
  \cdots \varphi_n^{\alpha_n}$ at $\varphi_1 = \cdots = \varphi_n = g > 0$ is formalized as
  `Summable (fun α ↦ c α * (g : ℂ) ^ (∑ i, α i))`. From this we construct $G > 0$ such that
  every coefficient `majorantCoeff n G g α = G * Nat.multinomial Finset.univ α / g ^ (∑ i, α i)`
  of $G / (1 - (\psi_1 + \cdots + \psi_n)/g)$ is strictly positive and strictly exceeds `‖c α‖`,
  and prove both the homogeneous multinomial identity (`Finset.sum_pow_eq_sum_piAntidiag`) and
  absolute summability on the $\ell^1$ ball $\sum_i \|\psi_i\| < g$.
- **Explicit majorant solution (§ I, p. 9, Eq. (6.)).** The real branch `majorantSol` is
  evaluated on the open region where $y \ne 1$, the discriminant $(1 - (1 + b) y - a x)^2 - 4 a b x
  > 0$, and $1 - \psi \ne 0$. Note that Kovalevskaya's algebraic simplification of the quadratic
  discriminant from $(1 - (1 - b) y - a x)^2 - 4 b (1 - y)(y + a x)$ to
  $(1 - (1 + b) y - a x)^2 - 4 a b x$ is completely exact and verified by `majorantSol_implicit`
  and `majorantSol_pde`.
- **Full § I Cauchy–Kovalevskaya convergence proof (Theorems A & B, Addenda A–B).**
  - For a first-order quasilinear PDE $\partial_x u = F(y, u) \partial_y u + G(y, u)$ with
    $u(0, y) = 0$, the unique recursive formal solution `ckSol F G` is constructed by structural
    recursion on the $x$-degree $m$ (`ckSol_isFormalSolution`, `ckSol_unique`), and likewise
    `ckSysSol F G` for an $r$-component normal system $\partial_x u_i = \sum_j F_{i, j}(y, u)
    \partial_y u_j + G_i(y, u)$ with $u_i(0, y) = 0$ (`ckSysSol_isFormalSolution`,
    `ckSysSol_unique`).
  - To transfer convergence from the geometric majorant $M / (1 - (y + \sum_l u_l)/\rho)$ (from
    Part 1's `cauchy_kovalevskaya_majorant`) to `ckSol F G` and `ckSysSol F G`, we form the
    explicit algebraic majorant $V(x, y) = W(y + c x) = \frac{1 - \sqrt{1 - 2 A(y + c x)}}{A}$
    with $c = (r + 1) M$ and $A = (r + 1)^2 / \rho$ (`majorantV`), whose Taylor coefficients are
    explicit nonnegative Catalan numbers $V_{m, k} = (A/2)^{m+k-1} C_{m+k-1} \binom{m+k}{m} c^m$.
    Since $V \succeq y$ and $(1 - A W) W' = 1$, $V$ satisfies the exact formal PDE
    $\partial_x V = \frac{M}{1 - (r + 1) V / \rho}(r \partial_y V + 1)$ (`majorantV_pde_exact`),
    majorizing both the scalar majorant solution (`ckSol_majorized`,
    `majorantV_supersolution_scalar`) and every component of the $r$-component system by
    Kovalevskaya's symmetry collapse (`ckSysSol_majorized`).
  - Using fiberwise summation (`fpsComp_bivEval`, `fpsCompMulti_bivEval`) and termwise complex
    differentiation (`bivEval_hasDerivAt_x`, `bivEval_hasDerivAt_y`), the convergent power series
    sums are proved to be genuine complex-differentiable analytic solutions of the PDE
    (`cauchy_kovalevskaya_analytic_solution`, `cauchy_kovalevskaya_system_analytic_solution`), and
    shifting $u = v + \varphi$ handles arbitrary analytic initial data $\varphi(y)$ with
    $\varphi(0) = 0$ (`cauchy_kovalevskaya_with_initial_data`).
- **Heat-equation counterexamples (§ III, pp. 22–24).** We verify the exact derivative formula
  $\frac{d^n}{dy^n}(1-y)^{-1} = \frac{n!}{(1-y)^{n+1}}$ using Mathlib's `iteratedDeriv`, and
  prove divergence (`¬ Summable`) for every $x \ne 0$ and $y \ne 1$ by showing the term moduli
  diverge to $+\infty$. For the second counterexample $\sum y^k / (k!)^{1/3}$ on p. 24, we prove
  all three claims: entireness (`entire_counterexample_summable`), violation of the necessary
  coefficient bound (`entire_counterexample_violates_bound`), and direct divergence of the
  resulting formal heat series at $y = 0$ for every $x \ne 0$
  (`entire_counterexample_heat_not_summable`).

## Remarks on the text and terminology

- **"Ganze rationale Function"** means a polynomial; **"ganze Function"** means an entire
  function (an everywhere-convergent power series, also called *"beständig convergirende
  Potenzreihe"*).
- **"Ganze und positive Potenzen"** (p. 5) follows 19th-century German usage and means
  *nonnegative* integer powers (including the constant term, as confirmed by $\nu_1 = 0 \ldots
  \infty$ in Eq. (2.) on p. 6).
- **"Unbedingt convergent"** (pp. 5, 7, 9) means *unconditionally* (i.e., absolutely) convergent.
- **Function elements $\varphi(x, x_1, \ldots x_r | a, a_1, \ldots a_r)$.** Kovalevskaya uses
  Weierstrass's vertical-bar notation for a convergent power series centered at $(a, a_1, \ldots,
  a_r)$ (a *Functionenelement*).
- **Equation numbering** restarts at `(1.)` in each section (Introduction, § I, § II, § IV).

## Errata in the original

The following typographical slips were observed in the scanned pages (pp. 1–12 and pp. 21–24)
and are flagged in square-bracketed translator's notes in `translation.md`:

- **p. 3**: The equation numbering in the Introduction jumps from `(3.)` (p. 2) directly to `(5.)`
  (p. 3); there is no equation `(4.)`.
- **p. 4**: Two displayed occurrences of $\frac{\partial G(x, y_0, y_1, \ldots y_n)}{\partial y_0}$
  omit `= 0`. In the parenthetical remark between them, Kovalevskaya writes *partiellen
  Differentialgleichungen* ("partial differential equations") where the ODE system (5.)–(6.) is
  meant.
- **p. 6, Eq. (3.)**: The left-hand side prints $\varphi(x_1, \ldots x_r)_{a,\nu}$ with italic $a$
  instead of $\alpha$.
- **p. 7, Eq. (5.)**: The first coefficient on the right-hand side of the first equation prints
  $\overline{G}_{1,\beta}^{(n)}$ instead of $\overline{G}_{1,\beta}^{(1)}$. In the text below
  (5.), "aus den Coefficienten der Reihen $G_{\alpha,\beta}^{(\gamma)}$ und $\psi_{\alpha,0}$"
  prints $\psi_{\alpha,0}$ where $\varphi_{\alpha,0}$ is meant.
- **p. 8**: Line 4 prints $\varphi_1 = \varphi_2 = \cdots = \varphi = g$ (missing subscript $n$
  on the last $\varphi$). Lines 15–16 print $x_1, \ldots x_\rho$ instead of $x_1, \ldots x_r$, and
  $\psi(x_1, \ldots x)_0$ missing the subscript $r$.
- **p. 11**: Damaged type prints *paeller* for *partieller* in "ein System paeller
  Differentialgleichungen".
- **p. 22**: The derivative formula prints $\frac{d^n \varphi}{dy^n} = \frac{n!}{(1 - y)^{n+1}}$
  without the subscript $0$ on $\varphi$. In the displayed heat series below it, $2\nu!$ is
  printed without parentheses for $(2\nu)!$ (parentheses are written explicitly on pp. 23–24).
- **p. 24**: The second coefficient bound prints $\frac{\nu!}{(2\nu)!} g \rho^{-\nu}$ for
  $(y - b)^{2\nu+1}$ instead of the sharper $\frac{\nu!}{(2\nu+1)!} g \rho^{-\nu}$ derived on
  p. 23 (since $(2\nu)! \le (2\nu+1)!$, the printed inequality remains true).

## To check

- **Author signature and title.** Checked directly on the GDZ scan (`p01.jpg`): title *Zur
  Theorie der partiellen Differentialgleichungen*, author line *(Von Frau Sophie von
  Kowalevsky.)*, running head *S. v. Kowalevsky, zur Theorie der partiellen
  Differentialgleichungen*, dated *Berlin, im Juli 1874* (`p32.jpg`).
- **Existing English translations.** No full published English translation was verified; a
  thorough literature search for historical translations or excerpts (e.g., in sourcebooks on
  analysis/PDE) has not yet been performed.
- **Footnote references** (Weierstrass, *Crelle's Journal* Bd. 51, S. 43; Briot and Bouquet,
  *Journal de l'École polytechnique* cah. 36; Jacobi, *Borchardt's Journal* Bd. 64, S. 237 and
  *Vorlesungen über Dynamik*, Anhang, S. 55) are transcribed from the scan and have not been
  independently looked up.
- **Second-reader review** of the German-to-English translation in `translation.md` is still
  needed.
