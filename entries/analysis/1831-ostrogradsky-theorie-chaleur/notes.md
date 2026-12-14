## Background

Mikhail Vasilyevich Ostrogradsky (1801–1862) trained in Paris in the 1820s alongside Cauchy,
Fourier, Laplace, and Poisson before returning to St. Petersburg in 1828, where he was elected to
the Imperial Academy of Sciences and founded the Russian school of mathematical physics and
analytical mechanics.

Read to the Academy on 5 November 1828 and published in 1831 in the first volume of the sixth
series of the *Mémoires*, *Note sur la théorie de la chaleur* is one of the landmark papers of
nineteenth-century analysis. It contains the first published proof of the general three-dimensional
**divergence theorem** (often called the Gauss–Ostrogradsky theorem; Gauss had earlier used special
cases in 1813, and George Green independently published his *Essay* with Green's identities in
1828, though it circulated narrowly until 1850). Ostrogradsky had already discovered the result in
Paris in 1826 in a memoir on heat conduction in liquids presented to the Paris Academy (never
published in full at the time).

## What the paper does

Ostrogradsky sets out to solve a central problem of mathematical physics (p. 129): once separation
of variables produces an infinite family of particular solutions satisfying an interior PDE and a
boundary condition, how does one determine the arbitrary constant factor in each mode so that
their sum matches a prescribed initial state?

1. **The 3D Divergence Theorem (pp. 130–131, Eq. (1)).** Given functions $p, q, r$ finite inside a
   bounded solid ("sphéroïde"), Ostrogradsky slices the solid with infinitesimal quadrangular prisms
   parallel to the $z$-axis. Each prism enters and exits the boundary an even number of times
   $z_1 < z_2 < \dots < z_{2n}$, so $\int \frac{\partial r}{\partial z}\,dz$ reduces to the
   alternating sum $(R_2 + R_4 + \cdots + R_{2n}) - (R_1 + R_3 + \cdots + R_{2n-1})$, which equals
   the surface integral $\iint R \cos\nu\,ds$ since $dy\,dx = \pm \cos\nu\,ds$ with the outward
   normal angle $\nu$. Combining this with the $x$- and $y$-analogues yields Eq. (1):
   $$\int \left(\frac{dp}{dx} + \frac{dq}{dy} + \frac{dr}{dz}\right) \omega = \int (P \cos\lambda + Q \cos\mu + R \cos\nu)\,s.$$
2. **Symbolic Integration by Parts and Formal Adjoints (pp. 131–133, Eqs. (2)–(10)).** Ostrogradsky
   introduces commuting differential symbols $\alpha, \beta, \gamma$ acting on $u$ and
   $\alpha', \beta', \gamma'$ acting on $u'$. Because $(\alpha + \alpha')(u u') = \partial_x(u u')$,
   any polynomial $f(\alpha, \beta, \gamma, \alpha', \beta', \gamma')$ vanishing on
   $\alpha + \alpha' = \beta + \beta' = \gamma + \gamma' = 0$ factors as
   $(\alpha + \alpha') f_1 + (\beta + \beta') f_2 + (\gamma + \gamma') f_3$ (Eq. (3)), turning its
   volume integral against $uu'$ into a surface integral by Eq. (1). Applying this to a linear
   constant-coefficient operator $f(\alpha, \beta, \gamma)$ and its formal adjoint
   $f(-\alpha', -\beta', -\gamma')$ (Eqs. (5)–(8)) yields the general Green–Lagrange identity
   $$(\vartheta - \vartheta') \int u u'\,\omega = \int (\cos\lambda\, f_1 + \cos\mu\, f_2 + \cos\nu\, f_3) u u'\,s,$$
   and hence biorthogonality $\int u u'\,\omega = 0$ whenever $\vartheta \neq \vartheta'$ and the
   adjoint boundary condition (Eq. (9)) makes the surface concomitant vanish.
3. **3D Heat Equation with Robin Boundary Conditions (pp. 134–136, Eqs. (11)–(21)).** Ostrogradsky
   specializes to a cooling solid obeying $\partial_t v = \Delta v$ (Eq. (11)), Newton's radiation
   law $\frac{\partial v}{\partial n} + h v = 0$ on the surface (Eq. (12)), and $v|_{t=0} = f$
   (Eq. (13)). Separating $v = e^{-\vartheta^2 t} u$ gives the Helmholtz equation
   $(\Delta + \vartheta^2)u = 0$ (Eq. (15)) with Robin BC (Eq. (16)). Because $\Delta$ is formally
   self-adjoint ($f_1 = \alpha - \alpha'$, $f_2 = \beta - \beta'$, $f_3 = \gamma - \gamma'$), the
   adjoint problem (Eqs. (17)–(18)) is identical to the original one, giving $u' \propto u$,
   orthogonality of distinct modes, the coefficient identity (Eq. (19)), the heat-solution expansion
   (Eq. (20)), and the general eigenfunction expansion (Eq. (21)):
   $$f(x, y, z) = \Sigma\,\frac{u \int f(x, y, z) u'\,\omega}{\int u u'\,\omega}.$$
4. **1D Fourier Series and Dirichlet Kernel (pp. 137–138, Eq. (22)).** Noting that proving
   convergence of (21) in general is "very difficult", Ostrogradsky illustrates it on the 1D Fourier
   cosine series (Eq. (22)) by summing $\sum_{i=1}^n \cos i(x - a)$ into a Dirichlet kernel and
   arguing heuristically that rapid oscillation localizes the integral to $a \approx x$.
5. **Reality of $\vartheta^2$ and Spherical Means (p. 138, Eqs. (23)–(26) and final (22)[=(27)]).**
   Remarking that $\vartheta^2$ must be real and positive, Ostrogradsky writes the 3D free-space
   Fourier integral solution of the heat equation, reduces it via spherical coordinates to Eq. (23)
   and the spherical-mean function $\Delta(x, y, z, \varrho) = \varrho \iint_{S^2} \varphi(x + \varrho\omega)\,d\sigma$
   (Eq. (24)), and notes that $\Delta$ satisfies the 3D wave equation
   $\partial^2_\varrho \Delta = \Delta_{x,y,z} \Delta$ ("which presents itself in the theory of
   sound").

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| pp. 130–131 — Coordinatewise prism-slicing identities | `integral_partialX_eq_fluxX`, `integral_partialY_eq_fluxY`, `integral_partialZ_eq_fluxZ` | proved |
| Eq. (1), p. 131 — Ostrogradsky's divergence theorem (3D box) | `ostrogradsky_divergence_box` | proved |
| Eq. (1), p. 131 — general `n`-dimensional divergence theorem (box) | `ostrogradsky_divergence_rn` | proved |
| Eq. (3), p. 132 — symbolic operator ideal factorization | `ostrogradsky_symbol_factorization` | proved |
| Eq. (8), p. 133 — formal adjoint symbol factorization | `ostrogradsky_adjoint_factorization` | proved |
| pp. 132–135 — Green's first identity (3D box, general & energy form) | `green_first_identity`, `green_first_identity_self` | proved |
| pp. 133, 135 — Green's second identity (3D box) | `green_second_identity` | proved |
| Eqs. (10), (15)–(18) — orthogonality of distinct Robin eigenfunctions | `robin_eigenfunction_orthogonal` | proved |
| p. 138 — reality of Robin eigenvalues ($\vartheta^2 \in \mathbb{R}$) | `robin_eigenvalue_real` | proved |
| p. 138 — Rayleigh–Robin energy identity & $\vartheta^2 \ge 0$, $\vartheta^2 > 0$ | `robin_eigenvalue_energy_eq`, `robin_eigenvalue_nonneg`, `robin_eigenvalue_pos` | proved |
| Eqs. (11)–(14) — separated mode solves 3D heat equation + Robin BC | `separated_mode_solves_heat` | proved |
| Eqs. (19)–(21) — Fourier–Ostrogradsky coefficient formula | `fourier_ostrogradsky_coeff` | proved |
| Eq. (20) — finite eigenfunction superposition & monotone $L^2$ energy decay | `superposition_solves_heat`, `superposition_energy_antitone` | proved |
| Eqs. (11)–(13) — energy dissipation & uniqueness of smooth 3D Robin heat IBVP | `heat_energy_deriv_eq`, `heat_robin_unique` | proved |
| 1D Green's second identity, Robin orthogonality & nonnegativity on $[0, L]$ | `green_second_1d`, `robin_1d_orthogonal`, `robin_1d_eigenvalue_nonneg` | proved |
| 1D concrete Dirichlet sine eigenfunctions $\sin(k\pi x/L)$ on $[0, L]$ | `dirichlet_mode_1d_eigenfunction` | proved |
| pp. 137–138 — Dirichlet kernel identity (with $n + \frac{1}{2}$) & unit integral | `dirichlet_kernel_identity`, `dirichlet_kernel_integral_eq_one` | proved |
| Eq. (22), p. 138 — pointwise convergence of the real Fourier cosine series | `ostrogradsky_fourier_series_eq22` | proved |

How the formal statements match the paper:

- **3D domain and proof strategy.** Ostrogradsky works on a general bounded 3D solid ("sphéroïde").
  In Lean we work on an arbitrary axis-aligned closed box `B = [a₁, b₁] × [a₂, b₂] × [a₃, b₃]`
  (`Box3`). On a box, every prism parallel to a coordinate axis intersects the boundary in two
  opposite faces, so `integral_partialX_eq_fluxX`, `integral_partialY_eq_fluxY`, and
  `integral_partialZ_eq_fluxZ` reproduce Ostrogradsky's prism-slicing proof directly via Fubini's
  theorem (`MeasureTheory.integral_integral_swap`) and the Fundamental Theorem of Calculus
  (`intervalIntegral.integral_eq_sub_of_hasDerivAt`). We also include `ostrogradsky_divergence_rn`
  for arbitrary dimension $n + 1$, which wraps Mathlib's
  `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'` (by Yury Kudryashov).
- **Regularity hypotheses.** Where Ostrogradsky assumes $p, q, r$ remain finite and manipulates
  partial derivatives freely, we introduce explicit predicates `IsC1OnBox` and `IsC2OnBox` requiring
  joint continuity of the function and its relevant partial derivatives on the closed box `B.toSet`
  together with coordinatewise differentiability. For `superposition_solves_heat`, the PDE
  $\partial_t v = a \Delta v$ is stated on `B.memInterior` (so that two-sided `deriv` sees only
  points inside `B`), while the Robin boundary condition holds on all six closed faces of `B`.
- **Symbolic calculus (Eqs. (3) and (8)).** Ostrogradsky's commuting differential characteristics
  $\alpha, \beta, \gamma, \alpha', \beta', \gamma'$ are formalized directly in the polynomial ring
  `MvPolynomial (Fin 6) ℝ`. Both `ostrogradsky_symbol_factorization` (Eq. (3)) and
  `ostrogradsky_adjoint_factorization` (Eq. (8)) are proved in full generality by working modulo
  the ideal $\langle \alpha + \alpha', \beta + \beta', \gamma + \gamma' \rangle$.
- **Eigenvalues and reality/positivity.** Rather than assuming eigenvalues have the form
  $\vartheta^2 \ge 0$, we write the Helmholtz equation as $\Delta u + \lambda u = 0$. Green's second
  identity applied to the real and imaginary parts of a complex eigenfunction proves $\sigma = 0$
  (`robin_eigenvalue_real`) for any real $h$, giving a rigorous bounded-domain counterpart to
  Ostrogradsky's remark on p. 138 (where he only exhibits real positive $\alpha^2 + \beta^2 + \gamma^2$
  and $r^2$ in the $\mathbb{R}^3$ Fourier integral). Green's first identity then yields the
  Rayleigh–Robin energy identity `robin_eigenvalue_energy_eq`, nonnegativity (`h ≥ 0`), and strict
  positivity (`h > 0` on a nondegenerate box, using the vanishing lemma
  `eq_zero_of_boxIntegral_eq_zero` and constancy along coordinate lines).
- **Heat equation and uniqueness.** We allow a general diffusivity constant $a$ (setting $a = 1$
  recovers Eq. (11)). For smooth solutions of the 3D Robin heat IBVP, `heat_energy_deriv_eq` and
  `heat_robin_unique` prove the $L^2$ energy dissipation identity and uniqueness under an explicit
  Leibniz differentiation-under-the-integral hypothesis.
- **Dirichlet kernel and Eq. (22).** In `dirichlet_kernel_identity` and `dirichlet_kernel_eq_div`
  we prove the mathematically correct formula with $n + \frac{1}{2}$ (correcting Ostrogradsky's
  printed $n - \frac{1}{2}$), and in `dirichlet_kernel_integral_eq_one` we prove the unit integral
  normalization used on p. 138. For Eq. (22) itself (`ostrogradsky_fourier_series_eq22`), we prove
  rigorous pointwise convergence for continuous $2\pi$-periodic functions with summable Fourier
  coefficients by reducing to Mathlib's `has_pointwise_sum_fourier_series_of_summable` (by David
  Loeffler and Heather Macbeth).

## Remarks on the text

- **Terminology.** Ostrogradsky uses *équation aux différences partielles* (standard early
  nineteenth-century French for partial differential equation), *fonctions rationnelles et entières*
  (polynomials), *superficie* (boundary surface), and *sphéroïde* (any bounded 3D solid, not
  necessarily an ellipsoid of revolution).
- **Scope of the p. 138 reality argument.** On p. 138 Ostrogradsky remarks that $\vartheta^2$ in
  Eq. (20) must be real and positive, and immediately displays the free-space $\mathbb{R}^3$ Fourier
  integral solution of the heat equation where $\alpha^2 + \beta^2 + \gamma^2 = r^2 \ge 0$. That
  illustrates positivity for the continuous spectrum on $\mathbb{R}^3$ rather than proving it for
  the discrete Robin eigenvalues of a bounded solid; a direct proof for bounded domains comes from
  Green's first and second identities (as formalized in `robin_eigenvalue_real`,
  `robin_eigenvalue_nonneg`, and `robin_eigenvalue_pos`).
- **Spherical means and the wave equation.** The closing formulas (24)–(26) and (22)[=(27)] on
  p. 138 anticipate the Darboux–Poisson spherical-mean identity (Poisson had earlier obtained
  related formulas for the 3D wave equation in 1819).

## Errata in the original

The 1831 St. Petersburg print contains an unusually large number of typographical slips, all
preserved in the translation and flagged in square brackets:

1. **p. 130:** *"dans toutes l'étendue"* for *toute*; *"$z$ étant la plus petite"* for $z_1$; missing
   ellipsis between $z = z_2$ and $z = z_{2n}$; missing `$+$` before $R_{2n-1}$ in the alternating
   sum; plural *demi-axes* (also on p. 131).
2. **p. 131:** *"par $\mu$ et $\lambda$"* reverses the order of the direction angles relative to
   *"des $x$ et des $y$ positifs"* (the formulas right below assign $\lambda$ to $x$ and $\mu$ to
   $y$); in the displayed product of partial derivatives, the second numerator prints $u$ instead of
   $u'$.
3. **p. 132, Eq. (4):** the factor $u u'$ is omitted before $s$ on the right-hand side.
4. **p. 133, Eq. (7):** prints $\vartheta$ instead of $\vartheta'$.
5. **p. 133:** *"Comme la quantité $u$"* prints $u$ instead of $u'$ (with grammatical slips
   *supposée* for *supposer* and *vérifié* for *vérifie*); Eq. (9) omits `$= 0$`; the displayed
   quotient at the bottom omits the surface integral sign $\int \cdots s$ in the numerator.
6. **p. 134, Eqs. (15)–(16):** Eq. (15) prints $(\alpha^2 + \beta^2 + \vartheta^2 + \vartheta^2)u = 0$
   with $\vartheta^2$ instead of $\gamma^2$; Eq. (16) omits `$= 0$`.
7. **p. 135:** prints $0 = \left(\frac{d^2 u}{dx^2} + \frac{d^2 u}{dy^2} + \frac{d^2 u}{dz^2} + \vartheta^2\right)u$
   (writing $u$ both inside the derivatives and outside the parentheses); prints $\frac{du}{dy}\cos\omega$
   instead of $\cos\mu$; prints $0 = (\alpha'^2 + \beta'^2 + \gamma'^2 + \vartheta'^2)u$ instead of
   $u'$; prints $(\cos\lambda\cdot\alpha' + \cos\mu\cdot\beta + \cos\nu\cdot\gamma' + h)u'$ with
   $\beta$ instead of $\beta'$ and without `$= 0$`; Eq. (17) ends with $+\,\vartheta'^2 u$ instead
   of $+\,\vartheta'^2 u'$.
8. **p. 136:** Eq. (18) begins with $\frac{du}{dx}$ instead of $\frac{du'}{dx}$; the next line
   writes *"les valeurs de $\vartheta$"* instead of $\vartheta'$.
9. **p. 137:** the displayed partial sum prints $\cos i(a - a)$ instead of $\cos i(x - a)$; *"à mesur"*
   misses the final *e*; **mathematical/sign slip in the Dirichlet kernel**: Ostrogradsky writes
   $\sum_{i=1}^n \cos i(x - a) = \frac{\sin\left(n - \frac{1}{2}\right)(x - a)}{2\sin\frac{x - a}{2}} - \frac{1}{2}$
   and $\varepsilon = \frac{2}{2n - 1}$, whereas the exact identity for the sum up to $n$ has
   $n + \frac{1}{2}$ and $\varepsilon = \frac{2}{2n + 1}$ (the printed $n - \frac{1}{2}$ would
   correspond to summing only up to $n - 1$).
10. **p. 138:** the change to spherical coordinates switches the function name from $f$ to $\varphi$
    without notice; **Eq. (26)** prints $u\,v\,dv$ instead of $u\,r\,dr$ (italic $r$ misread by the
    typesetter as $v$); the final equation (the 3D wave equation for $\Delta$) is numbered **(22)**
    instead of **(27)**.

## To check

- **Second-reader review of the translation.** The translation in `translation.md` was drafted by AI
  from the 1831 scan and has not yet been checked by a second reader.
- **Page 130 bottom display.** In the scan, the letter $r$ in $\int \frac{dr}{dz}\omega = \int R \cos\nu \cdot s$
  is lightly inked and visually resembles $v$, though context and the right-hand $R$ confirm $r$; a
  second reader may wish to verify the impression on another copy of Tome I.
- **Published English translations.** No complete published English translation of Ostrogradsky
  (1831) was located (excerpts appear in historical surveys such as Katz 1979 and Yushkevich's
  commentaries on Ostrogradsky's *Polnoe sobranie trudov*); this was not searched exhaustively.
- **Further formalization.** The closing spherical-mean identity (Eqs. (24)–(27): that
  $\Delta(x, y, z, \varrho) = \varrho \iint_{S^2} \varphi(x + \varrho\omega)\,d\sigma$ satisfies the
  3D wave equation $\partial^2_\varrho \Delta = \Delta_{x,y,z} \Delta$) and the divergence theorem on
  curved $C^1$ domains are natural future extensions.
