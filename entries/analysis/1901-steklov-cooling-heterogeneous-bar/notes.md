## Background

Vladimir Andreevich Steklov (1864–1926) was a student of A. M. Lyapunov in Kharkov and later
the founding director of the Physics and Mathematics Institute of the Academy of Sciences in
Leningrad (whose mathematical successor is the Steklov Mathematical Institute). Beginning with his
1896 Kharkov paper and 1898 *Comptes rendus* note, Steklov developed his "method of fundamental
functions" and the concept of *closure* (*fermeture*, the Parseval identity) for orthonormal
eigenfunction systems of mathematical physics.

This 1901 Toulouse memoir gives the first complete, rigorous proof of the general Sturm–Liouville
eigenfunction expansion theorem for a heterogeneous bar with Robin boundary conditions, resolving
a problem that had remained open in full generality since Sturm and Liouville's 1836 papers. Along
the way, §§10–12 establish the sharp one-dimensional Poincaré–Wirtinger inequality with optimal
constant $\pi^2 / (b - a)^2$ for mean-zero functions — one of the foundational inequalities of
modern PDE theory, proved here by an elementary six-line reduction to the Dirichlet case and
Picard's identity.

## What the paper does

1. **Physical PDE and Liouville–Steklov reduction (§§1–2, Eqs. (1)–(7)).**
   The temperature $U(\xi, t)$ of a heterogeneous bar on $[0, X]$ satisfies
   $$g \frac{\partial U}{\partial t} = \frac{\partial}{\partial \xi}\left(n \frac{\partial U}{\partial \xi}\right) - l U$$
   with Robin boundary conditions $n U_\xi - h U = 0$ at $\xi = 0$ and $n U_\xi + H U = 0$ at
   $\xi = X$, and initial condition $U(\xi, 0) = f(\xi)$. Separating variables via
   $U = A e^{-kt} V(\xi)$ yields the Sturm–Liouville problem $(n V')' + (g k - l) V = 0$ with
   Robin conditions (4)–(5). The change of variable $dx = d\xi / n$ with $p = n g$, $q = n l$
   reduces this to the canonical equation $V'' + (k p - q) V = 0$ on $[a, b]$ with $V'(a) - h V(a) = 0$
   and $V'(b) + H V(b) = 0$ (6)–(7).
2. **Resolvent expansion and Schwarz constants (§§3–9, Eqs. (8)–(29)).**
   Solving the inhomogeneous equation $V'' + (k p - q) V + f = 0$ both as a power series
   $V = \sum_{n=0}^\infty k^n v_n$ (§§3–6) and as a meromorphic quotient $V = W / \varpi(k)$ (§§7–8),
   Steklov introduces the Schwarz integrals $W_{m,n} = \int_a^b p v_m v_n\,dx$, proves shift
   invariance $W_{m,n} = W_{m+s, n-s}$ (16), positivity (18'), and monotonicity of the quotients
   $\sqrt{W_{2s}} / \sqrt{W_{2s-2}}$ (20), identifying the radius of convergence
   $\rho = \lim_{n\to\infty} \sqrt{W_{2n-2}} / \sqrt{W_{2n}}$. Using variation of parameters for
   the eigenfunctions $V_n$, he derives the integral identity (28) and the bound $|V_n| < N k_n$ (29).
3. **Sharp Poincaré–Wirtinger inequalities and eigenvalue growth (§§10–14, Eqs. (30)–(38)).**
   From Picard's identity (30) with the positive comparison function
   $V(x) = (\sin k(b-x) - \sin k(a-x)) / \sin k(b-a)$ ($0 < k < \pi/(b-a)$), Steklov proves that
   the exact infimum of $\int_a^b u'^2 / \int_a^b u^2$ for $u(a) = u(b) = 0$ is $\pi^2 / (b - a)^2$
   (§10). Applying this to $w(x) = \int_a^x u$ and integrating by parts gives the same sharp bound
   for mean-zero functions $\int_a^b u = 0$ (§11). Subdividing $[a, b]$ into $n$ intervals yields
   the lower bound $\pi^2 n^2 / (b - a)^2$ (§12, Eq. (34)). Choosing a nontrivial linear combination
   $U = \sum_{s=1}^n \alpha_s V_s$ with zero mean on $n - 1$ equal subintervals then yields the
   quadratic eigenvalue growth bound $k_n > M n^2$ (§14, Eq. (38)).
4. **Bessel identities, closure, and eigenfunction expansions (§§15–25, Eqs. (39)–(51)).**
   For $f = \sum_{s=1}^n A_s V_s + R_n$ with $A_s = \int_a^b p f V_s\,dx$, Steklov proves both the
   weighted $L^2(p)$ identity $S_n = \int_a^b p R_n^2 = \int_a^b p f^2 - \sum_{s=1}^n A_s^2$ and
   the energy ($H^1$) identity $T_n = E(R_n, R_n) = E(f, f) - \sum_{s=1}^n k_s A_s^2$ (§16).
   Solving the resolvent problem with right-hand side $p R_n$ yields $S_n / T_n < 1 / k_n \to 0$,
   establishing the Parseval closure equation $\int_a^b p f^2 = \sum_{s=1}^\infty A_s^2$ for $C^1$
   functions (§17) and, by polynomial approximation, for all continuous functions (§18). From
   closure follow term-by-term integration (§19), $H^1$-Parseval for $C^2$ functions satisfying
   Robin conditions (§20), identification of any uniformly convergent expansion with $f$ (§21),
   uniform convergence for $C^2$ functions satisfying Robin conditions (§22, §24), absolute and
   uniform convergence for $C^3$ functions (§23), and removal of the boundary conditions via the
   explicit linear correction $f_1 = f + A x + B$ (§25, Eq. (51)).

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| §1, Eqs. (1)–(5): separation of variables $U = A e^{-kt} V$ | `separation_of_variables` | proved |
| §2, Eqs. (4)–(7): change of variable $dx = d\xi / n$ | `change_of_variable_ode` | proved |
| Lagrange–Green identity for $(n u')'$ | `lagrange_green_identity` | proved |
| Self-adjointness under Robin conditions (5) | `lagrange_green_robin_eq_zero` | proved |
| §8, Eq. (26): weighted $L^2(g)$ orthogonality of eigenfunctions | `eigenfunction_orthogonal` | proved |
| Rayleigh / energy identity for (4)–(5) | `rayleigh_energy_identity` | proved |
| Nonnegativity of eigenvalues ($g > 0, n, l, h, H \ge 0$) | `eigenvalue_nonneg` | proved |
| §§1, 8: strict positivity of eigenvalues ($h > 0$ or $H > 0$) | `eigenvalue_pos` | proved |
| Vanishing weighted Wronskian for equal eigenvalues | `wronskian_eq_zero_of_same_eigenvalue` | proved |
| §§7, 8: simplicity of every Sturm–Liouville eigenvalue | `eigenvalue_simple` | proved |
| §4, Eq. (16): shift invariance $W_{m,n} = W_{m+s, n-s}$ | `schwarz_constant_shift` | proved |
| §4, Eq. (18'): energy identity for odd Schwarz constants | `schwarz_constant_odd_identity` | proved |
| §5, Eq. (20): Schwarz-quotient monotonicity $W_{2s+2}^2 \le W_{2s} W_{2s+4}$ | `schwarz_quotient_mono` | proved |
| §10, Eq. (30): Picard's differential identity | `picard_identity` | proved |
| §10, Théorème: sharp Dirichlet Poincaré inequality | `poincare_dirichlet` | proved |
| §10: attainment of $\pi^2/(b-a)^2$ by $\sin(\pi(x-a)/(b-a))$ | `poincare_dirichlet_sharp` | proved |
| §11, Théorème: sharp mean-zero Poincaré–Wirtinger inequality | `poincare_mean_zero` | proved |
| §11: attainment of $\pi^2/(b-a)^2$ by $\cos(\pi(x-a)/(b-a))$ | `poincare_mean_zero_sharp` | proved |
| §12, Théorème & Eq. (34): subdivided Poincaré–Wirtinger inequality | `poincare_subdivided` | proved |
| §14, Théorème & Eq. (38): $k_n \ge \pi^2 (n-1)^2 / (B(b-a)^2)$ | `eigenvalue_quadratic_lower_bound` | proved |
| §16: best weighted $L^2(p)$ mean-square approximation | `best_mean_square_approximation` | proved |
| §16, Eqs. (40)–(41): $L^2(p)$ remainder identity $S_N$ & Bessel's inequality | `bessel_identity_and_ineq` | proved |
| §16, pp. 303–304: energy ($H^1$) remainder identity $T_N$ & inequality | `energy_bessel_identity_and_ineq` | proved |
| §§17–18, Eq. (43): closure / Parseval equivalence | `parseval_iff_mean_square_closure` | proved |
| §21, Théorème: uniformly convergent eigenfunction series equals $f$ | `uniform_convergence_eq_f` | proved |
| §25, Eq. (51): explicit linear boundary reduction $f_1 = f + Ax + B$ | `boundary_reduction_linear` | proved |
| §1, Eqs. (1)–(2): exact thermal energy dissipation identity | `heat_energy_deriv` | proved |
| §1: exponential weighted $L^2(g)$ cooling decay | `heat_energy_exponential_decay` | proved |
| §1, Eqs. (1)–(3): uniqueness of classical heat-equation solutions | `heat_solution_unique` | proved |

### How the formal statements match the paper

- **Robin boundary conditions (2) and (5).** Following Steklov's original equations (p. 281–282),
  the conductivity $n$ appears inside the boundary flux: $n(a) V'(a) - h V(a) = 0$ and
  $n(b) V'(b) + H V(b) = 0$. Consequently, the boundary contribution in the Rayleigh and heat
  energy identities is $H V(b)^2 + h V(a)^2$ (without an extra factor of $n(a), n(b)$), and the
  Liouville–Steklov change of variable $dx = d\xi / n$ in `change_of_variable_ode` preserves $h$
  and $H$ verbatim.
- **Canonical specialization.** `IsCanonicalEigenfunction a b h H p q k V` is defined as the
  special case `n = fun _ ↦ 1` of `IsSturmLiouvilleEigenfunction`, unifying Eqs. (4)–(5) with
  Eqs. (6)–(7) and (23)–(24).
- **Zero-based indexing.** In Lean, finite sums and sequences are indexed from `0` (`Fin n`,
  `Finset.range N`) rather than from `1` as in the paper. Thus `schwarzConst a b p v (s + 1) (s + 1)`
  corresponds to Steklov's $W_{2s}$ ($s \ge 1$) and `Finset.range N` sums the first $N$ modes.
- **Simplicity of eigenvalues (`eigenvalue_simple`).** While Steklov cites Jordan's *Cours
  d'Analyse* (1887) for the simplicity of roots of $\varpi(k) = 0$, the Lean file gives a
  self-contained proof of simplicity of the eigenspace: any linear combination of two
  eigenfunctions with the same eigenvalue that vanishes at $a$ also has vanishing flux at $a$ by
  the Robin condition, and vanishes identically on $[a, b]$ by an elementary Gronwall energy
  estimate `eq_zero_of_deriv_le_mul`.
- **Non-strict vs. strict inequalities.** Steklov frequently writes strict inequalities (`<`, `>`)
  in §§3–5, §§10–12, and §14, implicitly excluding the zero function and extremal sinusoids. The
  Lean theorems state the exact non-strict inequalities (`≤`, `≥`) valid for all functions in the
  stated class, and `poincare_dirichlet_sharp` / `poincare_mean_zero_sharp` separately prove
  attainment of equality.
- **Differentiation under the integral sign.** In `heat_energy_deriv`, `heat_energy_exponential_decay`,
  and `heat_solution_unique`, classical space-time continuity on the compact rectangle
  $[a, b] \times [0, T]$ provides the uniform domination needed by Mathlib's
  `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
- **Not formalized here.** Existence of the infinite discrete spectrum $\{k_n, V_n\}$ (§§7–8),
  holomorphy of the resolvent on $|k| < \rho$ (§6), the proof of closure $S_n \to 0$ (§§17–18), and
  the $C^2$/$C^3$ uniform and absolute convergence theorems (§§22–24) are left for future work.

## Remarks and errata in the original

A careful reading of the NUMDAM scan reveals several minor typographical slips in the 1901 print,
all preserved and flagged in `[Translator's note: ...]` in `translation.md`:

- **§4, pp. 286–287:** In the proof of Eq. (16), $v_{n-1}$ is printed as $v_n$ in three successive
  integrals $\int_a^b p v_{m+1} v_n\,dx$, the concluding line refers to "(17)" instead of "(16)",
  and $W_{2s} = \int_a^b p v_s^2\,dx$ is printed with capital $V_s$.
- **§5, p. 287:** Steklov cites "L'égalité (18)" for $W_{2s}^2 < W_{2s+2} W_{2s-2}$; the
  Cauchy–Schwarz step uses Eq. (16) ($W_{2s} = W_{s-1, s+1} = \int_a^b p v_{s-1} v_{s+1}\,dx$).
- **§6, p. 288:** One display prints $\lim_{k=\infty}$ instead of $\lim_{n=\infty}$.
- **§9, p. 291:** The variation-of-parameters formulas for $D_1, D_2$ print the upper integration
  limit as $b$ instead of $x$ (corrected immediately below in $r(x)$).
- **§11, p. 294:** Printed "l'intervalle $(b, a)$" instead of "$(a, b)$".
- **§12, p. 296:** Printed $\frac{\pi_2}{l^2}$ instead of $\frac{\pi^2}{l^2}$.
- **§13, p. 298:** Several typographical slips occur on this page: $a_1$ for $\alpha_1$ in the
  first term of the linear system; $W_s$ for $W_{2s}$; $\frac{\sqrt{W_{2s-2}}}{W_{2s}}$ missing
  the square root in the denominator; and $\rho = \lim \frac{\sqrt{W_{2n}}}{\sqrt{W_{2n-2}}} <
  \frac{1}{K n^2}$, which inverts the ratio defining $\rho$ in §6 (it should be $1/\rho < 1/(K n^2)$,
  hence $\rho > K n^2$).
- **§14, p. 299:** Prints $\alpha_s\ (s = 1, 2, \ldots, n + 1)$ instead of $n$ for the
  coefficients of $U = \alpha_1 V_1 + \cdots + \alpha_n V_n$.
- **§15, pp. 300–302:** Eq. (39) prints $V_s$ instead of $V_n$; the second theorem prints
  $|k| < k_n$ where the disk of holomorphy extends to $|k| < k_{n+1}$; and the reference to "(20)
  (n° 6)" points to Eq. (20) in §5.
- **§16, p. 303:** In the intermediate expansion of $\int_a^b R_n'^2\,dx$ and the subsequent
  identity for $R_n^2 - f^2$, the signs of the $2\sum$ terms inside the $-H[\dots]$ and $-h[\dots]$
  brackets are reversed (and one term prints $V_m(b)$ instead of $V_m(a)$); the final identity
  for $T_n$ is completely exact and verified in `energy_bessel_identity_and_ineq`.
- **§17, pp. 304–305:** Prints $R_p$ for $p R_n$ (p. 304), reverses three signs in the display
  for $S_n$ (p. 305), and omits the limits $a, b$ on the integral in Eq. (43).
- **§19, p. 307:** Omits the opening absolute-value bar in $P - P_n| = |r_n|$.
- **§23, p. 311:** Drops the constant $N$ from Eq. (29) in $|A_n V_n| < k_n |C_n| / k_n$.
- **§25, p. 313:** Refers to the limiting cases "$h = 0$ and $h = \infty$" (meaning $h = H = 0$
  and $h = H = \infty$) and cites "équations (12)" instead of "(23)".

## To check

- **Second-reader review of `translation.md`.** Every section (§§1–25) and equation ((1)–(51))
  was transcribed directly from the NUMDAM page images, but the English translation is an AI draft
  awaiting a human second reader.
- **Historical references.** The cited works — Steklov (1896 Kharkov; 1898 *C. R.*; 1900 *Ann.
  Toulouse*; 1901 Kharkov *Les méthodes générales*) and Jordan (*Cours d'Analyse*, t. III, 1887,
  pp. 394–412) — are transcribed from the footnotes on the scan and were not independently
  verified.
- **Existing English translations.** No published English translation of Steklov (1901) was found;
  this was not searched exhaustively.
