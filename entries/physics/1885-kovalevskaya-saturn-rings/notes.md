## Background

Sofia Vasilyevna Kovalevskaya (1850–1891) wrote this memoir in Berlin in 1874 under Karl
Weierstrass's supervision as one of the three papers constituting her Göttingen doctoral
dissertation (alongside her Cauchy–Kovalevskaya PDE theorem and her reduction of Abelian integrals
to elliptic integrals). As Hugo Gyldén explains in the brief prefatory note, the manuscript
remained unpublished for over a decade until Gyldén submitted it on Kovalevskaya's behalf to
*Astronomische Nachrichten* after she took up her professorship in Stockholm.

In the *Mécanique céleste* (Book III, Chapter VI), Laplace had modeled Saturn's rings as a
homogeneous rotating ring with elliptical cross-section, replacing the ring's self-attraction by
that of an infinite elliptical cylinder. This yielded a famous upper bound on the central-to-ring
density/mass ratio, $M/(4\pi) \lesssim 0.0543$, below which two equilibrium aspect ratios exist.
Kovalevskaya critiques Laplace's cylinder approximation on two counts: it gives no rigorous error
estimate, and it cannot reveal how a small non-elliptical deformation of the cross-section makes
the ring surface an exact equipotential. She replaces the cylinder approximation with an exact
surface-integral representation of the toroidal potential due to Gauss, expands it using
Weierstrass's complete elliptic-integral series, and computes the leading non-elliptical
(egg-shaped) correction. Near the end of the paper (cols. 45–46), she notes Maxwell's 1859 Adams
Prize essay showing that a solid or fluid ring around Saturn is dynamically unstable, and points
out the independent theoretical interest of the $M = 0$ case (a purely self-gravitating rotating
fluid torus — later studied in detail by Poincaré and Dyson).

## What the paper does

1. **Equilibrium problem and Fourier parameterization (cols. 37–40, Eqs. (1)–(2)).**
   Measuring lengths in units of the mean distance of the cross-section curve $L$ from the axis of
   rotation (and taking $G = 1$ and ring density $\rho_{\text{ring}} = 1$), Kovalevskaya writes the
   equipotential condition on the ring surface as
   $$V + \frac{M}{\sqrt{\varrho_1^2 + z_1^2}} + \tfrac{1}{2} n^2 \varrho_1^2 - C = 0 \qquad (1)$$
   and parameterizes a nearly elliptical cross-section symmetric about the equatorial plane by
   $$\sqrt{x^2 + y^2} = 1 - a\cos t, \qquad z = a(\beta\sin t + \beta_1\sin 2t + \beta_2\sin 3t + \cdots), \qquad (2)$$
   with $a > 0$ small (half the radial thickness) and $\beta > 0$ the leading vertical-to-radial
   aspect ratio.

2. **Exact reduction of the self-gravitational potential via Gauss and Weierstrass (cols. 40–43,
   Eqs. (3)–(10)).**
   Using Gauss's formula $V = -\frac{1}{2}\iint \cos\Theta\, d\sigma$ (3), she transforms the
   surface integral into $V = \int_0^{2\pi} W\, dt$ (9), where
   $$W = \int_0^{\pi/2} \frac{C - A a\varphi'(t)\sin^2\vartheta}{\sqrt{B + A\sin^2\vartheta}}\, d\vartheta \qquad (8)$$
   with $A, B, C$ given explicitly in (7). The substitution $\sqrt{A\sin^2\vartheta + B} = \sqrt{B}\, s$
   with modulus $k^2 = B/(A+B)$ (10) turns $W$ into complete elliptic integrals, which she expands
   by Weierstrass's logarithmic formulas into $W = W_1 \log(16/k^2) + W_2$. Factoring out the
   diagonal singularity $1 - \cos(t - t_1)$ from $B$ yields a convergent cosine series
   $V = V_0 + V_1\cos t_1 + V_2\cos 2t_1 + \cdots$.

3. **Equilibrium system and perturbation scheme (cols. 43–45, Eqs. (11)–(12)).**
   Expanding the central-body potential $M/\sqrt{\varrho_1^2 + z_1^2} = \sum m_k \cos k t_1$ and
   the centrifugal term $\varrho_1^2 = 1 + \frac{1}{2}a^2 - 2a\cos t_1 + \frac{1}{2}a^2\cos 2t_1$,
   she equates each Fourier cosine mode to zero in (11)–(12). Truncating at $\mu$ modes and keeping
   terms up to order $\mu + 2$ in $a$ reveals the scaling $\beta_k = a^k \gamma_k$ ($k = 1, \dots, \mu$),
   with each $\gamma_k$ uniquely determined once the leading aspect ratio $\beta_0$ is fixed.

4. **Explicit first non-elliptical approximation ($\mu = 1$, $\beta_1 = a\gamma$, cols. 46–48).**
   Retaining terms through $O(a^3)$ gives three algebraic equations for $(n^2, \beta, \gamma)$:
   - The $\cos t_1$ equation fixes the angular velocity $n^2 = M + a^2 N$ (Eq. (2) on col. 47,
     confirming Kepler's law $n^2 = M$ at leading order).
   - Substituting $n^2$ into the $\cos 2t_1$ equation yields
     $$M(3 + \beta^2) - \frac{4\beta(1-\beta)}{1+\beta}\pi + a^2 N = 0 \qquad (3)$$
     whose $a \to 0$ limit is **Laplace's equation** $\frac{M}{4\pi} = \frac{\beta(1-\beta)}{(1+\beta)(3+\beta^2)}$.
     For $M > 0$ and $\beta > 0$ one must have $0 < \beta < 1$, whence $M/(4\pi) \le 0.0543026\ldots$
     (Kovalevskaya cites $0.0543$), with two positive equilibrium roots $\beta_1 < \beta_{\max} < \beta_2$
     below this critical bound, and an $O(a^2)$ Newton correction to each root on col. 48.
   - The $\cos 3t_1$ equation determines the non-elliptical coefficient $\gamma$ linearly (Eq. (1)
     on col. 47). Since $\gamma \ne 0$, the equilibrium cross-section is strictly non-elliptical
     (egg-shaped), with unequal curvatures at its inner ($t = 0$) and outer ($t = \pi$) equatorial
     vertices, and with opposite sign of $\gamma$ on the two branches for sufficiently small $M$.

## What the Lean file proves

Every listed result in `SovietLean/Physics/Kovalevskaya1885SaturnRings.lean` is fully proved with
zero `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Paper | Lean | Status |
|---|---|---|
| (5)–(7): squared distance $r^2 = B + A\sin^2\frac{\psi-\psi_1}{2}$ | `dist_sq_eq` | proved |
| (3)–(8): Gauss integrand numerator $-\frac{1}{2}(P_1-P)\cdot(\partial_t P \times \partial_\psi P)$ | `gauss_normal_dot_eq` | proved |
| col. 41, (8)–(10): elliptic substitution $\sqrt{A\sin^2\vartheta + B} = \sqrt{B}\, s$ on $[u, v] \subset (0, \pi/2)$ | `elliptic_subst_integral` | proved |
| col. 42: ellipse factorization of $B$ | `coeffB_ellipse_factor` | proved |
| col. 42: strict positivity $(1+\beta^2) - (1-\beta^2)\cos(t+t_1) > 0$ for $\beta > 0$ | `ellipse_factor_pos` | proved |
| cols. 43, 46: centrifugal potential Fourier expansion | `centrifugal_fourier` | proved |
| col. 46: 3rd-order Fourier expansion $m_0, m_1, m_2, m_3$ of $M/\sqrt{\varrho_1^2 + z_1^2}$ | `central_potential_taylor3` | proved |
| col. 47: Laplace equation $\iff M/(4\pi) = f(\beta)$ | `laplaceEq_iff` | proved |
| col. 47: classical $\lambda = 1/\beta$ form of Laplace's function | `laplaceFunc_inv` | proved |
| col. 47: $M > 0, \beta > 0 \implies \beta < 1$ | `laplace_beta_lt_one` | proved |
| col. 47: derivative $f'(\beta)$ | `laplaceFunc_hasDerivAt` | proved |
| col. 47: unique global maximizer $\beta_{\max} \in (0, 1)$ of $f$ on $[0, 1]$ | `exists_unique_laplace_max` | proved |
| col. 47: certified bounds $0.3855 < \beta_{\max} < 0.3856$ and $0.05430 < f(\beta_{\max}) < 0.05431$ | `laplace_max_bounds` | proved |
| col. 47: no equilibrium when $M/(4\pi) \ge 0.05431$ | `laplace_no_equilibrium_above_max` | proved |
| cols. 47–48: existence and uniqueness of two positive Laplace roots for $0 < M/(4\pi) < f(\beta_{\max})$ | `laplace_two_positive_roots` | proved |
| cols. 46–47, (2)–(3): reduction of 2nd & 3rd equations to $n^2 = M + a^2 N$ and Eq. (3) | `eq2_eq3_reduction` | proved |
| col. 48: exact derivative $F'(\beta) = 2M\beta + 4\pi - 8\pi/(1+\beta)^2$ | `laplaceEq_hasDerivAt` | proved |
| col. 48: $F'(\beta_0) < 0$ at $\beta_1 < \beta_{\max}$ and $F'(\beta_0) > 0$ at $\beta_2 > \beta_{\max}$ | `laplaceEq_deriv_ne_zero_at_roots` | proved |
| cols. 46–47, (1): exact $\gamma$ on the Laplace curve from Gauss's integral (8)–(9) | `eq4_exact_solve_gamma` | proved |
| cols. 46–47, (1): $\gamma$ from Kovalevskaya's col. 46 $v_3$ (with $\pi$ restored) | `eq4_kov_pi_solve_gamma` | proved |
| cols. 47–48: unique resonance root $\beta_* \in (0.2399, 0.24)$ of $15\beta^3 + 11\beta^2 + 9\beta - 3$ | `exists_unique_resonance` | proved |
| cols. 47–48: $\gamma > 0$ on $(0, \beta_*)$ and $\gamma < 0$ on $(\beta_*, 1)$ (exact & Kovalevskaya) | `gammaExact_sign`, `gammaKovPi_sign` | proved |
| col. 39, (2): equatorial reflection symmetry and inner/outer extrema ($t = 0, \pi$) | `crossSection_symmetry`, `crossSection_radial_bounds` | proved |
| col. 48: exact vertex curvatures $\kappa(0), \kappa(\pi)$ and asymmetry $\kappa(0) \lessgtr \kappa(\pi) \iff \gamma \gtrless 0$ | `crossSection_curvature_inner`, `crossSection_curvature_outer`, `curvature_asymmetry_iff` | proved |

How the formal statements match the paper:

- **Units and notation.** Kovalevskaya sets $G = 1$, ring density $\rho = 1$, and mean ring radius
  $R = 1$; we keep her exact symbols `M`, `n`, `a`, `β`, `γ`, `t`, `t₁`, `ψ`, `ψ₁`, `A`, `B`, `C`.
  In `laplaceFunc_inv`, we use `lam` for the classical major-to-minor axis ratio $\lambda = 1/\beta$
  (since `λ` is reserved in Lean syntax).
- **Gauss integral & Weierstrass expansion.** We formalize the exact algebraic reduction of (3)–(4)
  to (7)–(8) (`dist_sq_eq`, `gauss_normal_dot_eq`) and the exact change of variables on col. 41
  (`elliptic_subst_integral`) on every compact subinterval $[u, v] \subset (0, \pi/2)$ (avoiding
  improper endpoint singularities where $\sqrt{s^2-1} = 0$ or $\sqrt{1-k^2 s^2} = 0$). Because
  Mathlib does not yet include complete elliptic integrals or Weierstrass's logarithmic expansions,
  the step from (10) to the Fourier coefficients $v_0, v_1, v_2, v_3$ is verified outside Lean via
  independent symbolic and high-precision numerical quadrature (see **Errata** below), while the
  central-body potential expansion `central_potential_taylor3` is proved completely in Lean as a
  rigorous $o(a^3)$ asymptotic limit via `Filter.Tendsto`.
- **Two versions of $\gamma$.** Because direct evaluation of Kovalevskaya's own integral (8)–(9)
  gives a slightly different $\gamma = 0$ term in $v_3$ than printed on col. 46 (and col. 47 Eq. (1)
  omits a factor $\pi$), we formalize *both* `gammaExact` (from the exact integral (8)–(9)) and
  `gammaKovPi` (from Kovalevskaya's printed $v_3$ with the omitted $\pi$ restored). Remarkably,
  both share the exact same resonance denominator $15\beta^3 + 11\beta^2 + 9\beta - 3$ and the exact
  same sign behavior on $(0, \beta_*)$ and $(\beta_*, 1)$.

## Remarks and errata in the 1885 paper

Careful verification of every equation from the scan (both symbolically and via direct numerical
quadrature of Eqs. (8)–(9)) reveals several misprints and algebraic slips in the printed 1885 text.
All of them are preserved as printed in `translation.md` and flagged there in translator's notes:

1. **Col. 41 ($W_1$ and $W_2$).** In the transformed integral on col. 41, the term $-Ba\varphi'(t)s^2$
   equals $-(A+B)k^2 a\varphi'(t)s^2$ since $k^2 = B/(A+B)$ (10). Dividing by $\sqrt{A+B}$ therefore
   gives the coefficient $a\sqrt{A+B}\,\varphi'(t)$ multiplying $\mathcal{J}$ and $\bar{\mathcal{J}}$,
   whereas col. 41 prints $\frac{aB\varphi'(t)}{\sqrt{A+B}}$ (writing $B$ instead of $A+B$ in the
   numerator).
2. **Col. 42 (factor of $2$ in $B_1$).** Setting $\beta_1 = \beta_2 = \cdots = 0$ in Eq. (7) gives
   $$B = a^2\big[(\cos t - \cos t_1)^2 + \beta^2(\sin t - \sin t_1)^2\big] = a^2\big[1 - \cos(t - t_1)\big]\big[(1+\beta^2) - (1-\beta^2)\cos(t+t_1)\big],$$
   which is twice the printed $B_1 = \frac{1}{2}(1+\beta^2) - \frac{1}{2}(1-\beta^2)\cos(t+t_1)$
   (proved in `coeffB_ellipse_factor`).
3. **Col. 44 (sign of $C$).** Eq. (1) on col. 38 writes $-C = 0$, whereas Eq. (11) on col. 44
   writes $+C = 0$ (a harmless redefinition of the additive constant $C$).
4. **Col. 46 (Fourier coefficients $v_0, v_1, v_2, v_3$ of $V$).** Direct symbolic and numerical
   evaluation of Kovalevskaya's exact integral (8)–(9) through $O(a^3)$ gives, with
   $L = \log\frac{256}{a^2(1+\beta)^2}$,
   $$\begin{aligned}
   v_0^{\text{exact}} &= \beta L, \\
   v_1^{\text{exact}} &= a\left[\frac{1}{2}\beta L - \frac{\beta(3\beta + 7)}{4(1+\beta)} + 2\frac{1-\beta}{1+\beta}\gamma\right], \\
   v_2^{\text{exact}} &= -\beta\frac{1-\beta}{1+\beta}, \\
   v_3^{\text{exact}} &= -a\beta\frac{(1-\beta)(1+3\beta)}{12(1+\beta)^2} + a\gamma\frac{-2 + 6\beta + 6\beta^2 + 6\beta^3}{3(1+\beta)^3}.
   \end{aligned}$$
   Thus $v_2$ (which gives Laplace's equation) and the $\gamma$-coefficient of $v_3$ (which gives
   the resonance denominator $15\beta^3 + 11\beta^2 + 9\beta - 3$) are exact in col. 46, whereas
   $v_0$ has an extraneous $-2\beta$ (consistent with a sign slip in the $\int W_2\, dt = +\pi a^2\beta$
   term, since $\int W_1\log(16/k^2)\, dt$ contributes $\pi a^2\beta(L - 1)$), $v_1$ differs in its
   logarithmic and rational parts (for a circular torus $\beta = 1, \gamma = 0$, the exact result is
   $V = 2\pi a^2[\log(8/a) + \frac{a}{2}(\log(8/a) - \frac{5}{4})\cos t_1 + \cdots]$), and the
   $\gamma = 0$ term of $v_3$ in col. 46 is twice the exact value ($1/6$ instead of $1/12$).
   (Compare F. Tisserand, *Traité de Mécanique Céleste*, Vol. II, Ch. XI (1891), and F. W. Dyson,
   *Phil. Trans. Roy. Soc. A* 184 (1893), 43–95, where the potential of an anchor ring was
   re-derived.)
5. **Col. 46 (bottom) and col. 47 Eq. (1) (omitted factor $\pi$).** In substituting $v_3$ into
   $\pi a^2 v_3 + m_3 = 0$, the factor $\pi$ was inadvertently dropped from the $\gamma$-term
   $\frac{-2+6\beta+6\beta^2+6\beta^3}{3(1+\beta)^3}$, carrying over into the first four terms of
   the denominator of Eq. (1) on col. 47.
6. **Col. 48 (Newton denominator for $\beta$).** Differentiating
   $F(\beta) = M(3+\beta^2) - \frac{4\pi\beta(1-\beta)}{1+\beta}$ yields
   $F'(\beta_0) = 2M\beta_0 + 4\pi - \frac{8\pi}{(1+\beta_0)^2}$ (`laplaceEq_hasDerivAt`), whereas
   col. 48 prints $2M\beta_0 - 4 + \frac{8}{(1+\beta_0)^2}$ (omitting $\pi$ and reversing the signs
   of the last two terms).
7. **Col. 48 (final remark on vertex curvature).** At the inner equatorial vertex $t = 0$
   ($\varrho = 1 - a$, nearest to Saturn) and the outer vertex $t = \pi$ ($\varrho = 1 + a$), the
   exact curvatures are $\kappa(0) = \frac{1}{a(\beta + 2a\gamma)^2}$ and
   $\kappa(\pi) = \frac{1}{a(\beta - 2a\gamma)^2}$ (`crossSection_curvature_inner`,
   `crossSection_curvature_outer`). Both in Kovalevskaya's printed Eq. (1), in `gammaKovPi`, and in
   `gammaExact`, one has $\gamma > 0$ on the smaller branch ($\beta_0 \in (0, \beta_*)$,
   $\beta_* \approx 0.23994$) and $\gamma < 0$ on the larger branch ($\beta_0 \in (\beta_*, 1)$).
   Consequently, for sufficiently small $M$ (so that the smaller root satisfies $\beta_1 < \beta_*$),
   $\kappa(0) < \kappa(\pi)$ on the smaller branch (the inner vertex is *blunter*, with larger
   radius of curvature) and $\kappa(0) > \kappa(\pi)$ on the larger branch (the inner vertex is
   *sharper*) — the reverse of the verbal statement in the last paragraph of col. 48, which holds
   verbatim if "curvature" (*Krümmung*) is read as "radius of curvature". Note also the necessity
   of Kovalevskaya's qualification "for a sufficiently small value of $M$" (*bei hinlänglich kleinem
   Werthe von $M$*): when $M/(4\pi)$ lies between $f(\beta_*) \approx 0.04810$ and
   $f(\beta_{\max}) \approx 0.05430$, both Laplace roots exceed $\beta_*$ and therefore both have
   $\gamma < 0$.

## To check

- Second-reader check of the complete English translation against the NASA ADS scan
  ([1885AN....111...37K](https://articles.adsabs.harvard.edu/pdf/1885AN....111...37K)), especially
  German astronomical/mathematical idiom (e.g. *Oeffnung des Ringes* = "opening of the ring",
  *ganze Functionen* = "entire functions", *bis auf eine kleine Grösse dritter Ordnung (exclusive)*).
- Independent historical check of Tisserand (1891) / Dyson (1893) / Kovalevskaya's 1874 manuscript
  regarding the discrepancies in $v_0, v_1, v_3$ on col. 46 and the sign of the curvature remark on
  col. 48.
- Future extension: once complete elliptic integrals and their logarithmic expansions near $k \to 0$
  are available in Mathlib, formalize the full passage from Eq. (10) to $v_0^{\text{exact}},
  v_1^{\text{exact}}, v_2^{\text{exact}}, v_3^{\text{exact}}$ inside Lean.
