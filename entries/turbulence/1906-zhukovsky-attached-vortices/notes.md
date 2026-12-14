## Background

Nikolai Yegorovich Zhukovsky (1847–1921), often called the "father of Russian aviation,"
presented this memoir to the Moscow Mathematical Society on 15 November 1905 and published it in
1906 in the *Proceedings of the Physics Section of the Imperial Society of Devotees of Natural
Science* (*Trudy Otdeleniya fizicheskikh nauk IOLE*), vol. 13, no. 2, pp. 12–25. Alongside Martin
Wilhelm Kutta's 1902 note on circular-arc airfoils (expanded in 1910), this paper founded modern
aerodynamic lift theory by establishing the general lift theorem $P = \rho v_\infty \Gamma$ for
two-dimensional steady irrotational flow past an arbitrary closed contour with circulation — now
universally known as the **Kutta–Zhukovsky theorem**.

Zhukovsky's central physical and mathematical innovation is the concept of **attached vortices**
(Russian: *присоединённые вихри*, rendered "annexed vortices" in the 1937 English summary, and
often called "bound vortices" in modern aerodynamics). Rather than treating lift solely by
conformal mapping of a specific wing profile, Zhukovsky embeds straight parallel vortex filaments
inside closed streamlines of a potential flow, replaces those closed streamlines by rigid
cylindrical walls, and computes the resulting hydrodynamic forces and moments by applying the
momentum-divergence theorem between the body contours and a large enclosing cylinder.

## What the paper does

1. **§ 1 (p. 48) — Concept of attached vortices.** Introduces a steady 2D incompressible flow
   formed by superposing a uniform stream $(u, v)$ with parallel rectilinear vortex filaments. Any
   closed streamline enclosing one or more vortex cores may be replaced by a solid cylindrical
   wall, leaving a vortex-free exterior flow. The enclosed vortices are called *attached vortices*.
2. **§ 2 (pp. 48–51) — Momentum-divergence identities and d'Alembert's paradox.** Using the
   divergence theorem Eq. (4) and Bernoulli's law Eq. (3) for a harmonic velocity potential $f$
   ($\Delta_2 f = 0$), Zhukovsky derives the 3D surface-integral force and moment identities
   Eqs. (1)–(2). For a circulation-free 3D flow $f = ux + vy + wz + \varphi$ with
   $\nabla \varphi = O(R^{-3})$ (Eq. (5)), integrating over the body and an infinitely large
   sphere of radius $R$ yields $P_x = 0$ (d'Alembert's paradox).
3. **§ 3 (pp. 51–54) — Resultant force and moment on all bodies with attached vortices.**
   Reduces Eqs. (1)–(3) to 2D line integrals Eqs. (6)–(8) and considers the multi-vortex potential
   $$f = ux + vy + \frac{1}{\pi}\sum k_n \arctan\frac{y - y_n}{x - x_n} \qquad (9)$$
   (where $2k_n$ is the circulation of the $n$-th vortex). Applying Eq. (6) on a large circle of
   radius $R$ yields the resultant hydrodynamic force
   $$P_x = 2\rho v \sum k_n, \qquad P_y = -2\rho u \sum k_n \qquad (10),$$
   which is obtained by multiplying the freestream velocity $(u, v)$ by $2\rho k_n$ and rotating
   each vector by $90^\circ$ opposite to the sense of vortex rotation. Applying Eq. (7) in polar
   coordinates gives the moment formula
   $$L = -\rho R \int_0^{2\pi} \frac{\partial f}{\partial \theta}\frac{\partial f}{\partial R}\,d\theta
       = -2\rho \sum k_n (x_n u + y_n v) \qquad (11), (13),$$
   proving that the line of action of the resultant force coincides with the resultant of those
   parallel rotated force vectors applied at the vortex centers $(x_n, y_n)$.
4. **§ 4 (pp. 54–56) — Force on each individual body and Helmholtz–Kirchhoff invariants.**
   Applies Eq. (7) inside each body contour punctured by infinitesimal circles of radii $r_n$
   around its enclosed vortices, where locally $f = u_n x + v_n y + \varphi_n$ (Eq. (15)). This
   gives the moment on an individual body:
   $$L = -2\rho \sum k_n (u_n x_n + v_n y_n) \qquad (16),$$
   showing that the force on each body is the resultant of the rotated vectors constructed from the
   *local* velocities $(u_n, v_n)$ of its attached vortices. Summing over all bodies and comparing
   with Eqs. (10) and (13) recovers the classical Helmholtz–Kirchhoff vortex invariants in an
   unbounded fluid: uniform rectilinear motion of the center of vorticity (Eq. (17)) and constancy
   of the weighted moment of inertia about a center moving with the stream (Eq. (18)).
5. **§ 5 (pp. 57–63) — First example: single attached vortex, teardrop loop, and autorotation.**
   Studies $F(z) = uz - \frac{ki}{\pi}\ln\frac{z - z_1}{z_1}$ ($z_1 = y_1 i$, Eq. (19)). Placing a
   stagnation point at the origin requires $k = -\pi u y_1$ (Eq. (22)), yielding the closed
   teardrop streamline $x^2 + (y - y_1)^2 = y_1^2 e^{-2y/y_1}$ (Eq. (26)) and lift
   $P_y = 2\rho\pi y_1 u^2$ (Eq. (24)). Zhukovsky independently verifies Eq. (24) by direct
   integration of Bernoulli pressure around the teardrop contour via the substitution
   $t = (y/y_1 - 1)e^{y/y_1}$, giving $4\rho u^2 y_1 \int_{-1}^{1}\sqrt{1-t^2}\,dt = 2\rho u^2 y_1 \pi$,
   and bounds the loop height by $y_2/y_1 < 1 + 1/e < 3/2$. He then applies this lift law to
   explain Mouillard's (1881) observation of a falling autorotating cardboard strip (proving that
   without drag its center of gravity traces a circular arc $(\xi - \alpha)^2 + \eta^2 = \alpha^2$
   of radius $\alpha = \frac{3m}{4\pi\rho y_1}$, Eqs. (28)–(30)) and the autorotation of a symmetric
   weathervane (Eqs. (31), (31')).
6. **§ 6 (pp. 63–69) — Second example: flat plate with twin wake vortices.**
   Studies the complex potential Eq. (32) representing flow normal to a flat plate $AB$ of width
   $2a$ along the imaginary axis with a counter-rotating vortex pair at $z_1 = m + ni$,
   $z_2 = m - ni$ behind it. Imposing finite velocity at the edges $z = \pm ai$ gives Eq. (35),
   simplifying the complex velocity to Eq. (36). Computing the velocity at the edge $A$, the rear
   stagnation point $C$ (Eq. (37)), and the induced vortex velocities $(u_1, v_1)$ (Eq. (38)),
   Zhukovsky uses the theorems of §§ 3–4 to obtain the drag force $R$ on the plate (Eqs. (39)–(40)).

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| General Laurent circulation $\oint w'(z)\,dz = \Gamma$ | `circulation_laurent` | proved |
| § 2 — D'Alembert's paradox ($\Gamma = 0 \Rightarrow P = 0$) | `dalembert_paradox_laurent` | proved |
| § 3 — Kutta–Zhukovsky force for finite Laurent flows | `blasius_force_laurent` | proved |
| § 3 — Asymptotic Blasius–Kutta–Zhukovsky theorem ($O(z^{-2})$ remainder) | `blasius_force_tendsto` | proved |
| § 3 — Lift orthogonality to freestream and magnitude $\|P\| = \|\rho\Gamma\|\|v_\infty\|$ | `lift_orthogonal_and_norm` | proved |
| § 3, Eq. (9) — Circulation of $N$ attached vortices equals $2\sum k_n$ | `circulation_vortices` | proved |
| § 3, Eq. (10) — Resultant force on $N$ attached vortices | `zhukovsky_force_vortices` | proved |
| § 3, Eq. (11) — Polar form of Zhukovsky's moment integral | `blasiusMoment_eq_polar_integral` | proved |
| § 3, Eq. (13) — Resultant moment on $N$ attached vortices | `zhukovsky_moment_vortices` | proved |
| § 4, Eq. (17) — Uniform motion of the center of vorticity | `vortex_center_velocity` | proved |
| § 4, p. 56 — Moment-velocity identity | `vortex_moment_sum_eq` | proved |
| § 4, Eq. (18) — Conservation of moment of inertia of free vortices | `vortex_moment_of_inertia_conserved` | proved |
| Direct Bernoulli pressure integration on the circular cylinder | `cylinder_pressure_force` | proved |
| Stagnation-point condition on the circular cylinder ($\|\Gamma\| \le 4\pi a\|u\|$) | `cylinder_stagnation_iff` | proved |
| § 5, Eqs. (21)–(22), (24) — Single-vortex stagnation condition and lift | `teardrop_stagnation_condition` | proved |
| § 5, Eqs. (25)–(27) — Direct verification of the teardrop loop integral | `teardrop_loop_direct_integral` | proved |
| § 5, p. 60 — Teardrop loop height bound $1 < y_2/y_1 < 1 + e^{-1} < 3/2$ | `teardrop_loop_height_bound` | proved |
| § 5, Eqs. (28)–(30) — Circular trajectory of the falling autorotating plate | `falling_plate_circular_trajectory` | proved |
| § 6, Eqs. (35)–(36) — Algebraic reduction of twin-vortex plate velocity | `plate_twin_vortex_reduction` | proved |
| § 6, p. 66 — Velocity at the plate edge $A$ (with omitted $\pi$ restored) | `plate_edge_velocity` | proved |
| § 6, Eqs. (35), (39)–(40) — Drag force on the flat plate (with omitted $\rho$ restored) | `plate_drag_formula` | proved |

### How the formal statements match the paper

- **Coordinate and sign conventions.** In Zhukovsky's diagrams (Figs. 1, 2, 3, 6), $Ox$ points to
  the right and $Oy$ points downward, so a vortex with $k_n > 0$ rotates clockwise in the figure
  (which corresponds to the positive-$\theta$ direction in standard complex coordinates $z = x + iy$,
  circulation $\Gamma_n = 2k_n$). Using the complex velocity
  $$w'(z) = \frac{\partial f}{\partial x} - i\frac{\partial f}{\partial y}
    = (u - iv) - \frac{i}{\pi}\sum_{n=1}^N \frac{k_n}{z - z_n},$$
  the Blasius integrals `blasiusForce ρ R w' = (iρ/2) ∮_{|z|=R} (w'(z))² dz` and
  `blasiusMoment ρ R w' = Re(-(ρ/2) ∮_{|z|=R} z (w'(z))² dz)` reproduce Zhukovsky's exact signs
  in Eqs. (10), (11), and (13): $P_x = 2\rho v \sum k_n$, $P_y = -2\rho u \sum k_n$, and
  $L = -2\rho \sum k_n (x_n u + y_n v)$.
- **Exact finite-radius integrals.** Whereas Zhukovsky sends the outer circle radius $R \to \infty$
  in § 3 to drop $O(R^{-1})$ terms, the complex-analytic formulation evaluates the circle integrals
  *exactly* at every finite radius $R > \max_n |z_n|$ (for `complexVelVortices`) and every $R > 0$
  (for `laurentVel`), while `blasius_force_tendsto` additionally proves the general asymptotic
  limit $R \to \infty$ for any $O(|z|^{-2})$ remainder $g(z)$ without assuming a finite Laurent
  expansion.
- **Direct pressure integration.** In addition to the contour-integral formulation,
  `cylinder_pressure_force` integrates Bernoulli's pressure $p(\theta) = p_0 - \frac{1}{2}\rho |w'(a e^{i\theta})|^2$
  directly around the circular cylinder $|z| = a$, and `teardrop_loop_direct_integral` formalizes
  Zhukovsky's own § 5 direct loop verification verbatim via `intervalIntegral.integral_comp_mul_deriv`
  and Mathlib's `integral_sqrt_one_sub_sq`.
- **§ 4 invariants.** Zhukovsky deduces Eqs. (17)–(18) by equating the total force/moment on all
  bodies (§ 3) to the sum of individual body forces/moments (§ 4). In Lean,
  `vortex_center_velocity` and `vortex_moment_sum_eq` prove these identities directly from the
  antisymmetry of pairwise vortex interactions in `vortexVelX` and `vortexVelY`, and
  `vortex_moment_of_inertia_conserved` proves time constancy of Eq. (18) via `HasDerivAt` and
  `is_const_of_deriv_eq_zero`.
- **Mathlib credits.** The circle-integral proofs use Mathlib's `circleIntegral` library (by Yury
  Kudryashov and contributors), notably `circleIntegral.integral_sub_inv_of_mem_ball` and
  `circleIntegral.integral_sub_zpow_of_ne`.

## Remarks on the text

- **Terminology.** Zhukovsky's *присоединённые вихри* is translated here as "attached vortices"
  (also commonly rendered "bound vortices" in modern aerodynamics). The Russian *напряжение вихря*
  ($k_n$, equal to half the velocity circulation $\Gamma_n = 2k_n$) is rendered "strength of the
  vortex" (matching the 1937 English summary). Natural logarithm is written $\operatorname{lg}$ in
  the Russian print, as was standard in early 20th-century Russian and German mathematical writing,
  and is kept as $\operatorname{lg}$ (or $\ln$ in notes).
- **1937 English summary (pp. 70–71).** Volume 5 of the 1937 *Polnoe sobranie sochinenii* appends
  a two-page editorial English summary entitled *"ON THE ANNEXED VORTICES"* (pp. 70–71), which is
  not part of the 1906 Russian memoir. Note
  that on p. 71 this summary erroneously cites "formulae (38) and (33)" for $M$ and $N$ (in fact
  they are defined by (37') and (33)), and contains minor typographical errors ("uniforme", p. 70;
  "whatching", p. 71).
- **Routh self-induction correction in § 6 (pp. 65, 68).** When expanding Eq. (32) and Eq. (36)
  around the vortex center $z_1$, writing $g(z) = \sqrt{a^2 + z^2}$, the logarithmic term
  $\operatorname{lg}(g(z) - g(z_1))$ has Taylor expansion
  $\text{const} + \operatorname{lg}(z - z_1) + \frac{g''(z_1)}{2g'(z_1)}(z - z_1) + O((z - z_1)^2)$,
  where $\frac{g''(z_1)}{2g'(z_1)} = \frac{a^2}{2z_1(a^2+z_1^2)}$. Equivalently, expanding the
  first term of Eq. (36) around $z = z_1$ produces an extra $O(1)$ self-induction constant
  $\frac{ki}{\pi}\frac{a^2 + 2z_1^2}{2z_1(a^2 + z_1^2)}$ (the Routh correction for a point vortex
  under conformal mapping). Zhukovsky omitted this term in Eqs. (34) and (38), retaining only the
  second fraction of Eq. (36) for $u_1 - v_1 i$. This classic omission was later noted in the
  hydrodynamic literature on Föppl–Zhukovsky wake vortices behind a flat plate. In Lean,
  `plate_twin_vortex_reduction`, `plate_edge_velocity`, and `plate_drag_formula` formalize the
  exact algebraic identities in Eqs. (35)–(36), p. 66, and Eqs. (39)–(40).

## Errata in the original (1937 PSS text)

All misprints below were observed directly on the 1937 *Polnoe sobranie sochinenii* scan:

1. **p. 50, § 2, third line of the display deriving Eq. (2):** prints
   $\frac{\partial}{\partial z}\left[\frac{\partial}{\partial z}\left(x\frac{\partial f}{\partial y} - y\frac{\partial f}{\partial x}\right)\right]$
   with the letter $f$ missing in the inner derivative; it should be
   $\frac{\partial}{\partial z}\left[\frac{\partial f}{\partial z}\left(x\frac{\partial f}{\partial y} - y\frac{\partial f}{\partial x}\right)\right]$.
2. **p. 56, § 4, display before Eq. (18):** prints $(y_n - - vt)$ with a duplicate minus sign
   instead of $(y_n - vt)$.
3. **p. 57, § 5, text below Eq. (23):** says "(equation 22 for $\psi = 0$ is satisfied by putting
   $x = y = 0$)"; this should refer to **equation (23)**, not (22).
4. **p. 59, § 5, Eq. (25):** the upper integration limit $y_2$ is omitted on the first integral
   sign $-\rho \int_0 V^2 \frac{dx}{dy}\,dy$, though printed on the second integral
   $\rho \int_0^{y_2} x\,d(V)^2$.
5. **pp. 61–62, § 5, duplicate equation number (28):** both $u^2 = 2g\eta$ (p. 61) and the
   integrated ODE $\frac{4\pi\rho y_1}{3m}\eta^{3/2} = \frac{\sqrt{\eta}}{\sqrt{1+p^2}} + C$
   (p. 62) are numbered `(28)`. On p. 62, "given by formula (28)" refers to the first Eq. (28).
6. **p. 62, § 5, fifth line from bottom:** prints "критическая точка критической скорости"
   ("critical point of critical velocity"), an apparent slip for "критическая точка нулевой
   скорости" ("critical point of zero velocity", as on pp. 57 and 67).
7. **p. 65, § 6, display for $\frac{dF}{dz}$:** prints
   $\frac{dF}{dz} = \frac{\partial f}{\partial x} + \frac{\partial}{\partial x} i$ with $\psi$
   omitted in the middle numerator (should be $\frac{\partial\psi}{\partial x} i$).
8. **p. 66, § 6, velocity at edge $A$:** the intermediate expression
   $-\frac{ka}{\pi}\left(-\frac{1}{a^2+z_1^2} + \frac{1}{a^2+z_2^2}\right)i$ is exact, but the
   final simplified fraction prints $\frac{4kamn}{(a^2+m^2-n^2)^2 + 4m^2n^2}$, omitting the factor
   $\pi$ in the denominator (proved in `plate_edge_velocity` with $\pi$ restored).
9. **p. 67, § 6, display before Eq. (37):** prints $(\sqrt{a_2 + z_2^2})^2$ with a subscript
   $a_2$ instead of superscript $a^2$.
10. **p. 67, § 6, line below Eq. (37'):** prints $x^2 = 2M - a^2$; from Eq. (37),
    $\sqrt{a^2 + x^2} = 2M$, so squaring yields $x^2 = 4M^2 - a^2$.
11. **p. 67, § 6, paragraph below $x^2 = 2M - a^2$:** refers to "the first part of equation (33)";
    should be **equation (37)**.
12. **p. 68, § 6, line above $u_1 - v_1 i$:** refers to "formula (14)"; the substitution actually
    uses formulas **(33)** and **(37')**.
13. **p. 68, § 6, paragraph below Eq. (38'):** writes "force $4kv_1$" twice, omitting the density
    factor $\rho$ (which is restored in Eq. (39): $4\rho k v_1 = \frac{2k^2}{\pi N}\frac{Mn+Nm}{M^2+N^2}\rho$).
14. **p. 69, § 6, Eq. (40):** omits the density factor $\rho$, printing
    $R = \frac{\pi}{2}\frac{(Mn+Nm)(M^2+N^2)}{N^3} u^2$ instead of
    $R = \frac{\pi}{2}\frac{(Mn+Nm)(M^2+N^2)}{N^3}\rho u^2$ (proved in `plate_drag_formula`
    with $\rho$ restored).

## To check

- **Original 1906 printing vs. 1937 PSS reprint.** These notes and formalizations were prepared
  from the 1937
  *Polnoe sobranie sochinenii*, Vol. 5, pp. 48–71 (which reproduces the 1906 memoir with an
  editorial bibliographic note on p. 69 and an English summary on pp. 70–71). Checking the 1906
  original in *Trudy Otdeleniya fizicheskikh nauk IOLE* 13 (1906), no. 2, pp. 12–25 (or the 1906
  Moscow offprint) would determine which of the 14 misprints listed above originate in 1906 and
  which were introduced during the 1937 typesetting.
- **Footnote references.** Kirchhoff, *Vorlesungen über mathematische Physik*, Vorl. 19 (p. 48);
  Zhukovsky's earlier paper «Реакция втекающей и вытекающей жидкости» ("Reaction of inflowing and
  outflowing fluid", p. 50); and Mouillard, *L'empire de l'air*, Paris 1881, p. 211 (spelled
  "Moulliard" in the footnote on p. 60) were transcribed as printed and not checked against the
  original editions.
- **Translation.** No full English translation (`translation.md`) is included yet; the notes and
  errata above were verified directly against the 1937 *Polnoe sobranie sochinenii* Vol. 5 scan on
  `e-heritage.ru` (pp. 48–71, which also carries a two-page 1937 English summary on pp. 70–71).
