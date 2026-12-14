## Background

Nikolai Ivanovich Lobachevsky (1792–1856), rector of the Imperial University of Kazan, first
announced his non-Euclidean ("imaginary") geometry in a lecture to the Kazan physical-mathematical
faculty in February 1826 and published it in Russian in the *Kazansky Vestnik* in 1829–1830 (*O
nachalakh geometrii*, "On the elements of geometry"). Because those Russian memoirs were little
known in Western Europe and were criticized for their density, Lobachevsky published this 26-page
French memoir, *Géométrie imaginaire*, in August Leopold Crelle's *Journal für die reine und
angewandte Mathematik* (vol. 17, 1837, pp. 295–320)—his first publication on hyperbolic geometry
in an international journal, three years before his widely read German booklet *Geometrische
Untersuchungen zur Theorie der Parallellinien* (1840).

Here Lobachevsky adopts a deliberately inverted ("analytical") strategy (*en rebroussant pour
ainsi dire chemin*, p. 295): instead of deriving the trigonometric equations from a synthetic
theory of parallels, he takes the fundamental trigonometric relations of hyperbolic geometry as
his starting point, demonstrates their internal consistency by reducing them via an imaginary
substitution to spherical trigonometry (which is independent of the parallel postulate), verifies
that they support arbitrary triangles with angle sum strictly less than $\pi$, recovers ordinary
Euclidean geometry as the infinitesimal limit, and then demonstrates the analytical power of
imaginary geometry by computing hyperbolic areas, volumes, and dozens of new definite integrals.

## What the paper does

1. **Angle of parallelism and right-triangle trigonometry (pp. 296–297).**
   For any positive line length $a$, Lobachevsky defines the angle $a' \in (0, \tfrac{1}{2}\pi]$
   (denoted $\Pi(a)$ in his 1840 treatise) by any of the three equivalent relations
   $$\sin a' = \frac{2e^a}{e^{2a}+1} = \frac{1}{\cosh a}, \qquad
   \cos a' = \frac{e^{2a}-1}{e^{2a}+1} = \tanh a, \qquad
   \cot\tfrac{1}{2}a' = e^a.$$
   For a right rectilinear triangle with legs $p, q$, opposite angles $P, Q$, and hypotenuse $r$
   under $P + Q < \tfrac{1}{2}\pi$, he starts from Eqs. (1.)–(3.) and derives all six right-triangle
   equations (1.)–(6.) together with their $(p, P) \leftrightarrow (q, Q)$ counterparts.

2. **Oblique triangles and the fundamental system (13.) (pp. 297–299).**
   Dropping an altitude $x$ onto base $c$ (treating both acute and obtuse cases, Figs. 1–2),
   Lobachevsky derives the hyperbolic law of sines (7.), the exponential side-sum relation (8.)–(9.),
   the first hyperbolic law of cosines (10.), the cotangent relation (11.), and the second (dual)
   hyperbolic law of cosines (12.), assembling them into the four-equation system (13.) (which by
   permutations of $(a', b', c')$ and $(A, B, C)$ yields 15 equations).

3. **Imaginary-sphere correspondence and consistency (pp. 299–302).**
   Under the formal substitution $\sin a' \mapsto 1/\cos a'$, $\cos a' \mapsto \sqrt{-1}\tan a'$,
   $\cot a' \mapsto \sqrt{-1}\sin a'$ (corresponding to replacing side lengths $a, b, c$ by
   $a\sqrt{-1}, b\sqrt{-1}, c\sqrt{-1}$), system (13.) transforms into the four equations (14.) of
   spherical trigonometry. Lobachevsky verifies the two geometric existence conditions (p. 300):
   given two sides and the included angle (2°), or three sides satisfying the strict triangle
   inequalities (1°), the equations (13.) yield real angles in $(0, \pi)$. Setting $s = a + b + c$,
   he derives half-angle formulas and the exact closed-form identity (p. 301)
   $$\cos\tfrac{1}{2}(A + B + C) = \frac{\sqrt{(e^s - 1)(e^{s-2a} - 1)(e^{s-2b} - 1)(e^{s-2c} - 1)}}{(e^a + 1)(e^b + 1)(e^c + 1)} > 0,$$
   proving $A + B + C < \pi$. Letting $a, b, c$ become infinitesimal recovers the Euclidean
   equations (15.) and $A + B + C = \pi$, summarizing his conclusions in five numbered theses
   (1°–5°, p. 302) and recalling his astronomical bound of $0'',0003$ on any observable angular
   defect at the scale of Earth's orbit (p. 303).

4. **Differential elements, areas, and volumes (pp. 303–312).**
   Using the identity of infinitesimal elements in imaginary and ordinary geometry, Lobachevsky
   analyzes a trirectangular (Lambert) quadrilateral (Eqs. (16.)–(28.), pp. 303–304), derives the
   planar area element $d^2 S = dx\,dy/\sin y' = \cosh y\,dx\,dy$ and Eq. (29.) $dS = dx\cot y'$,
   and integrates to show that the area of the Lambert quadrilateral equals its angular defect
   $2\pi - \sum\text{angles}$ (p. 305) and satisfies the coordinate-exchange integral identity (30.).
   He computes the hyperbolic circle area $4S = \pi(e^{r/2} - e^{-r/2})^2 = 2\pi(\cosh r - 1)$
   and circumference $2\pi\cot r' = 2\pi\sinh r$ (Eq. (33.), p. 307); the 3D volume element (34.),
   ball volume $P = \tfrac{1}{2}\pi(e^{2r} - e^{-2r} - 4r)$ (Eq. (35.)), and sphere surface area
   $\pi(e^r - e^{-r})^2 = 4\pi\sinh^2 r$ (pp. 308–309); spherical polar coordinates (36.)–(38.)
   (pp. 309–310); and the volume of a hyperbolic cone $P = \tfrac{1}{2}\int(c\cos\varphi - h)\,d\omega$
   (Eqs. (39.)–(42.), pp. 310–312), recovering $\tfrac{4}{3}\pi r^3$ and
   $\tfrac{1}{3}\pi c^3 \sin^2\varphi\cos\varphi$ in the small-scale limit.

5. **Applications to definite integrals and ideal pyramids (pp. 312–320).**
   By evaluating the same hyperbolic cone or triangular pyramid in two different coordinate systems
   (and passing to infinite height $h = \infty$ or $y = \infty$, i.e. ideal vertices), Lobachevsky
   discovers new definite integrals—notably Eq. (46.) (p. 313), its analytic continuation (p. 314),
   the infinite-cone identities (47.)–(48.) (pp. 315–316), and the orthoscheme/pyramid volume
   integrals (49.)–(52.) (pp. 317–320)—concluding with the remark (p. 320) that two general
   classes of indefinite integrals reduce to $\int dx\log\cos x$ (the Lobachevsky/Clausen function).

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| p. 296: $\Pi(0) = \tfrac{1}{2}\pi$, $0 < \Pi(x) < \tfrac{1}{2}\pi$ ($x > 0$), strict antitonicity, $\Pi(-x) + \Pi(x) = \pi$, $\Pi(x) \to 0$ | `angleOfParallelism_zero`, `angleOfParallelism_pos_lt`, `angleOfParallelism_strictAnti`, `angleOfParallelism_neg`, `angleOfParallelism_tendsto_zero` | proved |
| p. 296: $\sin\Pi(x) = \tfrac{2e^x}{e^{2x}+1} = \tfrac{1}{\cosh x}$, $\cos\Pi(x) = \tfrac{e^{2x}-1}{e^{2x}+1} = \tanh x$, $\tan\Pi(x) = \tfrac{1}{\sinh x}$, $\cot\tfrac{1}{2}\Pi(x) = e^x$ | `sin_angleOfParallelism`, `cos_angleOfParallelism`, `tan_angleOfParallelism`, `cot_half_angleOfParallelism` (plus `_exp`, `cot_angleOfParallelism`) | proved |
| pp. 304–318: $d\Pi(x)/dx = -\sin\Pi(x)$ (i.e. $dx = -dx'/\sin x'$) | `deriv_angleOfParallelism` | proved |
| Functional equations for $\tan(\Pi(x+y)/2)$ and $\cos\Pi(x+y)$ | `tan_half_angleOfParallelism_add`, `cos_angleOfParallelism_add` | proved |
| Hyperboloid model $\mathbb{H}^2$ and metric triangle inequality | `hypDist_triangle` (plus `hypDist_nonneg`, `hypDist_self`, `hypDist_comm`, `hypDist_eq_zero_iff`) | proved |
| Eqs. (1.)–(6.) (p. 296): all six hyperbolic right-triangle laws & Pythagorean theorem $\cosh c = \cosh a\cosh b$ | `HypTriangle.lobachevsky_eq1`–`lobachevsky_eq6`, `HypTriangle.right_pythagorean` (plus `right_sin_angleA`, `right_cos_angleA`, `right_tan_angleA`) | proved |
| Eq. (7.) / (13.1): Hyperbolic Law of Sines $\tan\Pi(a)\sin\alpha = \tan\Pi(b)\sin\beta$ | `HypTriangle.law_of_sines`, `HypTriangle.lobachevsky_eq7` | proved |
| Eq. (10.) / (13.2): First Hyperbolic Law of Cosines $\cosh c = \cosh a\cosh b - \sinh a\sinh b\cos\gamma$ | `HypTriangle.law_of_cosines`, `HypTriangle.lobachevsky_eq10` | proved |
| Eq. (11.) / (13.3): $\cot\beta\sin\alpha\sin\Pi(c) + \cos\alpha - \cos\Pi(c)/\cos\Pi(b) = 0$ | `HypTriangle.lobachevsky_eq11` | proved |
| Eq. (12.) / (13.4): Second (Dual) Law of Cosines $\cos\gamma = -\cos\alpha\cos\beta + \sin\alpha\sin\beta\cosh c$ | `HypTriangle.dual_law_of_cosines`, `HypTriangle.lobachevsky_eq12` | proved |
| p. 300, conditions 1° and 2°: constructive triangle existence (SAS and SSS) | `hypTriangle_exists_sas`, `hypTriangle_exists_sss` | proved |
| p. 301: exact formula for $\cos\tfrac{1}{2}(\alpha + \beta + \gamma)$ in terms of $a, b, c$ | `HypTriangle.cos_half_angle_sum` (plus `cos_sq_half_angleA`, `sin_sq_half_angleA`) | proved |
| pp. 301–302: angle sum defect $\alpha + \beta + \gamma < \pi$ | `HypTriangle.angle_sum_lt_pi` | proved |
| Hyperbolic AAA congruence (angles uniquely determine all three sides) | `HypTriangle.aaa_congruence` | proved |
| Eq. (15.) (p. 302): Euclidean infinitesimal limit of the Law of Cosines | `euclidean_limit_law_of_cosines` | proved |
| Eqs. (28.) & p. 305: Lambert quadrilateral fourth-angle relation and Gauss–Bonnet area defect $S = \tfrac{\pi}{2} - \theta$ | `lambert_quadrilateral_angle`, `lambert_quadrilateral_area_defect` | proved |
| Eq. (29.) (p. 304): Fermi area element $dS = dx\cot\Pi(y) = dx\sinh y$ | `lobachevsky_eq29` | proved |
| Eq. (33.) (p. 307): hyperbolic circle area $2\pi(\cosh r - 1)$, circumference $2\pi\sinh r$, and Euclidean limit | `deriv_hypCircleArea`, `integral_hypCircleCircumference`, `hypCircleArea_euclidean_limit` | proved |
| Eq. (35.) (p. 309): hyperbolic ball volume $\pi(\sinh 2r - 2r)$, sphere surface area $4\pi\sinh^2 r$, and Euclidean limit $\tfrac{4}{3}\pi r^3$ | `deriv_hypBallVolume`, `integral_hypSphereArea`, `hypBallVolume_euclidean_limit` | proved |
| Eqs. (40.)–(41.) (p. 311): hyperbolic right circular cone height, volume derivative, and Euclidean limit $\tfrac{1}{3}\pi c^3\sin^2\varphi\cos\varphi$ | `hypConeHeight_eq40`, `deriv_hypConeVolume`, `hypConeVolume_euclidean_limit` | proved |

How the formal statements match the paper:

- **Geometric model vs. axiomatic starting point.** Lobachevsky assumes the right-triangle
  equations (1.)–(3.) (proved synthetically in his 1829–1830 Kazan memoirs) and verifies
  consistency analytically. In Lean we construct the hyperboloid model
  $\mathbb{H}^2 = \{(x, y, t) \in \mathbb{R}^3 \mid t^2 - x^2 - y^2 = 1,\, t > 0\}$ with Minkowski
  bilinear form $\langle u, v\rangle_M = u_x v_x + u_y v_y - u_t v_t$ and distance
  $d(u, v) = \operatorname{arcosh}(-\langle u, v\rangle_M)$, proving every metric axiom and
  deriving all of Lobachevsky's trigonometric equations (1.)–(13.) as theorems in this model.
  This simultaneously establishes the absolute consistency of Lobachevsky's system relative to
  $\mathbb{R}$.
- **Notation.** Lobachevsky's primed angle $a'$ is formalized as `angleOfParallelism a` ($\Pi(a)$).
  For an oblique triangle, Lobachevsky writes sides $a, b, c$ and opposite angles $A, B, C$; in
  Lean `HypTriangle` has vertices `A, B, C : H2Point`, side lengths `sideA, sideB, sideC`, and
  interior angles `angleA, angleB, angleC`. For right triangles (`angleC = π / 2`), `sideA`,
  `sideB`, `sideC` correspond to Lobachevsky's $p, q, r$ and `angleA`, `angleB` to $P, Q$.
- **Euclidean infinitesimal limit (Eq. (15.), p. 302).** Lobachevsky treats small sides via
  first-order approximations $\sin a' \approx 1 - \tfrac{1}{2}a^2$, $\cos a' \approx a$. We
  formalize this rigorously as the limit $k \to \infty$ of the rescaled third side
  $k\operatorname{arcosh}(\cosh(a/k)\cosh(b/k) - \sinh(a/k)\sinh(b/k)\cos\gamma) \to \sqrt{a^2 + b^2 - 2ab\cos\gamma}$,
  and similarly prove exact $r \to 0^+$ (resp. $c \to 0^+$) asymptotic limits for the circle area,
  ball volume, and right circular cone volume.
- **What is not formalized.** The definite integral evaluations in the final third of the paper
  (Eqs. (46.)–(52.), pp. 313–320, involving logarithmic/Clausen integrals and ideal pyramids) are
  translated in full in `translation.md` but are not formalized in Lean.

## Remarks on the text

- **Missing figures plate.** The text refers to Figs. 1–8 (e.g. Fig. 1 and Fig. 2 on p. 297,
  Fig. 3 on p. 303, Fig. 4 on p. 304, Fig. 5 on p. 309 and p. 318, Fig. 7 on p. 312, Fig. 8 on
  p. 317; Fig. 6 is never referenced in the text). In Crelle's Journal, figures were printed on
  separate fold-out plates at the end of the volume, which are not bundled with the GDZ article
  PDF extract.
- **Spelling and notation conventions.** The original French prints `Lobatschewsky`, `Cazan`,
  `hypothénuse`, `tems`, `démicirconférence`, `tang` for $\tan$, `log` for the natural logarithm
  $\ln$, and writes powers of trigonometric functions as $\sin a'^2$, $\cos\tfrac{1}{2}A^2$,
  meaning $(\sin a')^2$, $(\cos\tfrac{1}{2}A)^2$. In the translation we modernize exponent placement
  to $\sin^2 a'$, $\cos^2\tfrac{1}{2}A$ where unambiguous while preserving all variable names and
  equation numbers.
- **Perimeter $s$ on p. 301.** Note that Lobachevsky sets $s = a + b + c$ (the full perimeter,
  not the semiperimeter), so the factors in his half-angle formulas are $e^s - 1$, $e^{s-2a} - 1$,
  $e^{s-2b} - 1$, $e^{s-2c} - 1$.

## Errata in the original

A careful line-by-line check of the 1837 Crelle's Journal scan revealed the following misprints
and slips (preserved and flagged in `translation.md`):

- **p. 296:** `caclulée` for *calculée*; `continerons` for *continuerons*; `sensées` for *censées*.
- **p. 298:** In the expression derived from (11.), $\cos b' = \frac{\cos c'}{\cos B \sin A \sin c' + \cos A}$
  prints $\cos B$ instead of $\cot B$ (corrected two lines below); the next line prints
  `l'équation (II.)` (Roman numeral II) for `(11.)`.
- **p. 299:** In introducing (14.), the prose writes "put $a'\sqrt{-1}, b'\sqrt{-1}, c'\sqrt{-1}$
  in place of $a', b', c'$"; geometrically it is the unprimed hyperbolic side lengths $a, b, c$
  that are replaced by $a\sqrt{-1}, b\sqrt{-1}, c\sqrt{-1}$ so that $\sin a' = 1/\cosh a$,
  $\cos a' = \tanh a$, $\cot a' = \sinh a$ become $1/\cos a$, $\sqrt{-1}\tan a$, $\sqrt{-1}\sin a$
  (and the resulting spherical side lengths are still printed $a', b', c'$ in (14.)).
- **p. 300:** Bottom line prints `Supposons que b ≧ 0` instead of $b \geqq c$ (needed for
  $\beta \geqq \gamma$ on p. 301).
- **p. 301:**
  - The second display prints $\frac{1}{\gamma} - \frac{1}{\beta(\gamma+\delta)}$ instead of
    $\frac{1}{\gamma} - \frac{1}{\beta(1+\delta)}$.
  - The display for $\sin\tfrac{1}{2}A\sin\tfrac{1}{2}B$ omits the factor $e^{c - \frac{1}{2}s}$
    (which Lobachevsky includes in the subsequent subtraction for $\cos\tfrac{1}{2}(A+B)$).
  - The display for $\cos\tfrac{1}{2}(A+B+C)$ prints $\frac{(1 + e^{-a})(1 + e^{-b})}{e^c + 1}$
    with plus signs instead of $\frac{(1 - e^{-a})(1 - e^{-b})}{e^c + 1}$; the final square-root
    formula immediately below is exact.
- **p. 302:** The second line of (15.) prints $a^2 = b^2 + c^2 - 2bc\cos A = 0$ (an extraneous
  `= 0`, crossed out in ink in the Göttingen library copy).
- **p. 303:** Bottom line cites equations `(16.)` and `(19.)` (or `(18.)` and `(20.)`, overwritten
  in ink on the scan) where `(17.)` and `(21.)` are meant.
- **p. 305:**
  - Line 10 states that the area of a polygon equals the product of $\tfrac{1}{2}\pi$ by the
    number of its sides minus the sum of its angles. This holds for a quadrilateral
    ($4 \cdot \tfrac{1}{2}\pi = 2\pi = (4 - 2)\pi$) but for a general $n$-gon the Euclidean
    angle sum is $(n - 2)\pi$, not $\tfrac{n}{2}\pi$.
  - The final double integral prints $\sin x'^2 \sin y'^2$ instead of $\sin x' \sin y'^2$
    (likewise $\sin\xi'^2\sin\eta'^2$ on p. 306, line 8, corrected to $\sin\xi'\sin\eta'^2$ on
    line 9).
- **p. 306:** Missing primes on $y$ (line 10) and on $\xi, y$ (last line); line 11 prints
  $+ C\xi$ (or $+ C,$) where a constant of integration is meant.
- **p. 307:** Three consecutive displays print $\sin y'^2$ in the denominator of the radical
  $\sqrt{\frac{\sin^2 x'}{\sin^2 y'} - 1}$ instead of $\sin^2 r'$.
- **p. 309:** Differentiating the ball volume cites `l'expression (30.)` instead of `(35.)`.
- **p. 310:** Eq. (39.) prints $\log\cot\tfrac{1}{2}r$ without the prime on $r'$; the last display
  prints $-\sin h'$ in the denominator of the logarithm instead of $-\cos h'$ (correct on p. 311).
- **p. 313:** The penultimate cone volume before "La comparaison" prints
  $P = \tfrac{1}{4}\pi r\left(r\frac{\cos h'}{\cos r'} - 1\right)$ where
  $P = \tfrac{1}{4}\pi\left(r\frac{\cos h'}{\cos r'} - h\right)$ is used in the comparison
  immediately following; the preceding display also reverses the sign of $\cos r' - \cos h'$.
- **p. 317:** Line 6 prints `l'angle entre 0 et y` instead of `c` and `y`.
- **p. 318:** Line 19 cites `(Fig. 5.)` for the trirectangular quadrilateral $y, x, \xi, \eta$
  introduced as `(Fig. 3.)` on p. 303.
- **p. 319:** Line 15 prints $u = \tfrac{1}{2}\pi - \tfrac{1}{2}\xi$ without the prime on $\xi'$.

## To check

- **Translation review.** Draft English translation of all 26 pages (`[p. 295]`–`[p. 320]`) has
  not yet been checked by a second reader against the French scan.
- **Figures plate.** Locate the fold-out plate of Figs. 1–8 in GDZ volume 17 (`PPN243919689_0017`)
  to confirm the labeling of Fig. 6 (unreferenced in the text) and Fig. 5 vs. Fig. 3 on p. 318.
- **Sign/algebra checks on pp. 314–320.** The definite-integral identities on pp. 314–320 (Eqs.
  (46.)–(52.) and the unnumbered integrals on pp. 316, 318–320) have been transcribed faithfully
  from the scan, and several were spot-checked, but a full independent verification (or Lean
  formalization) of every late integral remains open.
- **Existing English translations.** No full published English translation of the 1837 Crelle
  paper was identified (G. B. Halsted translated Lobachevsky's 1840 *Geometrische Untersuchungen*,
  not the 1837 French memoir); this should be verified in the historical bibliography.
