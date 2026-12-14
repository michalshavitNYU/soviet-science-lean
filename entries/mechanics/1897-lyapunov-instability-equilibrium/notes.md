## Background

Aleksandr Mikhailovich Lyapunov (1857–1918) presented his landmark stability theory in his 1892
doctoral dissertation *Общая задача об устойчивости движения* (*The General Problem of the
Stability of Motion*, Kharkov, 1892; later translated into French by É. Davaux in *Annales de la
Faculté des Sciences de Toulouse* in 1907). Because the 1892 Russian monograph was not yet widely
accessible in Western Europe, Lyapunov published this concise 14-page French note in Liouville's
*Journal de Mathématiques Pures et Appliquées* (1897) to make the core instability theorems and
their application to the converse of the Lagrange–Dirichlet theorem accessible to French readers.

By the Lagrange–Dirichlet theorem (Lagrange 1788, proved rigorously by Dirichlet 1846), an
equilibrium of a conservative holonomic mechanical system is stable if the force function
(*fonction de forces*, i.e., negative potential energy $U = -\Pi$) has a strict local maximum
there. Whether the absence of a maximum always implies instability—the converse of the
Lagrange–Dirichlet theorem—had been widely asserted in 19th-century mechanics textbooks without
rigorous proof. Lyapunov (1897) proves two fundamental partial converses and closes on p. 94 with
the famous question: *Mais pourra-t-on le démontrer en général?*

Historically, Painlevé (1904) soon constructed a $C^\infty$ (non-analytic) counterexample in one
degree of freedom ($U(q) = e^{-1/q^2}\cos(1/q)$) that is stable despite not having a maximum,
showing that analyticity (which Lyapunov explicitly assumed in §2–§3) is essential. For analytic
potentials, N. G. Chetaev (1930, 1938) extended Lyapunov's direct method to prove instability
whenever the lowest-order homogeneous term $U_m$ ($m \ge 2$) can take positive values (even when
it is not positive definite), and V. P. Palamodov (1977) proved the full analytic converse in
$n = 2$ degrees of freedom. In $n \ge 3$ degrees of freedom, Lyapunov's 1897 open question for
general analytic force functions remains open to this day.

## What the paper does

The paper is organized into seven short sections:

1. **Section 1 [p. 81]** frames the problem: the Lagrange–Dirichlet stability theorem for a
   maximum of the force function $U$, and Lyapunov's prior results in his 1888 Kharkov memoir and
   1892 dissertation.
2. **Section 2 [pp. 82–86]** considers an analytic autonomous system $\dot{x} = P x + R(x)$
   (eq. (1)) with $R$ of order $\ge 2$, defines Lyapunov stability and instability in terms of
   coordinate-wise bounds $|x_i| < l$ and boundary attainment $|x_i| = l$, and proves the
   **Linearization Instability Theorem**: if the determining equation $\det(P - \lambda I) = 0$
   (eq. (2)) has a root with positive real part, then $x = 0$ is unstable. The proof in §2 treats
   the case of a positive real root $\lambda$ via a one-parameter Poincaré–Lyapunov asymptotic
   solution $x_i(t) = f_i(\alpha e^{\lambda t})$, which starts arbitrarily close to $0$ at $t=0$
   yet attains the fixed nonzero value $f(h)$ at $t = \frac{1}{\lambda}\log\frac{h}{\alpha}$.
   Footnote (¹) [pp. 83–84] clarifies priority with respect to Poincaré's 1879 thesis.
3. **Section 3 [pp. 86–88]** applies §2 to a holonomic conservative mechanical system with
   time-independent constraints, positive definite kinetic energy at equilibrium, and analytic
   force function $U = U_2 + U_3 + U_4 + \dots$. If the quadratic form $U_2$ can take positive
   values (**Case 1°**), the theory of small oscillations gives a positive real root of the
   determining equation, hence instability of $(q, q') = (0, 0)$. Lyapunov further notes [p. 88]
   that by conservation of energy (*équation des forces vives*), instability cannot occur in the
   velocities $q'$ without occurring in the coordinates $q$ alone.
4. **Section 4 [pp. 88–91]** introduces Lyapunov's **Second (Direct) Method**, defines functions
   *of constant sign* (semidefinite) and *definite* functions on a small cube $|x_i| \le l$
   (eq. (6)), and establishes two general instability criteria:
   - **First Proposition [pp. 89–91]** (proved in full): if $V' = dV/dt$ is definite and
     $V V' > 0$ can be satisfied arbitrarily close to $0$, then $x = 0$ is unstable.
   - **Second Proposition [p. 91]**: if $dV/dt = \lambda V + W$ with $\lambda > 0$, $W$ of
     constant sign, and $V$ capable of taking the sign of $W$ arbitrarily close to $0$, then
     $x = 0$ is unstable.
5. **Section 5 [pp. 91–92]** reproves the Linearization Instability Theorem of §2 using the
   Second Proposition of §4, by constructing a quadratic form $V$ solving
   $\sum_i (Px)_i \frac{\partial V}{\partial x_i} = \lambda V + U$ for a positive definite
   quadratic form $U$ and sufficiently small $\lambda > 0$ avoiding $\lambda_i + \lambda_j$.
6. **Section 6 [pp. 92–93]** decomposes the kinetic energy (*demi-force vive*) as
   $T = T_0(q') + T_1(q, q')$ with $T_0$ constant positive definite and
   $T_1 = \sum_{i,j} Q_{ij}(q) q'_i q'_j$ ($Q_{ij}(0) = 0$), and introduces the auxiliary function
   $$V = q_1 \frac{\partial T}{\partial q'_1} + \dots + q_n \frac{\partial T}{\partial q'_n}.$$
   Using the Euler–Lagrange equations and Euler's homogeneous function theorem, Lyapunov computes
   $$\frac{dV}{dt} = 2T + \sum_{i=1}^n q_i \frac{\partial T_1}{\partial q_i} + 2 U_2 + 3 U_3 + 4 U_4 + \dots.$$
   When $U_2 = \dots = U_{2m-1} = 0$ and $U_{2m}$ is positive definite (**Case 2°**, so $U$ has a
   strict local minimum recognized by its lowest-order terms), $dV/dt$ is positive definite in
   $(q, q')$ near $0$, while $V$ can become positive arbitrarily close to $0$; the First
   Proposition of §4 immediately yields instability.
7. **Section 7 [pp. 93–94]** summarizes Cases 1° and 2° and poses the general open problem.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| §2: Unstable $\implies$ not stable | `unstable_not_stable` | proved |
| §1 benchmark: Lyapunov's direct stability theorem | `lyapunov_stability_theorem` | proved |
| §1 benchmark: Dirichlet–Lagrange stability theorem | `dirichlet_lagrange_stability` | proved |
| §4, First Proposition (pp. 89–90): finite-time boundary exit | `lyapunov_first_instability_exit` | proved |
| §4, First Proposition (pp. 89–91): sign-symmetric instability theorem | `lyapunov_first_instability_theorem` | proved |
| §4, Second Proposition (p. 91): finite-time boundary exit | `lyapunov_second_instability_exit` | proved |
| §4, Second Proposition (p. 91): sign-symmetric instability theorem | `lyapunov_second_instability_theorem` | proved |
| §2 (pp. 85–86): instability from asymptotic solution $f(\alpha e^{\lambda t})$ | `instability_of_asymptotic_solution` | proved |
| §5 (p. 91): existence of symmetric $B$ solving $P^T B + B P - \lambda B = I$ | `exists_lyapunov_quadratic_form` | proved |
| §5 (pp. 91–92): positivity of $x^T B x$ for complex/real eigenvalue with $\operatorname{Re}(\mu) > 0$ | `lyapunov_quadratic_form_pos_of_complex_eigenvalue` | proved |
| §2 & §5 (pp. 83, 91–92): Linearization Instability Theorem | `linearization_instability_exit` | proved |
| §3 (pp. 87–88): positive real eigenvalue of small oscillations when $U_2$ can be positive | `exists_pos_eigenvalue_of_U2_pos` | proved |
| §3, Case 1° (p. 87): instability of mechanical equilibrium when $U_2$ can be positive | `lyapunov_1897_section3_instability` | proved |
| §3 (p. 88): energy conservation implies instability in coordinates $q$ alone | `coordinate_instability_of_phase_instability` | proved |
| §6 (p. 93): Euler's homogeneous function theorem | `euler_homogeneous_function_theorem` | proved |
| §3 & §6: conservation of energy $T(q, q') - U(q) = h$ (Riemannian metric) | `RiemannianKinetic.lagrangian_energy_conserved` | proved |
| §6 (p. 93): exact orbital derivative of $V = \sum q_i \partial T/\partial q'_i$ | `RiemannianKinetic.lyapunov_V_hasDerivAt` | proved |
| §6 companion: energy-surface derivative identity for $V$ | `RiemannianKinetic.lyapunov_V_energy_identity` | proved |
| §6, Case 2° (pp. 92–93): instability when $U = U_{2m} + R$ with $U_{2m}$ positive definite | `RiemannianKinetic.lyapunov_1897_section6_instability` | proved |
| §6 companion: instability for homogeneous $U_m$ ($m \ge 2$) taking any positive value (Riemannian metric) | `RiemannianKinetic.instability_homogeneous_riemannian` | proved |
| §6 companion: instability for homogeneous $U_m$ ($m \ge 2$) taking any positive value (Euclidean metric) | `instability_homogeneous_constant_metric` | proved |

### How the formal statements match the paper

- **State space and cubes.** On `ι → ℝ` (for a finite nonempty index type `ι`), Mathlib's
  `Pi.normedAddCommGroup` equips `ι → ℝ` with the $\ell_\infty$ norm `‖x‖ = sup_i |x i|`. Thus
  `‖x‖ < l` matches Lyapunov's $|x_1| < l, \dots, |x_n| < l$ (p. 82) literally, and
  `Metric.closedBall 0 l` is literally his compact cube (6), $|x_1| \le l, \dots, |x_n| \le l$
  (p. 90). For mechanical phase space $(q, q')$, we use `ι = Fin n ⊕ Fin n`, where `Sum.inl`
  indexes coordinates $q_i$ and `Sum.inr` indexes velocities $q'_i$.
- **Regularity and finite-time exit.** Lyapunov assumes analyticity (holomorphy) of $X_i$, $U$,
  and $T$ in §§2–3 and §6; our formalization requires only the exact $C^1$ / $o(\|x\|)$ /
  $o(\|q\|^{2m})$ regularity actually used in the proofs (which is strictly more general than
  holomorphy). Because general nonlinear ODEs may blow up in finite time after leaving the ball
  $\|x\| \le l$, the core theorems (`lyapunov_first_instability_exit`,
  `lyapunov_second_instability_exit`, `linearization_instability_exit`,
  `lyapunov_1897_section3_instability`, `lyapunov_1897_section6_instability`, and the
  homogeneous-potential theorems) are proved in their sharpest trajectory-exit form—requiring no
  global existence assumption—and `lyapunov_first_instability_theorem` and
  `lyapunov_second_instability_theorem` additionally package `IsLyapunovUnstable X` under a
  standard local-trajectory hypothesis.
- **Section 5 algebraic Lyapunov equation.** In `exists_lyapunov_quadratic_form`, we construct a
  symmetric matrix $B$ satisfying $P^T B + B P - \lambda B = I$ by noting that the linear operator
  $B \mapsto P^T B + B P$ on the finite-dimensional space of symmetric matrices has a monic
  characteristic polynomial and therefore finitely many real eigenvalues, so some
  $\lambda \in (0, 2\alpha)$ is not an eigenvalue and makes $B \mapsto P^T B + B P - \lambda B$
  bijective. For any real or complex eigenvalue $\alpha + i\beta$ of $P$ with $\alpha > 0$
  (encoded in real vectors $P u = \alpha u - \beta w$, $P w = \beta u + \alpha w$), the purely
  real quadratic identity $(2\alpha - \lambda)(u^T B u + w^T B w) = \|u\|_2^2 + \|w\|_2^2 > 0$
  immediately yields $u^T B u > 0$ or $w^T B w > 0$ (`lyapunov_quadratic_form_pos_of_complex_eigenvalue`).
  Note that Lyapunov states the condition $\operatorname{Re}(\lambda_i - \lambda) > 0$ on p. 91;
  since $\lambda > 0$, this implies $\lambda < \operatorname{Re}(\lambda_i) < 2\operatorname{Re}(\lambda_i)$,
  and our formalization uses the sharp bound $\lambda < 2\alpha$.
- **Section 3 positive real eigenvalue.** In `exists_pos_eigenvalue_of_U2_pos`, rather than
  invoking the full spectral theorem for matrix pencils, we maximize the quadratic form
  $q \mapsto q^T B q$ over the compact ellipsoid $\{q : q^T A q = 1\}$; first-order optimality at
  the maximizer $q_*$ yields $B q_* = \mu A q_*$ with $\mu > 0$, giving the positive real
  eigenvalue $\lambda = \sqrt{\mu} > 0$ and eigenvector $(q_*, \lambda q_*)$ of the linearized
  mechanical system $\begin{pmatrix} 0 & I \\ A^{-1}B & 0 \end{pmatrix}$.
- **Section 6 Riemannian kinetic energy and homogeneous-potential companions.** The structure
  `RiemannianKinetic n` captures Lyapunov's exact decomposition $T = T_0 + T_1$ with
  $T_0(v) = \frac{1}{2} v^T A_0 v$ positive definite and $T_1(q, v) = \frac{1}{2} v^T Q(q) v$
  symmetric $C^1$ with $Q(0) = 0$. Note that for a general force function $U = U_m + R$ where
  $U_m$ is *not* positive definite (merely takes a positive value), the naive auxiliary function
  $V = \sum q_i \partial T/\partial q'_i$ can have negative derivative even on the zero-energy
  surface $h = 0$ (for example, $U(x, y) = x^2 - y^3$ at $x = y^{3/2}, q' = 0$ gives
  $\dot{V} = -y^3 < 0$). That is why Lyapunov (1897) restricts §6 to positive definite $U_{2m}$
  (Case 2°) and treats indefinite $U_2$ via linearization (§3 and §5). When $R = 0$ (purely
  homogeneous $U = U_m$ of any degree $m \ge 2$ taking any positive value $U_m(q_*) > 0$), the
  energy-surface identity `lyapunov_V_energy_identity` on the negative-energy level
  $h = -\varepsilon^m U_m(q_*) < 0$ yields $\dot{V} \ge m(-h) > 0$ uniformly, giving the clean
  companion instability theorems `instability_homogeneous_riemannian` and
  `instability_homogeneous_constant_metric`.

## Remarks on the text

- **Force function vs. potential energy.** Following 19th-century French analytical mechanics
  (Lagrange, Jacobi, Poincaré), Lyapunov uses *fonction de forces* $U$ (the negative of modern
  potential energy $\Pi = -U$), so the Euler–Lagrange equations read
  $\frac{d}{dt}\frac{\partial T}{\partial q'_i} = \frac{\partial T}{\partial q_i} + \frac{\partial U}{\partial q_i}$,
  energy conservation is $T - U = h$, a stable equilibrium corresponds to a *maximum* of $U$, and
  Case 2° (§6) is a *minimum* of $U$ (a maximum of potential energy $\Pi$).
- **Vis viva (*force vive*) vs. half-vis viva (*demi-force vive*).** In §3 [p. 87], *force vive*
  denotes $2T$; in §6 [p. 92], Lyapunov explicitly writes *demi-force vive* for the kinetic energy
  $T = T_0 + T_1$.
- **Footnote (¹) [pp. 83–84].** Lyapunov candidly notes that he established the existence of
  asymptotic solutions in his 1888 Kharkov memoir without knowing Poincaré's 1879 doctoral thesis
  at the time.
- **Condition $\operatorname{Re}(\lambda_i - \lambda) > 0$ in §5 [p. 91].** Because $V$ is
  quadratic, $\operatorname{Re}(2\lambda_i - \lambda) > 0$ already suffices to force $V$ to take
  positive values; Lyapunov's condition $\operatorname{Re}(\lambda_i - \lambda) > 0$ is slightly
  stronger (for $\lambda > 0$) and therefore also sufficient.

## Errata in the original

- **Section 6 cross-reference [p. 92].** Line 4 of Section 6 prints *"En nous plaçant dans les
  suppositions du n° **5**"* ("Placing ourselves under the assumptions of no. 5"). This is a
  misprint for **n° 3**, where the mechanical system, constraints, force function $U$, and *force
  vive* are introduced (Section 5 deals with the quadratic Lyapunov function for linearizations).
- **Strict inequality on p. 90 (§4).** From $V' \geqq \mu$, Lyapunov deduces *"et par suite
  $V > V_0 + \mu t$"* (printed with strict `>` rather than `≧`). Integrating $V' \ge \mu$ yields
  $V \ge V_0 + \mu t$ (or strict `>` with any $0 < \mu' < \mu$), which equally contradicts the
  upper bound of $V$ on the compact cube (6).
- **Minor French typographical slip [p. 82].** *"seront supposés de constantes réelles"* is
  printed for *"des constantes réelles"*.

## To check

- **Second-reader review of `translation.md`** against the NUMDAM scan of pp. 81–94, especially
  confirming the misprint `n° 5` (for `n° 3`) on p. 92 (PDF page 13, line 4 of Section 6) and the
  strict inequality `V > V_0 + μt` on p. 90 (PDF page 11).
- **Existing English translations.** No standalone published English translation of this 1897
  French note was identified (though the 1892 Russian thesis was translated into English by
  A. T. Fuller in 1992); this should be double-checked before marking `existing_translations`
  definitive.
- **Bibliographic cross-references.** The citations to Lyapunov's 1888 Kharkov memoir (*Comm. Soc.
  Math. Kharkow*, 2e série, t. I, 1888) and 1892 monograph (*Le problème général de la stabilité
  du mouvement*, Kharkow, 1892) are transcribed as printed on p. 81.
