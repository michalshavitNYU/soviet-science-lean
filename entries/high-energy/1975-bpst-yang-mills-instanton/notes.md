## Background

In their classic three-page 1975 *Physics Letters B* note, A. A. Belavin and A. M. Polyakov
(Landau Institute for Theoretical Physics, Chernogolovka) together with A. S. Schwartz and
Yu. S. Tyupkin (Moscow Engineering Physics Institute) discovered localized, finite-action
classical solutions of the four-dimensional Euclidean $SU(2)$ Yang–Mills field equations.
Originally dubbed **pseudoparticles**—and soon renamed **instantons** by G. 't Hooft—these
configurations represent quantum tunneling transitions between topologically distinct Yang–Mills
vacua indexed by the winding number $\pi_3(SU(2)) \cong \mathbb{Z}$.

The BPST discovery transformed both quantum field theory and four-dimensional differential
geometry:

- In **gauge theory and QCD**, instantons revealed the $\theta$-vacuum structure of non-Abelian
  gauge theories, mediated baryon-number violation and the resolution of the $U(1)_A$ problem
  ('t Hooft, 1976; Callan–Dashen–Gross, 1976; Jackiw–Rebbi, 1976), and inaugurated
  non-perturbative semiclassical Yang–Mills physics.
- In **mathematics**, the self-dual Yang–Mills equations $*F = F$ and the ADHM classification of
  their moduli spaces (Atiyah–Drinfeld–Hitchin–Manin, 1978) led directly to Donaldson's
  invariants of smooth 4-manifolds and modern gauge-theoretic topology.

Because the 1975 paper is still in copyright, this entry hosts no scan or full text; it provides
mathematical notes and a complete, axiom-clean Lean 4 formalization of the BPST Bogomolny bound,
the Bianchi-identity reduction from self-duality to the full nonlinear Yang–Mills equations, and
the explicit 5-parameter BPST 1-instanton (and companion 1-anti-instanton) with exact action
$S_{\mathrm{YM}} = 8\pi^2$ and exact topological charge $Q = \pm 1$.

## Mathematical summary

### 1. 4D Levi-Civita tensor and 't Hooft symbols $\eta^a_{\mu\nu}$, $\bar\eta^a_{\mu\nu}$

Work on 4D Euclidean space $\mathbb{R}^4$ with coordinates $x = (x_0, x_1, x_2, x_3)$ and represent
the Lie algebra $\mathfrak{su}(2)$ by $\mathbb{R}^3$ equipped with the Euclidean inner product
$u \cdot v = \sum_{a=0}^2 u_a v_a$ and cross-product bracket
$(u \times v)_a = \sum_{b,c} \varepsilon_{abc} u_b v_c$ (matching generators
$[T_a, T_b] = \varepsilon_{abc} T_c$).

Let $\varepsilon_{\mu\nu\rho\sigma}$ be the totally antisymmetric 4D Levi-Civita tensor with
$\varepsilon_{0123} = +1$. The self-dual and anti-self-dual **'t Hooft symbols**
$\eta^a_{\mu\nu}$ and $\bar\eta^a_{\mu\nu}$ ($a \in \{0,1,2\}$, $\mu,\nu \in \{0,1,2,3\}$) are
defined by
$$\eta^a_{ij} = \bar\eta^a_{ij} = \varepsilon_{aij}, \qquad
  \eta^a_{i3} = -\eta^a_{3i} = \delta_{ai}, \qquad
  \bar\eta^a_{i3} = -\bar\eta^a_{3i} = -\delta_{ai}, \qquad
  \eta^a_{33} = \bar\eta^a_{33} = 0$$
for $i, j \in \{0,1,2\}$. They realize the splitting
$\mathfrak{so}(4) \cong \mathfrak{su}(2)_L \oplus \mathfrak{su}(2)_R$ and satisfy the exact
algebraic identities:

1. **Self-duality and anti-self-duality:**
   $$\frac{1}{2}\sum_{\rho,\sigma} \varepsilon_{\mu\nu\rho\sigma} \eta^a_{\rho\sigma} = \eta^a_{\mu\nu}, \qquad
     \frac{1}{2}\sum_{\rho,\sigma} \varepsilon_{\mu\nu\rho\sigma} \bar\eta^a_{\rho\sigma} = -\bar\eta^a_{\mu\nu}.$$
2. **Color contractions:**
   $$\sum_{a=0}^2 \eta^a_{\mu\nu} \eta^a_{\rho\sigma} = \delta_{\mu\rho}\delta_{\nu\sigma} - \delta_{\mu\sigma}\delta_{\nu\rho} + \varepsilon_{\mu\nu\rho\sigma}, \qquad
     \sum_{a=0}^2 \bar\eta^a_{\mu\nu} \bar\eta^a_{\rho\sigma} = \delta_{\mu\rho}\delta_{\nu\sigma} - \delta_{\mu\sigma}\delta_{\nu\rho} - \varepsilon_{\mu\nu\rho\sigma}.$$
3. **$SU(2)$ commutator identities (identical for $\eta$ and $\bar\eta$):**
   $$\sum_{b,c} \varepsilon_{abc} \eta^b_{\mu\kappa} \eta^c_{\nu\tau}
     = \delta_{\mu\nu}\eta^a_{\kappa\tau} - \delta_{\mu\tau}\eta^a_{\kappa\nu}
       - \delta_{\kappa\nu}\eta^a_{\mu\tau} + \delta_{\kappa\tau}\eta^a_{\mu\nu},$$
   with contraction $\sum_{\mu,b,c} \varepsilon_{abc}\eta^b_{\mu\kappa}\eta^c_{\mu\nu} = 2\eta^a_{\kappa\nu}$,
   and Frobenius norm squared $\sum_{a,\mu,\nu} (\eta^a_{\mu\nu})^2 = \sum_{a,\mu,\nu} (\bar\eta^a_{\mu\nu})^2 = 12$.

### 2. Hodge dual, action, topological charge, and the BPST Bogomolny bound (1975, Eqs. (2)–(5))

For any antisymmetric $\mathfrak{su}(2)$-valued 2-form $F_{\mu\nu} = -F_{\nu\mu}$, define its
4D Euclidean Hodge dual $(*F)^a_{\mu\nu} = \frac{1}{2}\sum_{\rho,\sigma}\varepsilon_{\mu\nu\rho\sigma} F^a_{\rho\sigma}$.
From the double contraction $\sum_{\rho,\sigma}\varepsilon_{\mu\nu\rho\sigma}\varepsilon_{\rho\sigma\alpha\beta} = 2(\delta_{\mu\alpha}\delta_{\nu\beta} - \delta_{\mu\beta}\delta_{\nu\alpha})$ and pair symmetry $\varepsilon_{\rho\sigma\mu\nu} = \varepsilon_{\mu\nu\rho\sigma}$, the Hodge star is a symmetric involution ($**F = F$) and an $L^2$ isometry:
$$\sum_{\mu,\nu} (*F)_{\mu\nu} \cdot (*F)_{\mu\nu} = \sum_{\mu,\nu} F_{\mu\nu} \cdot F_{\mu\nu}.$$

Defining the Euclidean Yang–Mills action density and Pontryagin density
$$\mathcal{L}_{\mathrm{YM}}(F) = \frac{1}{4}\sum_{\mu,\nu} F_{\mu\nu} \cdot F_{\mu\nu}, \qquad
  q(F) = \frac{1}{4}\sum_{\mu,\nu} F_{\mu\nu} \cdot (*F)_{\mu\nu},$$
with global action $S_{\mathrm{YM}}[F] = \int_{\mathbb{R}^4} \mathcal{L}_{\mathrm{YM}}(F(x))\,dx$
and Pontryagin topological charge $Q[F] = \frac{1}{8\pi^2} \int_{\mathbb{R}^4} q(F(x))\,dx = \frac{1}{32\pi^2}\int_{\mathbb{R}^4} F^a_{\mu\nu}(*F)^a_{\mu\nu}\,dx$, expanding
$\|F \mp *F\|^2$ yields the exact **BPST Bogomolny identities**:
$$\mathcal{L}_{\mathrm{YM}}(F)
  = \frac{1}{8}\sum_{\mu,\nu} \bigl\|F_{\mu\nu} \mp (*F)_{\mu\nu}\bigr\|^2 \pm q(F).$$
Consequently, $|q(F)| \le \mathcal{L}_{\mathrm{YM}}(F)$ pointwise, with equality
$\mathcal{L}_{\mathrm{YM}}(F) = q(F) \iff *F = F$ (self-dual) and
$\mathcal{L}_{\mathrm{YM}}(F) = -q(F) \iff *F = -F$ (anti-self-dual). Integrating over $\mathbb{R}^4$
gives the **BPST Bogomolny action bound**:
$$S_{\mathrm{YM}}[F] \ge 8\pi^2\,|Q[F]|,$$
with equality (for continuous finite-action fields) if and only if $F$ is everywhere self-dual
($Q \ge 0$) or everywhere anti-self-dual ($Q \le 0$).

### 3. Bianchi identity and self-duality $\implies$ nonlinear Yang–Mills equations (1975, §1)

For a $C^2$ $SU(2)$ gauge potential $A_\mu : \mathbb{R}^4 \to \mathbb{R}^3$ with curvature
$F_{\mu\nu} = \partial_\mu A_\nu - \partial_\nu A_\mu + A_\mu \times A_\nu$ and adjoint covariant
derivative $D_\mu T = \partial_\mu T + A_\mu \times T$, Schwarz symmetry of mixed second partial
derivatives and the cross-product Jacobi identity yield the **differential Bianchi identity**:
$$D_\rho F_{\mu\nu} + D_\mu F_{\nu\rho} + D_\nu F_{\rho\mu} = 0.$$
Contracting with $\frac{1}{2}\varepsilon_{\mu\nu\rho\sigma}$ and using cyclic invariance of
$\varepsilon$ in $(\mu,\rho,\sigma)$ gives the **dual Bianchi identity**
$$\sum_{\mu=0}^3 D_\mu (*F)_{\mu\nu} = 0.$$
Therefore, every $C^2$ self-dual ($*F = F$) or anti-self-dual ($*F = -F$) connection automatically
solves the full second-order nonlinear Yang–Mills field equations $\sum_\mu D_\mu F_{\mu\nu} = 0$.

### 4. The explicit BPST 1-instanton and 1-anti-instanton (1975, Eqs. (12)–(14))

For any scale $\rho \neq 0$ and center $x_0 \in \mathbb{R}^4$ (setting $y = x - x_0$), the
regular-gauge **BPST 1-instanton potential** is
$$A_\mu^a(x) = \frac{2 \sum_\nu \eta^a_{\mu\nu} y_\nu}{\|y\|^2 + \rho^2}.$$
It satisfies the Lorenz (Landau) gauge condition $\sum_\mu \partial_\mu A_\mu = 0$. Using the
't Hooft commutator identity $\sum_{b,c}\varepsilon_{abc}\eta^b_{\mu\kappa}\eta^c_{\nu\tau}$, all
cross-terms between $\partial_\mu A_\nu - \partial_\nu A_\mu$ and $A_\mu \times A_\nu$ cancel
identically, yielding the exact closed-form curvature:
$$F_{\mu\nu}^a(x) = -\frac{4\rho^2\,\eta^a_{\mu\nu}}{(\|y\|^2 + \rho^2)^2}.$$
Hence:
1. $*F = F$ everywhere (from self-duality of $\eta$);
2. $\sum_\mu D_\mu F_{\mu\nu} = 0$ everywhere (full nonlinear Yang–Mills equations);
3. $\mathcal{L}_{\mathrm{YM}}(F(x)) = q(F(x)) = \frac{48\rho^4}{(\|y\|^2 + \rho^2)^4}$ (since
   $\sum_{a,\mu,\nu}(\eta^a_{\mu\nu})^2 = 12$);
4. Splitting $\mathbb{R}^4 \cong \mathbb{R}^2 \times \mathbb{R}^2$ via Fubini's theorem and 2D
   polar coordinates gives the exact 4D Lebesgue integral
   $$\int_{\mathbb{R}^4} \frac{dx}{(\|x\|^2 + a)^4} = \frac{\pi^2}{6 a^2} \qquad (a > 0),$$
   whence for every center $x_0 \in \mathbb{R}^4$ and every scale $\rho \neq 0$,
   $$S_{\mathrm{YM}} = 48\rho^4 \cdot \frac{\pi^2}{6\rho^4} = 8\pi^2, \qquad Q = 1.$$

Replacing $\eta^a_{\mu\nu}$ with $\bar\eta^a_{\mu\nu}$ gives the companion **BPST
1-anti-instanton** with curvature $\bar{F}^a_{\mu\nu}(x) = -4\rho^2 \bar\eta^a_{\mu\nu} / (\|x\|^2 + \rho^2)^2$,
anti-self-duality $*\bar{F} = -\bar{F}$, $\sum_\mu D_\mu \bar{F}_{\mu\nu} = 0$, $S_{\mathrm{YM}} = 8\pi^2$,
and $Q = -1$.

## What the Lean file proves

| Result | Lean declaration | Status |
|---|---|---|
| `𝔰𝔲(2)` cross-product Jacobi identity & 4D Levi-Civita double contraction | `cross3_jacobi`, `leviCivita4_0123`, `leviCivita4_double_contract` | proved |
| 't Hooft self-duality, anti-self-duality, color contraction & commutator laws | `eta_selfDual`, `etaBar_antiSelfDual`, `eta_contract_color`, `eta_cross_identity`, `eta_sum_sq` | proved |
| Hodge dual involution `**F = F` & `L²` isometry | `hodgeDual_involutive`, `hodgeDual_normSq` | proved |
| Pointwise BPST Bogomolny identities, bound & saturation equivalences | `bpst_bogomolny_identity`, `bpst_bogomolny_identity_anti`, `bpst_density_bound`, `bpst_density_eq_topDensity_iff`, `bpst_density_eq_neg_topDensity_iff` | proved |
| Global BPST Bogomolny action bound `8π² |Q| ≤ S_YM` & saturation equivalences | `bpst_action_bound`, `bpst_action_eq_iff_selfDual`, `bpst_action_eq_iff_antiSelfDual` | proved |
| Differential & dual Bianchi identities for any `C²` `SU(2)` connection | `yangMills_bianchi_identity`, `yangMills_dual_bianchi` | proved |
| Self-duality & anti-self-duality imply full nonlinear Yang–Mills equations | `selfDual_implies_yangMills`, `antiSelfDual_implies_yangMills` | proved |
| BPST 1-instanton Lorenz gauge, exact curvature, self-duality & YM equations | `bpst_instanton_lorenz_gauge`, `bpst_instanton_curvature`, `bpst_instanton_selfDual`, `bpst_instanton_solves_yangMills` | proved |
| BPST 1-instanton exact densities & 4D profile integral `π² / (6 a²)` | `bpst_instanton_ymDensity`, `bpst_instanton_topDensity`, `integral_bpst_profile` | proved |
| BPST 1-instanton exact action `S_YM = 8π²`, charge `Q = 1` & 5-parameter moduli invariance | `bpst_instanton_action`, `bpst_instanton_topologicalCharge`, `bpst_instanton_saturates_bogomolny`, `bpst_instanton_at_action`, `bpst_instanton_at_topologicalCharge` | proved |
| BPST 1-anti-instanton curvature, anti-self-duality, YM equations, `S_YM = 8π²`, `Q = -1` | `bpst_antiInstanton_curvature`, `bpst_antiInstanton_antiSelfDual`, `bpst_antiInstanton_solves_yangMills`, `bpst_antiInstanton_action`, `bpst_antiInstanton_topologicalCharge` | proved |

## How the formal statements match the paper

- **Genuine partial differentiation on $\mathbb{R}^4$:** Rather than axiomatizing derivatives
  abstractly, Part 3 defines coordinate partial derivatives `partialDeriv` directly via Mathlib's
  `deriv` along coordinate lines `Function.update x μ t`, and Part 4 computes the exact non-Abelian
  curvature $F_{\mu\nu} = \partial_\mu A_\nu - \partial_\nu A_\mu + A_\mu \times A_\nu$ and full
  nonlinear Yang–Mills field equations $\sum_\mu D_\mu F_{\mu\nu} = 0$ of the BPST gauge potential
  from genuine `HasDerivAt` witnesses.
- **Regular-gauge vs. singular-gauge form:** The 1975 BPST paper introduces the instanton in the
  regular (smooth at $x = 0$) gauge $A_\mu(x) = \frac{r^2}{r^2 + \rho^2} g^{-1} \partial_\mu g$,
  which in the $\mathfrak{su}(2) \cong \mathbb{R}^3$ basis with 't Hooft symbols takes the exact
  rational form $A_\mu^a(x) = 2 \sum_\nu \eta^a_{\mu\nu} x_\nu / (\|x\|^2 + \rho^2)$ formalized
  here (automatically smooth on all of $\mathbb{R}^4$ and in Lorenz gauge $\partial_\mu A_\mu = 0$).
- **Rigorous 4D Lebesgue integration:** The exact action $S_{\mathrm{YM}} = 8\pi^2$ and topological
  charge $Q = \pm 1$ are proved with respect to the genuine 4-dimensional Lebesgue measure on
  `Fin 4 → ℝ` via a measure-preserving equivalence `(Fin 4 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ)`, Fubini's
  theorem (`MeasureTheory.integral_prod`), an AM–GM domination proof of 4D integrability, and
  Mathlib's 2D polar coordinate theorem (`integral_comp_polarCoord_symm`).
