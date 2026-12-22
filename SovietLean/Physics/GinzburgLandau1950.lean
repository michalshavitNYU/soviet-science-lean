module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ginzburg & Landau (1950), *On the theory of superconductivity*

Entry: `entries/physics/1950-ginzburg-landau-superconductivity/`.

This module formalizes the mathematical core of V. L. Ginzburg and L. D. Landau's Nobel
Prize-winning 1950 paper («К теории сверхпроводимости», *ЖЭТФ* **20**, вып. 12, 1064–1082
(1950); English translation in D. ter Haar, ed., *Collected Papers of L. D. Landau*, Pergamon
Press, 1965, pp. 546–568):

1. **Homogeneous Ginzburg–Landau free energy & second-order phase transition (§1)**:
   - Complex order-parameter free energy density `F(ψ) = α |ψ|² + (β/2) |ψ|⁴`, with exact
     `U(1)` gauge invariance `F(e^{iθ} ψ) = F(ψ)`.
   - Normal phase (`α ≥ 0, β > 0`): `F(ψ) ≥ 0` with unique global minimizer `ψ = 0`.
   - Superconducting phase (`α < 0, β > 0`): global minimum `F_min = -α² / (2β)` attained on the
     degenerate `U(1)` circle `|ψ|² = -α / β` (spontaneous symmetry breaking).
   - Thermodynamic critical magnetic field `H_c = √(4π α² / β)` satisfying
     `-H_c² / (8π) = -α² / (2β)`.
   - Exact second-order phase transition for `α(T) = a (T - T_c)`: continuous free energy and
     entropy at `T = T_c`, exact mean-field specific-heat jump `ΔC = a² T_c / β > 0`, and
     Rutgers' thermodynamic relation `ΔC = (T_c / (4π)) (dH_c / dT)²`.

2. **Coherence length, 1D zero-field equation & exact `tanh` domain-wall solution (§§2–3)**:
   - Exact conserved first integral `ξ² (ψ')² - (1/2) (1 - ψ²)² = const` for solutions of the 1D
     Ginzburg–Landau ODE `ξ² ψ'' = ψ³ - ψ`.
   - Exact `tanh` domain-wall profile `ψ(x) = tanh(x / (√2 ξ))`: satisfies `ξ² ψ'' = ψ³ - ψ`,
     vanishing first integral, `ψ(0) = 0`, asymptotics `ψ(x) → ±1` as `x → ±∞`, and exact
     half-line and full-line excess energies `(2√2 / 3) ξ` and `(4√2 / 3) ξ`.

3. **Coupled 1D normal–superconducting interface, `κ = λ/ξ`, critical value `κ = 1/√2`, and
   Meissner screening (§4)**:
   - Exact conserved first integral `(1/κ²) (f')² - (1/2)(1 - f²)² - f² A² + (A')² = const` for
     the coupled 1D Ginzburg–Landau equations `(1/κ²) f'' = f (f² - 1 + A²)` and `A'' = f² A`.
   - Exact Bogomolny completion-of-squares identity for the dimensionless S–N surface-energy
     integrand separating `(1/κ² - 2) (f')²`, two first-order BPS squares, and the exact total
     derivative `-d/dx (√2 f² A)`.
   - Exact Type I / Type II threshold at `κ = 1/√2`:
     * For `0 < κ ≤ 1/√2` (Type I), every N–S interface has nonnegative surface energy
       `σ_ns ≥ 0` (strictly positive for `κ < 1/√2` whenever `f'` is not identically zero).
     * At `κ = 1/√2`, `σ_ns = 0` iff `(f, A)` solves the first-order BPS equations
       `√2 f' + f A = 0` and `A' = (1 - f²)/√2`, which automatically solve the second-order
       coupled Ginzburg–Landau equations with zero first integral.
     * For `κ > 1/√2` (Type II), any non-constant BPS trial profile yields strictly negative
       surface energy `σ_ns < 0`, signaling the instability of a flat N–S interface.
   - Exact London–Meissner exponential screening `A(x) = -H₀ λ e^{-x/λ}`, `h(x) = H₀ e^{-x/λ}`
     satisfying `λ² A'' = A`, `h(0) = H₀`, `h(x) → 0`, and `∫₀^∞ h(x) dx = H₀ λ`.

| Topic | Lean | Status |
|---|---|---|
| `U(1)` gauge invariance of `F(ψ)` | `glFreeEnergy_gauge_invariant` | proved |
| Normal phase unique minimum (`α ≥ 0`) | `normal_phase_unique_min` | proved |
| Superconducting phase minimum (`α < 0`) | `superconducting_phase_global_min` | proved |
| Critical field `-H_c²/(8π) = -α²/(2β)` | `critical_field_condensation` | proved |
| Specific-heat jump & Rutgers' formula | `specific_heat_jump`, `rutgers_formula` | proved |
| 1D GL first integral | `gl1d_first_integral` | proved |
| Exact `tanh` domain-wall solution | `gl1d_tanh_solution` | proved |
| Exact domain-wall energy | `gl1d_tanh_energy` | proved |
| Coupled 1D GL first integral | `gl_coupled_first_integral` | proved |
| Exact Bogomolny squares identity | `gl_surface_energy_bogomolny_identity` | proved |
| Type I positive surface energy | `gl_typeI_surface_energy_pos` | proved |
| Critical `κ = 1/√2` ↔ BPS | `gl_critical_kappa_surface_energy` | proved |
| Type II negative surface energy | `gl_typeII_negative_surface_energy_of_bps` | proved |
| BPS equations imply 2nd-order GL ODEs | `bps_implies_gl_equations` | proved |
| London–Meissner magnetic screening | `london_meissner_screening` | proved |
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace SovietLean.GinzburgLandau1950

/-! ## Section 1: Homogeneous Ginzburg–Landau Free Energy & Second-Order Phase Transition (§1) -/

/-- Homogeneous Ginzburg–Landau free-energy density (relative to the normal state) as a function
of the complex superconducting order parameter `ψ : ℂ` (Ginzburg & Landau 1950, §1, Eq. (2)):
`F(ψ) = α |ψ|² + (β / 2) |ψ|⁴`. -/
noncomputable def glFreeEnergy (α β : ℝ) (ψ : ℂ) : ℝ :=
  α * ‖ψ‖ ^ 2 + (β / 2) * ‖ψ‖ ^ 4

/-- Exact global `U(1)` gauge invariance of the Ginzburg–Landau free-energy density:
multiplying the complex order parameter `ψ` by a phase `e^{iθ}` leaves `F(ψ)` invariant. -/
theorem glFreeEnergy_gauge_invariant (α β θ : ℝ) (ψ : ℂ) :
    glFreeEnergy α β (Complex.exp (Complex.I * (θ : ℂ)) * ψ) = glFreeEnergy α β ψ := by
  unfold glFreeEnergy
  have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ)) * ψ‖ = ‖ψ‖ := by
    rw [norm_mul, Complex.norm_exp]
    have hre : (Complex.I * (θ : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul]
  rw [hnorm]

/-- Normal phase (`α ≥ 0, β > 0`): the free-energy density is everywhere nonnegative and attains
its unique global minimum `0` if and only if `ψ = 0`. -/
theorem normal_phase_unique_min {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (ψ : ℂ) :
    0 ≤ glFreeEnergy α β ψ ∧ (glFreeEnergy α β ψ = 0 ↔ ψ = 0) := by
  unfold glFreeEnergy
  have h1 : 0 ≤ α * ‖ψ‖ ^ 2 := by positivity
  have h2 : 0 ≤ (β / 2) * ‖ψ‖ ^ 4 := by positivity
  refine ⟨by linarith, ⟨fun h0 => ?_, fun hψ => by simp [hψ]⟩⟩
  have h4 : (β / 2) * ‖ψ‖ ^ 4 = 0 := by linarith
  have hnorm4 : ‖ψ‖ ^ 4 = 0 := by
    rcases mul_eq_zero.mp h4 with hb | hn
    · linarith
    · exact hn
  have hnorm : ‖ψ‖ = 0 := by
    rcases eq_or_ne ‖ψ‖ 0 with h | h
    · exact h
    · exact absurd hnorm4 (pow_ne_zero 4 h)
  exact norm_eq_zero.mp hnorm

/-- Equilibrium order-parameter modulus `ψ₀ = √(-α / β)` in the superconducting phase (`α < 0`). -/
noncomputable def equilibriumModulus (α β : ℝ) : ℝ :=
  Real.sqrt (-α / β)

/-- Equilibrium superconducting condensation energy density `F_s - F_n = -α² / (2 β)`. -/
noncomputable def condensationEnergy (α β : ℝ) : ℝ :=
  -(α ^ 2) / (2 * β)

/-- Exact completion-of-squares identity for the homogeneous Ginzburg–Landau free energy:
`F(ψ) - (-α² / (2β)) = (β / 2) (|ψ|² + α / β)²`. -/
theorem glFreeEnergy_complete_square {α β : ℝ} (hβ : β ≠ 0) (ψ : ℂ) :
    glFreeEnergy α β ψ - condensationEnergy α β = (β / 2) * (‖ψ‖ ^ 2 + α / β) ^ 2 := by
  unfold glFreeEnergy condensationEnergy
  field_simp
  ring

/-- Superconducting phase (`α < 0, β > 0`): the free-energy density is bounded below by the
condensation energy `-α² / (2 β)`, with equality if and only if `|ψ|² = -α / β` (the degenerate
`U(1)` circle of "Mexican-hat" minima). -/
theorem superconducting_phase_global_min {α β : ℝ} (_hα : α < 0) (hβ : 0 < β) (ψ : ℂ) :
    condensationEnergy α β ≤ glFreeEnergy α β ψ ∧
      (glFreeEnergy α β ψ = condensationEnergy α β ↔ ‖ψ‖ ^ 2 = -α / β) := by
  have hsq := glFreeEnergy_complete_square (α := α) hβ.ne' ψ
  have hnonneg : 0 ≤ (β / 2) * (‖ψ‖ ^ 2 + α / β) ^ 2 := by positivity
  refine ⟨by linarith, ⟨fun heq => ?_, fun hmod => ?_⟩⟩
  · have hzero : (β / 2) * (‖ψ‖ ^ 2 + α / β) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hb | hterm
    · linarith
    · have hsum : ‖ψ‖ ^ 2 + α / β = 0 := sq_eq_zero_iff.mp hterm
      rw [neg_div]
      linarith
  · have hsum : ‖ψ‖ ^ 2 + α / β = 0 := by
      rw [neg_div] at hmod
      linarith
    rw [hsum] at hsq
    linarith

/-- Every point `ψ = √(-α / β) e^{iθ}` on the `U(1)` equilibrium circle attains the global
minimum condensation energy `-α² / (2 β)`. -/
theorem superconducting_min_circle {α β : ℝ} (hα : α < 0) (hβ : 0 < β) (θ : ℝ) :
    glFreeEnergy α β ((equilibriumModulus α β : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      condensationEnergy α β := by
  rw [(superconducting_phase_global_min hα hβ _).2]
  rw [norm_mul, Complex.norm_exp]
  have hre : (Complex.I * (θ : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
  unfold equilibriumModulus
  have hpos : 0 ≤ -α / β := div_nonneg (by linarith) hβ.le
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos]

/-- Thermodynamic critical magnetic field `H_c = √(4π α² / β)` (Gaussian CGS units,
Ginzburg & Landau 1950, §1, Eq. (4)). -/
noncomputable def thermodynamicCriticalField (α β : ℝ) : ℝ :=
  Real.sqrt (4 * Real.pi * α ^ 2 / β)

/-- Exact thermodynamic critical-field relation: the magnetic expulsion energy density
`-H_c² / (8π)` equals the superconducting condensation energy density `-α² / (2 β)`. -/
theorem critical_field_condensation {α β : ℝ} (hβ : 0 < β) :
    -(thermodynamicCriticalField α β) ^ 2 / (8 * Real.pi) = condensationEnergy α β := by
  unfold thermodynamicCriticalField condensationEnergy
  have hnn : 0 ≤ 4 * Real.pi * α ^ 2 / β := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [Real.sq_sqrt hnn]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hβ_ne : β ≠ 0 := hβ.ne'
  field_simp
  ring

/-- Piecewise equilibrium free-energy density near `T_c` for the linear Landau expansion
`α(T) = a (T - T_c)`: `F_eq(T) = -a² (T - T_c)² / (2β)` for `T < T_c` and `0` for `T ≥ T_c`. -/
noncomputable def equilibriumFreeEnergy (a β Tc T : ℝ) : ℝ :=
  if T < Tc then condensationEnergy (a * (T - Tc)) β else 0

/-- First derivative of the superconducting branch `F_s(T) = -a² (T - T_c)² / (2β)`
(giving the excess entropy `-S_s = dF_s / dT = -a² (T - T_c) / β`). -/
theorem superconducting_freeEnergy_hasDerivAt (a β Tc T : ℝ) :
    HasDerivAt (fun t => condensationEnergy (a * (t - Tc)) β)
      (-(a ^ 2 * (T - Tc)) / β) T := by
  have hfun : (fun t => condensationEnergy (a * (t - Tc)) β) =
      (fun t => -(a ^ 2) / (2 * β) * (t - Tc) ^ 2) := by
    ext t
    unfold condensationEnergy
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ => t - Tc) 1 T := (hasDerivAt_id T).sub_const Tc
  have hpow : HasDerivAt (fun t : ℝ => (t - Tc) ^ 2) (2 * (T - Tc) ^ (2 - 1) * 1) T :=
    hlin.pow 2
  convert hpow.const_mul (-(a ^ 2) / (2 * β)) using 1
  ring

/-- Second derivative of the superconducting branch: `d²F_s / dT² = -a² / β`. -/
theorem superconducting_freeEnergy_second_hasDerivAt (a β Tc T : ℝ) :
    HasDerivAt (fun t => -(a ^ 2 * (t - Tc)) / β) (-(a ^ 2) / β) T := by
  have hfun : (fun t => -(a ^ 2 * (t - Tc)) / β) =
      (fun t => (-(a ^ 2) / β) * (t - Tc)) := by
    ext t; ring
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ => t - Tc) 1 T := (hasDerivAt_id T).sub_const Tc
  convert hlin.const_mul (-(a ^ 2) / β) using 1
  ring

/-- Continuity of the free energy and entropy (zero latent heat) at the second-order phase
transition `T = T_c`: `F_s(T_c) = F_n(T_c) = 0` and `F_s'(T_c) = F_n'(T_c) = 0`. -/
theorem entropy_continuous_at_Tc (a β Tc : ℝ) :
    condensationEnergy (a * (Tc - Tc)) β = 0 ∧
      equilibriumFreeEnergy a β Tc Tc = 0 ∧
      deriv (fun t => condensationEnergy (a * (t - Tc)) β) Tc = 0 := by
  refine ⟨by simp [condensationEnergy], by simp [equilibriumFreeEnergy], ?_⟩
  rw [(superconducting_freeEnergy_hasDerivAt a β Tc Tc).deriv]
  simp

/-- **Landau–Ginzburg specific-heat jump at `T = T_c`** (Ginzburg & Landau 1950, §1):
for `α(T) = a (T - T_c)` (`a > 0, β > 0, T_c > 0`), the specific heat `C = -T d²F/dT²`
jumps discontinuously at `T_c` by the strictly positive amount
`ΔC = C_s(T_c⁻) - C_n(T_c⁺) = a² T_c / β > 0`. -/
theorem specific_heat_jump {a β Tc : ℝ} (ha : 0 < a) (hβ : 0 < β) (hTc : 0 < Tc) :
    (-Tc * deriv (deriv (fun T => condensationEnergy (a * (T - Tc)) β)) Tc) -
      (-Tc * deriv (deriv (fun _ : ℝ => (0 : ℝ))) Tc) = a ^ 2 * Tc / β ∧
    0 < a ^ 2 * Tc / β := by
  have hderiv1 : deriv (fun T => condensationEnergy (a * (T - Tc)) β) =
      (fun T => -(a ^ 2 * (T - Tc)) / β) := by
    ext T
    exact (superconducting_freeEnergy_hasDerivAt a β Tc T).deriv
  have hderiv2 : deriv (deriv (fun T => condensationEnergy (a * (T - Tc)) β)) Tc =
      -(a ^ 2) / β := by
    rw [hderiv1]
    exact (superconducting_freeEnergy_second_hasDerivAt a β Tc Tc).deriv
  have hfn2 : deriv (deriv (fun _ : ℝ => (0 : ℝ))) Tc = 0 := by
    simp
  rw [hderiv2, hfn2]
  refine ⟨by ring, by positivity⟩

/-- **Rutgers' thermodynamic formula** (Ginzburg & Landau 1950, §1):
near `T_c` (`T ≤ T_c`), `H_c(T) = √(4π / β) · a (T_c - T)`, and the specific-heat jump
satisfies `ΔC = (T_c / (4π)) (dH_c / dT)² = a² T_c / β`. -/
theorem rutgers_formula {a β Tc : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    (∀ T ≤ Tc, thermodynamicCriticalField (a * (T - Tc)) β =
        Real.sqrt (4 * Real.pi / β) * a * (Tc - T)) ∧
    (Tc / (4 * Real.pi)) *
      (deriv (fun T => Real.sqrt (4 * Real.pi / β) * a * (Tc - T)) Tc) ^ 2 =
      a ^ 2 * Tc / β := by
  constructor
  · intro T hT
    unfold thermodynamicCriticalField
    have hnn1 : 0 ≤ 4 * Real.pi / β := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hnn2 : 0 ≤ a * (Tc - T) := mul_nonneg ha.le (by linarith)
    have heq : 4 * Real.pi * (a * (T - Tc)) ^ 2 / β =
        (4 * Real.pi / β) * (a * (Tc - T)) ^ 2 := by ring
    rw [heq, Real.sqrt_mul hnn1, Real.sqrt_sq hnn2]
    ring
  · have hlin : HasDerivAt (fun T : ℝ => Tc - T) (-1) Tc := by
      convert ((hasDerivAt_id Tc).neg).const_add Tc using 1
      ext T
      simp [sub_eq_add_neg]
    have hHc : HasDerivAt (fun T => Real.sqrt (4 * Real.pi / β) * a * (Tc - T))
        (-(Real.sqrt (4 * Real.pi / β) * a)) Tc := by
      convert hlin.const_mul (Real.sqrt (4 * Real.pi / β) * a) using 1
      ring
    rw [hHc.deriv]
    have hnn : 0 ≤ 4 * Real.pi / β := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hsq : (-(Real.sqrt (4 * Real.pi / β) * a)) ^ 2 = (4 * Real.pi / β) * a ^ 2 := by
      rw [neg_sq, mul_pow, Real.sq_sqrt hnn]
    rw [hsq]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hβ_ne : β ≠ 0 := hβ.ne'
    field_simp

/-! ## Section 2: Coherence Length, 1D Domain Wall & Exact `tanh` Solution (§§2–3) -/

/-- **Exact first integral of the 1D zero-field Ginzburg–Landau equation** (1950, §§2–3):
for any solution `ψ` of `ξ² ψ'' = ψ³ - ψ`, both `ξ² (ψ')² + ψ² - (1/2) ψ⁴` and
`ξ² (ψ')² - (1/2) (1 - ψ²)²` have zero derivative everywhere and are therefore constant. -/
theorem gl1d_first_integral {ξ : ℝ} {ψ ψ' ψ'' : ℝ → ℝ}
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hode : ∀ x, ξ ^ 2 * ψ'' x = (ψ x) ^ 3 - ψ x) :
    (∀ x, HasDerivAt (fun t => ξ ^ 2 * (ψ' t) ^ 2 + (ψ t) ^ 2 - (1 / 2) * (ψ t) ^ 4) 0 x) ∧
    (∀ x, HasDerivAt (fun t => ξ ^ 2 * (ψ' t) ^ 2 - (1 / 2) * (1 - (ψ t) ^ 2) ^ 2) 0 x) ∧
    (∀ x y, ξ ^ 2 * (ψ' x) ^ 2 - (1 / 2) * (1 - (ψ x) ^ 2) ^ 2 =
            ξ ^ 2 * (ψ' y) ^ 2 - (1 / 2) * (1 - (ψ y) ^ 2) ^ 2) := by
  have hI1 : ∀ x, HasDerivAt
      (fun t => ξ ^ 2 * (ψ' t) ^ 2 + (ψ t) ^ 2 - (1 / 2) * (ψ t) ^ 4) 0 x := by
    intro x
    have h1 : HasDerivAt (fun t => ξ ^ 2 * (ψ' t) ^ 2)
        (ξ ^ 2 * (2 * ψ' x ^ (2 - 1) * ψ'' x)) x :=
      ((hψ' x).pow 2).const_mul (ξ ^ 2)
    have h2 : HasDerivAt (fun t => (ψ t) ^ 2) (2 * ψ x ^ (2 - 1) * ψ' x) x :=
      (hψ x).pow 2
    have h3 : HasDerivAt (fun t => (1 / 2) * (ψ t) ^ 4)
        ((1 / 2) * (4 * ψ x ^ (4 - 1) * ψ' x)) x :=
      ((hψ x).pow 4).const_mul (1 / 2)
    convert (h1.add h2).sub h3 using 1
    have ho := hode x
    calc
      (0 : ℝ) = 2 * ψ' x * (ξ ^ 2 * ψ'' x - ((ψ x) ^ 3 - ψ x)) := by
        rw [ho, sub_self, mul_zero]
      _ = ξ ^ 2 * (2 * ψ' x ^ (2 - 1) * ψ'' x) + 2 * ψ x ^ (2 - 1) * ψ' x -
          (1 / 2) * (4 * ψ x ^ (4 - 1) * ψ' x) := by
        norm_num
        ring
  have hI2 : ∀ x, HasDerivAt
      (fun t => ξ ^ 2 * (ψ' t) ^ 2 - (1 / 2) * (1 - (ψ t) ^ 2) ^ 2) 0 x := by
    intro x
    have hshift : (fun t => ξ ^ 2 * (ψ' t) ^ 2 - (1 / 2) * (1 - (ψ t) ^ 2) ^ 2) =
        (fun t => (ξ ^ 2 * (ψ' t) ^ 2 + (ψ t) ^ 2 - (1 / 2) * (ψ t) ^ 4) - (1 / 2)) := by
      ext t; ring
    rw [hshift]
    simpa using (hI1 x).sub_const (1 / 2 : ℝ)
  refine ⟨hI1, hI2, ?_⟩
  intro x y
  exact is_const_of_deriv_eq_zero (fun t => (hI2 t).differentiableAt)
    (fun t => (hI2 t).deriv) x y

/-- Derivative of `Real.tanh`: `d/du (tanh u) = 1 - tanh² u`. -/
lemma hasDerivAt_tanh (u : ℝ) :
    HasDerivAt Real.tanh (1 - (Real.tanh u) ^ 2) u := by
  have hfun : Real.tanh = fun t => Real.sinh t / Real.cosh t := by
    ext t; exact Real.tanh_eq_sinh_div_cosh t
  rw [hfun]
  have hc_pos : 0 < Real.cosh u := Real.cosh_pos u
  have hc_ne : Real.cosh u ≠ 0 := hc_pos.ne'
  have hdiv := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hc_ne
  convert hdiv using 1
  dsimp only
  have hid : (Real.cosh u) ^ 2 - (Real.sinh u) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  field_simp

/-- Asymptotic limit `tanh u → 1` as `u → +∞`. -/
lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hrewrite : ∀ u : ℝ, Real.tanh u = (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) := by
    intro u
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have hmul : Real.exp (-u) = Real.exp u * Real.exp (-2 * u) := by
      rw [← Real.exp_add]
      congr 1; ring
    rw [hmul]
    have hden_ne : Real.exp u + Real.exp u * Real.exp (-2 * u) ≠ 0 := by positivity
    have hden2_ne : 1 + Real.exp (-2 * u) ≠ 0 := by positivity
    field_simp
  have hfun : Real.tanh = fun u => (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) :=
    funext hrewrite
  rw [hfun]
  have hlin : Tendsto (fun u : ℝ => 2 * u) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id
  have hexp : Tendsto (fun u : ℝ => Real.exp (-2 * u)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    refine h.congr fun u => ?_
    simp [Function.comp, neg_mul]
  have hnum : Tendsto (fun u : ℝ => 1 - Real.exp (-2 * u)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  have hden : Tendsto (fun u : ℝ => 1 + Real.exp (-2 * u)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hexp
  have hdiv := hnum.div hden (by norm_num)
  have hgoal : (1 - 0 : ℝ) / (1 + 0) = 1 := by norm_num
  rw [hgoal] at hdiv
  exact hdiv

/-- Asymptotic limit `tanh u → -1` as `u → -∞`. -/
lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have hcomp : Tendsto (fun u : ℝ => Real.tanh (-u)) atBot (𝓝 1) :=
    tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop
  have hneg : Tendsto (fun u : ℝ => -Real.tanh (-u)) atBot (𝓝 (-1)) := hcomp.neg
  refine hneg.congr (fun u => ?_)
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]
  ring

/-- Exact 1D Ginzburg–Landau `tanh` domain-wall profile `ψ(x) = tanh(x / (√2 ξ))`. -/
noncomputable def glTanhProfile (ξ x : ℝ) : ℝ :=
  Real.tanh (x / (Real.sqrt 2 * ξ))

/-- First derivative of the `tanh` domain-wall profile: `ψ'(x) = (1 - ψ(x)²) / (√2 ξ)`. -/
noncomputable def glTanhDeriv (ξ x : ℝ) : ℝ :=
  (1 - (glTanhProfile ξ x) ^ 2) / (Real.sqrt 2 * ξ)

/-- Second derivative of the `tanh` domain-wall profile: `ψ''(x) = (ψ(x)³ - ψ(x)) / ξ²`. -/
noncomputable def glTanhSecondDeriv (ξ x : ℝ) : ℝ :=
  ((glTanhProfile ξ x) ^ 3 - glTanhProfile ξ x) / ξ ^ 2

/-- **Exact Ginzburg–Landau `tanh` domain-wall solution** (1950, §§2–3):
for every coherence length `ξ > 0`, `ψ(x) = tanh(x / (√2 ξ))` solves the 1D Ginzburg–Landau
ODE `ξ² ψ'' = ψ³ - ψ` everywhere on `ℝ`, has vanishing first integral
`ξ² (ψ')² = (1/2) (1 - ψ²)²`, vanishes at the origin `ψ(0) = 0`, and interpolates between
the two bulk equilibria `ψ(x) → ±1` as `x → ±∞`. -/
theorem gl1d_tanh_solution {ξ : ℝ} (hξ : 0 < ξ) :
    (∀ x, HasDerivAt (glTanhProfile ξ) (glTanhDeriv ξ x) x) ∧
    (∀ x, HasDerivAt (glTanhDeriv ξ) (glTanhSecondDeriv ξ x) x) ∧
    (∀ x, ξ ^ 2 * glTanhSecondDeriv ξ x = (glTanhProfile ξ x) ^ 3 - glTanhProfile ξ x) ∧
    (∀ x, ξ ^ 2 * (glTanhDeriv ξ x) ^ 2 = (1 / 2) * (1 - (glTanhProfile ξ x) ^ 2) ^ 2) ∧
    glTanhProfile ξ 0 = 0 ∧
    Tendsto (glTanhProfile ξ) atTop (𝓝 1) ∧
    Tendsto (glTanhProfile ξ) atBot (𝓝 (-1)) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < Real.sqrt 2 * ξ := mul_pos hs2 hξ
  have hden_ne : Real.sqrt 2 * ξ ≠ 0 := hden_pos.ne'
  have hξ_ne : ξ ≠ 0 := hξ.ne'
  have hd1 : ∀ x, HasDerivAt (glTanhProfile ξ) (glTanhDeriv ξ x) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => t / (Real.sqrt 2 * ξ)) (1 / (Real.sqrt 2 * ξ)) x :=
      (hasDerivAt_id x).div_const (Real.sqrt 2 * ξ)
    have hcomp := (hasDerivAt_tanh (x / (Real.sqrt 2 * ξ))).comp x hlin
    have hfun : (Real.tanh ∘ fun t : ℝ => t / (Real.sqrt 2 * ξ)) = glTanhProfile ξ := rfl
    rw [hfun] at hcomp
    convert hcomp using 1
    unfold glTanhDeriv glTanhProfile
    ring
  have hd2 : ∀ x, HasDerivAt (glTanhDeriv ξ) (glTanhSecondDeriv ξ x) x := by
    intro x
    have hpow : HasDerivAt (fun t => (glTanhProfile ξ t) ^ 2)
        (2 * glTanhProfile ξ x ^ (2 - 1) * glTanhDeriv ξ x) x :=
      (hd1 x).pow 2
    have hsub : HasDerivAt (fun t => 1 - (glTanhProfile ξ t) ^ 2)
        (-(2 * glTanhProfile ξ x ^ (2 - 1) * glTanhDeriv ξ x)) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub hpow using 1
      ring
    have hdiv : HasDerivAt (glTanhDeriv ξ)
        (-(2 * glTanhProfile ξ x ^ (2 - 1) * glTanhDeriv ξ x) / (Real.sqrt 2 * ξ)) x :=
      hsub.div_const (Real.sqrt 2 * ξ)
    convert hdiv using 1
    unfold glTanhSecondDeriv glTanhDeriv
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    norm_num
    field_simp
    rw [hsq2]
    ring
  have hode : ∀ x, ξ ^ 2 * glTanhSecondDeriv ξ x =
      (glTanhProfile ξ x) ^ 3 - glTanhProfile ξ x := by
    intro x
    unfold glTanhSecondDeriv
    field_simp
  have hfi : ∀ x, ξ ^ 2 * (glTanhDeriv ξ x) ^ 2 =
      (1 / 2) * (1 - (glTanhProfile ξ x) ^ 2) ^ 2 := by
    intro x
    unfold glTanhDeriv
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith [hsq2]
  have hzero : glTanhProfile ξ 0 = 0 := by
    simp [glTanhProfile, Real.tanh_eq_sinh_div_cosh]
  have htop : Tendsto (glTanhProfile ξ) atTop (𝓝 1) := by
    unfold glTanhProfile
    have hlin : Tendsto (fun x : ℝ => x / (Real.sqrt 2 * ξ)) atTop atTop :=
      Tendsto.atTop_div_const hden_pos tendsto_id
    exact tendsto_tanh_atTop.comp hlin
  have hbot : Tendsto (glTanhProfile ξ) atBot (𝓝 (-1)) := by
    unfold glTanhProfile
    have hlin : Tendsto (fun x : ℝ => x / (Real.sqrt 2 * ξ)) atBot atBot := by
      have h : (fun x : ℝ => x / (Real.sqrt 2 * ξ)) =
          (fun x : ℝ => (1 / (Real.sqrt 2 * ξ)) * x) := by ext x; ring
      rw [h]
      exact Tendsto.const_mul_atBot (by positivity) tendsto_id
    exact tendsto_tanh_atBot.comp hlin
  exact ⟨hd1, hd2, hode, hfi, hzero, htop, hbot⟩

/-- **Exact Ginzburg–Landau domain-wall excess energy** (1950, §3):
for the `tanh` profile `ψ(x) = tanh(x / (√2 ξ))` (`ξ > 0`), the excess free-energy density
`ξ² (ψ')² + (1/2) (1 - ψ²)² = (1 - ψ²)²` has exact antiderivative
`√2 ξ (ψ - ψ³ / 3)`, yielding half-line energy `(2√2 / 3) ξ` and full-line energy
`(4√2 / 3) ξ`. -/
theorem gl1d_tanh_energy {ξ : ℝ} (hξ : 0 < ξ) :
    (∫ x in Ici (0 : ℝ),
        (ξ ^ 2 * (glTanhDeriv ξ x) ^ 2 + (1 / 2) * (1 - (glTanhProfile ξ x) ^ 2) ^ 2)) =
      (2 * Real.sqrt 2 / 3) * ξ ∧
    (∫ x : ℝ,
        (ξ ^ 2 * (glTanhDeriv ξ x) ^ 2 + (1 / 2) * (1 - (glTanhProfile ξ x) ^ 2) ^ 2)) =
      (4 * Real.sqrt 2 / 3) * ξ := by
  obtain ⟨hd1, _, _, hfi, hzero, htop, hbot⟩ := gl1d_tanh_solution hξ
  let f : ℝ → ℝ := fun x =>
    ξ ^ 2 * (glTanhDeriv ξ x) ^ 2 + (1 / 2) * (1 - (glTanhProfile ξ x) ^ 2) ^ 2
  let G : ℝ → ℝ := fun x =>
    Real.sqrt 2 * ξ * (glTanhProfile ξ x - (glTanhProfile ξ x) ^ 3 / 3)
  have hf_eq : ∀ x, f x = (1 - (glTanhProfile ξ x) ^ 2) ^ 2 := by
    intro x
    change ξ ^ 2 * (glTanhDeriv ξ x) ^ 2 + (1 / 2) * (1 - (glTanhProfile ξ x) ^ 2) ^ 2 = _
    rw [hfi x]; ring
  have hG_deriv : ∀ x, HasDerivAt G (f x) x := by
    intro x
    have h1 := hd1 x
    have h3 : HasDerivAt (fun t => (glTanhProfile ξ t) ^ 3 / 3)
        ((3 * (glTanhProfile ξ x) ^ (3 - 1) * glTanhDeriv ξ x) / 3) x :=
      ((hd1 x).pow 3).div_const 3
    have hsub := h1.sub h3
    have hmul := hsub.const_mul (Real.sqrt 2 * ξ)
    convert hmul using 1
    rw [hf_eq x]
    unfold glTanhDeriv
    have hden_ne : Real.sqrt 2 * ξ ≠ 0 := by positivity
    field_simp
  have hG0 : G 0 = 0 := by
    simp [G, hzero]
  have hG_top : Tendsto G atTop (𝓝 ((2 * Real.sqrt 2 / 3) * ξ)) := by
    have h1 : Tendsto (fun x => glTanhProfile ξ x - (glTanhProfile ξ x) ^ 3 / 3) atTop
        (𝓝 (1 - 1 ^ 3 / 3)) :=
      htop.sub ((htop.pow 3).div_const 3)
    have h2 : Tendsto G atTop (𝓝 (Real.sqrt 2 * ξ * (1 - 1 ^ 3 / 3))) :=
      h1.const_mul (Real.sqrt 2 * ξ)
    convert h2 using 2
    ring
  have hG_bot : Tendsto G atBot (𝓝 (-(2 * Real.sqrt 2 / 3) * ξ)) := by
    have h1 : Tendsto (fun x => glTanhProfile ξ x - (glTanhProfile ξ x) ^ 3 / 3) atBot
        (𝓝 ((-1) - (-1) ^ 3 / 3)) :=
      hbot.sub ((hbot.pow 3).div_const 3)
    have h2 : Tendsto G atBot (𝓝 (Real.sqrt 2 * ξ * ((-1) - (-1) ^ 3 / 3))) :=
      h1.const_mul (Real.sqrt 2 * ξ)
    convert h2 using 2
    ring
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => by
    rw [hf_eq x]; exact sq_nonneg _
  have hIoi : ∫ x in Ioi (0 : ℝ), f x = (2 * Real.sqrt 2 / 3) * ξ := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
      (fun x _ => hG_deriv x) (fun x _ => hf_nonneg x) hG_top
    simpa [hG0] using h
  have hIci : ∫ x in Ici (0 : ℝ), f x = (2 * Real.sqrt 2 / 3) * ξ := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact hIoi
  have hf_even : ∀ x, f (-x) = f x := by
    intro x
    rw [hf_eq (-x), hf_eq x]
    have hodd : glTanhProfile ξ (-x) = -glTanhProfile ξ x := by
      unfold glTanhProfile
      rw [neg_div, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        Real.sinh_neg, Real.cosh_neg]
      ring
    rw [hodd, neg_sq]
  have hf_Ioi : IntegrableOn f (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ))
      (fun x _ => hG_deriv x) (fun x _ => hf_nonneg x) hG_top
  have hf_Ici : IntegrableOn f (Ici (0 : ℝ)) :=
    hf_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hf_Iio : IntegrableOn f (Iio (0 : ℝ)) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := f) (s := Ioi (0 : ℝ))
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext x; simp
    have hcomp : f ∘ Neg.neg = f := funext hf_even
    rw [hpre, hcomp] at hmp
    exact hmp.mpr hf_Ioi
  have hint_full : Integrable f := by
    rw [← integrableOn_univ]
    have huniv : (univ : Set ℝ) = Iio (0 : ℝ) ∪ Ici (0 : ℝ) := by
      ext x; simp
    rw [huniv]
    exact hf_Iio.union hf_Ici
  have hfull : ∫ x : ℝ, f x = (4 * Real.sqrt 2 / 3) * ξ := by
    have h := integral_of_hasDerivAt_of_tendsto hG_deriv hint_full hG_bot hG_top
    linarith
  exact ⟨hIci, hfull⟩

/-! ## Section 3: Coupled 1D S–N Interface, `κ = λ/ξ`, Type I / II Threshold `κ = 1/√2`,
and Meissner Screening (§4) -/

/-- **Exact first integral of the coupled 1D Ginzburg–Landau equations** (1950, §4, Eq. (44)):
for solutions of `(1/κ²) f'' = f (f² - 1 + A²)` and `A'' = f² A`, the quantity
`J(x) = (1/κ²) (f')² - (1/2) (1 - f²)² - f² A² + (A')²` has identically zero derivative
and is conserved everywhere along the interface. -/
theorem gl_coupled_first_integral {κ : ℝ} {f f' f'' A A' A'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hA : ∀ x, HasDerivAt A (A' x) x)
    (hA' : ∀ x, HasDerivAt A' (A'' x) x)
    (hf_ode : ∀ x, (1 / κ ^ 2) * f'' x = f x * ((f x) ^ 2 - 1 + (A x) ^ 2))
    (hA_ode : ∀ x, A'' x = (f x) ^ 2 * A x) :
    (∀ x, HasDerivAt
      (fun t => (1 / κ ^ 2) * (f' t) ^ 2 - (1 / 2) * (1 - (f t) ^ 2) ^ 2 -
        (f t) ^ 2 * (A t) ^ 2 + (A' t) ^ 2) 0 x) ∧
    (∀ x y,
      (1 / κ ^ 2) * (f' x) ^ 2 - (1 / 2) * (1 - (f x) ^ 2) ^ 2 -
        (f x) ^ 2 * (A x) ^ 2 + (A' x) ^ 2 =
      (1 / κ ^ 2) * (f' y) ^ 2 - (1 / 2) * (1 - (f y) ^ 2) ^ 2 -
        (f y) ^ 2 * (A y) ^ 2 + (A' y) ^ 2) := by
  have hJ : ∀ x, HasDerivAt
      (fun t => (1 / κ ^ 2) * (f' t) ^ 2 - (1 / 2) * (1 - (f t) ^ 2) ^ 2 -
        (f t) ^ 2 * (A t) ^ 2 + (A' t) ^ 2) 0 x := by
    intro x
    have h1 : HasDerivAt (fun t => (1 / κ ^ 2) * (f' t) ^ 2)
        ((1 / κ ^ 2) * (2 * f' x ^ (2 - 1) * f'' x)) x :=
      ((hf' x).pow 2).const_mul (1 / κ ^ 2)
    have hf2 : HasDerivAt (fun t => (f t) ^ 2) (2 * f x ^ (2 - 1) * f' x) x :=
      (hf x).pow 2
    have h1mf2 : HasDerivAt (fun t => 1 - (f t) ^ 2) (-(2 * f x ^ (2 - 1) * f' x)) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub hf2 using 1
      ring
    have h2 : HasDerivAt (fun t => (1 / 2) * (1 - (f t) ^ 2) ^ 2)
        ((1 / 2) * (2 * (1 - (f x) ^ 2) ^ (2 - 1) * (-(2 * f x ^ (2 - 1) * f' x)))) x :=
      (h1mf2.pow 2).const_mul (1 / 2)
    have hA2 : HasDerivAt (fun t => (A t) ^ 2) (2 * A x ^ (2 - 1) * A' x) x :=
      (hA x).pow 2
    have h3 : HasDerivAt (fun t => (f t) ^ 2 * (A t) ^ 2)
        ((2 * f x ^ (2 - 1) * f' x) * (A x) ^ 2 +
          (f x) ^ 2 * (2 * A x ^ (2 - 1) * A' x)) x :=
      hf2.mul hA2
    have h4 : HasDerivAt (fun t => (A' t) ^ 2) (2 * A' x ^ (2 - 1) * A'' x) x :=
      (hA' x).pow 2
    convert ((h1.sub h2).sub h3).add h4 using 1
    have hfo := hf_ode x
    have hAo := hA_ode x
    calc
      (0 : ℝ) = 2 * f' x * ((1 / κ ^ 2) * f'' x - f x * ((f x) ^ 2 - 1 + (A x) ^ 2)) +
          2 * A' x * (A'' x - (f x) ^ 2 * A x) := by
        rw [hfo, hAo, sub_self, sub_self]; ring
      _ = (1 / κ ^ 2) * (2 * f' x ^ (2 - 1) * f'' x) -
          (1 / 2) * (2 * (1 - (f x) ^ 2) ^ (2 - 1) * (-(2 * f x ^ (2 - 1) * f' x))) -
          ((2 * f x ^ (2 - 1) * f' x) * (A x) ^ 2 +
            (f x) ^ 2 * (2 * A x ^ (2 - 1) * A' x)) +
          2 * A' x ^ (2 - 1) * A'' x := by
        norm_num
        ring
  refine ⟨hJ, ?_⟩
  intro x y
  exact is_const_of_deriv_eq_zero (fun t => (hJ t).differentiableAt) (fun t => (hJ t).deriv) x y

/-- Dimensionless 1D normal–superconducting surface-energy integrand (normalized relative to
bulk coexistence at critical field `H_c = 1 / √2`):
`e_surf = (1/κ²) (f')² + (1/2) (1 - f²)² + f² A² + (A' - 1/√2)² - 1/2`.
It vanishes in both the normal bulk (`f = 0, f' = 0, A' = 1/√2`) and the superconducting bulk
(`f = 1, f' = 0, A = 0, A' = 0`). -/
noncomputable def glSurfaceIntegrand (κ f f' A A' : ℝ) : ℝ :=
  (1 / κ ^ 2) * f' ^ 2 + (1 / 2) * (1 - f ^ 2) ^ 2 + f ^ 2 * A ^ 2 +
    (A' - 1 / Real.sqrt 2) ^ 2 - 1 / 2

/-- Bulk-normalized Bogomolny density (sum of the `(1/κ² - 2) (f')²` term and the two
first-order BPS squares):
`(1/κ² - 2) (f')² + (√2 f' + f A)² + (A' - (1 - f²) / √2)²`. -/
noncomputable def glBogomolnyDensity (κ f f' A A' : ℝ) : ℝ :=
  (1 / κ ^ 2 - 2) * f' ^ 2 + (Real.sqrt 2 * f' + f * A) ^ 2 +
    (A' - (1 - f ^ 2) / Real.sqrt 2) ^ 2

/-- **Exact Bogomolny / Ginzburg–Landau `κ = 1/√2` completion-of-squares identity**:
for all `κ, f, f', A, A' : ℝ`,
`glSurfaceIntegrand κ f f' A A' = glBogomolnyDensity κ f f' A A' - √2 (2 f f' A + f² A')`,
where the last term is the exact total derivative `d/dx (-√2 f² A)`. -/
theorem gl_surface_energy_bogomolny_identity (κ f f' A A' : ℝ) :
    glSurfaceIntegrand κ f f' A A' =
      glBogomolnyDensity κ f f' A A' - Real.sqrt 2 * (2 * f * f' * A + f ^ 2 * A') := by
  unfold glSurfaceIntegrand glBogomolnyDensity
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcb2 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, hsq2]
  have hq4 : (Real.sqrt 2) ^ 4 = 4 := by
    calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
    _ = 2 ^ 2 := by rw [hsq2]
    _ = 4 := by norm_num
  field_simp
  ring_nf
  rw [hq4, hcb2, hsq2]
  ring

/-- Derivative of the Bogomolny boundary potential `B(x) = -√2 f(x)² A(x)`. -/
lemma hasDerivAt_bogomolny_boundary {f f' A A' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hA : ∀ x, HasDerivAt A (A' x) x) (x : ℝ) :
    HasDerivAt (fun t => -Real.sqrt 2 * (f t) ^ 2 * A t)
      (-Real.sqrt 2 * (2 * f x * f' x * A x + (f x) ^ 2 * A' x)) x := by
  have hf2 : HasDerivAt (fun t => (f t) ^ 2) (2 * f x ^ (2 - 1) * f' x) x := (hf x).pow 2
  have hprod : HasDerivAt (fun t => (f t) ^ 2 * A t)
      ((2 * f x ^ (2 - 1) * f' x) * A x + (f x) ^ 2 * A' x) x :=
    hf2.mul (hA x)
  have hmul := hprod.const_mul (-Real.sqrt 2)
  have hfun : (fun t => -Real.sqrt 2 * ((f t) ^ 2 * A t)) =
      (fun t => -Real.sqrt 2 * (f t) ^ 2 * A t) := by ext t; ring
  rw [hfun] at hmul
  convert hmul using 1
  norm_num

/-- Finite-interval Bogomolny integral identity for any `C¹` profile `(f, A)`:
`∫_a^b e_surf = ∫_a^b e_Bog + (-√2 f(b)² A(b) + √2 f(a)² A(a))`. -/
theorem gl_surface_energy_interval_identity {κ : ℝ} {f f' A A' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hA : ∀ x, HasDerivAt A (A' x) x)
    (hf'c : Continuous f') (hA'c : Continuous A') (a b : ℝ) :
    ∫ x in a..b, glSurfaceIntegrand κ (f x) (f' x) (A x) (A' x) =
      (∫ x in a..b, glBogomolnyDensity κ (f x) (f' x) (A x) (A' x)) +
      ((-Real.sqrt 2 * (f b) ^ 2 * A b) - (-Real.sqrt 2 * (f a) ^ 2 * A a)) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
  have hBog_cont : Continuous (fun x => glBogomolnyDensity κ (f x) (f' x) (A x) (A' x)) := by
    unfold glBogomolnyDensity; fun_prop
  have hB'_cont : Continuous
      (fun x => -Real.sqrt 2 * (2 * f x * f' x * A x + (f x) ^ 2 * A' x)) := by
    fun_prop
  have hsplit : (fun x => glSurfaceIntegrand κ (f x) (f' x) (A x) (A' x)) =
      (fun x => glBogomolnyDensity κ (f x) (f' x) (A x) (A' x) +
        (-Real.sqrt 2 * (2 * f x * f' x * A x + (f x) ^ 2 * A' x))) := by
    ext x
    rw [gl_surface_energy_bogomolny_identity]
    ring
  rw [hsplit, intervalIntegral.integral_add
    (hBog_cont.intervalIntegrable a b) (hB'_cont.intervalIntegrable a b)]
  congr 1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_bogomolny_boundary hf hA x)
    (hB'_cont.intervalIntegrable a b)

/-- Full-line Bogomolny integral identity: whenever the interface connects bulk normal and
superconducting phases (`f(x)² A(x) → 0` as `x → ±∞`), the boundary term vanishes and the
surface energy equals the integral of `glBogomolnyDensity`. -/
theorem gl_surface_energy_full_line_identity {κ : ℝ} {f f' A A' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hA : ∀ x, HasDerivAt A (A' x) x)
    (hB_top : Tendsto (fun x => (f x) ^ 2 * A x) atTop (𝓝 0))
    (hB_bot : Tendsto (fun x => (f x) ^ 2 * A x) atBot (𝓝 0))
    (hInt_surf : Integrable (fun x => glSurfaceIntegrand κ (f x) (f' x) (A x) (A' x)))
    (hInt_B' : Integrable
      (fun x => -Real.sqrt 2 * (2 * f x * f' x * A x + (f x) ^ 2 * A' x))) :
    ∫ x : ℝ, glSurfaceIntegrand κ (f x) (f' x) (A x) (A' x) =
      ∫ x : ℝ, glBogomolnyDensity κ (f x) (f' x) (A x) (A' x) := by
  let B' : ℝ → ℝ := fun x => -Real.sqrt 2 * (2 * f x * f' x * A x + (f x) ^ 2 * A' x)
  have hlim_top : Tendsto (fun x => -Real.sqrt 2 * (f x) ^ 2 * A x) atTop (𝓝 0) := by
    have h := hB_top.const_mul (-Real.sqrt 2)
    simpa [mul_assoc] using h
  have hlim_bot : Tendsto (fun x => -Real.sqrt 2 * (f x) ^ 2 * A x) atBot (𝓝 0) := by
    have h := hB_bot.const_mul (-Real.sqrt 2)
    simpa [mul_assoc] using h
  have hInt_zero : ∫ x : ℝ, B' x = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto
      (hasDerivAt_bogomolny_boundary hf hA) hInt_B' hlim_bot hlim_top
    simpa [B'] using h
  have hBog_eq : (fun x => glBogomolnyDensity κ (f x) (f' x) (A x) (A' x)) =
      (fun x => glSurfaceIntegrand κ (f x) (f' x) (A x) (A' x) - B' x) := by
    ext x
    simp only [B']
    rw [gl_surface_energy_bogomolny_identity]
    ring
  rw [hBog_eq, integral_sub hInt_surf hInt_B', hInt_zero, sub_zero]

/-- Helper: a continuous, integrable, nonnegative function on `ℝ` that is strictly positive at
some point `x₀` has strictly positive integral over `ℝ`. -/
lemma integral_pos_of_continuous_nonneg_pos {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_int : Integrable g)
    (hg_nn : ∀ x, 0 ≤ g x) {x₀ : ℝ} (hg_pos : 0 < g x₀) :
    0 < ∫ x : ℝ, g x := by
  have hball : ∀ᶠ x in 𝓝 x₀, g x₀ / 2 < g x :=
    hg_cont.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  rcases Metric.eventually_nhds_iff.mp hball with ⟨δ, hδ_pos, hδ⟩
  have hsub : ∀ x ∈ Icc (x₀ - δ / 2) (x₀ + δ / 2), g x₀ / 2 ≤ g x := by
    intro x hx
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    exact (hδ hdist).le
  have hle1 : ∫ x in Icc (x₀ - δ / 2) (x₀ + δ / 2), g x ≤ ∫ x : ℝ, g x :=
    setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nn)
  have hle2 : ∫ _ in Icc (x₀ - δ / 2) (x₀ + δ / 2), (g x₀ / 2) ≤
      ∫ x in Icc (x₀ - δ / 2) (x₀ + δ / 2), g x := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      hg_int.integrableOn measurableSet_Icc hsub
  have hconst : ∫ _ in Icc (x₀ - δ / 2) (x₀ + δ / 2), (g x₀ / 2) = δ * (g x₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hpos_box : 0 < δ * (g x₀ / 2) := by positivity
  linarith

/-- Helper: `0 < κ ≤ 1/√2` implies `0 ≤ 1/κ² - 2`, and `0 < κ < 1/√2` implies `0 < 1/κ² - 2`. -/
lemma inv_sq_sub_two_sign {κ : ℝ} (hκ : 0 < κ) :
    (κ ≤ 1 / Real.sqrt 2 → 0 ≤ 1 / κ ^ 2 - 2) ∧
    (κ < 1 / Real.sqrt 2 → 0 < 1 / κ ^ 2 - 2) ∧
    (1 / Real.sqrt 2 < κ → 1 / κ ^ 2 - 2 < 0) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hκ2_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ
  refine ⟨fun hle => ?_, fun hlt => ?_, fun hgt => ?_⟩
  · have h1 : κ * Real.sqrt 2 ≤ 1 := (le_div_iff₀ hs2).mp hle
    have h2 : 2 * κ ^ 2 ≤ 1 := by
      have hsq : (κ * Real.sqrt 2) ^ 2 ≤ 1 ^ 2 := by nlinarith [mul_pos hκ hs2]
      rw [mul_pow, hsq2, one_pow] at hsq
      linarith
    have h3 : 2 ≤ 1 / κ ^ 2 := (le_div_iff₀ hκ2_pos).mpr (by linarith)
    linarith
  · have h1 : κ * Real.sqrt 2 < 1 := (lt_div_iff₀ hs2).mp hlt
    have h2 : 2 * κ ^ 2 < 1 := by
      have hsq : (κ * Real.sqrt 2) ^ 2 < 1 ^ 2 := by nlinarith [mul_pos hκ hs2]
      rw [mul_pow, hsq2, one_pow] at hsq
      linarith
    have h3 : 2 < 1 / κ ^ 2 := (lt_div_iff₀ hκ2_pos).mpr (by linarith)
    linarith
  · have h1 : 1 < κ * Real.sqrt 2 := (div_lt_iff₀ hs2).mp hgt
    have h2 : 1 < 2 * κ ^ 2 := by
      have hsq : 1 ^ 2 < (κ * Real.sqrt 2) ^ 2 := by nlinarith [mul_pos hκ hs2]
      rw [mul_pow, hsq2, one_pow] at hsq
      linarith
    have h3 : 1 / κ ^ 2 < 2 := (div_lt_iff₀ hκ2_pos).mpr (by linarith)
    linarith

/-- **Type I nonnegative surface energy (`0 < κ ≤ 1/√2`)** (Ginzburg & Landau 1950, §4):
every normal–superconducting interface profile in the Type I regime (`κ ≤ 1/√2`) has
nonnegative surface energy `σ_ns ≥ 0`. -/
theorem gl_typeI_surface_energy_nonneg {κ : ℝ} (hκ : 0 < κ) (hκ_le : κ ≤ 1 / Real.sqrt 2)
    {f f' A A' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hA : ∀ x, HasDerivAt A (A' x) x)
    (hB_top : Tendsto (fun x => (f x) ^ 2 * A x) atTop (𝓝 0))
    (hB_bot : Tendsto (fun x => (f x) ^ 2 * A x) atBot (𝓝 0))
    (hInt_surf : Integrable (fun x => glSurfaceIntegrand κ (f x) (f' x) (A x) (A' x)))
    (hInt_B' : Integrable
      (fun x => -Real.sqrt 2 * (2 * f x * f' x * A x + (f x) ^ 2 * A' x))) :
    0 ≤ ∫ x : ℝ, glSurfaceIntegrand κ (f x) (f' x) (A x) (A' x) := by
  rw [gl_surface_energy_full_line_identity hf hA hB_top hB_bot hInt_surf hInt_B']
  have hcoeff : 0 ≤ 1 / κ ^ 2 - 2 := (inv_sq_sub_two_sign hκ).1 hκ_le
  refine integral_nonneg fun x => ?_
  change 0 ≤ glBogomolnyDensity κ (f x) (f' x) (A x) (A' x)
  unfold glBogomolnyDensity
  have h1 : 0 ≤ (1 / κ ^ 2 - 2) * (f' x) ^ 2 := mul_nonneg hcoeff (sq_nonneg _)
  have h2 : 0 ≤ (Real.sqrt 2 * f' x + f x * A x) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (A' x - (1 - (f x) ^ 2) / Real.sqrt 2) ^ 2 := sq_nonneg _
  linarith

/-- **Strict Type I positive surface energy (`0 < κ < 1/√2`)**:
for any strictly Type I superconductor (`κ < 1/√2`), every non-constant normal–superconducting
interface (`∃ x₀, f' x₀ ≠ 0`) has strictly positive surface energy `σ_ns > 0`. -/
theorem gl_typeI_surface_energy_pos {κ : ℝ} (hκ : 0 < κ) (hκ_lt : κ < 1 / Real.sqrt 2)
    {f f' A A' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hA : ∀ x, HasDerivAt A (A' x) x)
    (hf'c : Continuous f') (hA'c : Continuous A')
    (hB_top : Tendsto (fun x => (f x) ^ 2 * A x) atTop (𝓝 0))
    (hB_bot : Tendsto (fun x => (f x) ^ 2 * A x) atBot (𝓝 0))
    (hInt_surf : Integrable (fun x => glSurfaceIntegrand κ (f x) (f' x) (A x) (A' x)))
    (hInt_B' : Integrable
      (fun x => -Real.sqrt 2 * (2 * f x * f' x * A x + (f x) ^ 2 * A' x)))
    (hnonconst : ∃ x₀, f' x₀ ≠ 0) :
    0 < ∫ x : ℝ, glSurfaceIntegrand κ (f x) (f' x) (A x) (A' x) := by
  rw [gl_surface_energy_full_line_identity hf hA hB_top hB_bot hInt_surf hInt_B']
  have hcoeff : 0 < 1 / κ ^ 2 - 2 := (inv_sq_sub_two_sign hκ).2.1 hκ_lt
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
  have hBog_cont : Continuous (fun x => glBogomolnyDensity κ (f x) (f' x) (A x) (A' x)) := by
    unfold glBogomolnyDensity; fun_prop
  have hBog_int : Integrable (fun x => glBogomolnyDensity κ (f x) (f' x) (A x) (A' x)) := by
    have heq : (fun x => glBogomolnyDensity κ (f x) (f' x) (A x) (A' x)) =
        (fun x => glSurfaceIntegrand κ (f x) (f' x) (A x) (A' x) -
          (-Real.sqrt 2 * (2 * f x * f' x * A x + (f x) ^ 2 * A' x))) := by
      ext x; rw [gl_surface_energy_bogomolny_identity]; ring
    rw [heq]; exact hInt_surf.sub hInt_B'
  have hBog_nn : ∀ x, 0 ≤ glBogomolnyDensity κ (f x) (f' x) (A x) (A' x) := fun x => by
    unfold glBogomolnyDensity
    have h1 : 0 ≤ (1 / κ ^ 2 - 2) * (f' x) ^ 2 := mul_nonneg hcoeff.le (sq_nonneg _)
    have h2 : 0 ≤ (Real.sqrt 2 * f' x + f x * A x) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (A' x - (1 - (f x) ^ 2) / Real.sqrt 2) ^ 2 := sq_nonneg _
    linarith
  rcases hnonconst with ⟨x₀, hx₀⟩
  have hpos_x₀ : 0 < glBogomolnyDensity κ (f x₀) (f' x₀) (A x₀) (A' x₀) := by
    unfold glBogomolnyDensity
    have h1 : 0 < (1 / κ ^ 2 - 2) * (f' x₀) ^ 2 := mul_pos hcoeff (sq_pos_of_ne_zero hx₀)
    have h2 : 0 ≤ (Real.sqrt 2 * f' x₀ + f x₀ * A x₀) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (A' x₀ - (1 - (f x₀) ^ 2) / Real.sqrt 2) ^ 2 := sq_nonneg _
    linarith
  exact integral_pos_of_continuous_nonneg_pos hBog_cont hBog_int hBog_nn hpos_x₀

/-- **Ginzburg–Landau critical value theorem at `κ = 1/√2`** (1950, §4):
at the exact Type I / Type II threshold `κ = 1 / √2`, the surface energy is always nonnegative,
and it vanishes **if and only if** `(f, A)` satisfies the first-order Bogomolny (BPS) equations
`√2 f' + f A = 0` and `A' = (1 - f²) / √2` everywhere on `ℝ`. -/
theorem gl_critical_kappa_surface_energy {f f' A A' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hA : ∀ x, HasDerivAt A (A' x) x)
    (hf'c : Continuous f') (hA'c : Continuous A')
    (hB_top : Tendsto (fun x => (f x) ^ 2 * A x) atTop (𝓝 0))
    (hB_bot : Tendsto (fun x => (f x) ^ 2 * A x) atBot (𝓝 0))
    (hInt_surf : Integrable
      (fun x => glSurfaceIntegrand (1 / Real.sqrt 2) (f x) (f' x) (A x) (A' x)))
    (hInt_B' : Integrable
      (fun x => -Real.sqrt 2 * (2 * f x * f' x * A x + (f x) ^ 2 * A' x))) :
    0 ≤ ∫ x : ℝ, glSurfaceIntegrand (1 / Real.sqrt 2) (f x) (f' x) (A x) (A' x) ∧
    ((∫ x : ℝ, glSurfaceIntegrand (1 / Real.sqrt 2) (f x) (f' x) (A x) (A' x)) = 0 ↔
      ∀ x, Real.sqrt 2 * f' x + f x * A x = 0 ∧
           A' x = (1 - (f x) ^ 2) / Real.sqrt 2) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hκ_pos : 0 < 1 / Real.sqrt 2 := div_pos one_pos hs2
  have hnn := gl_typeI_surface_energy_nonneg hκ_pos le_rfl hf hA hB_top hB_bot hInt_surf hInt_B'
  refine ⟨hnn, ?_⟩
  rw [gl_surface_energy_full_line_identity hf hA hB_top hB_bot hInt_surf hInt_B']
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcoeff0 : 1 / (1 / Real.sqrt 2) ^ 2 - 2 = 0 := by
    rw [div_pow, one_pow, hsq2]; norm_num
  have hBog_simp : ∀ x, glBogomolnyDensity (1 / Real.sqrt 2) (f x) (f' x) (A x) (A' x) =
      (Real.sqrt 2 * f' x + f x * A x) ^ 2 + (A' x - (1 - (f x) ^ 2) / Real.sqrt 2) ^ 2 := by
    intro x
    unfold glBogomolnyDensity
    rw [hcoeff0, zero_mul, zero_add]
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
  have hBog_cont : Continuous
      (fun x => glBogomolnyDensity (1 / Real.sqrt 2) (f x) (f' x) (A x) (A' x)) := by
    unfold glBogomolnyDensity; fun_prop
  have hBog_int : Integrable
      (fun x => glBogomolnyDensity (1 / Real.sqrt 2) (f x) (f' x) (A x) (A' x)) := by
    have heq : (fun x => glBogomolnyDensity (1 / Real.sqrt 2) (f x) (f' x) (A x) (A' x)) =
        (fun x => glSurfaceIntegrand (1 / Real.sqrt 2) (f x) (f' x) (A x) (A' x) -
          (-Real.sqrt 2 * (2 * f x * f' x * A x + (f x) ^ 2 * A' x))) := by
      ext x; rw [gl_surface_energy_bogomolny_identity]; ring
    rw [heq]; exact hInt_surf.sub hInt_B'
  have hBog_nn : ∀ x, 0 ≤ glBogomolnyDensity (1 / Real.sqrt 2) (f x) (f' x) (A x) (A' x) := by
    intro x; rw [hBog_simp x]; positivity
  constructor
  · intro hzero x
    have hpt : glBogomolnyDensity (1 / Real.sqrt 2) (f x) (f' x) (A x) (A' x) = 0 := by
      by_contra hne
      have hpos : 0 < glBogomolnyDensity (1 / Real.sqrt 2) (f x) (f' x) (A x) (A' x) :=
        lt_of_le_of_ne (hBog_nn x) (Ne.symm hne)
      have hint_pos := integral_pos_of_continuous_nonneg_pos hBog_cont hBog_int hBog_nn hpos
      linarith
    rw [hBog_simp x] at hpt
    have hs1 : (Real.sqrt 2 * f' x + f x * A x) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.sqrt 2 * f' x + f x * A x),
        sq_nonneg (A' x - (1 - (f x) ^ 2) / Real.sqrt 2)]
    have hs2' : (A' x - (1 - (f x) ^ 2) / Real.sqrt 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.sqrt 2 * f' x + f x * A x),
        sq_nonneg (A' x - (1 - (f x) ^ 2) / Real.sqrt 2)]
    exact ⟨sq_eq_zero_iff.mp hs1, sub_eq_zero.mp (sq_eq_zero_iff.mp hs2')⟩
  · intro hbps
    have hall : (fun x => glBogomolnyDensity (1 / Real.sqrt 2) (f x) (f' x) (A x) (A' x)) =
        fun _ => 0 := by
      ext x
      rw [hBog_simp x, (hbps x).1, (hbps x).2, sub_self]
      norm_num
    rw [hall, integral_zero]

/-- **Type II negative surface energy (`κ > 1/√2`)** (Ginzburg & Landau 1950, §4):
for any `κ > 1 / √2`, evaluating the Ginzburg–Landau surface-energy functional on any
non-constant BPS interface profile yields strictly negative surface energy `σ_ns < 0`,
establishing the instability of a flat N–S boundary (the onset of Type II superconductivity). -/
theorem gl_typeII_negative_surface_energy_of_bps {κ : ℝ} (hκ_gt : 1 / Real.sqrt 2 < κ)
    {f f' A A' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hA : ∀ x, HasDerivAt A (A' x) x)
    (hf'c : Continuous f')
    (hB_top : Tendsto (fun x => (f x) ^ 2 * A x) atTop (𝓝 0))
    (hB_bot : Tendsto (fun x => (f x) ^ 2 * A x) atBot (𝓝 0))
    (hInt_surf : Integrable (fun x => glSurfaceIntegrand κ (f x) (f' x) (A x) (A' x)))
    (hInt_B' : Integrable
      (fun x => -Real.sqrt 2 * (2 * f x * f' x * A x + (f x) ^ 2 * A' x)))
    (hbps : ∀ x, Real.sqrt 2 * f' x + f x * A x = 0 ∧
                 A' x = (1 - (f x) ^ 2) / Real.sqrt 2)
    (hnonconst : ∃ x₀, f' x₀ ≠ 0) :
    ∫ x : ℝ, glSurfaceIntegrand κ (f x) (f' x) (A x) (A' x) < 0 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hκ : 0 < κ := lt_trans (div_pos one_pos hs2) hκ_gt
  have hcoeff : 1 / κ ^ 2 - 2 < 0 := (inv_sq_sub_two_sign hκ).2.2 hκ_gt
  rw [gl_surface_energy_full_line_identity hf hA hB_top hB_bot hInt_surf hInt_B']
  have hBog_eq : (fun x => glBogomolnyDensity κ (f x) (f' x) (A x) (A' x)) =
      (fun x => (1 / κ ^ 2 - 2) * (f' x) ^ 2) := by
    ext x
    unfold glBogomolnyDensity
    rw [(hbps x).1, (hbps x).2, sub_self]
    ring
  have hBog_int : Integrable (fun x => glBogomolnyDensity κ (f x) (f' x) (A x) (A' x)) := by
    have heq : (fun x => glBogomolnyDensity κ (f x) (f' x) (A x) (A' x)) =
        (fun x => glSurfaceIntegrand κ (f x) (f' x) (A x) (A' x) -
          (-Real.sqrt 2 * (2 * f x * f' x * A x + (f x) ^ 2 * A' x))) := by
      ext x; rw [gl_surface_energy_bogomolny_identity]; ring
    rw [heq]; exact hInt_surf.sub hInt_B'
  rw [hBog_eq] at hBog_int ⊢
  have hneg_int : Integrable (fun x => (2 - 1 / κ ^ 2) * (f' x) ^ 2) := by
    have heq : (fun x => (2 - 1 / κ ^ 2) * (f' x) ^ 2) =
        fun x => -((1 / κ ^ 2 - 2) * (f' x) ^ 2) := by ext x; ring
    rw [heq]; exact hBog_int.neg
  have hneg_cont : Continuous (fun x => (2 - 1 / κ ^ 2) * (f' x) ^ 2) := by fun_prop
  have hneg_nn : ∀ x, 0 ≤ (2 - 1 / κ ^ 2) * (f' x) ^ 2 := fun x =>
    mul_nonneg (by linarith) (sq_nonneg _)
  rcases hnonconst with ⟨x₀, hx₀⟩
  have hneg_pos : 0 < (2 - 1 / κ ^ 2) * (f' x₀) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_ne_zero hx₀)
  have hint_pos := integral_pos_of_continuous_nonneg_pos hneg_cont hneg_int hneg_nn hneg_pos
  have hflip : ∫ x : ℝ, (2 - 1 / κ ^ 2) * (f' x) ^ 2 =
      -(∫ x : ℝ, (1 / κ ^ 2 - 2) * (f' x) ^ 2) := by
    rw [← integral_neg]
    congr 1; ext x; ring
  linarith

/-- **First-order BPS equations imply the second-order coupled Ginzburg–Landau ODEs at
`κ = 1/√2`** (with identically vanishing first integral `J(x) = 0`). -/
theorem bps_implies_gl_equations {f f' A A' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hA : ∀ x, HasDerivAt A (A' x) x)
    (hbps1 : ∀ x, Real.sqrt 2 * f' x + f x * A x = 0)
    (hbps2 : ∀ x, A' x = (1 - (f x) ^ 2) / Real.sqrt 2) :
    (∀ x, HasDerivAt f' ((1 / 2) * f x * ((f x) ^ 2 - 1 + (A x) ^ 2)) x) ∧
    (∀ x, HasDerivAt A' ((f x) ^ 2 * A x) x) ∧
    (∀ x, (1 / (1 / Real.sqrt 2) ^ 2) * ((1 / 2) * f x * ((f x) ^ 2 - 1 + (A x) ^ 2)) =
          f x * ((f x) ^ 2 - 1 + (A x) ^ 2)) ∧
    (∀ x, (1 / (1 / Real.sqrt 2) ^ 2) * (f' x) ^ 2 - (1 / 2) * (1 - (f x) ^ 2) ^ 2 -
          (f x) ^ 2 * (A x) ^ 2 + (A' x) ^ 2 = 0) := by
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hf'_eq : ∀ x, f' x = -(f x * A x) / Real.sqrt 2 := by
    intro x
    have h := hbps1 x
    have : Real.sqrt 2 * f' x = -(f x * A x) := by linarith
    field_simp
    linarith
  have hd_f' : ∀ x, HasDerivAt f' ((1 / 2) * f x * ((f x) ^ 2 - 1 + (A x) ^ 2)) x := by
    intro x
    have hfun : f' = fun t => -(f t * A t) / Real.sqrt 2 := funext hf'_eq
    rw [hfun]
    have hprod : HasDerivAt (fun t => f t * A t) (f' x * A x + f x * A' x) x :=
      (hf x).mul (hA x)
    have hdiv := (hprod.neg).div_const (Real.sqrt 2)
    convert hdiv using 1
    rw [hf'_eq x, hbps2 x]
    field_simp
    rw [hsq2]
    ring
  have hd_A' : ∀ x, HasDerivAt A' ((f x) ^ 2 * A x) x := by
    intro x
    have hfun : A' = fun t => (1 - (f t) ^ 2) / Real.sqrt 2 := funext hbps2
    rw [hfun]
    have hf2 : HasDerivAt (fun t => (f t) ^ 2) (2 * f x ^ (2 - 1) * f' x) x := (hf x).pow 2
    have hsub : HasDerivAt (fun t => 1 - (f t) ^ 2) (-(2 * f x ^ (2 - 1) * f' x)) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub hf2 using 1
      ring
    have hdiv := hsub.div_const (Real.sqrt 2)
    convert hdiv using 1
    rw [hf'_eq x]
    norm_num
    field_simp
    rw [hsq2]
  have hgl1 : ∀ x, (1 / (1 / Real.sqrt 2) ^ 2) *
      ((1 / 2) * f x * ((f x) ^ 2 - 1 + (A x) ^ 2)) =
      f x * ((f x) ^ 2 - 1 + (A x) ^ 2) := by
    intro x
    rw [div_pow, one_pow, hsq2]
    ring
  have hJ0 : ∀ x, (1 / (1 / Real.sqrt 2) ^ 2) * (f' x) ^ 2 -
      (1 / 2) * (1 - (f x) ^ 2) ^ 2 - (f x) ^ 2 * (A x) ^ 2 + (A' x) ^ 2 = 0 := by
    intro x
    rw [div_pow, one_pow, hsq2, hf'_eq x, hbps2 x]
    field_simp
    rw [hsq2]
    ring
  exact ⟨hd_f', hd_A', hgl1, hJ0⟩

/-- London vector potential `A(x) = -H₀ λ e^{-x / λ}` inside a semi-infinite superconductor
`x ≥ 0` with constant order parameter `f ≡ 1` and penetration depth `λ > 0`. -/
noncomputable def londonVectorPotential (lam H₀ x : ℝ) : ℝ :=
  -H₀ * lam * Real.exp (-x / lam)

/-- Screened magnetic field `h(x) = A'(x) = H₀ e^{-x / λ}` inside the superconductor. -/
noncomputable def londonMagneticField (lam H₀ x : ℝ) : ℝ :=
  H₀ * Real.exp (-x / lam)

/-- **London–Meissner magnetic screening** (Ginzburg & Landau 1950, §2):
for constant bulk order parameter `f ≡ 1` and penetration depth `λ > 0`, the vector potential
`A(x) = -H₀ λ e^{-x/λ}` and magnetic field `h(x) = A'(x) = H₀ e^{-x/λ}` satisfy the London
equations `λ² A'' = A` and `λ² h'' = h` (reducing to `A'' = A` in dimensionless units `λ = 1`),
boundary field `h(0) = H₀`, exponential Meissner expulsion `h(x) → 0` as `x → +∞`, and exact
penetration-depth flux law `∫₀^∞ h(x) dx = H₀ λ`. -/
theorem london_meissner_screening {lam : ℝ} (hlam : 0 < lam) (H₀ : ℝ) :
    (∀ x, HasDerivAt (londonVectorPotential lam H₀) (londonMagneticField lam H₀ x) x) ∧
    (∀ x, HasDerivAt (londonMagneticField lam H₀) (-(H₀ / lam) * Real.exp (-x / lam)) x) ∧
    (∀ x, lam ^ 2 * (-(H₀ / lam) * Real.exp (-x / lam)) = londonVectorPotential lam H₀ x) ∧
    (∀ x, HasDerivAt (fun t => -(H₀ / lam) * Real.exp (-t / lam))
        ((H₀ / lam ^ 2) * Real.exp (-x / lam)) x) ∧
    (∀ x, lam ^ 2 * ((H₀ / lam ^ 2) * Real.exp (-x / lam)) = londonMagneticField lam H₀ x) ∧
    londonMagneticField lam H₀ 0 = H₀ ∧
    Tendsto (londonMagneticField lam H₀) atTop (𝓝 0) ∧
    (∫ x in Ici (0 : ℝ), londonMagneticField lam H₀ x) = H₀ * lam := by
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hexp_deriv : ∀ x, HasDerivAt (fun t => Real.exp (-t / lam))
      (-(1 / lam) * Real.exp (-x / lam)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => -t / lam) (-(1 / lam)) x := by
      convert ((hasDerivAt_neg x).div_const lam) using 1
      ring
    convert hlin.exp using 1
    ring
  have hdA : ∀ x, HasDerivAt (londonVectorPotential lam H₀)
      (londonMagneticField lam H₀ x) x := by
    intro x
    unfold londonVectorPotential londonMagneticField
    convert (hexp_deriv x).const_mul (-H₀ * lam) using 1
    field_simp
  have hdh : ∀ x, HasDerivAt (londonMagneticField lam H₀)
      (-(H₀ / lam) * Real.exp (-x / lam)) x := by
    intro x
    unfold londonMagneticField
    convert (hexp_deriv x).const_mul H₀ using 1
    ring
  have hA_ode : ∀ x, lam ^ 2 * (-(H₀ / lam) * Real.exp (-x / lam)) =
      londonVectorPotential lam H₀ x := by
    intro x
    unfold londonVectorPotential
    field_simp
  have hdh2 : ∀ x, HasDerivAt (fun t => -(H₀ / lam) * Real.exp (-t / lam))
      ((H₀ / lam ^ 2) * Real.exp (-x / lam)) x := by
    intro x
    convert (hexp_deriv x).const_mul (-(H₀ / lam)) using 1
    field_simp
  have hh_ode : ∀ x, lam ^ 2 * ((H₀ / lam ^ 2) * Real.exp (-x / lam)) =
      londonMagneticField lam H₀ x := by
    intro x
    unfold londonMagneticField
    field_simp
  have hh0 : londonMagneticField lam H₀ 0 = H₀ := by
    simp [londonMagneticField]
  have hlim_exp : Tendsto (fun x : ℝ => Real.exp (-x / lam)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ => x / lam) atTop atTop :=
      Tendsto.atTop_div_const hlam tendsto_id
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    refine h.congr fun x => ?_
    simp [Function.comp, neg_div]
  have hh_lim : Tendsto (londonMagneticField lam H₀) atTop (𝓝 0) := by
    unfold londonMagneticField
    simpa using hlim_exp.const_mul H₀
  have hflux : ∫ x in Ici (0 : ℝ), londonMagneticField lam H₀ x = H₀ * lam := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    have hbase : ∫ x in Ioi (0 : ℝ), Real.exp (-x / lam) = lam := by
      have hG : ∀ x ∈ Ici (0 : ℝ),
          HasDerivAt (fun t => -lam * Real.exp (-t / lam)) (Real.exp (-x / lam)) x := by
        intro x _
        convert (hexp_deriv x).const_mul (-lam) using 1
        field_simp
      have hGlim : Tendsto (fun t => -lam * Real.exp (-t / lam)) atTop (𝓝 0) := by
        simpa using hlim_exp.const_mul (-lam)
      have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-x / lam) := fun x _ => (Real.exp_pos _).le
      have h := integral_Ioi_of_hasDerivAt_of_nonneg' hG hnn hGlim
      simpa using h
    unfold londonMagneticField
    rw [integral_const_mul, hbase]
  exact ⟨hdA, hdh, hA_ode, hdh2, hh_ode, hh0, hh_lim, hflux⟩

end SovietLean.GinzburgLandau1950
