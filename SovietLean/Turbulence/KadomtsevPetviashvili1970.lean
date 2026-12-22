module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Kadomtsev & Petviashvili (1970), *On the Stability of Solitary Waves in Weakly Dispersing Media*

Entry: `entries/turbulence/1970-kadomtsev-petviashvili-solitary-waves/`.

This module formalizes the core mathematical results of B. B. Kadomtsev and V. I. Petviashvili,
*Об устойчивости уединенных волн в слабо диспергирующих средах* (*Doklady Akademii Nauk SSSR*
**192** (1970), no. 4, 753–756; English translation: *Soviet Physics – Doklady* **15** (1970),
539–541), introducing the **Kadomtsev–Petviashvili (KP) equation**
`∂_x (u_t + 6 u u_x + u_xxx) + 3 s u_yy = 0` (`s = +1` for **KP-II**, negative dispersion;
`s = -1` for **KP-I**, positive dispersion) and establishing:

1. **Linear KP dispersion relation, group velocity & exact plane waves (§1)**:
   For `k_x ≠ 0`, `kpDispersion s k_x k_y = -k_x^3 + 3 s k_y^2 / k_x`. A real harmonic wave
   `cos(k_x x + k_y y - ω t)` solves the linearized KP PDE `∂_x (u_t + u_xxx) + 3 s u_yy = 0`
   everywhere if and only if `ω = kpDispersion s k_x k_y`, with exact group velocities
   `∂ω/∂k_x = -3 k_x^2 - 3 s k_y^2 / k_x^2` and `∂ω/∂k_y = 6 s k_y / k_x`.

2. **Exact oblique line solitons & 3-soliton resonance**:
   With `sech z = (cosh z)⁻¹`, the oblique KP line soliton
   `lineSoliton s κ p x y t = 2 κ^2 sech^2(κ (x + p y - (4 κ^2 + 3 s p^2) t))`
   satisfies the **exact nonlinear KP PDE** everywhere via genuine Mathlib `HasDerivAt`
   certificates for all partial derivatives. Specializing to `p = 0` shows the 1D KdV 1-soliton
   solves both KP-I and KP-II. Moreover, oblique inclination speeds up solitons in KP-II (`s > 0`)
   and slows them down in KP-I (`s < 0`), yielding the exact Miles Y-junction 3-soliton resonance
   criterion `|p₁ - p₂| = 2 (κ₁ + κ₂)` in KP-II and forbidding 3-soliton resonance in KP-I.

3. **Kadomtsev–Petviashvili transverse stability / instability dichotomy (1970, main result)**:
   For the stationary KdV soliton `u₀(ξ) = 2 κ^2 sech^2(κ ξ)` (`c = 4 κ^2`), we prove:
   - The translation zero mode `u₀'` lies in the kernel of both the Schrödinger operator
     `M[g] = g'' + (6 u₀ - 4 κ^2) g` and the linearized KdV operator `L[g] = ∂_ξ (M[g])`.
   - The soliton profile `u₀` spans the kernel of the formal adjoint `L^*[h] = -M[h']`.
   - The speed derivative `v₀ = ∂_c u_sol` satisfies `M[v₀] = u₀` and `L[v₀] = u₀'`.
   - Exact improper integrals over `ℝ`: mass `∫ u₀ = 4 κ`, momentum `∫ u₀^2 = (16/3) κ^3`,
     speed-variation inner product `∫ u₀ v₀ = κ = d/dc (½ ∫ u_sol^2)`.
   - Exact pointwise Lagrange identity `u₀ L[φ] = ∂_ξ (u₀ M[φ] - u₀' φ' + u₀'' φ)` and the
     resulting Fredholm orthogonality `∫ u₀ L[φ] = 0` for decaying `C^3` perturbations.
   - From the `O(k_y^2)` solvability condition `L[φ₂] = Ω^2 v₀ + 3 s k_y^2 u₀`, the exact
     Kadomtsev–Petviashvili dispersion relation **`Ω^2 = -16 s κ^2 k_y^2 = -4 s c k_y^2`**,
     establishing the **transverse stability of KP-II (`s > 0`, oscillatory bending waves)**
     versus the **transverse instability of KP-I (`s < 0`, exponential growth `Ω = 4 κ √(-s) |k_y|`)**.

4. **Exact 2D rational lump soliton of KP-I (`s = -1`) & KP-II nonsingular lump obstruction**:
   For any speed `c > 0`, the nonsingular rational lump
   `lumpSoliton c x y t = 4 (-(x - c t)^2 + (c/3) y^2 + 3/c) / ((x - c t)^2 + (c/3) y^2 + 3/c)^2`
   satisfies `lumpSoliton = 2 ∂_xx (log D)`, the KP-I Hirota bilinear identity, and the **exact
   nonlinear KP-I PDE** everywhere in `ℝ^3`, with global maximum `4 c / 3` at `(c t, 0)`,
   two symmetric negative troughs `-c / 6` at `(c t ± 3/√c, 0)`, algebraic `O(1/r^2)` decay
   `|u| ≤ 4 / D`, and zero x-mass `∫ u dx = 0`. By contrast, the quadratic Hirota relation
   `s a b = -1` forbids any positive-definite rational lump denominator in KP-II (`s = +1`).
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace SovietLean.KadomtsevPetviashvili1970

private lemma hasDerivAt_comp_fn {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun w => f (g w)) (f' * g') x :=
  hf.comp x hg

/-! ## Section 1: Linear KP Dispersion Relation, Group Velocity & Plane Waves (1970, §1) -/

/-- Canonical linear KP dispersion relation `ω(k_x, k_y) = -k_x^3 + 3 s k_y^2 / k_x`
for the PDE `∂_x (u_t + 6 u u_x + u_xxx) + 3 s u_yy = 0`.
Here `s = +1` is **KP-II** (negative dispersion) and `s = -1` is **KP-I** (positive dispersion). -/
def kpDispersion (s k_x k_y : ℝ) : ℝ := -k_x ^ 3 + 3 * s * k_y ^ 2 / k_x

/-- Longitudinal group velocity `∂ω / ∂k_x = -3 k_x^2 - 3 s k_y^2 / k_x^2`. -/
def kpGroupVelX (s k_x k_y : ℝ) : ℝ := -3 * k_x ^ 2 - 3 * s * k_y ^ 2 / k_x ^ 2

/-- Transverse group velocity `∂ω / ∂k_y = 6 s k_y / k_x`. -/
def kpGroupVelY (s k_x k_y : ℝ) : ℝ := 6 * s * k_y / k_x

/-- Real harmonic plane wave `u(x, y, t) = cos(k_x x + k_y y - ω t)`. -/
def kpPlaneWave (k_x k_y ω x y t : ℝ) : ℝ := Real.cos (k_x * x + k_y * y - ω * t)

/-- Exact longitudinal group velocity `∂ω/∂k_x = -3 k_x^2 - 3 s k_y^2 / k_x^2`. -/
theorem kpDispersion_hasDerivAt_kx (s k_x k_y : ℝ) (hkx : k_x ≠ 0) :
    HasDerivAt (fun kx => kpDispersion s kx k_y) (kpGroupVelX s k_x k_y) k_x := by
  unfold kpDispersion kpGroupVelX
  have h1 : HasDerivAt (fun kx : ℝ => -kx ^ 3) (-3 * k_x ^ 2) k_x := by
    have h := (hasDerivAt_pow 3 k_x).fun_neg
    convert h using 1; ring
  have h2 : HasDerivAt (fun kx : ℝ => 3 * s * k_y ^ 2 / kx)
      (-(3 * s * k_y ^ 2) / k_x ^ 2) k_x := by
    have h := (hasDerivAt_const k_x (3 * s * k_y ^ 2)).fun_div (hasDerivAt_id' k_x) hkx
    convert h using 1; ring
  convert h1.fun_add h2 using 1; ring

/-- Exact transverse group velocity `∂ω/∂k_y = 6 s k_y / k_x`. -/
theorem kpDispersion_hasDerivAt_ky (s k_x k_y : ℝ) :
    HasDerivAt (fun ky => kpDispersion s k_x ky) (kpGroupVelY s k_x k_y) k_y := by
  unfold kpDispersion kpGroupVelY
  have h1 : HasDerivAt (fun _ : ℝ => -k_x ^ 3) 0 k_y := hasDerivAt_const k_y _
  have h2 : HasDerivAt (fun ky : ℝ => 3 * s * ky ^ 2 / k_x) (6 * s * k_y / k_x) k_y := by
    have h := (((hasDerivAt_pow 2 k_y).const_mul (3 * s)).div_const k_x)
    convert h using 1; ring
  convert h1.fun_add h2 using 1; ring

/-- Exact partial derivatives and linear KP residual for the harmonic plane wave
`u(x, y, t) = cos(k_x x + k_y y - ω t)`. -/
theorem kp_linear_plane_wave_residual (s k_x k_y ω x y t : ℝ) :
    let u := kpPlaneWave k_x k_y ω
    let u_t := fun x' => ω * Real.sin (k_x * x' + k_y * y - ω * t)
    let u_x := fun x' => -k_x * Real.sin (k_x * x' + k_y * y - ω * t)
    let u_xx := fun x' => -k_x ^ 2 * Real.cos (k_x * x' + k_y * y - ω * t)
    let u_xxx := fun x' => k_x ^ 3 * Real.sin (k_x * x' + k_y * y - ω * t)
    let u_y := fun y' => -k_y * Real.sin (k_x * x + k_y * y' - ω * t)
    (∀ x', HasDerivAt (fun t' => u x' y t') (u_t x') t) ∧
    (∀ x', HasDerivAt (fun ξ => u ξ y t) (u_x x') x') ∧
    (∀ x', HasDerivAt u_x (u_xx x') x') ∧
    (∀ x', HasDerivAt u_xx (u_xxx x') x') ∧
    HasDerivAt (fun x' => u_t x' + u_xxx x')
      ((k_x * ω + k_x ^ 4) * u x y t) x ∧
    (∀ y', HasDerivAt (fun η => u x η t) (u_y y') y') ∧
    HasDerivAt u_y (-k_y ^ 2 * u x y t) y ∧
    (k_x * ω + k_x ^ 4) * u x y t + 3 * s * (-k_y ^ 2 * u x y t) =
      (k_x * ω + k_x ^ 4 - 3 * s * k_y ^ 2) * u x y t := by
  dsimp only
  have hφt : ∀ x', HasDerivAt (fun t' => k_x * x' + k_y * y - ω * t') (-ω) t := by
    intro x'
    have h := (hasDerivAt_const t (k_x * x' + k_y * y)).fun_sub ((hasDerivAt_id' t).const_mul ω)
    convert h using 1; ring
  have hφx : ∀ x', HasDerivAt (fun ξ => k_x * ξ + k_y * y - ω * t) k_x x' := by
    intro x'
    have h := (((hasDerivAt_id' x').const_mul k_x).add_const (k_y * y)).sub_const (ω * t)
    convert h using 1; ring
  have hφy : ∀ y', HasDerivAt (fun η => k_x * x + k_y * η - ω * t) k_y y' := by
    intro y'
    have h := ((hasDerivAt_const y' (k_x * x)).fun_add ((hasDerivAt_id' y').const_mul k_y)).sub_const
      (ω * t)
    convert h using 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by ring⟩
  · intro x'
    have h := hasDerivAt_comp_fn (hφt x') (Real.hasDerivAt_cos (k_x * x' + k_y * y - ω * t))
    change HasDerivAt (fun t' => Real.cos (k_x * x' + k_y * y - ω * t')) _ t
    convert h using 1; ring
  · intro x'
    have h := hasDerivAt_comp_fn (hφx x') (Real.hasDerivAt_cos (k_x * x' + k_y * y - ω * t))
    change HasDerivAt (fun ξ => Real.cos (k_x * ξ + k_y * y - ω * t)) _ x'
    convert h using 1; ring
  · intro x'
    have h := (hasDerivAt_comp_fn (hφx x')
      (Real.hasDerivAt_sin (k_x * x' + k_y * y - ω * t))).const_mul (-k_x)
    convert h using 1; ring
  · intro x'
    have h := (hasDerivAt_comp_fn (hφx x')
      (Real.hasDerivAt_cos (k_x * x' + k_y * y - ω * t))).const_mul (-k_x ^ 2)
    convert h using 1; ring
  · have h1 := (hasDerivAt_comp_fn (hφx x)
      (Real.hasDerivAt_sin (k_x * x + k_y * y - ω * t))).const_mul ω
    have h2 := (hasDerivAt_comp_fn (hφx x)
      (Real.hasDerivAt_sin (k_x * x + k_y * y - ω * t))).const_mul (k_x ^ 3)
    have hsum := h1.fun_add h2
    convert hsum using 1
    dsimp [kpPlaneWave]; ring
  · intro y'
    have h := hasDerivAt_comp_fn (hφy y') (Real.hasDerivAt_cos (k_x * x + k_y * y' - ω * t))
    change HasDerivAt (fun η => Real.cos (k_x * x + k_y * η - ω * t)) _ y'
    convert h using 1; ring
  · have h := (hasDerivAt_comp_fn (hφy y)
      (Real.hasDerivAt_sin (k_x * x + k_y * y - ω * t))).const_mul (-k_y)
    convert h using 1
    dsimp [kpPlaneWave]; ring

/-- **Exact linear KP dispersion characterization (1970, §1):**
For `k_x ≠ 0`, the harmonic wave `cos(k_x x + k_y y - ω t)` solves the linearized KP PDE
`∂_x (u_t + u_xxx) + 3 s u_yy = 0` at every `(x, y, t) ∈ ℝ³` if and only if
`ω = kpDispersion s k_x k_y = -k_x^3 + 3 s k_y^2 / k_x`. -/
theorem kp_linear_plane_wave_iff (s k_x k_y ω : ℝ) (hkx : k_x ≠ 0) :
    (∀ x y t : ℝ,
      (k_x * ω + k_x ^ 4) * kpPlaneWave k_x k_y ω x y t +
        3 * s * (-k_y ^ 2 * kpPlaneWave k_x k_y ω x y t) = 0) ↔
    ω = kpDispersion s k_x k_y := by
  constructor
  · intro h
    have h0 := h 0 0 0
    simp only [kpPlaneWave, mul_zero, add_zero, sub_zero, Real.cos_zero, mul_one] at h0
    unfold kpDispersion
    field_simp [hkx]
    linarith
  · intro hω x y t
    subst hω
    unfold kpDispersion
    have halg : k_x * (-k_x ^ 3 + 3 * s * k_y ^ 2 / k_x) + k_x ^ 4 - 3 * s * k_y ^ 2 = 0 := by
      field_simp [hkx]; ring
    calc
      (k_x * (-k_x ^ 3 + 3 * s * k_y ^ 2 / k_x) + k_x ^ 4) * kpPlaneWave k_x k_y _ x y t +
          3 * s * (-k_y ^ 2 * kpPlaneWave k_x k_y _ x y t)
        = (k_x * (-k_x ^ 3 + 3 * s * k_y ^ 2 / k_x) + k_x ^ 4 - 3 * s * k_y ^ 2) *
            kpPlaneWave k_x k_y _ x y t := by ring
      _ = 0 := by rw [halg, zero_mul]

/-- Transverse dispersion sign dichotomy: for `k_x > 0` and `k_y ≠ 0`, transverse modulation shifts
the linear frequency upward in KP-II (`s > 0`) and downward in KP-I (`s < 0`) relative to 1D KdV. -/
theorem kp_dispersion_transverse_sign_dichotomy {s k_x k_y : ℝ}
    (hkx : 0 < k_x) (hky : k_y ≠ 0) :
    (0 < s → -k_x ^ 3 < kpDispersion s k_x k_y) ∧
    (s < 0 → kpDispersion s k_x k_y < -k_x ^ 3) := by
  unfold kpDispersion
  have hq : 0 < k_y ^ 2 / k_x := div_pos (sq_pos_of_ne_zero hky) hkx
  constructor
  · intro hs
    have : 0 < 3 * s * k_y ^ 2 / k_x := by
      rw [mul_div_assoc]; exact mul_pos (by linarith) hq
    linarith
  · intro hs
    have : 3 * s * k_y ^ 2 / k_x < 0 := by
      rw [mul_div_assoc]; exact mul_neg_of_neg_of_pos (by linarith) hq
    linarith

/-! ## Section 2: Nonlinear KP PDE Predicate, Exact Oblique Line Solitons & Miles Resonance -/

/-- Exact nonlinear KP PDE predicate at `(x, y, t) ∈ ℝ³`:
`u` admits genuine Mathlib `HasDerivAt` partial derivatives `u_t, u_x, u_xx, u_xxx, u_y` such that
`∂_x (u_t + 6 u u_x + u_xxx) + 3 s u_yy = 0` holds at `(x, y, t)`. -/
def SolvesKPAt (s : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop :=
  ∃ (u_t u_x u_xx u_xxx u_y : ℝ → ℝ) (flux_x u_yy : ℝ),
    (∀ x', HasDerivAt (fun t' => u x' y t') (u_t x') t) ∧
    (∀ x', HasDerivAt (fun ξ => u ξ y t) (u_x x') x') ∧
    (∀ x', HasDerivAt u_x (u_xx x') x') ∧
    (∀ x', HasDerivAt u_xx (u_xxx x') x') ∧
    HasDerivAt (fun x' => u_t x' + 6 * u x' y t * u_x x' + u_xxx x') flux_x x ∧
    (∀ y', HasDerivAt (fun η => u x η t) (u_y y') y') ∧
    HasDerivAt u_y u_yy y ∧
    flux_x + 3 * s * u_yy = 0

/-- Hyperbolic secant `sech z = (cosh z)⁻¹`. -/
def sech (z : ℝ) : ℝ := (Real.cosh z)⁻¹

lemma sech_pos (z : ℝ) : 0 < sech z := inv_pos.mpr (Real.cosh_pos z)

lemma sech_ne_zero (z : ℝ) : sech z ≠ 0 := (sech_pos z).ne'

lemma sech_sq_add_tanh_sq (z : ℝ) : (sech z) ^ 2 + (Real.tanh z) ^ 2 = 1 := by
  unfold sech
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have hch := Real.cosh_sq_sub_sinh_sq z
  field_simp [hc]
  linarith

lemma hasDerivAt_sech (z : ℝ) : HasDerivAt sech (-sech z * Real.tanh z) z := by
  have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have h := (Real.hasDerivAt_cosh z).fun_inv hc
  change HasDerivAt (fun w => (Real.cosh w)⁻¹) (-sech z * Real.tanh z) z
  convert h using 1
  unfold sech
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hc]

lemma hasDerivAt_tanh (z : ℝ) : HasDerivAt Real.tanh ((sech z) ^ 2) z := by
  have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have h : HasDerivAt (fun w => Real.sinh w / Real.cosh w)
      ((Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / (Real.cosh z) ^ 2) z :=
    (Real.hasDerivAt_sinh z).fun_div (Real.hasDerivAt_cosh z) hc
  have hfn : (fun w => Real.sinh w / Real.cosh w) = Real.tanh := by
    funext w; exact (Real.tanh_eq_sinh_div_cosh w).symm
  rw [hfn] at h
  convert h using 1
  have hch := Real.cosh_sq_sub_sinh_sq z
  unfold sech
  field_simp [hc]
  linarith

lemma hasDerivAt_sech_sq (z : ℝ) :
    HasDerivAt (fun w => (sech w) ^ 2) (-2 * (sech z) ^ 2 * Real.tanh z) z := by
  have h := (hasDerivAt_sech z).fun_pow 2
  convert h using 1; ring

/-- Dimensionless KdV 1-soliton profile `f(z) = 2 sech^2(z)`. -/
def sechProfile (z : ℝ) : ℝ := 2 * (sech z) ^ 2

/-- First derivative of `2 sech^2(z)`: `f'(z) = -4 sech^2(z) tanh(z)`. -/
def sechProfile1 (z : ℝ) : ℝ := -4 * (sech z) ^ 2 * Real.tanh z

/-- Second derivative of `2 sech^2(z)`: `f''(z) = 8 sech^2(z) - 12 sech^4(z)`. -/
def sechProfile2 (z : ℝ) : ℝ := 8 * (sech z) ^ 2 - 12 * (sech z) ^ 4

/-- Third derivative of `2 sech^2(z)`: `f'''(z) = -16 sech^2(z) tanh(z) + 48 sech^4(z) tanh(z)`. -/
def sechProfile3 (z : ℝ) : ℝ :=
  -16 * (sech z) ^ 2 * Real.tanh z + 48 * (sech z) ^ 4 * Real.tanh z

/-- Fourth derivative of `2 sech^2(z)`:
`f''''(z) = 32 sech^2(z) - 240 sech^4(z) + 240 sech^6(z)`. -/
def sechProfile4 (z : ℝ) : ℝ :=
  32 * (sech z) ^ 2 - 240 * (sech z) ^ 4 + 240 * (sech z) ^ 6

lemma hasDerivAt_sechProfile (z : ℝ) : HasDerivAt sechProfile (sechProfile1 z) z := by
  have h := (hasDerivAt_sech_sq z).const_mul 2
  change HasDerivAt (fun w => 2 * (sech w) ^ 2) (sechProfile1 z) z
  convert h using 1; unfold sechProfile1; ring

lemma hasDerivAt_sechProfile1 (z : ℝ) : HasDerivAt sechProfile1 (sechProfile2 z) z := by
  have h := ((hasDerivAt_sech_sq z).const_mul (-4)).fun_mul (hasDerivAt_tanh z)
  change HasDerivAt (fun w => -4 * (sech w) ^ 2 * Real.tanh w) (sechProfile2 z) z
  convert h using 1
  unfold sechProfile2
  have hst := sech_sq_add_tanh_sq z
  nlinarith [sq_nonneg (sech z), sq_nonneg (Real.tanh z)]

lemma hasDerivAt_sechProfile2 (z : ℝ) : HasDerivAt sechProfile2 (sechProfile3 z) z := by
  have h1 := (hasDerivAt_sech_sq z).const_mul 8
  have h2 := ((hasDerivAt_sech z).fun_pow 4).const_mul 12
  change HasDerivAt (fun w => 8 * (sech w) ^ 2 - 12 * (sech w) ^ 4) (sechProfile3 z) z
  convert h1.fun_sub h2 using 1; unfold sechProfile3; ring

lemma hasDerivAt_sechProfile3 (z : ℝ) : HasDerivAt sechProfile3 (sechProfile4 z) z := by
  have h1 := ((hasDerivAt_sech_sq z).const_mul (-16)).fun_mul (hasDerivAt_tanh z)
  have h2 := (((hasDerivAt_sech z).fun_pow 4).const_mul 48).fun_mul (hasDerivAt_tanh z)
  change HasDerivAt
    (fun w => -16 * (sech w) ^ 2 * Real.tanh w + 48 * (sech w) ^ 4 * Real.tanh w)
    (sechProfile4 z) z
  convert h1.fun_add h2 using 1
  unfold sechProfile4
  have hst := sech_sq_add_tanh_sq z
  have ht2 : (Real.tanh z) ^ 2 = 1 - (sech z) ^ 2 := by linarith
  calc
    32 * sech z ^ 2 - 240 * sech z ^ 4 + 240 * sech z ^ 6
      = 32 * sech z ^ 2 * (1 - sech z ^ 2) - 16 * sech z ^ 4 -
          192 * sech z ^ 4 * (1 - sech z ^ 2) + 48 * sech z ^ 6 := by ring
    _ = 32 * sech z ^ 2 * (Real.tanh z) ^ 2 - 16 * sech z ^ 4 -
          192 * sech z ^ 4 * (Real.tanh z) ^ 2 + 48 * sech z ^ 6 := by rw [ht2]
    _ = -16 * (-2 * sech z ^ 2 * Real.tanh z) * Real.tanh z + -16 * sech z ^ 2 * sech z ^ 2 +
          (48 * (4 * sech z ^ 3 * (-sech z * Real.tanh z)) * Real.tanh z +
            48 * sech z ^ 4 * sech z ^ 2) := by ring

lemma sechProfile_ode2 (z : ℝ) :
    sechProfile2 z + 3 * (sechProfile z) ^ 2 - 4 * sechProfile z = 0 := by
  unfold sechProfile sechProfile2; ring

lemma sechProfile_ode3 (z : ℝ) :
    sechProfile3 z + 6 * sechProfile z * sechProfile1 z - 4 * sechProfile1 z = 0 := by
  unfold sechProfile sechProfile1 sechProfile3; ring

/-- Propagation speed of an oblique KP line soliton of wavenumber `κ` and transverse slope `p`:
`c(κ, p) = 4 κ^2 + 3 s p^2`. -/
def lineSolitonSpeed (s κ p : ℝ) : ℝ := 4 * κ ^ 2 + 3 * s * p ^ 2

/-- Exact oblique KP line soliton `u(x, y, t) = 2 κ^2 sech^2(κ (x + p y - (4 κ^2 + 3 s p^2) t))`. -/
def lineSoliton (s κ p x y t : ℝ) : ℝ :=
  2 * κ ^ 2 * (sech (κ * (x + p * y - lineSolitonSpeed s κ p * t))) ^ 2

/-- Oblique line soliton speed formula `c(κ, p) = 4 κ^2 + 3 s p^2` and transverse-inclination
dichotomy: tilting a line soliton (`p ≠ 0`) speeds it up in KP-II (`s > 0`) and slows it down
in KP-I (`s < 0`). -/
theorem kp_oblique_speed_formula (s κ p : ℝ) :
    lineSolitonSpeed s κ p = 4 * κ ^ 2 + 3 * s * p ^ 2 ∧
    (0 < s → p ≠ 0 → 4 * κ ^ 2 < lineSolitonSpeed s κ p) ∧
    (s < 0 → p ≠ 0 → lineSolitonSpeed s κ p < 4 * κ ^ 2) := by
  unfold lineSolitonSpeed
  refine ⟨rfl, ?_, ?_⟩
  · intro hs hp
    have : 0 < 3 * s * p ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hp)
    linarith
  · intro hs hp
    have : 3 * s * p ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hp)
    linarith

/-- **Exact oblique line soliton theorem:**
For every dispersion sign `s`, wavenumber `κ`, slope `p`, and point `(x, y, t) ∈ ℝ³`, the oblique
line soliton `lineSoliton s κ p` satisfies the **exact nonlinear KP equation**
`∂_x (u_t + 6 u u_x + u_xxx) + 3 s u_yy = 0`. -/
theorem kp_line_soliton_exact (s κ p x y t : ℝ) :
    SolvesKPAt s (lineSoliton s κ p) x y t := by
  let c := lineSolitonSpeed s κ p
  let θ : ℝ → ℝ → ℝ → ℝ := fun x' y' t' => κ * (x' + p * y' - c * t')
  let u_t : ℝ → ℝ := fun x' => -c * κ ^ 3 * sechProfile1 (θ x' y t)
  let u_x : ℝ → ℝ := fun x' => κ ^ 3 * sechProfile1 (θ x' y t)
  let u_xx : ℝ → ℝ := fun x' => κ ^ 4 * sechProfile2 (θ x' y t)
  let u_xxx : ℝ → ℝ := fun x' => κ ^ 5 * sechProfile3 (θ x' y t)
  let u_y : ℝ → ℝ := fun y' => p * κ ^ 3 * sechProfile1 (θ x y' t)
  let flux_x : ℝ := -3 * s * p ^ 2 * κ ^ 4 * sechProfile2 (θ x y t)
  let u_yy : ℝ := p ^ 2 * κ ^ 4 * sechProfile2 (θ x y t)
  have hu_eq : ∀ x' y' t', lineSoliton s κ p x' y' t' = κ ^ 2 * sechProfile (θ x' y' t') := by
    intro x' y' t'; unfold lineSoliton sechProfile; dsimp [θ, c]; ring
  have hθt : ∀ x', HasDerivAt (fun t' => θ x' y t') (-κ * c) t := by
    intro x'
    have h := ((hasDerivAt_const t (x' + p * y)).fun_sub
      ((hasDerivAt_id' t).const_mul c)).const_mul κ
    convert h using 1; ring
  have hθx : ∀ x', HasDerivAt (fun ξ => θ ξ y t) κ x' := by
    intro x'
    have h := (((hasDerivAt_id' x').add_const (p * y)).sub_const (c * t)).const_mul κ
    convert h using 1; ring
  have hθy : ∀ y', HasDerivAt (fun η => θ x η t) (κ * p) y' := by
    intro y'
    have h := (((hasDerivAt_const y' x).fun_add ((hasDerivAt_id' y').const_mul p)).sub_const
      (c * t)).const_mul κ
    convert h using 1; ring
  refine ⟨u_t, u_x, u_xx, u_xxx, u_y, flux_x, u_yy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x'
    have h := ((hasDerivAt_sechProfile (θ x' y t)).comp t (hθt x')).const_mul (κ ^ 2)
    have hfn : (fun t' => lineSoliton s κ p x' y t') =
        (fun t' => κ ^ 2 * sechProfile (θ x' y t')) := funext (fun t' => hu_eq x' y t')
    rw [hfn]
    convert h using 1; dsimp [u_t]; ring
  · intro x'
    have h := ((hasDerivAt_sechProfile (θ x' y t)).comp x' (hθx x')).const_mul (κ ^ 2)
    have hfn : (fun ξ => lineSoliton s κ p ξ y t) =
        (fun ξ => κ ^ 2 * sechProfile (θ ξ y t)) := funext (fun ξ => hu_eq ξ y t)
    rw [hfn]
    convert h using 1; dsimp [u_x]; ring
  · intro x'
    have h := ((hasDerivAt_sechProfile1 (θ x' y t)).comp x' (hθx x')).const_mul (κ ^ 3)
    convert h using 1; dsimp [u_xx]; ring
  · intro x'
    have h := ((hasDerivAt_sechProfile2 (θ x' y t)).comp x' (hθx x')).const_mul (κ ^ 4)
    convert h using 1; dsimp [u_xxx]; ring
  · have hflux_eq : (fun x' => u_t x' + 6 * lineSoliton s κ p x' y t * u_x x' + u_xxx x') =
        (fun x' => -3 * s * p ^ 2 * κ ^ 3 * sechProfile1 (θ x' y t)) := by
      funext x'
      rw [hu_eq x' y t]
      dsimp only [u_t, u_x, u_xxx, c, lineSolitonSpeed]
      have hode := sechProfile_ode3 (θ x' y t)
      calc
        -(4 * κ ^ 2 + 3 * s * p ^ 2) * κ ^ 3 * sechProfile1 (θ x' y t) +
            6 * (κ ^ 2 * sechProfile (θ x' y t)) * (κ ^ 3 * sechProfile1 (θ x' y t)) +
            κ ^ 5 * sechProfile3 (θ x' y t)
          = -3 * s * p ^ 2 * κ ^ 3 * sechProfile1 (θ x' y t) +
              κ ^ 5 * (sechProfile3 (θ x' y t) +
                6 * sechProfile (θ x' y t) * sechProfile1 (θ x' y t) -
                4 * sechProfile1 (θ x' y t)) := by ring
        _ = -3 * s * p ^ 2 * κ ^ 3 * sechProfile1 (θ x' y t) := by rw [hode]; ring
    rw [hflux_eq]
    have h := ((hasDerivAt_sechProfile1 (θ x y t)).comp x (hθx x)).const_mul
      (-3 * s * p ^ 2 * κ ^ 3)
    convert h using 1; dsimp [flux_x]; ring
  · intro y'
    have h := ((hasDerivAt_sechProfile (θ x y' t)).comp y' (hθy y')).const_mul (κ ^ 2)
    have hfn : (fun η => lineSoliton s κ p x η t) =
        (fun η => κ ^ 2 * sechProfile (θ x η t)) := funext (fun η => hu_eq x η t)
    rw [hfn]
    convert h using 1; dsimp [u_y]; ring
  · have h := ((hasDerivAt_sechProfile1 (θ x y t)).comp y (hθy y)).const_mul (p * κ ^ 3)
    convert h using 1; dsimp [u_yy]; ring
  · dsimp [flux_x, u_yy]; ring

/-- **1D KdV soliton solves both KP-I and KP-II:**
Specializing `p = 0`, the 1D KdV 1-soliton `2 κ^2 sech^2(κ (x - 4 κ^2 t))` solves the KP equation
for every dispersion parameter `s` (in particular both KP-I `s = -1` and KP-II `s = +1`). -/
theorem kdv_soliton_solves_kp (s κ x y t : ℝ) :
    SolvesKPAt s (fun x' _ t' => 2 * κ ^ 2 * (sech (κ * (x' - 4 * κ ^ 2 * t'))) ^ 2) x y t := by
  have h := kp_line_soliton_exact s κ 0 x y t
  have hfn : lineSoliton s κ 0 =
      (fun x' _ t' => 2 * κ ^ 2 * (sech (κ * (x' - 4 * κ ^ 2 * t'))) ^ 2) := by
    funext x' y' t'
    unfold lineSoliton lineSolitonSpeed
    ring_nf
  rwa [hfn] at h

/-- Hirota soliton angular frequency `ω(κ, p) = κ c(κ, p) = 4 κ^3 + 3 s κ p^2`
of the oblique phase `θ = κ x + (κ p) y - ω t`. -/
def lineSolitonFreq (s κ p : ℝ) : ℝ := κ * lineSolitonSpeed s κ p

/-- **Exact 3-soliton Y-junction resonance identity:**
For a resonant wavevector triad `κ₃ = κ₁ + κ₂`, `κ₃ p₃ = κ₁ p₁ + κ₂ p₂`, the frequency mismatch
factors cleanly as
`ω₁ + ω₂ - ω₃ = (3 κ₁ κ₂ / (κ₁ + κ₂)) (s (p₁ - p₂)^2 - 4 (κ₁ + κ₂)^2)`. -/
theorem kp_three_soliton_resonance_identity (s κ₁ κ₂ p₁ p₂ : ℝ) (hsum : κ₁ + κ₂ ≠ 0) :
    let κ₃ := κ₁ + κ₂
    let p₃ := (κ₁ * p₁ + κ₂ * p₂) / (κ₁ + κ₂)
    lineSolitonFreq s κ₁ p₁ + lineSolitonFreq s κ₂ p₂ - lineSolitonFreq s κ₃ p₃ =
      3 * κ₁ * κ₂ / (κ₁ + κ₂) * (s * (p₁ - p₂) ^ 2 - 4 * (κ₁ + κ₂) ^ 2) := by
  dsimp only
  unfold lineSolitonFreq lineSolitonSpeed
  field_simp [hsum]
  ring

/-- **KP-II Miles 3-soliton resonance (Y-junction) criterion:**
In KP-II (`s = +1`), two oblique solitons with `κ₁, κ₂ > 0` satisfy the exact 3-wave Y-junction
resonance condition `ω₁ + ω₂ = ω₃` if and only if `|p₁ - p₂| = 2 (κ₁ + κ₂)`. -/
theorem kp2_miles_resonance_iff {κ₁ κ₂ p₁ p₂ : ℝ} (h1 : 0 < κ₁) (h2 : 0 < κ₂) :
    let κ₃ := κ₁ + κ₂
    let p₃ := (κ₁ * p₁ + κ₂ * p₂) / (κ₁ + κ₂)
    lineSolitonFreq 1 κ₁ p₁ + lineSolitonFreq 1 κ₂ p₂ = lineSolitonFreq 1 κ₃ p₃ ↔
      |p₁ - p₂| = 2 * (κ₁ + κ₂) := by
  have hsum : κ₁ + κ₂ ≠ 0 := (add_pos h1 h2).ne'
  have hpos : 0 < 3 * κ₁ * κ₂ / (κ₁ + κ₂) := by positivity
  have hid := kp_three_soliton_resonance_identity 1 κ₁ κ₂ p₁ p₂ hsum
  dsimp only at hid ⊢
  constructor
  · intro heq
    have hzero : 3 * κ₁ * κ₂ / (κ₁ + κ₂) * (1 * (p₁ - p₂) ^ 2 - 4 * (κ₁ + κ₂) ^ 2) = 0 := by
      linarith
    have hfac : |p₁ - p₂| ^ 2 = (2 * (κ₁ + κ₂)) ^ 2 := by
      rw [sq_abs]
      rcases mul_eq_zero.mp hzero with hbad | hok
      · exact absurd hbad hpos.ne'
      · linarith
    have hnn1 : 0 ≤ |p₁ - p₂| := abs_nonneg _
    have hnn2 : 0 ≤ 2 * (κ₁ + κ₂) := by linarith
    nlinarith
  · intro habs
    have hsq : (p₁ - p₂) ^ 2 = (2 * (κ₁ + κ₂)) ^ 2 := by
      rw [← sq_abs (p₁ - p₂), habs]
    have hzero : 1 * (p₁ - p₂) ^ 2 - 4 * (κ₁ + κ₂) ^ 2 = 0 := by linarith
    rw [hzero, mul_zero] at hid
    linarith

/-- **Absence of 3-soliton Y-junction resonance in KP-I (`s = -1`):**
For `κ₁, κ₂ > 0`, the frequency mismatch is strictly negative (`ω₁ + ω₂ < ω₃`), forbidding
real Y-junction line-soliton triads in KP-I. -/
theorem kp1_no_three_soliton_resonance {κ₁ κ₂ p₁ p₂ : ℝ} (h1 : 0 < κ₁) (h2 : 0 < κ₂) :
    let κ₃ := κ₁ + κ₂
    let p₃ := (κ₁ * p₁ + κ₂ * p₂) / (κ₁ + κ₂)
    lineSolitonFreq (-1) κ₁ p₁ + lineSolitonFreq (-1) κ₂ p₂ < lineSolitonFreq (-1) κ₃ p₃ := by
  have hsum : κ₁ + κ₂ ≠ 0 := (add_pos h1 h2).ne'
  have hpos : 0 < 3 * κ₁ * κ₂ / (κ₁ + κ₂) := by positivity
  have hid := kp_three_soliton_resonance_identity (-1) κ₁ κ₂ p₁ p₂ hsum
  dsimp only at hid ⊢
  have hneg : (-1 : ℝ) * (p₁ - p₂) ^ 2 - 4 * (κ₁ + κ₂) ^ 2 < 0 := by
    have h1' : 0 ≤ (p₁ - p₂) ^ 2 := sq_nonneg _
    have h2' : 0 < (κ₁ + κ₂) ^ 2 := sq_pos_of_pos (add_pos h1 h2)
    linarith
  have hprod : 3 * κ₁ * κ₂ / (κ₁ + κ₂) * ((-1 : ℝ) * (p₁ - p₂) ^ 2 - 4 * (κ₁ + κ₂) ^ 2) < 0 :=
    mul_neg_of_pos_of_neg hpos hneg
  linarith

/-! ## Section 3: Kadomtsev–Petviashvili Transverse Stability / Instability Dichotomy (1970) -/

/-- Stationary KdV soliton profile `u₀(ξ) = 2 κ^2 sech^2(κ ξ)` moving at speed `c = 4 κ^2`. -/
def kdvSoliton (κ ξ : ℝ) : ℝ := 2 * κ ^ 2 * (sech (κ * ξ)) ^ 2

/-- First spatial derivative `u₀'(ξ)`. -/
def kdvSolitonDeriv (κ ξ : ℝ) : ℝ := κ ^ 3 * sechProfile1 (κ * ξ)

/-- Second spatial derivative `u₀''(ξ)`. -/
def kdvSolitonDeriv2 (κ ξ : ℝ) : ℝ := κ ^ 4 * sechProfile2 (κ * ξ)

/-- Third spatial derivative `u₀'''(ξ)`. -/
def kdvSolitonDeriv3 (κ ξ : ℝ) : ℝ := κ ^ 5 * sechProfile3 (κ * ξ)

/-- Fourth spatial derivative `u₀''''(ξ)`. -/
def kdvSolitonDeriv4 (κ ξ : ℝ) : ℝ := κ ^ 6 * sechProfile4 (κ * ξ)

/-- Stationary KdV soliton parameterized by wave speed `c > 0`:
`u_sol(c, ξ) = (c/2) sech^2((√c / 2) ξ)`. -/
def kdvSolitonBySpeed (c ξ : ℝ) : ℝ := (c / 2) * (sech (Real.sqrt c / 2 * ξ)) ^ 2

lemma kdvSolitonBySpeed_eq {κ : ℝ} (hκ : 0 < κ) (ξ : ℝ) :
    kdvSolitonBySpeed (4 * κ ^ 2) ξ = kdvSoliton κ ξ := by
  unfold kdvSolitonBySpeed kdvSoliton
  have hsq : Real.sqrt (4 * κ ^ 2) = 2 * κ := by
    rw [show (4 * κ ^ 2 : ℝ) = (2 * κ) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [hsq]
  ring_nf

lemma hasDerivAt_kdvSoliton (κ ξ : ℝ) :
    HasDerivAt (kdvSoliton κ) (kdvSolitonDeriv κ ξ) ξ := by
  have hfn : kdvSoliton κ = fun w => κ ^ 2 * sechProfile (κ * w) := by
    funext w; unfold kdvSoliton sechProfile; ring
  rw [hfn]
  have h := (hasDerivAt_comp_fn ((hasDerivAt_id' ξ).const_mul κ)
    (hasDerivAt_sechProfile (κ * ξ))).const_mul (κ ^ 2)
  convert h using 1; unfold kdvSolitonDeriv; ring

lemma hasDerivAt_kdvSolitonDeriv (κ ξ : ℝ) :
    HasDerivAt (kdvSolitonDeriv κ) (kdvSolitonDeriv2 κ ξ) ξ := by
  have h := (hasDerivAt_comp_fn ((hasDerivAt_id' ξ).const_mul κ)
    (hasDerivAt_sechProfile1 (κ * ξ))).const_mul (κ ^ 3)
  change HasDerivAt (fun w => κ ^ 3 * sechProfile1 (κ * w)) (kdvSolitonDeriv2 κ ξ) ξ
  convert h using 1; unfold kdvSolitonDeriv2; ring

lemma hasDerivAt_kdvSolitonDeriv2 (κ ξ : ℝ) :
    HasDerivAt (kdvSolitonDeriv2 κ) (kdvSolitonDeriv3 κ ξ) ξ := by
  have h := (hasDerivAt_comp_fn ((hasDerivAt_id' ξ).const_mul κ)
    (hasDerivAt_sechProfile2 (κ * ξ))).const_mul (κ ^ 4)
  change HasDerivAt (fun w => κ ^ 4 * sechProfile2 (κ * w)) (kdvSolitonDeriv3 κ ξ) ξ
  convert h using 1; unfold kdvSolitonDeriv3; ring

lemma hasDerivAt_kdvSolitonDeriv3 (κ ξ : ℝ) :
    HasDerivAt (kdvSolitonDeriv3 κ) (kdvSolitonDeriv4 κ ξ) ξ := by
  have h := (hasDerivAt_comp_fn ((hasDerivAt_id' ξ).const_mul κ)
    (hasDerivAt_sechProfile3 (κ * ξ))).const_mul (κ ^ 5)
  change HasDerivAt (fun w => κ ^ 5 * sechProfile3 (κ * w)) (kdvSolitonDeriv4 κ ξ) ξ
  convert h using 1; unfold kdvSolitonDeriv4; ring

/-- Integrated stationary KdV ODE: `u₀'' + 3 u₀^2 - 4 κ^2 u₀ = 0`. -/
theorem kdvSoliton_second_order_ode (κ ξ : ℝ) :
    kdvSolitonDeriv2 κ ξ + 3 * (kdvSoliton κ ξ) ^ 2 - 4 * κ ^ 2 * kdvSoliton κ ξ = 0 := by
  unfold kdvSolitonDeriv2 kdvSoliton
  have h := sechProfile_ode2 (κ * ξ)
  unfold sechProfile at h
  calc
    κ ^ 4 * sechProfile2 (κ * ξ) + 3 * (2 * κ ^ 2 * sech (κ * ξ) ^ 2) ^ 2 -
        4 * κ ^ 2 * (2 * κ ^ 2 * sech (κ * ξ) ^ 2)
      = κ ^ 4 * (sechProfile2 (κ * ξ) + 3 * (2 * sech (κ * ξ) ^ 2) ^ 2 -
          4 * (2 * sech (κ * ξ) ^ 2)) := by ring
    _ = 0 := by rw [h, mul_zero]

/-- Stationary KdV ODE: `u₀''' + (6 u₀ - 4 κ^2) u₀' = 0`. -/
theorem kdvSoliton_third_order_ode (κ ξ : ℝ) :
    kdvSolitonDeriv3 κ ξ + (6 * kdvSoliton κ ξ - 4 * κ ^ 2) * kdvSolitonDeriv κ ξ = 0 := by
  unfold kdvSolitonDeriv3 kdvSolitonDeriv kdvSoliton
  have h := sechProfile_ode3 (κ * ξ)
  unfold sechProfile at h
  calc
    κ ^ 5 * sechProfile3 (κ * ξ) +
        (6 * (2 * κ ^ 2 * sech (κ * ξ) ^ 2) - 4 * κ ^ 2) * (κ ^ 3 * sechProfile1 (κ * ξ))
      = κ ^ 5 * (sechProfile3 (κ * ξ) +
          6 * (2 * sech (κ * ξ) ^ 2) * sechProfile1 (κ * ξ) -
          4 * sechProfile1 (κ * ξ)) := by ring
    _ = 0 := by rw [h, mul_zero]

/-- Self-adjoint Schrödinger operator arising in the KdV linearization around `u₀`:
`M[g] = g'' + (6 u₀ - 4 κ^2) g`. -/
def kdvSchrodingerOp (κ : ℝ) (g g'' : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  g'' ξ + (6 * kdvSoliton κ ξ - 4 * κ ^ 2) * g ξ

/-- Linearized KdV operator `L[g] = ∂_ξ (M[g]) = g''' + (6 u₀ - 4 κ^2) g' + 6 u₀' g`. -/
def kdvLinearOp (κ : ℝ) (g g' g''' : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  g''' ξ + (6 * kdvSoliton κ ξ - 4 * κ ^ 2) * g' ξ + 6 * kdvSolitonDeriv κ ξ * g ξ

/-- Formal `L^2`-adjoint of the linearized KdV operator:
`L^*[h] = -M[h'] = -h''' + (4 κ^2 - 6 u₀) h'`. -/
def kdvAdjointOp (κ : ℝ) (h' h''' : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -h''' ξ + (4 * κ ^ 2 - 6 * kdvSoliton κ ξ) * h' ξ

/-- **Translation zero mode for `M`:** `M[u₀'] = u₀''' + (6 u₀ - 4 κ^2) u₀' = 0`. -/
theorem kdv_schrodinger_translation_zero_mode (κ ξ : ℝ) :
    kdvSchrodingerOp κ (kdvSolitonDeriv κ) (kdvSolitonDeriv3 κ) ξ = 0 :=
  kdvSoliton_third_order_ode κ ξ

/-- **Translation zero mode for `L`:** `L[u₀'] = ∂_ξ(M[u₀']) = 0` everywhere on `ℝ`. -/
theorem kdv_translation_zero_mode (κ ξ : ℝ) :
    kdvLinearOp κ (kdvSolitonDeriv κ) (kdvSolitonDeriv2 κ) (kdvSolitonDeriv4 κ) ξ = 0 := by
  have hconst : kdvSchrodingerOp κ (kdvSolitonDeriv κ) (kdvSolitonDeriv3 κ) = fun _ => 0 :=
    funext (kdv_schrodinger_translation_zero_mode κ)
  have hd0 : HasDerivAt (kdvSchrodingerOp κ (kdvSolitonDeriv κ) (kdvSolitonDeriv3 κ)) 0 ξ := by
    rw [hconst]; exact hasDerivAt_const ξ 0
  have hd1 : HasDerivAt (kdvSchrodingerOp κ (kdvSolitonDeriv κ) (kdvSolitonDeriv3 κ))
      (kdvLinearOp κ (kdvSolitonDeriv κ) (kdvSolitonDeriv2 κ) (kdvSolitonDeriv4 κ) ξ) ξ := by
    have h1 := hasDerivAt_kdvSolitonDeriv3 κ ξ
    have h2 := (((hasDerivAt_kdvSoliton κ ξ).const_mul 6).sub_const (4 * κ ^ 2)).fun_mul
      (hasDerivAt_kdvSolitonDeriv κ ξ)
    change HasDerivAt
      (fun w => kdvSolitonDeriv3 κ w + (6 * kdvSoliton κ w - 4 * κ ^ 2) * kdvSolitonDeriv κ w)
      (kdvLinearOp κ (kdvSolitonDeriv κ) (kdvSolitonDeriv2 κ) (kdvSolitonDeriv4 κ) ξ) ξ
    convert h1.fun_add h2 using 1; unfold kdvLinearOp; ring
  exact hd1.unique hd0

/-- **Adjoint zero mode for `L^*`:** the soliton profile `u₀` itself lies in `ker L^*`,
`L^*[u₀] = -u₀''' + (4 κ^2 - 6 u₀) u₀' = 0`. -/
theorem kdv_adjoint_zero_mode (κ ξ : ℝ) :
    kdvAdjointOp κ (kdvSolitonDeriv κ) (kdvSolitonDeriv3 κ) ξ = 0 := by
  unfold kdvAdjointOp
  have h := kdvSoliton_third_order_ode κ ξ
  linarith

/-- Speed variation of the KdV soliton `v₀(ξ) = (∂u_sol / ∂c)|_{c = 4 κ^2}
= (1/2) sech^2(κ ξ) (1 - κ ξ tanh(κ ξ))`. -/
def solitonSpeedDeriv (κ ξ : ℝ) : ℝ :=
  (1 / 2) * (sech (κ * ξ)) ^ 2 * (1 - κ * ξ * Real.tanh (κ * ξ))

/-- First spatial derivative `v₀'(ξ)`. -/
def solitonSpeedDeriv1 (κ ξ : ℝ) : ℝ :=
  (1 / (4 * κ ^ 2)) * ((3 / 2) * kdvSolitonDeriv κ ξ + (1 / 2) * ξ * kdvSolitonDeriv2 κ ξ)

/-- Second spatial derivative `v₀''(ξ)`. -/
def solitonSpeedDeriv2 (κ ξ : ℝ) : ℝ :=
  (1 / (4 * κ ^ 2)) * (2 * kdvSolitonDeriv2 κ ξ + (1 / 2) * ξ * kdvSolitonDeriv3 κ ξ)

/-- Third spatial derivative `v₀'''(ξ)`. -/
def solitonSpeedDeriv3 (κ ξ : ℝ) : ℝ :=
  (1 / (4 * κ ^ 2)) * ((5 / 2) * kdvSolitonDeriv3 κ ξ + (1 / 2) * ξ * kdvSolitonDeriv4 κ ξ)

lemma solitonSpeedDeriv_eq_profile {κ : ℝ} (hκ : κ ≠ 0) (ξ : ℝ) :
    solitonSpeedDeriv κ ξ =
      (1 / (4 * κ ^ 2)) * (kdvSoliton κ ξ + (1 / 2) * ξ * kdvSolitonDeriv κ ξ) := by
  unfold solitonSpeedDeriv kdvSoliton kdvSolitonDeriv sechProfile1
  field_simp [hκ]
  ring

/-- `solitonSpeedDeriv κ ξ` is literally the derivative of `kdvSolitonBySpeed c ξ`
with respect to the wave speed `c` at `c = 4 κ^2`. -/
theorem solitonSpeedDeriv_eq_deriv_speed {κ : ℝ} (hκ : 0 < κ) (ξ : ℝ) :
    HasDerivAt (fun c => kdvSolitonBySpeed c ξ) (solitonSpeedDeriv κ ξ) (4 * κ ^ 2) := by
  have hc : (4 * κ ^ 2 : ℝ) ≠ 0 := by positivity
  have hsq : Real.sqrt (4 * κ ^ 2) = 2 * κ := by
    rw [show (4 * κ ^ 2 : ℝ) = (2 * κ) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hsqrt : HasDerivAt Real.sqrt (1 / (4 * κ)) (4 * κ ^ 2) := by
    have hpow : HasDerivAt (fun c : ℝ => c ^ ((1 : ℝ) / 2))
        (((1 : ℝ) / 2) * (4 * κ ^ 2) ^ ((1 : ℝ) / 2 - 1)) (4 * κ ^ 2) :=
      Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (x := 4 * κ ^ 2) (Or.inl hc)
    have hEq : Real.sqrt =ᶠ[𝓝 (4 * κ ^ 2)] (fun c : ℝ => c ^ ((1 : ℝ) / 2)) := by
      filter_upwards [eventually_gt_nhds (by positivity : (0 : ℝ) < 4 * κ ^ 2)] with c hc'
      exact Real.sqrt_eq_rpow c
    have h1 := hpow.congr_of_eventuallyEq hEq
    convert h1 using 1
    have hpow_neg : (4 * κ ^ 2 : ℝ) ^ ((1 : ℝ) / 2 - 1) = (2 * κ)⁻¹ := by
      rw [show ((1 : ℝ) / 2 - 1 : ℝ) = -((1 : ℝ) / 2) by norm_num,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * κ ^ 2), ← Real.sqrt_eq_rpow, hsq]
    rw [hpow_neg]
    field_simp [hκ.ne']
    ring
  have harg : HasDerivAt (fun c => Real.sqrt c / 2 * ξ) (ξ / (8 * κ)) (4 * κ ^ 2) := by
    have h1 := (hsqrt.div_const 2).mul_const ξ
    convert h1 using 1
    field_simp [hκ.ne']
    ring
  have heq : Real.sqrt (4 * κ ^ 2) / 2 * ξ = κ * ξ := by rw [hsq]; ring
  have hsech : HasDerivAt (fun c => (sech (Real.sqrt c / 2 * ξ)) ^ 2)
      (-2 * (sech (κ * ξ)) ^ 2 * Real.tanh (κ * ξ) * (ξ / (8 * κ))) (4 * κ ^ 2) := by
    have hcomp := (hasDerivAt_sech_sq (Real.sqrt (4 * κ ^ 2) / 2 * ξ)).comp (4 * κ ^ 2) harg
    rw [heq] at hcomp
    exact hcomp
  have hlin : HasDerivAt (fun c : ℝ => c / 2) (1 / 2) (4 * κ ^ 2) := by
    have h := (hasDerivAt_id' (4 * κ ^ 2)).div_const 2
    convert h using 1
  have hprod := hlin.fun_mul hsech
  change HasDerivAt (fun c => (c / 2) * (sech (Real.sqrt c / 2 * ξ)) ^ 2)
    (solitonSpeedDeriv κ ξ) (4 * κ ^ 2)
  convert hprod using 1
  rw [heq]
  unfold solitonSpeedDeriv
  field_simp [hκ.ne']
  ring

lemma hasDerivAt_solitonSpeedDeriv {κ : ℝ} (hκ : κ ≠ 0) (ξ : ℝ) :
    HasDerivAt (solitonSpeedDeriv κ) (solitonSpeedDeriv1 κ ξ) ξ := by
  have hfn : solitonSpeedDeriv κ =
      fun w => (1 / (4 * κ ^ 2)) * (kdvSoliton κ w + (1 / 2) * w * kdvSolitonDeriv κ w) :=
    funext (solitonSpeedDeriv_eq_profile hκ)
  rw [hfn]
  have h1 := hasDerivAt_kdvSoliton κ ξ
  have h2 := ((hasDerivAt_id' ξ).const_mul (1 / 2)).fun_mul (hasDerivAt_kdvSolitonDeriv κ ξ)
  have h := (h1.fun_add h2).const_mul (1 / (4 * κ ^ 2))
  convert h using 1
  unfold solitonSpeedDeriv1; ring

lemma hasDerivAt_solitonSpeedDeriv1 (κ ξ : ℝ) :
    HasDerivAt (solitonSpeedDeriv1 κ) (solitonSpeedDeriv2 κ ξ) ξ := by
  have h1 := (hasDerivAt_kdvSolitonDeriv κ ξ).const_mul (3 / 2)
  have h2 := ((hasDerivAt_id' ξ).const_mul (1 / 2)).fun_mul (hasDerivAt_kdvSolitonDeriv2 κ ξ)
  have h := (h1.fun_add h2).const_mul (1 / (4 * κ ^ 2))
  change HasDerivAt
    (fun w => (1 / (4 * κ ^ 2)) * ((3 / 2) * kdvSolitonDeriv κ w +
      (1 / 2) * w * kdvSolitonDeriv2 κ w))
    (solitonSpeedDeriv2 κ ξ) ξ
  convert h using 1; unfold solitonSpeedDeriv2; ring

lemma hasDerivAt_solitonSpeedDeriv2 (κ ξ : ℝ) :
    HasDerivAt (solitonSpeedDeriv2 κ) (solitonSpeedDeriv3 κ ξ) ξ := by
  have h1 := (hasDerivAt_kdvSolitonDeriv2 κ ξ).const_mul 2
  have h2 := ((hasDerivAt_id' ξ).const_mul (1 / 2)).fun_mul (hasDerivAt_kdvSolitonDeriv3 κ ξ)
  have h := (h1.fun_add h2).const_mul (1 / (4 * κ ^ 2))
  change HasDerivAt
    (fun w => (1 / (4 * κ ^ 2)) * (2 * kdvSolitonDeriv2 κ w +
      (1 / 2) * w * kdvSolitonDeriv3 κ w))
    (solitonSpeedDeriv3 κ ξ) ξ
  convert h using 1; unfold solitonSpeedDeriv3; ring

/-- **Generalized zero mode for `M`:** `M[v₀] = u₀` everywhere on `ℝ` (`κ ≠ 0`). -/
theorem kdv_schrodinger_speed_mode {κ : ℝ} (hκ : κ ≠ 0) (ξ : ℝ) :
    kdvSchrodingerOp κ (solitonSpeedDeriv κ) (solitonSpeedDeriv2 κ) ξ = kdvSoliton κ ξ := by
  unfold kdvSchrodingerOp solitonSpeedDeriv2
  rw [solitonSpeedDeriv_eq_profile hκ]
  have h2 := kdvSoliton_second_order_ode κ ξ
  have h3 := kdvSoliton_third_order_ode κ ξ
  have h4κ : 4 * κ ^ 2 ≠ 0 := by positivity
  field_simp [h4κ]
  have hcomb :
      2 * kdvSolitonDeriv2 κ ξ + 6 * (kdvSoliton κ ξ) ^ 2 - 4 * κ ^ 2 * kdvSoliton κ ξ =
        4 * κ ^ 2 * kdvSoliton κ ξ := by linarith
  have hmain :
      (2 * kdvSolitonDeriv2 κ ξ + (1 / 2) * ξ * kdvSolitonDeriv3 κ ξ) +
        (6 * kdvSoliton κ ξ - 4 * κ ^ 2) * (kdvSoliton κ ξ + (1 / 2) * ξ * kdvSolitonDeriv κ ξ) =
      4 * κ ^ 2 * kdvSoliton κ ξ := by
    calc
      (2 * kdvSolitonDeriv2 κ ξ + (1 / 2) * ξ * kdvSolitonDeriv3 κ ξ) +
          (6 * kdvSoliton κ ξ - 4 * κ ^ 2) *
            (kdvSoliton κ ξ + (1 / 2) * ξ * kdvSolitonDeriv κ ξ)
        = (2 * kdvSolitonDeriv2 κ ξ + 6 * (kdvSoliton κ ξ) ^ 2 - 4 * κ ^ 2 * kdvSoliton κ ξ) +
            (1 / 2) * ξ * (kdvSolitonDeriv3 κ ξ +
              (6 * kdvSoliton κ ξ - 4 * κ ^ 2) * kdvSolitonDeriv κ ξ) := by ring
      _ = 4 * κ ^ 2 * kdvSoliton κ ξ := by rw [hcomb, h3]; ring
  linarith

/-- **Generalized zero mode for `L`:** `L[v₀] = ∂_ξ (M[v₀]) = u₀'` everywhere on `ℝ` (`κ ≠ 0`). -/
theorem kdv_linear_speed_mode {κ : ℝ} (hκ : κ ≠ 0) (ξ : ℝ) :
    kdvLinearOp κ (solitonSpeedDeriv κ) (solitonSpeedDeriv1 κ) (solitonSpeedDeriv3 κ) ξ =
      kdvSolitonDeriv κ ξ := by
  have heq : kdvSchrodingerOp κ (solitonSpeedDeriv κ) (solitonSpeedDeriv2 κ) = kdvSoliton κ :=
    funext (kdv_schrodinger_speed_mode hκ)
  have hd_rhs : HasDerivAt (kdvSchrodingerOp κ (solitonSpeedDeriv κ) (solitonSpeedDeriv2 κ))
      (kdvSolitonDeriv κ ξ) ξ := by
    rw [heq]; exact hasDerivAt_kdvSoliton κ ξ
  have hd_lhs : HasDerivAt (kdvSchrodingerOp κ (solitonSpeedDeriv κ) (solitonSpeedDeriv2 κ))
      (kdvLinearOp κ (solitonSpeedDeriv κ) (solitonSpeedDeriv1 κ) (solitonSpeedDeriv3 κ) ξ) ξ := by
    have h1 := hasDerivAt_solitonSpeedDeriv2 κ ξ
    have h2 := (((hasDerivAt_kdvSoliton κ ξ).const_mul 6).sub_const (4 * κ ^ 2)).fun_mul
      (hasDerivAt_solitonSpeedDeriv hκ ξ)
    change HasDerivAt
      (fun w => solitonSpeedDeriv2 κ w +
        (6 * kdvSoliton κ w - 4 * κ ^ 2) * solitonSpeedDeriv κ w)
      (kdvLinearOp κ (solitonSpeedDeriv κ) (solitonSpeedDeriv1 κ) (solitonSpeedDeriv3 κ) ξ) ξ
    convert h1.fun_add h2 using 1; unfold kdvLinearOp; ring
  exact hd_lhs.unique hd_rhs

/-! ### Exact KdV Soliton Integrals (`∫ u₀`, `∫ u₀^2`, `∫ u₀ v₀`) -/

lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have heq : ∀ x : ℝ, Real.tanh x = (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
    intro x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have hmul : Real.exp (-2 * x) = Real.exp (-x) / Real.exp x := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [hmul]
    have hden : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
    field_simp [hpos, hden]
  have hexp : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have hlim : Tendsto (fun x : ℝ => (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hexp).div (tendsto_const_nhds.add hexp) (by norm_num)
  have hfn : Real.tanh = fun x : ℝ => (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) :=
    funext heq
  rw [hfn]
  simpa using hlim

lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have heq : Real.tanh = fun x => -Real.tanh (-x) := by
    funext x
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]
    ring
  rw [heq]
  have h := (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg
  simpa using h

lemma tendsto_mul_sech_pow_four_atTop :
    Tendsto (fun x : ℝ => x * (sech x) ^ 4) atTop (𝓝 0) := by
  have hle : ∀ x : ℝ, 0 ≤ x → |x * (sech x) ^ 4| ≤ 16 * (x * Real.exp (-x)) := by
    intro x hx
    rw [abs_of_nonneg (mul_nonneg hx (pow_nonneg (sech_pos x).le 4))]
    have hsech : sech x ≤ 2 * Real.exp (-x) := by
      unfold sech
      have hcosh : Real.exp x / 2 ≤ Real.cosh x := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)]
      rw [Real.exp_neg]
      calc
        (Real.cosh x)⁻¹ ≤ (Real.exp x / 2)⁻¹ :=
          inv_anti₀ (div_pos (Real.exp_pos x) (by norm_num)) hcosh
        _ = 2 * (Real.exp x)⁻¹ := by rw [inv_div, div_eq_mul_inv]
    have hsech4 : (sech x) ^ 4 ≤ 16 * Real.exp (-x) := by
      have hexp1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexp0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
      calc
        (sech x) ^ 4 ≤ (2 * Real.exp (-x)) ^ 4 :=
          pow_le_pow_left₀ (sech_pos x).le hsech 4
        _ = 16 * Real.exp (-x) * (Real.exp (-x)) ^ 3 := by ring
        _ ≤ 16 * Real.exp (-x) * 1 := by
          gcongr
          exact pow_le_one₀ hexp0 hexp1
        _ = 16 * Real.exp (-x) := by ring
    nlinarith
  have hxexp : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa using h
  refine squeeze_zero_norm' ?_ (by simpa using hxexp.const_mul (16 : ℝ))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simpa [Real.norm_eq_abs] using hle x hx

lemma tendsto_mul_sech_pow_four_atBot :
    Tendsto (fun x : ℝ => x * (sech x) ^ 4) atBot (𝓝 0) := by
  have heq : (fun x : ℝ => x * (sech x) ^ 4) = fun x => -((-x) * (sech (-x)) ^ 4) := by
    funext x
    unfold sech
    rw [Real.cosh_neg]
    ring
  rw [heq]
  simpa using (tendsto_mul_sech_pow_four_atTop.comp tendsto_neg_atBot_atTop).neg

lemma integrable_of_even_nonneg_hasDerivAt {f F : ℝ → ℝ} {L : ℝ}
    (hF : ∀ x, HasDerivAt F (f x) x)
    (hnonneg : ∀ x, 0 ≤ f x)
    (heven : ∀ x, f (-x) = f x)
    (hTop : Tendsto F atTop (𝓝 L)) :
    Integrable f := by
  have hf_Ioi : IntegrableOn f (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ))
      (fun x _ => hF x) (fun x _ => hnonneg x) hTop
  have hf_Ici : IntegrableOn f (Ici (0 : ℝ)) :=
    hf_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hf_Iio : IntegrableOn f (Iio (0 : ℝ)) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := f) (s := Ioi (0 : ℝ))
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
    have hcomp : f ∘ Neg.neg = f := funext heven
    rw [hpre, hcomp] at hmp
    exact hmp.mpr hf_Ioi
  rw [← integrableOn_univ]
  have huniv : (univ : Set ℝ) = Iio (0 : ℝ) ∪ Ici (0 : ℝ) := by ext x; simp
  rw [huniv]
  exact hf_Iio.union hf_Ici

/-- **Exact KdV soliton mass integral:** `∫_{-∞}^{∞} 2 κ^2 sech^2(κ ξ) dξ = 4 κ` (`κ > 0`). -/
theorem kdv_soliton_mass_integral {κ : ℝ} (hκ : 0 < κ) :
    ∫ ξ : ℝ, kdvSoliton κ ξ = 4 * κ := by
  let F : ℝ → ℝ := fun ξ => 2 * κ * Real.tanh (κ * ξ)
  have hF : ∀ ξ, HasDerivAt F (kdvSoliton κ ξ) ξ := by
    intro ξ
    have h := (hasDerivAt_comp_fn ((hasDerivAt_id' ξ).const_mul κ)
      (hasDerivAt_tanh (κ * ξ))).const_mul (2 * κ)
    convert h using 1; unfold kdvSoliton; ring
  have hTop : Tendsto F atTop (𝓝 (2 * κ)) := by
    have h := (tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hκ)).const_mul (2 * κ)
    simpa [F] using h
  have hBot : Tendsto F atBot (𝓝 (-(2 * κ))) := by
    have h := (tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul (2 * κ)
    simpa [F] using h
  have hint : Integrable (kdvSoliton κ) :=
    integrable_of_even_nonneg_hasDerivAt hF
      (fun ξ => by unfold kdvSoliton; positivity)
      (fun ξ => by unfold kdvSoliton sech; rw [mul_neg, Real.cosh_neg])
      hTop
  have hFTC := integral_of_hasDerivAt_of_tendsto hF hint hBot hTop
  linarith

lemma integrable_kdvSoliton_sq {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun ξ : ℝ => (kdvSoliton κ ξ) ^ 2) := by
  let F : ℝ → ℝ := fun ξ =>
    4 * κ ^ 3 * (Real.tanh (κ * ξ) - (1 / 3) * (Real.tanh (κ * ξ)) ^ 3)
  have hF : ∀ ξ, HasDerivAt F ((kdvSoliton κ ξ) ^ 2) ξ := by
    intro ξ
    have ht := hasDerivAt_comp_fn ((hasDerivAt_id' ξ).const_mul κ) (hasDerivAt_tanh (κ * ξ))
    have h := (ht.fun_sub ((ht.fun_pow 3).const_mul (1 / 3))).const_mul (4 * κ ^ 3)
    convert h using 1
    unfold kdvSoliton
    have hst := sech_sq_add_tanh_sq (κ * ξ)
    have ht2 : (Real.tanh (κ * ξ)) ^ 2 = 1 - (sech (κ * ξ)) ^ 2 := by linarith
    calc
      (2 * κ ^ 2 * sech (κ * ξ) ^ 2) ^ 2
        = 4 * κ ^ 4 * sech (κ * ξ) ^ 2 * sech (κ * ξ) ^ 2 := by ring
      _ = 4 * κ ^ 4 * sech (κ * ξ) ^ 2 * (1 - Real.tanh (κ * ξ) ^ 2) := by rw [ht2]; ring
      _ = 4 * κ ^ 3 * (sech (κ * ξ) ^ 2 * (κ * 1) -
            1 / 3 * (3 * Real.tanh (κ * ξ) ^ 2 * (sech (κ * ξ) ^ 2 * (κ * 1)))) := by ring
  have hTop : Tendsto F atTop (𝓝 ((8 / 3) * κ ^ 3)) := by
    have ht : Tendsto (fun ξ : ℝ => Real.tanh (κ * ξ)) atTop (𝓝 1) :=
      tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hκ)
    have h := (ht.sub ((ht.pow 3).const_mul (1 / 3))).const_mul (4 * κ ^ 3)
    have hval : 4 * κ ^ 3 * ((1 : ℝ) - 1 / 3 * 1 ^ 3) = (8 / 3) * κ ^ 3 := by ring
    rwa [hval] at h
  exact integrable_of_even_nonneg_hasDerivAt hF
    (fun ξ => sq_nonneg _)
    (fun ξ => by unfold kdvSoliton sech; rw [mul_neg, Real.cosh_neg])
    hTop

/-- **Exact KdV soliton momentum (`L^2`) integral:**
`∫_{-∞}^{∞} u₀(ξ)^2 dξ = (16 / 3) κ^3` (`κ > 0`). -/
theorem kdv_soliton_momentum_integral {κ : ℝ} (hκ : 0 < κ) :
    ∫ ξ : ℝ, (kdvSoliton κ ξ) ^ 2 = (16 / 3) * κ ^ 3 := by
  let F : ℝ → ℝ := fun ξ =>
    4 * κ ^ 3 * (Real.tanh (κ * ξ) - (1 / 3) * (Real.tanh (κ * ξ)) ^ 3)
  have hF : ∀ ξ, HasDerivAt F ((kdvSoliton κ ξ) ^ 2) ξ := by
    intro ξ
    have ht := hasDerivAt_comp_fn ((hasDerivAt_id' ξ).const_mul κ) (hasDerivAt_tanh (κ * ξ))
    have h := (ht.fun_sub ((ht.fun_pow 3).const_mul (1 / 3))).const_mul (4 * κ ^ 3)
    convert h using 1
    unfold kdvSoliton
    have hst := sech_sq_add_tanh_sq (κ * ξ)
    have ht2 : (Real.tanh (κ * ξ)) ^ 2 = 1 - (sech (κ * ξ)) ^ 2 := by linarith
    calc
      (2 * κ ^ 2 * sech (κ * ξ) ^ 2) ^ 2
        = 4 * κ ^ 4 * sech (κ * ξ) ^ 2 * sech (κ * ξ) ^ 2 := by ring
      _ = 4 * κ ^ 4 * sech (κ * ξ) ^ 2 * (1 - Real.tanh (κ * ξ) ^ 2) := by rw [ht2]; ring
      _ = 4 * κ ^ 3 * (sech (κ * ξ) ^ 2 * (κ * 1) -
            1 / 3 * (3 * Real.tanh (κ * ξ) ^ 2 * (sech (κ * ξ) ^ 2 * (κ * 1)))) := by ring
  have hTop : Tendsto F atTop (𝓝 ((8 / 3) * κ ^ 3)) := by
    have ht : Tendsto (fun ξ : ℝ => Real.tanh (κ * ξ)) atTop (𝓝 1) :=
      tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hκ)
    have h := (ht.sub ((ht.pow 3).const_mul (1 / 3))).const_mul (4 * κ ^ 3)
    have hval : 4 * κ ^ 3 * ((1 : ℝ) - 1 / 3 * 1 ^ 3) = (8 / 3) * κ ^ 3 := by ring
    rwa [hval] at h
  have hBot : Tendsto F atBot (𝓝 (-((8 / 3) * κ ^ 3))) := by
    have ht : Tendsto (fun ξ : ℝ => Real.tanh (κ * ξ)) atBot (𝓝 (-1)) :=
      tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hκ)
    have h := (ht.sub ((ht.pow 3).const_mul (1 / 3))).const_mul (4 * κ ^ 3)
    have hval : 4 * κ ^ 3 * ((-1 : ℝ) - 1 / 3 * (-1) ^ 3) = -((8 / 3) * κ ^ 3) := by ring
    rwa [hval] at h
  have hFTC := integral_of_hasDerivAt_of_tendsto hF (integrable_kdvSoliton_sq hκ) hBot hTop
  linarith

/-- Speed parameterization of soliton momentum `P(c) = ∫ u_sol(c, ξ)^2 dξ = (2/3) c^(3/2)`
and its exact derivative `d/dc (½ P(c))|_{c = 4 κ^2} = κ`. -/
theorem kdv_soliton_momentum_speed_deriv {κ : ℝ} (hκ : 0 < κ) :
    (∫ ξ : ℝ, (kdvSolitonBySpeed (4 * κ ^ 2) ξ) ^ 2 = (2 / 3) * (4 * κ ^ 2) ^ ((3 : ℝ) / 2)) ∧
    HasDerivAt (fun c : ℝ => (1 / 2) * ((2 / 3) * c ^ ((3 : ℝ) / 2))) κ (4 * κ ^ 2) := by
  have h4κ : (0 : ℝ) < 4 * κ ^ 2 := by positivity
  have hpow32 : (4 * κ ^ 2 : ℝ) ^ ((3 : ℝ) / 2) = 8 * κ ^ 3 := by
    rw [show (4 * κ ^ 2 : ℝ) = (2 * κ) ^ 2 by ring]
    rw [← Real.rpow_natCast (2 * κ) 2, ← Real.rpow_mul (by linarith)]
    norm_num
    ring
  constructor
  · have hfn : (fun ξ => (kdvSolitonBySpeed (4 * κ ^ 2) ξ) ^ 2) =
        fun ξ => (kdvSoliton κ ξ) ^ 2 :=
      funext (fun ξ => by rw [kdvSolitonBySpeed_eq hκ])
    rw [hfn, kdv_soliton_momentum_integral hκ, hpow32]
    ring
  · have h0 := Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (x := 4 * κ ^ 2) (Or.inl h4κ.ne')
    have h := (h0.const_mul (2 / 3)).const_mul (1 / 2)
    convert h using 1
    have hpow12 : (4 * κ ^ 2 : ℝ) ^ ((3 : ℝ) / 2 - 1) = 2 * κ := by
      rw [show ((3 : ℝ) / 2 - 1) = (1 : ℝ) / 2 by norm_num]
      rw [show (4 * κ ^ 2 : ℝ) = (2 * κ) ^ 2 by ring]
      rw [← Real.rpow_natCast (2 * κ) 2, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [hpow12]; ring

lemma abs_le_cosh (x : ℝ) : |x| ≤ Real.cosh x := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ Real.cosh y := by
    intro y hy
    rw [Real.cosh_eq]
    have h1 : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
      have h := Real.sum_le_exp_of_nonneg hy 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have h2 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    have hsq : 0 ≤ (y - 2) ^ 2 := sq_nonneg _
    linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hnonneg x hx
  · rw [abs_of_nonpos hx, ← Real.cosh_neg]; exact hnonneg (-x) (by linarith)

lemma integrable_kdvSoliton_mul_speedDeriv {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun ξ : ℝ => kdvSoliton κ ξ * solitonSpeedDeriv κ ξ) := by
  have hint_sech2 : Integrable (fun ξ : ℝ => (sech (κ * ξ)) ^ 2) := by
    have hF' : ∀ ξ, HasDerivAt (fun w => (1 / κ) * Real.tanh (κ * w)) ((sech (κ * ξ)) ^ 2) ξ := by
      intro ξ
      have h := (hasDerivAt_comp_fn ((hasDerivAt_id' ξ).const_mul κ)
        (hasDerivAt_tanh (κ * ξ))).const_mul (1 / κ)
      convert h using 1; field_simp [hκ.ne']
    have hT' : Tendsto (fun w => (1 / κ) * Real.tanh (κ * w)) atTop (𝓝 (1 / κ)) := by
      simpa using (tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hκ)).const_mul (1 / κ)
    exact integrable_of_even_nonneg_hasDerivAt hF'
      (fun ξ => sq_nonneg _)
      (fun ξ => by unfold sech; rw [mul_neg, Real.cosh_neg])
      hT'
  have hdom : ∀ ξ : ℝ, ‖kdvSoliton κ ξ * solitonSpeedDeriv κ ξ‖ ≤
      (3 * κ ^ 2) * (sech (κ * ξ)) ^ 2 := by
    intro ξ
    have hsech_le : sech (κ * ξ) ≤ 1 := by
      unfold sech
      exact inv_le_one_of_one_le₀ (Real.one_le_cosh _)
    have htanh_le : |Real.tanh (κ * ξ)| ≤ 1 := by
      have hsq := sech_sq_add_tanh_sq (κ * ξ)
      have h1 : (Real.tanh (κ * ξ)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (sech (κ * ξ))]
      rw [← sq_abs] at h1
      nlinarith [abs_nonneg (Real.tanh (κ * ξ))]
    have hxsech : |κ * ξ| * (sech (κ * ξ)) ^ 2 ≤ 2 := by
      have hmul : |κ * ξ| * sech (κ * ξ) ≤ 1 := by
        unfold sech
        rw [← div_eq_mul_inv]
        exact (div_le_one (Real.cosh_pos _)).mpr (abs_le_cosh (κ * ξ))
      calc
        |κ * ξ| * (sech (κ * ξ)) ^ 2 = (|κ * ξ| * sech (κ * ξ)) * sech (κ * ξ) := by ring
        _ ≤ 1 * 1 := mul_le_mul hmul hsech_le (sech_pos _).le zero_le_one
        _ ≤ 2 := by norm_num
    rw [Real.norm_eq_abs]
    unfold kdvSoliton solitonSpeedDeriv
    have hrew : 2 * κ ^ 2 * sech (κ * ξ) ^ 2 *
        (1 / 2 * sech (κ * ξ) ^ 2 * (1 - κ * ξ * Real.tanh (κ * ξ))) =
        κ ^ 2 * sech (κ * ξ) ^ 2 * (sech (κ * ξ) ^ 2 - (κ * ξ * sech (κ * ξ) ^ 2) *
          Real.tanh (κ * ξ)) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
    have htri : |sech (κ * ξ) ^ 2 - (κ * ξ * sech (κ * ξ) ^ 2) * Real.tanh (κ * ξ)| ≤ 3 := by
      calc
        |sech (κ * ξ) ^ 2 - (κ * ξ * sech (κ * ξ) ^ 2) * Real.tanh (κ * ξ)|
          ≤ |sech (κ * ξ) ^ 2| + |(κ * ξ * sech (κ * ξ) ^ 2) * Real.tanh (κ * ξ)| :=
            abs_sub _ _
        _ = sech (κ * ξ) ^ 2 + (|κ * ξ| * sech (κ * ξ) ^ 2) * |Real.tanh (κ * ξ)| := by
            rw [abs_of_nonneg (sq_nonneg (sech (κ * ξ))), abs_mul, abs_mul,
              abs_of_nonneg (sq_nonneg (sech (κ * ξ)))]
        _ ≤ 1 + 2 * 1 := by
            have hs2 : sech (κ * ξ) ^ 2 ≤ 1 := by nlinarith [sech_pos (κ * ξ)]
            have hm : (|κ * ξ| * sech (κ * ξ) ^ 2) * |Real.tanh (κ * ξ)| ≤ 2 * 1 :=
              mul_le_mul hxsech htanh_le (abs_nonneg _) (by norm_num)
            linarith
        _ = 3 := by norm_num
    calc
      κ ^ 2 * sech (κ * ξ) ^ 2 *
          |sech (κ * ξ) ^ 2 - κ * ξ * sech (κ * ξ) ^ 2 * Real.tanh (κ * ξ)|
        ≤ κ ^ 2 * sech (κ * ξ) ^ 2 * 3 := by gcongr
      _ = 3 * κ ^ 2 * sech (κ * ξ) ^ 2 := by ring
  have hc : Continuous (fun x : ℝ => (Real.cosh (κ * x))⁻¹) :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
      (fun x => (Real.cosh_pos _).ne')
  have h1 : Continuous (kdvSoliton κ) := by
    unfold kdvSoliton sech
    exact continuous_const.mul (hc.pow 2)
  have h2 : Continuous (solitonSpeedDeriv κ) := by
    unfold solitonSpeedDeriv sech
    have ht : Continuous (fun x : ℝ => Real.tanh (κ * x)) := by
      have hteq : (fun x : ℝ => Real.tanh (κ * x)) =
          fun x => Real.sinh (κ * x) / Real.cosh (κ * x) :=
        funext (fun x => Real.tanh_eq_sinh_div_cosh _)
      rw [hteq]
      exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
        (fun x => (Real.cosh_pos _).ne')
    exact (continuous_const.mul (hc.pow 2)).mul
      (continuous_const.sub ((continuous_const.mul continuous_id).mul ht))
  exact (hint_sech2.const_mul (3 * κ ^ 2)).mono'
    (h1.mul h2).aestronglyMeasurable (ae_of_all _ hdom)

/-- **Exact speed-variation inner product:**
`∫_{-∞}^{∞} u₀(ξ) v₀(ξ) dξ = κ` (`κ > 0`), matching `d/dc (½ ∫ u_sol^2 dξ) = κ`. -/
theorem kdv_soliton_speed_inner_product {κ : ℝ} (hκ : 0 < κ) :
    ∫ ξ : ℝ, kdvSoliton κ ξ * solitonSpeedDeriv κ ξ = κ := by
  let F : ℝ → ℝ := fun ξ =>
    (3 / 4) * κ * (Real.tanh (κ * ξ) - (1 / 3) * (Real.tanh (κ * ξ)) ^ 3) +
      (1 / (16 * κ ^ 2)) * ξ * (kdvSoliton κ ξ) ^ 2
  have hF : ∀ ξ, HasDerivAt F (kdvSoliton κ ξ * solitonSpeedDeriv κ ξ) ξ := by
    intro ξ
    have ht := hasDerivAt_comp_fn ((hasDerivAt_id' ξ).const_mul κ) (hasDerivAt_tanh (κ * ξ))
    have h1 := (ht.fun_sub ((ht.fun_pow 3).const_mul (1 / 3))).const_mul ((3 / 4) * κ)
    have h2 := ((hasDerivAt_id' ξ).const_mul (1 / (16 * κ ^ 2))).fun_mul
      ((hasDerivAt_kdvSoliton κ ξ).fun_pow 2)
    convert h1.fun_add h2 using 1
    rw [solitonSpeedDeriv_eq_profile hκ.ne']
    have hst := sech_sq_add_tanh_sq (κ * ξ)
    have ht2 : (Real.tanh (κ * ξ)) ^ 2 = 1 - (sech (κ * ξ)) ^ 2 := by linarith
    have hpart1 :
        3 / 4 * κ * (sech (κ * ξ) ^ 2 * (κ * 1) -
          1 / 3 * (3 * Real.tanh (κ * ξ) ^ 2 * (sech (κ * ξ) ^ 2 * (κ * 1)))) =
        (3 / (16 * κ ^ 2)) * (kdvSoliton κ ξ) ^ 2 := by
      unfold kdvSoliton
      have h1' : sech (κ * ξ) ^ 2 - Real.tanh (κ * ξ) ^ 2 * sech (κ * ξ) ^ 2 =
          sech (κ * ξ) ^ 4 := by rw [ht2]; ring
      field_simp [hκ.ne']
      nlinarith
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [hpart1]
    field_simp [hκ.ne']
    ring
  have htail_top : Tendsto (fun ξ : ℝ => (1 / (16 * κ ^ 2)) * ξ * (kdvSoliton κ ξ) ^ 2)
      atTop (𝓝 0) := by
    have heq : (fun ξ : ℝ => (1 / (16 * κ ^ 2)) * ξ * (kdvSoliton κ ξ) ^ 2) =
        fun ξ => (κ / 4) * ((κ * ξ) * (sech (κ * ξ)) ^ 4) := by
      funext ξ; unfold kdvSoliton; field_simp [hκ.ne']; ring
    rw [heq]
    have h := (tendsto_mul_sech_pow_four_atTop.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul (κ / 4)
    simpa using h
  have htail_bot : Tendsto (fun ξ : ℝ => (1 / (16 * κ ^ 2)) * ξ * (kdvSoliton κ ξ) ^ 2)
      atBot (𝓝 0) := by
    have heq : (fun ξ : ℝ => (1 / (16 * κ ^ 2)) * ξ * (kdvSoliton κ ξ) ^ 2) =
        fun ξ => (κ / 4) * ((κ * ξ) * (sech (κ * ξ)) ^ 4) := by
      funext ξ; unfold kdvSoliton; field_simp [hκ.ne']; ring
    rw [heq]
    have h := (tendsto_mul_sech_pow_four_atBot.comp
      (tendsto_id.const_mul_atBot hκ)).const_mul (κ / 4)
    simpa using h
  have hTop : Tendsto F atTop (𝓝 (κ / 2)) := by
    have ht : Tendsto (fun ξ : ℝ => Real.tanh (κ * ξ)) atTop (𝓝 1) :=
      tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hκ)
    have h1 := (ht.sub ((ht.pow 3).const_mul (1 / 3))).const_mul ((3 / 4) * κ)
    have hsum := h1.add htail_top
    have hval : 3 / 4 * κ * ((1 : ℝ) - 1 / 3 * 1 ^ 3) + 0 = κ / 2 := by ring
    rwa [hval] at hsum
  have hBot : Tendsto F atBot (𝓝 (-(κ / 2))) := by
    have ht : Tendsto (fun ξ : ℝ => Real.tanh (κ * ξ)) atBot (𝓝 (-1)) :=
      tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hκ)
    have h1 := (ht.sub ((ht.pow 3).const_mul (1 / 3))).const_mul ((3 / 4) * κ)
    have hsum := h1.add htail_bot
    have hval : 3 / 4 * κ * ((-1 : ℝ) - 1 / 3 * (-1) ^ 3) + 0 = -(κ / 2) := by ring
    rwa [hval] at hsum
  have hFTC := integral_of_hasDerivAt_of_tendsto hF
    (integrable_kdvSoliton_mul_speedDeriv hκ) hBot hTop
  linarith

/-! ### Exact Lagrange Identity, Fredholm Solvability & KP Stability Dichotomy -/

/-- Exact Lagrange boundary flux associated with the formal adjoint pair `(L, L^*)`:
`J_κ[φ](ξ) = u₀(ξ) M[φ](ξ) - u₀'(ξ) φ'(ξ) + u₀''(ξ) φ(ξ)`. -/
def lagrangeFlux (κ : ℝ) (φ φ' φ'' : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  kdvSoliton κ ξ * kdvSchrodingerOp κ φ φ'' ξ -
    kdvSolitonDeriv κ ξ * φ' ξ +
    kdvSolitonDeriv2 κ ξ * φ ξ

/-- **Exact pointwise Lagrange identity:**
For any `C^3` function `φ`, `u₀ · L[φ]` is an exact total derivative:
`d/dξ (u₀ M[φ] - u₀' φ' + u₀'' φ) = u₀ L[φ]`. -/
theorem kdv_lagrange_identity (κ : ℝ) {φ φ' φ'' φ''' : ℝ → ℝ} {ξ : ℝ}
    (hφ : HasDerivAt φ (φ' ξ) ξ)
    (hφ' : HasDerivAt φ' (φ'' ξ) ξ)
    (hφ'' : HasDerivAt φ'' (φ''' ξ) ξ) :
    HasDerivAt (lagrangeFlux κ φ φ' φ'')
      (kdvSoliton κ ξ * kdvLinearOp κ φ φ' φ''' ξ) ξ := by
  have hM : HasDerivAt (fun w => φ'' w + (6 * kdvSoliton κ w - 4 * κ ^ 2) * φ w)
      (φ''' ξ + (6 * kdvSoliton κ ξ - 4 * κ ^ 2) * φ' ξ + 6 * kdvSolitonDeriv κ ξ * φ ξ) ξ := by
    have h1 := (((hasDerivAt_kdvSoliton κ ξ).const_mul 6).sub_const (4 * κ ^ 2)).fun_mul hφ
    convert hφ''.fun_add h1 using 1; ring
  have hterm1 := (hasDerivAt_kdvSoliton κ ξ).fun_mul hM
  have hterm2 := (hasDerivAt_kdvSolitonDeriv κ ξ).fun_mul hφ'
  have hterm3 := (hasDerivAt_kdvSolitonDeriv2 κ ξ).fun_mul hφ
  change HasDerivAt
    (fun w => kdvSoliton κ w * (φ'' w + (6 * kdvSoliton κ w - 4 * κ ^ 2) * φ w) -
      kdvSolitonDeriv κ w * φ' w + kdvSolitonDeriv2 κ w * φ w)
    (kdvSoliton κ ξ * kdvLinearOp κ φ φ' φ''' ξ) ξ
  convert (hterm1.fun_sub hterm2).fun_add hterm3 using 1
  unfold kdvLinearOp
  have hode := kdvSoliton_third_order_ode κ ξ
  calc
    kdvSoliton κ ξ *
        (φ''' ξ + (6 * kdvSoliton κ ξ - 4 * κ ^ 2) * φ' ξ + 6 * kdvSolitonDeriv κ ξ * φ ξ)
      = kdvSoliton κ ξ *
          (φ''' ξ + (6 * kdvSoliton κ ξ - 4 * κ ^ 2) * φ' ξ + 6 * kdvSolitonDeriv κ ξ * φ ξ) +
          (kdvSolitonDeriv3 κ ξ + (6 * kdvSoliton κ ξ - 4 * κ ^ 2) * kdvSolitonDeriv κ ξ) *
            φ ξ := by rw [hode]; ring
    _ = kdvSolitonDeriv κ ξ * (φ'' ξ + (6 * kdvSoliton κ ξ - 4 * κ ^ 2) * φ ξ) +
          kdvSoliton κ ξ *
            (φ''' ξ + (6 * kdvSoliton κ ξ - 4 * κ ^ 2) * φ' ξ + 6 * kdvSolitonDeriv κ ξ * φ ξ) -
          (kdvSolitonDeriv2 κ ξ * φ' ξ + kdvSolitonDeriv κ ξ * φ'' ξ) +
          (kdvSolitonDeriv3 κ ξ * φ ξ + kdvSolitonDeriv2 κ ξ * φ' ξ) := by ring

/-- **Fredholm orthogonality condition (`range L ⊥ ker L^*`):**
For any `C^3` function `φ` whose Lagrange flux vanishes at `±∞` and with `u₀ L[φ]` integrable,
`∫_{-∞}^{∞} u₀(ξ) L[φ](ξ) dξ = 0`. -/
theorem kdv_fredholm_orthogonality (κ : ℝ) {φ φ' φ'' φ''' : ℝ → ℝ}
    (hφ : ∀ ξ, HasDerivAt φ (φ' ξ) ξ)
    (hφ' : ∀ ξ, HasDerivAt φ' (φ'' ξ) ξ)
    (hφ'' : ∀ ξ, HasDerivAt φ'' (φ''' ξ) ξ)
    (hint : Integrable (fun ξ => kdvSoliton κ ξ * kdvLinearOp κ φ φ' φ''' ξ))
    (hBot : Tendsto (lagrangeFlux κ φ φ' φ'') atBot (𝓝 0))
    (hTop : Tendsto (lagrangeFlux κ φ φ' φ'') atTop (𝓝 0)) :
    ∫ ξ : ℝ, kdvSoliton κ ξ * kdvLinearOp κ φ φ' φ''' ξ = 0 := by
  have hFTC := integral_of_hasDerivAt_of_tendsto
    (fun ξ => kdv_lagrange_identity κ (hφ ξ) (hφ' ξ) (hφ'' ξ)) hint hBot hTop
  simpa using hFTC

/-- **Kadomtsev–Petviashvili transverse modulation dispersion relation (1970, main result):**
In the long-wavelength transverse stability expansion around the KdV soliton `u₀` (`κ > 0`,
`c = 4 κ^2`), the `O(k_y)` equation `L[φ₁] = -Ω u₀'` is solved by `φ₁ = -Ω v₀`, and solvability
of the `O(k_y^2)` equation `L[φ₂] = Ω^2 v₀ + 3 s k_y^2 u₀` by a decaying `C^3` perturbation `φ₂`
forces the exact Kadomtsev–Petviashvili dispersion law
**`Ω^2 = -16 s κ^2 k_y^2`** (equivalently `Ω^2 = -4 s c k_y^2`). -/
theorem kp_transverse_dispersion_from_solvability {s κ k_y Ω : ℝ} (hκ : 0 < κ)
    {φ₂ φ₂' φ₂'' φ₂''' : ℝ → ℝ}
    (hφ : ∀ ξ, HasDerivAt φ₂ (φ₂' ξ) ξ)
    (hφ' : ∀ ξ, HasDerivAt φ₂' (φ₂'' ξ) ξ)
    (hφ'' : ∀ ξ, HasDerivAt φ₂'' (φ₂''' ξ) ξ)
    (hBot : Tendsto (lagrangeFlux κ φ₂ φ₂' φ₂'') atBot (𝓝 0))
    (hTop : Tendsto (lagrangeFlux κ φ₂ φ₂' φ₂'') atTop (𝓝 0))
    (hEq : ∀ ξ, kdvLinearOp κ φ₂ φ₂' φ₂''' ξ =
      Ω ^ 2 * solitonSpeedDeriv κ ξ + 3 * s * k_y ^ 2 * kdvSoliton κ ξ) :
    Ω ^ 2 = -16 * s * κ ^ 2 * k_y ^ 2 := by
  have hint_u0v0 := integrable_kdvSoliton_mul_speedDeriv hκ
  have hint_u02 := integrable_kdvSoliton_sq hκ
  have hrew : (fun ξ => kdvSoliton κ ξ * kdvLinearOp κ φ₂ φ₂' φ₂''' ξ) =
      fun ξ => Ω ^ 2 * (kdvSoliton κ ξ * solitonSpeedDeriv κ ξ) +
        (3 * s * k_y ^ 2) * (kdvSoliton κ ξ) ^ 2 := by
    funext ξ; rw [hEq ξ]; ring
  have hint : Integrable (fun ξ => kdvSoliton κ ξ * kdvLinearOp κ φ₂ φ₂' φ₂''' ξ) := by
    rw [hrew]
    exact (hint_u0v0.const_mul (Ω ^ 2)).add (hint_u02.const_mul (3 * s * k_y ^ 2))
  have horth := kdv_fredholm_orthogonality κ hφ hφ' hφ'' hint hBot hTop
  rw [hrew, integral_add (hint_u0v0.const_mul _) (hint_u02.const_mul _),
    integral_const_mul, integral_const_mul,
    kdv_soliton_speed_inner_product hκ, kdv_soliton_momentum_integral hκ] at horth
  have hfactor : κ * (Ω ^ 2 + 16 * s * κ ^ 2 * k_y ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfactor with hbad | hok
  · exact absurd hbad hκ.ne'
  · linarith

/-- **Transverse stability of KP-II solitons (`s > 0`, e.g. `s = +1`):**
For `κ > 0` and `k_y ≠ 0`, no real growth rate `Ω : ℝ` solves `Ω^2 = -16 s κ^2 k_y^2`;
instead, transverse bending perturbations propagate as real oscillatory waves with
`ω^2 = 16 s κ^2 k_y^2 > 0` and phase speed `4 κ √s` (`4 κ` for `s = +1`). -/
theorem kp2_transverse_stability {s κ k_y : ℝ} (hs : 0 < s) (hκ : 0 < κ) (hky : k_y ≠ 0) :
    (¬ ∃ Ω : ℝ, Ω ^ 2 = -16 * s * κ ^ 2 * k_y ^ 2) ∧
    (∃ ω : ℝ, 0 < ω ∧ ω ^ 2 = 16 * s * κ ^ 2 * k_y ^ 2 ∧
      ω = 4 * κ * Real.sqrt s * |k_y|) := by
  have hpos : 0 < 16 * s * κ ^ 2 * k_y ^ 2 := by
    have : 0 < k_y ^ 2 := sq_pos_of_ne_zero hky
    positivity
  constructor
  · rintro ⟨Ω, hΩ⟩
    nlinarith [sq_nonneg Ω]
  · refine ⟨4 * κ * Real.sqrt s * |k_y|, ?_, ?_, rfl⟩
    · have h1 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
      have h2 : 0 < |k_y| := abs_pos.mpr hky
      positivity
    · rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hs.le, sq_abs]
      ring

/-- **Transverse instability of KP-I solitons (`s < 0`, e.g. `s = -1`):**
For `κ > 0` and `k_y ≠ 0`, there is a strictly positive real exponential growth rate
`Ω = 4 κ √(-s) |k_y| > 0` (`Ω = 4 κ |k_y|` for `s = -1`) satisfying
`Ω^2 = -16 s κ^2 k_y^2`. -/
theorem kp1_transverse_instability {s κ k_y : ℝ} (hs : s < 0) (hκ : 0 < κ) (hky : k_y ≠ 0) :
    ∃ Ω : ℝ, 0 < Ω ∧ Ω ^ 2 = -16 * s * κ ^ 2 * k_y ^ 2 ∧
      Ω = 4 * κ * Real.sqrt (-s) * |k_y| := by
  refine ⟨4 * κ * Real.sqrt (-s) * |k_y|, ?_, ?_, rfl⟩
  · have h1 : 0 < Real.sqrt (-s) := Real.sqrt_pos.mpr (by linarith)
    have h2 : 0 < |k_y| := abs_pos.mpr hky
    positivity
  · rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ -s), sq_abs]
    ring

/-- **Kadomtsev–Petviashvili Stability/Instability Dichotomy (1970):**
For any KdV soliton (`κ > 0`) and nonzero transverse wavenumber (`k_y ≠ 0`), a strictly positive
real exponential growth rate `Ω > 0` satisfying `Ω^2 = -16 s κ^2 k_y^2` exists **if and only if**
`s < 0` (KP-I / positive dispersion). -/
theorem kp_stability_dichotomy {s κ k_y : ℝ} (hκ : 0 < κ) (hky : k_y ≠ 0) :
    (∃ Ω : ℝ, 0 < Ω ∧ Ω ^ 2 = -16 * s * κ ^ 2 * k_y ^ 2) ↔ s < 0 := by
  constructor
  · rintro ⟨Ω, hΩpos, hΩsq⟩
    have hky2 : 0 < k_y ^ 2 := sq_pos_of_ne_zero hky
    have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
    have hpos : 0 < -16 * s * κ ^ 2 * k_y ^ 2 := by nlinarith
    have hfac : 0 < 16 * κ ^ 2 * k_y ^ 2 := by positivity
    nlinarith
  · intro hs
    rcases kp1_transverse_instability hs hκ hky with ⟨Ω, hpos, hsq, _⟩
    exact ⟨Ω, hpos, hsq⟩

/-! ## Section 4: Exact 2D Rational Lump Soliton of KP-I (`s = -1`) & KP-II Obstruction -/

/-- Denominator `D(x, y, t) = (x - c t)^2 + (c / 3) y^2 + 3 / c` of the 2D rational KP-I lump
soliton travelling at speed `c > 0`. -/
def lumpDenom (c x y t : ℝ) : ℝ := (x - c * t) ^ 2 + (c / 3) * y ^ 2 + 3 / c

/-- Exact 2D algebraic lump soliton of KP-I (`s = -1`) travelling at speed `c > 0`:
`u(x, y, t) = 4 (-(x - c t)^2 + (c / 3) y^2 + 3 / c) / ((x - c t)^2 + (c / 3) y^2 + 3 / c)^2
= 2 ∂_xx log D(x, y, t)`. -/
def lumpSoliton (c x y t : ℝ) : ℝ :=
  4 * (-(x - c * t) ^ 2 + (c / 3) * y ^ 2 + 3 / c) / (lumpDenom c x y t) ^ 2

/-- The KP-I lump denominator is bounded below by `3 / c > 0`, hence strictly positive and
completely nonsingular everywhere in `ℝ²`. -/
theorem kp1_lump_denom_pos {c : ℝ} (hc : 0 < c) (x y t : ℝ) :
    3 / c ≤ lumpDenom c x y t ∧ 0 < lumpDenom c x y t := by
  unfold lumpDenom
  have h1 : 0 ≤ (x - c * t) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (c / 3) * y ^ 2 := by positivity
  have h3 : 0 < 3 / c := div_pos (by norm_num) hc
  exact ⟨by linarith, by linarith⟩

/-- Hirota log-derivative representation `lumpSoliton c = 2 ∂_xx (log (lumpDenom c))`
and exact KP-I Hirota bilinear identity
`(D D_xt - D_x D_t) + 3 D_xx^2 - 3 (D D_yy - D_y^2) = 0`. -/
theorem kp1_lump_hirota_bilinear {c : ℝ} (hc : 0 < c) (x y t : ℝ) :
    HasDerivAt (fun x' => 2 * (2 * (x' - c * t) / lumpDenom c x' y t))
      (lumpSoliton c x y t) x ∧
    (lumpDenom c x y t * (-2 * c) - (2 * (x - c * t)) * (-2 * c * (x - c * t))) +
      3 * (2 : ℝ) ^ 2 -
      3 * (lumpDenom c x y t * (2 * c / 3) - (2 * c / 3 * y) ^ 2) = 0 := by
  have hDpos : 0 < lumpDenom c x y t := (kp1_lump_denom_pos hc x y t).2
  have hDne : lumpDenom c x y t ≠ 0 := hDpos.ne'
  constructor
  · have hnum : HasDerivAt (fun x' => 2 * (x' - c * t)) 2 x := by
      have h := ((hasDerivAt_id' x).sub_const (c * t)).const_mul 2
      convert h using 1; ring
    have hden : HasDerivAt (fun x' => lumpDenom c x' y t) (2 * (x - c * t)) x := by
      have h := ((((hasDerivAt_id' x).sub_const (c * t)).fun_pow 2).add_const
        ((c / 3) * y ^ 2)).add_const (3 / c)
      change HasDerivAt (fun x' => (x' - c * t) ^ 2 + (c / 3) * y ^ 2 + 3 / c)
        (2 * (x - c * t)) x
      convert h using 1; ring
    have hq := (hnum.fun_div hden hDne).const_mul 2
    convert hq using 1
    unfold lumpSoliton lumpDenom
    have hDne' : (x - c * t) ^ 2 + c / 3 * y ^ 2 + 3 / c ≠ 0 := hDne
    field_simp [hDne']; ring
  · unfold lumpDenom
    field_simp [hc.ne']; ring

/-- **Exact 2D rational lump soliton solves the full nonlinear KP-I PDE (`s = -1`):**
For every speed `c > 0` and every `(x, y, t) ∈ ℝ³`, `lumpSoliton c` satisfies
`∂_x (u_t + 6 u u_x + u_xxx) - 3 u_yy = 0` with genuine Mathlib `HasDerivAt` partial derivatives. -/
theorem kp1_lump_solves_kp1 {c : ℝ} (hc : 0 < c) (x y t : ℝ) :
    SolvesKPAt (-1) (lumpSoliton c) x y t := by
  let B : ℝ → ℝ := fun y' => (c / 3) * y' ^ 2 + 3 / c
  let ξ : ℝ → ℝ → ℝ := fun x' t' => x' - c * t'
  let D : ℝ → ℝ → ℝ → ℝ := fun x' y' t' => (ξ x' t') ^ 2 + B y'
  have hD_eq : ∀ x' y' t', lumpDenom c x' y' t' = D x' y' t' := by
    intro x' y' t'; unfold lumpDenom; dsimp [D, B, ξ]; ring
  have hDne : ∀ x' y' t', D x' y' t' ≠ 0 := by
    intro x' y' t'; rw [← hD_eq]; exact (kp1_lump_denom_pos hc x' y' t').2.ne'
  let u_x : ℝ → ℝ := fun x' =>
    8 * ξ x' t * ((ξ x' t) ^ 2 - 3 * B y) / (D x' y t) ^ 3
  let u_t : ℝ → ℝ := fun x' => -c * u_x x'
  let u_xx : ℝ → ℝ := fun x' =>
    24 * (-(ξ x' t) ^ 4 + 6 * B y * (ξ x' t) ^ 2 - (B y) ^ 2) / (D x' y t) ^ 4
  let u_xxx : ℝ → ℝ := fun x' =>
    96 * ξ x' t * ((ξ x' t) ^ 4 - 10 * B y * (ξ x' t) ^ 2 + 5 * (B y) ^ 2) / (D x' y t) ^ 5
  let u_xxxx : ℝ :=
    480 * (-(ξ x t) ^ 6 + 15 * B y * (ξ x t) ^ 4 - 15 * (B y) ^ 2 * (ξ x t) ^ 2 + (B y) ^ 3) /
      (D x y t) ^ 6
  let u_y : ℝ → ℝ := fun y' =>
    8 * c * y' * (3 * (ξ x t) ^ 2 - B y') / (3 * (D x y' t) ^ 3)
  let u_yy : ℝ :=
    32 * c ^ 2 * y ^ 2 * (B y - 5 * (ξ x t) ^ 2) / (9 * (D x y t) ^ 4) +
      8 * c * (3 * (ξ x t) ^ 2 - B y) / (3 * (D x y t) ^ 3)
  let flux_x : ℝ :=
    -c * u_xx x + 6 * ((u_x x) ^ 2 + lumpSoliton c x y t * u_xx x) + u_xxxx
  have hξx : ∀ x', HasDerivAt (fun w => ξ w t) 1 x' := by
    intro x'; exact (hasDerivAt_id' x').sub_const (c * t)
  have hξt : ∀ x', HasDerivAt (fun t' => ξ x' t') (-c) t := by
    intro x'
    have h := (hasDerivAt_const t x').fun_sub ((hasDerivAt_id' t).const_mul c)
    convert h using 1; ring
  have hDx : ∀ x', HasDerivAt (fun w => D w y t) (2 * ξ x' t) x' := by
    intro x'
    have h := ((hξx x').fun_pow 2).add_const (B y)
    convert h using 1; ring
  have hDt : ∀ x', HasDerivAt (fun t' => D x' y t') (-2 * c * ξ x' t) t := by
    intro x'
    have h := ((hξt x').fun_pow 2).add_const (B y)
    convert h using 1; ring
  have hBy : ∀ y', HasDerivAt B (2 * c / 3 * y') y' := by
    intro y'
    have h := (((hasDerivAt_pow 2 y').const_mul (c / 3)).add_const (3 / c))
    convert h using 1; ring
  have hDy : ∀ y', HasDerivAt (fun η => D x η t) (2 * c / 3 * y') y' := by
    intro y'
    have h := (hasDerivAt_const y' ((ξ x t) ^ 2)).fun_add (hBy y')
    convert h using 1; ring
  have hu_eq : ∀ x' y' t',
      lumpSoliton c x' y' t' = 4 * (B y' - (ξ x' t') ^ 2) / (D x' y' t') ^ 2 := by
    intro x' y' t'; unfold lumpSoliton; rw [hD_eq]; dsimp [B, ξ]; ring
  have hdu_x : ∀ x', HasDerivAt (fun w => lumpSoliton c w y t) (u_x x') x' := by
    intro x'
    have hfn : (fun w => lumpSoliton c w y t) =
        fun w => 4 * (B y - (ξ w t) ^ 2) / (D w y t) ^ 2 := funext (fun w => hu_eq w y t)
    rw [hfn]
    have hnum : HasDerivAt (fun w => 4 * (B y - (ξ w t) ^ 2)) (-8 * ξ x' t) x' := by
      have h := ((hasDerivAt_const x' (B y)).fun_sub ((hξx x').fun_pow 2)).const_mul 4
      convert h using 1; ring
    have hden : HasDerivAt (fun w => (D w y t) ^ 2) (4 * ξ x' t * D x' y t) x' := by
      have h := (hDx x').fun_pow 2
      convert h using 1; ring
    have hq := hnum.fun_div hden (pow_ne_zero 2 (hDne x' y t))
    convert hq using 1
    dsimp [u_x, D]
    have hd : (ξ x' t) ^ 2 + B y ≠ 0 := hDne x' y t
    field_simp [hd]; ring
  have hdu_t : ∀ x', HasDerivAt (fun t' => lumpSoliton c x' y t') (u_t x') t := by
    intro x'
    have hfn : (fun t' => lumpSoliton c x' y t') =
        fun t' => 4 * (B y - (ξ x' t') ^ 2) / (D x' y t') ^ 2 := funext (fun t' => hu_eq x' y t')
    rw [hfn]
    have hnum : HasDerivAt (fun t' => 4 * (B y - (ξ x' t') ^ 2)) (8 * c * ξ x' t) t := by
      have h := ((hasDerivAt_const t (B y)).fun_sub ((hξt x').fun_pow 2)).const_mul 4
      convert h using 1; ring
    have hden : HasDerivAt (fun t' => (D x' y t') ^ 2) (-4 * c * ξ x' t * D x' y t) t := by
      have h := (hDt x').fun_pow 2
      convert h using 1; ring
    have hq := hnum.fun_div hden (pow_ne_zero 2 (hDne x' y t))
    convert hq using 1
    dsimp [u_t, u_x, D]
    have hd : (ξ x' t) ^ 2 + B y ≠ 0 := hDne x' y t
    field_simp [hd]; ring
  have hdu_xx : ∀ x', HasDerivAt u_x (u_xx x') x' := by
    intro x'
    have hnum : HasDerivAt (fun w => 8 * ξ w t * ((ξ w t) ^ 2 - 3 * B y))
        (24 * ((ξ x' t) ^ 2 - B y)) x' := by
      have h := ((hξx x').const_mul 8).fun_mul (((hξx x').fun_pow 2).sub_const (3 * B y))
      convert h using 1; ring
    have hden : HasDerivAt (fun w => (D w y t) ^ 3) (6 * ξ x' t * (D x' y t) ^ 2) x' := by
      have h := (hDx x').fun_pow 3
      convert h using 1; ring
    have hq := hnum.fun_div hden (pow_ne_zero 3 (hDne x' y t))
    convert hq using 1
    dsimp [u_xx, D]
    have hd : (ξ x' t) ^ 2 + B y ≠ 0 := hDne x' y t
    field_simp [hd]; ring
  have hdu_xxx : ∀ x', HasDerivAt u_xx (u_xxx x') x' := by
    intro x'
    have hnum : HasDerivAt
        (fun w => 24 * (-(ξ w t) ^ 4 + 6 * B y * (ξ w t) ^ 2 - (B y) ^ 2))
        (24 * (-4 * (ξ x' t) ^ 3 + 12 * B y * ξ x' t)) x' := by
      have h := (((((hξx x').fun_pow 4).fun_neg).fun_add
        (((hξx x').fun_pow 2).const_mul (6 * B y))).sub_const ((B y) ^ 2)).const_mul 24
      convert h using 1; ring
    have hden : HasDerivAt (fun w => (D w y t) ^ 4) (8 * ξ x' t * (D x' y t) ^ 3) x' := by
      have h := (hDx x').fun_pow 4
      convert h using 1; ring
    have hq := hnum.fun_div hden (pow_ne_zero 4 (hDne x' y t))
    convert hq using 1
    dsimp [u_xxx, D]
    have hd : (ξ x' t) ^ 2 + B y ≠ 0 := hDne x' y t
    field_simp [hd]; ring
  have hdu_xxxx : HasDerivAt u_xxx u_xxxx x := by
    have hnum : HasDerivAt
        (fun w => 96 * ξ w t * ((ξ w t) ^ 4 - 10 * B y * (ξ w t) ^ 2 + 5 * (B y) ^ 2))
        (480 * ((ξ x t) ^ 4 - 6 * B y * (ξ x t) ^ 2 + (B y) ^ 2)) x := by
      have h := ((hξx x).const_mul 96).fun_mul
        ((((hξx x).fun_pow 4).fun_sub (((hξx x).fun_pow 2).const_mul (10 * B y))).add_const
          (5 * (B y) ^ 2))
      convert h using 1; ring
    have hden : HasDerivAt (fun w => (D w y t) ^ 5) (10 * ξ x t * (D x y t) ^ 4) x := by
      have h := (hDx x).fun_pow 5
      convert h using 1; ring
    have hq := hnum.fun_div hden (pow_ne_zero 5 (hDne x y t))
    convert hq using 1
    dsimp [u_xxxx, D]
    have hd : (ξ x t) ^ 2 + B y ≠ 0 := hDne x y t
    field_simp [hd]; ring
  refine ⟨u_t, u_x, u_xx, u_xxx, u_y, flux_x, u_yy,
    hdu_t, hdu_x, hdu_xx, hdu_xxx, ?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt u_t (-c * u_xx x) x := (hdu_xx x).const_mul (-c)
    have h2 : HasDerivAt (fun x' => 6 * lumpSoliton c x' y t * u_x x')
        (6 * ((u_x x) ^ 2 + lumpSoliton c x y t * u_xx x)) x := by
      have h := ((hdu_x x).const_mul 6).fun_mul (hdu_xx x)
      convert h using 1; ring
    have h := (h1.fun_add h2).fun_add hdu_xxxx
    convert h using 1
  · intro y'
    have hfn : (fun η => lumpSoliton c x η t) =
        fun η => 4 * (B η - (ξ x t) ^ 2) / (D x η t) ^ 2 := funext (fun η => hu_eq x η t)
    rw [hfn]
    have hnum : HasDerivAt (fun η => 4 * (B η - (ξ x t) ^ 2)) (8 * c / 3 * y') y' := by
      have h := ((hBy y').sub_const ((ξ x t) ^ 2)).const_mul 4
      convert h using 1; ring
    have hden : HasDerivAt (fun η => (D x η t) ^ 2) (4 * c / 3 * y' * D x y' t) y' := by
      have h := (hDy y').fun_pow 2
      convert h using 1; ring
    have hq := hnum.fun_div hden (pow_ne_zero 2 (hDne x y' t))
    convert hq using 1
    dsimp [u_y, D]
    have hd : (ξ x t) ^ 2 + B y' ≠ 0 := hDne x y' t
    field_simp [hd]; ring
  · have hnum : HasDerivAt (fun η => 8 * c * η * (3 * (ξ x t) ^ 2 - B η))
        (8 * c * (3 * (ξ x t) ^ 2 - B y) - 16 * c ^ 2 / 3 * y ^ 2) y := by
      have h := ((hasDerivAt_id' y).const_mul (8 * c)).fun_mul
        ((hasDerivAt_const y (3 * (ξ x t) ^ 2)).fun_sub (hBy y))
      convert h using 1; ring
    have hden : HasDerivAt (fun η => 3 * (D x η t) ^ 3)
        (6 * c * y * (D x y t) ^ 2) y := by
      have h := ((hDy y).fun_pow 3).const_mul 3
      convert h using 1; ring
    have hden_ne : 3 * (D x y t) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 (hDne x y t))
    have hq := hnum.fun_div hden hden_ne
    convert hq using 1
    dsimp [u_yy, D]
    have hd : (ξ x t) ^ 2 + B y ≠ 0 := hDne x y t
    field_simp [hd]; ring
  · dsimp only [flux_x]
    rw [hu_eq x y t]
    dsimp [u_x, u_xx, u_xxxx, u_yy, D]
    have hd : (ξ x t) ^ 2 + B y ≠ 0 := hDne x y t
    dsimp [B] at hd ⊢
    field_simp [hd, hc.ne']
    ring

/-- **Global peak of the KP-I lump soliton:**
`u(c t, 0, t) = 4 c / 3 > 0`, and `u(x, y, t) ≤ 4 c / 3` everywhere in `ℝ²`. -/
theorem kp1_lump_peak {c : ℝ} (hc : 0 < c) (x y t : ℝ) :
    lumpSoliton c (c * t) 0 t = 4 * c / 3 ∧
    0 < lumpSoliton c (c * t) 0 t ∧
    lumpSoliton c x y t ≤ 4 * c / 3 := by
  have hpeak : lumpSoliton c (c * t) 0 t = 4 * c / 3 := by
    unfold lumpSoliton lumpDenom
    field_simp [hc.ne']; ring
  refine ⟨hpeak, by rw [hpeak]; positivity, ?_⟩
  unfold lumpSoliton lumpDenom
  set a := (x - c * t) ^ 2
  set B := (c / 3) * y ^ 2 + 3 / c
  have ha : 0 ≤ a := sq_nonneg _
  have hB : 3 / c ≤ B := by dsimp [B]; linarith [show 0 ≤ (c / 3) * y ^ 2 by positivity]
  have hD : 0 < a + B := by linarith [div_pos (by norm_num : (0 : ℝ) < 3) hc]
  rw [show -(x - c * t) ^ 2 + (c / 3) * y ^ 2 + 3 / c = B - a by dsimp [a, B]; ring]
  rw [show (x - c * t) ^ 2 + (c / 3) * y ^ 2 + 3 / c = a + B by dsimp [a, B]; ring]
  rw [div_le_iff₀ (sq_pos_of_pos hD)]
  have hdiff : 4 * c / 3 * (a + B) ^ 2 - 4 * (B - a) =
      (4 * c / 3) * (a ^ 2 + 2 * a * B + a * (3 / c) + B * (B - 3 / c)) := by
    field_simp [hc.ne']; ring
  have hnn : 0 ≤ (4 * c / 3) * (a ^ 2 + 2 * a * B + a * (3 / c) + B * (B - 3 / c)) := by
    have hBpos : 0 < B := lt_of_lt_of_le (div_pos (by norm_num) hc) hB
    have : 0 ≤ B * (B - 3 / c) := mul_nonneg hBpos.le (by linarith)
    positivity
  linarith

/-- **Symmetric negative troughs & global lower bound of the KP-I lump soliton:**
Along `y = 0`, `u` attains its global minimum `-c / 6 < 0` at the two symmetric troughs
`x = c t ± 3 / √c`, and `-c / 6 ≤ u(x, y, t)` everywhere in `ℝ²`. -/
theorem kp1_lump_troughs {c : ℝ} (hc : 0 < c) (x y t : ℝ) :
    lumpSoliton c (c * t + 3 / Real.sqrt c) 0 t = -(c / 6) ∧
    lumpSoliton c (c * t - 3 / Real.sqrt c) 0 t = -(c / 6) ∧
    -(c / 6) ≤ lumpSoliton c x y t := by
  have hsq : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc.le
  have ht1 : lumpSoliton c (c * t + 3 / Real.sqrt c) 0 t = -(c / 6) := by
    unfold lumpSoliton lumpDenom
    have hsimp : (c * t + 3 / Real.sqrt c - c * t) ^ 2 = 9 / c := by
      rw [show c * t + 3 / Real.sqrt c - c * t = 3 / Real.sqrt c by ring, div_pow, hsq]; norm_num
    rw [hsimp]
    field_simp [hc.ne']; ring
  have ht2 : lumpSoliton c (c * t - 3 / Real.sqrt c) 0 t = -(c / 6) := by
    unfold lumpSoliton lumpDenom
    have hsimp : (c * t - 3 / Real.sqrt c - c * t) ^ 2 = 9 / c := by
      rw [show c * t - 3 / Real.sqrt c - c * t = -(3 / Real.sqrt c) by ring, neg_sq, div_pow, hsq]
      norm_num
    rw [hsimp]
    field_simp [hc.ne']; ring
  refine ⟨ht1, ht2, ?_⟩
  unfold lumpSoliton lumpDenom
  set a := (x - c * t) ^ 2
  set B := (c / 3) * y ^ 2 + 3 / c
  have hB : 3 / c ≤ B := by dsimp [B]; linarith [show 0 ≤ (c / 3) * y ^ 2 by positivity]
  have hD : 0 < a + B := by
    linarith [sq_nonneg (x - c * t), div_pos (by norm_num : (0 : ℝ) < 3) hc]
  rw [show -(x - c * t) ^ 2 + (c / 3) * y ^ 2 + 3 / c = B - a by dsimp [a, B]; ring]
  rw [show (x - c * t) ^ 2 + (c / 3) * y ^ 2 + 3 / c = a + B by dsimp [a, B]; ring]
  rw [le_div_iff₀ (sq_pos_of_pos hD)]
  have hdiff : 4 * (B - a) - -(c / 6) * (a + B) ^ 2 =
      (c / 6) * ((a + B - 12 / c) ^ 2 + (48 / c) * (B - 3 / c)) := by
    field_simp [hc.ne']; ring
  have hnn : 0 ≤ (c / 6) * ((a + B - 12 / c) ^ 2 + (48 / c) * (B - 3 / c)) := by
    have h1 : 0 ≤ (a + B - 12 / c) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (48 / c) * (B - 3 / c) :=
      mul_nonneg (div_nonneg (by norm_num) hc.le) (by linarith)
    positivity
  linarith

/-- **Algebraic `O(1/r^2)` decay of the KP-I lump soliton in all directions:**
`|lumpSoliton c x y t| ≤ 4 / ((x - c t)^2 + (c / 3) y^2 + 3 / c)` everywhere in `ℝ²`. -/
theorem kp1_lump_algebraic_decay {c : ℝ} (hc : 0 < c) (x y t : ℝ) :
    |lumpSoliton c x y t| ≤ 4 / lumpDenom c x y t := by
  have hDpos : 0 < lumpDenom c x y t := (kp1_lump_denom_pos hc x y t).2
  unfold lumpSoliton
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (sq_pos_of_pos hDpos)]
  have hnum : |-(x - c * t) ^ 2 + (c / 3) * y ^ 2 + 3 / c| ≤ lumpDenom c x y t := by
    unfold lumpDenom
    have h1 : 0 ≤ (x - c * t) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (c / 3) * y ^ 2 + 3 / c := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    4 * |-(x - c * t) ^ 2 + (c / 3) * y ^ 2 + 3 / c| / (lumpDenom c x y t) ^ 2
      ≤ 4 * lumpDenom c x y t / (lumpDenom c x y t) ^ 2 := by
        gcongr
    _ = 4 / lumpDenom c x y t := by
        field_simp [hDpos.ne']

/-- **Zero `x`-mass of the KP-I lump soliton:** along every line `y = const`,
`∫_{-∞}^{∞} lumpSoliton c x y t dx = 0`. -/
theorem kp1_lump_zero_x_mass {c : ℝ} (hc : 0 < c) (y t : ℝ) :
    ∫ x : ℝ, lumpSoliton c x y t = 0 := by
  let F : ℝ → ℝ := fun x => 4 * (x - c * t) / lumpDenom c x y t
  have hF : ∀ x, HasDerivAt F (lumpSoliton c x y t) x := by
    intro x
    have h := (kp1_lump_hirota_bilinear hc x y t).1
    have hfn : (fun x' => 2 * (2 * (x' - c * t) / lumpDenom c x' y t)) = F := by
      funext x'; dsimp [F]; ring
    rwa [hfn] at h
  have hBpos : 0 < (c / 3) * y ^ 2 + 3 / c := by positivity
  have hTop : Tendsto F atTop (𝓝 0) := by
    have hdom : ∀ x : ℝ, c * t + 1 ≤ x → |F x| ≤ 4 / (x - c * t) := by
      intro x hx
      have hξ : 0 < x - c * t := by linarith
      have hDpos : 0 < lumpDenom c x y t := (kp1_lump_denom_pos hc x y t).2
      have hDge : (x - c * t) ^ 2 ≤ lumpDenom c x y t := by
        unfold lumpDenom; linarith
      dsimp [F]
      rw [abs_of_pos (div_pos (by linarith) hDpos)]
      calc
        4 * (x - c * t) / lumpDenom c x y t ≤ 4 * (x - c * t) / (x - c * t) ^ 2 := by
          gcongr
        _ = 4 / (x - c * t) := by field_simp [hξ.ne']
    have hbound : Tendsto (fun x : ℝ => 4 / (x - c * t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop (c * t + 1)] with x hx
    simpa [Real.norm_eq_abs] using hdom x hx
  have hBot : Tendsto F atBot (𝓝 0) := by
    have hdom : ∀ x : ℝ, x ≤ c * t - 1 → |F x| ≤ 4 / (c * t - x) := by
      intro x hx
      have hξ : 0 < c * t - x := by linarith
      have hDpos : 0 < lumpDenom c x y t := (kp1_lump_denom_pos hc x y t).2
      have hDge : (c * t - x) ^ 2 ≤ lumpDenom c x y t := by
        unfold lumpDenom; nlinarith
      dsimp [F]
      rw [abs_div, abs_of_pos hDpos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_neg (by linarith : x - c * t < 0)]
      calc
        4 * -(x - c * t) / lumpDenom c x y t = 4 * (c * t - x) / lumpDenom c x y t := by ring
        _ ≤ 4 * (c * t - x) / (c * t - x) ^ 2 := by gcongr
        _ = 4 / (c * t - x) := by field_simp [hξ.ne']
    have hbound : Tendsto (fun x : ℝ => 4 / (c * t - x)) atBot (𝓝 0) := by
      have hsub : Tendsto (fun x : ℝ => c * t - x) atBot atTop := by
        have h := tendsto_const_nhds (x := c * t).add_atTop tendsto_neg_atBot_atTop
        simpa [sub_eq_add_neg] using h
      exact tendsto_const_nhds.div_atTop hsub
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_le_atBot (c * t - 1)] with x hx
    simpa [Real.norm_eq_abs] using hdom x hx
  have hint_dom : Integrable (fun x : ℝ => 4 / lumpDenom c x y t) := by
    set B := (c / 3) * y ^ 2 + 3 / c
    have hB : 0 < B := hBpos
    have hrt : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
    let G0 : ℝ → ℝ := fun u => (4 / Real.sqrt B) * Real.arctan (u / Real.sqrt B)
    have hG0 : ∀ u, HasDerivAt G0 (4 / (u ^ 2 + B)) u := by
      intro u
      have h1 := (hasDerivAt_id' u).div_const (Real.sqrt B)
      have h2 := (hasDerivAt_comp_fn h1 (Real.hasDerivAt_arctan (u / Real.sqrt B))).const_mul
        (4 / Real.sqrt B)
      convert h2 using 1
      have hsqB : (Real.sqrt B) ^ 2 = B := Real.sq_sqrt hB.le
      have hne1 : 1 + (u / Real.sqrt B) ^ 2 ≠ 0 := by positivity
      have hne2 : u ^ 2 + B ≠ 0 := by positivity
      field_simp [hrt.ne', hne1, hne2]
      nlinarith [hsqB]
    have hG0Top : Tendsto G0 atTop (𝓝 ((4 / Real.sqrt B) * (Real.pi / 2))) := by
      have harg : Tendsto (fun u : ℝ => u / Real.sqrt B) atTop atTop :=
        tendsto_id.atTop_div_const hrt
      exact ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg).const_mul _
    have hint0 : Integrable (fun u : ℝ => 4 / (u ^ 2 + B)) :=
      integrable_of_even_nonneg_hasDerivAt hG0
        (fun u => by positivity)
        (fun u => by ring_nf)
        hG0Top
    have hshift := hint0.comp_sub_right (c * t)
    have hEq : (fun x : ℝ => 4 / lumpDenom c x y t) =
        fun x : ℝ => 4 / ((x - c * t) ^ 2 + B) := by
      funext x; unfold lumpDenom; dsimp [B]; ring
    rw [hEq]
    exact hshift
  have hcont : Continuous (fun x : ℝ => lumpSoliton c x y t) := by
    unfold lumpSoliton lumpDenom
    have hden_ne : ∀ x : ℝ, ((x - c * t) ^ 2 + c / 3 * y ^ 2 + 3 / c) ^ 2 ≠ 0 :=
      fun x => pow_ne_zero 2 (kp1_lump_denom_pos hc x y t).2.ne'
    have hlin : Continuous (fun x : ℝ => x - c * t) := continuous_id.sub continuous_const
    exact (continuous_const.mul
      ((((hlin.pow 2).neg).add continuous_const).add continuous_const)).div
      ((((hlin.pow 2).add continuous_const).add continuous_const).pow 2) hden_ne
  have hint : Integrable (fun x : ℝ => lumpSoliton c x y t) :=
    hint_dom.mono' hcont.aestronglyMeasurable
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs]; exact kp1_lump_algebraic_decay hc x y t))
  have hFTC := integral_of_hasDerivAt_of_tendsto hF hint hBot hTop
  simpa using hFTC

/-- **KP-II rational lump obstruction:**
For a quadratic Hirota tau-function `D(ξ, y) = ξ^2 + a y^2 + b` (`ξ = x - v t`) to satisfy the
KP Hirota bilinear equation `(D D_xt - D_x D_t) + 3 D_xx^2 + 3 s (D D_yy - D_y^2) = 0` everywhere,
we must have `v = -3 s a` and `s a b = -1`. Consequently, for **KP-II** (`s = +1`), `a b = -1 < 0`,
so NO positive-definite (`a > 0, b > 0`) nonsingular rational lump denominator exists in KP-II. -/
theorem kp2_no_positive_lump_denominator (s v a b : ℝ)
    (hHirota : ∀ ξ y : ℝ,
      let D := ξ ^ 2 + a * y ^ 2 + b
      (D * (-2 * v) - (2 * ξ) * (-2 * v * ξ)) + 3 * (2 : ℝ) ^ 2 +
        3 * s * (D * (2 * a) - (2 * a * y) ^ 2) = 0) :
    (v = -3 * s * a ∧ s * a * b = -1) ∧
    (s = 1 → ¬ (0 < a ∧ 0 < b)) := by
  have h00 := hHirota 0 0
  have h10 := hHirota 1 0
  dsimp only at h00 h10
  have hv : v = -3 * s * a := by linarith
  have hsab : s * a * b = -1 := by
    rw [hv] at h00
    linarith
  refine ⟨⟨hv, hsab⟩, ?_⟩
  rintro rfl ⟨ha, hb⟩
  have hpos : 0 < 1 * a * b := by positivity
  linarith

end SovietLean.KadomtsevPetviashvili1970
