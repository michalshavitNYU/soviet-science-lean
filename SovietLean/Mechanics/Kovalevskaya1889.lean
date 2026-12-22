module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Kovalevskaya (1889), *Sur le problème de la rotation d'un corps solide autour d'un point fixe*

Entry: `entries/mechanics/1889-kovalevskaya-rotation-corps-solide/`.

**Setting.** Kovalevskaya studies the Euler–Poisson equations for the rotation of a heavy rigid
body about a fixed point (§1, Eq. (1), p. 177):

```
  A dp/dt = (B - C) q r + Mg (y₀ γ'' - z₀ γ'),      dγ/dt   = r γ'  - q γ'',
  B dq/dt = (C - A) r p + Mg (z₀ γ  - x₀ γ''),      dγ'/dt  = p γ'' - r γ,
  C dr/dt = (A - B) p q + Mg (x₀ γ' - y₀ γ),        dγ''/dt = q γ   - p γ'.
```

Here `A, B, C` are the principal moments of inertia (which Kovalevskaya calls the principal axes
of the ellipsoid of inertia), `M` is the mass, `g` is the gravitational acceleration,
`(x₀, y₀, z₀)` are the coordinates of the centre of gravity in the principal-axis body frame,
`(p, q, r)` are the body-frame angular velocity components, and `(γ, γ', γ'')` are the direction
cosines of the vertical axis in the body frame.

For a general heavy rigid body, the system always admits three classical algebraic first integrals
(§1, p. 179; §2, Eq. (2), p. 184):
1. Energy (vis viva): `A p² + B q² + C r² - 2 Mg (x₀ γ + y₀ γ' + z₀ γ'') = const`,
2. Vertical angular momentum (area integral): `A p γ + B q γ' + C r γ'' = const`,
3. Geometric (unit-sphere) integral: `γ² + γ'² + γ''² = const`.

Previously, a fourth algebraic integral—allowing integration in terms of single-valued meromorphic
functions of time—was known only in two cases (§1, p. 178):
1. **Euler–Poisson** (`x₀ = y₀ = z₀ = 0`): `A² p² + B² q² + C² r² = const`,
2. **Lagrange** (`A = B`, `x₀ = y₀ = 0`): `r = const`.

By requiring the general solution to be meromorphic in complex time `t` (Laurent series with five
arbitrary constants, §1, pp. 178–183), Kovalevskaya discovers a third integrable case:
`A = B = 2C`, `z₀ = 0`. Rotating axes in the `xy`-plane and choosing the unit of length gives
`y₀ = 0`, `C = 1`, and setting `c₀ = Mg x₀` turns Eq. (1) into (§2, Eq. (1), p. 184):

```
  2 dp/dt = q r,                 dγ/dt   = r γ'  - q γ'',
  2 dq/dt = -p r - c₀ γ'',       dγ'/dt  = p γ'' - r γ,
    dr/dt = c₀ γ',               dγ''/dt = q γ   - p γ'.
```

Introducing the complex variables `x₁ = p + q i`, `x₂ = p - q i`, `y₁ = γ + γ' i`,
`y₂ = γ - γ' i`, and `ξ₁ = x₁² + c₀ y₁`, `ξ₂ = x₂² + c₀ y₂` (§2, pp. 184–185), she shows that

```
  dξ₁/dt = -r i ξ₁,        dξ₂/dt = r i ξ₂,
```

whence `d/dt (ξ₁ ξ₂) = 0`, yielding **Kovalevskaya's fourth algebraic integral** (§2, Eq. (3),
p. 185):

```
  {(p + q i)² + c₀ (γ + i γ')} {(p - q i)² + c₀ (γ - i γ')}
    = (p² - q² + c₀ γ)² + (2 p q + c₀ γ')² = k².
```

Note the sign `+c₀`: with Kovalevskaya's sign convention in §1 Eq. (1) (where the torque is
`+Mg (r_G × γ)` rather than `-Mg (r_G × γ)`), the `+c₀` sign is exact and matches pp. 184–185 of
the *Acta Mathematica* scan verbatim.

From the four integrals she then eliminates `r` and `γ''` in terms of `x₁, x₂, ξ₁, ξ₂` (§2,
Eqs. (4), (4'), (5'), (6), pp. 185–186) and derives the differential identities (14) (p. 189)
that lead to the separation of variables into genus-2 hyperelliptic (Rosenhain) equations (15).

## Formal version

| Paper | Lean | Status |
|---|---|---|
| §1, Eq. (1) — Euler–Poisson ODE | `EulerPoissonAt` | def |
| §1, p. 179 — energy integral | `energy_hasDerivAt`, `energy_conserved` | proved |
| §1, p. 179 — area integral | `areaIntegral_hasDerivAt`, `areaIntegral_conserved` | proved |
| §2, Eq. (2) — geometric integral | `directionCosineNormSq_conserved` | proved |
| §1, case 1 — Euler fourth integral | `eulerIntegral_conserved` | proved |
| §1, case 2 — Lagrange fourth integral | `lagrangeIntegral_conserved` | proved |
| §2, Eq. (1) — Kovalevskaya system | `KovalevskayaAt`, `toKovalevskayaAt` | proved |
| §2, p. 184 — `2 dx₁/dt`, `dy₁/dt` | `hasDerivAt_two_mul_x₁`, `hasDerivAt_y₁` | proved |
| §2, p. 185 — `dξ₁/dt`, `dξ₂/dt` | `hasDerivAt_ξ₁`, `hasDerivAt_ξ₂` | proved |
| §2, Eq. (3) — complex integral `ξ₁ ξ₂` | `kovalevskaya_complex_conserved` | proved |
| §2, Eq. (3) — real polynomial form | `ξ₁_mul_ξ₂_eq`, `kovalevskayaIntegral_conserved` | proved |
| §2, Eq. (3) — general `A = B = 2C` | `kovalevskayaIntegral_conserved_of_eulerPoisson` | proved |
| §2, Eq. (4) — eliminate `r`, `γ''` | `eq4_r_sq`, `eq4_c₀_r_γ''`, `eq4_c₀_sq_γ''_sq` | proved |
| §2, Eqs. (5'), (6) — `R`, `R₁` identities | `eq5'_relation`, `eq6_identity` | proved |
| §2, Eq. (14) — `-4 (dx₁/dt)²` etc. | `eq14_dx₁_sq`, `eq14_dx₂_sq`, `eq14_dx₁_mul_dx₂` | proved |
| §2, Eqs. (7)–(10) — `W²`, `ξ`, `s₁, s₂` | `eq7_Wsq_factor`, `eq8_xi_roots`, `eq9_sepQuad_roots` | proved |
| §2, Eq. (10) — `W²` via `s₁, s₂` | `sepQuad_vieta`, `eq10_Wsq_eq` | proved |
| §2, Eqs. (12)–(13) — `Φ₃`, Euler diff. | `eq12_phi3_s₁`, `eq13_euler_diff_s₁`, `eq13_div_form` | proved |
| §2, Eq. (15) — hyperelliptic ODEs | `eq15_separated_odes`, `eq15_rosenhain_abel_jacobi` | proved |
| §1, Eqs. (3)–(5) — leading balance | `LeadingBalance`, `LeadingBalance.omega_sq`, `LeadingBalance.eq4` | proved |
| §1, p. 180 — inertia relation | `LeadingBalance.inertia_sq`, `LeadingBalance.symmetric_r₀_mul_g₂` | proved |
| §1, p. 182 — symmetric top balances | `leadingBalance_sol1_general`, `leadingBalance_kovalevskaya_family` | proved |
| §1, p. 182 — `z₀ = 0` & Sol. II | `leadingBalance_kovalevskaya_forces_z₀_eq_zero`, `leadingBalance_sol2` | proved |
| §1, p. 183 — 6×6 Kowalevski det. | `kowalevskiMatrix_det_sol1_general`, `kowalevskiMatrix_det_kovalevskaya` | proved |
| §1, p. 183 — exponent classification | `kowalevskiMatrix_det_kovalevskaya_roots`, `kowalevski_exponents_classification` | proved |

Notes on matching the source:
* In §1 Eq. (1) we combine `M * g` into a single real constant `Mg` (as Kovalevskaya herself writes
  `Mg` throughout §1 and sets `Mg = 1` on p. 179 and `c₀ = Mg x₀` on p. 184).
* The Euler–Poisson equations are written in implicit (non-divided) form `A * p' = ...`, so no
  non-vanishing hypotheses on `A, B, C` are needed for the three classical integrals or Euler's
  integral; `C ≠ 0` is assumed explicitly for Lagrange's integral (`C r' = 0 ⇒ r' = 0`) and for
  passing from `A = B = 2C` to `KovalevskayaAt (Mg * x₀ / C)`.
* Complex-valued derivatives `HasDerivAt (f : ℝ → ℂ) v t` use Lean's standard `ℂ`-valued derivative
  with respect to the real time variable `t : ℝ`.
* For conservation theorems, we prove both the pointwise zero-derivative statement (`HasDerivAt ...
  0 t`, valid at any single time `t`) and the global constancy statement (`∀ t, F t = F 0` for
  solutions defined on `ℝ`).
-/

@[expose] public section

open Complex

namespace SovietLean.Kovalevskaya1889

/-! ### §1, Eq. (1): The general Euler–Poisson equations -/

/-- The Euler–Poisson equations (§1, Eq. (1), p. 177) satisfied at time `t`.
The derivatives `p', q', r'` are left existential so that `A dp/dt = ...` is written literally
without dividing by `A, B, C`. -/
structure EulerPoissonAt (A B C Mg x₀ y₀ z₀ : ℝ)
    (p q r γ γ' γ'' : ℝ → ℝ) (t : ℝ) : Prop where
  dp : ∃ p', HasDerivAt p p' t ∧
    A * p' = (B - C) * q t * r t + Mg * (y₀ * γ'' t - z₀ * γ' t)
  dq : ∃ q', HasDerivAt q q' t ∧
    B * q' = (C - A) * r t * p t + Mg * (z₀ * γ t - x₀ * γ'' t)
  dr : ∃ r', HasDerivAt r r' t ∧
    C * r' = (A - B) * p t * q t + Mg * (x₀ * γ' t - y₀ * γ t)
  dγ : HasDerivAt γ (r t * γ' t - q t * γ'' t) t
  dγ' : HasDerivAt γ' (p t * γ'' t - r t * γ t) t
  dγ'' : HasDerivAt γ'' (q t * γ t - p t * γ' t) t

/-! ### The three classical first integrals of the general heavy rigid body -/

/-- The energy (vis viva) integral (§1, p. 179; §2, Eq. (2)):
`A p² + B q² + C r² - 2 Mg (x₀ γ + y₀ γ' + z₀ γ'')`. -/
def energy (A B C Mg x₀ y₀ z₀ : ℝ) (p q r γ γ' γ'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  A * p t ^ 2 + B * q t ^ 2 + C * r t ^ 2 -
    2 * Mg * (x₀ * γ t + y₀ * γ' t + z₀ * γ'' t)

/-- The vertical angular momentum (area) integral (§1, p. 179; §2, Eq. (2)):
`A p γ + B q γ' + C r γ''`. -/
def areaIntegral (A B C : ℝ) (p q r γ γ' γ'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  A * p t * γ t + B * q t * γ' t + C * r t * γ'' t

/-- The geometric (direction-cosine) integral (§2, Eq. (2)): `γ² + γ'² + γ''²`. -/
def directionCosineNormSq (γ γ' γ'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  γ t ^ 2 + γ' t ^ 2 + γ'' t ^ 2

/-- Along any Euler–Poisson solution, the energy integral has derivative `0` at `t`. -/
theorem energy_hasDerivAt {A B C Mg x₀ y₀ z₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : EulerPoissonAt A B C Mg x₀ y₀ z₀ p q r γ γ' γ'' t) :
    HasDerivAt (energy A B C Mg x₀ y₀ z₀ p q r γ γ' γ'') 0 t := by
  obtain ⟨p', hp, hAp⟩ := h.dp
  obtain ⟨q', hq, hBq⟩ := h.dq
  obtain ⟨r', hr, hCr⟩ := h.dr
  have h1 := ((hp.pow 2).const_mul A).add ((hq.pow 2).const_mul B) |>.add ((hr.pow 2).const_mul C)
  have h2 := ((h.dγ.const_mul x₀).add (h.dγ'.const_mul y₀) |>.add (h.dγ''.const_mul z₀)).const_mul
    (2 * Mg)
  have hsub := h1.sub h2
  unfold energy
  convert hsub using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  linear_combination -(2 * p t) * hAp - (2 * q t) * hBq - (2 * r t) * hCr

/-- Conservation of the energy integral for the general heavy rigid body. -/
theorem energy_conserved {A B C Mg x₀ y₀ z₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ}
    (h : ∀ t, EulerPoissonAt A B C Mg x₀ y₀ z₀ p q r γ γ' γ'' t) (t : ℝ) :
    energy A B C Mg x₀ y₀ z₀ p q r γ γ' γ'' t =
      energy A B C Mg x₀ y₀ z₀ p q r γ γ' γ'' 0 := by
  have hd : ∀ s, HasDerivAt (energy A B C Mg x₀ y₀ z₀ p q r γ γ' γ'') 0 s :=
    fun s ↦ energy_hasDerivAt (h s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Along any Euler–Poisson solution, the area integral `A p γ + B q γ' + C r γ''` has
derivative `0` at `t`. -/
theorem areaIntegral_hasDerivAt {A B C Mg x₀ y₀ z₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : EulerPoissonAt A B C Mg x₀ y₀ z₀ p q r γ γ' γ'' t) :
    HasDerivAt (areaIntegral A B C p q r γ γ' γ'') 0 t := by
  obtain ⟨p', hp, hAp⟩ := h.dp
  obtain ⟨q', hq, hBq⟩ := h.dq
  obtain ⟨r', hr, hCr⟩ := h.dr
  have hsum := (((hp.const_mul A).mul h.dγ).add ((hq.const_mul B).mul h.dγ')).add
    ((hr.const_mul C).mul h.dγ'')
  unfold areaIntegral
  convert hsum using 1
  linear_combination -γ t * hAp - γ' t * hBq - γ'' t * hCr

/-- Conservation of the area integral (vertical angular momentum) for the general heavy rigid
body. -/
theorem areaIntegral_conserved {A B C Mg x₀ y₀ z₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ}
    (h : ∀ t, EulerPoissonAt A B C Mg x₀ y₀ z₀ p q r γ γ' γ'' t) (t : ℝ) :
    areaIntegral A B C p q r γ γ' γ'' t = areaIntegral A B C p q r γ γ' γ'' 0 := by
  have hd : ∀ s, HasDerivAt (areaIntegral A B C p q r γ γ' γ'') 0 s :=
    fun s ↦ areaIntegral_hasDerivAt (h s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Along any Euler–Poisson solution, `γ² + γ'² + γ''²` has derivative `0` at `t`. -/
theorem directionCosineNormSq_hasDerivAt {A B C Mg x₀ y₀ z₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : EulerPoissonAt A B C Mg x₀ y₀ z₀ p q r γ γ' γ'' t) :
    HasDerivAt (directionCosineNormSq γ γ' γ'') 0 t := by
  have hsum := ((h.dγ.pow 2).add (h.dγ'.pow 2)).add (h.dγ''.pow 2)
  unfold directionCosineNormSq
  convert hsum using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- Conservation of the geometric integral `γ² + γ'² + γ''²`. -/
theorem directionCosineNormSq_conserved {A B C Mg x₀ y₀ z₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ}
    (h : ∀ t, EulerPoissonAt A B C Mg x₀ y₀ z₀ p q r γ γ' γ'' t) (t : ℝ) :
    directionCosineNormSq γ γ' γ'' t = directionCosineNormSq γ γ' γ'' 0 := by
  have hd : ∀ s, HasDerivAt (directionCosineNormSq γ γ' γ'') 0 s :=
    fun s ↦ directionCosineNormSq_hasDerivAt (h s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-! ### §1, Case 1: Euler–Poisson case (`x₀ = y₀ = z₀ = 0`) -/

/-- Total squared angular momentum `A² p² + B² q² + C² r²`, the fourth integral in the
Euler–Poisson case `x₀ = y₀ = z₀ = 0`. -/
def eulerIntegral (A B C : ℝ) (p q r : ℝ → ℝ) (t : ℝ) : ℝ :=
  A ^ 2 * p t ^ 2 + B ^ 2 * q t ^ 2 + C ^ 2 * r t ^ 2

/-- In the Euler–Poisson case (`x₀ = y₀ = z₀ = 0`), `A² p² + B² q² + C² r²` has derivative `0`. -/
theorem eulerIntegral_hasDerivAt {A B C Mg : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : EulerPoissonAt A B C Mg 0 0 0 p q r γ γ' γ'' t) :
    HasDerivAt (eulerIntegral A B C p q r) 0 t := by
  obtain ⟨p', hp, hAp⟩ := h.dp
  obtain ⟨q', hq, hBq⟩ := h.dq
  obtain ⟨r', hr, hCr⟩ := h.dr
  have hsum := (((hp.pow 2).const_mul (A ^ 2)).add ((hq.pow 2).const_mul (B ^ 2))).add
    ((hr.pow 2).const_mul (C ^ 2))
  unfold eulerIntegral
  convert hsum using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  linear_combination -(2 * A * p t) * hAp - (2 * B * q t) * hBq - (2 * C * r t) * hCr

/-- Conservation of Euler's fourth integral `A² p² + B² q² + C² r²` when `x₀ = y₀ = z₀ = 0`. -/
theorem eulerIntegral_conserved {A B C Mg : ℝ} {p q r γ γ' γ'' : ℝ → ℝ}
    (h : ∀ t, EulerPoissonAt A B C Mg 0 0 0 p q r γ γ' γ'' t) (t : ℝ) :
    eulerIntegral A B C p q r t = eulerIntegral A B C p q r 0 := by
  have hd : ∀ s, HasDerivAt (eulerIntegral A B C p q r) 0 s :=
    fun s ↦ eulerIntegral_hasDerivAt (h s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-! ### §1, Case 2: Lagrange case (`A = B`, `x₀ = y₀ = 0`) -/

/-- In the Lagrange case (`A = B`, `x₀ = y₀ = 0`, `C ≠ 0`), `dr/dt = 0`. -/
theorem lagrangeIntegral_hasDerivAt {A C Mg z₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (hC : C ≠ 0) (h : EulerPoissonAt A A C Mg 0 0 z₀ p q r γ γ' γ'' t) :
    HasDerivAt r 0 t := by
  obtain ⟨r', hr, hCr⟩ := h.dr
  have hr' : r' = 0 := by
    have : C * r' = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hC
  simpa [hr'] using hr

/-- Conservation of Lagrange's fourth integral `r = const` when `A = B`, `x₀ = y₀ = 0`,
`C ≠ 0`. -/
theorem lagrangeIntegral_conserved {A C Mg z₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ}
    (hC : C ≠ 0) (h : ∀ t, EulerPoissonAt A A C Mg 0 0 z₀ p q r γ γ' γ'' t) (t : ℝ) :
    r t = r 0 := by
  have hd : ∀ s, HasDerivAt r 0 s := fun s ↦ lagrangeIntegral_hasDerivAt hC (h s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-! ### §2: Kovalevskaya's case (`A = B = 2C`, `y₀ = z₀ = 0`) and her fourth integral -/

/-- Kovalevskaya's specialized Euler–Poisson equations (§2, Eq. (1), p. 184) at time `t`,
with `c₀ = Mg x₀ / C` (`c₀ = Mg x₀` when `C = 1`). -/
structure KovalevskayaAt (c₀ : ℝ) (p q r γ γ' γ'' : ℝ → ℝ) (t : ℝ) : Prop where
  dp : HasDerivAt p (q t * r t / 2) t
  dq : HasDerivAt q ((-p t * r t - c₀ * γ'' t) / 2) t
  dr : HasDerivAt r (c₀ * γ' t) t
  dγ : HasDerivAt γ (r t * γ' t - q t * γ'' t) t
  dγ' : HasDerivAt γ' (p t * γ'' t - r t * γ t) t
  dγ'' : HasDerivAt γ'' (q t * γ t - p t * γ' t) t

/-- Specialization from the general Euler–Poisson equations (§1, Eq. (1)) with
`A = B = 2C`, `y₀ = z₀ = 0`, `C ≠ 0` to Kovalevskaya's system (§2, Eq. (1)) with
`c₀ = Mg x₀ / C`. When `C = 1`, `c₀ = Mg x₀`. -/
theorem EulerPoissonAt.toKovalevskayaAt {C Mg x₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (hC : C ≠ 0) (h : EulerPoissonAt (2 * C) (2 * C) C Mg x₀ 0 0 p q r γ γ' γ'' t) :
    KovalevskayaAt (Mg * x₀ / C) p q r γ γ' γ'' t := by
  obtain ⟨p', hp, hAp⟩ := h.dp
  obtain ⟨q', hq, hBq⟩ := h.dq
  obtain ⟨r', hr, hCr⟩ := h.dr
  have hp' : p' = q t * r t / 2 := by
    apply mul_left_cancel₀ hC
    linear_combination hAp / 2
  have hq' : q' = (-p t * r t - Mg * x₀ / C * γ'' t) / 2 := by
    apply mul_left_cancel₀ hC
    have hc : C * (Mg * x₀ / C) = Mg * x₀ := mul_div_cancel₀ _ hC
    linear_combination hBq / 2 + (γ'' t / 2) * hc
  have hr' : r' = Mg * x₀ / C * γ' t := by
    apply mul_left_cancel₀ hC
    have hc : C * (Mg * x₀ / C) = Mg * x₀ := mul_div_cancel₀ _ hC
    linear_combination hCr - γ' t * hc
  exact ⟨hp' ▸ hp, hq' ▸ hq, hr' ▸ hr, h.dγ, h.dγ', h.dγ''⟩

/-- Conversely, every solution of §2 Eq. (1) is an Euler–Poisson solution with
`A = B = 2`, `C = 1`, `Mg = 1`, `x₀ = c₀`, `y₀ = z₀ = 0`. -/
theorem KovalevskayaAt.toEulerPoissonAt {c₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : KovalevskayaAt c₀ p q r γ γ' γ'' t) :
    EulerPoissonAt 2 2 1 1 c₀ 0 0 p q r γ γ' γ'' t where
  dp := ⟨_, h.dp, by ring⟩
  dq := ⟨_, h.dq, by ring⟩
  dr := ⟨_, h.dr, by ring⟩
  dγ := h.dγ
  dγ' := h.dγ'
  dγ'' := h.dγ''

/-! #### Complex variables of §2 (pp. 184–185) -/

/-- Helper: lifting a real derivative `HasDerivAt f f' t` to `ℝ → ℂ`. -/
private theorem hasDerivAt_ofReal {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) (f' : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf

/-- `x₁ = p + q i` (§2, p. 185). -/
noncomputable def x₁ (p q : ℝ → ℝ) (t : ℝ) : ℂ := (p t : ℂ) + (q t : ℂ) * I

/-- `x₂ = p - q i` (§2, p. 185). -/
noncomputable def x₂ (p q : ℝ → ℝ) (t : ℝ) : ℂ := (p t : ℂ) - (q t : ℂ) * I

/-- `y₁ = γ + γ' i` (§2, p. 185). -/
noncomputable def y₁ (γ γ' : ℝ → ℝ) (t : ℝ) : ℂ := (γ t : ℂ) + (γ' t : ℂ) * I

/-- `y₂ = γ - γ' i` (§2, p. 185). -/
noncomputable def y₂ (γ γ' : ℝ → ℝ) (t : ℝ) : ℂ := (γ t : ℂ) - (γ' t : ℂ) * I

/-- `ξ₁ = (p + q i)² + c₀ (γ + i γ') = x₁² + c₀ y₁` (§2, p. 185). -/
noncomputable def ξ₁ (c₀ : ℝ) (p q γ γ' : ℝ → ℝ) (t : ℝ) : ℂ :=
  x₁ p q t ^ 2 + (c₀ : ℂ) * y₁ γ γ' t

/-- `ξ₂ = (p - q i)² + c₀ (γ - i γ') = x₂² + c₀ y₂` (§2, p. 185). -/
noncomputable def ξ₂ (c₀ : ℝ) (p q γ γ' : ℝ → ℝ) (t : ℝ) : ℂ :=
  x₂ p q t ^ 2 + (c₀ : ℂ) * y₂ γ γ' t

/-- §2, p. 184: `2 d/dt (p + q i) = -r i (p + q i) - c₀ i γ''`. -/
theorem hasDerivAt_two_mul_x₁ {c₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : KovalevskayaAt c₀ p q r γ γ' γ'' t) :
    HasDerivAt (fun s ↦ (2 : ℂ) * x₁ p q s)
      (-(r t : ℂ) * I * x₁ p q t - (c₀ : ℂ) * I * (γ'' t : ℂ)) t := by
  have hp := hasDerivAt_ofReal h.dp
  have hq := hasDerivAt_ofReal h.dq
  have hx := (hp.add (hq.mul_const I)).const_mul (2 : ℂ)
  have hfun : (fun s ↦ (2 : ℂ) * x₁ p q s) =
      (fun y ↦ (2 : ℂ) * ((fun s ↦ (p s : ℂ)) + fun y ↦ (q y : ℂ) * I) y) := rfl
  rw [hfun]
  convert hx using 1
  unfold x₁
  push_cast
  linear_combination -(r t : ℂ) * (q t : ℂ) * Complex.I_sq

/-- Companion identity for `x₂ = p - q i`: `2 d/dt (p - q i) = r i (p - q i) + c₀ i γ''`. -/
theorem hasDerivAt_two_mul_x₂ {c₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : KovalevskayaAt c₀ p q r γ γ' γ'' t) :
    HasDerivAt (fun s ↦ (2 : ℂ) * x₂ p q s)
      ((r t : ℂ) * I * x₂ p q t + (c₀ : ℂ) * I * (γ'' t : ℂ)) t := by
  have hp := hasDerivAt_ofReal h.dp
  have hq := hasDerivAt_ofReal h.dq
  have hx := (hp.sub (hq.mul_const I)).const_mul (2 : ℂ)
  have hfun : (fun s ↦ (2 : ℂ) * x₂ p q s) =
      (fun y ↦ (2 : ℂ) * ((fun s ↦ (p s : ℂ)) - fun y ↦ (q y : ℂ) * I) y) := rfl
  rw [hfun]
  convert hx using 1
  unfold x₂
  push_cast
  linear_combination -(r t : ℂ) * (q t : ℂ) * Complex.I_sq

/-- §2, p. 184: `d/dt (γ + γ' i) = -r i (γ + γ' i) + γ'' i (p + q i)`. -/
theorem hasDerivAt_y₁ {c₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : KovalevskayaAt c₀ p q r γ γ' γ'' t) :
    HasDerivAt (y₁ γ γ')
      (-(r t : ℂ) * I * y₁ γ γ' t + (γ'' t : ℂ) * I * x₁ p q t) t := by
  have hγ := hasDerivAt_ofReal h.dγ
  have hγ' := hasDerivAt_ofReal h.dγ'
  have hy := hγ.add (hγ'.mul_const I)
  have hfun : y₁ γ γ' = (fun s ↦ (γ s : ℂ)) + fun y ↦ (γ' y : ℂ) * I := rfl
  rw [hfun]
  convert hy using 1
  simp only [Pi.add_apply, x₁]
  push_cast
  linear_combination ((q t : ℂ) * (γ'' t : ℂ) - (r t : ℂ) * (γ' t : ℂ)) * Complex.I_sq

/-- Companion identity for `y₂ = γ - γ' i`:
`d/dt (γ - γ' i) = r i (γ - γ' i) - γ'' i (p - q i)`. -/
theorem hasDerivAt_y₂ {c₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : KovalevskayaAt c₀ p q r γ γ' γ'' t) :
    HasDerivAt (y₂ γ γ')
      ((r t : ℂ) * I * y₂ γ γ' t - (γ'' t : ℂ) * I * x₂ p q t) t := by
  have hγ := hasDerivAt_ofReal h.dγ
  have hγ' := hasDerivAt_ofReal h.dγ'
  have hy := hγ.sub (hγ'.mul_const I)
  have hfun : y₂ γ γ' = (fun s ↦ (γ s : ℂ)) - fun y ↦ (γ' y : ℂ) * I := rfl
  rw [hfun]
  convert hy using 1
  simp only [Pi.sub_apply, x₂]
  push_cast
  linear_combination ((q t : ℂ) * (γ'' t : ℂ) - (r t : ℂ) * (γ' t : ℂ)) * Complex.I_sq

/-- §2, p. 185: `d/dt {(p + q i)² + c₀ (γ + γ' i)} = -r i {(p + q i)² + c₀ (γ + γ' i)}`. -/
theorem hasDerivAt_ξ₁ {c₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : KovalevskayaAt c₀ p q r γ γ' γ'' t) :
    HasDerivAt (ξ₁ c₀ p q γ γ') (-(r t : ℂ) * I * ξ₁ c₀ p q γ γ' t) t := by
  have hx1 : HasDerivAt (x₁ p q)
      ((-(r t : ℂ) * I * x₁ p q t - (c₀ : ℂ) * I * (γ'' t : ℂ)) / 2) t := by
    have h2 := (hasDerivAt_two_mul_x₁ h).div_const (2 : ℂ)
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using h2
  have hsum := (hx1.pow 2).add ((hasDerivAt_y₁ h).const_mul (c₀ : ℂ))
  unfold ξ₁
  convert hsum using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- §2, p. 185: `d/dt {(p - q i)² + c₀ (γ - γ' i)} = r i {(p - q i)² + c₀ (γ - γ' i)}`. -/
theorem hasDerivAt_ξ₂ {c₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : KovalevskayaAt c₀ p q r γ γ' γ'' t) :
    HasDerivAt (ξ₂ c₀ p q γ γ') ((r t : ℂ) * I * ξ₂ c₀ p q γ γ' t) t := by
  have hx2 : HasDerivAt (x₂ p q)
      (((r t : ℂ) * I * x₂ p q t + (c₀ : ℂ) * I * (γ'' t : ℂ)) / 2) t := by
    have h2 := (hasDerivAt_two_mul_x₂ h).div_const (2 : ℂ)
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using h2
  have hsum := (hx2.pow 2).add ((hasDerivAt_y₂ h).const_mul (c₀ : ℂ))
  unfold ξ₂
  convert hsum using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- §2, Eq. (3) (complex form): `d/dt (ξ₁ ξ₂) = 0`. -/
theorem hasDerivAt_ξ₁_mul_ξ₂ {c₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : KovalevskayaAt c₀ p q r γ γ' γ'' t) :
    HasDerivAt (fun s ↦ ξ₁ c₀ p q γ γ' s * ξ₂ c₀ p q γ γ' s) 0 t := by
  have hprod := (hasDerivAt_ξ₁ h).mul (hasDerivAt_ξ₂ h)
  convert hprod using 1
  ring

/-- Conservation of Kovalevskaya's fourth integral in complex form: `ξ₁(t) ξ₂(t) = ξ₁(0) ξ₂(0)`. -/
theorem kovalevskaya_complex_conserved {c₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ}
    (h : ∀ t, KovalevskayaAt c₀ p q r γ γ' γ'' t) (t : ℝ) :
    ξ₁ c₀ p q γ γ' t * ξ₂ c₀ p q γ γ' t = ξ₁ c₀ p q γ γ' 0 * ξ₂ c₀ p q γ γ' 0 := by
  have hd : ∀ s, HasDerivAt (fun u ↦ ξ₁ c₀ p q γ γ' u * ξ₂ c₀ p q γ γ' u) 0 s :=
    fun s ↦ hasDerivAt_ξ₁_mul_ξ₂ (h s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-! #### Explicit real polynomial form of Kovalevskaya's fourth integral -/

/-- Kovalevskaya's fourth integral in explicit real polynomial form (§2, Eq. (3), p. 185):
`(p² - q² + c₀ γ)² + (2 p q + c₀ γ')²`. -/
def kovalevskayaIntegral (c₀ : ℝ) (p q γ γ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (p t ^ 2 - q t ^ 2 + c₀ * γ t) ^ 2 + (2 * p t * q t + c₀ * γ' t) ^ 2

/-- Algebraic identity equating the complex product `ξ₁ ξ₂` with the real polynomial form
`(p² - q² + c₀ γ)² + (2 p q + c₀ γ')²`. -/
theorem ξ₁_mul_ξ₂_eq (c₀ : ℝ) (p q γ γ' : ℝ → ℝ) (t : ℝ) :
    ξ₁ c₀ p q γ γ' t * ξ₂ c₀ p q γ γ' t = (kovalevskayaIntegral c₀ p q γ γ' t : ℂ) := by
  unfold ξ₁ ξ₂ x₁ x₂ y₁ y₂ kovalevskayaIntegral
  push_cast
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hI4 : I ^ 4 = 1 := by linear_combination (I ^ 2 - 1) * hI2
  linear_combination
    (q t : ℂ) ^ 4 * hI4 +
    (-2 * (p t : ℂ) ^ 2 * (q t : ℂ) ^ 2 + 2 * (c₀ : ℂ) * (q t : ℂ) ^ 2 * (γ t : ℂ) -
      4 * (c₀ : ℂ) * (p t : ℂ) * (q t : ℂ) * (γ' t : ℂ) - (c₀ : ℂ) ^ 2 * (γ' t : ℂ) ^ 2) * hI2

/-- Kovalevskaya's fourth integral is nonnegative everywhere (justifying the constant `k²` in
§2, Eq. (3), with `k` real). -/
theorem kovalevskayaIntegral_nonneg (c₀ : ℝ) (p q γ γ' : ℝ → ℝ) (t : ℝ) :
    0 ≤ kovalevskayaIntegral c₀ p q γ γ' t := by
  unfold kovalevskayaIntegral
  positivity

/-- §2, Eq. (3) (real polynomial form): along any solution of Kovalevskaya's equations,
`d/dt [(p² - q² + c₀ γ)² + (2 p q + c₀ γ')²] = 0`. -/
theorem kovalevskayaIntegral_hasDerivAt {c₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : KovalevskayaAt c₀ p q r γ γ' γ'' t) :
    HasDerivAt (kovalevskayaIntegral c₀ p q γ γ') 0 t := by
  have h1 := ((h.dp.pow 2).sub (h.dq.pow 2)).add (h.dγ.const_mul c₀)
  have h2 := (((h.dp.const_mul 2).mul h.dq)).add (h.dγ'.const_mul c₀)
  have hsum := (h1.pow 2).add (h2.pow 2)
  unfold kovalevskayaIntegral
  convert hsum using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- Conservation of Kovalevskaya's fourth integral in explicit real polynomial form. -/
theorem kovalevskayaIntegral_conserved {c₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ}
    (h : ∀ t, KovalevskayaAt c₀ p q r γ γ' γ'' t) (t : ℝ) :
    kovalevskayaIntegral c₀ p q γ γ' t = kovalevskayaIntegral c₀ p q γ γ' 0 := by
  have hd : ∀ s, HasDerivAt (kovalevskayaIntegral c₀ p q γ γ') 0 s :=
    fun s ↦ kovalevskayaIntegral_hasDerivAt (h s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Direct conservation of Kovalevskaya's fourth integral for any general Euler–Poisson solution
satisfying `A = B = 2C`, `y₀ = z₀ = 0`, `C ≠ 0` (without rescaling `C = 1`). -/
theorem kovalevskayaIntegral_conserved_of_eulerPoisson {C Mg x₀ : ℝ} {p q r γ γ' γ'' : ℝ → ℝ}
    (hC : C ≠ 0) (h : ∀ t, EulerPoissonAt (2 * C) (2 * C) C Mg x₀ 0 0 p q r γ γ' γ'' t) (t : ℝ) :
    kovalevskayaIntegral (Mg * x₀ / C) p q γ γ' t =
      kovalevskayaIntegral (Mg * x₀ / C) p q γ γ' 0 :=
  kovalevskayaIntegral_conserved (fun s ↦ (h s).toKovalevskayaAt hC) t

/-! ### §2, Eqs. (4)–(6) and (14): Algebraic reduction toward separation of variables -/

/-- The quartic polynomial `R(x) = -x⁴ + 6 l₁ x² + 4 l c₀ x + c₀² - k²` (§2, p. 186). -/
def Rpoly (c₀ l l₁ k x : ℂ) : ℂ :=
  -x ^ 4 + 6 * l₁ * x ^ 2 + 4 * l * c₀ * x + c₀ ^ 2 - k ^ 2

/-- Kovalevskaya's symmetric bivariate polynomial `R(x₁, x₂)` (§2, p. 186, printed `R(x₁x₂)`):
`-x₁² x₂² + 6 l₁ x₁ x₂ + 2 l c₀ (x₁ + x₂) + c₀² - k²`. -/
def R2poly (c₀ l l₁ k x₁ x₂ : ℂ) : ℂ :=
  -x₁ ^ 2 * x₂ ^ 2 + 6 * l₁ * x₁ * x₂ + 2 * l * c₀ * (x₁ + x₂) + c₀ ^ 2 - k ^ 2

/-- Kovalevskaya's bivariate polynomial `R₁(x₁, x₂)` (§2, p. 186, printed `R₁(x₁x₂)`):
`-6 l₁ x₁² x₂² - (c₀² - k²)(x₁ + x₂)² - 4 l c₀ (x₁ + x₂) x₁ x₂ + 6 l₁ (c₀² - k²) - 4 l² c₀²`. -/
def R1poly (c₀ l l₁ k x₁ x₂ : ℂ) : ℂ :=
  -6 * l₁ * x₁ ^ 2 * x₂ ^ 2 - (c₀ ^ 2 - k ^ 2) * (x₁ + x₂) ^ 2 -
    4 * l * c₀ * (x₁ + x₂) * x₁ * x₂ + 6 * l₁ * (c₀ ^ 2 - k ^ 2) - 4 * l ^ 2 * c₀ ^ 2

/-- §2, Eq. (4), first line (p. 185): from the energy integral `2(p² + q²) + r² = 2 c₀ γ + 6 l₁`,
we have `r² = 6 l₁ - (x₁ + x₂)² + ξ₁ + ξ₂`. -/
theorem eq4_r_sq {c₀ l₁ p q r γ : ℝ} (γ' : ℝ)
    (hE : 2 * (p ^ 2 + q ^ 2) + r ^ 2 = 2 * c₀ * γ + 6 * l₁) :
    let x₁ : ℂ := (p : ℂ) + (q : ℂ) * I
    let x₂ : ℂ := (p : ℂ) - (q : ℂ) * I
    let ξ₁ : ℂ := x₁ ^ 2 + (c₀ : ℂ) * ((γ : ℂ) + (γ' : ℂ) * I)
    let ξ₂ : ℂ := x₂ ^ 2 + (c₀ : ℂ) * ((γ : ℂ) - (γ' : ℂ) * I)
    (r : ℂ) ^ 2 = 6 * (l₁ : ℂ) - (x₁ + x₂) ^ 2 + ξ₁ + ξ₂ := by
  have hEc : 2 * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) + (r : ℂ) ^ 2 =
      2 * (c₀ : ℂ) * (γ : ℂ) + 6 * (l₁ : ℂ) := by exact_mod_cast hE
  dsimp only
  linear_combination hEc - 2 * (q : ℂ) ^ 2 * Complex.I_sq

/-- §2, Eq. (4), second line (p. 185): from the area integral `2(p γ + q γ') + r γ'' = 2 l`,
we have `c₀ r γ'' = 2 l c₀ + x₁ x₂ (x₁ + x₂) - x₂ ξ₁ - x₁ ξ₂`. -/
theorem eq4_c₀_r_γ'' (c₀ : ℝ) {l p q r γ γ' γ'' : ℝ}
    (hA : 2 * (p * γ + q * γ') + r * γ'' = 2 * l) :
    let x₁ : ℂ := (p : ℂ) + (q : ℂ) * I
    let x₂ : ℂ := (p : ℂ) - (q : ℂ) * I
    let ξ₁ : ℂ := x₁ ^ 2 + (c₀ : ℂ) * ((γ : ℂ) + (γ' : ℂ) * I)
    let ξ₂ : ℂ := x₂ ^ 2 + (c₀ : ℂ) * ((γ : ℂ) - (γ' : ℂ) * I)
    (c₀ : ℂ) * (r : ℂ) * (γ'' : ℂ) =
      2 * (l : ℂ) * (c₀ : ℂ) + x₁ * x₂ * (x₁ + x₂) - x₂ * ξ₁ - x₁ * ξ₂ := by
  have hAc : 2 * ((p : ℂ) * (γ : ℂ) + (q : ℂ) * (γ' : ℂ)) + (r : ℂ) * (γ'' : ℂ) =
      2 * (l : ℂ) := by exact_mod_cast hA
  dsimp only
  linear_combination (c₀ : ℂ) * hAc - 2 * (c₀ : ℂ) * (q : ℂ) * (γ' : ℂ) * Complex.I_sq

/-- §2, Eq. (4), third line (p. 185): from `γ² + γ'² + γ''² = 1` and `ξ₁ ξ₂ = k²`,
we have `c₀² γ''² = c₀² - k² - x₁² x₂² + x₂² ξ₁ + x₁² ξ₂`. -/
theorem eq4_c₀_sq_γ''_sq {c₀ k p q γ γ' γ'' : ℝ}
    (hG : γ ^ 2 + γ' ^ 2 + γ'' ^ 2 = 1)
    (hξ : (((p : ℂ) + (q : ℂ) * I) ^ 2 + (c₀ : ℂ) * ((γ : ℂ) + (γ' : ℂ) * I)) *
      (((p : ℂ) - (q : ℂ) * I) ^ 2 + (c₀ : ℂ) * ((γ : ℂ) - (γ' : ℂ) * I)) = (k : ℂ) ^ 2) :
    let x₁ : ℂ := (p : ℂ) + (q : ℂ) * I
    let x₂ : ℂ := (p : ℂ) - (q : ℂ) * I
    let ξ₁ : ℂ := x₁ ^ 2 + (c₀ : ℂ) * ((γ : ℂ) + (γ' : ℂ) * I)
    let ξ₂ : ℂ := x₂ ^ 2 + (c₀ : ℂ) * ((γ : ℂ) - (γ' : ℂ) * I)
    (c₀ : ℂ) ^ 2 * (γ'' : ℂ) ^ 2 =
      (c₀ : ℂ) ^ 2 - (k : ℂ) ^ 2 - x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 2 * ξ₁ + x₁ ^ 2 * ξ₂ := by
  have hGc : (γ : ℂ) ^ 2 + (γ' : ℂ) ^ 2 + (γ'' : ℂ) ^ 2 = 1 := by exact_mod_cast hG
  dsimp only
  linear_combination (c₀ : ℂ) ^ 2 * hGc - hξ - (c₀ : ℂ) ^ 2 * (γ' : ℂ) ^ 2 * Complex.I_sq

/-- §2, Eq. (5') (p. 186): eliminating `r` and `γ''` via `r² (c₀² γ''²) - (c₀ r γ'')² = 0` and
`ξ₁ ξ₂ = k²` yields `R(x₂) ξ₁ + R(x₁) ξ₂ + R₁(x₁, x₂) + k² (x₁ - x₂)² = 0`. -/
theorem eq5'_relation {c₀ l l₁ k x₁ x₂ ξ₁ ξ₂ r γ'' : ℂ}
    (hξ : ξ₁ * ξ₂ = k ^ 2)
    (hr : r ^ 2 = 6 * l₁ - (x₁ + x₂) ^ 2 + ξ₁ + ξ₂)
    (hrγ : c₀ * r * γ'' = 2 * l * c₀ + x₁ * x₂ * (x₁ + x₂) - x₂ * ξ₁ - x₁ * ξ₂)
    (hγ : c₀ ^ 2 * γ'' ^ 2 = c₀ ^ 2 - k ^ 2 - x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 2 * ξ₁ + x₁ ^ 2 * ξ₂) :
    Rpoly c₀ l l₁ k x₂ * ξ₁ + Rpoly c₀ l l₁ k x₁ * ξ₂ +
      R1poly c₀ l l₁ k x₁ x₂ + k ^ 2 * (x₁ - x₂) ^ 2 = 0 := by
  unfold Rpoly R1poly
  have h0 : r ^ 2 * (c₀ ^ 2 * γ'' ^ 2) - (c₀ * r * γ'') ^ 2 = 0 := by ring
  rw [hr, hrγ, hγ] at h0
  linear_combination h0 - (x₁ - x₂) ^ 2 * hξ

/-- §2, Eq. (6) (p. 186): the fundamental biquadratic identity
`R(x₁) R(x₂) - R(x₁, x₂)² = (x₁ - x₂)² R₁(x₁, x₂)`. -/
theorem eq6_identity (c₀ l l₁ k x₁ x₂ : ℂ) :
    Rpoly c₀ l l₁ k x₁ * Rpoly c₀ l l₁ k x₂ - R2poly c₀ l l₁ k x₁ x₂ ^ 2 =
      (x₁ - x₂) ^ 2 * R1poly c₀ l l₁ k x₁ x₂ := by
  unfold Rpoly R2poly R1poly
  ring

/-- §2, Eq. (14) (p. 189): along a Kovalevskaya solution satisfying the integrals (4'),
`-4 (dx₁/dt)² = R(x₁) + (x₁ - x₂)² ξ₁`. -/
theorem eq14_dx₁_sq {c₀ l l₁ k : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : KovalevskayaAt c₀ p q r γ γ' γ'' t)
    (hE : 2 * (p t ^ 2 + q t ^ 2) + r t ^ 2 = 2 * c₀ * γ t + 6 * l₁)
    (hA : 2 * (p t * γ t + q t * γ' t) + r t * γ'' t = 2 * l)
    (hG : γ t ^ 2 + γ' t ^ 2 + γ'' t ^ 2 = 1)
    (hξ : ξ₁ c₀ p q γ γ' t * ξ₂ c₀ p q γ γ' t = (k : ℂ) ^ 2) :
    ∃ dx₁ : ℂ, HasDerivAt (x₁ p q) dx₁ t ∧
      -4 * dx₁ ^ 2 = Rpoly c₀ l l₁ k (x₁ p q t) +
        (x₁ p q t - x₂ p q t) ^ 2 * ξ₁ c₀ p q γ γ' t := by
  refine ⟨(-(r t : ℂ) * I * x₁ p q t - (c₀ : ℂ) * I * (γ'' t : ℂ)) / 2, ?_, ?_⟩
  · have h2 := (hasDerivAt_two_mul_x₁ h).div_const (2 : ℂ)
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using h2
  · have h1 := eq4_r_sq (γ' t) hE
    have h2 := eq4_c₀_r_γ'' c₀ hA
    have h3 := eq4_c₀_sq_γ''_sq hG hξ
    change (r t : ℂ) ^ 2 = 6 * (l₁ : ℂ) - (x₁ p q t + x₂ p q t) ^ 2 +
      ξ₁ c₀ p q γ γ' t + ξ₂ c₀ p q γ γ' t at h1
    change (c₀ : ℂ) * (r t : ℂ) * (γ'' t : ℂ) = 2 * (l : ℂ) * (c₀ : ℂ) +
      x₁ p q t * x₂ p q t * (x₁ p q t + x₂ p q t) -
      x₂ p q t * ξ₁ c₀ p q γ γ' t - x₁ p q t * ξ₂ c₀ p q γ γ' t at h2
    change (c₀ : ℂ) ^ 2 * (γ'' t : ℂ) ^ 2 = (c₀ : ℂ) ^ 2 - (k : ℂ) ^ 2 -
      x₁ p q t ^ 2 * x₂ p q t ^ 2 +
      x₂ p q t ^ 2 * ξ₁ c₀ p q γ γ' t + x₁ p q t ^ 2 * ξ₂ c₀ p q γ γ' t at h3
    unfold Rpoly
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    linear_combination
      -((r t : ℂ) * x₁ p q t + (c₀ : ℂ) * (γ'' t : ℂ)) ^ 2 * hI2 +
      x₁ p q t ^ 2 * h1 + 2 * x₁ p q t * h2 + h3

/-- §2, Eq. (14) companion (p. 189): `-4 (dx₂/dt)² = R(x₂) + (x₁ - x₂)² ξ₂`. -/
theorem eq14_dx₂_sq {c₀ l l₁ k : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : KovalevskayaAt c₀ p q r γ γ' γ'' t)
    (hE : 2 * (p t ^ 2 + q t ^ 2) + r t ^ 2 = 2 * c₀ * γ t + 6 * l₁)
    (hA : 2 * (p t * γ t + q t * γ' t) + r t * γ'' t = 2 * l)
    (hG : γ t ^ 2 + γ' t ^ 2 + γ'' t ^ 2 = 1)
    (hξ : ξ₁ c₀ p q γ γ' t * ξ₂ c₀ p q γ γ' t = (k : ℂ) ^ 2) :
    ∃ dx₂ : ℂ, HasDerivAt (x₂ p q) dx₂ t ∧
      -4 * dx₂ ^ 2 = Rpoly c₀ l l₁ k (x₂ p q t) +
        (x₁ p q t - x₂ p q t) ^ 2 * ξ₂ c₀ p q γ γ' t := by
  refine ⟨(((r t : ℂ) * I * x₂ p q t + (c₀ : ℂ) * I * (γ'' t : ℂ)) / 2), ?_, ?_⟩
  · have h2 := (hasDerivAt_two_mul_x₂ h).div_const (2 : ℂ)
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using h2
  · have h1 := eq4_r_sq (γ' t) hE
    have h2 := eq4_c₀_r_γ'' c₀ hA
    have h3 := eq4_c₀_sq_γ''_sq hG hξ
    change (r t : ℂ) ^ 2 = 6 * (l₁ : ℂ) - (x₁ p q t + x₂ p q t) ^ 2 +
      ξ₁ c₀ p q γ γ' t + ξ₂ c₀ p q γ γ' t at h1
    change (c₀ : ℂ) * (r t : ℂ) * (γ'' t : ℂ) = 2 * (l : ℂ) * (c₀ : ℂ) +
      x₁ p q t * x₂ p q t * (x₁ p q t + x₂ p q t) -
      x₂ p q t * ξ₁ c₀ p q γ γ' t - x₁ p q t * ξ₂ c₀ p q γ γ' t at h2
    change (c₀ : ℂ) ^ 2 * (γ'' t : ℂ) ^ 2 = (c₀ : ℂ) ^ 2 - (k : ℂ) ^ 2 -
      x₁ p q t ^ 2 * x₂ p q t ^ 2 +
      x₂ p q t ^ 2 * ξ₁ c₀ p q γ γ' t + x₁ p q t ^ 2 * ξ₂ c₀ p q γ γ' t at h3
    unfold Rpoly
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    linear_combination
      -((r t : ℂ) * x₂ p q t + (c₀ : ℂ) * (γ'' t : ℂ)) ^ 2 * hI2 +
      x₂ p q t ^ 2 * h1 + 2 * x₂ p q t * h2 + h3

/-- §2, Eq. (14) product identity (p. 189): `4 (dx₁/dt)(dx₂/dt) = R(x₁, x₂)`. -/
theorem eq14_dx₁_mul_dx₂ {c₀ l l₁ k : ℝ} {p q r γ γ' γ'' : ℝ → ℝ} {t : ℝ}
    (h : KovalevskayaAt c₀ p q r γ γ' γ'' t)
    (hE : 2 * (p t ^ 2 + q t ^ 2) + r t ^ 2 = 2 * c₀ * γ t + 6 * l₁)
    (hA : 2 * (p t * γ t + q t * γ' t) + r t * γ'' t = 2 * l)
    (hG : γ t ^ 2 + γ' t ^ 2 + γ'' t ^ 2 = 1)
    (hξ : ξ₁ c₀ p q γ γ' t * ξ₂ c₀ p q γ γ' t = (k : ℂ) ^ 2) :
    ∃ dx₁ dx₂ : ℂ, HasDerivAt (x₁ p q) dx₁ t ∧ HasDerivAt (x₂ p q) dx₂ t ∧
      4 * dx₁ * dx₂ = R2poly c₀ l l₁ k (x₁ p q t) (x₂ p q t) := by
  refine ⟨(-(r t : ℂ) * I * x₁ p q t - (c₀ : ℂ) * I * (γ'' t : ℂ)) / 2,
    ((r t : ℂ) * I * x₂ p q t + (c₀ : ℂ) * I * (γ'' t : ℂ)) / 2, ?_, ?_, ?_⟩
  · have h2 := (hasDerivAt_two_mul_x₁ h).div_const (2 : ℂ)
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using h2
  · have h2 := (hasDerivAt_two_mul_x₂ h).div_const (2 : ℂ)
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using h2
  · have h1 := eq4_r_sq (γ' t) hE
    have h2 := eq4_c₀_r_γ'' c₀ hA
    have h3 := eq4_c₀_sq_γ''_sq hG hξ
    change (r t : ℂ) ^ 2 = 6 * (l₁ : ℂ) - (x₁ p q t + x₂ p q t) ^ 2 +
      ξ₁ c₀ p q γ γ' t + ξ₂ c₀ p q γ γ' t at h1
    change (c₀ : ℂ) * (r t : ℂ) * (γ'' t : ℂ) = 2 * (l : ℂ) * (c₀ : ℂ) +
      x₁ p q t * x₂ p q t * (x₁ p q t + x₂ p q t) -
      x₂ p q t * ξ₁ c₀ p q γ γ' t - x₁ p q t * ξ₂ c₀ p q γ γ' t at h2
    change (c₀ : ℂ) ^ 2 * (γ'' t : ℂ) ^ 2 = (c₀ : ℂ) ^ 2 - (k : ℂ) ^ 2 -
      x₁ p q t ^ 2 * x₂ p q t ^ 2 +
      x₂ p q t ^ 2 * ξ₁ c₀ p q γ γ' t + x₁ p q t ^ 2 * ξ₂ c₀ p q γ γ' t at h3
    unfold R2poly
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    linear_combination
      -((r t : ℂ) * x₁ p q t + (c₀ : ℂ) * (γ'' t : ℂ)) *
        ((r t : ℂ) * x₂ p q t + (c₀ : ℂ) * (γ'' t : ℂ)) * hI2 +
      x₁ p q t * x₂ p q t * h1 + (x₁ p q t + x₂ p q t) * h2 + h3

/-! ### §2, Eqs. (7)–(15): Separation of variables into genus-2 hyperelliptic equations -/

/-- Derivative `R'(x) = -4 x³ + 12 l₁ x + 4 l c₀` of Kovalevskaya's quartic `R(x)` (§2, p. 189). -/
def RpolyDeriv (c₀ l l₁ x : ℂ) : ℂ :=
  -4 * x ^ 3 + 12 * l₁ * x + 4 * l * c₀

/-- `RpolyDeriv` is the complex derivative of `Rpoly`. -/
theorem hasDerivAt_Rpoly (c₀ l l₁ k x : ℂ) :
    HasDerivAt (Rpoly c₀ l l₁ k) (RpolyDeriv c₀ l l₁ x) x := by
  have h := (((((hasDerivAt_id x).pow 4).neg).add
    (((hasDerivAt_id x).pow 2).const_mul (6 * l₁))).add
    ((hasDerivAt_id x).const_mul (4 * l * c₀))).add (hasDerivAt_const x (c₀ ^ 2)) |>.sub
    (hasDerivAt_const x (k ^ 2))
  have hfun : Rpoly c₀ l l₁ k =
      ((((-id ^ 4 + fun y ↦ 6 * l₁ * (id ^ 2) y) + fun y ↦ 4 * l * c₀ * id y) +
        fun _ ↦ c₀ ^ 2) - fun _ ↦ k ^ 2) := rfl
  rw [hfun]
  convert h using 1
  unfold RpolyDeriv
  simp only [id_eq, Nat.cast_ofNat]
  norm_num
  ring

/-- The discriminant expression `W² = (R₁(x₁, x₂) + k² (x₁ - x₂)²)² - 4 k² R(x₁) R(x₂)`
(§2, Eq. (7), p. 187). -/
def Wsq (c₀ l l₁ k x₁ x₂ : ℂ) : ℂ :=
  (R1poly c₀ l l₁ k x₁ x₂ + k ^ 2 * (x₁ - x₂) ^ 2) ^ 2 -
    4 * k ^ 2 * Rpoly c₀ l l₁ k x₁ * Rpoly c₀ l l₁ k x₂

/-- §2, Eq. (7) (p. 187): factorization of `W²` via identity (6):
`W² = (R₁ - k²(x₁ - x₂)² - 2 k R(x₁, x₂))(R₁ - k²(x₁ - x₂)² + 2 k R(x₁, x₂))`. -/
theorem eq7_Wsq_factor (c₀ l l₁ k x₁ x₂ : ℂ) :
    Wsq c₀ l l₁ k x₁ x₂ =
      (R1poly c₀ l l₁ k x₁ x₂ - k ^ 2 * (x₁ - x₂) ^ 2 - 2 * k * R2poly c₀ l l₁ k x₁ x₂) *
      (R1poly c₀ l l₁ k x₁ x₂ - k ^ 2 * (x₁ - x₂) ^ 2 + 2 * k * R2poly c₀ l l₁ k x₁ x₂) := by
  unfold Wsq
  linear_combination -4 * k ^ 2 * eq6_identity c₀ l l₁ k x₁ x₂

/-- §2, Eq. (8) (p. 187): solving the quadratic system (5') for `ξ₁` and `ξ₂` in terms of
`W = R(x₁) ξ₂ - R(x₂) ξ₁`. -/
theorem eq8_xi_roots {c₀ l l₁ k x₁ x₂ ξ₁ ξ₂ : ℂ}
    (hξ : ξ₁ * ξ₂ = k ^ 2)
    (h5' : Rpoly c₀ l l₁ k x₂ * ξ₁ + Rpoly c₀ l l₁ k x₁ * ξ₂ +
      R1poly c₀ l l₁ k x₁ x₂ + k ^ 2 * (x₁ - x₂) ^ 2 = 0) :
    let W := Rpoly c₀ l l₁ k x₂ * ξ₁ - Rpoly c₀ l l₁ k x₁ * ξ₂
    W ^ 2 = Wsq c₀ l l₁ k x₁ x₂ ∧
    2 * Rpoly c₀ l l₁ k x₂ * ξ₁ = -(R1poly c₀ l l₁ k x₁ x₂ + k ^ 2 * (x₁ - x₂) ^ 2 - W) ∧
    2 * Rpoly c₀ l l₁ k x₁ * ξ₂ = -(R1poly c₀ l l₁ k x₁ x₂ + k ^ 2 * (x₁ - x₂) ^ 2 + W) := by
  dsimp only
  unfold Wsq
  refine ⟨?_, ?_, ?_⟩
  · linear_combination
      (Rpoly c₀ l l₁ k x₂ * ξ₁ + Rpoly c₀ l l₁ k x₁ * ξ₂ -
        R1poly c₀ l l₁ k x₁ x₂ - k ^ 2 * (x₁ - x₂) ^ 2) * h5' -
      4 * Rpoly c₀ l l₁ k x₁ * Rpoly c₀ l l₁ k x₂ * hξ
  · linear_combination h5'
  · linear_combination h5'

/-- Kovalevskaya's separation quadratic in `s` (§2, p. 188):
`(x₁ - x₂)² (s - l₁ / 2)² - R(x₁, x₂) (s - l₁ / 2) - R₁(x₁, x₂) / 4`. -/
noncomputable def sepQuad (c₀ l l₁ k x₁ x₂ s : ℂ) : ℂ :=
  (x₁ - x₂) ^ 2 * (s - l₁ / 2) ^ 2 - R2poly c₀ l l₁ k x₁ x₂ * (s - l₁ / 2) -
    R1poly c₀ l l₁ k x₁ x₂ / 4

/-- §2, Eq. (9) (p. 188): Kovalevskaya's separation variables `s₁, s₂` defined by
`s₁,₂ = (R(x₁, x₂) ∓ r₁ r₂) / (2 (x₁ - x₂)²) + l₁ / 2` (with `r₁² = R(x₁)`, `r₂² = R(x₂)`)
are the two roots of `sepQuad`, and satisfy Vieta's relations and `(x₁ - x₂)² (s₂ - s₁) = r₁ r₂`. -/
theorem eq9_sepQuad_roots {c₀ l l₁ k x₁ x₂ r₁ r₂ s₁ s₂ : ℂ}
    (hr₁ : r₁ ^ 2 = Rpoly c₀ l l₁ k x₁) (hr₂ : r₂ ^ 2 = Rpoly c₀ l l₁ k x₂)
    (hx : x₁ ≠ x₂)
    (hs₁ : s₁ = (R2poly c₀ l l₁ k x₁ x₂ - r₁ * r₂) / (2 * (x₁ - x₂) ^ 2) + l₁ / 2)
    (hs₂ : s₂ = (R2poly c₀ l l₁ k x₁ x₂ + r₁ * r₂) / (2 * (x₁ - x₂) ^ 2) + l₁ / 2) :
    sepQuad c₀ l l₁ k x₁ x₂ s₁ = 0 ∧
    sepQuad c₀ l l₁ k x₁ x₂ s₂ = 0 ∧
    (x₁ - x₂) ^ 2 * (s₁ + s₂ - l₁) = R2poly c₀ l l₁ k x₁ x₂ ∧
    4 * (x₁ - x₂) ^ 2 * (s₁ - l₁ / 2) * (s₂ - l₁ / 2) = -R1poly c₀ l l₁ k x₁ x₂ ∧
    (x₁ - x₂) ^ 2 * (s₂ - s₁) = r₁ * r₂ := by
  have hx0 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have h6 := eq6_identity c₀ l l₁ k x₁ x₂
  have hrr : (r₁ * r₂) ^ 2 = Rpoly c₀ l l₁ k x₁ * Rpoly c₀ l l₁ k x₂ := by
    linear_combination r₂ ^ 2 * hr₁ + Rpoly c₀ l l₁ k x₁ * hr₂
  have hu1 : s₁ - l₁ / 2 = (R2poly c₀ l l₁ k x₁ x₂ - r₁ * r₂) / (2 * (x₁ - x₂) ^ 2) := by
    linear_combination hs₁
  have hu2 : s₂ - l₁ / 2 = (R2poly c₀ l l₁ k x₁ x₂ + r₁ * r₂) / (2 * (x₁ - x₂) ^ 2) := by
    linear_combination hs₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold sepQuad
    rw [hu1]
    field_simp [hx0]
    linear_combination 4 * hrr + 4 * h6
  · unfold sepQuad
    rw [hu2]
    field_simp [hx0]
    linear_combination 4 * hrr + 4 * h6
  · rw [hs₁, hs₂]
    field_simp [hx0]
    ring
  · rw [hu1, hu2]
    field_simp [hx0]
    linear_combination -4 * hrr - 4 * h6
  · rw [hs₁, hs₂]
    field_simp [hx0]
    ring

/-- Vieta's formulas for any two distinct roots `s₁ ≠ s₂` of `sepQuad c₀ l l₁ k x₁ x₂ s = 0`. -/
theorem sepQuad_vieta {c₀ l l₁ k x₁ x₂ s₁ s₂ : ℂ}
    (h₁ : sepQuad c₀ l l₁ k x₁ x₂ s₁ = 0) (h₂ : sepQuad c₀ l l₁ k x₁ x₂ s₂ = 0)
    (hne : s₁ ≠ s₂) :
    (x₁ - x₂) ^ 2 * (s₁ + s₂ - l₁) = R2poly c₀ l l₁ k x₁ x₂ ∧
    4 * (x₁ - x₂) ^ 2 * (s₁ - l₁ / 2) * (s₂ - l₁ / 2) = -R1poly c₀ l l₁ k x₁ x₂ ∧
    ((x₁ - x₂) ^ 2 * (s₂ - s₁)) ^ 2 = Rpoly c₀ l l₁ k x₁ * Rpoly c₀ l l₁ k x₂ := by
  unfold sepQuad at h₁ h₂
  have hdiff : (s₁ - s₂) * ((x₁ - x₂) ^ 2 * (s₁ + s₂ - l₁) - R2poly c₀ l l₁ k x₁ x₂) = 0 := by
    linear_combination h₁ - h₂
  have hsum : (x₁ - x₂) ^ 2 * (s₁ + s₂ - l₁) = R2poly c₀ l l₁ k x₁ x₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne))
  have hprod : 4 * (x₁ - x₂) ^ 2 * (s₁ - l₁ / 2) * (s₂ - l₁ / 2) = -R1poly c₀ l l₁ k x₁ x₂ := by
    linear_combination -4 * h₁ + (4 * s₁ - 2 * l₁) * hsum
  have hdisc : ((x₁ - x₂) ^ 2 * (s₂ - s₁)) ^ 2 =
      Rpoly c₀ l l₁ k x₁ * Rpoly c₀ l l₁ k x₂ := by
    have h6 := eq6_identity c₀ l l₁ k x₁ x₂
    linear_combination
      -h6 + ((x₁ - x₂) ^ 2 * (s₁ + s₂ - l₁) + R2poly c₀ l l₁ k x₁ x₂) * hsum -
      (x₁ - x₂) ^ 2 * hprod
  exact ⟨hsum, hprod, hdisc⟩

/-- §2, Eq. (10) (p. 188): factorization of `W²` in terms of `s₁, s₂` and `k₁ = (l₁ + k)/2`,
`k₂ = (l₁ - k)/2`:
`W² = 16 (x₁ - x₂)⁴ (s₁ - k₁)(s₂ - k₁)(s₁ - k₂)(s₂ - k₂)`. -/
theorem eq10_Wsq_eq {c₀ l l₁ k x₁ x₂ s₁ s₂ : ℂ}
    (hsum : (x₁ - x₂) ^ 2 * (s₁ + s₂ - l₁) = R2poly c₀ l l₁ k x₁ x₂)
    (hprod : 4 * (x₁ - x₂) ^ 2 * (s₁ - l₁ / 2) * (s₂ - l₁ / 2) = -R1poly c₀ l l₁ k x₁ x₂) :
    Wsq c₀ l l₁ k x₁ x₂ =
      16 * (x₁ - x₂) ^ 4 * (s₁ - (l₁ + k) / 2) * (s₂ - (l₁ + k) / 2) *
        (s₁ - (l₁ - k) / 2) * (s₂ - (l₁ - k) / 2) := by
  rw [eq7_Wsq_factor]
  have hf1 : R1poly c₀ l l₁ k x₁ x₂ - k ^ 2 * (x₁ - x₂) ^ 2 - 2 * k * R2poly c₀ l l₁ k x₁ x₂ =
      -4 * (x₁ - x₂) ^ 2 * (s₁ - (l₁ - k) / 2) * (s₂ - (l₁ - k) / 2) := by
    linear_combination hprod + 2 * k * hsum
  have hf2 : R1poly c₀ l l₁ k x₁ x₂ - k ^ 2 * (x₁ - x₂) ^ 2 + 2 * k * R2poly c₀ l l₁ k x₁ x₂ =
      -4 * (x₁ - x₂) ^ 2 * (s₁ - (l₁ + k) / 2) * (s₂ - (l₁ + k) / 2) := by
    linear_combination hprod - 2 * k * hsum
  rw [hf1, hf2]
  ring

/-- Weierstrass invariant `g₂ = k² - c₀² + 3 l₁²` of the quartic `R(x)` (§2, Eq. (12), p. 188). -/
def weierstrassG2 (c₀ l₁ k : ℂ) : ℂ :=
  k ^ 2 - c₀ ^ 2 + 3 * l₁ ^ 2

/-- Weierstrass invariant `g₃ = l₁ (k² - c₀² - l₁²) + l² c₀²` of the quartic `R(x)`
(§2, Eq. (12), p. 188). -/
def weierstrassG3 (c₀ l l₁ k : ℂ) : ℂ :=
  l₁ * (k ^ 2 - c₀ ^ 2 - l₁ ^ 2) + l ^ 2 * c₀ ^ 2

/-- Kovalevskaya's cubic resolvent polynomial `S(s) = 4 s³ - g₂ s - g₃` (§2, Eq. (12), p. 188). -/
def phi3 (c₀ l l₁ k s : ℂ) : ℂ :=
  4 * s ^ 3 - weierstrassG2 c₀ l₁ k * s - weierstrassG3 c₀ l l₁ k

/-- Kovalevskaya's genus-2 hyperelliptic quintic polynomial
`Φ₅(s) = -S(s)(s - k₁)(s - k₂)` with `k₁ = (l₁ + k)/2`, `k₂ = (l₁ - k)/2`
(denoted `R₁(s)` on p. 190 of §2). -/
noncomputable def phi5 (c₀ l l₁ k s : ℂ) : ℂ :=
  -phi3 c₀ l l₁ k s * (s - (l₁ + k) / 2) * (s - (l₁ - k) / 2)

/-- Numerator `R(x₁) - (x₁ - x₂) R'(x₁) / 4` in Euler's addition formula (§2, p. 189). -/
noncomputable def eulerCoeffA (c₀ l l₁ k x₁ x₂ : ℂ) : ℂ :=
  Rpoly c₀ l l₁ k x₁ - (x₁ - x₂) * RpolyDeriv c₀ l l₁ x₁ / 4

/-- Numerator `R(x₂) + (x₁ - x₂) R'(x₂) / 4` in Euler's addition formula (§2, p. 189). -/
noncomputable def eulerCoeffB (c₀ l l₁ k x₁ x₂ : ℂ) : ℂ :=
  Rpoly c₀ l l₁ k x₂ + (x₁ - x₂) * RpolyDeriv c₀ l l₁ x₂ / 4

/-- §2, p. 189 (Euler–Weierstrass cubic identity for `s₁`): if `r₁² = R(x₁)`, `r₂² = R(x₂)`, and
`2 (x₁ - x₂)² (s₁ - l₁ / 2) = R(x₁, x₂) - r₁ r₂`, then
`(A_R r₂ - B_R r₁)² = (x₁ - x₂)⁶ S(s₁)`. -/
theorem eq12_phi3_s₁ {c₀ l l₁ k x₁ x₂ r₁ r₂ s₁ : ℂ}
    (hr₁ : r₁ ^ 2 = Rpoly c₀ l l₁ k x₁) (hr₂ : r₂ ^ 2 = Rpoly c₀ l l₁ k x₂)
    (hs₁ : 2 * (x₁ - x₂) ^ 2 * (s₁ - l₁ / 2) = R2poly c₀ l l₁ k x₁ x₂ - r₁ * r₂) :
    (eulerCoeffA c₀ l l₁ k x₁ x₂ * r₂ - eulerCoeffB c₀ l l₁ k x₁ x₂ * r₁) ^ 2 =
      (x₁ - x₂) ^ 6 * phi3 c₀ l l₁ k s₁ := by
  set d := x₁ - x₂
  set A := eulerCoeffA c₀ l l₁ k x₁ x₂
  set B := eulerCoeffB c₀ l l₁ k x₁ x₂
  set Q₁ := Rpoly c₀ l l₁ k x₁
  set Q₂ := Rpoly c₀ l l₁ k x₂
  set P := R2poly c₀ l l₁ k x₁ x₂ + l₁ * d ^ 2
  set g₂ := weierstrassG2 c₀ l₁ k
  set g₃ := weierstrassG3 c₀ l l₁ k
  have h2s : 2 * d ^ 2 * s₁ = P - r₁ * r₂ := by linear_combination hs₁
  have hconst : 2 * (A ^ 2 * Q₂ + B ^ 2 * Q₁) =
      P ^ 3 + 3 * P * Q₁ * Q₂ - g₂ * d ^ 4 * P - 2 * g₃ * d ^ 6 := by
    dsimp only [d, A, B, Q₁, Q₂, P, g₂, g₃]
    unfold eulerCoeffA eulerCoeffB Rpoly RpolyDeriv R2poly weierstrassG2 weierstrassG3
    ring
  have hlin : -4 * A * B = -3 * P ^ 2 - Q₁ * Q₂ + g₂ * d ^ 4 := by
    dsimp only [d, A, B, Q₁, Q₂, P, g₂]
    unfold eulerCoeffA eulerCoeffB Rpoly RpolyDeriv R2poly weierstrassG2
    ring
  have hphi : 2 * (d ^ 6 * phi3 c₀ l l₁ k s₁) =
      (2 * d ^ 2 * s₁) ^ 3 - g₂ * d ^ 4 * (2 * d ^ 2 * s₁) - 2 * g₃ * d ^ 6 := by
    unfold phi3; dsimp only [g₂, g₃]; ring
  have h2 : 2 * (A * r₂ - B * r₁) ^ 2 = 2 * (d ^ 6 * phi3 c₀ l l₁ k s₁) := by
    rw [hphi, h2s]
    linear_combination
      hconst + (r₁ * r₂) * hlin +
      (2 * B ^ 2 - 3 * P * r₂ ^ 2 + r₁ * r₂ ^ 3) * hr₁ +
      (2 * A ^ 2 - 3 * P * Q₁ + r₁ * r₂ * Q₁) * hr₂
  linear_combination h2 / 2

/-- §2, p. 189 (Euler–Weierstrass cubic identity for `s₂`): companion of `eq12_phi3_s₁` with
`2 (x₁ - x₂)² (s₂ - l₁ / 2) = R(x₁, x₂) + r₁ r₂`, giving
`(A_R r₂ + B_R r₁)² = (x₁ - x₂)⁶ S(s₂)`. -/
theorem eq12_phi3_s₂ {c₀ l l₁ k x₁ x₂ r₁ r₂ s₂ : ℂ}
    (hr₁ : r₁ ^ 2 = Rpoly c₀ l l₁ k x₁) (hr₂ : r₂ ^ 2 = Rpoly c₀ l l₁ k x₂)
    (hs₂ : 2 * (x₁ - x₂) ^ 2 * (s₂ - l₁ / 2) = R2poly c₀ l l₁ k x₁ x₂ + r₁ * r₂) :
    (eulerCoeffA c₀ l l₁ k x₁ x₂ * r₂ + eulerCoeffB c₀ l l₁ k x₁ x₂ * r₁) ^ 2 =
      (x₁ - x₂) ^ 6 * phi3 c₀ l l₁ k s₂ := by
  have hr₁' : (-r₁) ^ 2 = Rpoly c₀ l l₁ k x₁ := by linear_combination hr₁
  have hs₂' : 2 * (x₁ - x₂) ^ 2 * (s₂ - l₁ / 2) = R2poly c₀ l l₁ k x₁ x₂ - (-r₁) * r₂ := by
    linear_combination hs₂
  have h := eq12_phi3_s₁ hr₁' hr₂ hs₂'
  linear_combination h

/-- Helper: total derivative of `sepQuad c₀ l l₁ k (x₁ u) (x₂ u) (s u)` at `t`. -/
private theorem hasDerivAt_sepQuad {c₀ l l₁ k : ℂ} {x₁ x₂ s : ℝ → ℂ} {dx₁ dx₂ ds : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) (hs : HasDerivAt s ds t) :
    HasDerivAt (fun u ↦ sepQuad c₀ l l₁ k (x₁ u) (x₂ u) (s u))
      ((2 * (x₁ t - x₂ t) ^ 2 * (s t - l₁ / 2) - R2poly c₀ l l₁ k (x₁ t) (x₂ t)) * ds +
        (2 * (x₁ t - x₂ t) * (s t - l₁ / 2) ^ 2 -
          (-2 * x₁ t * x₂ t ^ 2 + 6 * l₁ * x₂ t + 2 * l * c₀) * (s t - l₁ / 2) -
          (-12 * l₁ * x₁ t * x₂ t ^ 2 - 2 * (c₀ ^ 2 - k ^ 2) * (x₁ t + x₂ t) -
            4 * l * c₀ * (2 * x₁ t * x₂ t + x₂ t ^ 2)) / 4) * dx₁ +
        (-2 * (x₁ t - x₂ t) * (s t - l₁ / 2) ^ 2 -
          (-2 * x₁ t ^ 2 * x₂ t + 6 * l₁ * x₁ t + 2 * l * c₀) * (s t - l₁ / 2) -
          (-12 * l₁ * x₁ t ^ 2 * x₂ t - 2 * (c₀ ^ 2 - k ^ 2) * (x₁ t + x₂ t) -
            4 * l * c₀ * (x₁ t ^ 2 + 2 * x₁ t * x₂ t)) / 4) * dx₂) t := by
  have hd_diff := (hx₁.sub hx₂).pow 2
  have hd_s := hs.sub (hasDerivAt_const t (l₁ / 2))
  have hd_t1 := hd_diff.mul (hd_s.pow 2)
  have hd_R2 : HasDerivAt (fun u ↦ R2poly c₀ l l₁ k (x₁ u) (x₂ u))
      ((-2 * x₁ t * x₂ t ^ 2 + 6 * l₁ * x₂ t + 2 * l * c₀) * dx₁ +
        (-2 * x₁ t ^ 2 * x₂ t + 6 * l₁ * x₁ t + 2 * l * c₀) * dx₂) t := by
    have h := ((((((hx₁.pow 2).mul (hx₂.pow 2)).neg).add
      (((hx₁.mul hx₂).const_mul (6 * l₁)))).add
      (((hx₁.add hx₂).const_mul (2 * l * c₀)))).add
      (hasDerivAt_const t (c₀ ^ 2))).sub (hasDerivAt_const t (k ^ 2))
    have hfun : (fun u ↦ R2poly c₀ l l₁ k (x₁ u) (x₂ u)) =
        ((((-(x₁ ^ 2 * x₂ ^ 2) + fun y ↦ 6 * l₁ * (x₁ * x₂) y) +
          fun y ↦ 2 * l * c₀ * (x₁ + x₂) y) + fun _ ↦ c₀ ^ 2) - fun _ ↦ k ^ 2) := by
      funext u
      unfold R2poly
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
      ring
    rw [hfun]
    convert h using 1
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hd_R1 : HasDerivAt (fun u ↦ R1poly c₀ l l₁ k (x₁ u) (x₂ u))
      ((-12 * l₁ * x₁ t * x₂ t ^ 2 - 2 * (c₀ ^ 2 - k ^ 2) * (x₁ t + x₂ t) -
          4 * l * c₀ * (2 * x₁ t * x₂ t + x₂ t ^ 2)) * dx₁ +
        (-12 * l₁ * x₁ t ^ 2 * x₂ t - 2 * (c₀ ^ 2 - k ^ 2) * (x₁ t + x₂ t) -
          4 * l * c₀ * (x₁ t ^ 2 + 2 * x₁ t * x₂ t)) * dx₂) t := by
    have h := (((((((hx₁.pow 2).mul (hx₂.pow 2)).const_mul (-6 * l₁)).sub
      (((hx₁.add hx₂).pow 2).const_mul (c₀ ^ 2 - k ^ 2))).sub
      ((((hx₁.add hx₂).mul hx₁).mul hx₂).const_mul (4 * l * c₀))).add
      (hasDerivAt_const t (6 * l₁ * (c₀ ^ 2 - k ^ 2)))).sub
      (hasDerivAt_const t (4 * l ^ 2 * c₀ ^ 2)))
    have hfun : (fun u ↦ R1poly c₀ l l₁ k (x₁ u) (x₂ u)) =
        ((((((fun y ↦ -6 * l₁ * (x₁ ^ 2 * x₂ ^ 2) y) -
            fun y ↦ (c₀ ^ 2 - k ^ 2) * ((x₁ + x₂) ^ 2) y) -
          fun y ↦ 4 * l * c₀ * ((x₁ + x₂) * x₁ * x₂) y) +
          fun _ ↦ 6 * l₁ * (c₀ ^ 2 - k ^ 2)) - fun _ ↦ 4 * l ^ 2 * c₀ ^ 2)) := by
      funext u
      unfold R1poly
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      ring
    rw [hfun]
    convert h using 1
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hd_all := (hd_t1.sub (hd_R2.mul hd_s)).sub (hd_R1.div_const 4)
  unfold sepQuad
  convert hd_all using 1
  simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- §2, Eq. (13), first line (p. 189, polynomial form): differentiating `sepQuad = 0` along
`(x₁(t), x₂(t), s₁(t))` yields Euler's differential relation
`(x₁ - x₂)³ r₁ r₂ (ds₁/dt) = (A_R r₂ - B_R r₁) (r₂ dx₁/dt + r₁ dx₂/dt)`. -/
theorem eq13_euler_diff_s₁ {c₀ l l₁ k : ℂ} {x₁ x₂ s₁ : ℝ → ℂ} {dx₁ dx₂ ds₁ r₁ r₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) (hs₁ : HasDerivAt s₁ ds₁ t)
    (hquad : ∀ u, sepQuad c₀ l l₁ k (x₁ u) (x₂ u) (s₁ u) = 0)
    (hr₁ : r₁ ^ 2 = Rpoly c₀ l l₁ k (x₁ t)) (hr₂ : r₂ ^ 2 = Rpoly c₀ l l₁ k (x₂ t))
    (hroot : 2 * (x₁ t - x₂ t) ^ 2 * (s₁ t - l₁ / 2) = R2poly c₀ l l₁ k (x₁ t) (x₂ t) - r₁ * r₂)
    (hne : x₁ t ≠ x₂ t) :
    (x₁ t - x₂ t) ^ 3 * (r₁ * r₂ * ds₁) =
      (eulerCoeffA c₀ l l₁ k (x₁ t) (x₂ t) * r₂ - eulerCoeffB c₀ l l₁ k (x₁ t) (x₂ t) * r₁) *
        (r₂ * dx₁ + r₁ * dx₂) := by
  have hzero : HasDerivAt (fun u ↦ sepQuad c₀ l l₁ k (x₁ u) (x₂ u) (s₁ u)) 0 t := by
    have hfun : (fun u ↦ sepQuad c₀ l l₁ k (x₁ u) (x₂ u) (s₁ u)) = fun _ ↦ (0 : ℂ) :=
      funext hquad
    rw [hfun]
    exact hasDerivAt_const t (0 : ℂ)
  have hd := (hasDerivAt_sepQuad hx₁ hx₂ hs₁).unique hzero
  set a := x₁ t
  set b := x₂ t
  set u := s₁ t - l₁ / 2
  set U := R2poly c₀ l l₁ k a b - r₁ * r₂
  have hU : 2 * (a - b) ^ 2 * u = U := hroot
  -- Clear denominators by multiplying `hd` by `4 * (a - b) ^ 4`
  have hclear : 4 * (a - b) ^ 4 * (2 * (a - b) ^ 2 * u - R2poly c₀ l l₁ k a b) * ds₁ +
      (2 * (a - b) * U ^ 2 -
        2 * (a - b) ^ 2 * (-2 * a * b ^ 2 + 6 * l₁ * b + 2 * l * c₀) * U -
        (a - b) ^ 4 * (-12 * l₁ * a * b ^ 2 - 2 * (c₀ ^ 2 - k ^ 2) * (a + b) -
          4 * l * c₀ * (2 * a * b + b ^ 2))) * dx₁ +
      (-2 * (a - b) * U ^ 2 -
        2 * (a - b) ^ 2 * (-2 * a ^ 2 * b + 6 * l₁ * a + 2 * l * c₀) * U -
        (a - b) ^ 4 * (-12 * l₁ * a ^ 2 * b - 2 * (c₀ ^ 2 - k ^ 2) * (a + b) -
          4 * l * c₀ * (a ^ 2 + 2 * a * b))) * dx₂ = 0 := by
    linear_combination
      4 * (a - b) ^ 4 * hd +
      (-(2 * (a - b) * (2 * (a - b) ^ 2 * u + U) -
          2 * (a - b) ^ 2 * (-2 * a * b ^ 2 + 6 * l₁ * b + 2 * l * c₀)) * dx₁ +
        (2 * (a - b) * (2 * (a - b) ^ 2 * u + U) +
          2 * (a - b) ^ 2 * (-2 * a ^ 2 * b + 6 * l₁ * a + 2 * l * c₀)) * dx₂) * hU
  have hcoeff1 : 2 * (a - b) * U ^ 2 -
      2 * (a - b) ^ 2 * (-2 * a * b ^ 2 + 6 * l₁ * b + 2 * l * c₀) * U -
      (a - b) ^ 4 * (-12 * l₁ * a * b ^ 2 - 2 * (c₀ ^ 2 - k ^ 2) * (a + b) -
        4 * l * c₀ * (2 * a * b + b ^ 2)) =
      4 * (a - b) * (eulerCoeffA c₀ l l₁ k a b * r₂ - eulerCoeffB c₀ l l₁ k a b * r₁) * r₂ := by
    dsimp only [U]
    unfold Rpoly at hr₁ hr₂
    unfold eulerCoeffA eulerCoeffB Rpoly RpolyDeriv R2poly
    ring_nf
    simp only [hr₁, hr₂]
    ring
  have hcoeff2 : -2 * (a - b) * U ^ 2 -
      2 * (a - b) ^ 2 * (-2 * a ^ 2 * b + 6 * l₁ * a + 2 * l * c₀) * U -
      (a - b) ^ 4 * (-12 * l₁ * a ^ 2 * b - 2 * (c₀ ^ 2 - k ^ 2) * (a + b) -
        4 * l * c₀ * (a ^ 2 + 2 * a * b)) =
      4 * (a - b) * (eulerCoeffA c₀ l l₁ k a b * r₂ - eulerCoeffB c₀ l l₁ k a b * r₁) * r₁ := by
    dsimp only [U]
    unfold Rpoly at hr₁ hr₂
    unfold eulerCoeffA eulerCoeffB Rpoly RpolyDeriv R2poly
    ring_nf
    simp only [hr₁, hr₂]
    ring
  have hds : 2 * (a - b) ^ 2 * u - R2poly c₀ l l₁ k a b = -(r₁ * r₂) := by
    linear_combination hroot
  have hfac : 4 * (a - b) * ((a - b) ^ 3 * (r₁ * r₂ * ds₁) -
      (eulerCoeffA c₀ l l₁ k a b * r₂ - eulerCoeffB c₀ l l₁ k a b * r₁) *
        (r₂ * dx₁ + r₁ * dx₂)) = 0 := by
    linear_combination -hclear + 4 * (a - b) ^ 4 * ds₁ * hds + dx₁ * hcoeff1 + dx₂ * hcoeff2
  have hne4 : (4 : ℂ) * (a - b) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne4)

/-- §2, Eq. (13), second line (p. 189, polynomial form): companion of `eq13_euler_diff_s₁` for `s₂`,
giving `(x₁ - x₂)³ r₁ r₂ (ds₂/dt) = (A_R r₂ + B_R r₁) (-r₂ dx₁/dt + r₁ dx₂/dt)`. -/
theorem eq13_euler_diff_s₂ {c₀ l l₁ k : ℂ} {x₁ x₂ s₂ : ℝ → ℂ} {dx₁ dx₂ ds₂ r₁ r₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) (hs₂ : HasDerivAt s₂ ds₂ t)
    (hquad : ∀ u, sepQuad c₀ l l₁ k (x₁ u) (x₂ u) (s₂ u) = 0)
    (hr₁ : r₁ ^ 2 = Rpoly c₀ l l₁ k (x₁ t)) (hr₂ : r₂ ^ 2 = Rpoly c₀ l l₁ k (x₂ t))
    (hroot : 2 * (x₁ t - x₂ t) ^ 2 * (s₂ t - l₁ / 2) = R2poly c₀ l l₁ k (x₁ t) (x₂ t) + r₁ * r₂)
    (hne : x₁ t ≠ x₂ t) :
    (x₁ t - x₂ t) ^ 3 * (r₁ * r₂ * ds₂) =
      (eulerCoeffA c₀ l l₁ k (x₁ t) (x₂ t) * r₂ + eulerCoeffB c₀ l l₁ k (x₁ t) (x₂ t) * r₁) *
        (-r₂ * dx₁ + r₁ * dx₂) := by
  have hr₁' : (-r₁) ^ 2 = Rpoly c₀ l l₁ k (x₁ t) := by linear_combination hr₁
  have hroot' : 2 * (x₁ t - x₂ t) ^ 2 * (s₂ t - l₁ / 2) =
      R2poly c₀ l l₁ k (x₁ t) (x₂ t) - (-r₁) * r₂ := by linear_combination hroot
  have h := eq13_euler_diff_s₁ hx₁ hx₂ hs₂ hquad hr₁' hr₂ hroot' hne
  linear_combination -h

/-- §2, Eq. (13) (p. 189, divided form):
`ds₁ / σ₁ = dx₁ / r₁ + dx₂ / r₂` and `ds₂ / σ₂ = -dx₁ / r₁ + dx₂ / r₂`, where
`σ₁ = (A_R r₂ - B_R r₁) / (x₁ - x₂)³` and `σ₂ = (A_R r₂ + B_R r₁) / (x₁ - x₂)³`
satisfy `σ₁² = S(s₁)` and `σ₂² = S(s₂)`. -/
theorem eq13_div_form {c₀ l l₁ k : ℂ} {x₁ x₂ s₁ s₂ : ℝ → ℂ} {dx₁ dx₂ ds₁ ds₂ r₁ r₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hs₁ : HasDerivAt s₁ ds₁ t) (hs₂ : HasDerivAt s₂ ds₂ t)
    (hq₁ : ∀ u, sepQuad c₀ l l₁ k (x₁ u) (x₂ u) (s₁ u) = 0)
    (hq₂ : ∀ u, sepQuad c₀ l l₁ k (x₁ u) (x₂ u) (s₂ u) = 0)
    (hr₁ : r₁ ^ 2 = Rpoly c₀ l l₁ k (x₁ t)) (hr₂ : r₂ ^ 2 = Rpoly c₀ l l₁ k (x₂ t))
    (hroot₁ : 2 * (x₁ t - x₂ t) ^ 2 * (s₁ t - l₁ / 2) = R2poly c₀ l l₁ k (x₁ t) (x₂ t) - r₁ * r₂)
    (hroot₂ : 2 * (x₁ t - x₂ t) ^ 2 * (s₂ t - l₁ / 2) = R2poly c₀ l l₁ k (x₁ t) (x₂ t) + r₁ * r₂)
    (hne : x₁ t ≠ x₂ t) (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    let σ₁ := (eulerCoeffA c₀ l l₁ k (x₁ t) (x₂ t) * r₂ -
      eulerCoeffB c₀ l l₁ k (x₁ t) (x₂ t) * r₁) / (x₁ t - x₂ t) ^ 3
    let σ₂ := (eulerCoeffA c₀ l l₁ k (x₁ t) (x₂ t) * r₂ +
      eulerCoeffB c₀ l l₁ k (x₁ t) (x₂ t) * r₁) / (x₁ t - x₂ t) ^ 3
    σ₁ ^ 2 = phi3 c₀ l l₁ k (s₁ t) ∧
    σ₂ ^ 2 = phi3 c₀ l l₁ k (s₂ t) ∧
    (σ₁ ≠ 0 → ds₁ / σ₁ = dx₁ / r₁ + dx₂ / r₂) ∧
    (σ₂ ≠ 0 → ds₂ / σ₂ = -dx₁ / r₁ + dx₂ / r₂) := by
  have hx0 : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hne
  have h12₁ := eq12_phi3_s₁ hr₁ hr₂ hroot₁
  have h12₂ := eq12_phi3_s₂ hr₁ hr₂ hroot₂
  have h13₁ := eq13_euler_diff_s₁ hx₁ hx₂ hs₁ hq₁ hr₁ hr₂ hroot₁ hne
  have h13₂ := eq13_euler_diff_s₂ hx₁ hx₂ hs₂ hq₂ hr₁ hr₂ hroot₂ hne
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hx0]
    exact h12₁
  · field_simp [hx0]
    exact h12₂
  · intro hσ₁
    have hnum₁ : eulerCoeffA c₀ l l₁ k (x₁ t) (x₂ t) * r₂ -
        eulerCoeffB c₀ l l₁ k (x₁ t) (x₂ t) * r₁ ≠ 0 := by
      intro h0
      apply hσ₁
      simp [h0]
    field_simp [hx0, hr₁0, hr₂0, hnum₁]
    linear_combination h13₁
  · intro hσ₂
    have hnum₂ : eulerCoeffA c₀ l l₁ k (x₁ t) (x₂ t) * r₂ +
        eulerCoeffB c₀ l l₁ k (x₁ t) (x₂ t) * r₁ ≠ 0 := by
      intro h0
      apply hσ₂
      simp [h0]
    field_simp [hx0, hr₁0, hr₂0, hnum₂]
    linear_combination h13₂

/-- Helper: every complex number has a square root in `ℂ` (elementary proof via `Real.sqrt`). -/
private lemma complex_exists_sq_eq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  set a := z.re
  set b := z.im
  set r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have ha_le : |a| ≤ r := by
    have : a ^ 2 ≤ r ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq this hr_nonneg
  have hpa : 0 ≤ (r + a) / 2 := by linarith [neg_abs_le a]
  have hma : 0 ≤ (r - a) / 2 := by linarith [le_abs_self a]
  set u := Real.sqrt ((r + a) / 2)
  set v := Real.sqrt ((r - a) / 2)
  have hu : u ^ 2 = (r + a) / 2 := Real.sq_sqrt hpa
  have hv : v ^ 2 = (r - a) / 2 := Real.sq_sqrt hma
  have huv_sq : (2 * u * v) ^ 2 = b ^ 2 := by
    have : (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
    rw [this, hu, hv]
    nlinarith [hr_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp huv_sq with hpos | hneg
  · refine ⟨(u : ℂ) + (v : ℂ) * I, ?_⟩
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im]
      nlinarith [hu, hv]
    · simp only [sq, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im]
      linarith [hpos]
  · refine ⟨(u : ℂ) - (v : ℂ) * I, ?_⟩
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im]
      nlinarith [hu, hv]
    · simp only [sq, Complex.mul_im, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im]
      linarith [hneg]

/-- §2, Eq. (15) (pp. 190–191): Kovalevskaya's separated genus-2 hyperelliptic differential
equations for the separation variables `s₁, s₂`:
`(s₁ - s₂)² (ds₁/dt)² = Φ₅(s₁)` and `(s₁ - s₂)² (ds₂/dt)² = Φ₅(s₂)`. -/
theorem eq15_separated_odes {c₀ l l₁ k : ℝ} {p q r γ γ' γ'' : ℝ → ℝ}
    {s₁ s₂ : ℝ → ℂ} {ds₁ ds₂ : ℂ} {t : ℝ}
    (h : KovalevskayaAt c₀ p q r γ γ' γ'' t)
    (hE : 2 * (p t ^ 2 + q t ^ 2) + r t ^ 2 = 2 * c₀ * γ t + 6 * l₁)
    (hA : 2 * (p t * γ t + q t * γ' t) + r t * γ'' t = 2 * l)
    (hG : γ t ^ 2 + γ' t ^ 2 + γ'' t ^ 2 = 1)
    (hξ : ξ₁ c₀ p q γ γ' t * ξ₂ c₀ p q γ γ' t = (k : ℂ) ^ 2)
    (hs₁ : HasDerivAt s₁ ds₁ t) (hs₂ : HasDerivAt s₂ ds₂ t)
    (hq₁ : ∀ u, sepQuad c₀ l l₁ k (x₁ p q u) (x₂ p q u) (s₁ u) = 0)
    (hq₂ : ∀ u, sepQuad c₀ l l₁ k (x₁ p q u) (x₂ p q u) (s₂ u) = 0)
    (hx : x₁ p q t ≠ x₂ p q t) (hs : s₁ t ≠ s₂ t) :
    (s₁ t - s₂ t) ^ 2 * ds₁ ^ 2 = phi5 c₀ l l₁ k (s₁ t) ∧
    (s₁ t - s₂ t) ^ 2 * ds₂ ^ 2 = phi5 c₀ l l₁ k (s₂ t) := by
  -- Extract derivatives dx₁, dx₂ satisfying Eq. (14)
  obtain ⟨dx₁, hdx₁, heq14_1⟩ := eq14_dx₁_sq h hE hA hG hξ
  obtain ⟨dx₂, hdx₂, heq14_2⟩ := eq14_dx₂_sq h hE hA hG hξ
  obtain ⟨dx₁', dx₂', hdx₁', hdx₂', heq14_12⟩ := eq14_dx₁_mul_dx₂ h hE hA hG hξ
  have hdx1_eq : dx₁' = dx₁ := hdx₁'.unique hdx₁
  have hdx2_eq : dx₂' = dx₂ := hdx₂'.unique hdx₂
  rw [hdx1_eq, hdx2_eq] at heq14_12
  -- Extract Eq. (5') from the four integrals via Eq. (4)
  have hr4 := eq4_r_sq (γ' t) hE
  have hrγ4 := eq4_c₀_r_γ'' c₀ hA
  have hγ4 := eq4_c₀_sq_γ''_sq hG hξ
  change (r t : ℂ) ^ 2 = 6 * (l₁ : ℂ) - (x₁ p q t + x₂ p q t) ^ 2 +
    ξ₁ c₀ p q γ γ' t + ξ₂ c₀ p q γ γ' t at hr4
  change (c₀ : ℂ) * (r t : ℂ) * (γ'' t : ℂ) = 2 * (l : ℂ) * (c₀ : ℂ) +
    x₁ p q t * x₂ p q t * (x₁ p q t + x₂ p q t) -
    x₂ p q t * ξ₁ c₀ p q γ γ' t - x₁ p q t * ξ₂ c₀ p q γ γ' t at hrγ4
  change (c₀ : ℂ) ^ 2 * (γ'' t : ℂ) ^ 2 = (c₀ : ℂ) ^ 2 - (k : ℂ) ^ 2 -
    x₁ p q t ^ 2 * x₂ p q t ^ 2 +
    x₂ p q t ^ 2 * ξ₁ c₀ p q γ γ' t + x₁ p q t ^ 2 * ξ₂ c₀ p q γ γ' t at hγ4
  have h5' := eq5'_relation hξ hr4 hrγ4 hγ4
  have h6 := eq6_identity c₀ l l₁ k (x₁ p q t) (x₂ p q t)
  -- Vieta's formulas for s₁, s₂ and choice of square roots r₁, r₂ with r₁ r₂ = (x₁ - x₂)² (s₂ - s₁)
  obtain ⟨hsum, _, hdisc⟩ := sepQuad_vieta (hq₁ t) (hq₂ t) hs
  obtain ⟨r₁₀, hr₁₀⟩ := complex_exists_sq_eq (Rpoly c₀ l l₁ k (x₁ p q t))
  obtain ⟨r₂, hr₂⟩ := complex_exists_sq_eq (Rpoly c₀ l l₁ k (x₂ p q t))
  have hrr_sq : (r₁₀ * r₂) ^ 2 = ((x₁ p q t - x₂ p q t) ^ 2 * (s₂ t - s₁ t)) ^ 2 := by
    rw [mul_pow, hr₁₀, hr₂, ← hdisc]
  obtain ⟨r₁, hr₁, hrr⟩ : ∃ r₁ : ℂ, r₁ ^ 2 = Rpoly c₀ l l₁ k (x₁ p q t) ∧
      r₁ * r₂ = (x₁ p q t - x₂ p q t) ^ 2 * (s₂ t - s₁ t) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrr_sq with hpos | hneg
    · exact ⟨r₁₀, hr₁₀, hpos⟩
    · exact ⟨-r₁₀, by linear_combination hr₁₀, by linear_combination -hneg⟩
  have hroot₁ : 2 * (x₁ p q t - x₂ p q t) ^ 2 * (s₁ t - (l₁ : ℂ) / 2) =
      R2poly c₀ l l₁ k (x₁ p q t) (x₂ p q t) - r₁ * r₂ := by
    linear_combination hsum + hrr
  have hroot₂ : 2 * (x₁ p q t - x₂ p q t) ^ 2 * (s₂ t - (l₁ : ℂ) / 2) =
      R2poly c₀ l l₁ k (x₁ p q t) (x₂ p q t) + r₁ * r₂ := by
    linear_combination hsum - hrr
  have h12₁ := eq12_phi3_s₁ hr₁ hr₂ hroot₁
  have h12₂ := eq12_phi3_s₂ hr₁ hr₂ hroot₂
  have h13₁ := eq13_euler_diff_s₁ hdx₁ hdx₂ hs₁ hq₁ hr₁ hr₂ hroot₁ hx
  have h13₂ := eq13_euler_diff_s₂ hdx₁ hdx₂ hs₂ hq₂ hr₁ hr₂ hroot₂ hx
  have hx10 : (-4 : ℂ) * (x₁ p q t - x₂ p q t) ^ 10 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 10 (sub_ne_zero.mpr hx))
  set a := x₁ p q t
  set b := x₂ p q t
  have hrr2 : r₁ ^ 2 * r₂ ^ 2 = Rpoly c₀ l l₁ k a * Rpoly c₀ l l₁ k b := by
    rw [hr₁, hr₂]
  -- Key algebraic identity from Eq. (14) + Eq. (5') + Eq. (6) (p. 190)
  have hquad_pos : -4 * (r₂ * dx₁ + r₁ * dx₂) ^ 2 =
      4 * (a - b) ^ 4 * (s₁ t - ((l₁ : ℂ) + (k : ℂ)) / 2) * (s₁ t - ((l₁ : ℂ) - (k : ℂ)) / 2) := by
    have hstep1 : -4 * (r₂ * dx₁ + r₁ * dx₂) ^ 2 =
        (R2poly c₀ l l₁ k a b - r₁ * r₂) ^ 2 - (k : ℂ) ^ 2 * (a - b) ^ 4 := by
      have h1 : -4 * (r₂ * dx₁ + r₁ * dx₂) ^ 2 =
          r₂ ^ 2 * (Rpoly c₀ l l₁ k a + (a - b) ^ 2 * ξ₁ c₀ p q γ γ' t) +
          r₁ ^ 2 * (Rpoly c₀ l l₁ k b + (a - b) ^ 2 * ξ₂ c₀ p q γ γ' t) -
          2 * r₁ * r₂ * R2poly c₀ l l₁ k a b := by
        linear_combination r₂ ^ 2 * heq14_1 + r₁ ^ 2 * heq14_2 - 2 * r₁ * r₂ * heq14_12
      rw [h1, hr₁, hr₂]
      linear_combination (a - b) ^ 2 * h5' + h6 - hrr2
    linear_combination hstep1 -
      (2 * (a - b) ^ 2 * (s₁ t - (l₁ : ℂ) / 2) + (R2poly c₀ l l₁ k a b - r₁ * r₂)) * hroot₁
  have hquad_neg : -4 * (-r₂ * dx₁ + r₁ * dx₂) ^ 2 =
      4 * (a - b) ^ 4 * (s₂ t - ((l₁ : ℂ) + (k : ℂ)) / 2) * (s₂ t - ((l₁ : ℂ) - (k : ℂ)) / 2) := by
    have hstep1 : -4 * (-r₂ * dx₁ + r₁ * dx₂) ^ 2 =
        (R2poly c₀ l l₁ k a b + r₁ * r₂) ^ 2 - (k : ℂ) ^ 2 * (a - b) ^ 4 := by
      have h1 : -4 * (-r₂ * dx₁ + r₁ * dx₂) ^ 2 =
          r₂ ^ 2 * (Rpoly c₀ l l₁ k a + (a - b) ^ 2 * ξ₁ c₀ p q γ γ' t) +
          r₁ ^ 2 * (Rpoly c₀ l l₁ k b + (a - b) ^ 2 * ξ₂ c₀ p q γ γ' t) +
          2 * r₁ * r₂ * R2poly c₀ l l₁ k a b := by
        linear_combination r₂ ^ 2 * heq14_1 + r₁ ^ 2 * heq14_2 + 2 * r₁ * r₂ * heq14_12
      rw [h1, hr₁, hr₂]
      linear_combination (a - b) ^ 2 * h5' + h6 - hrr2
    linear_combination hstep1 -
      (2 * (a - b) ^ 2 * (s₂ t - (l₁ : ℂ) / 2) + (R2poly c₀ l l₁ k a b + r₁ * r₂)) * hroot₂
  refine ⟨?_, ?_⟩
  · apply mul_left_cancel₀ hx10
    unfold phi5
    have hsq1 : -4 * ((a - b) ^ 3 * (r₁ * r₂ * ds₁)) ^ 2 =
        (eulerCoeffA c₀ l l₁ k a b * r₂ - eulerCoeffB c₀ l l₁ k a b * r₁) ^ 2 *
          (-4 * (r₂ * dx₁ + r₁ * dx₂) ^ 2) := by
      linear_combination -4 * ((a - b) ^ 3 * (r₁ * r₂ * ds₁) +
        (eulerCoeffA c₀ l l₁ k a b * r₂ - eulerCoeffB c₀ l l₁ k a b * r₁) *
          (r₂ * dx₁ + r₁ * dx₂)) * h13₁
    rw [h12₁, hquad_pos] at hsq1
    linear_combination hsq1 +
      4 * (a - b) ^ 6 * ds₁ ^ 2 * (r₁ * r₂ + (a - b) ^ 2 * (s₂ t - s₁ t)) * hrr
  · apply mul_left_cancel₀ hx10
    unfold phi5
    have hsq2 : -4 * ((a - b) ^ 3 * (r₁ * r₂ * ds₂)) ^ 2 =
        (eulerCoeffA c₀ l l₁ k a b * r₂ + eulerCoeffB c₀ l l₁ k a b * r₁) ^ 2 *
          (-4 * (-r₂ * dx₁ + r₁ * dx₂) ^ 2) := by
      linear_combination -4 * ((a - b) ^ 3 * (r₁ * r₂ * ds₂) +
        (eulerCoeffA c₀ l l₁ k a b * r₂ + eulerCoeffB c₀ l l₁ k a b * r₁) *
          (-r₂ * dx₁ + r₁ * dx₂)) * h13₂
    rw [h12₂, hquad_neg] at hsq2
    linear_combination hsq2 +
      4 * (a - b) ^ 6 * ds₂ ^ 2 * (r₁ * r₂ + (a - b) ^ 2 * (s₂ t - s₁ t)) * hrr

/-- §2, Eq. (15) (p. 191, Rosenhain / Abel–Jacobi form without branch-cut ambiguity):
there exist square roots `w₁, w₂` of `Φ₅(s₁), Φ₅(s₂)` such that
`w₂ (ds₁/dt) + w₁ (ds₂/dt) = 0` and `s₁ w₂ (ds₁/dt) + s₂ w₁ (ds₂/dt) = w₁ w₂`. -/
theorem eq15_rosenhain_abel_jacobi {c₀ l l₁ k : ℝ} {p q r γ γ' γ'' : ℝ → ℝ}
    {s₁ s₂ : ℝ → ℂ} {ds₁ ds₂ : ℂ} {t : ℝ}
    (h : KovalevskayaAt c₀ p q r γ γ' γ'' t)
    (hE : 2 * (p t ^ 2 + q t ^ 2) + r t ^ 2 = 2 * c₀ * γ t + 6 * l₁)
    (hA : 2 * (p t * γ t + q t * γ' t) + r t * γ'' t = 2 * l)
    (hG : γ t ^ 2 + γ' t ^ 2 + γ'' t ^ 2 = 1)
    (hξ : ξ₁ c₀ p q γ γ' t * ξ₂ c₀ p q γ γ' t = (k : ℂ) ^ 2)
    (hs₁ : HasDerivAt s₁ ds₁ t) (hs₂ : HasDerivAt s₂ ds₂ t)
    (hq₁ : ∀ u, sepQuad c₀ l l₁ k (x₁ p q u) (x₂ p q u) (s₁ u) = 0)
    (hq₂ : ∀ u, sepQuad c₀ l l₁ k (x₁ p q u) (x₂ p q u) (s₂ u) = 0)
    (hx : x₁ p q t ≠ x₂ p q t) (hs : s₁ t ≠ s₂ t) :
    ∃ w₁ w₂ : ℂ,
      w₁ ^ 2 = phi5 c₀ l l₁ k (s₁ t) ∧
      w₂ ^ 2 = phi5 c₀ l l₁ k (s₂ t) ∧
      (s₁ t - s₂ t) * ds₁ = w₁ ∧
      (s₂ t - s₁ t) * ds₂ = w₂ ∧
      w₂ * ds₁ + w₁ * ds₂ = 0 ∧
      s₁ t * w₂ * ds₁ + s₂ t * w₁ * ds₂ = w₁ * w₂ := by
  obtain ⟨hode1, hode2⟩ := eq15_separated_odes h hE hA hG hξ hs₁ hs₂ hq₁ hq₂ hx hs
  refine ⟨(s₁ t - s₂ t) * ds₁, (s₂ t - s₁ t) * ds₂, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · linear_combination hode1
  · linear_combination hode2
  · ring
  · ring

/-- §2, Eq. (15) (p. 191, literal divided Rosenhain form): when `w₁, w₂ ≠ 0`,
`(ds₁/dt) / w₁ + (ds₂/dt) / w₂ = 0` and `(s₁ ds₁/dt) / w₁ + (s₂ ds₂/dt) / w₂ = 1`. -/
theorem eq15_rosenhain_div {s₁ s₂ ds₁ ds₂ w₁ w₂ : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (h1 : w₂ * ds₁ + w₁ * ds₂ = 0)
    (h2 : s₁ * w₂ * ds₁ + s₂ * w₁ * ds₂ = w₁ * w₂) :
    ds₁ / w₁ + ds₂ / w₂ = 0 ∧ s₁ * ds₁ / w₁ + s₂ * ds₂ / w₂ = 1 := by
  refine ⟨?_, ?_⟩
  · field_simp [hw₁, hw₂]
    linear_combination h1
  · field_simp [hw₁, hw₂]
    linear_combination h2

/-! ### §1, Eqs. (3)–(8) and p. 183: Laurent-series (Painlevé) leading-order classification -/

/-- Leading-order algebraic balance system (§1, Eq. (3), p. 179, keeping `Mg` general) for
Laurent expansions `p ~ p₀ t⁻¹`, `q ~ q₀ t⁻¹`, `r ~ r₀ t⁻¹`,
`γ ~ g₀ t⁻²`, `γ' ~ g₁ t⁻²`, `γ'' ~ g₂ t⁻²` of the Euler–Poisson equations. -/
structure LeadingBalance (A B C Mg x₀ y₀ z₀ p₀ q₀ r₀ g₀ g₁ g₂ : ℂ) : Prop where
  eq_p : -A * p₀ = (B - C) * q₀ * r₀ + Mg * (y₀ * g₂ - z₀ * g₁)
  eq_q : -B * q₀ = (C - A) * r₀ * p₀ + Mg * (z₀ * g₀ - x₀ * g₂)
  eq_r : -C * r₀ = (A - B) * p₀ * q₀ + Mg * (x₀ * g₁ - y₀ * g₀)
  eq_γ : -2 * g₀ = r₀ * g₁ - q₀ * g₂
  eq_γ' : -2 * g₁ = p₀ * g₂ - r₀ * g₀
  eq_γ'' : -2 * g₂ = q₀ * g₀ - p₀ * g₁

/-- The 3×3 homogeneous linear matrix for `(g₀, g₁, g₂)` in §1, p. 179. -/
def leadingGammaMatrix (p₀ q₀ r₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2, r₀, -q₀; -r₀, 2, p₀; q₀, -p₀, 2]

/-- §1, p. 179: the determinant of the homogeneous `(g₀, g₁, g₂)` system is
`2 (4 + p₀² + q₀² + r₀²)`. -/
theorem leadingGammaMatrix_det (p₀ q₀ r₀ : ℂ) :
    (leadingGammaMatrix p₀ q₀ r₀).det = 2 * (4 + p₀ ^ 2 + q₀ ^ 2 + r₀ ^ 2) := by
  unfold leadingGammaMatrix
  rw [Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.vecHead, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- §1, p. 181: from the last three equations of (3), `p₀ g₀ + q₀ g₁ + r₀ g₂ = 0`. -/
theorem LeadingBalance.orthog {A B C Mg x₀ y₀ z₀ p₀ q₀ r₀ g₀ g₁ g₂ : ℂ}
    (h : LeadingBalance A B C Mg x₀ y₀ z₀ p₀ q₀ r₀ g₀ g₁ g₂) :
    p₀ * g₀ + q₀ * g₁ + r₀ * g₂ = 0 := by
  linear_combination -(p₀ * h.eq_γ + q₀ * h.eq_γ' + r₀ * h.eq_γ'') / 2

/-- §1, p. 179: if `(g₀, g₁, g₂) ≠ (0, 0, 0)`, the leading angular velocity satisfies
`p₀² + q₀² + r₀² = -4`. -/
theorem LeadingBalance.omega_sq {A B C Mg x₀ y₀ z₀ p₀ q₀ r₀ g₀ g₁ g₂ : ℂ}
    (h : LeadingBalance A B C Mg x₀ y₀ z₀ p₀ q₀ r₀ g₀ g₁ g₂)
    (hg : g₀ ≠ 0 ∨ g₁ ≠ 0 ∨ g₂ ≠ 0) :
    p₀ ^ 2 + q₀ ^ 2 + r₀ ^ 2 = -4 := by
  have h0 : (4 + p₀ ^ 2 + q₀ ^ 2 + r₀ ^ 2) * g₀ = 0 := by
    linear_combination -2 * h.eq_γ + r₀ * h.eq_γ' - q₀ * h.eq_γ'' + p₀ * h.orthog
  have h1 : (4 + p₀ ^ 2 + q₀ ^ 2 + r₀ ^ 2) * g₁ = 0 := by
    linear_combination -r₀ * h.eq_γ - 2 * h.eq_γ' + p₀ * h.eq_γ'' + q₀ * h.orthog
  have h2 : (4 + p₀ ^ 2 + q₀ ^ 2 + r₀ ^ 2) * g₂ = 0 := by
    linear_combination q₀ * h.eq_γ - p₀ * h.eq_γ' - 2 * h.eq_γ'' + r₀ * h.orthog
  have hsum : 4 + p₀ ^ 2 + q₀ ^ 2 + r₀ ^ 2 = 0 := by
    rcases hg with hg0 | hg1 | hg2
    · exact (mul_eq_zero.mp h0).resolve_right hg0
    · exact (mul_eq_zero.mp h1).resolve_right hg1
    · exact (mul_eq_zero.mp h2).resolve_right hg2
  linear_combination hsum

/-- §1, Eq. (4) (p. 179, with the printed `A q₀ f₀` corrected to `B q₀ f₀`):
`A² p₀² + B² q₀² + C² r₀² = Mg (x₀ (B q₀ g₂ - C r₀ g₁) + y₀ (C r₀ g₀ - A p₀ g₂) +
z₀ (A p₀ g₁ - B q₀ g₀))`. -/
theorem LeadingBalance.eq4 {A B C Mg x₀ y₀ z₀ p₀ q₀ r₀ g₀ g₁ g₂ : ℂ}
    (h : LeadingBalance A B C Mg x₀ y₀ z₀ p₀ q₀ r₀ g₀ g₁ g₂) :
    A ^ 2 * p₀ ^ 2 + B ^ 2 * q₀ ^ 2 + C ^ 2 * r₀ ^ 2 =
      Mg * (x₀ * (B * q₀ * g₂ - C * r₀ * g₁) + y₀ * (C * r₀ * g₀ - A * p₀ * g₂) +
        z₀ * (A * p₀ * g₁ - B * q₀ * g₀)) := by
  linear_combination -(A * p₀ * h.eq_p + B * q₀ * h.eq_q + C * r₀ * h.eq_r)

/-- §1, Eq. (5) (p. 179): expressing `2 (B q₀ g₂ - C r₀ g₁)` and cyclic permutations via the
leading angular momentum and kinetic energy. -/
theorem LeadingBalance.eq5 {A B C Mg x₀ y₀ z₀ p₀ q₀ r₀ g₀ g₁ g₂ : ℂ}
    (h : LeadingBalance A B C Mg x₀ y₀ z₀ p₀ q₀ r₀ g₀ g₁ g₂) :
    2 * (B * q₀ * g₂ - C * r₀ * g₁) =
      p₀ * (A * p₀ * g₀ + B * q₀ * g₁ + C * r₀ * g₂) -
        g₀ * (A * p₀ ^ 2 + B * q₀ ^ 2 + C * r₀ ^ 2) ∧
    2 * (C * r₀ * g₀ - A * p₀ * g₂) =
      q₀ * (A * p₀ * g₀ + B * q₀ * g₁ + C * r₀ * g₂) -
        g₁ * (A * p₀ ^ 2 + B * q₀ ^ 2 + C * r₀ ^ 2) ∧
    2 * (A * p₀ * g₁ - B * q₀ * g₀) =
      r₀ * (A * p₀ * g₀ + B * q₀ * g₁ + C * r₀ * g₂) -
        g₂ * (A * p₀ ^ 2 + B * q₀ ^ 2 + C * r₀ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -B * q₀ * h.eq_γ'' + C * r₀ * h.eq_γ'
  · linear_combination -C * r₀ * h.eq_γ + A * p₀ * h.eq_γ''
  · linear_combination -A * p₀ * h.eq_γ' + B * q₀ * h.eq_γ

/-- §1, p. 180: combining Eqs. (4)–(5) with the leading-order area and energy integrals gives
`A² p₀² + B² q₀² + C² r₀² = -(A p₀² + B q₀² + C r₀²)² / 4`. -/
theorem LeadingBalance.inertia_sq {A B C Mg x₀ y₀ z₀ p₀ q₀ r₀ g₀ g₁ g₂ : ℂ}
    (h : LeadingBalance A B C Mg x₀ y₀ z₀ p₀ q₀ r₀ g₀ g₁ g₂)
    (harea : A * p₀ * g₀ + B * q₀ * g₁ + C * r₀ * g₂ = 0)
    (henergy : 2 * Mg * (x₀ * g₀ + y₀ * g₁ + z₀ * g₂) =
      A * p₀ ^ 2 + B * q₀ ^ 2 + C * r₀ ^ 2) :
    A ^ 2 * p₀ ^ 2 + B ^ 2 * q₀ ^ 2 + C ^ 2 * r₀ ^ 2 =
      -(A * p₀ ^ 2 + B * q₀ ^ 2 + C * r₀ ^ 2) ^ 2 / 4 := by
  obtain ⟨h5a, h5b, h5c⟩ := h.eq5
  linear_combination h.eq4 + (Mg * x₀ / 2) * h5a + (Mg * y₀ / 2) * h5b + (Mg * z₀ / 2) * h5c +
    (Mg * (x₀ * p₀ + y₀ * q₀ + z₀ * r₀) / 2) * harea -
    ((A * p₀ ^ 2 + B * q₀ ^ 2 + C * r₀ ^ 2) / 4) * henergy

/-- §1, p. 182 (2nd case, `A = B ≠ C`): the leading-order area integral and
`p₀ g₀ + q₀ g₁ + r₀ g₂ = 0` force `r₀ g₂ = 0`. -/
theorem LeadingBalance.symmetric_r₀_mul_g₂ {A C Mg x₀ y₀ z₀ p₀ q₀ r₀ g₀ g₁ g₂ : ℂ}
    (h : LeadingBalance A A C Mg x₀ y₀ z₀ p₀ q₀ r₀ g₀ g₁ g₂)
    (hAC : A ≠ C) (harea : A * p₀ * g₀ + A * q₀ * g₁ + C * r₀ * g₂ = 0) :
    r₀ * g₂ = 0 := by
  have h1 : (A - C) * (r₀ * g₂) = 0 := by
    linear_combination A * h.orthog - harea
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hAC)

/-- §1, p. 182 (2nd case, Solution I for `A = B ≠ 2 C`, `y₀ = 0`, `g₂ = 0`, `ε² = 1`):
explicit verification that Kovalevskaya's Solution I satisfies `LeadingBalance`. -/
theorem leadingBalance_sol1_general {A C Mg x₀ z₀ ε : ℂ}
    (hε : ε ^ 2 = 1) (hMg : Mg ≠ 0) (hx₀ : x₀ ≠ 0) (hA2C : A - 2 * C ≠ 0) :
    let p₀ := ε * I * (2 * C / (A - 2 * C)) * (z₀ / x₀)
    LeadingBalance A A C Mg x₀ 0 z₀ p₀ (ε * I * p₀) (2 * ε * I)
      (-2 * C / (Mg * x₀)) (-2 * C * ε * I / (Mg * x₀)) 0 := by
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hI3 : I ^ 3 = -I := by linear_combination I * hI2
  have hε3 : ε ^ 3 = ε := by linear_combination ε * hε
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hMg, hx₀, hA2C] <;>
    ring_nf <;> simp only [hI2, hI3, hε, hε3] <;> ring

/-- §1, p. 182 (Kovalevskaya 1-parameter leading balance for `A = B = 2 C`, `y₀ = z₀ = 0`):
when `A = 2 C` and `z₀ = 0`, `p₀ = c`, `q₀ = ε i c` is a free 1-parameter family of solutions
to `LeadingBalance` for arbitrary `c : ℂ`. -/
theorem leadingBalance_kovalevskaya_family {C Mg x₀ c ε : ℂ}
    (hε : ε ^ 2 = 1) (hMg : Mg ≠ 0) (hx₀ : x₀ ≠ 0) :
    LeadingBalance (2 * C) (2 * C) C Mg x₀ 0 0 c (ε * I * c) (2 * ε * I)
      (-2 * C / (Mg * x₀)) (-2 * C * ε * I / (Mg * x₀)) 0 := by
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hMg, hx₀] <;>
    ring_nf <;> simp only [hI2, hε] <;> ring

/-- §1, p. 182–183: for a heavy symmetric body with `A = B = 2 C`, `y₀ = 0`, `C ≠ 0`, `Mg ≠ 0`,
`x₀ ≠ 0`, any Solution-I leading balance (`g₂ = 0`, `r₀ = 2 ε i`, `ε² = 1`) forces `z₀ = 0`
(the centre of gravity must lie in the equatorial plane), and fixes `g₀, g₁, q₀ = ε i p₀`. -/
theorem leadingBalance_kovalevskaya_forces_z₀_eq_zero {C Mg x₀ z₀ p₀ q₀ g₀ g₁ ε : ℂ}
    (hε : ε ^ 2 = 1) (hC : C ≠ 0) (hMg : Mg ≠ 0) (hx₀ : x₀ ≠ 0)
    (h : LeadingBalance (2 * C) (2 * C) C Mg x₀ 0 z₀ p₀ q₀ (2 * ε * I) g₀ g₁ 0) :
    z₀ = 0 ∧ g₀ = -2 * C / (Mg * x₀) ∧ g₁ = -2 * C * ε * I / (Mg * x₀) ∧
      q₀ = ε * I * p₀ := by
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hε0 : ε ≠ 0 := by
    intro h0; rw [h0] at hε; norm_num at hε
  have hg1 : g₁ = -2 * C * ε * I / (Mg * x₀) := by
    have hr := h.eq_r
    field_simp [hMg, hx₀]
    linear_combination -hr
  have hg0 : g₀ = -2 * C / (Mg * x₀) := by
    have hγ := h.eq_γ
    rw [hg1] at hγ
    field_simp [hMg, hx₀] at hγ ⊢
    linear_combination -hγ / 2 + 2 * C * I ^ 2 * hε + 2 * C * hI2
  have hg0_ne : g₀ ≠ 0 := by
    rw [hg0]
    exact div_ne_zero (mul_ne_zero (by norm_num) hC) (mul_ne_zero hMg hx₀)
  have hq0 : q₀ = ε * I * p₀ := by
    have hγ2 := h.eq_γ''
    have hg1_rel : g₁ = ε * I * g₀ := by
      rw [hg0, hg1]; ring
    have hfac : g₀ * (q₀ - ε * I * p₀) = 0 := by
      linear_combination -hγ2 + p₀ * hg1_rel
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hg0_ne)
  have hz0 : z₀ = 0 := by
    have hp := h.eq_p
    rw [hq0, hg1] at hp
    have hp' := congrArg (· * (Mg * x₀)) hp
    rw [add_mul] at hp'
    have hdiv : Mg * (0 * 0 - z₀ * (-2 * C * ε * I / (Mg * x₀))) * (Mg * x₀) =
        Mg * (2 * C * ε * I * z₀) := by
      field_simp [hMg, hx₀]
      ring
    rw [hdiv] at hp'
    have hmain : Mg * (2 * C * ε * I * z₀) = 0 := by
      linear_combination -hp' - 2 * C * p₀ * (Mg * x₀) * (I ^ 2 * hε + hI2)
    have hmul : (2 * C * ε * I) * z₀ = 0 := by
      have h1 := (mul_eq_zero.mp hmain).resolve_left hMg
      linear_combination h1
    have hcoeff : 2 * C * ε * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hC) hε0) Complex.I_ne_zero
    exact (mul_eq_zero.mp hmul).resolve_left hcoeff
  exact ⟨hz0, hg0, hg1, hq0⟩

/-- §1, p. 182 (2nd case, Solution II for `A = B`, `y₀ = 0`, `r₀ = 0`, `g₁ = 0`, `ε² = 1`):
explicit verification that Kovalevskaya's Solution II satisfies `LeadingBalance`. -/
theorem leadingBalance_sol2 {A C Mg x₀ z₀ ε : ℂ}
    (hε : ε ^ 2 = 1) (hMg : Mg ≠ 0) (hxz : x₀ - I * ε * z₀ ≠ 0) :
    LeadingBalance A A C Mg x₀ 0 z₀ 0 (2 * ε * I) 0
      (-2 * A / (Mg * (x₀ - I * ε * z₀))) 0 (2 * A * ε * I / (Mg * (x₀ - I * ε * z₀))) := by
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · have hden : Mg * (x₀ - I * ε * z₀) ≠ 0 := mul_ne_zero hMg hxz
    apply mul_right_cancel₀ hden
    have ha : -2 * A / (Mg * (x₀ - I * ε * z₀)) * (Mg * (x₀ - I * ε * z₀)) = -2 * A :=
      div_mul_cancel₀ _ hden
    have hb : 2 * A * ε * I / (Mg * (x₀ - I * ε * z₀)) * (Mg * (x₀ - I * ε * z₀)) =
        2 * A * ε * I := div_mul_cancel₀ _ hden
    linear_combination -Mg * z₀ * ha + Mg * x₀ * hb + 2 * A * Mg * z₀ * (I ^ 2 * hε + hI2)
  · ring
  · field_simp [hMg, hxz]
    linear_combination 4 * A * (I ^ 2 * hε + hI2)
  · ring
  · field_simp [hMg, hxz]
    ring

/-- Kovalevskaya's 6×6 linearized recurrence (Kowalevski resonance) matrix at step `m`
(§1, p. 183, with the sign misprint in the `x₀, y₀, z₀` terms of the first three rows corrected
and `Mg` retained explicitly). -/
def kowalevskiMatrix (A B C Mg x₀ y₀ z₀ p₀ q₀ r₀ g₀ g₁ g₂ m : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![(m - 1) * A,     -(B - C) * r₀, -(B - C) * q₀, 0,         Mg * z₀, -Mg * y₀;
     -(C - A) * r₀,   (m - 1) * B,   -(C - A) * p₀, -Mg * z₀,  0,       Mg * x₀;
     -(A - B) * q₀,   -(A - B) * p₀, (m - 1) * C,   Mg * y₀,   -Mg * x₀, 0;
     0,               g₂,            -g₁,           m - 2,     -r₀,     q₀;
     -g₂,             0,             g₀,            r₀,        m - 2,   -p₀;
     g₁,              -g₀,           0,             -q₀,       p₀,      m - 2]

/-- §1, p. 183: exact factorization of the 6×6 Kowalevski resonance determinant at Solution I
for a general symmetric body (`A = B`, `y₀ = z₀ = 0`, `Mg ≠ 0`, `x₀ ≠ 0`, `ε² = 1`):
`det K(m) = C (m + 1)(m - 2)(m - 3)(m - 4)(A m - 2 A + 2 C)(A m + A - 2 C)`.
Its two non-universal roots are `m = 2 - 2 C / A` and `m = 2 C / A - 1`. -/
theorem kowalevskiMatrix_det_sol1_general {A C Mg x₀ ε : ℂ} (m : ℂ)
    (hε : ε ^ 2 = 1) (hMg : Mg ≠ 0) (hx₀ : x₀ ≠ 0) :
    (kowalevskiMatrix A A C Mg x₀ 0 0 0 0 (2 * ε * I)
      (-2 * C / (Mg * x₀)) (-2 * C * ε * I / (Mg * x₀)) 0 m).det =
      C * (m + 1) * (m - 2) * (m - 3) * (m - 4) *
        (A * m - 2 * A + 2 * C) * (A * m + A - 2 * C) := by
  unfold kowalevskiMatrix
  simp only [mul_zero, sub_self, neg_zero]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
    Fin.val_succ, Fin.succAbove_zero, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.submatrix_apply, pow_zero, pow_one,
    one_mul, neg_mul, mul_neg, zero_mul, mul_zero, add_zero, zero_add, neg_zero,
    Matrix.det_fin_zero]
  field_simp [hMg, hx₀]
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hI4 : I ^ 4 = 1 := by linear_combination (I ^ 2 - 1) * hI2
  have hε4 : ε ^ 4 = 1 := by linear_combination (ε ^ 2 + 1) * hε
  ring_nf
  simp only [hI2, hI4, hε, hε4]
  ring

/-- §1, p. 183: exact factorization of the 6×6 Kowalevski resonance determinant for the
Kovalevskaya top (`A = B = 2 C`, `y₀ = z₀ = 0`) along the entire 1-parameter leading balance
`p₀ = c`, `q₀ = ε i c` (for arbitrary `c : ℂ`):
`det K(m) = 4 C³ m (m + 1)(m - 1)(m - 2)(m - 3)(m - 4)`. -/
theorem kowalevskiMatrix_det_kovalevskaya {C Mg x₀ c ε : ℂ} (m : ℂ)
    (hε : ε ^ 2 = 1) (hMg : Mg ≠ 0) (hx₀ : x₀ ≠ 0) :
    (kowalevskiMatrix (2 * C) (2 * C) C Mg x₀ 0 0 c (ε * I * c) (2 * ε * I)
      (-2 * C / (Mg * x₀)) (-2 * C * ε * I / (Mg * x₀)) 0 m).det =
      4 * C ^ 3 * m * (m + 1) * (m - 1) * (m - 2) * (m - 3) * (m - 4) := by
  unfold kowalevskiMatrix
  simp only [mul_zero, sub_self, neg_zero]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
    Fin.val_succ, Fin.succAbove_zero, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.submatrix_apply, pow_zero, pow_one,
    one_mul, neg_mul, mul_neg, zero_mul, mul_zero, add_zero, zero_add, neg_zero,
    Matrix.det_fin_zero]
  field_simp [hMg, hx₀]
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hI4 : I ^ 4 = 1 := by linear_combination (I ^ 2 - 1) * hI2
  have hε4 : ε ^ 4 = 1 := by linear_combination (ε ^ 2 + 1) * hε
  ring_nf
  simp only [hI2, hI4, hε, hε4]
  ring

/-- For the Kovalevskaya top (`A = B = 2 C`, `C ≠ 0`, `y₀ = z₀ = 0`), the 6×6 Kowalevski
resonance determinant vanishes precisely at the six integer Kowalevski exponents
`{-1, 0, 1, 2, 3, 4}` (pole location `-1`, free leading parameter `0`, and four positive
integer resonances `1, 2, 3, 4`, giving the five arbitrary constants of the Laurent series). -/
theorem kowalevskiMatrix_det_kovalevskaya_roots {C Mg x₀ c ε : ℂ} (m : ℂ)
    (hC : C ≠ 0) (hε : ε ^ 2 = 1) (hMg : Mg ≠ 0) (hx₀ : x₀ ≠ 0) :
    (kowalevskiMatrix (2 * C) (2 * C) C Mg x₀ 0 0 c (ε * I * c) (2 * ε * I)
      (-2 * C / (Mg * x₀)) (-2 * C * ε * I / (Mg * x₀)) 0 m).det = 0 ↔
      m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
  rw [kowalevskiMatrix_det_kovalevskaya m hε hMg hx₀]
  have h4C : (4 : ℂ) * C ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hC)
  simp only [mul_eq_zero, h4C, false_or, sub_eq_zero]
  constructor
  · rintro (((((rfl | h) | rfl) | rfl) | rfl) | rfl)
    · right; left; rfl
    · left; linear_combination h
    · right; right; left; rfl
    · right; right; right; left; rfl
    · right; right; right; right; left; rfl
    · right; right; right; right; right; rfl
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

/-- §1, p. 183: exact factorization of the 6×6 Kowalevski resonance determinant at Solution II
for `A = B`, `y₀ = z₀ = 0`, `Mg ≠ 0`, `x₀ ≠ 0`, `ε² = 1`:
`det K(m) = A² (m + 1)(m - 2)(m - 3)(m - 4)(C m² - C m - 2 A + 2 C)`.
At `A = 2 C` this factors completely over `ℤ` as `4 C³ (m + 1)² (m - 2)² (m - 3)(m - 4)`. -/
theorem kowalevskiMatrix_det_sol2_z₀_zero {A C Mg x₀ ε : ℂ} (m : ℂ)
    (hε : ε ^ 2 = 1) (hMg : Mg ≠ 0) (hx₀ : x₀ ≠ 0) :
    (kowalevskiMatrix A A C Mg x₀ 0 0 0 (2 * ε * I) 0
      (-2 * A / (Mg * x₀)) 0 (2 * A * ε * I / (Mg * x₀)) m).det =
      A ^ 2 * (m + 1) * (m - 2) * (m - 3) * (m - 4) * (C * m ^ 2 - C * m - 2 * A + 2 * C) := by
  unfold kowalevskiMatrix
  simp only [mul_zero, sub_self, neg_zero]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
    Fin.val_succ, Fin.succAbove_zero, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.submatrix_apply, pow_zero, pow_one,
    one_mul, neg_mul, mul_neg, zero_mul, mul_zero, add_zero, zero_add, neg_zero,
    Matrix.det_fin_zero]
  field_simp [hMg, hx₀]
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hI4 : I ^ 4 = 1 := by linear_combination (I ^ 2 - 1) * hI2
  have hε4 : ε ^ 4 = 1 := by linear_combination (ε ^ 2 + 1) * hε
  ring_nf
  simp only [hI2, hI4, hε, hε4]
  ring

/-- §1, p. 183 (Kowalevski exponent integrability classification for symmetric bodies `A = B`):
the two non-universal roots `2 - 2 C / A` and `2 C / A - 1` of the Solution-I resonance
determinant are both nonnegative integers (giving five nonnegative integer Kowalevski exponents
`{0, 1, 2, 3, 4}`) if and only if `A = 2 C` (Kovalevskaya's top) or `A = C` (spherical top). -/
theorem kowalevski_exponents_classification {A C : ℝ} (hA : A ≠ 0) :
    ((∃ n₁ : ℕ, 2 - 2 * C / A = (n₁ : ℝ)) ∧ (∃ n₂ : ℕ, 2 * C / A - 1 = (n₂ : ℝ))) ↔
      A = 2 * C ∨ A = C := by
  constructor
  · rintro ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩
    have hsum_real : ((n₁ + n₂ : ℕ) : ℝ) = (1 : ℕ) := by
      push_cast
      linarith
    have hsum : n₁ + n₂ = 1 := Nat.cast_injective hsum_real
    have hcases : (n₁ = 1 ∧ n₂ = 0) ∨ (n₁ = 0 ∧ n₂ = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      have hdiv : 2 * C / A = 1 := by push_cast at h₂; linarith
      have := (div_eq_iff hA).mp hdiv
      linarith
    · right
      have hdiv : 2 * C / A = 2 := by push_cast at h₂; linarith
      have := (div_eq_iff hA).mp hdiv
      linarith
  · rintro (rfl | rfl)
    · have hC : C ≠ 0 := fun h0 ↦ hA (by simp [h0])
      refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩ <;> field_simp [hC] <;> norm_num
    · refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩ <;> field_simp [hA] <;> norm_num

end SovietLean.Kovalevskaya1889
