module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic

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

end SovietLean.Kovalevskaya1889
