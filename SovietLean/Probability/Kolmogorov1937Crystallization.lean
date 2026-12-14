module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.ProductMeasure

/-!
# Kolmogorov (1937), *On the statistical theory of the crystallization of metals*

Entry: `entries/probability/1937-kolmogorov-crystallization/`.

**The model (§1).** A volume `V` is filled at `t = 0` by the parent phase. In the part not yet
crystallized, new centres of crystallization appear at random: in any free volume `V'` one
centre appears during `(t, t + Δt)` with probability `α(t) V' Δt + o(Δt)`, and more than one
with probability `o(Δt)`, independently of the past. Around every centre the crystal grows with
linear speed `c(t, n) = k(t) c(n)`, the same law at every point.

**The result (§2).** A point `P` is still uncrystallized at time `t` iff no centre has appeared
at any earlier time `t'` within distance `c(n) ∫_{t'}^t k` of `P`. These points fill, at time
`t'`, a volume `V'(t') = (4π/3) c³ (∫_{t'}^t k)³`, where `c³` is the mean of `c(n)³` over the
unit sphere. Multiplying the "no centre" probabilities over small time steps (eq. (1)) and
taking logarithms (eq. (2)), Kolmogorov obtains the probability that `P` is crystallized:

  `p(t) = 1 - exp(-(4π/3) c³ Ω)`, `Ω = ∫₀ᵗ α(t') (∫_{t'}^t k(τ) dτ)³ dt'`.   (3), (4)

**§3.** For constant `α` and `k = 1`, `Ω = α t⁴/4` (4a), so `V₁(t) = V(1 - exp(-(π/3) c³ α t⁴))`
(5a). The number of centres is `N(t) = V ∫₀ᵗ α(τ) q(τ) dτ` (6); for constant data the
substitution `ξ = (π c³ α/3)^{1/4} τ` gives (6a), and as `t → ∞` the total number (7a). If all
centres appear at `t = 0`, `β` per unit volume, then `Ω = β (∫₀ᵗ k)³` (4b) and, for `k = 1`,
`Ω = β t³` (4c), `V₁(t) = V(1 - exp(-(4π/3) c³ β t³))` (5c).

## Formal version

| Paper | Lean | Status |
|---|---|---|
| (4) ⇒ (4a): `Ω = α t⁴/4` for constant `α`, `k = 1` | `Omega_const` | proved |
| same integral in dimension `d`, growth speed `v` | `nucleation_integral_dim` | proved |
| (3), (4a) ⇒ (5a): exponent `(π/3) c³ α t⁴` | `crystallized_const` | proved |
| (4c), (5c): nucleation at `t = 0` only | `Omega_instant_one`, `crystallized_instant` | proved |
| `1 - exp(-a tⁿ)` is `0` at `t = 0` | `fraction_zero` | proved |
| `1 - exp(-a tⁿ)` is nondecreasing | `fraction_monotoneOn` | proved |
| `1 - exp(-a tⁿ) → 1` | `fraction_tendsto_one` | proved |
| (6) ⇒ (6a): the substitution `ξ = λ τ` | `count_substitution` | proved |
| (7a): `N(+∞) = V (3α³/(π c³))^{1/4} Γ(5/4)` | `total_count` | proved |
| Poisson void probability `exp(-Ω)` | `void_prob`, `uncrystallized_prob` | proved |
| independent regions: void probabilities multiply | `void_prob_add` | proved |
| Riemann sum convergence (tagged partitions) | `riemannSum_tendsto_integral` | proved |
| (1) ⇒ (2): `∏(1 - α V' Δtᵢ) → exp(-∫ α V')` | `eq1_to_eq2_tagged`, `eq1_to_eq2_uniform` | proved |
| (1) ⇒ (2), (3): exact right-endpoint product | `eq1_to_eq2_kolmogorov` | proved |
| Law of Rare Events: cells → `Po(∫ α V')` | `poissonBinomialPMF_eq_prob` | proved |
| Poisson-binomial limit theorem | `poissonBinomialPMF_tendsto_poisson` | proved |
| Discrete nucleation counts → `Po(∫ α V')` | `discrete_nucleation_tendsto_poisson` | proved |
| §1 Poisson process: `Po(Λ(A))` marginals | `pointCount_hasLaw_poisson` | proved |
| §1 Poisson process: disjoint independence | `pointCount_indepFun_of_disjoint` | proved |
| §1 infinitesimal rate: `|P(X=1) - r| ≤ r²` | `poisson_infinitesimal_one` | proved |
| §1 infinitesimal rate: `P(X ≥ 2) ≤ r²/2` | `poisson_infinitesimal_ge_two` | proved |
| §2 3D cone intensity `= (4π/3) c³ Ω` | `intensity_crystallizationCone` | proved |
| §1–§2 cone law `Po((4π/3) c³ Ω)` | `spaceTime_nucleation_hasLaw_cone` | proved |
| §2 Eq. (3) via `uncrystallized_prob` | `spaceTime_uncrystallized_prob` | proved |

Notes on matching the source.

* **Eq. (1) ⇒ Eq. (2).** `eq1_to_eq2_tagged` proves the product limit
  `∏ᵢ (1 - α(tᵢ) V'(tᵢ) Δtᵢ) → exp(-∫₀ᵗ α(s) V'(s) ds)` for arbitrary continuous `α, V'` on
  `[0, t]` along any sequence of tagged partitions whose mesh tends to `0`. `eq1_to_eq2_uniform`
  specializes to uniform left-endpoint partitions `tᵢ = i · (t / n)`, and `eq1_to_eq2_kolmogorov`
  specializes to Kolmogorov's exact right-endpoint partition `tᵢ = i Δt'` (`i = 1, ..., s`,
  `Δt' = t / s`) with `V'(t') = (4π/3) c³ (∫_{t'}^t k(τ) dτ)³`, giving `1 - crystallized c α k t`.
* **Law of Rare Events.** `poissonBinomialPMF_eq_prob` identifies the distribution of a sum of
  independent `{0, 1}`-valued trials with `poissonBinomialPMF`. `poissonBinomialPMF_tendsto_poisson`
  proves convergence of the full PMF (for every `k : ℕ`, not only `k = 0`) to `exp(-Λ) Λ^k / k!`
  when `∑ pᵢ → Λ` and `max pᵢ → 0`, and `discrete_nucleation_tendsto_poisson` applies this to
  Kolmogorov's discrete time-step model to obtain Mathlib's `poissonMeasure`.
* **Space-time Poisson process (§1) and derivation of Eq. (3).** On any nonempty measurable space
  `E` with a finite intensity measure `Λ`, `poissonPointProcessMeasure Λ` explicitly constructs a
  Poisson point process on `ℕ × (ℕ → E)` by pairing Mathlib's `poissonMeasure` (for the total point
  count) with Mathlib's `Measure.infinitePi` (for i.i.d. locations from the normalized intensity).
  `pointCount_hasLaw_poisson` and `pointCount_indepFun_of_disjoint` prove that point counts follow
  `Po(Λ(A))` and are independent on disjoint measurable sets; `poisson_infinitesimal_one` and
  `poisson_infinitesimal_ge_two` verify the §1 infinitesimal hypotheses. In `ℝ × ℝ³`
  (`EuclideanSpace ℝ (Fin 3)`), `intensity_crystallizationCone` evaluates the space-time intensity
  `nucleationIntensity α` of the isotropic backward crystallization cone `crystallizationCone`
  using Mathlib's `EuclideanSpace.volume_ball_fin_three` and Tonelli's theorem to obtain
  `(4π/3) c³ Ω`. Restricting to a finite-volume sample `[0, T] × V` for an interior point `P`
  (`B(P, c ∫₀ᵗ k) ⊆ V`, matching §2's boundary-distance condition),
  `spaceTime_nucleation_hasLaw_cone` derives the `Po((4π/3) c³ Ω)` law of the cone count, and
  `spaceTime_uncrystallized_prob` feeds it directly into `uncrystallized_prob` to yield Eq. (3).
* `Ω` is defined with interval integrals of arbitrary real functions `α`, `k`; for the explicit
  cases (4a), (4c) no integrability hypotheses are needed.
* `total_count` is (7a) in exact form, with Mathlib's `∫₀^∞ exp(-b x^p) = b^{-1/p} Γ(1/p + 1)`
  (`integral_exp_neg_mul_rpow`). The paper's numerical value `~ 0.9 V (α/c)^{4/3}` is printed with
  the exponent `4/3`; the exact formula gives `(α/c)^{3/4}` (see the entry's notes). We do not
  formalize the numerical constant `(3/π)^{1/4} Γ(5/4) ≈ 0.89`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology NNReal

namespace SovietLean.Kolmogorov1937

/-- Eq. (4): `Ω(t) = ∫₀ᵗ α(t') (∫_{t'}^t k(τ) dτ)³ dt'`. -/
noncomputable def Omega (α k : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ t' in (0 : ℝ)..t, α t' * (∫ τ in t'..t, k τ) ^ 3

/-- Eq. (3): the probability that a given point is crystallized at time `t`,
`p(t) = 1 - exp(-(4π/3) c³ Ω)`. -/
noncomputable def crystallized (c : ℝ) (α k : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - exp (-(4 * π / 3) * c ^ 3 * Omega α k t)

/-- Eq. (4b): nucleation only at `t = 0`, `β` centres per unit volume: `Ω = β (∫₀ᵗ k)³`. -/
noncomputable def OmegaInstant (β : ℝ) (k : ℝ → ℝ) (t : ℝ) : ℝ :=
  β * (∫ τ in (0 : ℝ)..t, k τ) ^ 3

/-- The time integral behind (4a), in any dimension `d`: with nucleation rate `I`, growth
speed `v` and `c_d` the volume of the unit ball,
`∫₀ᵗ I c_d (v (t - s))^d ds = I c_d v^d t^{d+1}/(d+1)`. For `d = 3`, `c_3 = 4π/3`, this is
`(π/3) I v³ t⁴`. -/
theorem nucleation_integral_dim (I C v t : ℝ) (d : ℕ) :
    ∫ s in (0 : ℝ)..t, I * C * (v * (t - s)) ^ d = I * C * v ^ d * t ^ (d + 1) / (d + 1) := by
  simp_rw [mul_pow, ← mul_assoc]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
    (fun x ↦ x ^ d), integral_pow]
  simp
  ring

/-- Eq. (4a): for constant `α` and `k = 1`, `Ω = α t⁴ / 4`. -/
theorem Omega_const (α t : ℝ) : Omega (fun _ ↦ α) (fun _ ↦ 1) t = α * t ^ 4 / 4 := by
  have h := nucleation_integral_dim α 1 1 t 3
  simp only [mul_one, one_mul, one_pow] at h
  simp only [Omega, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [h]; norm_num

/-- Eq. (5a): for constant `α` and `k = 1`, `p(t) = 1 - exp(-(π/3) c³ α t⁴)`. -/
theorem crystallized_const (c α t : ℝ) :
    crystallized c (fun _ ↦ α) (fun _ ↦ 1) t = 1 - exp (-(π / 3) * c ^ 3 * α * t ^ 4) := by
  rw [crystallized, Omega_const]
  congr 2
  ring

/-- Eq. (4c): nucleation at `t = 0` only, `k = 1`: `Ω = β t³`. -/
theorem Omega_instant_one (β t : ℝ) : OmegaInstant β (fun _ ↦ 1) t = β * t ^ 3 := by
  simp [OmegaInstant]

/-- Eq. (5c): `p(t) = 1 - exp(-(4π/3) c³ β t³)`. -/
theorem crystallized_instant (c β t : ℝ) :
    1 - exp (-(4 * π / 3) * c ^ 3 * OmegaInstant β (fun _ ↦ 1) t) =
      1 - exp (-(4 * π / 3) * c ^ 3 * β * t ^ 3) := by
  rw [Omega_instant_one, mul_assoc _ β]

/-! ### The crystallized fraction `1 - exp(-a tⁿ)`

Both (5a) (`n = 4`, `a = (π/3) c³ α`) and (5c) (`n = 3`, `a = (4π/3) c³ β`) have this form. -/

/-- At `t = 0` nothing is crystallized. -/
theorem fraction_zero (a : ℝ) {n : ℕ} (hn : n ≠ 0) : 1 - exp (-a * 0 ^ n) = 0 := by
  simp [hn]

/-- The crystallized fraction is nondecreasing in time. -/
theorem fraction_monotoneOn {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    MonotoneOn (fun t : ℝ ↦ 1 - exp (-a * t ^ n)) (Ici 0) := by
  intro s hs t _ hst
  have : s ^ n ≤ t ^ n := pow_le_pow_left₀ hs hst n
  have : -a * t ^ n ≤ -a * s ^ n := by nlinarith
  dsimp only
  linarith [exp_le_exp.2 this]

/-- Eventually everything crystallizes: the fraction tends to `1`. -/
theorem fraction_tendsto_one {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun t : ℝ ↦ 1 - exp (-a * t ^ n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ ↦ a * t ^ n) atTop atTop :=
    (tendsto_pow_atTop hn).const_mul_atTop ha
  have h2 := tendsto_exp_neg_atTop_nhds_zero.comp h1
  simpa [Function.comp_def, neg_mul] using h2.const_sub (1 : ℝ)

/-! ### The number of centres, (6a) and (7a) -/

/-- Eq. (6) ⇒ (6a), the substitution `ξ = λ τ` with `λ⁴ = π c³ α / 3`:
`∫₀ᵗ exp(-λ⁴ τ⁴) dτ = λ⁻¹ ∫₀^{λ t} exp(-ξ⁴) dξ`. -/
theorem count_substitution {l : ℝ} (hl : l ≠ 0) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, exp (-(l ^ 4 * τ ^ 4)) = l⁻¹ * ∫ ξ in (0 : ℝ)..l * t, exp (-ξ ^ 4) := by
  have := intervalIntegral.integral_comp_mul_left (fun ξ ↦ exp (-ξ ^ 4)) hl
    (a := 0) (b := t)
  simp only [mul_zero, smul_eq_mul] at this
  rw [← this]
  congr 1; funext τ; rw [mul_pow]

/-- Eq. (7a), exact form: with constant `α > 0`, `c > 0`, `k = 1`, the number of centres
`N(t) = V α ∫₀ᵗ exp(-(π/3) c³ α τ⁴) dτ` tends, as `t → ∞`, to
`V (3α³/(π c³))^{1/4} Γ(5/4)`, where `Γ(5/4) = ∫₀^∞ e^{-ξ⁴} dξ`. -/
theorem total_count (V : ℝ) {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Tendsto (fun t ↦ V * α * ∫ τ in (0 : ℝ)..t, exp (-(π / 3) * c ^ 3 * α * τ ^ 4)) atTop
      (𝓝 (V * (3 * α ^ 3 / (π * c ^ 3)) ^ (4⁻¹ : ℝ) * Gamma (1 / 4 + 1))) := by
  set b := π / 3 * c ^ 3 * α with hb_def
  have hb : 0 < b := by positivity
  have hfun : (fun τ : ℝ ↦ exp (-(π / 3) * c ^ 3 * α * τ ^ 4)) =
      fun τ ↦ exp (-b * τ ^ (4 : ℝ)) := by
    funext τ; rw [rpow_ofNat, hb_def]; ring_nf
  have hint : IntegrableOn (fun τ : ℝ ↦ exp (-b * τ ^ (4 : ℝ))) (Ioi 0) := by
    simpa using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 4) (by norm_num) (by norm_num) hb
  have hlim := (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_mul (V * α)
  rw [integral_exp_neg_mul_rpow (by norm_num) hb] at hlim
  -- `α b^{-1/4} = (3α³/(π c³))^{1/4}`
  have hα4 : α = (α ^ 4) ^ (4⁻¹ : ℝ) := by
    rw [show (4⁻¹ : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, pow_rpow_inv_natCast hα.le (by norm_num)]
  have key : 3 * α ^ 3 / (π * c ^ 3) = α ^ 4 / b := by
    rw [hb_def]; field_simp
  have hval : V * (3 * α ^ 3 / (π * c ^ 3)) ^ (4⁻¹ : ℝ) * Gamma (1 / 4 + 1) =
      V * α * (b ^ (-1 / 4 : ℝ) * Gamma (1 / 4 + 1)) := by
    rw [key, div_rpow (by positivity) hb.le, ← hα4, show (-1 / 4 : ℝ) = -(4⁻¹ : ℝ) by norm_num,
      rpow_neg hb.le]
    ring
  rw [hfun, hval]
  exact hlim

/-! ### The Poisson void probability behind `exp(-Ω)` -/

variable {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}

/-- If the number `X` of centres in a region is Poisson with mean `r`, the probability that the
region contains no centre is `exp(-r)`. -/
theorem void_prob {X : Ω' → ℕ} {r : ℝ≥0} (hX : HasLaw X Po(r) P) :
    P.real {ω | X ω = 0} = exp (-(r : ℝ)) := by
  have hm : P.real (X ⁻¹' {0}) = (P.map X).real {0} := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton 0)]
  rw [show {ω | X ω = 0} = X ⁻¹' {0} from rfl, hm, hX.map_eq, poissonMeasure_real_singleton]
  simp

/-- Eq. (3) in Poisson form: if the number of centres in the space-time region that would
already cover `P` is Poisson with mean `(4π/3) c³ Ω`, the probability that `P` is not yet
crystallized is `q(t) = exp(-(4π/3) c³ Ω) = 1 - p(t)`. -/
theorem uncrystallized_prob (c : ℝ) (α k : ℝ → ℝ) (t : ℝ) {X : Ω' → ℕ} {r : ℝ≥0}
    (hr : (r : ℝ) = 4 * π / 3 * c ^ 3 * Omega α k t) (hX : HasLaw X Po(r) P) :
    P.real {ω | X ω = 0} = 1 - crystallized c α k t := by
  rw [void_prob hX, crystallized, hr]
  ring_nf

/-- Disjoint parts of the region contribute independent Poisson counts, and the void
probabilities multiply: `P(no centre) = exp(-r₁) exp(-r₂)`. This is the multiplicativity used
in the product (1). -/
theorem void_prob_add {X Y : Ω' → ℕ} {r₁ r₂ : ℝ≥0} (hXY : IndepFun X Y P)
    (hX : HasLaw X Po(r₁) P) (hY : HasLaw Y Po(r₂) P) :
    P.real {ω | X ω + Y ω = 0} = exp (-(r₁ : ℝ)) * exp (-(r₂ : ℝ)) := by
  have := void_prob (IndepFun.hasLaw_add_poissonMeasure hXY hX hY)
  simp only [Pi.add_apply, NNReal.coe_add] at this
  rw [this, ← exp_add]; ring_nf

/-! ### Passage from Eq. (1) to Eq. (2): Riemann product limit -/

/-- A tagged partition of `[0, t]` into `n` subintervals `[nodes i, nodes (i + 1)]`
with sample points `tag i ∈ [nodes i, nodes (i + 1)]`. -/
structure TaggedPartition (t : ℝ) (n : ℕ) where
  nodes : Fin (n + 1) → ℝ
  tag : Fin n → ℝ
  nodes_zero : nodes 0 = 0
  nodes_last : nodes (Fin.last n) = t
  mono : Monotone nodes
  tag_mem : ∀ i : Fin n, tag i ∈ Icc (nodes i.castSucc) (nodes i.succ)

namespace TaggedPartition

variable {t : ℝ} {n : ℕ}

/-- Width `Δtᵢ = nodes (i + 1) - nodes i` of the `i`-th subinterval. -/
def step (P : TaggedPartition t n) (i : Fin n) : ℝ :=
  P.nodes i.succ - P.nodes i.castSucc

/-- Mesh `maxᵢ Δtᵢ` of a tagged partition (with `0` for the empty partition `n = 0`). -/
def mesh (P : TaggedPartition t n) : ℝ :=
  Finset.univ.fold max 0 P.step

/-- Riemann sum `∑ᵢ f(tag i) Δtᵢ` of `f` on `P`. -/
def riemannSum (P : TaggedPartition t n) (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, f (P.tag i) * P.step i

/-- Discrete survival product `∏ᵢ (1 - f(tag i) Δtᵢ)` of Eq. (1). -/
def survivalProd (P : TaggedPartition t n) (f : ℝ → ℝ) : ℝ :=
  ∏ i : Fin n, (1 - f (P.tag i) * P.step i)

lemma step_nonneg (P : TaggedPartition t n) (i : Fin n) : 0 ≤ P.step i :=
  sub_nonneg.2 (P.mono (Fin.castSucc_le_succ i))

lemma step_le_mesh (P : TaggedPartition t n) (i : Fin n) : P.step i ≤ P.mesh := by
  have hle : P.mesh ≤ P.mesh := le_rfl
  exact ((Finset.fold_max_le (b := 0) (c := P.mesh)).1 hle).2 i (Finset.mem_univ i)

lemma mesh_nonneg (P : TaggedPartition t n) : 0 ≤ P.mesh :=
  ((Finset.fold_max_le (b := 0) (c := P.mesh)).1 le_rfl).1

lemma mesh_le_iff (P : TaggedPartition t n) {δ : ℝ} :
    P.mesh ≤ δ ↔ 0 ≤ δ ∧ ∀ i : Fin n, P.step i ≤ δ := by
  rw [mesh, Finset.fold_max_le]
  simp

lemma nodes_mem_Icc (P : TaggedPartition t n) (j : Fin (n + 1)) :
    P.nodes j ∈ Icc 0 t :=
  ⟨P.nodes_zero.symm.trans_le (P.mono (Fin.zero_le j)),
   (P.mono (Fin.le_last j)).trans_eq P.nodes_last⟩

lemma tag_mem_Icc (P : TaggedPartition t n) (i : Fin n) :
    P.tag i ∈ Icc 0 t := by
  have h1 := P.nodes_mem_Icc i.castSucc
  have h2 := P.nodes_mem_Icc i.succ
  have h3 := P.tag_mem i
  exact ⟨h1.1.trans h3.1, h3.2.trans h2.2⟩

lemma sum_step (P : TaggedPartition t n) : ∑ i : Fin n, P.step i = t := by
  have htel : ∀ (m : ℕ) (g : Fin (m + 1) → ℝ),
      ∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) - g 0 := by
    intro m
    induction m with
    | zero => intro g; simp
    | succ m ih =>
      intro g
      rw [Fin.sum_univ_castSucc]
      have hsub := ih (fun j ↦ g j.castSucc)
      simp only [Fin.castSucc_succ, Fin.castSucc_zero] at hsub
      have hsucc : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hsub, hsucc]
      ring
  rw [show (∑ i : Fin n, P.step i) = P.nodes (Fin.last n) - P.nodes 0 from htel n P.nodes,
    P.nodes_last, P.nodes_zero, sub_zero]

/-- Uniform partition of `[0, t]` into `n` subintervals with left-endpoint tags `i * (t / n)`. -/
noncomputable def uniformLeft {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) :
    TaggedPartition t n where
  nodes j := (j.1 : ℝ) * (t / n)
  tag i := (i.1 : ℝ) * (t / n)
  nodes_zero := by simp
  nodes_last := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp [mul_div_cancel₀ _ hn']
  mono a b hab := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) (by positivity)
  tag_mem i := by
    have hdt : 0 ≤ t / (n : ℝ) := by positivity
    simp only [mem_Icc, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    exact ⟨le_rfl, by nlinarith⟩

/-- Uniform partition of `[0, t]` into `n` subintervals with right-endpoint tags
`(i + 1) * (t / n)`, matching Kolmogorov's Eq. (1) with `tᵢ = i Δt'` for `i = 1, ..., s`. -/
noncomputable def uniformRight {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) :
    TaggedPartition t n where
  nodes j := (j.1 : ℝ) * (t / n)
  tag i := ((i.1 : ℝ) + 1) * (t / n)
  nodes_zero := by simp
  nodes_last := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp [mul_div_cancel₀ _ hn']
  mono a b hab := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) (by positivity)
  tag_mem i := by
    have hdt : 0 ≤ t / (n : ℝ) := by positivity
    simp only [mem_Icc, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    exact ⟨by nlinarith, le_rfl⟩

lemma uniformLeft_tag {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (uniformLeft ht hn).tag i = (i.1 : ℝ) * (t / n) := rfl

lemma uniformRight_tag {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (uniformRight ht hn).tag i = ((i.1 : ℝ) + 1) * (t / n) := rfl

lemma uniformLeft_step {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (uniformLeft ht hn).step i = t / n := by
  simp only [step, uniformLeft, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

lemma uniformRight_step {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (uniformRight ht hn).step i = t / n := by
  simp only [step, uniformRight, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

lemma uniformLeft_mesh_le {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) :
    (uniformLeft ht hn).mesh ≤ t / n := by
  rw [mesh_le_iff]
  exact ⟨by positivity, fun i ↦ by rw [uniformLeft_step]⟩

lemma uniformRight_mesh_le {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) :
    (uniformRight ht hn).mesh ≤ t / n := by
  rw [mesh_le_iff]
  exact ⟨by positivity, fun i ↦ by rw [uniformRight_step]⟩

end TaggedPartition

/-- Elementary Taylor remainder bound for `log (1 - u)`: for `|u| ≤ 1/2`,
`|log (1 - u) + u| ≤ 2 u²`. -/
lemma abs_log_one_sub_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |log (1 - u) + u| ≤ 2 * u ^ 2 := by
  have hu1 : -1 / 2 ≤ u := by linarith [(abs_le.1 hu).1]
  have hu2 : u ≤ 1 / 2 := (abs_le.1 hu).2
  have hpos : 0 < 1 - u := by linarith
  have hupper : log (1 - u) + u ≤ 0 := by
    have := log_le_sub_one_of_pos hpos
    linarith
  have hlower : -(2 * u ^ 2) ≤ log (1 - u) + u := by
    have hinv : log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 := log_le_sub_one_of_pos (inv_pos.2 hpos)
    rw [log_inv] at hinv
    have hdiff : (1 - u)⁻¹ - 1 - u = u ^ 2 / (1 - u) := by
      field_simp [hpos.ne']
      ring
    have hdiv : u ^ 2 / (1 - u) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg u]
    linarith
  rw [abs_le]
  exact ⟨hlower, hupper.trans (by positivity)⟩

/-- Splitting an interval integral across the nodes of a tagged partition. -/
private lemma intervalIntegral_eq_sum_partition {t : ℝ} {n : ℕ} (P : TaggedPartition t n)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 t)) :
    ∫ s in (0 : ℝ)..t, f s =
      ∑ i : Fin n, ∫ s in P.nodes i.castSucc..P.nodes i.succ, f s := by
  have hsplit : ∀ (m : ℕ) (g : Fin (m + 1) → ℝ),
      (∀ j, g j ∈ Icc 0 t) →
      ∫ s in g 0..g (Fin.last m), f s =
        ∑ i : Fin m, ∫ s in g i.castSucc..g i.succ, f s := by
    intro m
    induction m with
    | zero => intro g _; simp
    | succ m ih =>
      intro g hg
      rw [Fin.sum_univ_castSucc]
      have hsub := ih (fun j ↦ g j.castSucc) (fun j ↦ hg j.castSucc)
      simp only [Fin.castSucc_succ, Fin.castSucc_zero] at hsub
      rw [← hsub]
      have hint1 : IntervalIntegrable f volume (g 0) (g (Fin.last m).castSucc) :=
        (hf.mono (uIcc_subset_Icc (hg 0) (hg (Fin.last m).castSucc))).intervalIntegrable
      have hint2 : IntervalIntegrable f volume
          (g (Fin.last m).castSucc) (g (Fin.last (m + 1))) :=
        (hf.mono (uIcc_subset_Icc (hg (Fin.last m).castSucc)
          (hg (Fin.last (m + 1))))).intervalIntegrable
      exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have h := hsplit n P.nodes P.nodes_mem_Icc
  rwa [P.nodes_zero, P.nodes_last] at h

/-- Riemann sums of a function continuous on `[0, t]` converge to `∫₀ᵗ f(s) ds` along any
sequence of tagged partitions whose mesh tends to `0`. -/
theorem riemannSum_tendsto_integral {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 t)) {n : ℕ → ℕ} (P : ∀ m, TaggedPartition t (n m))
    (hmesh : Tendsto (fun m ↦ (P m).mesh) atTop (𝓝 0)) :
    Tendsto (fun m ↦ (P m).riemannSum f) atTop (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη : 0 < ε / (t + 1) := div_pos hε (by linarith)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hucδ⟩ := huc (ε / (t + 1)) hη
  rw [Metric.tendsto_atTop] at hmesh
  obtain ⟨N, hN⟩ := hmesh δ hδ
  refine ⟨N, fun m hm ↦ ?_⟩
  have hmesh_lt : (P m).mesh < δ := by
    have := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (P m).mesh_nonneg] at this
    exact this
  rw [Real.dist_eq, intervalIntegral_eq_sum_partition (P m) hf, TaggedPartition.riemannSum]
  have hconst : ∀ i : Fin (n m),
      f ((P m).tag i) * (P m).step i =
        ∫ _ in (P m).nodes i.castSucc..(P m).nodes i.succ, f ((P m).tag i) := by
    intro i
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, TaggedPartition.step]
  simp_rw [hconst]
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin (n m),
      |(∫ _ in (P m).nodes i.castSucc..(P m).nodes i.succ, f ((P m).tag i)) -
        (∫ s in (P m).nodes i.castSucc..(P m).nodes i.succ, f s)| ≤
      (ε / (t + 1)) * (P m).step i := by
    intro i
    have hle : (P m).nodes i.castSucc ≤ (P m).nodes i.succ :=
      (P m).mono (Fin.castSucc_le_succ i)
    have hint1 : IntervalIntegrable (fun _ ↦ f ((P m).tag i)) volume
        ((P m).nodes i.castSucc) ((P m).nodes i.succ) := intervalIntegrable_const
    have hint2 : IntervalIntegrable f volume ((P m).nodes i.castSucc) ((P m).nodes i.succ) :=
      (hf.mono (uIcc_subset_Icc ((P m).nodes_mem_Icc i.castSucc)
        ((P m).nodes_mem_Icc i.succ))).intervalIntegrable
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hbound : ∀ s ∈ uIoc ((P m).nodes i.castSucc) ((P m).nodes i.succ),
        ‖f ((P m).tag i) - f s‖ ≤ ε / (t + 1) := by
      intro s hs
      rw [uIoc_of_le hle] at hs
      have hs_Icc : s ∈ Icc 0 t :=
        ⟨((P m).nodes_mem_Icc i.castSucc).1.trans hs.1.le,
          hs.2.trans ((P m).nodes_mem_Icc i.succ).2⟩
      have hdist : dist ((P m).tag i) s < δ := by
        rw [Real.dist_eq]
        have htag := (P m).tag_mem i
        have hstep_le : (P m).step i ≤ (P m).mesh := (P m).step_le_mesh i
        rw [abs_lt]
        constructor <;> linarith [htag.1, htag.2, hs.1, hs.2, hstep_le, hmesh_lt,
          show (P m).step i = (P m).nodes i.succ - (P m).nodes i.castSucc from rfl]
      simpa [Real.dist_eq, Real.norm_eq_abs] using
        (hucδ ((P m).tag i) ((P m).tag_mem_Icc i) s hs_Icc hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hle)] at hnorm
    simpa [TaggedPartition.step, mul_comm] using hnorm
  calc
    |∑ i : Fin (n m),
        ((∫ _ in (P m).nodes i.castSucc..(P m).nodes i.succ, f ((P m).tag i)) -
          ∫ s in (P m).nodes i.castSucc..(P m).nodes i.succ, f s)|
      ≤ ∑ i : Fin (n m),
          |(∫ _ in (P m).nodes i.castSucc..(P m).nodes i.succ, f ((P m).tag i)) -
            ∫ s in (P m).nodes i.castSucc..(P m).nodes i.succ, f s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n m), (ε / (t + 1)) * (P m).step i :=
        Finset.sum_le_sum (fun i _ ↦ hterm i)
    _ = (ε / (t + 1)) * t := by
        rw [← Finset.mul_sum, (P m).sum_step]
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

/-- Passage from Eq. (1) to Eq. (2) for arbitrary tagged partitions of `[0, t]`:
for continuous `α` and `V'` on `[0, t]`, the discrete survival product
`∏ᵢ (1 - α(tᵢ) V'(tᵢ) Δtᵢ)` converges to `exp(-∫₀ᵗ α(s) V'(s) ds)` as the mesh tends to `0`. -/
theorem eq1_to_eq2_tagged {t : ℝ} (ht : 0 ≤ t) {α V' : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 t)) (hV' : ContinuousOn V' (Icc 0 t))
    {n : ℕ → ℕ} (P : ∀ m, TaggedPartition t (n m))
    (hmesh : Tendsto (fun m ↦ (P m).mesh) atTop (𝓝 0)) :
    Tendsto
      (fun m ↦ ∏ i : Fin (n m), (1 - α ((P m).tag i) * V' ((P m).tag i) * (P m).step i))
      atTop (𝓝 (exp (-∫ s in (0 : ℝ)..t, α s * V' s))) := by
  have hf : ContinuousOn (fun s ↦ α s * V' s) (Icc 0 t) := hα.mul hV'
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  set M := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ s ∈ Icc 0 t, |α s * V' s| ≤ M := by
    intro s hs
    have h1 : |α s * V' s| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ s hs
    exact h1.trans (le_max_left _ _)
  have hsmall : ∀ᶠ m in atTop, (P m).mesh ≤ 1 / (2 * (M + 1)) :=
    hmesh.eventually (ge_mem_nhds (by positivity))
  have hlog_err : Tendsto
      (fun m ↦ (∑ i : Fin (n m), log (1 - α ((P m).tag i) * V' ((P m).tag i) * (P m).step i)) +
        (P m).riemannSum (fun s ↦ α s * V' s))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun m ↦ 2 * M ^ 2 * t * (P m).mesh) atTop (𝓝 0) := by
      simpa using hmesh.const_mul (2 * M ^ 2 * t)
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [hsmall] with m hm
    rw [Real.norm_eq_abs, TaggedPartition.riemannSum, ← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin (n m),
        |log (1 - α ((P m).tag i) * V' ((P m).tag i) * (P m).step i) +
          α ((P m).tag i) * V' ((P m).tag i) * (P m).step i| ≤
        2 * M ^ 2 * (P m).mesh * (P m).step i := by
      intro i
      have hfi : |α ((P m).tag i) * V' ((P m).tag i)| ≤ M :=
        hM_bound _ ((P m).tag_mem_Icc i)
      have hstep_le : (P m).step i ≤ (P m).mesh := (P m).step_le_mesh i
      have hstep_nn : 0 ≤ (P m).step i := (P m).step_nonneg i
      have hu : |α ((P m).tag i) * V' ((P m).tag i) * (P m).step i| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hstep_nn]
        calc
          |α ((P m).tag i) * V' ((P m).tag i)| * (P m).step i
            ≤ M * (P m).mesh := mul_le_mul hfi hstep_le hstep_nn hM_nonneg
          _ ≤ M * (1 / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hm hM_nonneg
          _ ≤ 1 / 2 := by
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
      calc
        |log (1 - α ((P m).tag i) * V' ((P m).tag i) * (P m).step i) +
            α ((P m).tag i) * V' ((P m).tag i) * (P m).step i|
          ≤ 2 * (α ((P m).tag i) * V' ((P m).tag i) * (P m).step i) ^ 2 :=
            abs_log_one_sub_add_le hu
        _ = 2 * |α ((P m).tag i) * V' ((P m).tag i)| ^ 2 * (P m).step i * (P m).step i := by
            rw [mul_pow, sq_abs]; ring
        _ ≤ 2 * M ^ 2 * (P m).mesh * (P m).step i := by
            have hsq : |α ((P m).tag i) * V' ((P m).tag i)| ^ 2 ≤ M ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hfi 2
            have h1 : 2 * |α ((P m).tag i) * V' ((P m).tag i)| ^ 2 * (P m).step i ≤
                2 * M ^ 2 * (P m).mesh := by
              have := mul_le_mul hsq hstep_le hstep_nn (sq_nonneg M)
              linarith
            exact mul_le_mul_of_nonneg_right h1 hstep_nn
    calc
      |∑ i : Fin (n m),
          (log (1 - α ((P m).tag i) * V' ((P m).tag i) * (P m).step i) +
            α ((P m).tag i) * V' ((P m).tag i) * (P m).step i)|
        ≤ ∑ i : Fin (n m),
            |log (1 - α ((P m).tag i) * V' ((P m).tag i) * (P m).step i) +
              α ((P m).tag i) * V' ((P m).tag i) * (P m).step i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (n m), 2 * M ^ 2 * (P m).mesh * (P m).step i :=
          Finset.sum_le_sum (fun i _ ↦ hterm i)
      _ = 2 * M ^ 2 * t * (P m).mesh := by
          rw [← Finset.mul_sum, (P m).sum_step]; ring
  have hlog_lim : Tendsto
      (fun m ↦ ∑ i : Fin (n m), log (1 - α ((P m).tag i) * V' ((P m).tag i) * (P m).step i))
      atTop (𝓝 (-∫ s in (0 : ℝ)..t, α s * V' s)) := by
    have hriem := (riemannSum_tendsto_integral ht hf P hmesh).neg
    have hsum := hlog_err.add hriem
    simpa [add_sub_cancel_right] using hsum
  have hexp_lim : Tendsto
      (fun m ↦ exp (∑ i : Fin (n m),
        log (1 - α ((P m).tag i) * V' ((P m).tag i) * (P m).step i)))
      atTop (𝓝 (exp (-∫ s in (0 : ℝ)..t, α s * V' s))) :=
    (continuous_exp.tendsto _).comp hlog_lim
  refine hexp_lim.congr' ?_
  filter_upwards [hsmall] with m hm
  rw [exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfi : |α ((P m).tag i) * V' ((P m).tag i)| ≤ M := hM_bound _ ((P m).tag_mem_Icc i)
  have hstep_le : (P m).step i ≤ (P m).mesh := (P m).step_le_mesh i
  have hstep_nn : 0 ≤ (P m).step i := (P m).step_nonneg i
  have hpos : 0 < 1 - α ((P m).tag i) * V' ((P m).tag i) * (P m).step i := by
    have hprod_le : α ((P m).tag i) * V' ((P m).tag i) * (P m).step i ≤ 1 / 2 := by
      calc
        α ((P m).tag i) * V' ((P m).tag i) * (P m).step i
          ≤ |α ((P m).tag i) * V' ((P m).tag i)| * (P m).step i :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hstep_nn
        _ ≤ M * (P m).mesh := mul_le_mul hfi hstep_le hstep_nn hM_nonneg
        _ ≤ M * (1 / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hm hM_nonneg
        _ ≤ 1 / 2 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    linarith
  exact exp_log hpos

/-- Passage from Eq. (1) to Eq. (2) for uniform left-endpoint partitions
`tᵢ = i · (t / n)` (`i = 0, ..., n - 1`). -/
theorem eq1_to_eq2_uniform {t : ℝ} (ht : 0 ≤ t) {α V' : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 t)) (hV' : ContinuousOn V' (Icc 0 t)) :
    Tendsto
      (fun n : ℕ ↦ ∏ i ∈ Finset.range n,
        (1 - α ((i : ℝ) * (t / n)) * V' ((i : ℝ) * (t / n)) * (t / n)))
      atTop (𝓝 (exp (-∫ s in (0 : ℝ)..t, α s * V' s))) := by
  let P : ∀ m : ℕ, TaggedPartition t (m + 1) :=
    fun m ↦ TaggedPartition.uniformLeft ht (Nat.succ_pos m)
  have hmesh : Tendsto (fun m : ℕ ↦ (P m).mesh) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ (P m).mesh_nonneg)
      (fun m ↦ TaggedPartition.uniformLeft_mesh_le ht (Nat.succ_pos m)) ?_
    have h1 : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using h1.const_mul t
  have hlim := eq1_to_eq2_tagged ht hα hV' P hmesh
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hlim.congr fun m ↦ ?_
  have h1 : ∀ i : Fin (m + 1), (P m).tag i = (i.1 : ℝ) * (t / (m + 1 : ℕ)) :=
    TaggedPartition.uniformLeft_tag ht (Nat.succ_pos m)
  have h2 : ∀ i : Fin (m + 1), (P m).step i = t / (m + 1 : ℕ) :=
    TaggedPartition.uniformLeft_step ht (Nat.succ_pos m)
  simp_rw [h1, h2]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦
    1 - α ((i : ℝ) * (t / (m + 1 : ℕ))) * V' ((i : ℝ) * (t / (m + 1 : ℕ))) * (t / (m + 1 : ℕ)))]

/-- Passage from Eq. (1) to Eq. (2) and Eq. (3) in Kolmogorov's exact right-endpoint form:
with `Δt' = t / s`, `tᵢ = i Δt'` (`i = 1, ..., s`), and slice volume
`V'(t') = (4π/3) c³ (∫_{t'}^t k(τ) dτ)³`, the discrete product of Eq. (1) converges to
`1 - crystallized c α k t = exp(-(4π/3) c³ Ω)`. -/
theorem eq1_to_eq2_kolmogorov (c : ℝ) {t : ℝ} (ht : 0 ≤ t) {α k : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 t)) (hk : ContinuousOn k (Icc 0 t)) :
    Tendsto
      (fun s : ℕ ↦ ∏ i ∈ Finset.range s,
        (1 - α (((i : ℝ) + 1) * (t / s)) *
          (4 * π / 3 * c ^ 3 * (∫ τ in (((i : ℝ) + 1) * (t / s))..t, k τ) ^ 3) * (t / s)))
      atTop (𝓝 (1 - crystallized c α k t)) := by
  have hV'_cont : ContinuousOn
      (fun t' ↦ 4 * π / 3 * c ^ 3 * (∫ τ in t'..t, k τ) ^ 3) (Icc 0 t) := by
    have hint_cont : ContinuousOn (fun t' ↦ ∫ τ in (0 : ℝ)..t', k τ) (Icc 0 t) := by
      intro x hx
      have h0x : IntervalIntegrable k volume 0 x :=
        (hk.mono (uIcc_subset_Icc ⟨le_rfl, ht⟩ hx)).intervalIntegrable
      have hcont_at : ContinuousWithinAt (fun t' ↦ ∫ τ in (0 : ℝ)..t', k τ) (Icc 0 t) x := by
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
        set M := max M₀ 0 + 1
        refine ⟨ε / M, div_pos hε (by positivity), fun y hy hxy ↦ ?_⟩
        have hxy_int : IntervalIntegrable k volume x y :=
          (hk.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
        have h0y : IntervalIntegrable k volume 0 y :=
          (hk.mono (uIcc_subset_Icc ⟨le_rfl, ht⟩ hy)).intervalIntegrable
        have hsub : (∫ τ in (0 : ℝ)..y, k τ) - (∫ τ in (0 : ℝ)..x, k τ) = ∫ τ in x..y, k τ := by
          linarith [intervalIntegral.integral_add_adjacent_intervals h0x hxy_int]
        rw [Real.dist_eq, hsub]
        have hbd : ∀ τ ∈ uIoc x y, ‖k τ‖ ≤ M := fun τ hτ ↦ by
          have hτ_Icc : τ ∈ Icc 0 t :=
            (uIcc_subset_Icc hx hy) (uIoc_subset_uIcc hτ)
          exact (hM₀ τ hτ_Icc).trans ((le_max_left M₀ 0).trans (by linarith))
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        rw [Real.norm_eq_abs] at hnorm
        have hdist : |y - x| < ε / M := by simpa [Real.dist_eq] using hxy
        calc
          |∫ τ in x..y, k τ| ≤ M * |y - x| := hnorm
          _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
      exact hcont_at
    have htail : EqOn (fun t' ↦ ∫ τ in t'..t, k τ)
        (fun t' ↦ (∫ τ in (0 : ℝ)..t, k τ) - ∫ τ in (0 : ℝ)..t', k τ) (Icc 0 t) := by
      intro x hx
      have h0x : IntervalIntegrable k volume 0 x :=
        (hk.mono (uIcc_subset_Icc ⟨le_rfl, ht⟩ hx)).intervalIntegrable
      have hxt : IntervalIntegrable k volume x t :=
        (hk.mono (uIcc_subset_Icc hx ⟨ht, le_rfl⟩)).intervalIntegrable
      linarith [intervalIntegral.integral_add_adjacent_intervals h0x hxt]
    have htail_cont : ContinuousOn (fun t' ↦ ∫ τ in t'..t, k τ) (Icc 0 t) :=
      (continuousOn_const.sub hint_cont).congr htail
    exact continuousOn_const.mul (htail_cont.pow 3)
  let P : ∀ m : ℕ, TaggedPartition t (m + 1) :=
    fun m ↦ TaggedPartition.uniformRight ht (Nat.succ_pos m)
  have hmesh : Tendsto (fun m : ℕ ↦ (P m).mesh) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ (P m).mesh_nonneg)
      (fun m ↦ TaggedPartition.uniformRight_mesh_le ht (Nat.succ_pos m)) ?_
    have h1 : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using h1.const_mul t
  have hlim := eq1_to_eq2_tagged ht hα hV'_cont P hmesh
  have htarget : exp (-∫ s in (0 : ℝ)..t, α s * (4 * π / 3 * c ^ 3 * (∫ τ in s..t, k τ) ^ 3)) =
      1 - crystallized c α k t := by
    rw [crystallized, sub_sub_cancel]
    congr 1
    have hmul : (fun s ↦ α s * (4 * π / 3 * c ^ 3 * (∫ τ in s..t, k τ) ^ 3)) =
        fun s ↦ (4 * π / 3 * c ^ 3) * (α s * (∫ τ in s..t, k τ) ^ 3) := by
      funext s; ring
    rw [hmul, intervalIntegral.integral_const_mul, Omega]
    ring
  rw [htarget] at hlim
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hlim.congr fun m ↦ ?_
  have h1 : ∀ i : Fin (m + 1), (P m).tag i = ((i.1 : ℝ) + 1) * (t / (m + 1 : ℕ)) :=
    TaggedPartition.uniformRight_tag ht (Nat.succ_pos m)
  have h2 : ∀ i : Fin (m + 1), (P m).step i = t / (m + 1 : ℕ) :=
    TaggedPartition.uniformRight_step ht (Nat.succ_pos m)
  simp_rw [h1, h2]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦
    1 - α (((i : ℝ) + 1) * (t / (m + 1 : ℕ))) *
      (4 * π / 3 * c ^ 3 * (∫ τ in (((i : ℝ) + 1) * (t / (m + 1 : ℕ)))..t, k τ) ^ 3) *
      (t / (m + 1 : ℕ)))]

/-! ### Law of Rare Events: discrete independent cells converge to `poissonMeasure` -/

/-- The Poisson-binomial PMF: probability of exactly `k` successes in `n` independent Bernoulli
trials with probabilities `p : Fin n → ℝ`. For `k = 0` this is the product `∏ᵢ (1 - pᵢ)`
of Eq. (1). -/
def poissonBinomialPMF {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    (∏ i ∈ S, p i) * (∏ i ∈ Sᶜ, (1 - p i))

lemma poissonBinomialPMF_zero {n : ℕ} (p : Fin n → ℝ) :
    poissonBinomialPMF p 0 = ∏ i : Fin n, (1 - p i) := by
  simp [poissonBinomialPMF]

/-- For independent `{0, 1}`-valued random variables `B i` with `P(B i = 1) = p i`,
the probability that `∑ᵢ B i = k` equals `poissonBinomialPMF p k`. -/
theorem poissonBinomialPMF_eq_prob [IsProbabilityMeasure P] {n : ℕ} {B : Fin n → Ω' → ℕ}
    {p : Fin n → ℝ} (h_indep : iIndepFun B P) (h_meas : ∀ i, Measurable (B i))
    (h_bool : ∀ i ω, B i ω = 0 ∨ B i ω = 1)
    (hp : ∀ i, P.real {ω | B i ω = 1} = p i) (k : ℕ) :
    P.real {ω | ∑ i : Fin n, B i ω = k} = poissonBinomialPMF p k := by
  classical
  have hsum_card : ∀ ω, ∑ i : Fin n, B i ω =
      (Finset.univ.filter (fun i : Fin n ↦ B i ω = 1)).card := by
    intro ω
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases h_bool i ω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hset : {ω | ∑ i : Fin n, B i ω = k} =
      ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ⋂ i : Fin n, B i ⁻¹' {if i ∈ S then 1 else 0} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      mem_iInter, mem_preimage, mem_singleton_iff, exists_prop]
    rw [hsum_card ω]
    constructor
    · intro hcard
      refine ⟨Finset.univ.filter (fun i : Fin n ↦ B i ω = 1), hcard, fun i ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h_bool i ω with h0 | h1
      · simp [h0]
      · simp [h1]
    · rintro ⟨S, hS, hmem⟩
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ B i ω = 1) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem i]
        split_ifs with hi <;> simp [hi]
      rw [hfilt, hS]
  have hdisj : Set.PairwiseDisjoint
      (((Finset.univ : Finset (Fin n)).powersetCard k) : Set (Finset (Fin n)))
      (fun S ↦ ⋂ i : Fin n, B i ⁻¹' {if i ∈ S then 1 else 0}) := by
    intro S _ T _ hST
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωS hωT
    apply hST
    ext i
    have h1 := mem_iInter.1 hωS i
    have h2 := mem_iInter.1 hωT i
    simp only [mem_preimage, mem_singleton_iff] at h1 h2
    rw [h1] at h2
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp_all
  have hm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      MeasurableSet (⋂ i : Fin n, B i ⁻¹' {if i ∈ S then 1 else 0}) := fun S _ ↦
    MeasurableSet.iInter fun i ↦ (h_meas i) (measurableSet_singleton _)
  rw [hset, measureReal_biUnion_finset hdisj hm, poissonBinomialPMF]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hinter : ⋂ i : Fin n, B i ⁻¹' {if i ∈ S then 1 else 0} =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), B i ⁻¹' {if i ∈ S then 1 else 0} := by
    ext ω; simp
  rw [hinter, measureReal_def,
    h_indep.meas_biInter (fun i _ ↦ ⟨_, measurableSet_singleton _, rfl⟩),
    ENNReal.toReal_prod]
  have hprod : ∏ i : Fin n, (P (B i ⁻¹' {if i ∈ S then 1 else 0})).toReal =
      ∏ i : Fin n, (if i ∈ S then p i else 1 - p i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← measureReal_def]
    split_ifs with hi
    · exact hp i
    · have hcompl : B i ⁻¹' {0} = (B i ⁻¹' {1})ᶜ := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_compl_iff]
        rcases h_bool i ω with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hcompl, probReal_compl_eq_one_sub ((h_meas i) (measurableSet_singleton 1)), ← hp i]
      rfl
  rw [hprod, ← Finset.prod_mul_prod_compl S]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.1 hi]

/-- Elementary symmetric polynomial `e_k(w) = ∑_{|S|=k} ∏_{i ∈ S} wᵢ`. -/
private def elemSymm {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, w i

private lemma elemSymm_zero {n : ℕ} (w : Fin n → ℝ) : elemSymm w 0 = 1 := by
  simp [elemSymm]

private lemma elemSymm_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (k : ℕ) :
    0 ≤ elemSymm w k :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hw i

/-- Key combinatorial recurrence for elementary symmetric polynomials:
`(∑ᵢ wᵢ) e_k(w) = (k + 1) e_{k+1}(w) + ∑_{|S|=k} (∑_{i ∈ S} wᵢ) ∏_{j ∈ S} wⱼ`. -/
private lemma sum_mul_elemSymm {n : ℕ} (w : Fin n → ℝ) (k : ℕ) :
    (∑ i : Fin n, w i) * elemSymm w k =
      ((k + 1 : ℕ) : ℝ) * elemSymm w (k + 1) +
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (∑ i ∈ S, w i) * ∏ j ∈ S, w j := by
  classical
  have hsplit : (∑ i : Fin n, w i) * elemSymm w k =
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ i ∈ Sᶜ, w i * ∏ j ∈ S, w j) +
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∑ i ∈ S, w i) * ∏ j ∈ S, w j) := by
    rw [elemSymm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.sum_mul, ← add_mul, Finset.sum_compl_add_sum]
  rw [hsplit]
  congr 1
  have hcard : ((k + 1 : ℕ) : ℝ) * elemSymm w (k + 1) =
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
        ∑ _i ∈ T, ∏ j ∈ T, w j := by
    rw [elemSymm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.1 hT).2]
  rw [hcard]
  have hL : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ i ∈ Sᶜ, w i * ∏ j ∈ S, w j =
      ∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).sigma (fun S ↦ Sᶜ),
        w p.2 * ∏ j ∈ p.1, w j :=
    Finset.sum_sigma' _ _ (fun S i ↦ w i * ∏ j ∈ S, w j)
  have hR : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
      ∑ _i ∈ T, ∏ j ∈ T, w j =
      ∑ q ∈ ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).sigma (fun T ↦ T),
        ∏ j ∈ q.1, w j :=
    Finset.sum_sigma' _ _ (fun T _i ↦ ∏ j ∈ T, w j)
  rw [hL, hR]
  refine Finset.sum_nbij' (fun p ↦ ⟨insert p.2 p.1, p.2⟩) (fun q ↦ ⟨q.1.erase q.2, q.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl] at hp ⊢
    exact ⟨by rw [Finset.card_insert_of_notMem hp.2, hp.1], Finset.mem_insert_self i S⟩
  · rintro ⟨T, i⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl] at hq ⊢
    exact ⟨by rw [Finset.card_erase_of_mem hq.2, hq.1]; simp, Finset.notMem_erase i T⟩
  · rintro ⟨S, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl] at hp
    ext <;> simp [Finset.erase_insert hp.2]
  · rintro ⟨T, i⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hq
    ext <;> simp [Finset.insert_erase hq.2]
  · rintro ⟨S, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl] at hp
    rw [Finset.prod_insert hp.2]

private lemma elemSymm_tendsto {n : ℕ → ℕ} {w : ∀ m, Fin (n m) → ℝ} {Λ : ℝ}
    (hw : ∀ m i, 0 ≤ w m i)
    (hsum : Tendsto (fun m ↦ ∑ i : Fin (n m), w m i) atTop (𝓝 Λ))
    (hmax : Tendsto (fun m ↦ Finset.univ.fold max 0 (w m)) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun m ↦ elemSymm (w m) k) atTop (𝓝 (Λ ^ k / (k.factorial : ℝ))) := by
  induction k with
  | zero =>
    simp [elemSymm_zero]
  | succ k ih =>
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
    have hupper : ∀ m, elemSymm (w m) (k + 1) ≤
        ((∑ i : Fin (n m), w m i) * elemSymm (w m) k) / ((k + 1 : ℕ) : ℝ) := by
      intro m
      rw [le_div_iff₀ hk1, mul_comm]
      have hid := sum_mul_elemSymm (w m) k
      have hrem_nn : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Fin (n m))).powersetCard k,
          (∑ i ∈ S, w m i) * ∏ j ∈ S, w m j :=
        Finset.sum_nonneg fun S _ ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦ hw m i)
          (Finset.prod_nonneg fun j _ ↦ hw m j)
      linarith
    have hlower : ∀ m,
        ((∑ i : Fin (n m), w m i) * elemSymm (w m) k -
          (k : ℝ) * (Finset.univ.fold max 0 (w m)) * elemSymm (w m) k) / ((k + 1 : ℕ) : ℝ) ≤
        elemSymm (w m) (k + 1) := by
      intro m
      rw [div_le_iff₀ hk1, mul_comm (elemSymm (w m) (k + 1))]
      have hid := sum_mul_elemSymm (w m) k
      have hM : ∀ i : Fin (n m), w m i ≤ Finset.univ.fold max 0 (w m) := fun i ↦
        ((Finset.fold_max_le (b := 0) (c := Finset.univ.fold max 0 (w m))).1 le_rfl).2 i
          (Finset.mem_univ i)
      have hrem_le : ∑ S ∈ (Finset.univ : Finset (Fin (n m))).powersetCard k,
          (∑ i ∈ S, w m i) * ∏ j ∈ S, w m j ≤
          (k : ℝ) * (Finset.univ.fold max 0 (w m)) * elemSymm (w m) k := by
        rw [elemSymm, Finset.mul_sum]
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have hprod_nn : 0 ≤ ∏ j ∈ S, w m j := Finset.prod_nonneg fun j _ ↦ hw m j
        have hsum_le : ∑ i ∈ S, w m i ≤ (k : ℝ) * Finset.univ.fold max 0 (w m) := by
          calc
            ∑ i ∈ S, w m i ≤ ∑ _i ∈ S, Finset.univ.fold max 0 (w m) :=
              Finset.sum_le_sum fun i _ ↦ hM i
            _ = (k : ℝ) * Finset.univ.fold max 0 (w m) := by
              rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.1 hS).2]
        exact mul_le_mul_of_nonneg_right hsum_le hprod_nn
      linarith
    have htarget : (Λ * (Λ ^ k / (k.factorial : ℝ))) / ((k + 1 : ℕ) : ℝ) =
        Λ ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring
    have hlim_hi : Tendsto
        (fun m ↦ ((∑ i : Fin (n m), w m i) * elemSymm (w m) k) / ((k + 1 : ℕ) : ℝ))
        atTop (𝓝 (Λ ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
      rw [← htarget]
      exact (hsum.mul ih).div_const _
    have hlim_lo : Tendsto
        (fun m ↦ ((∑ i : Fin (n m), w m i) * elemSymm (w m) k -
          (k : ℝ) * (Finset.univ.fold max 0 (w m)) * elemSymm (w m) k) / ((k + 1 : ℕ) : ℝ))
        atTop (𝓝 (Λ ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
      have h0 : Tendsto (fun m ↦ (k : ℝ) * (Finset.univ.fold max 0 (w m)) * elemSymm (w m) k)
          atTop (𝓝 0) := by
        simpa using ((hmax.const_mul (k : ℝ)).mul ih)
      have hsub := ((hsum.mul ih).sub h0).div_const ((k + 1 : ℕ) : ℝ)
      rw [← htarget]
      simpa [sub_zero] using hsub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo hlim_hi hlower hupper

/-- **Law of Rare Events (Poisson-binomial limit theorem)**: for arrays of probabilities
`p m i ≥ 0` with `∑ᵢ p m i → Λ` and `maxᵢ p m i → 0`, the probability of observing exactly `k`
events converges to the Poisson probability `exp(-Λ) Λ^k / k!`. -/
theorem poissonBinomialPMF_tendsto_poisson {n : ℕ → ℕ} {p : ∀ m, Fin (n m) → ℝ} {Λ : ℝ}
    (hp : ∀ m i, 0 ≤ p m i)
    (hsum : Tendsto (fun m ↦ ∑ i : Fin (n m), p m i) atTop (𝓝 Λ))
    (hmax : Tendsto (fun m ↦ Finset.univ.fold max 0 (p m)) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun m ↦ poissonBinomialPMF (p m) k)
      atTop (𝓝 (exp (-Λ) * Λ ^ k / (k.factorial : ℝ))) := by
  have hM_nn : ∀ m, 0 ≤ Finset.univ.fold max 0 (p m) := fun m ↦
    ((Finset.fold_max_le (b := 0) (c := Finset.univ.fold max 0 (p m))).1 le_rfl).1
  have hle_M : ∀ m i, p m i ≤ Finset.univ.fold max 0 (p m) := fun m i ↦
    ((Finset.fold_max_le (b := 0) (c := Finset.univ.fold max 0 (p m))).1 le_rfl).2 i
      (Finset.mem_univ i)
  have hsmall : ∀ᶠ m in atTop, Finset.univ.fold max 0 (p m) ≤ 1 / 2 :=
    hmax.eventually (ge_mem_nhds (by norm_num))
  -- 1. Survival product `∏ᵢ (1 - p m i) → exp (-Λ)`.
  have hprod_lim : Tendsto (fun m ↦ ∏ i : Fin (n m), (1 - p m i)) atTop (𝓝 (exp (-Λ))) := by
    have hlog_err : Tendsto
        (fun m ↦ (∑ i : Fin (n m), log (1 - p m i)) + ∑ i : Fin (n m), p m i) atTop (𝓝 0) := by
      have hupper : Tendsto
          (fun m ↦ 2 * (Finset.univ.fold max 0 (p m)) * ∑ i : Fin (n m), p m i)
          atTop (𝓝 0) := by
        simpa using ((hmax.const_mul 2).mul hsum)
      refine squeeze_zero_norm' ?_ hupper
      filter_upwards [hsmall] with m hm
      rw [Real.norm_eq_abs, ← Finset.sum_add_distrib]
      calc
        |∑ i : Fin (n m), (log (1 - p m i) + p m i)|
          ≤ ∑ i : Fin (n m), |log (1 - p m i) + p m i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (n m), 2 * (Finset.univ.fold max 0 (p m)) * p m i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hpi : |p m i| ≤ 1 / 2 := by
              rw [abs_of_nonneg (hp m i)]
              exact (hle_M m i).trans hm
            calc
              |log (1 - p m i) + p m i| ≤ 2 * (p m i) ^ 2 := abs_log_one_sub_add_le hpi
              _ = 2 * p m i * p m i := by ring
              _ ≤ 2 * (Finset.univ.fold max 0 (p m)) * p m i := by
                  have := hle_M m i
                  have := hp m i
                  nlinarith
        _ = 2 * (Finset.univ.fold max 0 (p m)) * ∑ i : Fin (n m), p m i := by
            rw [← Finset.mul_sum]
    have hlog_lim : Tendsto (fun m ↦ ∑ i : Fin (n m), log (1 - p m i)) atTop (𝓝 (-Λ)) := by
      have := hlog_err.add hsum.neg
      simpa [add_sub_cancel_right] using this
    refine ((continuous_exp.tendsto (-Λ)).comp hlog_lim).congr' ?_
    filter_upwards [hsmall] with m hm
    dsimp only [Function.comp_def]
    rw [exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ exp_log (by linarith [hle_M m i])
  -- 2. Odds weights `w m i = if max ≤ 1/2 then p m i / (1 - p m i) else 0`.
  let w : ∀ m, Fin (n m) → ℝ := fun m i ↦
    if Finset.univ.fold max 0 (p m) ≤ 1 / 2 then p m i / (1 - p m i) else 0
  have hw_nn : ∀ m i, 0 ≤ w m i := by
    intro m i
    dsimp only [w]
    split_ifs with hm
    · exact div_nonneg (hp m i) (by linarith [hle_M m i])
    · exact le_rfl
  have hw_sum : Tendsto (fun m ↦ ∑ i : Fin (n m), w m i) atTop (𝓝 Λ) := by
    have hhi : Tendsto (fun m ↦ (∑ i : Fin (n m), p m i) / (1 - Finset.univ.fold max 0 (p m)))
        atTop (𝓝 Λ) := by
      have hden : Tendsto (fun m ↦ 1 - Finset.univ.fold max 0 (p m)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hmax
      have hdiv := hsum.div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum hhi ?_ ?_
    · filter_upwards [hsmall] with m hm
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [w, hm, ↓reduceIte]
      have hpos : 0 < 1 - p m i := by linarith [hle_M m i]
      rw [le_div_iff₀ hpos]
      nlinarith [hp m i]
    · filter_upwards [hsmall] with m hm
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [w, hm, ↓reduceIte]
      exact div_le_div_of_nonneg_left (hp m i) (by linarith) (by linarith [hle_M m i])
  have hw_max : Tendsto (fun m ↦ Finset.univ.fold max 0 (w m)) atTop (𝓝 0) := by
    have hhi : Tendsto (fun m ↦ 2 * Finset.univ.fold max 0 (p m)) atTop (𝓝 0) := by
      simpa using hmax.const_mul 2
    refine squeeze_zero (fun m ↦ ((Finset.fold_max_le (b := 0)
      (c := Finset.univ.fold max 0 (w m))).1 le_rfl).1) ?_ hhi
    intro m
    rw [Finset.fold_max_le]
    refine ⟨by linarith [hM_nn m], fun i _ ↦ ?_⟩
    dsimp only [w]
    split_ifs with hm
    · have hpos : 0 < 1 - p m i := by linarith [hle_M m i]
      rw [div_le_iff₀ hpos]
      have h1 : 1 / 2 ≤ 1 - p m i := by linarith [hle_M m i]
      nlinarith [hle_M m i, hM_nn m]
    · linarith [hM_nn m]
  have he_lim := elemSymm_tendsto hw_nn hw_sum hw_max k
  have hmul : Tendsto (fun m ↦ (∏ i : Fin (n m), (1 - p m i)) * elemSymm (w m) k)
      atTop (𝓝 (exp (-Λ) * Λ ^ k / (k.factorial : ℝ))) := by
    simpa [mul_div_assoc] using hprod_lim.mul he_lim
  refine hmul.congr' ?_
  filter_upwards [hsmall] with m hm
  rw [poissonBinomialPMF, elemSymm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.prod_mul_prod_compl S, mul_comm (∏ i ∈ S, (1 - p m i)), mul_assoc,
    ← Finset.prod_mul_distrib, mul_comm (∏ i ∈ Sᶜ, (1 - p m i))]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [w, hm, ↓reduceIte]
  have hne : 1 - p m i ≠ 0 := by linarith [hle_M m i]
  field_simp [hne]

/-- Discrete-to-Poisson limit for Kolmogorov's time-step nucleation model:
along any sequence of tagged partitions of `[0, t]` with mesh tending to `0`, the
Poisson-binomial probability of `k` nucleation events converges to `(Po(r)).real {k}`
where `r = ∫₀ᵗ α(s) V'(s) ds`. -/
theorem discrete_nucleation_tendsto_poisson {t : ℝ} (ht : 0 ≤ t) {α V' : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 t)) (hV' : ContinuousOn V' (Icc 0 t))
    (hα_nn : ∀ s ∈ Icc 0 t, 0 ≤ α s) (hV'_nn : ∀ s ∈ Icc 0 t, 0 ≤ V' s)
    {n : ℕ → ℕ} (P : ∀ m, TaggedPartition t (n m))
    (hmesh : Tendsto (fun m ↦ (P m).mesh) atTop (𝓝 0))
    {r : ℝ≥0} (hr : (r : ℝ) = ∫ s in (0 : ℝ)..t, α s * V' s) (k : ℕ) :
    Tendsto
      (fun m ↦ poissonBinomialPMF
        (fun i : Fin (n m) ↦ α ((P m).tag i) * V' ((P m).tag i) * (P m).step i) k)
      atTop (𝓝 ((Po(r)).real {k})) := by
  rw [poissonMeasure_real_singleton, hr]
  have hf : ContinuousOn (fun s ↦ α s * V' s) (Icc 0 t) := hα.mul hV'
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  set M := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hp_nn : ∀ m (i : Fin (n m)), 0 ≤ α ((P m).tag i) * V' ((P m).tag i) * (P m).step i :=
    fun m i ↦ mul_nonneg (mul_nonneg (hα_nn _ ((P m).tag_mem_Icc i))
      (hV'_nn _ ((P m).tag_mem_Icc i))) ((P m).step_nonneg i)
  have hsum : Tendsto
      (fun m ↦ ∑ i : Fin (n m), α ((P m).tag i) * V' ((P m).tag i) * (P m).step i)
      atTop (𝓝 (∫ s in (0 : ℝ)..t, α s * V' s)) :=
    riemannSum_tendsto_integral ht hf P hmesh
  have hmax : Tendsto
      (fun m ↦ Finset.univ.fold max 0
        (fun i : Fin (n m) ↦ α ((P m).tag i) * V' ((P m).tag i) * (P m).step i))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ ((Finset.fold_max_le (b := 0)
      (c := Finset.univ.fold max 0
        (fun i : Fin (n m) ↦ α ((P m).tag i) * V' ((P m).tag i) * (P m).step i))).1 le_rfl).1)
      (fun m ↦ ?_) (by simpa using hmesh.const_mul M)
    rw [Finset.fold_max_le]
    refine ⟨mul_nonneg hM_nn (P m).mesh_nonneg, fun i _ ↦ ?_⟩
    have hfi : α ((P m).tag i) * V' ((P m).tag i) ≤ M := by
      have h1 : |α ((P m).tag i) * V' ((P m).tag i)| ≤ M₀ := by
        simpa [Real.norm_eq_abs] using hM₀ _ ((P m).tag_mem_Icc i)
      exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
    exact mul_le_mul hfi ((P m).step_le_mesh i) ((P m).step_nonneg i) hM_nn
  exact poissonBinomialPMF_tendsto_poisson hp_nn hsum hmax k

/-! ### Explicit space-time Poisson nucleation process of §1 -/

section PoissonPointProcess

variable {E : Type*} [MeasurableSpace E] [Nonempty E]

/-- Normalized probability measure associated with a finite intensity measure `Λ` on a nonempty
space `E` (falling back to a Dirac mass when `Λ = 0`, where the total count is `0` a.s.). -/
noncomputable def normalizedIntensity (Λ : Measure E) : Measure E :=
  if Λ univ = 0 then Measure.dirac (Classical.arbitrary E) else (Λ univ)⁻¹ • Λ

instance isProbabilityMeasure_normalizedIntensity (Λ : Measure E) [IsFiniteMeasure Λ] :
    IsProbabilityMeasure (normalizedIntensity Λ) := by
  unfold normalizedIntensity
  split_ifs with h0
  · infer_instance
  · constructor
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top Λ univ)]

lemma mul_normalizedIntensity_real (Λ : Measure E) [IsFiniteMeasure Λ] (A : Set E) :
    Λ.real univ * (normalizedIntensity Λ).real A = Λ.real A := by
  unfold normalizedIntensity
  split_ifs with h0
  · have hA0 : Λ A = 0 := measure_mono_null (subset_univ A) h0
    simp [measureReal_def, h0, hA0]
  · rw [measureReal_def, measureReal_def, measureReal_def, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    have hpos : (Λ univ).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top Λ univ⟩
    field_simp [hpos]

/-- Explicit probability measure for a Poisson point process with finite intensity `Λ` on `E`:
sample the total number of points `N ~ Po(Λ(E))` and, independently, an i.i.d. sequence of
locations `X₀, X₁, ...` drawn from `normalizedIntensity Λ`. -/
noncomputable def poissonPointProcessMeasure (Λ : Measure E) : Measure (ℕ × (ℕ → E)) :=
  (Po(Real.toNNReal (Λ.real univ))).prod
    (Measure.infinitePi (fun _ : ℕ ↦ normalizedIntensity Λ))

instance isProbabilityMeasure_poissonPointProcessMeasure (Λ : Measure E) [IsFiniteMeasure Λ] :
    IsProbabilityMeasure (poissonPointProcessMeasure Λ) := by
  unfold poissonPointProcessMeasure
  infer_instance

/-- Number of points of the configuration `ω = (N, X)` falling inside `A ⊆ E`. -/
noncomputable def pointCount (A : Set E) (ω : ℕ × (ℕ → E)) : ℕ := by
  classical
  exact ∑ j ∈ Finset.range ω.1, if ω.2 j ∈ A then 1 else 0

omit [MeasurableSpace E] [Nonempty E] in
lemma pointCount_empty (ω : ℕ × (ℕ → E)) : pointCount (∅ : Set E) ω = 0 := by
  classical
  simp [pointCount]

omit [Nonempty E] in
lemma measurable_pointCount {A : Set E} (hA : MeasurableSet A) :
    Measurable (pointCount A) := by
  classical
  have hslice : ∀ n : ℕ,
      Measurable (fun x : ℕ → E ↦ ∑ j ∈ Finset.range n, if x j ∈ A then 1 else 0) :=
    fun n ↦ Finset.measurable_sum (Finset.range n) fun j _ ↦
      Measurable.ite (hA.preimage (measurable_pi_apply j)) measurable_const measurable_const
  have hsing : ∀ k : ℕ, MeasurableSet (pointCount A ⁻¹' {k}) := by
    intro k
    have hpre : pointCount A ⁻¹' {k} =
        ⋃ n : ℕ, ({n} : Set ℕ) ×ˢ
          {x : ℕ → E | (∑ j ∈ Finset.range n, if x j ∈ A then 1 else 0) = k} := by
      ext ⟨n, x⟩
      simp [pointCount]
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      (measurableSet_singleton n).prod ((hslice n) (measurableSet_singleton k))
  intro s _
  rw [← Set.biUnion_of_singleton s, preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ hsing k

omit [Nonempty E] in
/-- Multinomial distribution of `(pointCount A, pointCount B)` conditioned on `N = n` points
for disjoint measurable sets `A, B ⊆ E`. -/
private lemma infinitePi_pointCount_joint {ν : Measure E} [IsProbabilityMeasure ν]
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    (n j k : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ ν)
      {x : ℕ → E | pointCount A (n, x) = j ∧ pointCount B (n, x) = k} =
      if j + k ≤ n then
        ((n.choose j * (n - j).choose k : ℕ) : ENNReal) *
          (ν A ^ j * ν B ^ k * ν (A ∪ B)ᶜ ^ (n - j - k))
      else 0 := by
  classical
  set μ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hcardA : ∀ x : ℕ → E, pointCount A (n, x) =
      ((Finset.range n).filter (fun i ↦ x i ∈ A)).card := fun x ↦ by
    rw [pointCount, Finset.card_filter]
  have hcardB : ∀ x : ℕ → E, pointCount B (n, x) =
      ((Finset.range n).filter (fun i ↦ x i ∈ B)).card := fun x ↦ by
    rw [pointCount, Finset.card_filter]
  let Pairs : Finset (Σ _ : Finset ℕ, Finset ℕ) :=
    ((Finset.range n).powersetCard j).sigma fun S ↦ ((Finset.range n) \ S).powersetCard k
  let Box : (Σ _ : Finset ℕ, Finset ℕ) → Set (ℕ → E) := fun p ↦
    Set.pi (Finset.range n) fun i ↦ if i ∈ p.1 then A else if i ∈ p.2 then B else (A ∪ B)ᶜ
  have hset : {x : ℕ → E | pointCount A (n, x) = j ∧ pointCount B (n, x) = k} =
      ⋃ p ∈ Pairs, Box p := by
    ext x
    simp only [mem_ofPred_eq, hcardA, hcardB, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hAj, hBk⟩
      set S := (Finset.range n).filter (fun i ↦ x i ∈ A)
      set T := (Finset.range n).filter (fun i ↦ x i ∈ B)
      have hST_sub : T ⊆ Finset.range n \ S := by
        intro i hi
        simp only [T, S, Finset.mem_sdiff, Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, fun h ↦ Set.disjoint_left.1 hAB h.2 hi.2⟩
      refine ⟨⟨S, T⟩, ?_, ?_⟩
      · simp only [Pairs, Finset.mem_sigma, Finset.mem_powersetCard]
        exact ⟨⟨Finset.filter_subset _ _, hAj⟩, ⟨hST_sub, hBk⟩⟩
      · intro i hi
        have hi' : i ∈ Finset.range n := Finset.mem_coe.1 hi
        by_cases hxA : x i ∈ A
        · have hiS : i ∈ S := Finset.mem_filter.2 ⟨hi', hxA⟩
          simp [hiS, hxA]
        · have hiS : i ∉ S := fun h ↦ hxA (Finset.mem_filter.1 h).2
          by_cases hxB : x i ∈ B
          · have hiT : i ∈ T := Finset.mem_filter.2 ⟨hi', hxB⟩
            simp [hiS, hiT, hxB]
          · have hiT : i ∉ T := fun h ↦ hxB (Finset.mem_filter.1 h).2
            simp [hiS, hiT, hxA, hxB]
    · rintro ⟨⟨S, T⟩, hp, hx⟩
      simp only [Pairs, Finset.mem_sigma, Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨hS_sub, hS_card⟩, ⟨hT_sub, hT_card⟩⟩
      have hS_eq : (Finset.range n).filter (fun i ↦ x i ∈ A) = S := by
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hi, hxA⟩
          have hxi := hx i hi
          by_contra hiS
          simp only [hiS, ↓reduceIte] at hxi
          by_cases hiT : i ∈ T
          · simp only [hiT, ↓reduceIte] at hxi
            exact Set.disjoint_left.1 hAB hxA hxi
          · simp only [hiT, ↓reduceIte, mem_compl_iff, mem_union, not_or] at hxi
            exact hxi.1 hxA
        · intro hiS
          have hi : i ∈ Finset.range n := hS_sub hiS
          have hxi := hx i hi
          simp only [hiS, ↓reduceIte] at hxi
          exact ⟨hi, hxi⟩
      have hT_eq : (Finset.range n).filter (fun i ↦ x i ∈ B) = T := by
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hi, hxB⟩
          have hxi := hx i hi
          by_cases hiS : i ∈ S
          · simp only [hiS, ↓reduceIte] at hxi
            exact False.elim (Set.disjoint_left.1 hAB hxi hxB)
          · simp only [hiS, ↓reduceIte] at hxi
            by_contra hiT
            simp only [hiT, ↓reduceIte, mem_compl_iff, mem_union, not_or] at hxi
            exact hxi.2 hxB
        · intro hiT
          have hi_sdiff := hT_sub hiT
          have hi : i ∈ Finset.range n := (Finset.mem_sdiff.1 hi_sdiff).1
          have hiS : i ∉ S := (Finset.mem_sdiff.1 hi_sdiff).2
          have hxi := hx i hi
          simp only [hiS, ↓reduceIte, hiT] at hxi
          exact ⟨hi, hxi⟩
      rw [hS_eq, hT_eq]
      exact ⟨hS_card, hT_card⟩
  have hdisj : Set.PairwiseDisjoint (Pairs : Set (Σ _ : Finset ℕ, Finset ℕ)) Box := by
    rintro ⟨S₁, T₁⟩ hp₁ ⟨S₂, T₂⟩ hp₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    simp only [Pairs, Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard] at hp₁ hp₂
    have hS : S₁ = S₂ := by
      ext i
      constructor
      · intro hi₁
        have hi := hp₁.1.1 hi₁
        have h1 := hx₁ i hi; simp only [hi₁, ↓reduceIte] at h1
        have h2 := hx₂ i hi
        by_contra hi₂
        simp only [hi₂, ↓reduceIte] at h2
        by_cases hiT₂ : i ∈ T₂
        · simp only [hiT₂, ↓reduceIte] at h2
          exact Set.disjoint_left.1 hAB h1 h2
        · simp only [hiT₂, ↓reduceIte, mem_compl_iff, mem_union, not_or] at h2
          exact h2.1 h1
      · intro hi₂
        have hi := hp₂.1.1 hi₂
        have h2 := hx₂ i hi; simp only [hi₂, ↓reduceIte] at h2
        have h1 := hx₁ i hi
        by_contra hi₁
        simp only [hi₁, ↓reduceIte] at h1
        by_cases hiT₁ : i ∈ T₁
        · simp only [hiT₁, ↓reduceIte] at h1
          exact Set.disjoint_left.1 hAB h2 h1
        · simp only [hiT₁, ↓reduceIte, mem_compl_iff, mem_union, not_or] at h1
          exact h1.1 h2
    have hT : T₁ = T₂ := by
      ext i
      constructor
      · intro hi₁
        have hi_sd := hp₁.2.1 hi₁
        have hi := (Finset.mem_sdiff.1 hi_sd).1
        have hiS₁ := (Finset.mem_sdiff.1 hi_sd).2
        have h1 := hx₁ i hi; simp only [hiS₁, ↓reduceIte, hi₁] at h1
        have h2 := hx₂ i hi; simp only [← hS, hiS₁, ↓reduceIte] at h2
        by_contra hi₂
        simp only [hi₂, ↓reduceIte, mem_compl_iff, mem_union, not_or] at h2
        exact h2.2 h1
      · intro hi₂
        have hi_sd := hp₂.2.1 hi₂
        have hi := (Finset.mem_sdiff.1 hi_sd).1
        have hiS₂ := (Finset.mem_sdiff.1 hi_sd).2
        have h2 := hx₂ i hi; simp only [hiS₂, ↓reduceIte, hi₂] at h2
        have h1 := hx₁ i hi; simp only [hS, hiS₂, ↓reduceIte] at h1
        by_contra hi₁
        simp only [hi₁, ↓reduceIte, mem_compl_iff, mem_union, not_or] at h1
        exact h1.2 h2
    cases hS; cases hT; rfl
  have hm : ∀ p ∈ Pairs, MeasurableSet (Box p) := fun p _ ↦
    MeasurableSet.pi (Finset.range n).countable_toSet fun i _ ↦ by
      split_ifs
      · exact hA
      · exact hB
      · exact (hA.union hB).compl
  rw [hset, measure_biUnion_finset hdisj hm]
  have hbox_meas : ∀ p ∈ Pairs, μ (Box p) = ν A ^ j * ν B ^ k * ν (A ∪ B)ᶜ ^ (n - j - k) := by
    rintro ⟨S, T⟩ hp
    simp only [Pairs, Finset.mem_sigma, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨hS_sub, hS_card⟩, ⟨hT_sub, hT_card⟩⟩
    rw [Measure.infinitePi_pi _ fun i _ ↦ by
      split_ifs
      · exact hA
      · exact hB
      · exact (hA.union hB).compl]
    have h1 : Finset.range n = S ∪ (Finset.range n \ S) :=
      (Finset.union_sdiff_of_subset hS_sub).symm
    have h2 : Finset.range n \ S = T ∪ ((Finset.range n \ S) \ T) :=
      (Finset.union_sdiff_of_subset hT_sub).symm
    have hd1 : Disjoint S (Finset.range n \ S) := Finset.disjoint_sdiff
    have hd2 : Disjoint T ((Finset.range n \ S) \ T) := Finset.disjoint_sdiff
    rw [h1, Finset.prod_union hd1, h2, Finset.prod_union hd2, ← mul_assoc]
    have hpS : ∏ i ∈ S, ν (if i ∈ S then A else if i ∈ T then B else (A ∪ B)ᶜ) = ν A ^ j := by
      have : ∀ i ∈ S, ν (if i ∈ S then A else if i ∈ T then B else (A ∪ B)ᶜ) = ν A :=
        fun i hi ↦ by simp [hi]
      rw [Finset.prod_congr rfl this, Finset.prod_const, hS_card]
    have hpT : ∏ i ∈ T, ν (if i ∈ S then A else if i ∈ T then B else (A ∪ B)ᶜ) = ν B ^ k := by
      have : ∀ i ∈ T, ν (if i ∈ S then A else if i ∈ T then B else (A ∪ B)ᶜ) = ν B := by
        intro i hi
        have hiS : i ∉ S := (Finset.mem_sdiff.1 (hT_sub hi)).2
        simp [hiS, hi]
      rw [Finset.prod_congr rfl this, Finset.prod_const, hT_card]
    have hpC : ∏ i ∈ (Finset.range n \ S) \ T,
        ν (if i ∈ S then A else if i ∈ T then B else (A ∪ B)ᶜ) = ν (A ∪ B)ᶜ ^ (n - j - k) := by
      have : ∀ i ∈ (Finset.range n \ S) \ T,
          ν (if i ∈ S then A else if i ∈ T then B else (A ∪ B)ᶜ) = ν (A ∪ B)ᶜ := by
        intro i hi
        have hiT : i ∉ T := (Finset.mem_sdiff.1 hi).2
        have hiS : i ∉ S := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hi).1).2
        simp [hiS, hiT]
      rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_sdiff, Finset.card_sdiff,
        Finset.inter_eq_left.2 hT_sub, Finset.inter_eq_left.2 hS_sub,
        Finset.card_range, hS_card, hT_card]
    rw [hpS, hpT, hpC]
  rw [Finset.sum_congr rfl hbox_meas, Finset.sum_const, nsmul_eq_mul]
  have hcard_pairs : Pairs.card = n.choose j * (n - j).choose k := by
    simp only [Pairs, Finset.card_sigma]
    have hinner : ∀ S ∈ (Finset.range n).powersetCard j,
        (((Finset.range n) \ S).powersetCard k).card = (n - j).choose k := by
      intro S hS
      rw [Finset.card_powersetCard, Finset.card_sdiff,
        Finset.inter_eq_left.2 (Finset.mem_powersetCard.1 hS).1,
        Finset.card_range, (Finset.mem_powersetCard.1 hS).2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_range, smul_eq_mul]
  rw [hcard_pairs]
  split_ifs with hle
  · rfl
  · have hzero : n.choose j * (n - j).choose k = 0 := by
      by_cases hjn : j ≤ n
      · have hlt : n - j < k := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
      · have hlt : n < j := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
    simp [hzero]

/-- Algebraic identity behind Poisson thinning: multiplying the Poisson(`r`) probability of
`m + j + k` points by the trinomial probability of `(j, k, m)` points in `(A, B, (A ∪ B)ᶜ)`
factors into the product of three independent Poisson probabilities with means `a, b, c`. -/
private lemma poisson_multinomial_term {r a b c p q s : ℝ} (hdecomp : r = a + b + c)
    (ha : r * p = a) (hb : r * q = b) (hc : r * s = c) (j k m : ℕ) :
    exp (-r) * r ^ (m + (j + k)) / ((m + (j + k)).factorial : ℝ) *
        ((((m + (j + k)).choose j * (m + k).choose k : ℕ) : ℝ) * (p ^ j * q ^ k * s ^ m)) =
      (exp (-a) * a ^ j / (j.factorial : ℝ)) *
        (exp (-b) * b ^ k / (k.factorial : ℝ)) *
        (exp (-c) * c ^ m / (m.factorial : ℝ)) := by
  have hcomb_nat :
      ((m + (j + k)).choose j * (m + k).choose k) *
        (j.factorial * k.factorial * m.factorial) = (m + (j + k)).factorial := by
    have h1 : (m + (j + k)).choose j * j.factorial * (m + k).factorial =
        (m + (j + k)).factorial := by
      simpa [show m + (j + k) - j = m + k by omega] using
        Nat.choose_mul_factorial_mul_factorial (show j ≤ m + (j + k) by omega)
    have h2 : (m + k).choose k * k.factorial * m.factorial = (m + k).factorial := by
      simpa [show m + k - k = m by omega] using
        Nat.choose_mul_factorial_mul_factorial (show k ≤ m + k by omega)
    calc
      ((m + (j + k)).choose j * (m + k).choose k) * (j.factorial * k.factorial * m.factorial)
        = (m + (j + k)).choose j * j.factorial *
            ((m + k).choose k * k.factorial * m.factorial) := by ring
      _ = (m + (j + k)).choose j * j.factorial * (m + k).factorial := by rw [h2]
      _ = (m + (j + k)).factorial := h1
  have hcomb : (((m + (j + k)).choose j * (m + k).choose k : ℕ) : ℝ) /
      ((m + (j + k)).factorial : ℝ) =
      1 / ((j.factorial : ℝ) * (k.factorial : ℝ) * (m.factorial : ℝ)) := by
    have hcast : (((m + (j + k)).choose j * (m + k).choose k : ℕ) : ℝ) *
        ((j.factorial : ℝ) * (k.factorial : ℝ) * (m.factorial : ℝ)) =
        ((m + (j + k)).factorial : ℝ) := by exact_mod_cast hcomb_nat
    have hf1 : ((m + (j + k)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hf2 : (j.factorial : ℝ) * (k.factorial : ℝ) * (m.factorial : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hf1 hf2, one_mul, hcast]
  have hexp : exp (-r) = exp (-a) * exp (-b) * exp (-c) := by
    rw [hdecomp, ← exp_add, ← exp_add]; congr 1; ring
  have hpow : r ^ (m + (j + k)) * (p ^ j * q ^ k * s ^ m) = a ^ j * b ^ k * c ^ m := by
    rw [pow_add, pow_add, ← ha, ← hb, ← hc, mul_pow, mul_pow, mul_pow]
    ring
  calc
    exp (-r) * r ^ (m + (j + k)) / ((m + (j + k)).factorial : ℝ) *
        ((((m + (j + k)).choose j * (m + k).choose k : ℕ) : ℝ) * (p ^ j * q ^ k * s ^ m))
      = exp (-r) *
          ((((m + (j + k)).choose j * (m + k).choose k : ℕ) : ℝ) /
            ((m + (j + k)).factorial : ℝ)) *
          (r ^ (m + (j + k)) * (p ^ j * q ^ k * s ^ m)) := by ring
    _ = (exp (-a) * exp (-b) * exp (-c)) *
          (1 / ((j.factorial : ℝ) * (k.factorial : ℝ) * (m.factorial : ℝ))) *
          (a ^ j * b ^ k * c ^ m) := by rw [hexp, hcomb, hpow]
    _ = (exp (-a) * a ^ j / (j.factorial : ℝ)) *
          (exp (-b) * b ^ k / (k.factorial : ℝ)) *
          (exp (-c) * c ^ m / (m.factorial : ℝ)) := by ring

/-- Joint probability mass of `(pointCount A, pointCount B)` under `poissonPointProcessMeasure Λ`
for disjoint measurable sets `A, B ⊆ E`: it factors into the product of the two Poisson laws
`Po(Λ(A))` and `Po(Λ(B))`. -/
private lemma poissonPointProcess_joint_singleton (Λ : Measure E) [IsFiniteMeasure Λ]
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) (j k : ℕ) :
    poissonPointProcessMeasure Λ {ω | pointCount A ω = j ∧ pointCount B ω = k} =
      (Po(Real.toNNReal (Λ.real A))) {j} *
        (Po(Real.toNNReal (Λ.real B))) {k} := by
  set r : ℝ≥0 := Real.toNNReal (Λ.real univ)
  have hr_coe : (r : ℝ) = Λ.real univ := Real.coe_toNNReal _ measureReal_nonneg
  set ν := normalizedIntensity Λ
  have hmeas_evt : MeasurableSet {ω : ℕ × (ℕ → E) | pointCount A ω = j ∧ pointCount B ω = k} :=
    ((measurable_pointCount hA) (measurableSet_singleton j)).inter
      ((measurable_pointCount hB) (measurableSet_singleton k))
  rw [poissonPointProcessMeasure, Measure.prod_apply hmeas_evt]
  have hslice : ∀ n : ℕ,
      Prod.mk n ⁻¹' {ω : ℕ × (ℕ → E) | pointCount A ω = j ∧ pointCount B ω = k} =
        {x : ℕ → E | pointCount A (n, x) = j ∧ pointCount B (n, x) = k} := fun _ ↦ rfl
  simp_rw [hslice, infinitePi_pointCount_joint hA hB hAB]
  rw [lintegral_countable']
  let F : ℕ → ENNReal := fun n ↦
    ENNReal.ofReal (exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) *
      (if j + k ≤ n then
        ((n.choose j * (n - j).choose k : ℕ) : ENNReal) *
          (ν A ^ j * ν B ^ k * ν (A ∪ B)ᶜ ^ (n - j - k))
      else 0)
  have hcomm : (∑' n : ℕ,
      (if j + k ≤ n then
        ((n.choose j * (n - j).choose k : ℕ) : ENNReal) *
          (ν A ^ j * ν B ^ k * ν (A ∪ B)ᶜ ^ (n - j - k))
      else 0) * (Po(Real.toNNReal (Λ.real univ))) {n}) = ∑' n : ℕ, F n :=
    tsum_congr fun n ↦ by dsimp only [F]; rw [mul_comm, poissonMeasure_singleton]
  rw [hcomm]
  have hshift : (∑' m : ℕ, F (m + (j + k))) = ∑' n : ℕ, F n := by
    refine Function.Injective.tsum_eq (add_left_injective (j + k)) fun n hn ↦ ?_
    have hle : j + k ≤ n := by
      by_contra hlt
      exact hn (by simp [F, hlt])
    exact ⟨n - (j + k), Nat.sub_add_cancel hle⟩
  rw [← hshift]
  set a : ℝ := Λ.real A
  set b : ℝ := Λ.real B
  set c : ℝ := Λ.real (A ∪ B)ᶜ
  have hdecomp : (r : ℝ) = a + b + c := by
    have h1 : Λ.real univ = Λ.real (A ∪ B) + Λ.real (A ∪ B)ᶜ := by
      have := measureReal_add_measureReal_compl (μ := Λ) (hA.union hB)
      linarith
    have h2 : Λ.real (A ∪ B) = Λ.real A + Λ.real B := measureReal_union hAB hB
    rw [hr_coe]
    change Λ.real univ = Λ.real A + Λ.real B + Λ.real (A ∪ B)ᶜ
    linarith
  have ha_eq : (r : ℝ) * ν.real A = a := by rw [hr_coe]; exact mul_normalizedIntensity_real Λ A
  have hb_eq : (r : ℝ) * ν.real B = b := by rw [hr_coe]; exact mul_normalizedIntensity_real Λ B
  have hc_eq : (r : ℝ) * ν.real (A ∪ B)ᶜ = c := by
    rw [hr_coe]; exact mul_normalizedIntensity_real Λ (A ∪ B)ᶜ
  have hνA : ν A = ENNReal.ofReal (ν.real A) := (ENNReal.ofReal_toReal (measure_ne_top ν A)).symm
  have hνB : ν B = ENNReal.ofReal (ν.real B) := (ENNReal.ofReal_toReal (measure_ne_top ν B)).symm
  have hνC : ν (A ∪ B)ᶜ = ENNReal.ofReal (ν.real (A ∪ B)ᶜ) :=
    (ENNReal.ofReal_toReal (measure_ne_top ν (A ∪ B)ᶜ)).symm
  have hterm : ∀ m : ℕ, F (m + (j + k)) =
      (ENNReal.ofReal (exp (-a) * a ^ j / (j.factorial : ℝ)) *
        ENNReal.ofReal (exp (-b) * b ^ k / (k.factorial : ℝ))) *
        ENNReal.ofReal (exp (-c) * c ^ m / (m.factorial : ℝ)) := by
    intro m
    dsimp only [F]
    have hle : j + k ≤ m + (j + k) := Nat.le_add_left _ _
    have hsub1 : m + (j + k) - j = m + k := by omega
    simp only [hle, ↓reduceIte]
    rw [hsub1, Nat.add_sub_cancel, hνA, hνB, hνC,
      ← ENNReal.ofReal_pow measureReal_nonneg,
      ← ENNReal.ofReal_pow measureReal_nonneg,
      ← ENNReal.ofReal_pow measureReal_nonneg,
      ← ENNReal.ofReal_natCast]
    have hnn1 : 0 ≤ (ν.real A) ^ j := pow_nonneg measureReal_nonneg j
    have hnn2 : 0 ≤ (ν.real A) ^ j * (ν.real B) ^ k :=
      mul_nonneg hnn1 (pow_nonneg measureReal_nonneg k)
    have hnn3 : 0 ≤ (((m + (j + k)).choose j * (m + k).choose k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hnn4 : 0 ≤ exp (-(r : ℝ)) * (r : ℝ) ^ (m + (j + k)) / ((m + (j + k)).factorial : ℝ) := by
      positivity
    have hnnA : 0 ≤ exp (-a) * a ^ j / (j.factorial : ℝ) := by
      have : 0 ≤ a := measureReal_nonneg; positivity
    have hnnB : 0 ≤ exp (-b) * b ^ k / (k.factorial : ℝ) := by
      have : 0 ≤ b := measureReal_nonneg; positivity
    rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hnn2, ← ENNReal.ofReal_mul hnn3,
      ← ENNReal.ofReal_mul hnn4, ← ENNReal.ofReal_mul hnnA,
      ← ENNReal.ofReal_mul (mul_nonneg hnnA hnnB),
      poisson_multinomial_term hdecomp ha_eq hb_eq hc_eq j k m]
  rw [tsum_congr hterm, ENNReal.tsum_mul_left]
  have hsum_one : ∑' m : ℕ, ENNReal.ofReal (exp (-c) * c ^ m / (m.factorial : ℝ)) = 1 := by
    have h1 : (∫⁻ _ : ℕ, (1 : ENNReal) ∂Po(Real.toNNReal c)) = 1 := by simp
    rw [lintegral_countable'] at h1
    simpa [poissonMeasure_singleton, Real.coe_toNNReal c measureReal_nonneg] using h1
  rw [hsum_one, mul_one, poissonMeasure_singleton, poissonMeasure_singleton,
    Real.coe_toNNReal _ measureReal_nonneg, Real.coe_toNNReal _ measureReal_nonneg]

/-- In the explicit Poisson point process with finite intensity `Λ`, the point count in any
measurable set `A` has law `Po(Λ(A))`. -/
theorem pointCount_hasLaw_poisson (Λ : Measure E) [IsFiniteMeasure Λ]
    {A : Set E} (hA : MeasurableSet A) :
    HasLaw (pointCount A) Po(Real.toNNReal (Λ.real A)) (poissonPointProcessMeasure Λ) := by
  refine ⟨(measurable_pointCount hA).aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [Measure.map_apply (measurable_pointCount hA) (measurableSet_singleton j)]
  have heq : pointCount A ⁻¹' {j} =
      {ω : ℕ × (ℕ → E) | pointCount A ω = j ∧ pointCount ∅ ω = 0} := by
    ext ω
    simp [pointCount_empty]
  rw [heq, poissonPointProcess_joint_singleton Λ hA MeasurableSet.empty (Set.disjoint_empty A) j 0]
  simp [poissonMeasure_singleton]

/-- In the explicit Poisson point process with finite intensity `Λ`, point counts in disjoint
measurable sets `A, B ⊆ E` are independent. -/
theorem pointCount_indepFun_of_disjoint (Λ : Measure E) [IsFiniteMeasure Λ]
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    IndepFun (pointCount A) (pointCount B) (poissonPointProcessMeasure Λ) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pointCount hA).aemeasurable
    (measurable_pointCount hB).aemeasurable]
  refine Measure.ext_of_singleton fun p ↦ ?_
  rcases p with ⟨j, k⟩
  have hpair : ({(j, k)} : Set (ℕ × ℕ)) = ({j} : Set ℕ) ×ˢ ({k} : Set ℕ) := by
    ext ⟨x, y⟩; simp
  have hpre : (fun ω ↦ (pointCount A ω, pointCount B ω)) ⁻¹' {(j, k)} =
      {ω | pointCount A ω = j ∧ pointCount B ω = k} := by
    ext ω; simp
  rw [Measure.map_apply ((measurable_pointCount hA).prodMk (measurable_pointCount hB))
      (measurableSet_singleton (j, k)),
    hpre, hpair, Measure.prod_prod,
    (pointCount_hasLaw_poisson Λ hA).map_eq,
    (pointCount_hasLaw_poisson Λ hB).map_eq]
  exact poissonPointProcess_joint_singleton Λ hA hB hAB j k

end PoissonPointProcess

/-! ### Infinitesimal assumptions of §1 for Poisson counts -/

/-- Infinitesimal assumption of §1 (one centre): for `X ~ Po(r)`,
`|P(X = 1) - r| ≤ r²`, i.e. `P(X = 1) = r + O(r²)`. -/
theorem poisson_infinitesimal_one {X : Ω' → ℕ} {r : ℝ≥0} (hX : HasLaw X Po(r) P) :
    |P.real {ω | X ω = 1} - (r : ℝ)| ≤ (r : ℝ) ^ 2 := by
  have hm : P.real {ω | X ω = 1} = exp (-(r : ℝ)) * (r : ℝ) := by
    have h1 : P.real (X ⁻¹' {1}) = (P.map X).real {1} := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton 1)]
    rw [show {ω | X ω = 1} = X ⁻¹' {1} from rfl, h1, hX.map_eq, poissonMeasure_real_singleton]
    simp
  rw [hm]
  have hr : 0 ≤ (r : ℝ) := r.coe_nonneg
  have hlow : 1 - (r : ℝ) ≤ exp (-(r : ℝ)) := by linarith [add_one_le_exp (-(r : ℝ))]
  have hhi : exp (-(r : ℝ)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 hr)
  rw [abs_le]
  constructor <;> nlinarith

/-- Infinitesimal assumption of §1 (more than one centre): for `X ~ Po(r)`,
`P(X ≥ 2) ≤ r² / 2`, i.e. `P(X ≥ 2) = o(r)` as `r → 0`. -/
theorem poisson_infinitesimal_ge_two [IsProbabilityMeasure P] {X : Ω' → ℕ} {r : ℝ≥0}
    (hX : HasLaw X Po(r) P) :
    P.real {ω | 2 ≤ X ω} ≤ (r : ℝ) ^ 2 / 2 := by
  have hm : P.real {ω | 2 ≤ X ω} = (Po(r)).real (Ici 2) := by
    have h1 : P.real (X ⁻¹' Ici 2) = (P.map X).real (Ici 2) := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici]
    rw [show {ω | 2 ≤ X ω} = X ⁻¹' Ici 2 from rfl, h1, hX.map_eq]
  rw [hm]
  have hcompl : (Ici (2 : ℕ)) = ({0} ∪ {1} : Set ℕ)ᶜ := by
    ext n; simp only [mem_Ici, mem_compl_iff, mem_union, mem_singleton_iff]; omega
  rw [hcompl,
    probReal_compl_eq_one_sub ((measurableSet_singleton 0).union (measurableSet_singleton 1)),
    measureReal_union (Set.disjoint_singleton.2 (by norm_num)) (measurableSet_singleton 1),
    poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one]
  -- Show `1 - (exp (-x) + exp (-x) * x) ≤ x^2 / 2` for `x ≥ 0` via the derivative of
  -- `g(x) = 1 - (1 + x) exp(-x) - x^2 / 2`, which satisfies `g(0) = 0` and `g'(x) ≤ 0`.
  let g : ℝ → ℝ := fun x ↦ 1 - (1 + x) * exp (-x) - x ^ 2 / 2
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (x * (exp (-x) - 1)) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun y : ℝ ↦ exp (-y)) (-exp (-x)) x := by
      have hc := (hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      simpa [Function.comp_def] using hc
    have h3 : HasDerivAt (fun y : ℝ ↦ (1 + y) * exp (-y))
        (1 * exp (-x) + (1 + x) * (-exp (-x))) x := h1.mul h2
    have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) ((2 * x ^ 1) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    have h5 := ((hasDerivAt_const x (1 : ℝ)).sub h3).sub h4
    convert h5 using 1
    ring
  have hanti : AntitoneOn g (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hg_deriv x).deriv]
        have hx0 : 0 ≤ x := (interior_subset hx)
        have hexp : exp (-x) - 1 ≤ 0 := by linarith [exp_le_one_iff.2 (neg_nonpos.2 hx0)]
        exact mul_nonpos_of_nonneg_of_nonpos hx0 hexp)
  have hle : g (r : ℝ) ≤ g 0 := hanti (by simp) r.coe_nonneg r.coe_nonneg
  simp only [g, neg_zero, exp_zero, add_zero, mul_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hle
  linarith

/-! ### 3D space-time backward crystallization cone and derivation of `uncrystallized_prob` -/

/-- The backward crystallization cone in space-time `ℝ × ℝ³` of a point `P` at time `t`:
a centre born at `(t', x)` with `0 ≤ t' ≤ t` reaches `P` by time `t` when
`dist x P < c * ∫_{t'}^t k(τ) dτ`. -/
def crystallizationCone (c : ℝ) (k : ℝ → ℝ) (P : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  {p | p.1 ∈ Icc 0 t ∧ dist p.2 P < c * ∫ τ in p.1..t, k τ}

/-- The space-time nucleation intensity measure `Λ = (α(t') dt') ⊗ vol₃` on `ℝ × ℝ³`. -/
noncomputable def nucleationIntensity (α : ℝ → ℝ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  (volume.withDensity (fun t' ↦ ENNReal.ofReal (α t'))).prod volume

private lemma continuousOn_integral_tail {t : ℝ} (ht : 0 ≤ t) {k : ℝ → ℝ}
    (hk : ContinuousOn k (Icc 0 t)) :
    ContinuousOn (fun t' ↦ ∫ τ in t'..t, k τ) (Icc 0 t) := by
  have hint_cont : ContinuousOn (fun t' ↦ ∫ τ in (0 : ℝ)..t', k τ) (Icc 0 t) := by
    intro x hx
    have h0x : IntervalIntegrable k volume 0 x :=
      (hk.mono (uIcc_subset_Icc ⟨le_rfl, ht⟩ hx)).intervalIntegrable
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
    set M := max M₀ 0 + 1
    refine ⟨ε / M, div_pos hε (by positivity), fun y hy hxy ↦ ?_⟩
    have hxy_int : IntervalIntegrable k volume x y :=
      (hk.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
    have hsub : (∫ τ in (0 : ℝ)..y, k τ) - (∫ τ in (0 : ℝ)..x, k τ) = ∫ τ in x..y, k τ := by
      linarith [intervalIntegral.integral_add_adjacent_intervals h0x hxy_int]
    rw [Real.dist_eq, hsub]
    have hbd : ∀ τ ∈ uIoc x y, ‖k τ‖ ≤ M := fun τ hτ ↦
      (hM₀ τ ((uIcc_subset_Icc hx hy) (uIoc_subset_uIcc hτ))).trans
        ((le_max_left M₀ 0).trans (by linarith))
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs] at hnorm
    have hdist : |y - x| < ε / M := by simpa [Real.dist_eq] using hxy
    calc
      |∫ τ in x..y, k τ| ≤ M * |y - x| := hnorm
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have htail : EqOn (fun t' ↦ ∫ τ in t'..t, k τ)
      (fun t' ↦ (∫ τ in (0 : ℝ)..t, k τ) - ∫ τ in (0 : ℝ)..t', k τ) (Icc 0 t) := by
    intro x hx
    have h0x : IntervalIntegrable k volume 0 x :=
      (hk.mono (uIcc_subset_Icc ⟨le_rfl, ht⟩ hx)).intervalIntegrable
    have hxt : IntervalIntegrable k volume x t :=
      (hk.mono (uIcc_subset_Icc hx ⟨ht, le_rfl⟩)).intervalIntegrable
    linarith [intervalIntegral.integral_add_adjacent_intervals h0x hxt]
  exact (continuousOn_const.sub hint_cont).congr htail

lemma measurableSet_crystallizationCone {c t : ℝ} (ht : 0 ≤ t) {k : ℝ → ℝ}
    (hk : ContinuousOn k (Icc 0 t)) (P : EuclideanSpace ℝ (Fin 3)) :
    MeasurableSet (crystallizationCone c k P t) := by
  let F : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := Icc 0 t ×ˢ univ
  let g : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ dist p.2 P - c * ∫ τ in p.1..t, k τ
  have hg_cont : ContinuousOn g F := by
    have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ dist p.2 P) F :=
      (continuous_snd.dist continuous_const).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ ∫ τ in p.1..t, k τ) F :=
      (continuousOn_integral_tail ht hk).comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
    exact h1.sub (continuousOn_const.mul h2)
  have hopen_sub : IsOpen (F.domRestrict g ⁻¹' Iio 0) :=
    isOpen_Iio.preimage (continuousOn_iff_continuous_domRestrict.1 hg_cont)
  rw [isOpen_induced_iff] at hopen_sub
  obtain ⟨U, hU_open, hU_eq⟩ := hopen_sub
  have heq : crystallizationCone c k P t = F ∩ U := by
    ext p
    constructor
    · intro hp
      have hpF : p ∈ F := ⟨hp.1, trivial⟩
      have hp_sub : (⟨p, hpF⟩ : F) ∈ F.domRestrict g ⁻¹' Iio 0 := by
        change dist p.2 P - c * ∫ τ in p.1..t, k τ < 0
        exact sub_lt_zero.2 hp.2
      rw [← hU_eq] at hp_sub
      exact ⟨hpF, hp_sub⟩
    · rintro ⟨hpF, hpU⟩
      have hp_sub : (⟨p, hpF⟩ : F) ∈ Subtype.val ⁻¹' U := hpU
      rw [hU_eq] at hp_sub
      have hlt : dist p.2 P - c * ∫ τ in p.1..t, k τ < 0 := hp_sub
      exact ⟨hpF.1, sub_lt_zero.1 hlt⟩
  rw [heq]
  exact (measurableSet_Icc.prod MeasurableSet.univ).inter hU_open.measurableSet

/-- **Intensity of the 3D backward crystallization cone**: integrating the space-time intensity
`Λ = (α(t') dt') ⊗ vol₃` over `crystallizationCone c k P t` yields `(4π/3) c³ Ω(α, k, t)`. -/
theorem intensity_crystallizationCone {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    {α k : ℝ → ℝ} (hα : ContinuousOn α (Icc 0 t)) (hk : ContinuousOn k (Icc 0 t))
    (hα_nn : ∀ s ∈ Icc 0 t, 0 ≤ α s) (hk_nn : ∀ s ∈ Icc 0 t, 0 ≤ k s)
    (P : EuclideanSpace ℝ (Fin 3)) :
    (nucleationIntensity α).real (crystallizationCone c k P t) =
      4 * π / 3 * c ^ 3 * Omega α k t := by
  have hm := measurableSet_crystallizationCone (c := c) ht hk P
  have hmeas_eq : nucleationIntensity α (crystallizationCone c k P t) =
      ENNReal.ofReal (4 * π / 3 * c ^ 3 * Omega α k t) := by
    rw [nucleationIntensity, Measure.prod_apply hm]
    have hslice : ∀ t' : ℝ,
        volume (Prod.mk t' ⁻¹' crystallizationCone c k P t) =
          (Icc 0 t).indicator
            (fun s ↦ ENNReal.ofReal (4 * π / 3 * c ^ 3 * (∫ τ in s..t, k τ) ^ 3)) t' := by
      intro t'
      by_cases ht' : t' ∈ Icc 0 t
      · simp only [Set.indicator_of_mem ht']
        have hball : Prod.mk t' ⁻¹' crystallizationCone c k P t =
            Metric.ball P (c * ∫ τ in t'..t, k τ) := by
          ext x
          simp only [mem_preimage, crystallizationCone, mem_ofPred_eq, Metric.mem_ball]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht', h⟩⟩
        rw [hball, EuclideanSpace.volume_ball_fin_three]
        have hint_nn : 0 ≤ ∫ τ in t'..t, k τ :=
          intervalIntegral.integral_nonneg ht'.2 fun τ hτ ↦
            hk_nn τ ⟨ht'.1.trans hτ.1, hτ.2⟩
        have hR_nn : 0 ≤ c * ∫ τ in t'..t, k τ := mul_nonneg hc hint_nn
        rw [← ENNReal.ofReal_pow hR_nn, ← ENNReal.ofReal_mul (pow_nonneg hR_nn 3)]
        congr 1
        ring
      · simp only [Set.indicator_of_notMem ht']
        have hempty : Prod.mk t' ⁻¹' crystallizationCone c k P t = ∅ := by
          ext x
          simp only [mem_preimage, crystallizationCone, mem_ofPred_eq, mem_empty_iff_false,
            iff_false]
          exact fun h ↦ ht' h.1
        rw [hempty, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc, restrict_withDensity measurableSet_Icc]
    have hf_ae : AEMeasurable (fun s ↦ ENNReal.ofReal (α s)) (volume.restrict (Icc 0 t)) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (hα.aemeasurable measurableSet_Icc)
    have hg_ae : AEMeasurable
        (fun s ↦ ENNReal.ofReal (4 * π / 3 * c ^ 3 * (∫ τ in s..t, k τ) ^ 3))
        (volume.restrict (Icc 0 t)) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((continuousOn_const.mul ((continuousOn_integral_tail ht hk).pow 3)).aemeasurable
          measurableSet_Icc)
    rw [lintegral_withDensity_eq_lintegral_mul₀ hf_ae hg_ae]
    have hmul_eq : ∀ s ∈ Icc 0 t,
        ENNReal.ofReal (α s) * ENNReal.ofReal (4 * π / 3 * c ^ 3 * (∫ τ in s..t, k τ) ^ 3) =
          ENNReal.ofReal (4 * π / 3 * c ^ 3 * (α s * (∫ τ in s..t, k τ) ^ 3)) := by
      intro s hs
      rw [← ENNReal.ofReal_mul (hα_nn s hs)]
      congr 1
      ring
    simp_rw [Pi.mul_apply]
    rw [setLIntegral_congr_fun measurableSet_Icc hmul_eq,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    have hcont_int : ContinuousOn
        (fun s ↦ 4 * π / 3 * c ^ 3 * (α s * (∫ τ in s..t, k τ) ^ 3)) (Icc 0 t) :=
      continuousOn_const.mul (hα.mul ((continuousOn_integral_tail ht hk).pow 3))
    have hint_Ioc : IntegrableOn
        (fun s ↦ 4 * π / 3 * c ^ 3 * (α s * (∫ τ in s..t, k τ) ^ 3)) (Ioc 0 t) volume :=
      (hcont_int.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hnn_Ioc : ∀ s ∈ Ioc 0 t, 0 ≤ 4 * π / 3 * c ^ 3 * (α s * (∫ τ in s..t, k τ) ^ 3) := by
      intro s hs
      have hs' : s ∈ Icc 0 t := Ioc_subset_Icc_self hs
      have hint_nn : 0 ≤ ∫ τ in s..t, k τ :=
        intervalIntegral.integral_nonneg hs'.2 fun τ hτ ↦ hk_nn τ ⟨hs'.1.trans hτ.1, hτ.2⟩
      have hαs := hα_nn s hs'
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hnn_Ioc)),
      ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul, Omega]
  have hΩ_nn : 0 ≤ 4 * π / 3 * c ^ 3 * Omega α k t := by
    have hΩ : 0 ≤ Omega α k t := by
      refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
      have hint_nn : 0 ≤ ∫ τ in s..t, k τ :=
        intervalIntegral.integral_nonneg hs.2 fun τ hτ ↦ hk_nn τ ⟨hs.1.trans hτ.1, hτ.2⟩
      exact mul_nonneg (hα_nn s hs) (pow_nonneg hint_nn 3)
    positivity
  rw [measureReal_def, hmeas_eq, ENNReal.toReal_ofReal hΩ_nn]

/-- Restricting the space-time nucleation intensity to a finite time horizon `[0, T]` and
a finite-volume spatial region `V ⊆ ℝ³` produces a finite measure. -/
lemma isFiniteMeasure_nucleationIntensity_restrict {T : ℝ}
    {α : ℝ → ℝ} (hα : ContinuousOn α (Icc 0 T))
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hV_fin : volume V ≠ ⊤) :
    IsFiniteMeasure ((nucleationIntensity α).restrict (Icc 0 T ×ˢ V)) := by
  constructor
  rw [Measure.restrict_apply_univ, nucleationIntensity, Measure.prod_prod]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hα
  set M := max M₀ 0
  have h1 : volume.withDensity (fun t' ↦ ENNReal.ofReal (α t')) (Icc 0 T) < ⊤ := by
    rw [withDensity_apply _ measurableSet_Icc]
    calc
      ∫⁻ t' in Icc 0 T, ENNReal.ofReal (α t') ∂volume
        ≤ ∫⁻ _t' in Icc 0 T, ENNReal.ofReal M ∂volume := by
          refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun s hs ↦ ?_)
          have h1 : |α s| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ s hs
          exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (h1.trans (le_max_left _ _)))
      _ = ENNReal.ofReal M * volume (Icc (0 : ℝ) T) := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Icc])
  exact ENNReal.mul_lt_top h1 hV_fin.lt_top

/-- **Space-time Poisson nucleation law in the backward crystallization cone (§1–§2)**:
inside a finite-volume metal sample `V ⊆ ℝ³` over `[0, T]`, for an interior point `P` whose
maximum growth ball `B(P, c ∫₀ᵗ k)` lies inside `V`, the number of nucleation centres born
in the backward crystallization cone `crystallizationCone c k P t` follows `Po((4π/3) c³ Ω)`. -/
theorem spaceTime_nucleation_hasLaw_cone {c t T : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (htT : t ≤ T)
    {α k : ℝ → ℝ} (hα : ContinuousOn α (Icc 0 T)) (hk : ContinuousOn k (Icc 0 t))
    (hα_nn : ∀ s ∈ Icc 0 T, 0 ≤ α s) (hk_nn : ∀ s ∈ Icc 0 t, 0 ≤ k s)
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hV_fin : volume V ≠ ⊤)
    {P : EuclideanSpace ℝ (Fin 3)}
    (hP_int : Metric.ball P (c * ∫ τ in (0 : ℝ)..t, k τ) ⊆ V)
    {r : ℝ≥0} (hr : (r : ℝ) = 4 * π / 3 * c ^ 3 * Omega α k t) :
    HasLaw (pointCount (crystallizationCone c k P t)) Po(r)
      (poissonPointProcessMeasure ((nucleationIntensity α).restrict (Icc 0 T ×ˢ V))) := by
  have : IsFiniteMeasure ((nucleationIntensity α).restrict (Icc 0 T ×ˢ V)) :=
    isFiniteMeasure_nucleationIntensity_restrict hα hV_fin
  have hcone_meas := measurableSet_crystallizationCone (c := c) ht hk P
  have hlaw := pointCount_hasLaw_poisson ((nucleationIntensity α).restrict (Icc 0 T ×ˢ V))
    hcone_meas
  have hsub : crystallizationCone c k P t ⊆ Icc 0 T ×ˢ V := by
    rintro ⟨t', x⟩ ⟨ht', hx⟩
    refine ⟨⟨ht'.1, ht'.2.trans htT⟩, hP_int ?_⟩
    rw [Metric.mem_ball]
    have h0t' : IntervalIntegrable k volume 0 t' :=
      (hk.mono (uIcc_subset_Icc ⟨le_rfl, ht⟩ ht')).intervalIntegrable
    have ht't : IntervalIntegrable k volume t' t :=
      (hk.mono (uIcc_subset_Icc ht' ⟨ht, le_rfl⟩)).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0t' ht't
    have h0t'_nn : 0 ≤ ∫ τ in (0 : ℝ)..t', k τ :=
      intervalIntegral.integral_nonneg ht'.1 fun τ hτ ↦ hk_nn τ ⟨hτ.1, hτ.2.trans ht'.2⟩
    have hle : ∫ τ in t'..t, k τ ≤ ∫ τ in (0 : ℝ)..t, k τ := by linarith
    exact hx.trans_le (mul_le_mul_of_nonneg_left hle hc)
  have hα_t : ContinuousOn α (Icc 0 t) := hα.mono (Icc_subset_Icc_right htT)
  have hα_t_nn : ∀ s ∈ Icc 0 t, 0 ≤ α s := fun s hs ↦ hα_nn s (Icc_subset_Icc_right htT hs)
  have hr_eq : Real.toNNReal (((nucleationIntensity α).restrict (Icc 0 T ×ˢ V)).real
      (crystallizationCone c k P t)) = r := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ measureReal_nonneg,
      measureReal_restrict_apply hcone_meas, inter_eq_left.2 hsub,
      intensity_crystallizationCone hc ht hα_t hk hα_t_nn hk_nn P, hr]
  rwa [hr_eq] at hlaw

/-- **Derivation of Eq. (3) from the constructed space-time Poisson process**:
the probability that an interior point `P` of the sample `V` is still uncrystallized at time `t`
(i.e. zero nucleation centres occur in its backward crystallization cone) equals
`1 - crystallized c α k t = exp(-(4π/3) c³ Ω)`, proved by plugging
`spaceTime_nucleation_hasLaw_cone` directly into `uncrystallized_prob`. -/
theorem spaceTime_uncrystallized_prob {c t T : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (htT : t ≤ T)
    {α k : ℝ → ℝ} (hα : ContinuousOn α (Icc 0 T)) (hk : ContinuousOn k (Icc 0 t))
    (hα_nn : ∀ s ∈ Icc 0 T, 0 ≤ α s) (hk_nn : ∀ s ∈ Icc 0 t, 0 ≤ k s)
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hV_fin : volume V ≠ ⊤)
    {P : EuclideanSpace ℝ (Fin 3)}
    (hP_int : Metric.ball P (c * ∫ τ in (0 : ℝ)..t, k τ) ⊆ V) :
    (poissonPointProcessMeasure ((nucleationIntensity α).restrict (Icc 0 T ×ˢ V))).real
        {ω | pointCount (crystallizationCone c k P t) ω = 0} =
      1 - crystallized c α k t := by
  have hα_t_nn : ∀ s ∈ Icc 0 t, 0 ≤ α s := fun s hs ↦ hα_nn s (Icc_subset_Icc_right htT hs)
  have hΩ_nn : 0 ≤ 4 * π / 3 * c ^ 3 * Omega α k t := by
    have hΩ : 0 ≤ Omega α k t := by
      refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
      have hint_nn : 0 ≤ ∫ τ in s..t, k τ :=
        intervalIntegral.integral_nonneg hs.2 fun τ hτ ↦ hk_nn τ ⟨hs.1.trans hτ.1, hτ.2⟩
      exact mul_nonneg (hα_t_nn s hs) (pow_nonneg hint_nn 3)
    positivity
  set r : ℝ≥0 := ⟨4 * π / 3 * c ^ 3 * Omega α k t, hΩ_nn⟩
  have hlaw := spaceTime_nucleation_hasLaw_cone hc ht htT hα hk hα_nn hk_nn hV_fin
    hP_int (r := r) rfl
  exact uncrystallized_prob c α k t rfl hlaw

end SovietLean.Kolmogorov1937
