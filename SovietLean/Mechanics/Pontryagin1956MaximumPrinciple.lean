module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# V. G. Boltyanskii, R. V. Gamkrelidze, and L. S. Pontryagin (1956), *On the theory of optimal processes*

Original title: *К теории оптимальных процессов* (*K teorii optimal'nykh protsessov*),
*Doklady Akademii Nauk SSSR* **110** (1956), no. 1, 7–10.

Entry: `entries/mechanics/1956-pontryagin-optimal-processes/`.

**Overview.** This four-page 1956 *Doklady* note announced **Pontryagin's Maximum Principle**,
the foundational theorem of modern optimal control theory, later expanded into the classic 1961
monograph *The Mathematical Theory of Optimal Processes*. Unlike the classical calculus of
variations, Pontryagin's Maximum Principle accommodates **closed, bounded control constraint
sets** $U$ (such as $|u(t)| \le 1$), where optimal controls lie on the boundary $\partial U$ and
jump discontinuously (**bang–bang control**). The key tool is the **Pontryagin Hamiltonian**
$H(\psi, x, u) = \psi \cdot f(x, u)$ together with the **adjoint (costate) system**
$\dot{\psi} = -(\partial_x f)^T \psi$ and **needle variations** of the control.

## Main results formalized

1. **Pontryagin Hamiltonian & Adjoint Duality (§§1–2):**
   - `pontryaginH`: the linear Pontryagin Hamiltonian $H(\psi, x, u) = \psi \cdot (Ax + Bu)$.
   - `adjoint_duality_hasDerivAt`: pointwise derivative identity
     $\frac{d}{dt}(\psi(t) \cdot x(t)) = \psi(t) \cdot B u(t)$ along $\dot{x} = Ax + Bu$ and
     $\dot{\psi} = -A^T \psi$.
   - `adjoint_duality_integral` and `adjoint_duality_integral_of_hasDerivAt`: exact integral
     duality $\psi(T) \cdot x(T) - \psi(0) \cdot x(0) = \int_0^T \psi(t) \cdot B u(t)\,dt$ for
     both classical and Carathéodory (`IsLinearControlTrajectory`) solutions with arbitrary
     integrable controls.
   - `exists_linearControlTrajectory` and `adjointSol`: explicit variation-of-constants
     construction via the operator exponential $\exp(t A)$ and exact adjoint trajectory
     $\psi(t) = \exp((T - t) A^T) c$.
2. **Pontryagin Maximum Principle for Linear Systems (§§1–2):**
   - `pontryagin_max_principle_linear_suff`: if $u^*$ maximizes $u \mapsto H(\psi(t), x^*(t), u)$
     over $U$ for all $t \in [0, T]$ with $\psi(T) = c$, then $c \cdot x(T) \le c \cdot x^*(T)$
     for every admissible Carathéodory trajectory $(x, u)$ with $x(0) = x^*(0)$.
   - `pontryagin_max_principle_linear_nec`: necessity via explicit Pontryagin needle variations
     `needleVariation` for continuous controls $u^*$, yielding the exact characterization
     `pontryagin_max_principle_linear_iff`.
3. **Conservation of the Pontryagin Hamiltonian Along Autonomous Extremals (§§1–2):**
   - `pontryagin_hamiltonian_hasDerivAt_zero`, `pontryagin_hamiltonian_const`, and
     `pontryagin_hamiltonian_const_of_const_control`: along an autonomous nonlinear system
     $\dot{x} = f(x, u)$ with adjoint $\dot{\psi} = -(D_x f)^T \psi$ and either stationary
     smooth control ($D_u H \cdot \dot{u} = 0$) or constant control, $H(\psi(t), x(t), u(t))$
     is constant in time.
4. **Time-Optimal Bang–Bang Control of the Double Integrator (§§2–3):**
   - Exact adjoint solution `doubleIntegrator_adjoint_solution` ($\psi_1(t) = c_1$,
     $\psi_2(t) = c_2 - c_1 t$) and at-most-one-switch property
     `doubleIntegrator_switching_at_most_one_zero`.
   - Switching curve `switchingCurve` ($a + \frac{1}{2} b |b| = 0$), exact switching time
     `switchTime`, minimum-time value function `minTime`, and 1-switch bang–bang control
     `optimalBangBangControl`.
   - `doubleIntegrator_bangBang_maximizes_H`: explicit verification that `optimalBangBangControl`
     maximizes the Pontryagin Hamiltonian over $|v| \le 1$ along the optimal costate.
   - `doubleIntegrator_bangBang_reaches_origin`: constructive reachability from every initial
     state $(a, b) \in \mathbb{R}^2$ to $(0, 0)$ in exact time `minTime a b` with $|u^*(t)| = 1$.
   - `doubleIntegrator_time_optimal`: global time-optimality `minTime a b ≤ T` over ALL
     integrable controls $u$ with $|u(t)| \le 1$ steering $(a, b)$ to $(0, 0)$, proved directly
     via Pontryagin's adjoint duality identity.
   - `doubleIntegrator_optimal_control_unique`: almost-everywhere uniqueness of the
     time-optimal bang–bang control at $T = T^*(a, b)$.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory Finset Matrix

namespace SovietLean.Pontryagin1956

/-! ### Section 1: Pontryagin Hamiltonian & Fundamental Adjoint Duality Identity (§§1–2) -/

section LinearControl

variable {n m : ℕ}

/-- The **Pontryagin Hamiltonian** for a linear control system `x' = A x + B u` with costate
(adjoint vector) `ψ`: `H(ψ, x, u) = ψ ⬝ᵥ (A *ᵥ x + B *ᵥ u)`. -/
def pontryaginH (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ψ x : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  ψ ⬝ᵥ (A *ᵥ x + B *ᵥ u)

/-- Adjoint transpose identity `(Aᵀ *ᵥ ψ) ⬝ᵥ x = ψ ⬝ᵥ (A *ᵥ x)`. -/
lemma dotProduct_mulVec_transpose (A : Matrix (Fin n) (Fin n) ℝ) (ψ x : Fin n → ℝ) :
    (Aᵀ *ᵥ ψ) ⬝ᵥ x = ψ ⬝ᵥ (A *ᵥ x) := by
  simp only [dotProduct, mulVec, transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Helper: composition of an interval-integrable function with a continuous linear map is
interval-integrable. -/
lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

/-- Helper: a function into `Fin n → ℝ` is interval-integrable iff each coordinate is. -/
lemma intervalIntegrable_fin_iff {f : ℝ → Fin n → ℝ} {a b : ℝ} :
    IntervalIntegrable f volume a b ↔ ∀ i : Fin n, IntervalIntegrable (fun t => f t i) volume a b := by
  constructor
  · intro hf i
    exact intervalIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ) i) hf
  · intro hcoord
    have heq : f = fun t => ∑ i : Fin n, f t i • Pi.single i (1 : ℝ) := by
      ext t k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [heq]
    have hsum : IntervalIntegrable (∑ i : Fin n, fun t => f t i • Pi.single i (1 : ℝ)) volume a b :=
      IntervalIntegrable.sum Finset.univ fun i _ =>
        ⟨(hcoord i).1.smul_const _, (hcoord i).2.smul_const _⟩
    have hfun : (∑ i : Fin n, fun t => f t i • Pi.single i (1 : ℝ)) =
        fun t => ∑ i : Fin n, f t i • Pi.single i (1 : ℝ) := by
      ext t k; simp [Finset.sum_apply]
    rwa [hfun] at hsum

/-- Product rule for the dot product of two differentiable vector-valued functions. -/
lemma hasDerivAt_dotProduct {f g : ℝ → Fin n → ℝ} {f' g' : Fin n → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have hf_i : ∀ i : Fin n, HasDerivAt (fun s => f s i) (f' i) t := hasDerivAt_pi.mp hf
  have hg_i : ∀ i : Fin n, HasDerivAt (fun s => g s i) (g' i) t := hasDerivAt_pi.mp hg
  have hsum : HasDerivAt (fun s => ∑ i : Fin n, f s i * g s i)
      (∑ i : Fin n, (f' i * g t i + f t i * g' i)) t :=
    HasDerivAt.fun_sum fun i _ => (hf_i i).mul (hg_i i)
  simpa only [dotProduct, Finset.sum_add_distrib] using hsum

/-- **Fundamental Adjoint Duality Identity (pointwise form, 1956, §§1–2).**
Along a linear control state trajectory `x' = A x + B u` and adjoint trajectory `ψ' = -Aᵀ ψ`,
the pairing `ψ(t) ⬝ᵥ x(t)` has exact time derivative `ψ(t) ⬝ᵥ (B *ᵥ u(t))` — the drift `A`
cancels completely. -/
theorem adjoint_duality_hasDerivAt {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {x ψ : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t)
    (hψ : HasDerivAt ψ (-(Aᵀ *ᵥ ψ t)) t) :
    HasDerivAt (fun s => ψ s ⬝ᵥ x s) (ψ t ⬝ᵥ (B *ᵥ u t)) t := by
  have h := hasDerivAt_dotProduct hψ hx
  have hval : -(Aᵀ *ᵥ ψ t) ⬝ᵥ x t + ψ t ⬝ᵥ (A *ᵥ x t + B *ᵥ u t) = ψ t ⬝ᵥ (B *ᵥ u t) := by
    rw [neg_dotProduct, dotProduct_add, dotProduct_mulVec_transpose]
    ring
  rwa [hval] at h

/-- **Fundamental Adjoint Duality Identity (classical integral form, 1956, §§1–2).**
On `[a, b]` with `a ≤ b`, if `x` and `ψ` are continuous on `[a, b]` and satisfy `x' = A x + B u`
and `ψ' = -Aᵀ ψ` on `(a, b)`, then
`ψ(b) ⬝ᵥ x(b) - ψ(a) ⬝ᵥ x(a) = ∫ t in a..b, ψ(t) ⬝ᵥ (B *ᵥ u(t))`. -/
theorem adjoint_duality_integral_of_hasDerivAt
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {x ψ : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx_cont : ContinuousOn x (Icc a b)) (hψ_cont : ContinuousOn ψ (Icc a b))
    (hx : ∀ t ∈ Ioo a b, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t)
    (hψ : ∀ t ∈ Ioo a b, HasDerivAt ψ (-(Aᵀ *ᵥ ψ t)) t)
    (hint : IntervalIntegrable (fun t => ψ t ⬝ᵥ (B *ᵥ u t)) volume a b) :
    ψ b ⬝ᵥ x b - ψ a ⬝ᵥ x a = ∫ t in a..b, ψ t ⬝ᵥ (B *ᵥ u t) := by
  have hcont : ContinuousOn (fun s => ψ s ⬝ᵥ x s) (Icc a b) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).comp_continuousOn hψ_cont).mul
      ((continuous_apply i).comp_continuousOn hx_cont)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
    (fun t ht => adjoint_duality_hasDerivAt (hx t ht) (hψ t ht)) hint).symm

/-- A Carathéodory (integral-form) trajectory of the linear control system `x' = A x + B u` on
`[0, T]` driven by an arbitrary interval-integrable control `u`. This encompasses continuous,
piecewise-continuous (needle-varied), bang–bang, and general measurable bounded controls. -/
def IsLinearControlTrajectory (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧
  IntervalIntegrable u volume 0 T ∧
  ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, (A *ᵥ x s + B *ᵥ u s)

/-- Helper: continuity of `t ↦ A *ᵥ x t` on `[a, b]`. -/
lemma continuousOn_mulVec {A : Matrix (Fin n) (Fin m) ℝ} {x : ℝ → Fin m → ℝ} {s : Set ℝ}
    (hx : ContinuousOn x s) :
    ContinuousOn (fun t => A *ᵥ x t) s := by
  refine continuousOn_pi.mpr fun i => ?_
  change ContinuousOn (fun t => ∑ j : Fin m, A i j * x t j) s
  exact continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul ((continuous_apply j).comp_continuousOn hx)

/-- Helper: componentwise integrability of `A *ᵥ x + B *ᵥ u` for a continuous `x` and
interval-integrable `u`. -/
lemma intervalIntegrable_mulVec_add {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ContinuousOn x (Icc a b)) (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable (fun s => A *ᵥ x s + B *ᵥ u s) volume a b := by
  have hAx : IntervalIntegrable (fun s => A *ᵥ x s) volume a b :=
    (continuousOn_mulVec hx).intervalIntegrable_of_Icc hab
  have hBu : IntervalIntegrable (fun s => B *ᵥ u s) volume a b :=
    intervalIntegrable_clm_comp (LinearMap.toContinuousLinearMap B.toLin') hu
  exact hAx.add hBu

/-- Helper: integrability of `ψ t ⬝ᵥ (B *ᵥ u t)` when `ψ` is continuous and `u` is integrable. -/
lemma intervalIntegrable_dotProduct_mulVec {B : Matrix (Fin n) (Fin m) ℝ}
    {ψ : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hψ : ContinuousOn ψ (Icc a b)) (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable (fun t => ψ t ⬝ᵥ (B *ᵥ u t)) volume a b := by
  have hBu : IntervalIntegrable (fun s => B *ᵥ u s) volume a b :=
    intervalIntegrable_clm_comp (LinearMap.toContinuousLinearMap B.toLin') hu
  simp only [dotProduct]
  have hsum : IntervalIntegrable (∑ i : Fin n, fun t => ψ t i * (B *ᵥ u t) i) volume a b :=
    IntervalIntegrable.sum Finset.univ fun i _ => by
      have hψi : ContinuousOn (fun t => ψ t i) (uIcc a b) := by
        rw [uIcc_of_le hab]
        exact (continuous_apply i).comp_continuousOn hψ
      have hBui : IntervalIntegrable (fun t => (B *ᵥ u t) i) volume a b :=
        intervalIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ) i) hBu
      exact hBui.continuousOn_mul hψi
  have hfun : (∑ i : Fin n, fun t => ψ t i * (B *ᵥ u t) i) =
      fun t => ∑ i : Fin n, ψ t i * (B *ᵥ u t) i := by
    ext t; simp [Finset.sum_apply]
  rwa [hfun] at hsum

/-- Helper: a constant function is `AbsolutelyContinuousOnInterval`. -/
lemma absolutelyContinuousOnInterval_const (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b :=
  ((LipschitzWith.const c).lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval

/-- Helper: a function differentiable everywhere on `[a, b]` with continuous derivative is
`AbsolutelyContinuousOnInterval` on `[a, b]`. -/
lemma absolutelyContinuousOnInterval_of_hasDerivAt
    {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Icc a b)) :
    AbsolutelyContinuousOnInterval f a b := by
  have hint : IntervalIntegrable f' volume a b := hf'.intervalIntegrable_of_Icc hab
  have hAC : AbsolutelyContinuousOnInterval (fun t => f a + ∫ s in a..t, f' s) a b :=
    (absolutelyContinuousOnInterval_const (f a) a b).add
      (hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have heq : EqOn (fun t => f a + ∫ s in a..t, f' s) f (uIcc a b) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hint_t : IntervalIntegrable f' volume a t :=
      hint.mono_set (by rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hf s (by
        rw [uIcc_of_le ht.1] at hs
        exact ⟨hs.1, hs.2.trans ht.2⟩))
      hint_t
    linarith
  exact hAC.congr heq

/-- Every classical differentiable solution of `x' = A x + B u` on `[0, T]` is an
`IsLinearControlTrajectory`. -/
lemma isLinearControlTrajectory_of_hasDerivAt
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hu : IntervalIntegrable u volume 0 T)
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) :
    IsLinearControlTrajectory A B T x u := by
  refine ⟨hx_cont, hu, fun t ht => ?_⟩
  have hint : IntervalIntegrable (fun s => A *ᵥ x s + B *ᵥ u s) volume 0 T :=
    intervalIntegrable_mulVec_add hT hx_cont hu
  have hint_t : IntervalIntegrable (fun s => A *ᵥ x s + B *ᵥ u s) volume 0 t :=
    hint.mono_set (by rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hx_cont.mono (Icc_subset_Icc_right ht.2))
    (fun s hs => hx s ⟨hs.1, hs.2.trans_le ht.2⟩)
    hint_t
  ext i
  have hsub_i := congr_fun hsub i
  simp only [Pi.sub_apply, Pi.add_apply] at hsub_i ⊢
  linarith

/-- **Fundamental Adjoint Duality Identity (Carathéodory / `L¹` integral form, 1956, §§1–2).**
For EVERY Carathéodory trajectory `(x, u)` of `x' = A x + B u` on `[0, T]` (with arbitrary
integrable control `u`, including bang–bang controls and needle variations) and any adjoint
solution `ψ` of `ψ' = -Aᵀ ψ` on `[0, T]`,
`ψ(T) ⬝ᵥ x(T) - ψ(0) ⬝ᵥ x(0) = ∫ t in 0..T, ψ(t) ⬝ᵥ (B *ᵥ u(t))`. -/
theorem adjoint_duality_integral
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {T : ℝ} (hT : 0 ≤ T) {x ψ : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (htraj : IsLinearControlTrajectory A B T x u)
    (hψ : ∀ t ∈ Icc 0 T, HasDerivAt ψ (-(Aᵀ *ᵥ ψ t)) t) :
    ψ T ⬝ᵥ x T - ψ 0 ⬝ᵥ x 0 = ∫ t in (0 : ℝ)..T, ψ t ⬝ᵥ (B *ᵥ u t) := by
  rcases htraj with ⟨hx_cont, hu, hx_eq⟩
  have hψ_cont : ContinuousOn ψ (Icc 0 T) := fun t ht => (hψ t ht).continuousAt.continuousWithinAt
  have hAψ_cont : ContinuousOn (fun t => -(Aᵀ *ᵥ ψ t)) (Icc 0 T) :=
    (continuousOn_mulVec hψ_cont).neg
  have hf_int : IntervalIntegrable (fun s => A *ᵥ x s + B *ᵥ u s) volume 0 T :=
    intervalIntegrable_mulVec_add hT hx_cont hu
  -- Componentwise integration by parts via AbsolutelyContinuousOnInterval
  have hcomp : ∀ i : Fin n,
      ψ T i * x T i - ψ 0 i * x 0 i =
      ∫ t in (0 : ℝ)..T, ((-(Aᵀ *ᵥ ψ t)) i * x t i + ψ t i * (A *ᵥ x t + B *ᵥ u t) i) := by
    intro i
    have hψi_deriv : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => ψ s i) ((-(Aᵀ *ᵥ ψ t)) i) t :=
      fun t ht => (hasDerivAt_pi.mp (hψ t ht)) i
    have hψi'_cont : ContinuousOn (fun t => (-(Aᵀ *ᵥ ψ t)) i) (Icc 0 T) :=
      (continuous_apply i).comp_continuousOn hAψ_cont
    have hψi_ac : AbsolutelyContinuousOnInterval (fun s => ψ s i) 0 T :=
      absolutelyContinuousOnInterval_of_hasDerivAt hT hψi_deriv hψi'_cont
    have hfi_int : IntervalIntegrable (fun s => (A *ᵥ x s + B *ᵥ u s) i) volume 0 T :=
      intervalIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ) i) hf_int
    have hxi_eq : EqOn (fun t => x 0 i + ∫ s in (0 : ℝ)..t, (A *ᵥ x s + B *ᵥ u s) i)
        (fun t => x t i) (uIcc 0 T) := by
      intro t ht
      rw [uIcc_of_le hT] at ht
      have h1 := congr_fun (hx_eq t ht) i
      have hf_int_t : IntervalIntegrable (fun s => A *ᵥ x s + B *ᵥ u s) volume 0 t :=
        hf_int.mono_set (by rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
      have hproj := ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) i) hf_int_t
      simp only [ContinuousLinearMap.proj_apply] at hproj
      dsimp only
      rw [h1, Pi.add_apply, hproj]
    have hxi_ac : AbsolutelyContinuousOnInterval (fun s => x s i) 0 T :=
      ((absolutelyContinuousOnInterval_const (x 0 i) 0 T).add
        (hfi_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr hxi_eq
    have hibp := hψi_ac.integral_deriv_mul_eq_sub hxi_ac
    rw [← hibp]
    refine intervalIntegral.integral_congr_ae ?_
    have hae_prim := hfi_int.ae_hasDerivAt_integral
    have hae_open : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → t ∈ Ioo 0 T := by
      rw [uIoc_of_le hT]
      have hne : ∀ᵐ t ∂volume, t ≠ T := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
    filter_upwards [hae_prim, hae_open] with t ht_prim ht_open hmem
    have hopen := ht_open hmem
    have hmem_cc : t ∈ Icc 0 T := ⟨hopen.1.le, hopen.2.le⟩
    have hmem_ucc : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact hmem_cc
    have hderiv_ψ : deriv (fun s => ψ s i) t = (-(Aᵀ *ᵥ ψ t)) i := (hψi_deriv t hmem_cc).deriv
    have hprim_at : HasDerivAt (fun s => x 0 i + ∫ r in (0 : ℝ)..s, (A *ᵥ x r + B *ᵥ u r) i)
        ((A *ᵥ x t + B *ᵥ u t) i) t := by
      simpa using (ht_prim hmem_ucc 0 left_mem_uIcc).const_add (x 0 i)
    have hev : (fun s => x 0 i + ∫ r in (0 : ℝ)..s, (A *ᵥ x r + B *ᵥ u r) i) =ᶠ[𝓝 t]
        (fun s => x s i) := by
      filter_upwards [Ioo_mem_nhds hopen.1 hopen.2] with s hs
      exact hxi_eq (by rw [uIcc_of_le hT]; exact ⟨hs.1.le, hs.2.le⟩)
    have hderiv_x : deriv (fun s => x s i) t = (A *ᵥ x t + B *ᵥ u t) i :=
      (hprim_at.congr_of_eventuallyEq hev.symm).deriv
    rw [hderiv_ψ, hderiv_x]
  -- Sum over coordinates and cancel the A-terms
  have hsum_eq : ψ T ⬝ᵥ x T - ψ 0 ⬝ᵥ x 0 =
      ∑ i : Fin n, ∫ t in (0 : ℝ)..T,
        ((-(Aᵀ *ᵥ ψ t)) i * x t i + ψ t i * (A *ᵥ x t + B *ᵥ u t) i) := by
    simp only [dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hcomp i
  rw [hsum_eq, ← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, (-(Aᵀ *ᵥ ψ t)) i * x t i) = -(Aᵀ *ᵥ ψ t) ⬝ᵥ x t := rfl
    have h2 : (∑ i : Fin n, ψ t i * (A *ᵥ x t + B *ᵥ u t) i) =
        ψ t ⬝ᵥ (A *ᵥ x t + B *ᵥ u t) := rfl
    rw [h1, h2, neg_dotProduct, dotProduct_add, dotProduct_mulVec_transpose]
    ring
  · intro i _
    have hψi'_cont : ContinuousOn (fun t => (-(Aᵀ *ᵥ ψ t)) i) (Icc 0 T) :=
      (continuous_apply i).comp_continuousOn hAψ_cont
    have h1 : IntervalIntegrable (fun t => (-(Aᵀ *ᵥ ψ t)) i * x t i) volume 0 T :=
      (hψi'_cont.mul ((continuous_apply i).comp_continuousOn hx_cont)).intervalIntegrable_of_Icc hT
    have h2 : IntervalIntegrable (fun t => ψ t i * (A *ᵥ x t + B *ᵥ u t) i) volume 0 T := by
      have hψi : ContinuousOn (fun t => ψ t i) (uIcc 0 T) := by
        rw [uIcc_of_le hT]; exact (continuous_apply i).comp_continuousOn hψ_cont
      exact (intervalIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ) i)
        hf_int).continuousOn_mul hψi
    exact h1.add h2

/-! ### Section 2: Variation of Constants, Adjoint Existence & Pontryagin Maximum Principle (§§1–2) -/

/-- Continuous linear map corresponding to left multiplication by `A`. -/
noncomputable def matCLM (A : Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap A.toLin'

@[simp]
lemma matCLM_apply (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    matCLM A v = A *ᵥ v := by
  simp [matCLM, Matrix.toLin'_apply]

/-- The matrix exponential propagator `Φ(t) = exp(t A)` as a continuous linear map on `Fin n → ℝ`. -/
noncomputable def expMatCLM (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  NormedSpace.exp (t • matCLM A)

lemma expMatCLM_zero (A : Matrix (Fin n) (Fin n) ℝ) :
    expMatCLM A 0 = 1 := by
  simp [expMatCLM]

lemma expMatCLM_add (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    expMatCLM A (s + t) = expMatCLM A s * expMatCLM A t := by
  unfold expMatCLM
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    (Commute.smul_left (Commute.smul_right (Commute.refl _) _) _)
    ((NormedSpace.expSeries_radius_eq_top ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).symm ▸ edist_lt_top _ _)

lemma expMatCLM_mul_neg (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    expMatCLM A t * expMatCLM A (-t) = 1 := by
  rw [← expMatCLM_add, add_neg_cancel, expMatCLM_zero]

lemma hasDerivAt_expMatCLM (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (expMatCLM A) (matCLM A * expMatCLM A t) t := by
  unfold expMatCLM
  exact hasDerivAt_exp_smul_const' (matCLM A) t

/-- Exact adjoint trajectory `ψ(t) = exp((T - t) Aᵀ) c` solving `ψ' = -Aᵀ ψ` with terminal
condition `ψ(T) = c`. -/
noncomputable def adjointSol (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (c : Fin n → ℝ)
    (t : ℝ) : Fin n → ℝ :=
  expMatCLM Aᵀ (T - t) c

lemma adjointSol_terminal (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (c : Fin n → ℝ) :
    adjointSol A T c T = c := by
  simp [adjointSol, expMatCLM_zero]

theorem adjointSol_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (c : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (adjointSol A T c) (-(Aᵀ *ᵥ adjointSol A T c t)) t := by
  have h1 : HasDerivAt (fun s => T - s) (-1 : ℝ) t := (hasDerivAt_id t).const_sub T
  have h2 : HasDerivAt (fun s => expMatCLM Aᵀ (T - s))
      ((-1 : ℝ) • (matCLM Aᵀ * expMatCLM Aᵀ (T - t))) t :=
    (hasDerivAt_expMatCLM Aᵀ (T - t)).scomp t h1
  have h3 := h2.clm_apply (hasDerivAt_const t c)
  have hval : ((-1 : ℝ) • (matCLM Aᵀ * expMatCLM Aᵀ (T - t))) c +
      expMatCLM Aᵀ (T - t) 0 = -(Aᵀ *ᵥ adjointSol A T c t) := by
    simp [adjointSol, matCLM_apply]
  rw [hval] at h3
  exact h3

/-- **Variation-of-constants existence theorem for linear control systems.**
For every `A, B`, `T ≥ 0`, initial state `x₀`, and interval-integrable control `u` on `[0, T]`,
there exists a Carathéodory trajectory `x` satisfying `IsLinearControlTrajectory A B T x u`
with `x 0 = x₀`. -/
theorem exists_linearControlTrajectory (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T) (x₀ : Fin n → ℝ)
    {u : ℝ → Fin m → ℝ} (hu : IntervalIntegrable u volume 0 T) :
    ∃ x : ℝ → Fin n → ℝ, IsLinearControlTrajectory A B T x u ∧ x 0 = x₀ := by
  -- Define g(t) = x₀ + ∫ s in 0..t, exp(-s A) (B *ᵥ u s) and x(t) = exp(t A) (g t)
  let h : ℝ → Fin n → ℝ := fun s => expMatCLM A (-s) (B *ᵥ u s)
  let g : ℝ → Fin n → ℝ := fun t => x₀ + ∫ s in (0 : ℝ)..t, h s
  let x : ℝ → Fin n → ℝ := fun t => expMatCLM A t (g t)
  have hΦ_cont : Continuous (expMatCLM A) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_expMatCLM A t).continuousAt
  have hΦneg_cont : Continuous (fun s => expMatCLM A (-s)) := hΦ_cont.comp continuous_neg
  have hBu_int : IntervalIntegrable (fun s => B *ᵥ u s) volume 0 T :=
    intervalIntegrable_clm_comp (LinearMap.toContinuousLinearMap B.toLin') hu
  have hh_int : IntervalIntegrable h volume 0 T := by
    rw [intervalIntegrable_fin_iff]
    intro i
    have hexp : (fun s => h s i) =
        fun s => ∑ j : Fin n, expMatCLM A (-s) (Pi.single j 1) i * (B *ᵥ u s) j := by
      ext s
      have hv : B *ᵥ u s = ∑ j : Fin n, (B *ᵥ u s) j • Pi.single j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have h1 : h s = ∑ j : Fin n, (B *ᵥ u s) j • expMatCLM A (-s) (Pi.single j 1) := by
        conv_lhs => simp only [h]; rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
      rw [h1, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    rw [hexp]
    have hsum : IntervalIntegrable
        (∑ j : Fin n, fun s => expMatCLM A (-s) (Pi.single j 1) i * (B *ᵥ u s) j) volume 0 T :=
      IntervalIntegrable.sum Finset.univ fun j _ => by
        have hcont_ij : ContinuousOn (fun s => expMatCLM A (-s) (Pi.single j 1) i) (uIcc 0 T) :=
          ((continuous_apply i).comp (hΦneg_cont.clm_apply continuous_const)).continuousOn
        exact (intervalIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ) j)
          hBu_int).continuousOn_mul hcont_ij
    have hfun : (∑ j : Fin n, fun s => expMatCLM A (-s) (Pi.single j 1) i * (B *ᵥ u s) j) =
        fun s => ∑ j : Fin n, expMatCLM A (-s) (Pi.single j 1) i * (B *ᵥ u s) j := by
      ext s; simp [Finset.sum_apply]
    rwa [hfun] at hsum
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' hh_int left_mem_uIcc
    rw [uIcc_of_le hT] at hp
    exact continuousOn_const.add hp
  have hx_cont : ContinuousOn x (Icc 0 T) := hΦ_cont.continuousOn.clm_apply hg_cont
  have hx0 : x 0 = x₀ := by simp [x, g, expMatCLM_zero]
  refine ⟨x, ⟨hx_cont, hu, fun t ht => ?_⟩, hx0⟩
  -- Prove x t = x₀ + ∫ s in 0..t, (A *ᵥ x s + B *ᵥ u s) componentwise via AC product rule
  have hΦ_entry_deriv : ∀ i j : Fin n, ∀ s : ℝ,
      HasDerivAt (fun r => expMatCLM A r (Pi.single j 1) i)
        ((matCLM A * expMatCLM A s) (Pi.single j 1) i) s := by
    intro i j s
    have h1 := (hasDerivAt_expMatCLM A s).clm_apply (hasDerivAt_const s (Pi.single j (1 : ℝ)))
    have h2 := (hasDerivAt_pi.mp h1) i
    simpa using h2
  have hΦ_entry_cont : ∀ i j : Fin n,
      Continuous (fun s => (matCLM A * expMatCLM A s) (Pi.single j 1) i) := by
    intro i j
    have h1 : Continuous (fun s => (matCLM A * expMatCLM A s) (Pi.single j (1 : ℝ))) :=
      (continuous_const.mul hΦ_cont).clm_apply continuous_const
    exact (continuous_apply i).comp h1
  have hh_int_t : IntervalIntegrable h volume 0 t :=
    hh_int.mono_set (by rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
  have hf_int_t : IntervalIntegrable (fun s => A *ᵥ x s + B *ᵥ u s) volume 0 t :=
    (intervalIntegrable_mulVec_add hT hx_cont hu).mono_set
      (by rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
  ext i
  rw [Pi.add_apply, hx0]
  have hproj_rhs := ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) i) hf_int_t
  simp only [ContinuousLinearMap.proj_apply] at hproj_rhs
  rw [← hproj_rhs]
  -- Expand x s i = ∑ j, Φ(s) (e_j) i * g(s) j
  have hexpand : ∀ s : ℝ, x s i = ∑ j : Fin n, expMatCLM A s (Pi.single j 1) i * g s j := by
    intro s
    have hv : g s = ∑ j : Fin n, g s j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hx_eq : x s = ∑ j : Fin n, g s j • expMatCLM A s (Pi.single j 1) := by
      conv_lhs => simp only [x]; rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
    rw [hx_eq, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  have hterm : ∀ j : Fin n,
      expMatCLM A t (Pi.single j 1) i * g t j - expMatCLM A 0 (Pi.single j 1) i * g 0 j =
      ∫ s in (0 : ℝ)..t, ((matCLM A * expMatCLM A s) (Pi.single j 1) i * g s j +
        expMatCLM A s (Pi.single j 1) i * h s j) := by
    intro j
    have hΦ_ac : AbsolutelyContinuousOnInterval
        (fun s => expMatCLM A s (Pi.single j 1) i) 0 t :=
      absolutelyContinuousOnInterval_of_hasDerivAt ht.1
        (fun s _ => hΦ_entry_deriv i j s) (hΦ_entry_cont i j).continuousOn
    have hhj_int : IntervalIntegrable (fun s => h s j) volume 0 t :=
      intervalIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ) j) hh_int_t
    have hgj_eq : EqOn (fun s => x₀ j + ∫ r in (0 : ℝ)..s, h r j) (fun s => g s j) (uIcc 0 t) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hh_int_s : IntervalIntegrable h volume 0 s :=
        hh_int_t.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
      have hproj := ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) j) hh_int_s
      simp only [ContinuousLinearMap.proj_apply] at hproj
      simp only [g, Pi.add_apply, hproj]
    have hgj_ac : AbsolutelyContinuousOnInterval (fun s => g s j) 0 t :=
      ((absolutelyContinuousOnInterval_const (x₀ j) 0 t).add
        (hhj_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr hgj_eq
    rw [← hΦ_ac.integral_deriv_mul_eq_sub hgj_ac]
    refine intervalIntegral.integral_congr_ae ?_
    have hae_prim := hhj_int.ae_hasDerivAt_integral
    have hae_open : ∀ᵐ s ∂volume, s ∈ uIoc 0 t → s ∈ Ioo 0 t := by
      rw [uIoc_of_le ht.1]
      have hne : ∀ᵐ s ∂volume, s ≠ t := by rw [ae_iff]; simp
      filter_upwards [hne] with s hs hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩
    filter_upwards [hae_prim, hae_open] with s hs_prim hs_open hmem
    have hopen := hs_open hmem
    have hmem_ucc : s ∈ uIcc 0 t := by rw [uIcc_of_le ht.1]; exact ⟨hopen.1.le, hopen.2.le⟩
    have hderiv_Φ : deriv (fun r => expMatCLM A r (Pi.single j 1) i) s =
        (matCLM A * expMatCLM A s) (Pi.single j 1) i := (hΦ_entry_deriv i j s).deriv
    have hprim_at : HasDerivAt (fun r => x₀ j + ∫ w in (0 : ℝ)..r, h w j) (h s j) s := by
      simpa using (hs_prim hmem_ucc 0 left_mem_uIcc).const_add (x₀ j)
    have hev : (fun r => x₀ j + ∫ w in (0 : ℝ)..r, h w j) =ᶠ[𝓝 s] (fun r => g r j) := by
      filter_upwards [Ioo_mem_nhds hopen.1 hopen.2] with r hr
      exact hgj_eq (by rw [uIcc_of_le ht.1]; exact ⟨hr.1.le, hr.2.le⟩)
    have hderiv_g : deriv (fun r => g r j) s = h s j :=
      (hprim_at.congr_of_eventuallyEq hev.symm).deriv
    rw [hderiv_Φ, hderiv_g]
  have hdiff : x t i - x₀ i =
      ∑ j : Fin n, ∫ s in (0 : ℝ)..t,
        ((matCLM A * expMatCLM A s) (Pi.single j 1) i * g s j +
          expMatCLM A s (Pi.single j 1) i * h s j) := by
    have hx0_i : x 0 i = x₀ i := by rw [hx0]
    rw [← hx0_i, hexpand t, hexpand 0, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hterm j
  have hsum_int :
      ∑ j : Fin n, ∫ s in (0 : ℝ)..t,
        ((matCLM A * expMatCLM A s) (Pi.single j 1) i * g s j +
          expMatCLM A s (Pi.single j 1) i * h s j) =
      ∫ s in (0 : ℝ)..t, (A *ᵥ x s + B *ᵥ u s) i := by
    rw [← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun s _ => ?_
      rw [Finset.sum_add_distrib]
      have h1 : (∑ j : Fin n, (matCLM A * expMatCLM A s) (Pi.single j 1) i * g s j) =
          (A *ᵥ x s) i := by
        have hv : g s = ∑ j : Fin n, g s j • Pi.single j (1 : ℝ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        have hcomp : (matCLM A * expMatCLM A s) (g s) = A *ᵥ x s := by
          simp [x, matCLM_apply]
        rw [← hcomp]
        conv_rhs => rw [hv]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      have h2 : (∑ j : Fin n, expMatCLM A s (Pi.single j 1) i * h s j) =
          (B *ᵥ u s) i := by
        have hv : h s = ∑ j : Fin n, h s j • Pi.single j (1 : ℝ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        have hcomp : expMatCLM A s (h s) = B *ᵥ u s := by
          have := congr_arg (fun f : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => f (B *ᵥ u s))
            (expMatCLM_mul_neg A s)
          simpa [h] using this
        rw [← hcomp]
        conv_rhs => rw [hv]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      rw [h1, h2, Pi.add_apply]
    · intro j _
      have h1 : IntervalIntegrable
          (fun s => (matCLM A * expMatCLM A s) (Pi.single j 1) i * g s j) volume 0 t :=
        ((hΦ_entry_cont i j).continuousOn.mul
          ((continuous_apply j).comp_continuousOn
            (hg_cont.mono (Icc_subset_Icc_right ht.2)))).intervalIntegrable_of_Icc ht.1
      have h2 : IntervalIntegrable
          (fun s => expMatCLM A s (Pi.single j 1) i * h s j) volume 0 t := by
        have hΦj_cont : ContinuousOn (fun s => expMatCLM A s (Pi.single j 1) i) (uIcc 0 t) :=
          ((continuous_apply i).comp
            (hΦ_cont.clm_apply continuous_const)).continuousOn
        exact (intervalIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ) j)
          hh_int_t).continuousOn_mul hΦj_cont
      exact h1.add h2
  linarith

/-- **Pontryagin Maximum Principle for Linear Systems — Sufficiency (1956, §§1–2).**
For a linear control system `x' = A x + B u` on `[0, T]` with terminal linear payoff `c ⬝ᵥ x(T)`,
if `ψ` solves the adjoint equation `ψ' = -Aᵀ ψ` with terminal condition `ψ(T) = c`, and an
admissible trajectory `(x*, u*)` maximizes the Pontryagin Hamiltonian
`v ↦ pontryaginH A B (ψ t) (x* t) v` over the control constraint set `U` for every `t ∈ [0, T]`,
then `c ⬝ᵥ x(T) ≤ c ⬝ᵥ x*(T)` for EVERY admissible Carathéodory trajectory `(x, u)` starting at
`x(0) = x*(0)`. -/
theorem pontryagin_max_principle_linear_suff
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {U : Set (Fin m → ℝ)} {c : Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {xStar ψ : ℝ → Fin n → ℝ} {uStar : ℝ → Fin m → ℝ}
    (hStar : IsLinearControlTrajectory A B T xStar uStar)
    (hψ : ∀ t ∈ Icc 0 T, HasDerivAt ψ (-(Aᵀ *ᵥ ψ t)) t)
    (hψT : ψ T = c)
    (hmax : ∀ t ∈ Icc 0 T, ∀ v ∈ U,
      pontryaginH A B (ψ t) (xStar t) v ≤ pontryaginH A B (ψ t) (xStar t) (uStar t))
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (htraj : IsLinearControlTrajectory A B T x u)
    (hx0 : x 0 = xStar 0)
    (huU : ∀ t ∈ Icc 0 T, u t ∈ U) :
    c ⬝ᵥ x T ≤ c ⬝ᵥ xStar T := by
  have hψ_cont : ContinuousOn ψ (Icc 0 T) := fun t ht => (hψ t ht).continuousAt.continuousWithinAt
  have hdual_x := adjoint_duality_integral hT htraj hψ
  have hdual_star := adjoint_duality_integral hT hStar hψ
  rw [hψT] at hdual_x hdual_star
  have hle_int : ∫ t in (0 : ℝ)..T, ψ t ⬝ᵥ (B *ᵥ u t) ≤
      ∫ t in (0 : ℝ)..T, ψ t ⬝ᵥ (B *ᵥ uStar t) := by
    refine intervalIntegral.integral_mono_on hT
      (intervalIntegrable_dotProduct_mulVec hT hψ_cont htraj.2.1)
      (intervalIntegrable_dotProduct_mulVec hT hψ_cont hStar.2.1)
      fun t ht => ?_
    have hm := hmax t ht (u t) (huU t ht)
    simp only [pontryaginH, dotProduct_add] at hm
    linarith
  rw [hx0] at hdual_x
  linarith

/-- **Pontryagin needle variation** (1956, §2): replaces a control `u*` by a constant value `v`
on a narrow interval `[t₀, t₀ + ε]` while keeping `u*` unchanged outside. -/
noncomputable def needleVariation (uStar : ℝ → Fin m → ℝ) (t₀ ε : ℝ) (v : Fin m → ℝ) :
    ℝ → Fin m → ℝ :=
  fun t => if t ∈ Icc t₀ (t₀ + ε) then v else uStar t

lemma needleVariation_mem {U : Set (Fin m → ℝ)} {uStar : ℝ → Fin m → ℝ}
    {T t₀ ε : ℝ} {v : Fin m → ℝ}
    (huStar : ∀ t ∈ Icc 0 T, uStar t ∈ U) (hv : v ∈ U) :
    ∀ t ∈ Icc 0 T, needleVariation uStar t₀ ε v t ∈ U := by
  intro t ht
  unfold needleVariation
  split_ifs
  · exact hv
  · exact huStar t ht

lemma needleVariation_intervalIntegrable {uStar : ℝ → Fin m → ℝ} {T t₀ ε : ℝ}
    {v : Fin m → ℝ} (ht₀ : 0 ≤ t₀) (hε : 0 ≤ ε) (hhi : t₀ + ε ≤ T)
    (huStar : ContinuousOn uStar (Icc 0 T)) :
    IntervalIntegrable (needleVariation uStar t₀ ε v) volume 0 T := by
  have h1 : IntervalIntegrable (needleVariation uStar t₀ ε v) volume 0 t₀ := by
    have hcont : ContinuousOn uStar (Icc 0 t₀) := huStar.mono (Icc_subset_Icc_right (by linarith))
    refine (hcont.intervalIntegrable_of_Icc ht₀).congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ t₀ := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with t ht hmem
    rw [uIoc_of_le ht₀] at hmem
    have hlt : t < t₀ := lt_of_le_of_ne hmem.2 ht
    simp [needleVariation, not_le.mpr hlt]
  have h2 : IntervalIntegrable (needleVariation uStar t₀ ε v) volume t₀ (t₀ + ε) := by
    refine (intervalIntegrable_const (c := v)).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t hmem
    rw [uIoc_of_le (by linarith : t₀ ≤ t₀ + ε)] at hmem
    simp [needleVariation, hmem.1.le, hmem.2]
  have h3 : IntervalIntegrable (needleVariation uStar t₀ ε v) volume (t₀ + ε) T := by
    have hcont : ContinuousOn uStar (Icc (t₀ + ε) T) :=
      huStar.mono (Icc_subset_Icc_left (by linarith))
    refine (hcont.intervalIntegrable_of_Icc hhi).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t hmem
    rw [uIoc_of_le hhi] at hmem
    simp [needleVariation, not_le.mpr hmem.1]
  exact (h1.trans h2).trans h3

/-- Exact integral of the control perturbation along a Pontryagin needle variation on
`[t₀, t₀ + ε] ⊆ [0, T]`. -/
lemma needleVariation_integral_sub
    {B : Matrix (Fin n) (Fin m) ℝ} {ψ : ℝ → Fin n → ℝ} {uStar : ℝ → Fin m → ℝ}
    {T t₀ ε : ℝ} {v : Fin m → ℝ}
    (ht₀ : 0 ≤ t₀) (hε : 0 ≤ ε) (hhi : t₀ + ε ≤ T)
    (hψ_cont : ContinuousOn ψ (Icc 0 T))
    (huStar_cont : ContinuousOn uStar (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, ψ t ⬝ᵥ (B *ᵥ needleVariation uStar t₀ ε v t)) -
      (∫ t in (0 : ℝ)..T, ψ t ⬝ᵥ (B *ᵥ uStar t)) =
      ∫ t in t₀..(t₀ + ε), (ψ t ⬝ᵥ (B *ᵥ v) - ψ t ⬝ᵥ (B *ᵥ uStar t)) := by
  have hT : 0 ≤ T := by linarith
  have hu_int : IntervalIntegrable uStar volume 0 T := huStar_cont.intervalIntegrable_of_Icc hT
  have hnv_int : IntervalIntegrable (needleVariation uStar t₀ ε v) volume 0 T :=
    needleVariation_intervalIntegrable ht₀ hε hhi huStar_cont
  have hf1 : IntervalIntegrable (fun t => ψ t ⬝ᵥ (B *ᵥ needleVariation uStar t₀ ε v t)) volume 0 T :=
    intervalIntegrable_dotProduct_mulVec hT hψ_cont hnv_int
  have hf2 : IntervalIntegrable (fun t => ψ t ⬝ᵥ (B *ᵥ uStar t)) volume 0 T :=
    intervalIntegrable_dotProduct_mulVec hT hψ_cont hu_int
  rw [← intervalIntegral.integral_sub hf1 hf2]
  let d : ℝ → ℝ := fun t => ψ t ⬝ᵥ (B *ᵥ needleVariation uStar t₀ ε v t) - ψ t ⬝ᵥ (B *ᵥ uStar t)
  have hd_int : IntervalIntegrable d volume 0 T := hf1.sub hf2
  have hd_0_t₀ : IntervalIntegrable d volume 0 t₀ :=
    hd_int.mono_set (by rw [uIcc_of_le hT, uIcc_of_le ht₀]; exact Icc_subset_Icc_right (by linarith))
  have hd_t₀_T : IntervalIntegrable d volume t₀ T :=
    hd_int.mono_set (by rw [uIcc_of_le hT, uIcc_of_le (by linarith : t₀ ≤ T)]; exact Icc_subset_Icc_left ht₀)
  have hd_t₀_hi : IntervalIntegrable d volume t₀ (t₀ + ε) :=
    hd_int.mono_set (by rw [uIcc_of_le hT, uIcc_of_le (by linarith : t₀ ≤ t₀ + ε)]; exact Icc_subset_Icc ht₀ hhi)
  have hd_hi_T : IntervalIntegrable d volume (t₀ + ε) T :=
    hd_int.mono_set (by rw [uIcc_of_le hT, uIcc_of_le hhi]; exact Icc_subset_Icc_left (by linarith))
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hd_0_t₀ hd_t₀_T
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hd_t₀_hi hd_hi_T
  change ∫ t in (0 : ℝ)..T, d t = _
  rw [← hsplit1, ← hsplit2]
  have hzero1 : ∫ t in (0 : ℝ)..t₀, d t = 0 := by
    calc ∫ t in (0 : ℝ)..t₀, d t
        = ∫ _ in (0 : ℝ)..t₀, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ t ∂volume, t ≠ t₀ := by rw [ae_iff]; simp
          filter_upwards [hne] with t ht hmem
          rw [uIoc_of_le ht₀] at hmem
          have hlt : t < t₀ := lt_of_le_of_ne hmem.2 ht
          simp [d, needleVariation, not_le.mpr hlt]
      _ = 0 := intervalIntegral.integral_zero
  have hzero3 : ∫ t in (t₀ + ε)..T, d t = 0 := by
    calc ∫ t in (t₀ + ε)..T, d t
        = ∫ _ in (t₀ + ε)..T, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with t hmem
          rw [uIoc_of_le hhi] at hmem
          simp [d, needleVariation, not_le.mpr hmem.1]
      _ = 0 := intervalIntegral.integral_zero
  have hmid : ∫ t in t₀..(t₀ + ε), d t =
      ∫ t in t₀..(t₀ + ε), (ψ t ⬝ᵥ (B *ᵥ v) - ψ t ⬝ᵥ (B *ᵥ uStar t)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith : t₀ ≤ t₀ + ε)] at ht
    simp [d, needleVariation, ht.1, ht.2]
  rw [hzero1, hzero3, hmid]
  ring

/-- **Pontryagin Maximum Principle for Linear Systems — Necessity via Needle Variations
(1956, §§1–2).**
If `(x*, u*)` has continuous control `u*` on `[0, T]` (`0 < T`) taking values in `U`, and
maximizes the terminal payoff `c ⬝ᵥ x(T)` over all admissible Carathéodory trajectories `(x, u)`
with `x(0) = x*(0)`, then along the adjoint trajectory `ψ` (`ψ' = -Aᵀ ψ`, `ψ(T) = c`),
`u*(t)` maximizes the Pontryagin Hamiltonian over `U` at EVERY `t ∈ [0, T]`. -/
theorem pontryagin_max_principle_linear_nec
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {U : Set (Fin m → ℝ)} {c : Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    {xStar ψ : ℝ → Fin n → ℝ} {uStar : ℝ → Fin m → ℝ}
    (hStar : IsLinearControlTrajectory A B T xStar uStar)
    (huStar_cont : ContinuousOn uStar (Icc 0 T))
    (huStar_U : ∀ t ∈ Icc 0 T, uStar t ∈ U)
    (hψ : ∀ t ∈ Icc 0 T, HasDerivAt ψ (-(Aᵀ *ᵥ ψ t)) t)
    (hψT : ψ T = c)
    (hopt : ∀ x u, IsLinearControlTrajectory A B T x u → x 0 = xStar 0 →
      (∀ t ∈ Icc 0 T, u t ∈ U) → c ⬝ᵥ x T ≤ c ⬝ᵥ xStar T) :
    ∀ t₀ ∈ Icc 0 T, ∀ v ∈ U,
      pontryaginH A B (ψ t₀) (xStar t₀) v ≤ pontryaginH A B (ψ t₀) (xStar t₀) (uStar t₀) := by
  have hψ_cont : ContinuousOn ψ (Icc 0 T) := fun t ht => (hψ t ht).continuousAt.continuousWithinAt
  have hBu_cont : ContinuousOn (fun t => B *ᵥ uStar t) (Icc 0 T) := continuousOn_mulVec huStar_cont
  have hψBu_cont : ContinuousOn (fun t => ψ t ⬝ᵥ (B *ᵥ uStar t)) (Icc 0 T) := by
    simp only [dotProduct]
    exact continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hψ_cont).mul
        ((continuous_apply i).comp_continuousOn hBu_cont)
  have hinner : ∀ t₀ ∈ Ico 0 T, ∀ v ∈ U,
      ψ t₀ ⬝ᵥ (B *ᵥ v) ≤ ψ t₀ ⬝ᵥ (B *ᵥ uStar t₀) := by
    intro t₀ ht₀ v hv
    by_contra hlt
    push Not at hlt
    let h : ℝ → ℝ := fun t => ψ t ⬝ᵥ (B *ᵥ v) - ψ t ⬝ᵥ (B *ᵥ uStar t)
    have hh_pos : 0 < h t₀ := sub_pos.mpr hlt
    have hh_cont : ContinuousOn h (Icc 0 T) := by
      have h1 : ContinuousOn (fun t => ψ t ⬝ᵥ (B *ᵥ v)) (Icc 0 T) := by
        simp only [dotProduct]
        exact continuousOn_finsetSum _ fun i _ =>
          ((continuous_apply i).comp_continuousOn hψ_cont).mul continuousOn_const
      exact h1.sub hψBu_cont
    -- By continuity of h on [0, T], h(t) > h(t₀) / 2 on [t₀, t₀ + ε] for small ε > 0
    have hcont_at : ContinuousWithinAt h (Icc 0 T) t₀ := hh_cont t₀ ⟨ht₀.1, ht₀.2.le⟩
    have hmem_nhds : h ⁻¹' Ioi (h t₀ / 2) ∈ 𝓝[Icc 0 T] t₀ :=
      hcont_at (Ioi_mem_nhds (half_lt_self hh_pos))
    rcases Metric.mem_nhdsWithin_iff.mp hmem_nhds with ⟨δ, hδ_pos, hδ⟩
    let ε : ℝ := min (T - t₀) (δ / 2)
    have hε_pos : 0 < ε := lt_min (sub_pos.mpr ht₀.2) (half_pos hδ_pos)
    have hhi : t₀ + ε ≤ T := by linarith [min_le_left (T - t₀) (δ / 2)]
    have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_right (T - t₀) (δ / 2)) (half_lt_self hδ_pos)
    -- Construct the needle-perturbed trajectory and apply optimality + adjoint duality
    let uε := needleVariation uStar t₀ ε v
    have huε_int : IntervalIntegrable uε volume 0 T :=
      needleVariation_intervalIntegrable ht₀.1 hε_pos.le hhi huStar_cont
    obtain ⟨xε, hxε_traj, hxε0⟩ := exists_linearControlTrajectory A B hT.le (xStar 0) huε_int
    have hopt_le : c ⬝ᵥ xε T ≤ c ⬝ᵥ xStar T :=
      hopt xε uε hxε_traj hxε0 (needleVariation_mem huStar_U hv)
    have hdual_ε := adjoint_duality_integral hT.le hxε_traj hψ
    have hdual_star := adjoint_duality_integral hT.le hStar hψ
    rw [hψT, hxε0] at hdual_ε
    rw [hψT] at hdual_star
    have hint_nonpos : ∫ t in t₀..(t₀ + ε), h t ≤ 0 := by
      have hsub := needleVariation_integral_sub (B := B) (v := v) ht₀.1 hε_pos.le hhi
        hψ_cont huStar_cont
      have hdiff_eq : c ⬝ᵥ xε T - c ⬝ᵥ xStar T = ∫ t in t₀..(t₀ + ε), h t := by
        calc c ⬝ᵥ xε T - c ⬝ᵥ xStar T
            = (c ⬝ᵥ xε T - ψ 0 ⬝ᵥ xStar 0) - (c ⬝ᵥ xStar T - ψ 0 ⬝ᵥ xStar 0) := by ring
          _ = (∫ t in (0 : ℝ)..T, ψ t ⬝ᵥ (B *ᵥ uε t)) -
                (∫ t in (0 : ℝ)..T, ψ t ⬝ᵥ (B *ᵥ uStar t)) := by rw [hdual_ε, hdual_star]
          _ = ∫ t in t₀..(t₀ + ε), h t := hsub
      linarith
    -- On the other hand, ∫_{t₀}^{t₀+ε} h(t) dt ≥ (h(t₀)/2) * ε > 0
    have hint_pos : 0 < ∫ t in t₀..(t₀ + ε), h t := by
      have hlow : (h t₀ / 2) * ε ≤ ∫ t in t₀..(t₀ + ε), h t := by
        have hconst : ∫ _ in t₀..(t₀ + ε), (h t₀ / 2) = (h t₀ / 2) * ε := by
          simp [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hconst]
        refine intervalIntegral.integral_mono_on (by linarith : t₀ ≤ t₀ + ε)
          intervalIntegrable_const
          ((hh_cont.mono (Icc_subset_Icc ht₀.1 hhi)).intervalIntegrable_of_Icc (by linarith))
          fun t ht => ?_
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2]
        exact le_of_lt (hδ ⟨hdist, ⟨ht₀.1.trans ht.1, ht.2.trans hhi⟩⟩)
      exact lt_of_lt_of_le (mul_pos (half_pos hh_pos) hε_pos) hlow
    linarith
  -- Extend from [0, T) to [0, T] by continuity at t₀ = T
  intro t₀ ht₀ v hv
  have hle : ψ t₀ ⬝ᵥ (B *ᵥ v) ≤ ψ t₀ ⬝ᵥ (B *ᵥ uStar t₀) := by
    rcases eq_or_lt_of_le ht₀.2 with hEq | hlt
    · rw [hEq]
      have h1 : ContinuousWithinAt (fun t => ψ t ⬝ᵥ (B *ᵥ v)) (Ico 0 T) T := by
        refine ContinuousWithinAt.mono ?_ Ico_subset_Icc_self
        have hcont : ContinuousOn (fun t => ψ t ⬝ᵥ (B *ᵥ v)) (Icc 0 T) := by
          simp only [dotProduct]
          exact continuousOn_finsetSum _ fun i _ =>
            ((continuous_apply i).comp_continuousOn hψ_cont).mul continuousOn_const
        exact hcont T ⟨hT.le, le_rfl⟩
      have h2 : ContinuousWithinAt (fun t => ψ t ⬝ᵥ (B *ᵥ uStar t)) (Ico 0 T) T :=
        (hψBu_cont T ⟨hT.le, le_rfl⟩).mono Ico_subset_Icc_self
      have hne : (𝓝[Ico 0 T] T).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hT.ne]
        exact ⟨hT.le, le_rfl⟩
      exact le_of_tendsto_of_tendsto h1 h2
        (eventually_nhdsWithin_of_forall fun t ht => hinner t ht v hv)
    · exact hinner t₀ ⟨ht₀.1, hlt⟩ v hv
  simp only [pontryaginH, dotProduct_add]
  linarith

/-- **Pontryagin Maximum Principle for Linear Systems — Full Necessary and Sufficient
Characterization (1956, §§1–2).** -/
theorem pontryagin_max_principle_linear_iff
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {U : Set (Fin m → ℝ)} {c : Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    {xStar ψ : ℝ → Fin n → ℝ} {uStar : ℝ → Fin m → ℝ}
    (hStar : IsLinearControlTrajectory A B T xStar uStar)
    (huStar_cont : ContinuousOn uStar (Icc 0 T))
    (huStar_U : ∀ t ∈ Icc 0 T, uStar t ∈ U)
    (hψ : ∀ t ∈ Icc 0 T, HasDerivAt ψ (-(Aᵀ *ᵥ ψ t)) t)
    (hψT : ψ T = c) :
    (∀ x u, IsLinearControlTrajectory A B T x u → x 0 = xStar 0 →
      (∀ t ∈ Icc 0 T, u t ∈ U) → c ⬝ᵥ x T ≤ c ⬝ᵥ xStar T) ↔
    (∀ t ∈ Icc 0 T, ∀ v ∈ U,
      pontryaginH A B (ψ t) (xStar t) v ≤ pontryaginH A B (ψ t) (xStar t) (uStar t)) :=
  ⟨fun hopt => pontryagin_max_principle_linear_nec hT hStar huStar_cont huStar_U hψ hψT hopt,
   fun hmax _ _ htraj hx0 huU =>
     pontryagin_max_principle_linear_suff hT.le hStar hψ hψT hmax htraj hx0 huU⟩

end LinearControl

/-! ### Section 3: Conservation of the Pontryagin Hamiltonian Along Autonomous Extremals (§§1–2) -/

section AutonomousHamiltonian

variable {n m : ℕ}

/-- The nonlinear **Pontryagin Hamiltonian** for an autonomous control system `x' = f(x, u)`:
`H(ψ, x, u) = ψ ⬝ᵥ f(x, u)`. -/
def nonlinearPontryaginH (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (ψ x : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  ψ ⬝ᵥ f x u

/-- **Conservation of the Pontryagin Hamiltonian (pointwise derivative, 1956, §§1–2).**
Along a `C¹` autonomous system `x' = f(x, u)` with adjoint `ψ' = -(D_x f(x, u))ᵀ ψ`
(expressed coordinate-freely as `∀ v, ψ' ⬝ᵥ v = -(ψ(t) ⬝ᵥ D_x v)`) and smooth control `u`
satisfying the stationarity condition `ψ(t) ⬝ᵥ D_u (u'(t)) = 0` (which holds both for constant
controls and for interior maximizers where `D_u H = 0`), the time derivative of
`H(ψ(t), x(t), u(t))` vanishes identically. -/
theorem pontryagin_hamiltonian_hasDerivAt_zero
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x ψ : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {ψ' : Fin n → ℝ} {u' : Fin m → ℝ} {t : ℝ}
    {Dx : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {Du : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hf : HasFDerivAt (fun p : (Fin n → ℝ) × (Fin m → ℝ) => f p.1 p.2)
      (Dx.comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) +
       Du.comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ))) (x t, u t))
    (hx : HasDerivAt x (f (x t) (u t)) t)
    (hu : HasDerivAt u u' t)
    (hψ : HasDerivAt ψ ψ' t)
    (hadj : ∀ v : Fin n → ℝ, ψ' ⬝ᵥ v = -(ψ t ⬝ᵥ Dx v))
    (hstat : ψ t ⬝ᵥ Du u' = 0) :
    HasDerivAt (fun s => nonlinearPontryaginH f (ψ s) (x s) (u s)) 0 t := by
  have hcomp : HasDerivAt (fun s => f (x s) (u s)) (Dx (f (x t) (u t)) + Du u') t := by
    have hpair : HasDerivAt (fun s => (x s, u s)) (f (x t) (u t), u') t := hx.prodMk hu
    have h0 := hf.comp_hasDerivAt t hpair
    simpa [Function.comp_def] using h0
  have hH := hasDerivAt_dotProduct hψ hcomp
  have hzero : ψ' ⬝ᵥ f (x t) (u t) + ψ t ⬝ᵥ (Dx (f (x t) (u t)) + Du u') = 0 := by
    rw [hadj (f (x t) (u t)), dotProduct_add, hstat]
    ring
  simpa only [nonlinearPontryaginH, hzero] using hH

/-- **Conservation of the Pontryagin Hamiltonian Along Autonomous Extremals (1956, §§1–2).**
If `(x, ψ, u)` satisfies the autonomous state, adjoint, and stationarity equations on `[a, b]`,
then `H(ψ(t), x(t), u(t))` is constant on `[a, b]`. -/
theorem pontryagin_hamiltonian_const
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x ψ : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {a b : ℝ}
    {Dx : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {Du : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {ψ' : ℝ → Fin n → ℝ} {u' : ℝ → Fin m → ℝ}
    (hf : ∀ t ∈ Icc a b, HasFDerivAt (fun p : (Fin n → ℝ) × (Fin m → ℝ) => f p.1 p.2)
      ((Dx t).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) +
       (Du t).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ))) (x t, u t))
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (f (x t) (u t)) t)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t)
    (hadj : ∀ t ∈ Icc a b, ∀ v : Fin n → ℝ, ψ' t ⬝ᵥ v = -(ψ t ⬝ᵥ Dx t v))
    (hstat : ∀ t ∈ Icc a b, ψ t ⬝ᵥ Du t (u' t) = 0) :
    ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
      nonlinearPontryaginH f (ψ t₁) (x t₁) (u t₁) =
      nonlinearPontryaginH f (ψ t₂) (x t₂) (u t₂) := by
  let H : ℝ → ℝ := fun s => nonlinearPontryaginH f (ψ s) (x s) (u s)
  have hH_deriv : ∀ t ∈ Icc a b, HasDerivAt H 0 t := fun t ht =>
    pontryagin_hamiltonian_hasDerivAt_zero (hf t ht) (hx t ht) (hu t ht) (hψ t ht)
      (hadj t ht) (hstat t ht)
  intro t₁ ht₁ t₂ ht₂
  rcases eq_or_lt_of_le (ht₁.1.trans ht₁.2) with hab | hab
  · have hEq : t₁ = t₂ := by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    rw [hEq]
  · exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hH_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hd := (hH_deriv t ht).hasFDerivAt.hasFDerivWithinAt (s := Icc a b)
        rw [hd.fderivWithin (uniqueDiffOn_Icc hab t ht)]
        ext; simp)
      ht₁ ht₂

/-- Corollary: along any arc with **constant control** `u(t) = u₀` (such as each arc of a
bang–bang control), the autonomous Pontryagin Hamiltonian `H(ψ(t), x(t), u₀)` is conserved. -/
theorem pontryagin_hamiltonian_const_of_const_control
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x ψ : ℝ → Fin n → ℝ} {u₀ : Fin m → ℝ} {a b : ℝ}
    {Dx : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {Du : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {ψ' : ℝ → Fin n → ℝ}
    (hf : ∀ t ∈ Icc a b, HasFDerivAt (fun p : (Fin n → ℝ) × (Fin m → ℝ) => f p.1 p.2)
      ((Dx t).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) +
       (Du t).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ))) (x t, u₀))
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (f (x t) u₀) t)
    (hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t)
    (hadj : ∀ t ∈ Icc a b, ∀ v : Fin n → ℝ, ψ' t ⬝ᵥ v = -(ψ t ⬝ᵥ Dx t v)) :
    ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
      nonlinearPontryaginH f (ψ t₁) (x t₁) u₀ =
      nonlinearPontryaginH f (ψ t₂) (x t₂) u₀ :=
  pontryagin_hamiltonian_const hf hx (fun t _ => hasDerivAt_const t u₀) hψ hadj
    (fun t _ => by simp)

end AutonomousHamiltonian

/-! ### Section 4: Time-Optimal Bang–Bang Control of the Double Integrator (§§2–3) -/

section DoubleIntegrator

/-- State matrix `A = !![0, 1; 0, 0]` of the canonical double integrator `x₁' = x₂`, `x₂' = u`. -/
def doubleIntA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Control matrix `B = !![0; 1]` of the canonical double integrator `x₁' = x₂`, `x₂' = u`. -/
def doubleIntB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- **Exact adjoint solution for the double integrator (1956, §§2–3).**
A function `ψ : ℝ → Fin 2 → ℝ` satisfies the adjoint equation `ψ' = -doubleIntAᵀ *ᵥ ψ`
everywhere on `ℝ` if and only if `ψ₁(t) = c₁` and `ψ₂(t) = c₂ - c₁ t` for constants `c₁, c₂`. -/
theorem doubleIntegrator_adjoint_solution (ψ : ℝ → Fin 2 → ℝ) :
    (∀ t : ℝ, HasDerivAt ψ (-(doubleIntAᵀ *ᵥ ψ t)) t) ↔
    ∃ c₁ c₂ : ℝ, ∀ t : ℝ, ψ t 0 = c₁ ∧ ψ t 1 = c₂ - c₁ * t := by
  constructor
  · intro hψ
    refine ⟨ψ 0 0, ψ 0 1, fun t => ?_⟩
    have h0_deriv : ∀ s : ℝ, HasDerivAt (fun r => ψ r 0) 0 s := fun s => by
      have h := (hasDerivAt_pi.mp (hψ s)) 0
      simpa [doubleIntA, mulVec, dotProduct, Fin.sum_univ_two] using h
    have h0_const : ∀ s : ℝ, ψ s 0 = ψ 0 0 := fun s =>
      is_const_of_deriv_eq_zero (fun r => (h0_deriv r).differentiableAt)
        (fun r => (h0_deriv r).deriv) s 0
    have h1_deriv : ∀ s : ℝ, HasDerivAt (fun r => ψ r 1 + ψ 0 0 * r) 0 s := fun s => by
      have h := (hasDerivAt_pi.mp (hψ s)) 1
      have h1 : HasDerivAt (fun r => ψ r 1) (-(ψ s 0)) s := by
        simpa [doubleIntA, mulVec, dotProduct, Fin.sum_univ_two] using h
      rw [h0_const s] at h1
      have hlin : HasDerivAt (fun r => ψ 0 0 * r) (ψ 0 0) s := by
        simpa using (hasDerivAt_id s).const_mul (ψ 0 0)
      simpa using h1.fun_add hlin
    have h1_const := is_const_of_deriv_eq_zero (fun r => (h1_deriv r).differentiableAt)
      (fun r => (h1_deriv r).deriv) t 0
    simp only [mul_zero, add_zero] at h1_const
    exact ⟨h0_const t, by linarith⟩
  · rintro ⟨c₁, c₂, hψ⟩ t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h0 : HasDerivAt (fun s => ψ s 0) 0 t := by
        have heq : (fun s => ψ s 0) = fun _ => c₁ := funext fun s => (hψ s).1
        rw [heq]; exact hasDerivAt_const t c₁
      simpa [doubleIntA, mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h1 : HasDerivAt (fun s => ψ s 1) (-c₁) t := by
        have heq : (fun s => ψ s 1) = fun s => c₂ - c₁ * s := funext fun s => (hψ s).2
        rw [heq]
        simpa using ((hasDerivAt_id t).const_mul c₁).const_sub c₂
      simpa [doubleIntA, mulVec, dotProduct, Fin.sum_univ_two, (hψ t).1] using h1

/-- **At-most-one-switch lemma for the double integrator (1956, §§2–3).**
For any nontrivial adjoint solution `(c₁, c₂) ≠ (0, 0)`, the switching function
`ψ₂(t) = c₂ - c₁ t` has at most one zero on `ℝ`. -/
theorem doubleIntegrator_switching_at_most_one_zero {c₁ c₂ : ℝ} (hne : c₁ ≠ 0 ∨ c₂ ≠ 0)
    {t₁ t₂ : ℝ} (h1 : c₂ - c₁ * t₁ = 0) (h2 : c₂ - c₁ * t₂ = 0) : t₁ = t₂ := by
  by_cases hc₁ : c₁ = 0
  · subst hc₁
    simp only [zero_mul, sub_zero] at h1
    rcases hne with h | h
    · exact absurd rfl h
    · exact absurd h1 h
  · have hmul : c₁ * (t₁ - t₂) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h hc₁
    · linarith

/-- The **switching functional** `a + (1/2) b |b|`: its zero level set is Pontryagin's
parabolic switching curve `Γ = {(a, b) | a = -(1/2) b |b|}`. -/
noncomputable def switchingFunc (a b : ℝ) : ℝ :=
  a + (1 / 2) * b * |b|

/-- Pontryagin's **parabolic switching curve** `Γ = {(a, b) | a + (1/2) b |b| = 0}` separating
the `+1` acceleration region from the `-1` braking region. -/
def switchingCurve : Set (ℝ × ℝ) :=
  {p | switchingFunc p.1 p.2 = 0}

lemma switchingFunc_neg (a b : ℝ) : switchingFunc (-a) (-b) = -switchingFunc a b := by
  unfold switchingFunc
  rw [abs_neg]
  ring

/-- The exact **first-arc duration (switching time)** `t₁(a, b)` for the time-optimal bang–bang
control of the double integrator steering `(a, b)` to `(0, 0)`. -/
noncomputable def switchTime (a b : ℝ) : ℝ :=
  if 0 ≤ switchingFunc a b then
    b + Real.sqrt (a + b ^ 2 / 2)
  else
    -b + Real.sqrt (-a + b ^ 2 / 2)

/-- The exact **minimum-time value function** `T*(a, b)` for steering `(a, b)` to `(0, 0)`
under `x₁' = x₂`, `x₂' = u`, `|u| ≤ 1`. -/
noncomputable def minTime (a b : ℝ) : ℝ :=
  if 0 ≤ switchingFunc a b then
    b + 2 * Real.sqrt (a + b ^ 2 / 2)
  else
    -b + 2 * Real.sqrt (-a + b ^ 2 / 2)

/-- Pontryagin's **time-optimal 1-switch bang–bang control** `u*(t) ∈ {-1, +1}` steering
`(a, b)` to `(0, 0)` in exact time `minTime a b`. -/
noncomputable def optimalBangBangControl (a b : ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ switchingFunc a b then
    if t < switchTime a b then -1 else 1
  else
    if t < switchTime a b then 1 else -1

lemma optimalBangBangControl_abs_eq_one (a b t : ℝ) :
    |optimalBangBangControl a b t| = 1 := by
  unfold optimalBangBangControl
  split_ifs <;> norm_num

lemma optimalBangBangControl_abs_le_one (a b t : ℝ) :
    |optimalBangBangControl a b t| ≤ 1 :=
  (optimalBangBangControl_abs_eq_one a b t).le

/-- Explicit verification of Pontryagin's Maximum Principle for the double integrator:
with the switching costate `ψ(t) = if 0 ≤ switchingFunc a b then ![-1, t - t₁] else ![1, t₁ - t]`,
`optimalBangBangControl a b t` maximizes the Pontryagin Hamiltonian over `|v| ≤ 1` for every `t`. -/
theorem doubleIntegrator_bangBang_maximizes_H (a b : ℝ) (x : Fin 2 → ℝ) (t v : ℝ)
    (hv : |v| ≤ 1) :
    let ψ : Fin 2 → ℝ :=
      if 0 ≤ switchingFunc a b then ![-1, t - switchTime a b] else ![1, switchTime a b - t]
    pontryaginH doubleIntA doubleIntB ψ x ![v] ≤
      pontryaginH doubleIntA doubleIntB ψ x ![optimalBangBangControl a b t] := by
  intro ψ
  have hv_lo : -1 ≤ v := (abs_le.mp hv).1
  have hv_hi : v ≤ 1 := (abs_le.mp hv).2
  dsimp only [ψ, optimalBangBangControl]
  split_ifs with hreg hlt hlt2
  · simp only [pontryaginH, dotProduct, doubleIntA, doubleIntB, mulVec, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Pi.add_apply]
    nlinarith
  · push Not at hlt
    simp only [pontryaginH, dotProduct, doubleIntA, doubleIntB, mulVec, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Pi.add_apply]
    nlinarith
  · simp only [pontryaginH, dotProduct, doubleIntA, doubleIntB, mulVec, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Pi.add_apply]
    nlinarith
  · push Not at hlt2
    simp only [pontryaginH, dotProduct, doubleIntA, doubleIntB, mulVec, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Pi.add_apply]
    nlinarith

/-- Algebraic core on the upper region `a + (1/2) b |b| ≥ 0`: nonnegativity of the radicand,
`t₁ ≥ 0`, and the fundamental Pontryagin duality identity
`a + t₁ * b = (1/2) t₁² + (1/2) t₂²`. -/
lemma doubleIntegrator_upper_identities {a b : ℝ} (h : 0 ≤ switchingFunc a b) :
    0 ≤ a + b ^ 2 / 2 ∧
    0 ≤ b + Real.sqrt (a + b ^ 2 / 2) ∧
    a + (b + Real.sqrt (a + b ^ 2 / 2)) * b =
      (1 / 2) * (b + Real.sqrt (a + b ^ 2 / 2)) ^ 2 +
      (1 / 2) * (Real.sqrt (a + b ^ 2 / 2)) ^ 2 := by
  unfold switchingFunc at h
  have hrad : 0 ≤ a + b ^ 2 / 2 := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb] at h; linarith
    · rw [abs_of_nonpos hb] at h; nlinarith
  have ht₁ : 0 ≤ b + Real.sqrt (a + b ^ 2 / 2) := by
    rcases le_total 0 b with hb | hb
    · linarith [Real.sqrt_nonneg (a + b ^ 2 / 2)]
    · rw [abs_of_nonpos hb] at h
      have hsq : (-b) ^ 2 ≤ a + b ^ 2 / 2 := by nlinarith
      have hle : -b ≤ Real.sqrt (a + b ^ 2 / 2) := by
        rw [← Real.sqrt_sq (neg_nonneg.mpr hb)]
        exact Real.sqrt_le_sqrt hsq
      linarith
  have hsq_eq : (Real.sqrt (a + b ^ 2 / 2)) ^ 2 = a + b ^ 2 / 2 := Real.sq_sqrt hrad
  refine ⟨hrad, ht₁, ?_⟩
  nlinarith

lemma switchTime_nonneg (a b : ℝ) : 0 ≤ switchTime a b := by
  unfold switchTime
  split_ifs with h
  · exact (doubleIntegrator_upper_identities h).2.1
  · have hneg : 0 ≤ switchingFunc (-a) (-b) := by
      rw [switchingFunc_neg]; linarith
    simpa [neg_sq] using (doubleIntegrator_upper_identities hneg).2.1

lemma minTime_nonneg (a b : ℝ) : 0 ≤ minTime a b := by
  unfold minTime
  split_ifs with h
  · linarith [(doubleIntegrator_upper_identities h).2.1, Real.sqrt_nonneg (a + b ^ 2 / 2)]
  · have hneg : 0 ≤ switchingFunc (-a) (-b) := by rw [switchingFunc_neg]; linarith
    have h1 := (doubleIntegrator_upper_identities hneg).2.1
    simp only [neg_sq] at h1
    linarith [Real.sqrt_nonneg (-a + b ^ 2 / 2)]

lemma switchTime_le_minTime (a b : ℝ) : switchTime a b ≤ minTime a b := by
  unfold switchTime minTime
  split_ifs
  · linarith [Real.sqrt_nonneg (a + b ^ 2 / 2)]
  · linarith [Real.sqrt_nonneg (-a + b ^ 2 / 2)]

/-- Symmetry of the minimum-time value function under `(a, b) ↦ (-a, -b)`. -/
lemma minTime_neg (a b : ℝ) : minTime (-a) (-b) = minTime a b := by
  unfold minTime
  rw [switchingFunc_neg]
  by_cases h : 0 ≤ switchingFunc a b
  · by_cases h0 : switchingFunc a b = 0
    · simp only [h0, neg_zero, le_refl, ↓reduceIte, neg_sq]
      unfold switchingFunc at h0
      rcases le_total 0 b with hb | hb
      · rw [abs_of_nonneg hb] at h0
        have ha : a = -(b ^ 2 / 2) := by linarith
        rw [ha]
        have h1 : Real.sqrt (-(b ^ 2 / 2) + b ^ 2 / 2) = 0 := by norm_num
        have h2 : Real.sqrt (- -(b ^ 2 / 2) + b ^ 2 / 2) = b := by
          have : - -(b ^ 2 / 2) + b ^ 2 / 2 = b ^ 2 := by ring
          rw [this, Real.sqrt_sq hb]
        rw [h1, h2]; ring
      · rw [abs_of_nonpos hb] at h0
        have ha : a = b ^ 2 / 2 := by linarith
        rw [ha]
        have h1 : Real.sqrt (-(b ^ 2 / 2) + b ^ 2 / 2) = 0 := by norm_num
        have h2 : Real.sqrt (b ^ 2 / 2 + b ^ 2 / 2) = -b := by
          have : b ^ 2 / 2 + b ^ 2 / 2 = (-b) ^ 2 := by ring
          rw [this, Real.sqrt_sq (neg_nonneg.mpr hb)]
        rw [h1, h2]; ring
    · have hpos : 0 < switchingFunc a b := lt_of_le_of_ne h (Ne.symm h0)
      have hneg : ¬ (0 ≤ -switchingFunc a b) := by linarith
      simp [h, hneg]
  · have hpos : 0 ≤ -switchingFunc a b := by linarith
    simp [h, hpos]

/-- Carathéodory trajectory predicate for the double integrator `x₁' = x₂`, `x₂' = u` on `[0, T]`
starting at `(x₁(0), x₂(0)) = (a, b)`. -/
def IsDoubleIntegratorTraj (a b T : ℝ) (x₁ x₂ u : ℝ → ℝ) : Prop :=
  IntervalIntegrable u volume 0 T ∧
  (∀ t ∈ Icc 0 T, x₂ t = b + ∫ s in (0 : ℝ)..t, u s) ∧
  (∀ t ∈ Icc 0 T, x₁ t = a + ∫ s in (0 : ℝ)..t, x₂ s)

/-- Equivalence between `IsDoubleIntegratorTraj` and the general matrix linear control
trajectory predicate `IsLinearControlTrajectory doubleIntA doubleIntB`. -/
theorem isDoubleIntegratorTraj_iff_isLinearControlTrajectory
    {a b T : ℝ} (hT : 0 ≤ T) {x₁ x₂ u : ℝ → ℝ} :
    IsDoubleIntegratorTraj a b T x₁ x₂ u ↔
    (IsLinearControlTrajectory doubleIntA doubleIntB T
        (fun t => ![x₁ t, x₂ t]) (fun t => ![u t]) ∧
      x₁ 0 = a ∧ x₂ 0 = b) := by
  constructor
  · rintro ⟨hu, hx₂, hx₁⟩
    have hx₂_cont : ContinuousOn x₂ (Icc 0 T) := by
      have hp := intervalIntegral.continuousOn_primitive_interval' hu left_mem_uIcc
      rw [uIcc_of_le hT] at hp
      exact (continuousOn_const.add hp).congr fun t ht => hx₂ t ht
    have hx₂_int : IntervalIntegrable x₂ volume 0 T := hx₂_cont.intervalIntegrable_of_Icc hT
    have hx₁_cont : ContinuousOn x₁ (Icc 0 T) := by
      have hp := intervalIntegral.continuousOn_primitive_interval' hx₂_int left_mem_uIcc
      rw [uIcc_of_le hT] at hp
      exact (continuousOn_const.add hp).congr fun t ht => hx₁ t ht
    have hx_cont : ContinuousOn (fun t => ![x₁ t, x₂ t]) (Icc 0 T) := by
      refine continuousOn_pi.mpr fun i => ?_
      fin_cases i
      · exact hx₁_cont
      · exact hx₂_cont
    have hu_vec : IntervalIntegrable (fun t => ![u t]) volume 0 T := by
      rw [intervalIntegrable_fin_iff]
      intro i; fin_cases i; exact hu
    have ha0 : x₁ 0 = a := by simpa using hx₁ 0 ⟨le_rfl, hT⟩
    have hb0 : x₂ 0 = b := by simpa using hx₂ 0 ⟨le_rfl, hT⟩
    refine ⟨⟨hx_cont, hu_vec, fun t ht => ?_⟩, ha0, hb0⟩
    have hvec_int : IntervalIntegrable
        (fun s => doubleIntA *ᵥ ![x₁ s, x₂ s] + doubleIntB *ᵥ ![u s]) volume 0 t :=
      (intervalIntegrable_mulVec_add hT hx_cont hu_vec).mono_set
        (by rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
    ext i
    rw [Pi.add_apply]
    have hproj := ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) i) hvec_int
    simp only [ContinuousLinearMap.proj_apply] at hproj
    rw [← hproj]
    fin_cases i
    · simpa [ha0, doubleIntA, doubleIntB, mulVec, dotProduct, Fin.sum_univ_two] using hx₁ t ht
    · simpa [hb0, doubleIntA, doubleIntB, mulVec, dotProduct, Fin.sum_univ_two] using hx₂ t ht
  · rintro ⟨⟨hx_cont, hu_vec, hxeq⟩, ha0, hb0⟩
    have hu : IntervalIntegrable u volume 0 T := by
      simpa using intervalIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)) hu_vec
    refine ⟨hu, fun t ht => ?_, fun t ht => ?_⟩
    · have hvec_int : IntervalIntegrable
          (fun s => doubleIntA *ᵥ ![x₁ s, x₂ s] + doubleIntB *ᵥ ![u s]) volume 0 t :=
        (intervalIntegrable_mulVec_add hT hx_cont hu_vec).mono_set
          (by rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
      have h1 := congr_fun (hxeq t ht) 1
      have hproj := ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) hvec_int
      simp only [ContinuousLinearMap.proj_apply] at hproj
      change x₂ t = x₂ 0 +
        (∫ s in (0 : ℝ)..t, doubleIntA *ᵥ ![x₁ s, x₂ s] + doubleIntB *ᵥ ![u s]) 1 at h1
      rw [← hproj] at h1
      simpa [hb0, doubleIntA, doubleIntB, mulVec, dotProduct, Fin.sum_univ_two] using h1
    · have hvec_int : IntervalIntegrable
          (fun s => doubleIntA *ᵥ ![x₁ s, x₂ s] + doubleIntB *ᵥ ![u s]) volume 0 t :=
        (intervalIntegrable_mulVec_add hT hx_cont hu_vec).mono_set
          (by rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
      have h0 := congr_fun (hxeq t ht) 0
      have hproj := ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) hvec_int
      simp only [ContinuousLinearMap.proj_apply] at hproj
      change x₁ t = x₁ 0 +
        (∫ s in (0 : ℝ)..t, doubleIntA *ᵥ ![x₁ s, x₂ s] + doubleIntB *ᵥ ![u s]) 0 at h0
      rw [← hproj] at h0
      simpa [ha0, doubleIntA, doubleIntB, mulVec, dotProduct, Fin.sum_univ_two] using h0

/-- Helper: `∫ t in a..b, t = (b ^ 2 - a ^ 2) / 2`. -/
lemma integral_id_eq (a b : ℝ) : ∫ t in a..b, t = (b ^ 2 - a ^ 2) / 2 := by
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => s * s) (t + t) t := by
      simpa using (hasDerivAt_id t).fun_mul (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) ((t + t) / 2) t := by
      simpa [sq] using h1.div_const (2 : ℝ)
    simpa [add_halves] using h2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_id.intervalIntegrable a b)
  linarith

/-- Helper: exact integral `∫ t in 0..T, |t - t₁|` for `0 ≤ T` and `0 ≤ t₁`. -/
lemma integral_abs_sub_eq {t₁ T : ℝ} (ht₁ : 0 ≤ t₁) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, |t - t₁| =
      if T ≤ t₁ then t₁ * T - T ^ 2 / 2 else t₁ ^ 2 / 2 + (T - t₁) ^ 2 / 2 := by
  split_ifs with hle
  · have hcongr : ∫ t in (0 : ℝ)..T, |t - t₁| = ∫ t in (0 : ℝ)..T, (t₁ - t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hT] at ht
      rw [abs_of_nonpos (by linarith [ht.2])]
      ring
    have hid_int : IntervalIntegrable (fun t : ℝ => t) volume 0 T :=
      continuous_id.intervalIntegrable 0 T
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hid_int,
      intervalIntegral.integral_const, integral_id_eq]
    simp only [smul_eq_mul, sub_zero]
    ring
  · push Not at hle
    have hcont : Continuous (fun t : ℝ => |t - t₁|) :=
      continuous_abs.comp (continuous_id.sub continuous_const)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 t₁) (hcont.intervalIntegrable t₁ T)]
    have h1 : ∫ t in (0 : ℝ)..t₁, |t - t₁| = ∫ t in (0 : ℝ)..t₁, (t₁ - t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le ht₁] at ht
      rw [abs_of_nonpos (by linarith [ht.2])]; ring
    have h2 : ∫ t in t₁..T, |t - t₁| = ∫ t in t₁..T, (t - t₁) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hle.le] at ht
      rw [abs_of_nonneg (by linarith [ht.1])]
    have hid_0 : IntervalIntegrable (fun t : ℝ => t) volume 0 t₁ :=
      continuous_id.intervalIntegrable 0 t₁
    have hid_1 : IntervalIntegrable (fun t : ℝ => t) volume t₁ T :=
      continuous_id.intervalIntegrable t₁ T
    rw [h1, h2,
      intervalIntegral.integral_sub intervalIntegrable_const hid_0,
      intervalIntegral.integral_sub hid_1 intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      integral_id_eq, integral_id_eq]
    simp only [smul_eq_mul, sub_zero]
    ring

/-- Helper: constructive 1-switch bang–bang reachability on the upper region `0 ≤ switchingFunc a b`. -/
lemma doubleIntegrator_bangBang_reaches_origin_upper {a b : ℝ} (h : 0 ≤ switchingFunc a b) :
    ∃ x₁ x₂ : ℝ → ℝ,
      IsDoubleIntegratorTraj a b (minTime a b) x₁ x₂ (optimalBangBangControl a b) ∧
      x₁ 0 = a ∧ x₂ 0 = b ∧ x₁ (minTime a b) = 0 ∧ x₂ (minTime a b) = 0 := by
  let t₁ : ℝ := b + Real.sqrt (a + b ^ 2 / 2)
  let t₂ : ℝ := Real.sqrt (a + b ^ 2 / 2)
  let T : ℝ := b + 2 * t₂
  have hT_eq : minTime a b = T := by simp [minTime, h, T, t₂]
  have ht₁_eq : switchTime a b = t₁ := by simp [switchTime, h, t₁]
  have hrad : 0 ≤ a + b ^ 2 / 2 := (doubleIntegrator_upper_identities h).1
  have ht₁_nn : 0 ≤ t₁ := (doubleIntegrator_upper_identities h).2.1
  have ht₂_nn : 0 ≤ t₂ := Real.sqrt_nonneg _
  have ht₁_le_T : t₁ ≤ T := by dsimp [t₁, T]; linarith
  have hT_nn : 0 ≤ T := ht₁_nn.trans ht₁_le_T
  have hsq : t₂ ^ 2 = a + b ^ 2 / 2 := Real.sq_sqrt hrad
  -- Explicit piecewise-polynomial trajectory for u* = -1 on [0, t₁), +1 on [t₁, T]
  let x₂ : ℝ → ℝ := fun t => if t ≤ t₁ then b - t else (b - 2 * t₁) + t
  let x₁ : ℝ → ℝ := fun t =>
    if t ≤ t₁ then a + b * t - t ^ 2 / 2
    else (a + t₁ ^ 2) + (b - 2 * t₁) * t + t ^ 2 / 2
  have hu_eq : ∀ t : ℝ, optimalBangBangControl a b t = if t < t₁ then -1 else 1 := fun t => by
    simp [optimalBangBangControl, h, ht₁_eq]
  -- Integrability of u* on [0, T]
  have hu_int : IntervalIntegrable (optimalBangBangControl a b) volume 0 T := by
    have h1 : IntervalIntegrable (optimalBangBangControl a b) volume 0 t₁ := by
      refine (intervalIntegrable_const (c := (-1 : ℝ))).congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ t₁ := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with t ht hmem
      rw [uIoc_of_le ht₁_nn] at hmem
      simp [hu_eq t, lt_of_le_of_ne hmem.2 ht]
    have h2 : IntervalIntegrable (optimalBangBangControl a b) volume t₁ T := by
      refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t hmem
      rw [uIoc_of_le ht₁_le_T] at hmem
      simp [hu_eq t, not_lt.mpr hmem.1.le]
    exact h1.trans h2
  -- Verify x₂(t) = b + ∫₀^t u*(s) ds for all t ∈ [0, T]
  have hx₂_eq : ∀ t ∈ Icc 0 T, x₂ t = b + ∫ s in (0 : ℝ)..t, optimalBangBangControl a b s := by
    intro t ht
    by_cases hle : t ≤ t₁
    · have hint : ∫ s in (0 : ℝ)..t, optimalBangBangControl a b s = -t := by
        have hcongr : ∫ s in (0 : ℝ)..t, optimalBangBangControl a b s =
            ∫ _ in (0 : ℝ)..t, (-1 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ s ∂volume, s ≠ t₁ := by rw [ae_iff]; simp
          filter_upwards [hne] with s hs hmem
          rw [uIoc_of_le ht.1] at hmem
          simp [hu_eq s, lt_of_le_of_ne (hmem.2.trans hle) hs]
        rw [hcongr, intervalIntegral.integral_const]
        simp [smul_eq_mul]
      simp only [x₂, hle, ↓reduceIte, hint]
      ring
    · push Not at hle
      have hint1 : ∫ s in (0 : ℝ)..t₁, optimalBangBangControl a b s = -t₁ := by
        have hcongr : ∫ s in (0 : ℝ)..t₁, optimalBangBangControl a b s =
            ∫ _ in (0 : ℝ)..t₁, (-1 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ s ∂volume, s ≠ t₁ := by rw [ae_iff]; simp
          filter_upwards [hne] with s hs hmem
          rw [uIoc_of_le ht₁_nn] at hmem
          simp [hu_eq s, lt_of_le_of_ne hmem.2 hs]
        rw [hcongr, intervalIntegral.integral_const]; simp [smul_eq_mul]
      have hint2 : ∫ s in t₁..t, optimalBangBangControl a b s = t - t₁ := by
        have hcongr : ∫ s in t₁..t, optimalBangBangControl a b s =
            ∫ _ in t₁..t, (1 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with s hmem
          rw [uIoc_of_le hle.le] at hmem
          simp [hu_eq s, not_lt.mpr hmem.1.le]
        rw [hcongr, intervalIntegral.integral_const]; simp [smul_eq_mul]
      have hu_0_t₁ : IntervalIntegrable (optimalBangBangControl a b) volume 0 t₁ :=
        hu_int.mono_set (by rw [uIcc_of_le hT_nn, uIcc_of_le ht₁_nn]; exact Icc_subset_Icc_right ht₁_le_T)
      have hu_t₁_t : IntervalIntegrable (optimalBangBangControl a b) volume t₁ t :=
        hu_int.mono_set (by rw [uIcc_of_le hT_nn, uIcc_of_le hle.le]; exact Icc_subset_Icc ht₁_nn ht.2)
      rw [← intervalIntegral.integral_add_adjacent_intervals hu_0_t₁ hu_t₁_t, hint1, hint2]
      simp only [x₂, not_le.mpr hle, ↓reduceIte]
      ring
  -- Verify x₁(t) = a + ∫₀^t x₂(s) ds for all t ∈ [0, T]
  have hx₂_cont : Continuous x₂ :=
    Continuous.if_le (continuous_const.sub continuous_id) (continuous_const.add continuous_id)
      continuous_id continuous_const (fun s hs => by linarith)
  have hx₁_eq : ∀ t ∈ Icc 0 T, x₁ t = a + ∫ s in (0 : ℝ)..t, x₂ s := by
    intro t ht
    by_cases hle : t ≤ t₁
    · have hint : ∫ s in (0 : ℝ)..t, x₂ s = b * t - t ^ 2 / 2 := by
        have hcongr : ∫ s in (0 : ℝ)..t, x₂ s = ∫ s in (0 : ℝ)..t, (b - s) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le ht.1] at hs
          simp [x₂, hs.2.trans hle]
        have hid_t : IntervalIntegrable (fun s : ℝ => s) volume 0 t :=
          continuous_id.intervalIntegrable 0 t
        rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hid_t,
          intervalIntegral.integral_const, integral_id_eq]
        simp only [smul_eq_mul, sub_zero]
        ring
      simp only [x₁, hle, ↓reduceIte, hint]; ring
    · push Not at hle
      have hint1 : ∫ s in (0 : ℝ)..t₁, x₂ s = b * t₁ - t₁ ^ 2 / 2 := by
        have hcongr : ∫ s in (0 : ℝ)..t₁, x₂ s = ∫ s in (0 : ℝ)..t₁, (b - s) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le ht₁_nn] at hs
          simp [x₂, hs.2]
        have hid_1 : IntervalIntegrable (fun s : ℝ => s) volume 0 t₁ :=
          continuous_id.intervalIntegrable 0 t₁
        rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hid_1,
          intervalIntegral.integral_const, integral_id_eq]
        simp only [smul_eq_mul, sub_zero]
        ring
      have hint2 : ∫ s in t₁..t, x₂ s = (b - 2 * t₁) * (t - t₁) + (t ^ 2 - t₁ ^ 2) / 2 := by
        have hcongr : ∫ s in t₁..t, x₂ s = ∫ s in t₁..t, ((b - 2 * t₁) + s) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le hle.le] at hs
          by_cases hs1 : s = t₁
          · subst hs1; simp [x₂]; ring
          · have hgt : t₁ < s := lt_of_le_of_ne hs.1 (Ne.symm hs1)
            simp [x₂, not_le.mpr hgt]
        have hid_2 : IntervalIntegrable (fun s : ℝ => s) volume t₁ t :=
          continuous_id.intervalIntegrable t₁ t
        rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hid_2,
          intervalIntegral.integral_const, integral_id_eq]
        simp only [smul_eq_mul]; ring
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hx₂_cont.intervalIntegrable 0 t₁) (hx₂_cont.intervalIntegrable t₁ t), hint1, hint2]
      simp only [x₁, not_le.mpr hle, ↓reduceIte]
      ring
  -- Check boundary conditions at t = 0 and t = T
  refine ⟨x₁, x₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT_eq]; exact ⟨hu_int, hx₂_eq, hx₁_eq⟩
  · simp [x₁, ht₁_nn]
  · simp [x₂, ht₁_nn]
  · rw [hT_eq]
    by_cases hTeq : T ≤ t₁
    · have ht₂0 : t₂ = 0 := by dsimp [t₁, T] at hTeq; linarith
      have hT_eq_b : T = b := by dsimp [T]; linarith
      have ha_eq : a = -(b ^ 2 / 2) := by nlinarith
      simp only [x₁, hTeq, ↓reduceIte]
      rw [hT_eq_b, ha_eq]; ring
    · simp only [x₁, hTeq, ↓reduceIte]
      dsimp [t₁, T]
      nlinarith
  · rw [hT_eq]
    by_cases hTeq : T ≤ t₁
    · have ht₂0 : t₂ = 0 := by dsimp [t₁, T] at hTeq; linarith
      simp only [x₂, hTeq, ↓reduceIte]
      dsimp [T]; linarith
    · simp only [x₂, hTeq, ↓reduceIte]
      dsimp [t₁, T]; ring

/-- **Constructive Bang–Bang Reachability for the Double Integrator (1956, §§2–3).**
For EVERY initial state `(a, b) ∈ ℝ²`, Pontryagin's 1-switch bang–bang control
`optimalBangBangControl a b` (taking values in `{-1, +1}` with at most one switch at
`switchTime a b`) steers `(a, b)` to the origin `(0, 0)` in exact time `minTime a b`. -/
theorem doubleIntegrator_bangBang_reaches_origin (a b : ℝ) :
    ∃ x₁ x₂ : ℝ → ℝ,
      IsDoubleIntegratorTraj a b (minTime a b) x₁ x₂ (optimalBangBangControl a b) ∧
      (∀ t, |optimalBangBangControl a b t| = 1) ∧
      x₁ 0 = a ∧ x₂ 0 = b ∧ x₁ (minTime a b) = 0 ∧ x₂ (minTime a b) = 0 := by
  by_cases h : 0 ≤ switchingFunc a b
  · obtain ⟨x₁, x₂, htraj, h10, h20, h1T, h2T⟩ := doubleIntegrator_bangBang_reaches_origin_upper h
    exact ⟨x₁, x₂, htraj, optimalBangBangControl_abs_eq_one a b, h10, h20, h1T, h2T⟩
  · have hneg : 0 ≤ switchingFunc (-a) (-b) := by rw [switchingFunc_neg]; linarith
    obtain ⟨y₁, y₂, htraj, h10, h20, h1T, h2T⟩ := doubleIntegrator_bangBang_reaches_origin_upper hneg
    have hT_eq : minTime (-a) (-b) = minTime a b := minTime_neg a b
    have hst_eq : switchTime (-a) (-b) = switchTime a b := by
      unfold switchTime
      simp [h, hneg]
    have hu_eq : (fun t => -optimalBangBangControl (-a) (-b) t) = optimalBangBangControl a b := by
      ext t
      unfold optimalBangBangControl
      simp only [h, hneg, hst_eq, ↓reduceIte]
      split_ifs <;> norm_num
    rw [hT_eq] at htraj h1T h2T
    refine ⟨fun t => -y₁ t, fun t => -y₂ t, ?_, optimalBangBangControl_abs_eq_one a b,
      by simp [h10], by simp [h20], by simp [h1T], by simp [h2T]⟩
    rcases htraj with ⟨hu, hy₂, hy₁⟩
    refine ⟨hu_eq ▸ hu.neg, fun t ht => ?_, fun t ht => ?_⟩
    · have h2 := congr_arg Neg.neg (hy₂ t ht)
      simp only [neg_add, neg_neg, ← intervalIntegral.integral_neg] at h2
      simpa only [← hu_eq] using h2
    · have h1 := congr_arg Neg.neg (hy₁ t ht)
      simp only [neg_add, neg_neg, ← intervalIntegral.integral_neg] at h1
      exact h1

/-- Key Pontryagin adjoint duality identity specialized to the double integrator with
costate `ψ(t) = ![-1, t - t₁]`: for any trajectory reaching `(0, 0)` at time `T`,
`a + t₁ * b = ∫ t in 0..T, (t - t₁) * u t`. -/
lemma doubleIntegrator_duality_to_origin {a b T t₁ : ℝ} (hT : 0 ≤ T)
    {x₁ x₂ u : ℝ → ℝ}
    (htraj : IsDoubleIntegratorTraj a b T x₁ x₂ u)
    (hx₁T : x₁ T = 0) (hx₂T : x₂ T = 0) :
    a + t₁ * b = ∫ t in (0 : ℝ)..T, (t - t₁) * u t := by
  have hlin := (isDoubleIntegratorTraj_iff_isLinearControlTrajectory hT).mp htraj
  let ψ : ℝ → Fin 2 → ℝ := fun t => ![-1, t - t₁]
  have hψ : ∀ t ∈ Icc 0 T, HasDerivAt ψ (-(doubleIntAᵀ *ᵥ ψ t)) t := by
    have hall : ∀ t : ℝ, HasDerivAt ψ (-(doubleIntAᵀ *ᵥ ψ t)) t :=
      (doubleIntegrator_adjoint_solution ψ).mpr ⟨-1, -t₁, fun t => by simp [ψ]; ring⟩
    exact fun t _ => hall t
  have hdual := adjoint_duality_integral hT hlin.1 hψ
  have hlhs : ψ T ⬝ᵥ ![x₁ T, x₂ T] - ψ 0 ⬝ᵥ ![x₁ 0, x₂ 0] = a + t₁ * b := by
    simp only [ψ, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hx₁T, hx₂T, hlin.2.1, hlin.2.2]
    ring
  have hrhs : (∫ t in (0 : ℝ)..T, ψ t ⬝ᵥ (doubleIntB *ᵥ ![u t])) =
      ∫ t in (0 : ℝ)..T, (t - t₁) * u t := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [ψ, doubleIntB, mulVec, dotProduct, Fin.sum_univ_two]
  rw [hlhs, hrhs] at hdual
  exact hdual

/-- **Global Time-Optimality Theorem for the Double Integrator (1956, §§2–3).**
For EVERY initial state `(a, b) ∈ ℝ²`, EVERY `T ≥ 0`, and EVERY integrable control `u`
satisfying `|u(t)| ≤ 1` on `[0, T]` that steers `(a, b)` to `(0, 0)` at time `T`,
`minTime a b ≤ T`. Proved directly from Pontryagin's adjoint duality identity
`adjoint_duality_integral` with the optimal switching costate `ψ(t) = ![-1, t - t₁]`. -/
theorem doubleIntegrator_time_optimal {a b T : ℝ} (hT : 0 ≤ T)
    {x₁ x₂ u : ℝ → ℝ}
    (htraj : IsDoubleIntegratorTraj a b T x₁ x₂ u)
    (hu_bound : ∀ t ∈ Icc 0 T, |u t| ≤ 1)
    (hx₁T : x₁ T = 0) (hx₂T : x₂ T = 0) :
    minTime a b ≤ T := by
  -- Reduce to the upper region 0 ≤ switchingFunc a b by (a, b) ↦ (-a, -b) symmetry
  suffices hupper : ∀ a' b' : ℝ, ∀ y₁ y₂ v : ℝ → ℝ,
      0 ≤ switchingFunc a' b' →
      IsDoubleIntegratorTraj a' b' T y₁ y₂ v →
      (∀ t ∈ Icc 0 T, |v t| ≤ 1) →
      y₁ T = 0 → y₂ T = 0 →
      minTime a' b' ≤ T by
    by_cases h : 0 ≤ switchingFunc a b
    · exact hupper a b x₁ x₂ u h htraj hu_bound hx₁T hx₂T
    · have hneg : 0 ≤ switchingFunc (-a) (-b) := by rw [switchingFunc_neg]; linarith
      rw [← minTime_neg a b]
      refine hupper (-a) (-b) (fun t => -x₁ t) (fun t => -x₂ t) (fun t => -u t) hneg
        ?neg_traj (fun t ht => by simpa [abs_neg] using hu_bound t ht)
        (by simp [hx₁T]) (by simp [hx₂T])
      rcases htraj with ⟨hu, hx₂, hx₁⟩
      refine ⟨hu.neg, fun t ht => ?_, fun t ht => ?_⟩
      · have h2 := congr_arg Neg.neg (hx₂ t ht)
        simpa only [neg_add, ← intervalIntegral.integral_neg] using h2
      · have h1 := congr_arg Neg.neg (hx₁ t ht)
        simpa only [neg_add, ← intervalIntegral.integral_neg] using h1
  -- Proof on the upper region 0 ≤ switchingFunc a b
  intro a' b' y₁ y₂ v h htraj' hv_bound hy₁T hy₂T
  let t₁ : ℝ := b' + Real.sqrt (a' + b' ^ 2 / 2)
  let t₂ : ℝ := Real.sqrt (a' + b' ^ 2 / 2)
  have ht₁_nn : 0 ≤ t₁ := (doubleIntegrator_upper_identities h).2.1
  have ht₂_nn : 0 ≤ t₂ := Real.sqrt_nonneg _
  have hid : a' + t₁ * b' = (1 / 2) * t₁ ^ 2 + (1 / 2) * t₂ ^ 2 :=
    (doubleIntegrator_upper_identities h).2.2
  have hdual := doubleIntegrator_duality_to_origin (t₁ := t₁) hT htraj' hy₁T hy₂T
  have hle_abs : ∫ t in (0 : ℝ)..T, (t - t₁) * v t ≤ ∫ t in (0 : ℝ)..T, |t - t₁| := by
    have hcont_lin : ContinuousOn (fun t : ℝ => t - t₁) (uIcc 0 T) :=
      (continuous_id.sub continuous_const).continuousOn
    have hint_lhs : IntervalIntegrable (fun t => (t - t₁) * v t) volume 0 T :=
      htraj'.1.continuousOn_mul hcont_lin
    have hint_rhs : IntervalIntegrable (fun t => |t - t₁|) volume 0 T :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 T
    refine intervalIntegral.integral_mono_on hT hint_lhs hint_rhs fun t ht => ?_
    calc (t - t₁) * v t ≤ |(t - t₁) * v t| := le_abs_self _
      _ = |t - t₁| * |v t| := abs_mul _ _
      _ ≤ |t - t₁| * 1 := mul_le_mul_of_nonneg_left (hv_bound t ht) (abs_nonneg _)
      _ = |t - t₁| := mul_one _
  have hbound : (1 / 2) * t₁ ^ 2 + (1 / 2) * t₂ ^ 2 ≤ ∫ t in (0 : ℝ)..T, |t - t₁| := by
    linarith
  rw [integral_abs_sub_eq ht₁_nn hT] at hbound
  have hmin_eq : minTime a' b' = t₁ + t₂ := by
    simp only [minTime, h, ↓reduceIte, t₁, t₂]; ring
  rw [hmin_eq]
  split_ifs at hbound with hT_le
  · -- Case T ≤ t₁: forces (t₁ - T)² + t₂² ≤ 0, so T = t₁ and t₂ = 0
    have hsq0 : (t₁ - T) ^ 2 + t₂ ^ 2 ≤ 0 := by linarith
    have ht₂0 : t₂ = 0 := by nlinarith
    have hTeq : t₁ = T := by nlinarith
    linarith
  · -- Case t₁ < T: (1/2) t₂² ≤ (1/2) (T - t₁)², so t₂ ≤ T - t₁
    push Not at hT_le
    have hsq : t₂ ^ 2 ≤ (T - t₁) ^ 2 := by linarith
    have hle : t₂ ≤ T - t₁ := by nlinarith
    linarith

/-- **Almost-Everywhere Uniqueness of the Time-Optimal Bang–Bang Control (1956, §§2–3).**
If an admissible integrable control `u` (`|u(t)| ≤ 1`) steers `(a, b)` to `(0, 0)` in the
exact minimum time `T = minTime a b`, then `u(t) = optimalBangBangControl a b t` for almost
every `t ∈ (0, minTime a b]`. -/
theorem doubleIntegrator_optimal_control_unique {a b : ℝ}
    {x₁ x₂ u : ℝ → ℝ}
    (htraj : IsDoubleIntegratorTraj a b (minTime a b) x₁ x₂ u)
    (hu_bound : ∀ t ∈ Icc 0 (minTime a b), |u t| ≤ 1)
    (hx₁T : x₁ (minTime a b) = 0) (hx₂T : x₂ (minTime a b) = 0) :
    ∀ᵐ t ∂volume, t ∈ Ioc 0 (minTime a b) → u t = optimalBangBangControl a b t := by
  -- Helper for the upper region 0 ≤ switchingFunc a b
  have hupper : ∀ a' b' : ℝ, ∀ y₁ y₂ v : ℝ → ℝ,
      0 ≤ switchingFunc a' b' →
      IsDoubleIntegratorTraj a' b' (minTime a' b') y₁ y₂ v →
      (∀ t ∈ Icc 0 (minTime a' b'), |v t| ≤ 1) →
      y₁ (minTime a' b') = 0 → y₂ (minTime a' b') = 0 →
      ∀ᵐ t ∂volume, t ∈ Ioc 0 (minTime a' b') → v t = optimalBangBangControl a' b' t := by
    intro a' b' y₁ y₂ v h htraj' hv_bound hy₁T hy₂T
    let T := minTime a' b'
    let t₁ : ℝ := b' + Real.sqrt (a' + b' ^ 2 / 2)
    let t₂ : ℝ := Real.sqrt (a' + b' ^ 2 / 2)
    have hT_nn : 0 ≤ T := minTime_nonneg a' b'
    have ht₁_nn : 0 ≤ t₁ := (doubleIntegrator_upper_identities h).2.1
    have ht₂_nn : 0 ≤ t₂ := Real.sqrt_nonneg _
    have hT_eq : T = t₁ + t₂ := by simp only [T, minTime, h, ↓reduceIte, t₁, t₂]; ring
    have hst_eq : switchTime a' b' = t₁ := by simp [switchTime, h, t₁]
    have hid : a' + t₁ * b' = (1 / 2) * t₁ ^ 2 + (1 / 2) * t₂ ^ 2 :=
      (doubleIntegrator_upper_identities h).2.2
    have hdual := doubleIntegrator_duality_to_origin (t₁ := t₁) hT_nn htraj' hy₁T hy₂T
    have habs_int : ∫ t in (0 : ℝ)..T, |t - t₁| = (1 / 2) * t₁ ^ 2 + (1 / 2) * t₂ ^ 2 := by
      rw [integral_abs_sub_eq ht₁_nn hT_nn]
      split_ifs with hle
      · have ht₂0 : t₂ = 0 := by linarith
        have hTeq : T = t₁ := by linarith
        rw [hTeq, ht₂0]; ring
      · have : T - t₁ = t₂ := by linarith
        rw [this]; ring
    have hint_lhs : IntervalIntegrable (fun t => (t - t₁) * v t) volume 0 T :=
      htraj'.1.continuousOn_mul (continuous_id.sub continuous_const).continuousOn
    have hint_rhs : IntervalIntegrable (fun t => |t - t₁|) volume 0 T :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 T
    let g : ℝ → ℝ := fun t => |t - t₁| - (t - t₁) * v t
    have hg_int : IntegrableOn g (Ioc 0 T) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_nn).mp (hint_rhs.sub hint_lhs)
    have hg_nonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hmem : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
      have hle : (t - t₁) * v t ≤ |t - t₁| := by
        calc (t - t₁) * v t ≤ |(t - t₁) * v t| := le_abs_self _
          _ = |t - t₁| * |v t| := abs_mul _ _
          _ ≤ |t - t₁| * 1 := mul_le_mul_of_nonneg_left (hv_bound t hmem) (abs_nonneg _)
          _ = |t - t₁| := mul_one _
      exact sub_nonneg.mpr hle
    have hg_zero : ∫ t in Ioc 0 T, g t = 0 := by
      rw [← intervalIntegral.integral_of_le hT_nn, intervalIntegral.integral_sub hint_rhs hint_lhs,
        habs_int, ← hdual, hid, sub_self]
    have hae_g0 : ∀ᵐ t ∂volume.restrict (Ioc 0 T), g t = 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hg_zero
    rw [ae_restrict_iff' measurableSet_Ioc] at hae_g0
    have hne : ∀ᵐ t ∂volume, t ≠ t₁ := by rw [ae_iff]; simp
    filter_upwards [hae_g0, hne] with t ht_g0 ht_ne hmem
    have heq : |t - t₁| = (t - t₁) * v t := by
      have := ht_g0 hmem
      simp only [g] at this
      linarith
    simp only [optimalBangBangControl, h, hst_eq, ↓reduceIte]
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      rw [abs_of_neg (sub_neg.mpr hlt)] at heq
      nlinarith
    · simp only [not_lt.mpr hgt.le, ↓reduceIte]
      rw [abs_of_pos (sub_pos.mpr hgt)] at heq
      nlinarith
  by_cases h : 0 ≤ switchingFunc a b
  · exact hupper a b x₁ x₂ u h htraj hu_bound hx₁T hx₂T
  · have hneg : 0 ≤ switchingFunc (-a) (-b) := by rw [switchingFunc_neg]; linarith
    have hT_eq : minTime (-a) (-b) = minTime a b := minTime_neg a b
    have hst_eq : switchTime (-a) (-b) = switchTime a b := by
      unfold switchTime; simp [h, hneg]
    have hu_eq : ∀ t, -optimalBangBangControl (-a) (-b) t = optimalBangBangControl a b t := by
      intro t; unfold optimalBangBangControl
      simp only [h, hneg, hst_eq, ↓reduceIte]; split_ifs <;> norm_num
    have hneg_traj : IsDoubleIntegratorTraj (-a) (-b) (minTime (-a) (-b))
        (fun t => -x₁ t) (fun t => -x₂ t) (fun t => -u t) := by
      rw [hT_eq]
      rcases htraj with ⟨hu, hx₂, hx₁⟩
      refine ⟨hu.neg, fun t ht => ?_, fun t ht => ?_⟩
      · have h2 := congr_arg Neg.neg (hx₂ t ht)
        simpa only [neg_add, ← intervalIntegral.integral_neg] using h2
      · have h1 := congr_arg Neg.neg (hx₁ t ht)
        simpa only [neg_add, ← intervalIntegral.integral_neg] using h1
    have hae := hupper (-a) (-b) (fun t => -x₁ t) (fun t => -x₂ t) (fun t => -u t) hneg
      hneg_traj (fun t ht => by rw [hT_eq] at ht; simpa [abs_neg] using hu_bound t ht)
      (by rw [hT_eq]; simp [hx₁T]) (by rw [hT_eq]; simp [hx₂T])
    rw [hT_eq] at hae
    filter_upwards [hae] with t ht hmem
    have h1 := congr_arg Neg.neg (ht hmem)
    simpa only [neg_neg, hu_eq] using h1

end DoubleIntegrator

end SovietLean.Pontryagin1956
