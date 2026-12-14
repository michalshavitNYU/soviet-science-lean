## Background

Poincaré called the perturbation problem of celestial mechanics — whether quasi-periodic motions of
an integrable Hamiltonian system survive a small perturbation — "the fundamental problem of
dynamics." Classical perturbation series (Lindstedt–Poincaré) formally expand the perturbed
invariant tori in powers of the perturbation parameter $\varepsilon$, but every step introduces
**small divisors** $\langle k, \omega \rangle = \sum_{j=1}^s k_j \omega_j$ ($k \in \mathbb{Z}^s
\setminus \{0\}$) in the denominators of the Fourier coefficients. Because $\langle k, \omega \rangle$
comes arbitrarily close to zero as $|k| \to \infty$, it remained open for more than half a century
whether the formal series converged or whether generic perturbations destroyed all invariant tori
(as suggested by Poincaré's non-existence of analytic first integrals and Fermi's ergodic hypothesis).

In a remarkable four-page note in *Doklady Akademii Nauk SSSR* (1954), A. N. Kolmogorov announced
the breakthrough that founded **KAM theory** (later given full published proofs and extensions by
V. I. Arnold in 1963 for the analytic case and J. Moser in 1962 for the smooth twist-map case).
Kolmogorov's two decisive ideas were:

1. **Restrict to Diophantine frequencies**, where $|\langle k, \omega \rangle| \ge c |k|^{-\tau}$,
   and observe that for $\tau > s - 1$ this strong non-resonance condition holds for **Lebesgue-almost
   every** frequency vector $\omega \in \mathbb{R}^s$.
2. **Replace classical power-series expansion by a quadratically convergent Newton iteration** in
   shrinking complex analyticity strips, where each linearized step solves a cohomological
   (homological) equation $D_\omega u = f - \hat{f}_0$ on the $s$-torus $\mathbb{T}^s$ and the
   quadratic decay of the remainder outpaces the polynomial loss from the small divisors.

## What the paper does

Consider an analytic Hamiltonian system with $s$ degrees of freedom in action–angle variables
$(p, q) \in G \times \mathbb{T}^s$, with unperturbed integrable Hamiltonian $H_0(p)$ whose
frequency map $\omega(p) = \nabla H_0(p)$ is non-degenerate ($\det(\partial^2 H_0 / \partial p^2)
\ne 0$), perturbed to $H(p, q; \varepsilon) = H_0(p) + \varepsilon H_1(p, q; \varepsilon)$.

1. **Diophantine condition and full measure.** Fix $\tau > s - 1$. A frequency vector $\omega \in
   \mathbb{R}^s$ satisfies Kolmogorov's small-divisor condition if there exists $c > 0$ such that
   $$|\langle k, \omega \rangle| \ge \frac{c}{|k|_1^{\tau}} \qquad \text{for all } k \in \mathbb{Z}^s \setminus \{0\}.$$
   Kolmogorov notes that almost all frequency vectors $\omega \in \mathbb{R}^s$ satisfy this
   condition.
2. **The linear homological equation.** At each Newton step one eliminates the angle-dependent
   perturbation $f(\theta)$ (up to its torus average $\hat{f}_0$) by a canonical transformation
   whose generating function solves
   $$D_\omega u(\theta) := \sum_{j=1}^s \omega_j \frac{\partial u}{\partial \theta_j}(\theta) = f(\theta) - \hat{f}_0.$$
   In Fourier modes, $\hat{u}_0 = 0$ and $\hat{u}_k = \hat{f}_k / (i \langle k, \omega \rangle)$
   ($k \ne 0$). For analytic $f$ on a complex strip of width $\rho > 0$ (exponential Fourier decay
   $|\hat{f}_k| \le M e^{-\rho |k|_1}$), the Diophantine bound yields analytic $u$ on any narrower
   strip of width $\rho - \sigma$ ($0 < \sigma < \rho$) with explicit small-divisor control
   $O(c^{-1} \sigma^{-\tau})$.
3. **Persistence of invariant tori (announced / sketched).** Iterating the canonical transformation
   on a nested sequence of strips $\rho_n \downarrow \rho_\infty > 0$ produces an analytic
   diffeomorphism conjugating the perturbed flow on an invariant $s$-torus to linear quasi-periodic
   motion $\dot{\theta} = \omega$, and the union of surviving tori fills a set whose complement has
   measure tending to $0$ as $\varepsilon \to 0$.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| Diophantine condition `\|⟨k, ω⟩\| ≥ c / \|k\|₁^τ` | `IsDiophantine`, `DiophantineVectors` | definition |
| Measure of resonant slab `{\|⟨k, ω⟩\| < δ} ∩ [-R, R]ˢ` | `volume_resonantSlab_le` | proved |
| Convergence of lattice sum `∑_{k ≠ 0} ‖k‖_∞^{-(τ+1)}` (`τ > s - 1`) | `summable_inv_linfNorm_rpow` | proved |
| Quantitative `O(c)` non-Diophantine measure bound on `[-R, R]ˢ` | `volume_nonDiophantine_in_box_le` | proved |
| Full measure of Diophantine frequencies in `ℝˢ` | `volume_compl_diophantineVectors` | proved |
| Almost-everywhere Diophantine theorem (`∀ᵐ ω, ∃ c > 0, ...`) | `ae_diophantine` | proved |
| Non-resonance (rational independence) of Diophantine `ω` | `dot_ne_zero_of_isDiophantine` | proved |
| KAM loss-of-strip small-divisor bound on `û_k` | `norm_homologicalCoeff_le` | proved |
| `2π`-periodicity of torus Fourier series | `fourierSeries_periodic` | proved |
| Absolute convergence of homological Fourier series | `summable_homological_fourier` | proved |
| Analytic solution of `D_ω u = f - f̂_0` along `t ↦ θ + t ω` | `hasDerivAt_homological_solution` | proved |

### How the formal statements match the paper

* **Frequency space and norms.** Frequency vectors are `ω : Fin s → ℝ` with product Lebesgue
  measure `volume`, and integer wavevectors are `k : Fin s → ℤ`. The inner product is
  `dot k ω = ∑ i, (k i : ℝ) * ω i`. Kolmogorov's Diophantine inequality is formulated using the
  $\ell^1$ norm `l1Norm k = ∑ i, |(k i : ℝ)|`; the $\ell^\infty$ norm `linfNorm k = sup_i |k i|`
  satisfies `linfNorm k ≤ l1Norm k ≤ s * linfNorm k`, so the set `DiophantineVectors s τ` is
  identical under either norm.
* **Resonant slab estimate and lattice sum.** For a fixed $k \ne 0$, picking a coordinate $i_0$
  with $|k_{i_0}| = \|k\|_\infty \ge 1$ and applying Fubini/Tonelli via
  `volume_preserving_piFinSuccAbove` and `Measure.prod_apply_symm` slices the resonant slab
  $\{\omega \in [-R, R]^s : |\langle k, \omega \rangle| < \delta\}$ into one-dimensional intervals
  of length $2\delta / \|k\|_\infty$, giving measure $\le \frac{2\delta}{\|k\|_\infty}(2R)^{s-1}$.
  Partitioning $\mathbb{Z}^s \setminus \{0\}$ into $\ell^\infty$-shells of radius $m \ge 1$
  (each of cardinality $(2m+1)^s - (2m-1)^s \le 2s(3m)^{s-1}$) reduces the lattice sum
  $\sum_{k \ne 0} \|k\|_\infty^{-(\tau+1)}$ to the $p$-series $\sum_{m \ge 1} m^{-(\tau + 1 - (s-1))}$,
  which converges for every $\tau > s - 1$ (`Real.summable_nat_rpow_inv`).
* **Quantitative $O(c)$ bound and full measure.** Summing the slab bounds with
  $\delta_k = c / |k|_1^\tau \le c / \|k\|_\infty^\tau$ shows that the non-$(c, \tau)$-Diophantine
  subset of $[-R, R]^s$ has measure at most $c \cdot 2(2R)^{s-1} \sum_{k \ne 0} \|k\|_\infty^{-(\tau+1)}$.
  Letting $c = 1/(m+1) \to 0$ kills the non-Diophantine measure on every box $[-R, R]^s$, and
  exhausting $\mathbb{R}^s = \bigcup_{N \in \mathbb{N}} [-N, N]^s$ proves
  `volume (DiophantineVectors s τ)ᶜ = 0` and `∀ᵐ ω, ∃ c > 0, IsDiophantine c τ ω`.
* **Homological equation.** Given Fourier coefficients `fhat : (Fin s → ℤ) → ℂ` satisfying the
  analytic strip decay `‖fhat k‖ ≤ M * Real.exp (-ρ * l1Norm k)` (`ρ > 0`), the elementary
  calculus bound $x^\tau e^{-\sigma x} \le (\tau / (e\sigma))^\tau$ (`rpow_mul_exp_neg_le`, proved
  from `Real.log_le_sub_one_of_pos`) absorbs the small-divisor factor $|k|_1^\tau$ into any strip
  loss $\sigma > 0$, yielding `norm_homologicalCoeff_le`. Choosing $\sigma = \rho / 2$ yields
  absolute convergence of `u(θ) = fourierSeries (homologicalCoeff ω fhat) θ`, while the termwise
  derivatives along $t \mapsto \theta + t\omega$ are bounded uniformly by $M e^{-\rho |k|_1}$.
  Termwise differentiation (`hasDerivAt_tsum` from `Mathlib.Analysis.Calculus.SmoothSeries`) then
  proves `HasDerivAt (fun t => u (θ + t • ω)) (f θ - fhat 0) 0` at every $\theta \in \mathbb{R}^s$.
  All proofs are self-contained over Mathlib v4.35.0.

## To check

* Verify against a physical scan of the 1954 *Doklady* note (vol. 98, no. 4, pp. 527–530) the exact
  symbols Kolmogorov uses for the dimension ($s$), frequency vector ($\lambda_1, \dots, \lambda_s$
  vs. $\omega_1, \dots, \omega_s$), Diophantine constant and exponent ($c, \eta$ vs. $c, \tau$, and
  whether he fixes a specific exponent such as $\eta = s + 1$ or $\eta > s - 1$), and whether the
  small-divisor full-measure statement appears as an unnumbered remark or a numbered lemma.
* Verify the exact page numbers and translator credit of H. Dahlby's English translation in
  *Lecture Notes in Physics* 93 (Springer, 1979), pp. 51–56 (and check whether the reprint in
  Kolmogorov's *Selected Works*, vol. I, Kluwer, 1991, uses the same or a revised translation).
