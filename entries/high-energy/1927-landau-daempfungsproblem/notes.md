## Background

In July 1927, the nineteen-year-old Lev D. Landau submitted *"Das Dämpfungsproblem in der Wellenmechanik"* (*Zeitschrift für Physik* **45** (1927), 430–441) from Leningrad, addressing radiation damping of an atomic system coupled to the electromagnetic field. In the very first section (§1, *"Gekoppelte Systeme in der Wellenmechanik"*), Landau made a foundational conceptual breakthrough that reshaped quantum mechanics and quantum statistical physics: he introduced the **density matrix** (independently discovered the same year in statistical form by John von Neumann).

Landau observed that when a quantum system $A$ is coupled to a second system $B$, the combined system has a composite wave function $\Psi(q_A, q_B)$, whereas the subsystem $A$ alone **cannot in general be assigned a wave function** of its own. Instead, writing $\Psi$ in a product basis as $\Psi_{i b}$, every observable $O_A$ acting solely on subsystem $A$ has expectation value
$$\langle O_A \rangle = \sum_{i, j} \rho_{i j}\, (O_A)_{j i} = \operatorname{Tr}(\rho\, O_A), \qquad \rho_{i j} = \sum_b \Psi_{i b}\,\Psi_{j b}^*.$$
Thus a coupled quantum subsystem is described not by a state vector $|\psi\rangle$, but by the positive semidefinite, unit-trace **density matrix** $\rho$ obtained by tracing out the second system—the first appearance of both the density operator and the partial trace in quantum theory.

Because L. D. Landau died in 1968, this 1927 paper remains in copyright in Russia (author's life + 70 years). Accordingly, this entry hosts no translation or scan; it provides mathematical notes and a complete Lean 4 formalization of the finite-dimensional density-matrix formalism, purity bounds and pure-state characterization, convex geometry, Landau's partial-trace derivation and no-wavefunction theorem for entangled subsystems, and unitary / Liouville–von Neumann evolution.

## Mathematical summary

Fix a finite-dimensional complex Hilbert space $\mathbb{C}^n$.

### 1. Density matrices and pure states

A **density matrix** on $\mathbb{C}^n$ is a matrix $\rho \in M_n(\mathbb{C})$ satisfying
$$\rho \ge 0 \quad (\text{positive semidefinite, in particular } \rho^\dagger = \rho), \qquad \operatorname{Tr}(\rho) = 1.$$
By the spectral theorem, $\rho = U \operatorname{diag}(\lambda_1, \dots, \lambda_n) U^\dagger$ with real eigenvalues $\lambda_i \ge 0$ summing to $\sum_{i=1}^n \lambda_i = 1$ (forcing $n \ge 1$ and $\lambda_i \in [0, 1]$). Its diagonal entries (populations) are real numbers $\rho_{ii} \in [0, 1]$ summing to $1$.

For any unit vector $\psi \in \mathbb{C}^n$ ($\sum_i |\psi_i|^2 = 1$), the rank-$1$ outer product
$$(\rho_\psi)_{ij} = \psi_i \psi_j^*$$
is a valid density matrix (a **pure state**), invariant under global phase transformations $\psi \mapsto c\psi$ ($|c| = 1$), idempotent ($\rho_\psi^2 = \rho_\psi$), and of unit purity $\operatorname{Tr}(\rho_\psi^2) = 1$.

### 2. Purity bounds and characterization of pure and maximally mixed states

Define the **purity** of $\rho$ by $\gamma(\rho) = \operatorname{Re}\operatorname{Tr}(\rho^2)$. Diagonalizing $\rho$ yields
$$\operatorname{Tr}(\rho^2) = \sum_{i=1}^n \lambda_i^2 \in \mathbb{R}.$$
From $\sum_i (\lambda_i - 1/n)^2 = \sum_i \lambda_i^2 - 1/n \ge 0$ and $\sum_i \lambda_i(1 - \lambda_i) = 1 - \sum_i \lambda_i^2 \ge 0$, every density matrix obeys the **sharp purity bounds**
$$0 < \frac{1}{n} \le \operatorname{Tr}(\rho^2) \le 1.$$
Moreover, both endpoints are uniquely characterized:
- **Upper bound (pure states):**
  $$\operatorname{Tr}(\rho^2) = 1 \iff \rho^2 = \rho \iff \exists \psi \in \mathbb{C}^n,\; \|\psi\| = 1 \text{ and } \rho = |\psi\rangle\langle\psi|.$$
- **Lower bound (maximally mixed state):**
  $$\operatorname{Tr}(\rho^2) = \frac{1}{n} \iff \rho = \frac{1}{n} I_n.$$

### 3. Convexity and extreme points

For any $t \in [0, 1]$ and density matrices $\rho_1, \rho_2$, the convex combination $t \rho_1 + (1 - t)\rho_2$ is again a density matrix. Every pure state $|\psi\rangle\langle\psi|$ is an **extreme point** of the convex state space: if $|\psi\rangle\langle\psi| = t \rho_1 + (1 - t)\rho_2$ with $0 < t < 1$, then $\rho_1 = \rho_2 = |\psi\rangle\langle\psi|$.

### 4. Landau expectation values

For any observable $A \in M_n(\mathbb{C})$, Landau's expectation value is $\langle A \rangle_\rho = \operatorname{Tr}(\rho A)$. It satisfies:
1. Linearity in $A$ and normalization $\langle I_n \rangle_\rho = 1$.
2. Reduction to the Born rule on pure states: $\langle A \rangle_{|\psi\rangle\langle\psi|} = \sum_{i,j} \psi_i^* A_{ij} \psi_j = \langle \psi | A | \psi \rangle$.
3. Reality ($\operatorname{Im} \langle A \rangle_\rho = 0$) whenever $A = A^\dagger$ is Hermitian.
4. Nonnegativity ($\operatorname{Re} \langle A \rangle_\rho \ge 0$) whenever $A \ge 0$ is positive semidefinite.
5. Sharp spectral bounds: if $A = A^\dagger$ has eigenvalues $\mu_i \in [m, M]$, then $m \le \operatorname{Re}\langle A \rangle_\rho \le M$ (in particular $|\operatorname{Re}\langle A \rangle_\rho| \le \max_i |\mu_i|$).

### 5. Landau's §1 partial trace and no-wavefunction theorem for subsystems

Given a normalized composite state $\Psi \in \mathbb{C}^m \otimes \mathbb{C}^k$ ($\sum_{i,b} |\Psi(i,b)|^2 = 1$), the **reduced density matrix** on subsystem $\mathbb{C}^m$ is
$$(\rho_{\text{red}})_{ij} = \sum_{b=1}^k \Psi(i, b)\,\Psi(j, b)^* = \sum_{b=1}^k \bigl(|\Psi(\cdot, b)\rangle\langle\Psi(\cdot, b)|\bigr)_{ij}.$$
1. **Validity:** Being a sum of positive semidefinite rank-$1$ matrices whose traces sum to $\sum_{i,b} |\Psi(i,b)|^2 = 1$, $\rho_{\text{red}}$ is always a valid density matrix.
2. **Local expectation identity:** For every local observable $A \in M_m(\mathbb{C})$,
   $$\operatorname{Tr}(\rho_{\text{red}} A) = \langle \Psi \mid A \otimes I_k \mid \Psi \rangle.$$
3. **Product states remain pure:** If $\Psi(a, b) = \varphi(a)\chi(b)$ is separable with unit vectors $\varphi, \chi$, then $\rho_{\text{red}} = |\varphi\rangle\langle\varphi|$ has purity $1$.
4. **Entangled states yield strictly mixed reduced states (Landau's no-wavefunction theorem):** For the two-qubit Bell state $\Psi_{\text{Bell}} = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$, the reduced density matrix is $\rho_{\text{red}} = \frac{1}{2} I_2$, whose purity is $\frac{1}{2} < 1$. Hence no pure wave function $\varphi \in \mathbb{C}^2$ can reproduce the statistics of the subsystem.

### 6. Unitary evolution and the Liouville–von Neumann equation

For any unitary $U$ ($U^\dagger U = I_n$), conjugation $\rho \mapsto U \rho U^\dagger$ preserves the set of density matrices and purity, maps pure states via Schrödinger evolution $U|\psi\rangle\langle\psi|U^\dagger = |U\psi\rangle\langle U\psi|$, and satisfies Schrödinger–Heisenberg duality $\operatorname{Tr}((U \rho U^\dagger) A) = \operatorname{Tr}(\rho\, U^\dagger A U)$.

For a differentiable matrix curve $\rho : \mathbb{R} \to M_n(\mathbb{C})$ governed by the Liouville–von Neumann equation
$$i\,\dot{\rho}(t) = [H, \rho(t)] = H \rho(t) - \rho(t) H,$$
cyclicity of the trace yields exact instantaneous and global conservation of probability, purity, and energy:
$$\frac{d}{dt}\operatorname{Tr}(\rho(t)) = 0, \qquad \frac{d}{dt}\operatorname{Tr}(\rho(t)^2) = 0, \qquad \frac{d}{dt}\operatorname{Tr}(\rho(t) H) = 0.$$
When $H = H^\dagger$ is Hermitian, the Hilbert–Schmidt (Frobenius) norm squared $\operatorname{Tr}(A(t) A(t)^\dagger)$ is also conserved along any solution of $i\dot{A} = [H, A]$, which immediately implies both exact **Hermiticity preservation** ($\rho(0)^\dagger = \rho(0) \implies \rho(t)^\dagger = \rho(t)$ for all $t$) and **uniqueness** of global trajectories.

## What the Lean file proves

| Result | Lean declaration | Status |
|---|---|---|
| Eigenvalues of `ρ` are nonnegative and sum to `1` | `DensityMatrix.eigenvalues_nonneg`, `DensityMatrix.sum_eigenvalues` | proved |
| Diagonal entries of `ρ` are real probabilities in `[0, 1]` | `DensityMatrix.diag_mem_Icc` | proved |
| Pure state `|ψ⟩⟨ψ|` is a density matrix, idempotent, purity `1`, phase-invariant | `pureState`, `pureState_idempotent`, `pureState_purity`, `pureState_phase_invariant` | proved |
| Spectral purity formula `Tr(ρ²) = ∑ λᵢ² ∈ ℝ` | `purity_complex_eq_sum_sq_eigenvalues`, `purity_im_zero_and_eq_sum_sq` | proved |
| Sharp purity bounds `0 < 1/n ≤ Tr(ρ²) ≤ 1` | `purity_bounds` | proved |
| Unit purity ⇔ idempotence ⇔ pure state `|ψ⟩⟨ψ|` | `purity_eq_one_iff_idempotent`, `purity_eq_one_iff_pureState`, `idempotent_iff_pureState` | proved |
| Minimum purity characterization `Tr(ρ²) = 1/n ⇔ ρ = (1/n) Iₙ` | `purity_eq_one_div_iff_maxMixed` | proved |
| Convexity of density matrices & extremality of pure states | `convexComb`, `pureState_extreme` | proved |
| Linearity, normalization, and Born formula on pure states | `expectation_add`, `expectation_smul`, `expectation_one`, `expectation_pureState` | proved |
| Reality for Hermitian `A`, nonnegativity for `A ≥ 0`, sharp spectral bounds | `expectation_im_zero_of_isHermitian`, `expectation_re_nonneg_of_posSemidef`, `expectation_re_bounds_of_eigenvalues` | proved |
| Partial trace `reducedDensity Ψ` is positive semidefinite with unit trace | `reducedDensity_isDensityMatrix` | proved |
| Landau's §1 expectation identity `Tr(ρ_red A) = ⟨Ψ | A ⊗ I_k | Ψ⟩` | `reducedDensity_expectation` | proved |
| Product state `φ ⊗ χ` yields pure reduced state `|φ⟩⟨φ|` with purity `1` | `reducedDensity_prodState` | proved |
| Bell state `(|00⟩ + |11⟩)/√2` gives reduced state `(1/2) I₂` of purity `1/2` | `reducedDensity_bellState` | proved |
| Landau's no-wavefunction theorem for entangled subsystems | `bellState_no_wavefunction` | proved |
| Unitary conjugation preserves density matrices, purity, pure states, and duality | `unitaryConj`, `unitaryConj_purity`, `unitaryConj_pureState`, `unitaryConj_expectation` | proved |
| Instantaneous & global conservation of trace, purity, and energy under `i ρ' = [H, ρ]` | `lvn_trace_hasDerivAt_zero`, `lvn_purity_hasDerivAt_zero`, `lvn_energy_hasDerivAt_zero`, `lvn_conservation_laws` | proved |
| Frobenius-norm conservation, Hermiticity preservation, and uniqueness for Hermitian `H` | `lvn_frobenius_conserved`, `lvn_hermitian_conserved`, `lvn_unique` | proved |

## How the formal statements match the paper

- **Finite-dimensional Hilbert spaces (`Fin n → ℂ`):** Landau's §1 writes the composite wave function in a discrete orthonormal basis as $\psi(x, y) = \sum_{n, r} c_{nr} \psi_n(x) \varphi_r(y)$ and introduces the matrix $\alpha_{n m} = \sum_r c_{n r} c_{m r}^*$ (in modern notation $\rho_{ij}$). The Lean file models finite-dimensional subsystems via `Fin m` and `Fin k`, using Mathlib's `Matrix.PosSemidef` and finite-dimensional spectral theorem (`Matrix.IsHermitian.spectral_theorem`).
- **Units (`ℏ = 1`):** In the Liouville–von Neumann equation $i\hbar \dot{\rho} = [H, \rho]$, we set $\hbar = 1$ (equivalently absorbing $\hbar^{-1}$ into $H$), which leaves all conservation laws and Hermiticity preservation unchanged.
- **Radiation damping in §§2–4:** After establishing the density-matrix formalism in §1, Landau applies perturbation theory in §§2–4 to a harmonically coupled radiation field to derive radiative line widths and spontaneous emission decay rates. The present Lean module formalizes the exact mathematical framework of §1 (density matrices, purity, convexity, partial trace, entangled subsystems) together with the exact unitary and Liouville–von Neumann conservation laws.
