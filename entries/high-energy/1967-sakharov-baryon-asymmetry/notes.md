## Background

Following the 1964 Cronin–Fitch discovery of $CP$ violation in neutral kaon decays and the 1965
Penzias–Wilson discovery of the cosmic microwave background, A. D. Sakharov addressed one of the
deepest puzzles in cosmology and particle physics in his brief 1967 *Pis'ma v ZhETF* paper: why
does the observable Universe contain an overwhelming excess of matter over antimatter, with a
small but nonzero baryon-to-photon ratio $\eta = n_B / n_\gamma \sim 10^{-10}$ (estimated by
Sakharov as $\sim 10^{-8}\text{–}10^{-9}$)?

Rather than postulating a baryon asymmetry as an initial condition of the Big Bang, Sakharov
proposed that the Universe evolved dynamically from a baryon-neutral ($B = 0$) charge-symmetric
state, and identified the **three necessary conditions** (now universally known as the **Sakharov
conditions**) for dynamical baryogenesis:

1. **Violation of baryon number conservation ($\Delta B \neq 0$):** interactions must change the
   net baryon number (Sakharov explicitly conjectured proton decay mediated by superheavy
   intermediate states).
2. **Violation of $C$ and $CP$ invariance:** otherwise every baryon-producing process is exactly
   balanced by its charge- or $CP$-conjugate antibaryon-producing process.
3. **Departure from thermal equilibrium:** in thermal equilibrium, exact $CPT$ invariance forces
   particles and antiparticles to have identical masses and energy spectra, driving the mean
   baryon number to zero even when $B$, $C$, and $CP$ are all violated.

Later works by Yoshimura (1978), Dimopoulos and Susskind (1978), Toussaint, Treiman, Wilczek,
and Zee (1979), Weinberg (1979), and Dolgov (1979) cast the Sakharov mechanism into explicit
out-of-equilibrium heavy-boson ($X, \bar{X}$) decay models and clarified how $CPT$ together with
$S$-matrix unitarity—rather than naive detailed balance, which $CP/T$ violation breaks—enforces
Condition 3 in the Boltzmann master equation.

Because the 1967 paper is still in copyright, this entry hosts no translation or scan; it
provides mathematical notes and a complete Lean 4 formalization of all three Sakharov no-go
theorems in both the quantum density-matrix and kinetic master-equation settings, together with
an explicit out-of-equilibrium heavy-boson decay model establishing joint necessity and
sufficiency.

## Mathematical summary

### 1. Quantum mechanical (density-matrix) Sakharov no-go theorems

Work on a finite-dimensional Hilbert space $\mathbb{C}^n$ with baryon number operator $B$,
Hamiltonian $H$, density matrix $\rho$, expectation value $\langle B \rangle_\rho = \operatorname{Tr}(B \rho)$,
and commutator $[A, B] = A B - B A$.

1. **Condition 1 (Baryon number conservation $\implies$ no baryogenesis):**
   - For unitary time evolution $\rho \mapsto U \rho U^\dagger$ ($U U^\dagger = U^\dagger U = 1$),
     if $U B = B U$, cyclicity of the trace gives
     $$\operatorname{Tr}(B U \rho U^\dagger) = \operatorname{Tr}(B \rho).$$
   - Along any continuous-time solution of the Liouville–von Neumann equation
     $i \dot{\rho} = [H, \rho]$, the **Ehrenfest identity** holds:
     $$\frac{d}{dt}\operatorname{Tr}(B \rho(t)) = -i \operatorname{Tr}([B, H]\rho(t)).$$
     Thus $[H, B] = 0 \implies \langle B(t) \rangle = \langle B(0) \rangle$ for all $t \in \mathbb{R}$.

2. **Condition 2 ($C$ or $CP$ invariance $\implies$ no baryogenesis):**
   Let $\Theta$ be a unitary symmetry operator ($\Theta \Theta^\dagger = \Theta^\dagger \Theta = 1$)
   that reverses baryon number: $\Theta B \Theta^\dagger = -B$.
   - For any $\Theta$-invariant state ($\Theta \rho \Theta^\dagger = \rho$),
     $\operatorname{Tr}(B\rho) = \operatorname{Tr}((\Theta B \Theta^\dagger)(\Theta \rho \Theta^\dagger)) = -\operatorname{Tr}(B\rho)$,
     so $\langle B \rangle_\rho = 0$.
   - Under $\Theta$-invariant unitary evolution ($\Theta U = U \Theta$), a symmetric initial state
     $\Theta \rho_0 \Theta^\dagger = \rho_0$ evolves to a symmetric state with
     $\langle B \rangle_{U \rho_0 U^\dagger} = 0$.
   - Along any continuous-time solution of $i \dot{\rho} = [H, \rho]$ with Hermitian $H = H^\dagger$
     and $\Theta H = H \Theta$, the symmetry defect $\Delta(t) = \Theta \rho(t) \Theta^\dagger - \rho(t)$
     satisfies $i \dot{\Delta} = [H, \Delta]$ with $\Delta(0) = 0$. Its Hilbert–Schmidt squared
     norm $\operatorname{Tr}(\Delta(t)^\dagger \Delta(t))$ has identically zero time derivative,
     forcing $\Delta(t) = 0$ and hence $\langle B(t) \rangle = 0$ for all $t \in \mathbb{R}$.

3. **Condition 3 (Thermal equilibrium + $CPT$ invariance $\implies$ no baryogenesis):**
   Unlike $C$ and $CP$, the combined $CPT$ symmetry is **anti-unitary**: $\Theta = V K$ (with $V$
   unitary and $K$ entrywise complex conjugation), acting on operators by
   $\Phi_V(A) = V A^* V^\dagger$.
   - For Hermitian $B = B^\dagger$ and $\rho = \rho^\dagger$, $\operatorname{Tr}(B \rho)$ is real;
     if $\Phi_V(B) = -B$ and $\Phi_V(\rho) = \rho$, then
     $$\operatorname{Tr}(B \rho) = \overline{\operatorname{Tr}(B \rho)} = \operatorname{Tr}\bigl(\Phi_V(B)\Phi_V(\rho)\bigr) = -\operatorname{Tr}(B\rho),$$
     whence $\langle B \rangle_\rho = 0$.
   - Because $\Phi_V(H^k) = \Phi_V(H)^k$, if $\Phi_V(H) = H$ then every Hermitian thermal state
     $\rho_{\text{eq}}$ expressible as an entrywise limit of real-coefficient polynomials
     $\sum_{k=0}^{N-1} a_k H^k$ (in particular the Gibbs state $Z^{-1} e^{-\beta H}$ with
     $a_k = Z^{-1} (-\beta)^k / k!$) is $CPT$-invariant and satisfies $\langle B \rangle_{\text{eq}} = 0$
     **even when $B$, $C$, and $CP$ are all violated**.
   - In an energy eigenbasis $\{|i\rangle\}$ with energies $E_i$ and baryon numbers $B_i$, where
     $CPT$ acts as an involution $\sigma$ with $E_{\sigma(i)} = E_i$ and $B_{\sigma(i)} = -B_i$,
     the canonical Gibbs distribution $p_{\text{eq}}(i) = Z^{-1} e^{-\beta E_i}$ satisfies
     $\langle B \rangle_{\text{eq}} = \sum_i B_i p_{\text{eq}}(i) = 0$.

### 2. Kinetic / master-equation (Boltzmann / Pauli) formulation

Consider the linear master equation for state occupation probabilities $p_i(t)$ with transition
rates $W_{ij}$ (from state $j$ to state $i$):
$$\frac{dp_i}{dt} = \sum_{j=1}^n \bigl(W_{ij} p_j - W_{ji} p_i\bigr).$$

1. **Total probability conservation:** $\sum_i \dot{p}_i = 0$, so $\sum_i p_i(t) = \sum_i p_i(0)$.
2. **Condition 1 (Baryon conservation):** Differentiating $\langle B(t) \rangle = \sum_i B_i p_i(t)$
   yields the exact rate identity
   $$\frac{d\langle B \rangle}{dt} = \sum_{i,j} (B_i - B_j) W_{ij} p_j(t).$$
   If $W_{ij} = 0$ whenever $B_i \neq B_j$, then $\langle B(t) \rangle = \langle B(0) \rangle$.
3. **Condition 2 ($C/CP$ invariance):** Suppose $\sigma$ is an involution with $B_{\sigma(i)} = -B_i$
   and $W_{\sigma(i),\sigma(j)} = W_{ij}$. For symmetric initial data $p_0(\sigma(i)) = p_0(i)$,
   the asymmetry vector $q_i(t) = p_i(\sigma(i)) - p_i(t)$ solves the same linear master equation
   with $q(0) = 0$. Its squared Euclidean norm $E(t) = \sum_i q_i(t)^2$ satisfies
   $|\dot{E}(t)| \le C E(t)$ with $C = 4 \sum_{i,j} |W_{ij}|$; monotonicity of $e^{\mp C t} E(t)$
   forces $E(t) = 0$ for all $t \in \mathbb{R}$, hence $p_t(\sigma(i)) = p_t(i)$ and
   $\langle B(t) \rangle = 0$.
4. **Condition 3 ($CPT$ + unitarity / detailed balance in equilibrium):**
   - **Unitarity + energy conservation (without detailed balance):** In the presence of $CP/T$
     violation, microscopic detailed balance $W_{ij} = W_{ji}$ fails; instead, $S$-matrix
     unitarity together with $CPT$ yields the cyclic-balance sum rule $\sum_j W_{ij} = \sum_j W_{ji}$.
     Combined with energy conservation ($E_i \neq E_j \implies W_{ij} = 0$), this alone implies
     that the canonical Gibbs distribution $p_{\text{eq}}(i) = Z^{-1} e^{-\beta E_i}$ is a
     stationary solution ($\dot{p} = 0$) with $\langle B \rangle_{\text{eq}} = 0$.
   - **Classical detailed balance:** Likewise, $W_{ij} e^{-\beta E_j} = W_{ji} e^{-\beta E_i}$
     with $CPT$ symmetry ($E_{\sigma(i)} = E_i$, $B_{\sigma(i)} = -B_i$) makes $p_{\text{eq}}$
     stationary with $\langle B \rangle_{\text{eq}} = 0$.

### 3. Sakharov sufficiency: minimal out-of-equilibrium heavy-boson decay model

Consider a heavy boson $X$ and its antiparticle $\bar{X}$ with $CPT$-equal total decay width
$\Gamma_X = \Gamma_{\bar{X}} = \Gamma \ge 0$, decaying out of equilibrium (negligible inverse
decays) into two channels with baryon numbers $b_1, b_2$ and branching ratios $(r, 1-r)$ for $X$
and $(\bar{r}, 1-\bar{r})$ for $\bar{X}$ (into the conjugate channels of baryon numbers
$-b_1, -b_2$):
$$\dot{N}_X = -\Gamma N_X, \qquad \dot{N}_{\bar{X}} = -\Gamma N_{\bar{X}}, \qquad
  \dot{B} = \Gamma \Bigl[(r b_1 + (1-r) b_2) N_X - (\bar{r} b_1 + (1-\bar{r}) b_2) N_{\bar{X}}\Bigr].$$

From symmetric initial conditions $N_X(0) = N_{\bar{X}}(0) = N_0 > 0$ and $B(0) = 0$, the unique
exact solution for all $t \in \mathbb{R}$ is
$$N_X(t) = N_{\bar{X}}(t) = N_0 e^{-\Gamma t}, \qquad
  B(t) = N_0 (r - \bar{r})(b_1 - b_2)\bigl(1 - e^{-\Gamma t}\bigr).$$
For $\Gamma > 0$, $\lim_{t \to +\infty} B(t) = N_0 (r - \bar{r})(b_1 - b_2)$. Moreover, for every
$N_0 > 0$, $\Gamma \ge 0$, and $t > 0$,
$$B(t) \neq 0 \iff b_1 \neq b_2 \;\wedge\; r \neq \bar{r} \;\wedge\; \Gamma > 0,$$
demonstrating that baryon-number violation ($b_1 \neq b_2$), $C/CP$ violation ($r \neq \bar{r}$),
and active out-of-equilibrium decay ($\Gamma > 0$) are jointly both **necessary and sufficient**
to generate a nonzero baryon asymmetry. By contrast, in the reversible decay/inverse-decay
equation with factor $(N_X - N_{\text{eq}})$ and $(N_{\bar{X}} - N_{\text{eq}})$, staying in
thermal equilibrium ($N_X = N_{\bar{X}} = N_{\text{eq}}$) drives $\dot{B} = 0$ identically.

## What the Lean file proves

| Result | Lean declaration | Status |
|---|---|---|
| Quantum Condition 1 (unitary evolution, $[U, B] = 0$) | `quantum_condition1_unitary` | proved |
| Quantum Ehrenfest baryon rate $\frac{d}{dt}\langle B \rangle = -i\operatorname{Tr}([B, H]\rho)$ | `quantum_ehrenfest_baryon_rate` | proved |
| Quantum Condition 1 (continuous-time LvNE, $[H, B] = 0$) | `quantum_condition1_lvne` | proved |
| Unitary $C/CP$ symmetry vanishing lemma | `expectation_eq_zero_of_unitary_sym` | proved |
| Quantum Condition 2 (unitary evolution with $\Theta U = U \Theta$) | `quantum_condition2_unitary` | proved |
| Hilbert–Schmidt norm conservation & uniqueness for LvNE | `lvne_hilbertSchmidt_conserved`, `lvne_unique_zero` | proved |
| Quantum Condition 2 (continuous-time LvNE with $\Theta H = H \Theta$) | `quantum_condition2_lvne` | proved |
| Anti-unitary $CPT$ vanishing theorem | `expectation_eq_zero_of_antiunitary_cpt` | proved |
| Quantum Condition 3 (thermal real power series in $H$ + $CPT$) | `quantum_condition3_thermal_series` | proved |
| Eigenbasis Gibbs state & density matrix $CPT$ vanishing | `thermal_gibbs_cpt_baryon_zero`, `quantum_condition3_gibbs_matrix` | proved |
| Master-equation probability conservation | `masterEq_totalProb_conserved` | proved |
| Exact kinetic baryon rate & Master-equation Condition 1 | `masterEq_baryon_rate`, `masterEq_condition1` | proved |
| Linear master-equation uniqueness (Gronwall $L^2$ estimate) | `masterEq_unique_zero` | proved |
| Master-equation symmetry preservation & Condition 2 ($C/CP$) | `masterEq_sym_preserved`, `masterEq_condition2` | proved |
| Master-equation Condition 3 ($CPT$ + unitarity + energy conservation) | `masterEq_condition3_unitarity_equilibrium` | proved |
| Master-equation Condition 3 (detailed balance + $CPT$) | `masterEq_condition3_detailed_balance` | proved |
| Heavy-boson decay model: exact solution & uniqueness | `decayModel_explicit_solves`, `decayModel_unique_solution` | proved |
| Asymptotic baryon asymmetry $\lim_{t \to \infty} B(t) = N_0(r-\bar{r})(b_1-b_2)$ | `decayModel_asymptotic_baryon` | proved |
| Exact Sakharov necessity & sufficiency equivalence | `sakharov_sufficiency_iff` | proved |
| Strictly positive monotonic baryogenesis | `sakharov_strictly_positive_baryogenesis` | proved |
| Equilibrium suppression of reversible decay/inverse-decay rate | `reversible_decay_equilibrium_zero_rate` | proved |

## How the formal statements match the paper

- **Anti-unitary $CPT$ vs. unitary $C/CP$:** In quantum field theory, $C$ and $CP$ are represented
  by unitary operators $\Theta$, whereas $CPT$ is anti-unitary ($\Theta = V K$). Section 1
  formalizes both faithfully, proving that $C/CP$ invariance blocks baryogenesis dynamically
  (`quantum_condition2_unitary`, `quantum_condition2_lvne`) while anti-unitary $CPT$ invariance
  blocks baryogenesis statically in thermal equilibrium (`expectation_eq_zero_of_antiunitary_cpt`,
  `quantum_condition3_thermal_series`), without needing to assume $C$, $CP$, or $B$ invariance.
- **Unitarity without detailed balance:** In the master equation (Section 2),
  `masterEq_condition3_unitarity_equilibrium` captures the crucial Weinberg–Dolgov insight that
  $CPT$ plus $S$-matrix unitarity ($\sum_j W_{ij} = \sum_j W_{ji}$) and energy conservation
  suffice to make the Gibbs distribution stationary with $\langle B \rangle_{\text{eq}} = 0$ even
  when $CP/T$ violation breaks detailed balance ($W_{ij} \neq W_{ji}$).
- **Minimal heavy-boson decay realization:** Sakharov's 1967 paper sketched asymmetric decays of
  hypothetical superheavy particles ("maximons"); Section 3 formalizes the standard two-channel
  heavy-boson ($X, \bar{X}$) decay realization and proves the sharp iff equivalence showing all
  three conditions are jointly necessary and sufficient.
