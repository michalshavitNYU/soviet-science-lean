## Background

In the 1930s, John von Neumann and Paul Halmos introduced spectral invariants for
measure-preserving transformations of probability spaces: two metrically isomorphic systems must
induce unitarily equivalent Koopman operators on $L^2(X, \mu)$. For rotations of the circle and
other systems with pure point spectrum, the spectrum is a complete invariant. However, all
Bernoulli shifts—two-sided shift maps $T(\omega)_n = \omega_{n+1}$ on product probability spaces
$(\iota^{\mathbb Z}, p^{\otimes \mathbb Z})$—have the exact same countable Lebesgue spectrum on
the orthocomplement of the constants. For more than twenty years it remained open whether the
uniform $2$-shift (fair coin flips) and the uniform $3$-shift (fair three-sided die) are
metrically isomorphic.

In this 1958 *Doklady* note, A. N. Kolmogorov drew on Claude Shannon's information theory to
construct a **non-spectral metric invariant**, the entropy per unit time of a dynamical system,
immediately resolving von Neumann's isomorphism problem in the negative. A year later, Ya. G.
Sinai (1959) simplified Kolmogorov's original definition to the modern supremum over all finite
measurable partitions and established the generator theorem in full generality, giving the
invariant its name: **Kolmogorov–Sinai metric entropy**.

## What the paper does

Let $(X, \mathcal B, \mu)$ be a probability space and $T : X \to X$ a measure-preserving
transformation. For a finite measurable partition $\alpha = \{A_1, \dots, A_k\}$ of $X$, its
Shannon entropy is

$$H(\alpha) = \sum_{i=1}^k \eta(\mu(A_i)), \qquad \eta(x) = -x \log x \text{ (with } \eta(0) = 0\text{)}.$$

Iterating the join along the orbit of $T$ yields the $n$-step refinement
$\alpha^{(n)} = \bigvee_{k=0}^{n-1} T^{-k}\alpha$. Because partition entropy is subadditive
($H(\alpha \vee \beta) \le H(\alpha) + H(\beta)$) and invariant under $T$, the sequence
$a_n = H(\alpha^{(n)})$ is nonnegative and subadditive ($a_{m+n} \le a_m + a_n$). By Fekete's
lemma the dynamical entropy rate

$$h(T, \alpha) = \lim_{n \to \infty} \frac{1}{n} H\!\left(\bigvee_{k=0}^{n-1} T^{-k}\alpha\right)
  = \inf_{n \ge 1} \frac{1}{n} H\!\left(\bigvee_{k=0}^{n-1} T^{-k}\alpha\right)$$

exists and lies in $[0, H(\alpha)]$. Taking the supremum over all finite measurable partitions
defines the **Kolmogorov–Sinai metric entropy**

$$h(T) = \sup_{\alpha} h(T, \alpha) \in [0, \infty].$$

The core results are:

1. **Metric isomorphism invariance.** If $\varphi : (X, \mu) \to (Y, \nu)$ is a measure-preserving
   isomorphism conjugating $T$ and $S$ ($\varphi \circ T = S \circ \varphi$), then $h(T) = h(S)$.
2. **Generator theorem (Kolmogorov 1958 / Sinai 1959).** If $T$ is an invertible measure-preserving
   transformation and $\alpha$ is a finite measurable two-sided generator (meaning
   $\bigvee_{z \in \mathbb Z} T^{-z}\alpha$ generates the full $\sigma$-algebra), then
   $h(T) = h(T, \alpha)$.
3. **Bernoulli shifts and non-isomorphism.** For the two-sided Bernoulli shift on
   $(\iota^{\mathbb Z}, \mu^{\otimes \mathbb Z})$ with finite state space $\iota$, the time-zero
   coordinate partition is an independent generator, so
   $$h(T) = \sum_{i \in \iota} \eta(\mu(\{i\})).$$
   In particular, the uniform $k$-shift has entropy $\log k$, so the uniform $k$-shift and uniform
   $\ell$-shift are not metrically isomorphic whenever $k \ne \ell$ (in particular, the $2$-shift
   and $3$-shift are non-isomorphic).

(In 1970, Donald Ornstein proved the celebrated converse for Bernoulli shifts: two Bernoulli
shifts with equal Kolmogorov–Sinai entropy are metrically isomorphic.)

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| $0 \le H(\alpha)$ | `partEntropy_nonneg` | proved |
| $H(\alpha) \le \log |\iota|$ | `partEntropy_le_log_card` | proved |
| $H_\mu(\alpha \circ T) = H_\nu(\alpha)$ for measure-preserving $T$ | `partEntropy_comp_measurePreserving` | proved |
| $H(g \circ \beta) \le H(\beta)$ (refinement monotonicity) | `partEntropy_comp_le` | proved |
| $H(\alpha \vee \beta) \le H(\alpha) + H(\beta)$ (subadditivity) | `partEntropy_join_le` | proved |
| $H(\alpha \vee \beta) = H(\alpha) + H(\beta)$ for independent $\alpha, \beta$ | `partEntropy_join_eq_add_of_indepFun` | proved |
| Existence of $h(T, \alpha) = \lim_{n \to \infty} \frac{1}{n} H(\bigvee_{k<n} T^{-k}\alpha)$ | `tendsto_dynEntropy_div` | proved |
| Metric isomorphism invariance $h_\mu(T) = h_\nu(S)$ | `ksEntropy_eq_of_conjugate` | proved |
| Factor monotonicity $h_\nu(S) \le h_\mu(T)$ (mod-0 semiconjugacy) | `ksEntropy_le_of_modZeroSemiconjugate` | proved |
| Mod-0 (a.e.) conjugacy invariance $h_\mu(T) = h_\nu(S)$ | `ksEntropy_eq_of_modZeroConjugate` | proved |
| Generator theorem $h_\mu(T) = h_\mu(T, \alpha)$ | `ksEntropy_eq_of_generator` | proved |
| Bernoulli shift entropy $h = \sum_i \eta(\mu(\{i\}))$ | `ksEntropy_bernoulliShift` | proved |
| Uniform $k$-shift entropy $h = \log k$ | `ksEntropy_uniformBernoulliShift` | proved |
| Non-isomorphism of uniform $k$-shift and $\ell$-shift ($k \ne \ell$) | `not_conjugate_uniformBernoulliShift` | proved |
| Non-isomorphism of the uniform $2$-shift and $3$-shift | `not_conjugate_two_three_shift` | proved |
| Mod-0 non-isomorphism of uniform $k$-shift and $\ell$-shift ($k \ne \ell$) | `not_modZeroConjugate_uniformBernoulliShift` | proved |
| Mod-0 non-isomorphism of the uniform $2$-shift and $3$-shift | `not_modZeroConjugate_two_three_shift` | proved |
| Markov entropy rate bounds $0 \le h(\pi, P) \le \log |\iota|$ | `markovEntropyRate_nonneg`, `markovEntropyRate_le_log_card` | proved |
| Bernoulli special case $P_{ij} = p_j$ of Markov entropy rate | `markovEntropyRate_bernoulli` | proved |
| Exact $n$-step Markov entropy $H(\alpha^{(n)}) = H(\pi) + (n - 1) h(\pi, P)$ | `dynEntropy_markov` | proved |
| Dynamical entropy rate of a Markov shift $h(T, \alpha) = h(\pi, P)$ | `dynEntropyRate_markov` | proved |
| Metric entropy of a Markov shift with generator $h_\mu(T) = h(\pi, P)$ | `ksEntropy_markovShift` | proved |
| Exact entropy of the constructed two-sided finite-state Markov shift | `ksEntropy_twoSidedMarkovShift` | proved |

### How the formal statements match the paper

- **Partitions as finite-valued observables.** A finite measurable partition of $(X, \mu)$ is
  modeled as a map $\alpha : X \to \iota$ into a finite type `[Fintype ι]` with every fiber
  $\alpha^{-1}(\{i\})$ measurable (`IsMeasurablePartition α`). Joins $\alpha \vee \beta$ become
  pairing maps `partJoin α β`, pullbacks become composition `α ∘ T`, and the $n$-step dynamical
  refinement becomes `dynJoin T α n : X → (Fin n → ι)`.
- **Universe-polymorphic supremum.** `ksEntropy μ T : ℝ≥0∞` takes the supremum over all
  `k : ℕ` and measurable partitions `α : X → Fin k`. Since `partEntropy` is invariant under
  bijective relabeling (`partEntropy_comp_equiv`), every finite measurable partition into any
  finite type $\iota$ in any universe is bounded by `ksEntropy μ T`
  (`dynEntropyRate_le_ksEntropy`), and metric isomorphism invariance
  (`ksEntropy_eq_of_conjugate`, `ksEntropy_eq_of_modZeroConjugate`) holds across arbitrary universes.
- **Natural logarithms and Mathlib credits.** All entropies use natural logarithms via Mathlib's
  `Real.negMulLog` (by Rémy Degenne) and its concavity `Real.concaveOn_negMulLog`, rather than
  base-$2$ logarithms; this scales all entropies by $\log 2 > 0$ and preserves all identities,
  inequalities, and non-isomorphism results. Convergence of $a_n / n$ cites Mathlib's Fekete
  subadditive lemma (`Subadditive.tendsto_lim`, by Sébastien Gouëzel). The two-sided Bernoulli
  product measure uses Mathlib's `Measure.infinitePi` (`Mathlib.Probability.ProductMeasure`), and
  the two-sided stationary Markov measure uses Mathlib's Ionescu–Tulcea trajectory kernel
  (`ProbabilityTheory.Kernel.traj` in `Mathlib.Probability.Kernel.IonescuTulcea.Traj`).
- **Proof of the generator theorem.** The file proves the chain rule
  $H(\alpha \vee \beta) = H(\alpha) + H(\beta \mid \alpha)$, monotonicity of conditioning,
  subadditivity of conditional entropy, the triangle bound
  $h(T, \gamma) \le h(T, \beta) + H(\gamma \mid \beta)$, Fano's inequality
  $H(\gamma \mid \beta) \le \eta(1 - \varepsilon) + \eta(\varepsilon) + \varepsilon \log m$
  (where $\varepsilon = \mu(\{\gamma \ne \beta\})$), and approximation of measurable sets in
  symmetric difference by finite two-sided cylinders via the $\sigma$-algebra of approximable sets.
- **Mod-0 (almost-everywhere) conjugacies.** Kolmogorov states isomorphism of automorphisms of
  Lebesgue spaces modulo sets of measure zero. Beyond strict conjugacies
  (`ksEntropy_eq_of_conjugate`), `IsModZeroConjugate μ T ν S` encodes a.e. mutually inverse
  measure-preserving intertwiners `φ, ψ`, `ksEntropy_le_of_modZeroSemiconjugate` proves factor
  monotonicity $h_\nu(S) \le h_\mu(T)$ using `partEntropy_congr_ae` and finite-iterate a.e.
  intertwining, `ksEntropy_eq_of_modZeroConjugate` establishes full mod-0 invariance, and
  `not_modZeroConjugate_uniformBernoulliShift` rules out even mod-0 conjugacies between uniform
  $k$-shifts and $\ell$-shifts ($k \ne \ell$).
- **Finite-state Markov shifts.** For any stochastic matrix $P$ and stationary distribution $\pi$
  on a finite state space $\iota$, the Markov entropy rate
  `markovEntropyRate π P` equals $-\sum_{i,j} \pi_i P_{ij} \log P_{ij}$. For any dynamical
  partition satisfying the Markov cylinder formula (`IsMarkovPartition`), induction via
  `Fin.snocEquiv` gives the exact $n$-step entropy `dynEntropy_markov`, rate
  `dynEntropyRate_markov`, and full metric entropy `ksEntropy_markovShift`. Moreover, gluing
  forward (`P`) and time-reversed (`revMatrix π P`) Ionescu–Tulcea trajectories at time $0$
  constructs the genuine two-sided stationary Markov measure `markovMeasure` on $\iota^{\mathbb Z}$,
  whose shift invariance (`measurePreserving_bernoulliShift_markovMeasure`) and exact metric
  entropy (`ksEntropy_twoSidedMarkovShift`) are proved without axioms.

## To check

- The exact theorem, definition, and section numbering in the 1958 *Doklady* note (pp. 861–864)
  against a physical scan, so the Lean labels can cite them directly.
- Details of Kolmogorov's 1959 follow-up note (*Doklady* 124 (1959), 754–755) and Sinai's 1959
  note (*Doklady* 124 (1959), 768–771) regarding the revision of the 1958 definition.
- Citation details for the English translation in *Selected Works of A. N. Kolmogorov*, Vol. III
  (*Information Theory and the Theory of Algorithms*, Kluwer, 1993).
