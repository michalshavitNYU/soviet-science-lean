## Background

In 1906, A. A. Markov introduced what are now called finite-state Markov chains and proved a law
of large numbers for them under the assumption that every one-step transition probability
$p_{ij}$ is strictly positive. Over the next three decades the finite-state theory was refined
(including spectral and combinatorial analyses of reducible and periodic chains), while the
continuous-time analytic theory was opened by Kolmogorov's 1931 paper.

In this concise four-page 1936 note in *Matematicheskii Sbornik* (later expanded in his 1937
*Bulletin de l'Université d'État à Moscou* memoir), Kolmogorov founded the general discrete-time
theory for **countably many states**. Unlike the finite-state case, an irreducible countable chain
need not have a stationary probability distribution, and states can fail to return with
probability $1$ (transience) or return with probability $1$ while having infinite expected return
time (null recurrence). Kolmogorov introduced the structural classification of states that has
been standard in probability theory ever since.

## What the paper does

Given a countable set of states and one-step transition probabilities $P_{ij} \ge 0$ with
$\sum_j P_{ij} = 1$, the $n$-step transition probabilities $P^{(n)}_{ij}$ satisfy the
Chapman–Kolmogorov equations
$$P^{(m+n)}_{ik} = \sum_j P^{(m)}_{ij} P^{(n)}_{jk}.$$
Kolmogorov defines:

1. **Communication and classes.** States $i$ and $j$ communicate if each can be reached from the
   other with positive probability; communication partitions the state space into classes.
2. **Periodicity.** The period $d_i$ of a state $i$ is the greatest common divisor of all
   $n \ge 1$ with $P^{(n)}_{ii} > 0$. Communicating states share the same period.
3. **First-passage probabilities and recurrence.** Writing $L^{(n)}_{ji}$ for the probability of
   hitting $i$ for the first time at step $n \ge 1$ starting from $j$, and
   $L_{ji} = \sum_{n=1}^{\infty} L^{(n)}_{ji}$ for the total hitting probability, the renewal
   decomposition $P^{(n)}_{ji} = \sum_{m=1}^{n} L^{(m)}_{ji} P^{(n-m)}_{ii}$ links the return
   probability $L_{ii}$ to the Green's series $\sum_{n=0}^{\infty} P^{(n)}_{ii}$:
   state $i$ is recurrent ($L_{ii} = 1$) if and only if $\sum_{n=0}^{\infty} P^{(n)}_{ii} = \infty$.
   Recurrence and transience are class properties (solidarity), and for every transient state $i$,
   $P^{(n)}_{ji} \to 0$ as $n \to \infty$ for all $j$.
4. **Ergodic behaviour.** Kolmogorov analyses the asymptotic behaviour of $P^{(n)}_{ij}$ as
   $n \to \infty$ in terms of periodicity, recurrence, and mean return times. In the finite-state
   setting this yields the full ergodic theorem for irreducible aperiodic chains, relaxing
   Markov's (1906) strict positivity assumption on $P$ to primitivity of some power $P^m$.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| $n$-step row stochasticity $\sum_j P^{(n)}_{ij} = 1$ | `CountableChain.hasSum_step_one` | proved |
| Chapman–Kolmogorov equation $P^{(m+n)}_{ik} = \sum_j P^{(m)}_{ij} P^{(n)}_{jk}$ | `CountableChain.chapman_kolmogorov` | proved |
| Communication is an equivalence relation | `CountableChain.communicates_equivalence` | proved |
| Solidarity of period ($i \leftrightarrow j \implies d_i = d_j$) | `CountableChain.period_eq_of_communicates` | proved |
| First-passage (renewal) decomposition $P^{(n)}_{ji} = \sum_{m=1}^{n} L^{(m)}_{ji} P^{(n-m)}_{ii}$ | `CountableChain.step_succ_eq_sum_firstHit` | proved |
| Kolmogorov's recurrence criterion ($\sum_n P^{(n)}_{ii} = \infty \iff L_{ii} = 1$) | `CountableChain.isRecurrent_iff_tsum_firstHit_eq_one` | proved |
| Solidarity of recurrence and transience across communicating states | `CountableChain.isRecurrent_iff_of_communicates` | proved |
| Transient decay ($i$ transient $\implies P^{(n)}_{ji} \to 0$ for all $j$) | `CountableChain.tendsto_zero_of_isTransient` | proved |
| Finite irreducible aperiodic chain is primitive | `CountableChain.isPrimitive_of_irreducible_aperiodic` | proved |
| Finite primitive ergodic theorem (unique $\pi > 0$, uniform geometric rate $C r^n$) | `CountableChain.ergodic_theorem_primitive` | proved |
| Finite-state irreducible aperiodic ergodic theorem | `CountableChain.ergodic_theorem_finite_irreducible_aperiodic` | proved |
| Erdős–Feller–Pollard discrete renewal theorem ($u_n \to 1 / \mu$) | `renewal_tendsto_inv_mean` | proved |
| Mean return time lower bound ($\mu_j \ge 1$ for recurrent $j$) | `CountableChain.meanReturnTime_ge_one_of_isRecurrent` | proved |
| Diagonal aperiodic ergodic limit ($P^{(n)}_{jj} \to 1 / \mu_j$) | `CountableChain.tendsto_step_self_of_recurrent_aperiodic` | proved |
| Periodic diagonal ergodic limit ($P^{(md)}_{jj} \to d / \mu_j$) | `CountableChain.tendsto_step_periodic` | proved |
| Solidarity of positive and null recurrence | `CountableChain.isPositiveRecurrent_iff_of_communicates` / `isNullRecurrent_iff_of_communicates` | proved |
| Off-diagonal aperiodic ergodic theorem ($P^{(n)}_{ij} \to 1 / \mu_j$) | `CountableChain.tendsto_step_of_irreducible_aperiodic` | proved |
| Cesàro ergodic theorem (any period $d \ge 1$, positive or null recurrent) | `CountableChain.tendsto_cesaro_of_irreducible_recurrent` | proved |
| Stationary distribution exists iff positive recurrent | `CountableChain.exists_stationary_iff_positiveRecurrent` | proved |
| Existence and uniqueness of stationary distribution $\pi_j = 1 / \mu_j > 0$ | `CountableChain.exists_unique_stationary_of_positiveRecurrent` | proved |

## How the formal statements match the paper

- **Countable transition kernel.** `CountableChain ι` (with `[Countable ι]`) packages a
  nonnegative kernel `p : ι → ι → ℝ` with `HasSum (p i) 1` for every `i`. The $n$-step transitions
  `P.step n i j` are defined recursively via `tsum` (`∑'`), and both row stochasticity and
  Chapman–Kolmogorov are proved by Tonelli/Fubini for nonnegative series (`summable_prod_of_nonneg`
  and `Summable.tsum_comm` from Mathlib).
- **Communication and period.** `P.Communicates i j` is defined as
  `(∃ m : ℕ, 0 < P.step m i j) ∧ (∃ n : ℕ, 0 < P.step n j i)`. Allowing $m = 0$ makes
  communication reflexive on every state, so `P.Communicates` is an equivalence relation on the
  whole state space `ι`. The period `P.period i` is the greatest common divisor (`setGcd`) of
  `P.returnTimes i = {n : ℕ | 0 < n ∧ 0 < P.step n i i}` (returning `0` if the set is empty).
  Solidarity of period uses the path-concatenation bound
  $P^{(m+n+k)}_{ii} \ge P^{(m)}_{ij} P^{(n)}_{jj} P^{(k)}_{ji}$.
- **First-passage probabilities and recurrence.** Instead of constructing a path-space probability
  measure, the first-passage probabilities $L^{(n)}_{ji}$ (`P.firstHit i n j`) are defined
  directly via taboo transition probabilities `P.taboo i n j k` (paths of length $n$ avoiding $i$
  at steps $1, \dots, n$). Induction gives both the conservation law
  $\sum_{m=0}^n L^{(m)}_{ji} + \sum'_k {}_{i}P^{(n)}_{jk} = 1$ (hence $\sum'_m L^{(m)}_{ji} \le 1$)
  and the exact renewal decomposition $P^{(n)}_{ji} = \sum_{m=0}^{n} L^{(m)}_{ji} P^{(n-m)}_{ii}$
  for $n \ge 1$. Recurrence is formalized as `P.IsRecurrent i := ¬ Summable (fun n ↦ P.step n i i)`,
  proved equivalent both to divergence of the `ENNReal` Green's series (`P.greenSeries i = ⊤`) and
  to Kolmogorov's return-probability criterion `∑' m, P.firstHit i m i = 1`.
- **Finite-state ergodic theorem (extending Markov 1906).** Every `[Fintype ι]` is automatically
  `[Countable ι]`, so finite chains are instances of `CountableChain ι`. A self-contained
  Schur/Frobenius lemma (`exists_forall_ge_mem_of_add_closed_gcd_one`) proves that every finite
  irreducible aperiodic chain is primitive ($\exists m > 0,\ \forall i, j,\ P^{(m)}_{ij} > 0$).
  Dobrushin/Markov contraction on the strictly positive $m$-step kernel $P^m$ then produces the
  unique strictly positive stationary distribution $\pi$ and the uniform geometric convergence
  bound $|P^{(n)}_{ij} - \pi_j| \le C r^n$ with $0 \le r < 1$. All proofs are built directly on
  standard Mathlib foundations (topology, infinite sums, real powers, and `Finset.gcd`).
- **Infinite-state ergodic theory (positive recurrence, null recurrence, and stationary
  distributions).** For a state $j$, the mean return time
  $\mu_j = \sum_{n=0}^{\infty} n L^{(n)}_{jj} \in [0, \infty]$ is defined in `ENNReal` as
  `P.meanReturnTime j`, distinguishing positive recurrence (`P.IsRecurrent j ∧ P.meanReturnTime j ≠ ⊤`)
  from null recurrence (`P.IsRecurrent j ∧ P.meanReturnTime j = ⊤`). A self-contained formalization
  of the Erdős–Feller–Pollard (1949) discrete renewal theorem (`renewal_tendsto_inv_mean`) proves
  $u_n \to 1/\mu$ (with $1/\infty = 0$) via tail-sum convolution $\sum_{k=0}^n r_k u_{n-k} = 1$,
  extremal-subsequence shifting along the additive subsemigroup generated by $\{k > 0 : f_k > 0\}$,
  and the Schur/Frobenius coin-problem lemma. Applying this directly to $L^{(n)}_{jj}$ and to its
  period-$d$ decimation $L^{(md)}_{jj}$ yields:
  - the diagonal aperiodic limit $P^{(n)}_{jj} \to (\mu_j)^{-1}$ and periodic limit
    $P^{(md)}_{jj} \to d(\mu_j)^{-1}$;
  - solidarity of positive recurrence and null recurrence across communicating classes;
  - the off-diagonal aperiodic limit $P^{(n)}_{ij} \to (\mu_j)^{-1}$ via first-passage hitting
    probability $\sum_{m} L^{(m)}_{ij} = 1$ and dominated convergence;
  - the Cesàro ergodic theorem $\frac{1}{N}\sum_{n=0}^{N-1} P^{(n)}_{ij} \to (\mu_j)^{-1}$ for
    every pair of states and arbitrary period $d \ge 1$ (both positive- and null-recurrent); and
  - existence and uniqueness of the countable-state stationary distribution: an irreducible
    countable chain admits a stationary probability distribution $\pi$ (`P.IsStationary π`) if and
    only if it is positive recurrent, in which case $\pi$ is unique and given explicitly by
    $\pi_j = (\mu_j)^{-1} > 0$.

## To check

- Exact theorem and section numbering in the 1936 *Matematicheskii Sbornik* note (pp. 607–610),
  and the exact German terminology used for *essential*, *recurrent*, *transient*, and *period*
  (e.g., *wesentlich*, *rückkehrend* / *rekurrent*), against a scan of the original paper.
- Whether an English translation appears in *Selected Works of A. N. Kolmogorov*, Vol. II
  (*Probability Theory and Mathematical Statistics*, ed. A. N. Shiryaev, Kluwer, 1992), and if so
  its exact page numbers, to add to `existing_translations`.
