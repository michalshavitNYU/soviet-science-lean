## Background

In 1940 N. K. Razumovsky collected data showing that the sizes of crushed particles (ores, gold
grains, sand) have logarithms that are close to normally distributed. Kolmogorov's short note
(*Doklady AN SSSR* 31(2), 1941, pp. 99–101) gives the mathematical explanation: a self-similar
discrete-time branching model of repeated random breakage in which the log-normal law appears
as a limit theorem for the whole particle population.

## The model and the result

### 1. Lineage mechanism

Particles break repeatedly. When a particle of size $r$ breaks, its fragments have sizes $kr$,
where the random ratios $k \in (0, 1]$ (or more generally $k > 0$) follow a law that **does not
depend on $r$** (the self-similarity hypothesis). Following one line of descent, after $n$ breaks
the size is

$$r_n = r_0\, k_1 k_2 \cdots k_n, \qquad \log\frac{r_n}{r_0} = \log k_1 + \dots + \log k_n .$$

The logarithm is a sum of independent, identically distributed terms, so by the central limit
theorem

$$\frac{\log (r_n/r_0) - n m}{\sqrt n} \;\Longrightarrow\; \mathcal N(0, v), \qquad
m = \mathbb E \log k, \quad v = \operatorname{Var} \log k .$$

That is, sizes become asymptotically **log-normal**, with the mean of $\log r$ drifting linearly
in $n$ and its variance growing linearly.

### 2. Kolmogorov's population model (expected-count dynamics)

Kolmogorov's 1941 note treats the **whole population** of particles in discrete time
$t = 0, 1, 2, \dots$. At each step $t \to t + 1$, every particle of size $r > 0$ independently
splits into a random finite collection of daughter particles whose relative sizes
$k_1, k_2, \dots > 0$ have expected-count (intensity) measure $Q$:

$$Q((0, k]) = \mathbb E\bigl[\#\{\text{daughters with relative size} \le k\}\bigr],$$

assumed **independent of $r$** (scale invariance), with finite positive total mean offspring
$q = Q((0, \infty)) > 0$ (equal to $Q(1)$ when all fragments have $k \in (0, 1]$).

Let $N(r, t)$ denote the expected number of particles at step $t$ of size $\le r$, and
$N(t) = N(\infty, t)$ the total expected number of particles at step $t$, starting from an
initial finite nonzero expected particle-size measure $\Lambda_0$ supported on $(0, \infty)$
with total initial count $N(0) = \Lambda_0((0, \infty)) > 0$. Independence of splitting and
scale invariance yield:

1. **Multiplicative integral recurrence**:
   $$N(r, t + 1) = \int_{(0, \infty)} N(r / k, t)\, dQ(k),$$
   or equivalently in log-size $x = \log r$, writing $T(x, t) = N(e^x, t)$ and
   $\tilde Q = Q \circ \log^{-1}$,
   $$T(x, t + 1) = \int_{\mathbb R} T(x - u, t)\, d\tilde Q(u).$$
2. **Exponential growth of total expected count**:
   $$N(t) = N(0)\, q^t.$$
3. **Spine / many-to-one identity**: normalizing $\mu_0 = (\Lambda_0 \circ \log^{-1}) / N(0)$
   and $\nu = \tilde Q / q$ to probability measures on $\mathbb R$, the normalized expected
   log-size distribution satisfies
   $$\frac{N(e^x, t)}{N(t)} = \frac{T(x, t)}{N(t)} = (\mu_0 * \nu^{*t})\bigl((-\infty, x]\bigr)
   = \mathbb P\!\left(X_0 + \sum_{j=0}^{t-1} \xi_j \le x\right),$$
   where $X_0 \sim \mu_0$ and $\xi_0, \xi_1, \dots$ are i.i.d. with law $\nu$, independent of
   $X_0$.
4. **Kolmogorov's population log-normal limit theorem**: letting
   $$A = \int_{\mathbb R} u\, d\nu(u), \qquad B = \int_{\mathbb R} (u - A)^2\, d\nu(u) > 0$$
   (with $\int u^2\, d\nu(u) < \infty$), for every $x \in \mathbb R$ and every finite nonzero
   initial size distribution $\Lambda_0$ supported on $(0, \infty)$,
   $$\lim_{t \to \infty} \frac{N\bigl(\exp(A t + x \sqrt{B t}), t\bigr)}{N(t)}
   = \Phi(x) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^x e^{-u^2/2}\, du.$$
   In particular, the contribution of the arbitrary initial size distribution $X_0 / \sqrt{B t}$
   vanishes in the limit.

### 3. Concrete branching-tree realization

To connect individual random particle populations directly to Kolmogorov's expected-count
recurrence, the Lean file also constructs a discrete-time multiplicative branching fragmentation
process on finite lists of particle sizes (`List ℝ`) via probability mass functions
(`PMF (List ℝ)`). Given an initial population law `init : PMF (List ℝ)` and a single-step
offspring law `offspring : PMF (List ℝ)`, at each generation (`stepPop`) every particle $r$ in
the current population independently draws a list of daughter ratios from `offspring`, scales
them by $r$, and concatenates all fragments. The expected particle-count measure
`expectedPopMeasure (popDist offspring init t)` is proved to satisfy Kolmogorov's exact
multiplicative convolution recurrence `sizeCountMeasure`, so the population log-normal limit
theorem applies directly to `popDist offspring init t`.

## What the Lean file proves

| Result | Lean | Status |
|---|---|---|
| $\log r_n = \sum_{i < n} \log k_i$ | `log_size` | proved |
| $\mathbb E[\log r_n] = n\, \mathbb E[\log k]$ | `log_size_mean` | proved |
| $\operatorname{Var}(\log r_n) = n \operatorname{Var}(\log k)$ | `log_size_variance` | proved |
| $(\log r_n - nm)/\sqrt n \Rightarrow \mathcal N(0, v)$ (lineage CLT) | `lognormal_limit` | proved |
| $N(r, t + 1) = \int N(r/k, t)\, dQ(k)$ | `expectedCountLE_succ` | proved |
| $T(x, t + 1) = \int T(x - u, t)\, d\tilde Q(u)$ | `logCountMeasure_Iic_succ` | proved |
| $N(t) = N(0)\, Q(\mathbb R)^t$ | `totalExpectedCount_eq` | proved |
| $N(e^x, t) / N(t) = (\mu_0 * \nu^{*t})((-\infty, x])$ | `spine_identity` | proved |
| $N(e^x, t) / N(t) = \mathbb P(X_0 + \sum_{j < t} \xi_j \le x)$ | `spine_random_walk_identity` | proved |
| One-step branching expectation $= (\text{popMeasure pop}) *_{\mathrm{m}} Q$ | `expectedPopMeasure_stepPop` | proved |
| Expected count of concrete branching process `popDist` $= \text{sizeCountMeasure}$ | `expectedPopMeasure_popDist` | proved |
| $\Phi(x) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^x e^{-u^2/2}\, du$ | `stdNormalCDF_eq_integral` | proved |
| Standardized $(\mu_0 * \nu^{*t})$ converges weakly to $\mathcal N(0, 1)$ | `standardized_convPow_weak_limit` | proved |
| $\lim_{t \to \infty} N(\exp(At + x\sqrt{Bt}), t) / N(t) = \Phi(x)$ (general $\Lambda_0$) | `population_lognormal_limit` | proved |
| Single initial particle specialization ($\Lambda_0 = \delta_{r_0}$) | `population_lognormal_limit_single_particle` | proved |
| Population log-normal limit for concrete branching process `popDist` | `branching_population_lognormal_limit` | proved |

### How the formalization matches the paper

- **Lineage theorems** (`log_size`, `log_size_mean`, `log_size_variance`, `lognormal_limit`):
  sizes are measured in units of the initial size ($r_0 = 1$), with i.i.d. positive ratios
  $k_i > 0$ and $\log k_0 \in L^2(P)$. `lognormal_limit` cites Mathlib's
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`.
- **Population model** (`sizeCountMeasure`, `expectedCountLE`, `totalExpectedCount`,
  `logCountMeasure`): Kolmogorov's hypothesis that fragments lie in $(0, 1]$ is relaxed to any
  finite nonzero intensity measure $Q$ supported on $(0, \infty)$ (`Q (Set.Iic 0) = 0`), with
  finite second moment (`MemLp id 2 ν`) and positive variance (`0 < logStepVar Q`) of the
  normalized log-size step law `ν = normalizeMeasure (Q.map Real.log)`. When $Q$ is supported
  on $(0, 1]$, `Q.real Set.univ` coincides with Kolmogorov's $Q(1)$.
- **Proof of the population limit theorem**: `standardized_convPow_weak_limit` computes the
  characteristic function of the standardized measure $(\mu_0 * \nu^{*t})$ directly, showing
  that the initial-distribution factor $\varphi_{\mu_0}(s / \sqrt{Bt}) \to 1$ while the step
  factor $\varphi_{\nu_{\mathrm{std}}}(s / \sqrt t)^t \to e^{-s^2/2}$ via Mathlib's
  `ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow`. Weak convergence follows from Mathlib's
  Lévy convergence theorem (`ProbabilityMeasure.tendsto_of_tendsto_charFun`), and pointwise
  convergence of the CDFs at every $x \in \mathbb R$ follows from Mathlib's Portmanteau theorem
  (`ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'`) since
  $\partial(-\infty, x] = \{x\}$ has $\mathcal N(0, 1)$-measure zero.

## Legacy

The same mechanism (a quantity built from many independent multiplicative factors) is the basis
of Kolmogorov's 1962 refinement of his turbulence theory, where the energy dissipation averaged
over a ball is modelled as log-normal, and of later multiplicative cascade models of
intermittency. The spine / many-to-one reduction used here also became a standard tool in the
modern theory of branching random walks and fragmentation processes.

## To check

- Exact bibliographic details (paper number and page range) of the English translation in
  *Selected Works of A. N. Kolmogorov*, Vol. II: *Probability Theory and Mathematical
  Statistics* (Kluwer, 1992).
- The note's own equation numbering in the original 1941 *Doklady AN SSSR* scan (pp. 99–101),
  to cite in the Lean result labels.
