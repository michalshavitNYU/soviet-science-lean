## Background

In [his 1906 paper](1906-markov-law-large-numbers-dependent.html) (`SovietLean.Probability.Markov1906`),
Andrei Andreevich Markov (1856–1922) introduced sequences of dependent random variables linked in a
chain to refute P. A. Nekrasov's claim that independence is necessary for the law of large numbers.
He continued the theory in 1907 ("Investigation of a remarkable case of dependent trials", proving
the central limit theorem and computing the variance/dispersion factor $(1 + \delta)/(1 - \delta)$
for the simple two-state chain) and in 1911 ("On a case of trials connected in a complex chain",
extending the analysis to second-order binary chains).

The present 1913 note—presented to the Imperial Academy of Sciences on 23 January 1913—gives
Markov's first concrete empirical demonstration of chain dependence outside urn models. By counting
vowels and consonants in the first $20\,000$ letters of Alexander Pushkin's *Eugene Onegin*, Markov
showed that natural-language text exhibits strong short-range negative correlation (alternation of
vowels and consonants) whose dispersion is accurately predicted by his simple- and complex-chain
formulas. This paper is widely regarded as the beginning of statistical language modelling.

## What the paper does

1. **Data and two groupings into $200$ hundreds (pp. 153–157, 160).** Markov takes the first
   $20\,000$ Russian letters of *Eugene Onegin* (Chapter 1 and 16 stanzas of Chapter 2), dropping
   the silent signs `ъ` and `ь`, and classifies each letter as a vowel or consonant. He divides the
   text into $200$ consecutive blocks of $100$ letters, writes each hundred as a $10 \times 10$
   square, and pairs columns $(1,6), (2,7), (3,8), (4,9), (5,10)$. Summing these five paired-column
   counts across each group of five consecutive hundreds ($500$ letters) produces the forty
   $6 \times 6$ tables on p. 155:
   - The **bottom rows** give the $200$ *sequential* hundred-letter vowel counts
     ($42, 46, 40, 44, 43, \ldots$): total $8638$ vowels, mean $43.19$ ($p \approx 0.4319 \approx
     0.432$), sum of squared deviations from $43.2$ equal to $1022.8$ (variance $5.114$ per
     hundred, or $0.05114$ per letter). Compared to the independent binomial variance
     $p q = 0.432 \times 0.568 = 0.245376$, the empirical dispersion coefficient is
     $5114 / 24537.6 \approx 0.208 \approx \frac{1}{5}$.
   - The **rightmost bold columns** give $200$ *column-paired* hundred-letter counts
     ($49, 42, 38, 42, 44, \ldots$) whose letters are spaced $5$ apart in the text (no adjacent
     letters inside a hundred). They have the same mean $43.19$, but a much larger sum of squared
     deviations from $43.2$, namely $5788.8$ ($28.944$ per hundred), giving an empirical dispersion
     coefficient of $28944 / 24537.6 \approx 1.18$—close to the independent value $1$.
2. **Simple chain model (p. 158).** Counting consecutive pairs `vowel, vowel` gives $1104$, so
   $p_1 \approx 1104/8638 \approx 0.128$. Subtracting gives $8638 - 1104 = 7534$ pairs
   `vowel, consonant` and $11361 - 7534 = 3827$ pairs `consonant, consonant`, yielding
   $p_0 \approx 7534/11361 \approx 7534/11362 \approx 0.663$ and $\delta = p_1 - p_0 = -0.535$.
   The simple-chain theoretical dispersion coefficient is
   $$\frac{1 + \delta}{1 - \delta} = \frac{465}{1535} \approx 0.3,$$
   already much closer to $0.208$ than $1$.
3. **Complex (second-order) chain model (pp. 159–160).** Counting triples `vowel, vowel, vowel`
   ($115$) and `consonant, consonant, consonant` ($505$) yields
   $p_{1,1} \approx 115/1104 \approx 0.104$ and $q_{0,0} \approx 505/3827 \approx 0.132$. From the
   second-order stationary balance equations,
   $$\varepsilon = p_{1,1} - p_{0,1} = \frac{p_{1,1} - p_1}{q_1} = \frac{-24}{872} \approx -0.027,
     \qquad
     \eta = q_{0,0} - q_{1,0} = \frac{q_{0,0} - q_0}{p_0} = -\frac{205}{663} \approx -0.309.$$
   Substituting into Markov's 1911 complex-chain dispersion formula (p. 159),
   $$\frac{1 + \delta}{1 - \delta}\left\{\frac{1 + \varepsilon}{2(1 - \varepsilon)}
     + \frac{1 + \eta}{2(1 - \eta)}\right\} + \frac{(q - p)(\eta - \varepsilon)}{(1 - \varepsilon)(1 - \eta)},$$
   yields $0.195$, in striking agreement with the observed $0.208$.
4. **Least squares without independence and grouping tests (pp. 157, 160–162).** Markov notes that
   in the method of least squares, linearity of expectation guarantees the two basic expectation
   identities (for the weighted average and for the weighted mean squared deviation) even when the
   observations are dependent; only the additive weight rule for the final estimate breaks down.
   This explains why the error variance of the overall mean $43.19$ is still estimated by
   $5.114 / 200 = 0.02557$ rather than $28.944 / 200 = 0.14472$: the $200$ column-paired hundreds
   are negatively coupled within each group of $5$. Grouping the $200$ counts in sums of $2$, $4$,
   and $5$ confirms this: for the sequential hundreds the sum of squared deviations stays roughly
   constant ($1022.8 \to 827.6, 975.2, 1004$), whereas for the column-paired hundreds it drops
   nearly sixfold ($5788.8 \to 3551.6, 3087.2$ [printed $3089.2$], $1004$).

## What the Lean file proves

Every listed result is proved in `SovietLean/Probability/Markov1913.lean` using only Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`); there is no `sorry`.

| Paper | Lean | Status |
|---|---|---|
| pp. 153, 158: simple-chain stationary relations ($p = pp_1 + qp_0$, $q = pq_1 + qq_0$, $pq_1 = qp_0$, $p(1-\delta) = p_0$, $q(1-\delta) = q_1$) | `simpleChain_stationary_relations` | proved |
| p. 158: exact finite-$n$ variance $E(S_n - np)^2 = pq\bigl(n\frac{1+\delta}{1-\delta} - \frac{2\delta(1-\delta^n)}{(1-\delta)^2}\bigr)$ | `simpleChain_second_moment_eq` | proved |
| p. 158: exact finite-$n$ dispersion ratio $E(S_n - np)^2 / (npq)$ | `simpleChain_dispersion_eq` | proved |
| p. 158: asymptotic simple-chain dispersion coefficient $(1 + \delta)/(1 - \delta)$ | `simpleChain_dispersion_tendsto` | proved |
| p. 159: second-order stationary balance $p_1 = p_1 p_{1,1} + q_1 p_{0,1}$ | `IsComplexChain.stationary_one` | proved |
| p. 159: second-order stationary balance $q_0 = q_0 q_{0,0} + p_0 q_{1,0}$ | `IsComplexChain.stationary_zero` | proved |
| p. 159: $\varepsilon = p_{1,1} - p_{0,1} = (p_{1,1} - p_1)/q_1$ | `IsComplexChain.eps_eq` | proved |
| p. 159: $\eta = q_{0,0} - q_{1,0} = (q_{0,0} - q_0)/p_0$ | `IsComplexChain.eta_eq` | proved |
| p. 159: algebraic equivalence of the two forms of the complex-chain dispersion formula | `complexDispersion_algebraic_eq` | proved |
| p. 159: reduction of `complexDispersion` to $(1 + \delta)/(1 - \delta)$ when $\varepsilon = \eta = 0$ | `complexDispersion_eq_simple` | proved |
| pp. 159–160: asymptotic dispersion theorem for a stationary complex (second-order) Markov chain | `IsComplexChain.dispersion_tendsto` | proved |
| p. 161: unbiasedness of the weighted average without independence | `weighted_mean_expectation` | proved |
| p. 161: expectation of the weighted mean squared deviation without independence | `weighted_sq_dev_expectation` | proved |
| pp. 157, 162: invariance of expected grouped sum of squared deviations for uncorrelated blocks | `grouped_sum_sq_dev_expectation` | proved |
| pp. 155–156: exact verification of all 40 tables, 8638 vowels, p. 156 frequency table, 103 in $[42,44]$, SS $= 1022.8$ | `onegin_seq_verification` | proved |
| p. 157: exact verification of grouped SS for sequential hundreds ($827.6, 975.2, 1004$) | `onegin_seq_grouped_ss` | proved |
| pp. 155, 160: exact verification of p. 160 frequency table and SS $= 5788.8$ | `onegin_alt_verification` | proved |
| p. 162: exact verification of grouped SS for column-paired hundreds ($3551.6, 3087.2, 1004$) | `onegin_alt_grouped_ss` | proved |
| pp. 157–160, 162: exact verification of pair/triple arithmetic ($\delta, \varepsilon, \eta$) and dispersion estimates | `onegin_dispersion_estimates` | proved |

How the formal statements match the paper:

- **Simple chain (reuse of `Markov1906`).** The formalization imports
  `SovietLean.Probability.Markov1906` and reuses `IsSimpleChain μ X p p₁ p₀` (matching Markov's
  remark on p. 153 that $p_0$ corresponds to $p_2$ or $p''$ in his 1906/1907 papers). The exact
  finite-$n$ variance formula `simpleChain_second_moment_eq` is derived from `Markov1906`'s
  covariance formula `IsSimpleChain.cov_eq'`, and yields both the finite-$n$ boundary correction
  $-2\delta(1 - \delta^n)/(n(1 - \delta)^2)$ and the limit $(1 + \delta)/(1 - \delta)$ as
  $n \to \infty$ for $|\delta| < 1$.
- **Complex (second-order) chain.** `IsComplexChain μ X p p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀` formalizes a
  stationary two-state sequence in which $P(X_k = 1) = p$, $P(X_k = 1, X_{k+1} = 1) = p p_1$,
  $P(X_k = 0, X_{k+1} = 1) = (1 - p) p_0$, and the conditional probability of $X_{k+2} = 1$ given
  the past $\mathcal{F}_{k+1} = \sigma(X_0, \ldots, X_{k+1})$ depends only on $(X_k, X_{k+1})$
  through the four probabilities $p_{1,1}, p_{1,0}, p_{0,1}, p_{0,0}$. All stationary balance
  identities (`stationary`, `stationary_one`, `stationary_zero`, `eps_eq`, `eta_eq`) are derived
  from these axioms rather than assumed separately.
- **Proof of the complex-chain dispersion theorem (`IsComplexChain.dispersion_tendsto`).** Rather
  than only verifying the algebraic equality on p. 159, we prove the probabilistic theorem itself:
  for any stationary complex chain with $0 < p < 1$ and $1 - \delta, 1 - \varepsilon, 1 - \eta \neq 0$,
  $E(\sum_{k<n} (X_k - p))^2 / (n p q) \to \text{complexDispersion}(p, \delta, \varepsilon, \eta)$.
  The proof uses the explicit closed-form solution of the Poisson equation $(I - P)g = f$ on the
  four pair states:
  $$g(0,0) = 0, \quad g(0,1) = \frac{1}{(1-\delta)(1-\eta)}, \quad
    g(1,0) = \frac{\eta}{(1-\delta)(1-\eta)}, \quad
    g(1,1) = \frac{1}{(1-\delta)(1-\varepsilon)} + \frac{\eta}{(1-\delta)(1-\eta)},$$
  which decomposes $\sum_{k<n}(X_k - p)$ into a sum of pairwise orthogonal, stationary martingale
  differences of variance $p q \cdot \text{complexDispersion}(p, \delta, \varepsilon, \eta)$ plus a
  uniformly bounded telescoping boundary term.
- **Least-squares identities (p. 161).** `weighted_mean_expectation` and
  `weighted_sq_dev_expectation` formalize the two expectation identities on p. 161 with no
  independence hypothesis. `grouped_sum_sq_dev_expectation` formalizes the invariance of the
  expected grouped sum of squared deviations under pairwise uncorrelatedness (the theoretical
  benchmark behind the grouping tests on pp. 157 and 162).
- **Exact data verification.** All $40 \times 5 \times 5 = 1000$ interior cell counts of the forty
  tables on p. 155 are encoded in `oneginTables`. Every row sum, column sum, table total, frequency
  histogram (pp. 156 and 160), sum of squared deviations, and grouped sum of squared deviations is
  checked by exact integer arithmetic (`decide`), and the real-number dispersion comparisons
  (pp. 157–160, 162) are verified by `norm_num`.

## Remarks on the text

- **Classification of `й` as a vowel.** Checking the two sample 100-letter passages printed on
  p. 156 confirms that Markov counted `й` (*и краткое*, short `и`) as a vowel: excluding `й`, the
  first 100-letter excerpt (`мой дядя... другим на`) has $41$ vowels and one `й` (`мой`), giving
  Markov's count of $42$; the second excerpt (`ука но боже мой... забавлят ем`) has $45$ vowels and
  one `й` (`мой`), giving Markov's count of $46$. Pre-1918 orthography (`ѣ`, genitive ending
  `-аго` in `полуживаго`) is used, while `ъ` and `ь` are omitted throughout.
- **Symbol for "approximately equal to".** Throughout pp. 156–162 the Imperial Academy press prints
  an equals sign crossed by a vertical bar to mean "approximately equal to". In the translation
  this symbol is rendered as $\approx$.
- **Coefficient of dispersion.** As Markov notes parenthetically on p. 157, he defines the
  coefficient of dispersion as the variance ratio $Q^2 = \operatorname{Var}(S_n)/(n p q)$ rather
  than Lexis's $Q = \sqrt{\operatorname{Var}(S_n)/(n p q)}$.
- **Boundary letters of the $20\,000$-letter text (p. 158).** From the $8638$ vowels and $1104$
  `vowel, vowel` pairs Markov deduces $8638 - 1104 = 7534$ pairs `vowel, consonant`, and from
  "except for the first, all consonants must follow either a vowel or a consonant" he obtains
  $11361 - 7534 = 3827$ pairs `consonant, consonant`, and uses the same numerator $7534$ for
  `consonant, vowel` in $p_0 \approx 7534/11361 \approx 7534/11362$. This holds exactly because
  both the first letter (`м` in `мой`) and the $20\,000$th letter are consonants, so every vowel is
  followed by a letter and the numbers of `VC` and `CV` transitions are equal ($7534$).
- **Truncation of $\varepsilon$ (p. 159).** $-24/872 = -0.0275229\ldots$, which Markov truncates to
  $-0.027$ rather than rounding to $-0.028$. Using the unrounded rational values
  $\varepsilon = -24/872$ and $\eta = -205/663$ gives a complex-chain dispersion coefficient of
  $0.19480\ldots$ versus $0.19493\ldots$ with Markov's rounded values $(-0.027, -0.309)$—both
  rounding to $0.195$.

## Errata in the original

- **p. 162 (`3089.2` vs. `3087.2`).** For the second (column-paired) grouping of $200$ hundreds,
  combining the $200$ counts in consecutive groups of $4$ produces $50$ sums whose exact sum of
  squared deviations from $172.8$ is $3087.2$ (machine-verified in `onegin_alt_grouped_ss` directly
  from the $40$ tables on p. 155; note that $\sum_{i=1}^{50}(s_i - 173)^2 = 3090$ and
  $\sum_{i=1}^{50}(s_i - 172.8)^2 = 3090 - 2.8 = 3087.2$). Markov prints `3089,2`, a discrepancy of
  $+2$ (either a small hand-addition slip or a typesetting misprint of `7` as `9`). All other
  table sums, frequency histograms, and grouped sums of squared deviations ($1022.8$, $827.6$,
  $975.2$, $1004$, $5788.8$, $3551.6$, $1004$) are completely exact.

## To check

- **Title punctuation.** On p. 153 of the scan, the title has no comma before «иллюстрирующій»;
  modern Russian reprints (and `meta.yaml` here) insert the comma before the participial phrase
  «иллюстрирующий связь испытаний в цепь».
- **Cross-references to Markov's earlier works.** The paper cites three earlier works without full
  bibliographic details: "Investigation of a remarkable case of dependent trials" (1907), "On a
  case of trials connected in a complex chain" (1911), and Chapter VII (equalities (21) and (22))
  of his textbook *Calculus of Probabilities* (*Исчисленіе вѣроятностей*). The exact equation
  numbers (21) and (22) in the 1908/1913 editions of *Calculus of Probabilities* were not checked.
- **Link's 2006 English translation.** David Link's translation in *Science in Context* 19 (2006),
  no. 4, 591–600 is listed in `meta.yaml` from its bibliographic citation; it was not read or
  compared against our translation or against the scan.
- **Direct verification against Pushkin's text.** The $40$ tables on p. 155 were checked for
  complete internal consistency against all sums, histograms, and variances in the paper, and the
  two 100-letter excerpts on p. 156 were checked directly; Markov's letter-by-letter count of all
  $20\,000$ letters against a pre-1918 edition of *Eugene Onegin* was not repeated independently.
