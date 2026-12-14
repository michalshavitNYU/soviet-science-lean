<!-- AI-drafted translation from the Russian; section/lemma/theorem headings, page markers, and footnotes follow the 1939 UMN reprint of the 1930 original. -->

*Translated from the Russian original in* Izvestiya Donskogo Politekhnicheskogo Instituta v Novocherkasske *14 (1930), 3–27, read from the page images of the 1939 verbatim reprint in* Uspekhi Matematicheskikh Nauk *6 (1939), 9–25, on [Math-Net.Ru](https://www.mathnet.ru/rus/rm8935). Draft translation by Gemini (AI), not yet checked by a second reader. Page numbers of the 1939 reprint are marked in [square brackets]. Apparent misprints in the source are preserved as printed and flagged in [square-bracketed translator's notes].*

[p. 9]

# ON ADDITIVE PROPERTIES OF NUMBERS ¹).

**L. G. Schnirelmann.**

Let us call a sequence of natural numbers $n_1, n_2, \ldots, n_k, \ldots$ a sequence of density greater than $\alpha$ ($\alpha > 0$) if the lower limit of the ratio $\frac{k}{n_k}$ is greater than $\alpha$.

**First Main Lemma.** *Whatever the sequence $n_1, n_2, \ldots$ of density greater than $\alpha > 0$, one can decompose every number $x$ into a sum of $2\left[\frac{1}{\alpha}\right]$ terms of this sequence, up to a summand not exceeding a fixed constant $A$ (not depending on the decomposed $x$, only on the sequence $n_1, n_2, \ldots$).*

Let us denote by $N(x)$ the number of terms of the sequence $n_1, n_2, \ldots$ not exceeding $x$.

If $N(x) > \frac{x}{2}$, then the number $x$ evidently decomposes into a sum of two terms of the sequence. Indeed, consider the sequence $x - n_1, x - n_2, \ldots, x - n_k, \ldots$; the number of terms of this sequence not exceeding $x$ is the same as for the preceding one, i.e., greater than $\frac{x}{2}$. Therefore there exists a term $n_i$ of the first sequence which is equal to some term $x - n_j$ of the second sequence. Hence we deduce: $x = n_i + n_j$. [Translator's note: if $x$ itself is a term of the sequence, $x - x = 0$ is included among the differences, and for odd $x$ with $N(x) = \frac{x+1}{2}$ (e.g. $x = 3$, $\{n_i\} = \{1, 3, \ldots\}$), $x$ is already a single term of the sequence rather than a sum of two terms; the lemma allows at most $2[1/\alpha]$ terms.]

Let $N(x) \le \frac{x}{2}$. If the density of the sequence exceeds $\alpha > 0$, then there exists a number $p$ possessing the following property: whatever $m \ge p$, the relation $N(m) \ge (\alpha - \sigma) m$ holds ($\sigma$ is an arbitrarily small positive number).

Assume that $x \ge p$.

Consider the sum $R(x)$ of all differences $n_{i+1} - n_i$ which are greater than $p$, with $n_i < n_{i+1} \le x$.

Two cases are possible: 1) $R(x) \le \frac{1}{2} x$, 2) $R(x) > \frac{1}{2} x$.

In the first case the number of all integers differing from terms of the sequence $n_1, n_2, \ldots, n_k, \ldots$ by at most $\frac{1}{2}(p + 1)$ is greater than $\frac{1}{2} x$. Therefore one can decompose $x$ into a sum of two terms of the sequence $n_1, n_2, \ldots$ and one summand not exceeding $p + 1$.

---

¹) First published in *Izvestiya Donskogo Politekhnicheskogo Instituta v Novocherkasske* [Proceedings of the Don Polytechnic Institute in Novocherkassk], vol. XIV (1930), pp. 3–27.

---

[p. 10]

In the second case let us insert between every two consecutive terms $n_i$ and $n_{i+1}$ of our sequence such that $n_{i+1} - n_i > p$, the following sequence of numbers: $n_i + n_1, n_i + n_2, \ldots, n_i + n_j$ (up to the largest $n_i + n_j$ not exceeding $n_{i+1}$). By virtue of the properties of the number $p$ we obtain $j \ge (\alpha - \sigma)(n_{i+1} - n_i)$. The total number of inserted terms exceeds $(\alpha - \sigma) \sum (n_{i+1} - n_i) = (\alpha - \sigma) R(x) \ge \frac{1}{2}(\alpha - \sigma) x$.

Let us denote the terms of the new sequence by $m_1, m_2, \ldots, m_k, \ldots$. This sequence contains more than $(\alpha - \sigma) x + \frac{\alpha - \sigma}{2} x$ terms not exceeding $x$. If this number is greater than $\frac{x}{2}$, then $x$ can be decomposed into a sum of two terms of the new sequence, i.e., four terms of the original one. In the contrary case we repeat the preceding reasoning as applied to the new sequence $m_1, m_2, \ldots$.

Let us form again the sum $R_1(x)$ of all differences $m_{i+1} - m_i$ not exceeding $p$ [Translator's note: misprint in the source (*не превосходящих $p$*); should read "greater than $p$" (*превосходящих $p$*).]; again two cases are possible: $R_1(x) \le \frac{x}{2}$ and $R_1(x) > \frac{x}{2}$. In the first case it is possible to decompose $x$ into a sum of two terms of the sequence $m_1, m_2, \ldots$, i.e., four terms of the original sequence [Translator's note: plus a summand not exceeding $p + 1$.], in the second case either the number $x$ decomposes into a sum of eight terms of the original sequence, or one can repeat the preceding process again.

Continuing this reasoning, we prove that either the number $x$ decomposes into a sum of $k$ terms of the original sequence and a summand not exceeding $p + 1$, or it is possible to construct a sequence consisting of $(k + 1)$-fold sums of terms of the original sequence, and moreover such that the number of terms of this new sequence not exceeding $x$ is greater than $(\alpha - \sigma) x + \frac{k}{2}(\alpha - \sigma) x = \frac{k + 2}{2}(\alpha - \sigma) x$. When $\frac{k + 2}{2}(\alpha - \sigma)$ exceeds $\frac{1}{2}$, i.e., $k \ge \left[\frac{1}{\alpha - \sigma}\right] - 1$, our process terminates, since in the last sequence the number of its terms not exceeding $x$ is greater than $\frac{1}{2} x$. Thus $x$ decomposes into a sum of at most $2\left[\frac{1}{\alpha - \sigma}\right]$ terms of the original sequence and a summand not exceeding $p + 1$. This proves the lemma with $A = p + 1$ (since for sufficiently small $\sigma > 0$, $\left[\frac{1}{\alpha - \sigma}\right] = \left[\frac{1}{\alpha}\right]$).

**Lemma Two.** *Consider a sequence $n_1, n_2, \ldots, n_k, \ldots$, where $n_j < C j \varphi(j)$ ($\varphi(j)$ is an increasing function of $j$ such that $\varphi(j) = o(\sqrt{j})$).*

*Denote by $A(u, x)$ the number of solutions of the equation $n_j - n_i = u$, where $n_i < n_j \le x$, and by $T(x, s)$ the sum $\sum_{u=1}^s A^2(u, x)$.*

*If for every $x > 0$, $T(x, s) < k s \frac{x^2}{\varphi^4(x)}$, then every number $x$ decomposes into a sum of a bounded number $L$ of terms of the sequence $n_1, n_2, \ldots$ and one summand not exceeding $A$. $L$ and $A$ do not depend on the decomposed number $x$, only on the sequence $n_1, n_2, \ldots$.*

[p. 11]

*Proof.* Let us form the double-entry table

$$\begin{array}{cccc}
n_1, & n_2, & \ldots, & n_k \\
2n_1, & n_1 + n_2, & \ldots, & n_1 + n_k \\
n_2 + n_1, & 2n_2, & \ldots, & n_2 + n_k \\
\ldots & \ldots & \ldots & \ldots \\
n_l + n_1, & n_l + n_2, & \ldots, & n_l + n_k
\end{array}$$

and estimate the number of distinct terms of this table not exceeding $x$.

Let $n_k \le x < n_{k+1}$. The first row of the table contains more than $\frac{x}{C \varphi(x)}$ terms, the second — more than $\frac{x - n_1}{C \varphi(x - n_1)} - A(n, x)$ [Translator's note: printed $A(n, x)$ for $A(n_1, x)$.] new terms, the third — more than $\frac{x - n_2}{C \varphi(x - n_2)} - A(n_2, x) - A(n_2 - n_1, x)$ terms not belonging to the first two rows, and so forth.

The entire table contains $M(x)$ distinct terms, where

$$\begin{aligned}
M(x) &\ge \frac{x}{C \varphi(x)} + \frac{x - n_1}{C \varphi(x - n_1)} - A(n_1, x) + \\
&\quad + \frac{x - n_2}{C \varphi(x - n_2)} - A(n_2, x) - A(n_2 - n_1, x) + \ldots + \\
&\quad + \frac{x - n_l}{C \varphi(x - n_l)} - A(n_l, x) - A(n_l - n_1, x) - \ldots - A(n_l - n_{l-1}, x) = \\
&= \frac{1}{C} \sum_{j=1}^l \frac{x - n_j}{\varphi(x - n_j)} - \sum_{u=1}^{n} A(u, x) A(u, n_l),
\end{aligned}$$

[Translator's note: in the last line the upper limit of the second sum is printed $n$ instead of $n_l$, the $j = 0$ term $\frac{x}{C\varphi(x)}$ is omitted from the first sum, and the terms $A(n_j, x)$ from the first row are absorbed into $\sum A(u, x) A(u, n_l)$ as if $n_0 = 0$; omitting the first row of the table makes the final display exact.] since each $A(u, x)$ occurs as many times as the number of ways the number $u$ can be represented in the form of a difference $n_j - n_i$, where $n_i < n_j \le n_l$, i.e., $A(u, n_l)$ times.

On the basis of Schwarz's theorem we have

$$\begin{aligned}
M(x) &\ge \frac{1}{C} \sum_{j=1}^l \frac{x - n_j}{\varphi(x - n_j)} - \sqrt{\sum_{u=1}^{n_l} A^2(u, x) \sum_{u=1}^{n_l} A^2(u, n_l)} = \\
&= \frac{1}{C} \sum_{j=1}^l \frac{x - n_j}{\varphi(x - n_j)} - \sqrt{T(x, n_l)\, T(n_l, n_l)}.
\end{aligned}$$

Let us choose $l = \alpha \varphi(x)$ ($\alpha$ is a real number greater than $0$).

We have $n_l < C \alpha \varphi(x) \varphi[\alpha \varphi(x)]$. Since $\varphi(x) = o(\sqrt{x})$, we have $\frac{x - n_j}{\varphi(x - n_j)} > (1 - \eta) \frac{x}{\varphi(x)}$ (where $\eta$ is arbitrarily small and $x$ is sufficiently large).

Substituting these expressions into the preceding inequality, we obtain, on the basis of the condition of the lemma,

$$\begin{aligned}
M(x) &\ge \frac{(1 - \eta) \alpha x}{C} - \sqrt{\frac{k n_l x^2}{\varphi^4(x)} \frac{k n_l n_l^2}{\varphi^4(n_l)}} = \frac{(1 - \eta) \alpha x}{C} - k \frac{x n_l^2}{\varphi^2(x) \varphi^2(n_l)} = \\
&= \frac{(1 - \eta) \alpha x}{C} - k x \frac{\{C \alpha \varphi(x) \varphi[\alpha \varphi(x)]\}^2}{\varphi^2(x)\, \varphi^2\{C \alpha \varphi(x) \varphi[\alpha \varphi(x)]\}} \ge \\
&\ge \frac{(1 - \eta) \alpha x}{C} - \alpha^2 C^2 k x \frac{\{\varphi[\alpha \varphi(x)]\}^2}{\{\varphi[\alpha \varphi(x)]\}^2} = \frac{(1 - \eta) \alpha x}{C} - \alpha^2 C^2 k x
\end{aligned}$$

(for at sufficiently large $x$, $\varphi\{\alpha \varphi(x) \varphi[\alpha \varphi(x)]\} > \varphi[\alpha \varphi(x)]$). [Translator's note: the factor $C$ is omitted inside the left-hand $\varphi$ in this parenthetical remark; furthermore, substituting the upper bound on $n_l$ into $\varphi^2(n_l)$ in the denominator goes in the wrong direction since $\varphi$ is increasing, whereas the lower bound $n_l \ge l$ immediately gives $\varphi(n_l) \ge \varphi(l)$ and hence $n_l / \varphi(n_l) < C l \le C \alpha \varphi(x)$, yielding the same final bound $\alpha^2 C^2 k x$ rigorously.]

[p. 12]

Choosing $\alpha = \frac{1 - \eta}{2 k C^3}$, we obtain $M(x) > \frac{(1 - \eta)^2}{4 k C^4} x$, i.e., for sufficiently large $x$ the table contains more than $\frac{(1 - \eta)^2}{4 k C^4} x$ terms not exceeding $x$.

Arranging the terms of the table in increasing order, we obtain a sequence whose density is not less than $\frac{(1 - \eta)^2}{4 k C^4}$.

Lemma Two is thus a consequence of the First Lemma.

**Lemma Three.** *For the sequence of prime numbers $p_1, p_2, \ldots, p_k, \ldots$, the relations hold: $\varphi(x) = \ln x$, $C = 1 + \varepsilon$, and $A(u, x) < \frac{100 x}{\ln^2 x} S(u)$, $S(u) = \prod \left(\frac{p_i - 1}{p_i - 2}\right)$, where the product is extended over all distinct odd prime divisors $p_i$ of the number $u$ ($\varepsilon$ is arbitrarily small).*

The proof of this lemma is completely analogous to the proof of the formula $Z(x) < \frac{100 x}{\ln^2 x}$ given by Viggo Brun, where $Z(x)$ is the number of twin primes not exceeding $x$.

**Lemma Four.** *Set $S(u) = \prod \left(\frac{p_i - 1}{p_i - 2}\right)$, as in Lemma 3.*

*We have $\sum_{u=1}^r S^2(u) < k r$, where $k$ is a constant.*

*Proof.* Consider the product $P(u) = \prod \left(1 + \frac{1}{p_i}\right)$, extended over all distinct odd prime factors $p_i$ of the number $u$.

We have

$$\begin{aligned}
\frac{S(u)}{P(u)} = \prod \frac{p - 1}{p - 2} \frac{p}{p + 1} = \prod \frac{p^2 - p}{p^2 - p - 2} &= \prod \left(1 + \frac{2}{p^2 - p - 2}\right) < \\
&< \prod_{p=3}^{\infty} \left(1 + \frac{2}{p^2 - p - 2}\right) = k_1,
\end{aligned}$$

where $k_1$ is a constant. Consequently,

$$\sum_{u=1}^r S^2(u) < k_1^2 \sum_{u=1}^r P^2(u).$$

We have $P(u) = \sum \frac{1}{p_{i_1} p_{i_2} \ldots p_{i_j}}$, where $p_{i_\nu}$ are prime divisors of the number $u$.

Further, $P^2(u) = \sum \frac{2^\mu}{p_{i_1} \ldots p_{i_\mu} p_{i_{\mu+1}}^2 \ldots p_{i_\nu}^2}$, since the number of ways in which one can decompose the product $p_{i_1} \ldots p_{i_\mu} p_{i_{\mu+1}}^2 \ldots p_{i_\nu}^2$ into products of the form $p_{i_1} p_{i_2} \ldots p_{i_j}$ is $2^\mu$. Consequently,

$$\begin{aligned}
\sum_{u=1}^r P^2(u) &= \sum \frac{2^\mu \left[\frac{r}{p_{i_1} \ldots p_{i_\mu} p_{i_{\mu+1}} \ldots p_{i_\nu}}\right]}{p_{i_1} \ldots p_{i_\mu} p_{i_{\mu+1}}^2 \ldots p_{i_\nu}^2} < \sum \frac{2^\mu r}{p_{i_1}^2 \ldots p_{i_\mu}^2 p_{i_{\mu+1}}^3 \ldots p_{i_\nu}^3} < \\
&< \sum \frac{2^\mu r}{p_{i_1}^{\frac{3}{2}} \ldots p_{i_\mu}^{\frac{3}{2}} p_{i_{\mu+1}}^3 \ldots p_{i_\nu}^3} < r \prod_{u=1}^{\infty} \left(1 + \frac{1}{p_u^{\frac{3}{2}}}\right) = k_2 r.
\end{aligned}$$

(The last product is extended over all prime numbers and evidently converges.) [Translator's note: in the last inequality the factor $2^\mu$ was dropped; keeping it directly in the preceding line gives $\le r \prod_{p \ge 3} \left(1 + \frac{2}{p^2} + \frac{1}{p^3}\right) < \infty$.]

[p. 13]

We finally obtain

$$\sum_{u=1}^r S_2(u) < (k_1 k_2)^2 r = k r \quad (k = k_1^2 k_2^2).$$

[Translator's note: printed $S_2(u)$ for $S^2(u)$ and $(k_1 k_2)^2$ for $k_1^2 k_2$.]

From the preceding lemmas follow the following propositions:

**Theorem 1.** *Every integer $x$ can be decomposed into a sum of a bounded number $L$ of prime numbers, where $L$ does not depend on $x$.*

The validity of this theorem follows from the third and fourth lemmas.

**Theorem 2.** *Whatever a subsequence $p_{i_1}, p_{i_2}, \ldots, p_{i_k}, \ldots$ of prime numbers of positive relative density (i.e., such that the ratio $\frac{p_k}{p_{i_k}}$ is greater than $\alpha > 0$), every number $x$ can be decomposed into a bounded number $L$ of terms of this subsequence and a summand not exceeding a fixed quantity $A$ ($L$ and $A$ do not depend on $x$).*

The validity of this theorem follows from the same lemmas as the preceding one.

**Corollary.** *In particular, one can decompose $x$ into a sum of a bounded number $L$ of prime numbers contained in an arithmetic progression $at + b$ ($a$ and $b$ coprime), and a summand not exceeding $A$ ($L$ and $A$ do not depend on $x$).*

**Theorem.** *Every number $x > 0$ can be decomposed into $26$ factors of the form $n^n$ ($n$ an integer) with relative accuracy up to a bounded factor $x_0$ ($1 \le x_0 < A$, where $A$ does not depend on the decomposed number).*

*Proof.* Let us estimate the number of solutions of the equation $[n \ln n] - [m \ln m] = u$, where $u$ is some integer satisfying the inequality $\ln^3 x \le u \le \ln^4 x$, while $n$ and $m$ satisfy the inequalities $m \ln m < n \ln n \le x$. The number of solutions of the equation under consideration does not exceed the number of solutions of the inequality $u - 1 < k \ln n + m \ln\!\left(1 + \frac{k}{m}\right) < u + 1$ [Translator's note: here $k = n - m$.].

The number of those solutions of this inequality for which $n < x^{1-\varepsilon}$ is at most $x^{1-\varepsilon}$, in view of the fact that to each value of $n$ corresponds at most one solution of the equation $[n \ln n] - [m \ln m] = u$.

Let us consider, therefore, how many solutions there are for which $n > x^{1-\varepsilon}$. In view of $k < u$ and $u < \ln^4 x$, $k = o(m)$ [since $k = o(x^{1-\varepsilon})$].

Therefore we can consider the number of solutions of the inequality $u - 1 < k \ln n + k < u + 1$, i.e., for a given $k$: $\frac{u - 1}{k} < \ln n + 1 < \frac{u + 1}{k}$.

The number of distinct values of $n$ is at most

$$e^{\frac{u+1}{k} - 1} - e^{\frac{u-1}{k} - 1} = e^{\frac{u-1}{k} - 1} \left(e^{\frac{2}{k}} - 1\right) < \frac{2 + \Theta}{k} e^{\frac{u-1}{k} - 1}.$$

[Translator's note: the opening square bracket is omitted in the print.] $\Theta$ is arbitrarily small for large $x$ in view of $x^{1-\varepsilon} < n$, and consequently

$$k > \frac{u - 1}{\ln n} > \frac{\ln^3 x}{\ln x} = \ln^2 x.\big]$$

The number of all possible solutions (for various values of $k$) is at most

$$\sum_{\frac{u}{\ln x} < k < \frac{(1+\varepsilon)u}{\ln x}} \frac{2}{k} e^{\frac{u-1}{k} - 1} = \sum_{v=1}^{\varepsilon \ln x} \sum_{t = \frac{u}{\ln x} + v \frac{u}{\ln^2 x}}^{\frac{u}{\ln x} + (v+1)\frac{u}{\ln^2 x}} \frac{2 + \Theta}{t} e^{\frac{u-1}{t} - 1}.$$

[Translator's note: as printed; the left-hand side omits $+\Theta$, and the outer sum starts at $v = 1$ here whereas on p. 14 it starts at $v = 0$.]

[p. 14]

We have

$$e^{\frac{u-1}{k + \frac{u}{\ln^2 x}}} = e^{\frac{u-1}{k}} e^{-\left(\frac{u-1}{k} - \frac{u-1}{k + \frac{u}{\ln^2 x}}\right)} < e^{\frac{u-1}{k}} e^{-(u-1)\frac{\frac{u}{\ln^2 x}}{(1+\varepsilon)^2 \frac{u^2}{\ln^2 x}}} < e^{\frac{u-1}{k}} e^{-\frac{1}{(1+\varepsilon)^2}}.$$

We have $\frac{u - 1}{k} - 1 < \ln n$, $n \ln n < x$; hence

$$e^{\frac{u-1}{k} - 1} < \frac{x}{\ln x - \ln\ln x} < \frac{x}{\ln x}(1 + \varepsilon).$$

Hence

$$\begin{aligned}
\sum_{v=0}^{\alpha \ln x} \sum_{t = \frac{u}{\ln x} + v \frac{u}{\ln^2 x}}^{\frac{u}{\ln x} + (v+1)\frac{u}{\ln^2 x}} \frac{2 + \Theta}{t} e^{\frac{u-1}{t} - 1}
&< \max \frac{2 + \Theta}{k} \max e^{\frac{u-1}{k} - 1} \sum_{v=1}^{\infty} e^{-\frac{v}{(1+\varepsilon)^2}} \frac{u}{\ln^2 x} \le \\
&\le \frac{(2 + \Theta)(1 + \varepsilon)}{\frac{u}{\ln x}} \frac{x}{\ln x} \frac{u}{\ln^2 x} \frac{1}{1 - \frac{1}{e^{\frac{1}{(1+\varepsilon)^2}}}} = \frac{(2 + \Theta) e^{\frac{1}{(1+\varepsilon)^2}}(1 + \varepsilon)}{e^{\frac{1}{(1+\varepsilon)^2}} - 1} \frac{x}{\ln^2 x} < 3.2 \frac{x}{\ln^2 x}
\end{aligned}$$

[Translator's note: the upper limit of the first sum is printed $\alpha \ln x$ for $\varepsilon \ln x$, and the geometric series index starts at $v = 1$ instead of $v = 0$ though its value $\frac{1}{1 - e^{-1/(1+\varepsilon)^2}}$ is that of $\sum_{v=0}^{\infty}$.] (for sufficiently small $\varepsilon$ and $\Theta$).

Consider the sequence

$$p_1 = 1 \ln 1 = 0, \quad p_2 = 2 \ln 2, \quad \ldots, \quad p_k = k \ln k, \quad \ldots$$

and select from it a sequence of terms $q_1 = k_1 \ln k_1$ of order $\ln^3 x$, i.e., $k_1 = \left[\frac{\ln^3 x}{3 \ln\ln x}\right]$, and analogously $q_2 = k_2 \ln k_2 \sim 2 \ln^3 x$, $q_3 = k_3 \ln k_3 \sim 3 \ln^3 x$, $\ldots$ and so on, up to $q_{\alpha \ln x} = k_{\alpha \ln x} \ln k_{\alpha \ln x} \sim \alpha \ln^4 x$.

Form the table

$$\begin{array}{cccc}
p_1, & p_2, & \ldots, & p_t \\
p_1 + q_1, & p_2 + q_1, & \ldots, & p_t + q_1 \\
p_1 + q_2, & p_2 + q_2, & \ldots, & p_t + q_2 \\
\ldots & \ldots & \ldots & \ldots \\
p_1 + q_{\alpha \ln x}, & p_2 + q_{\alpha \ln x}, & \ldots, & p_t + q_{\alpha \ln x},
\end{array}$$

where $p_t \le x < p_{t+1}$. The number of distinct terms of this table is at least

$$\begin{aligned}
\frac{x}{\ln x} &+ \left[\frac{x}{\ln x} - A(q_1, x)\right] + \left[\frac{x}{\ln x} - A(q_2, x) - A(q_2 - q_1, x)\right] + \ldots \\
&\ldots + \left[\frac{x}{\ln x} - A(q_j, x) - \ldots - A(q_j - q_{j-1}, x)\right] + \ldots
\end{aligned}$$

In the present case all differences $q_i - q_j$ lie between $\ln^3 x$ and $\ln^4 x$. Therefore all $A(q_i - q_j, x) < 3.2 \frac{x}{\ln^2 x}$, and the number of distinct terms of the table is at least

$$\alpha \frac{x}{\ln x} \ln x - 3.2 x \frac{x}{\ln x} \sum_{n=1}^{\alpha \ln x} n = \alpha x - 3.2 \frac{\alpha^2 \ln^2 x}{2 \ln^2 x} x = x(\alpha - 1.6 \alpha^2).$$

[Translator's note: the second term on the left-hand side is printed $3.2 x \frac{x}{\ln x}$ instead of $3.2 \frac{x}{\ln^2 x}$, though the next expression correctly evaluates $3.2 \frac{x}{\ln^2 x} \cdot \frac{\alpha^2 \ln^2 x}{2}$.]

[p. 15]

Setting $\alpha = \frac{1}{3.2}$, we have $x(\alpha - 1.6 \alpha^2) = \frac{x}{6.4}$. Thus, if we arrange the table into a sequence in increasing order, then the number of terms of this sequence up to $x$ (for sufficiently large $x$) is at least $\frac{x}{6.4}$. The density of this sequence is at least $\frac{1}{6.4}$. Hence follows the possibility of decomposing every number, up to a bounded quantity, into a sum of $13$ terms of the sequence of sums $p_i + p_j$, and consequently $26$ terms of the sequence $p_1 = 0, p_2 = 2 \ln 2, \ldots, p_n = n \ln n, \ldots$.

To prove the theorem it suffices to represent $\ln x$ in the form of a sum

$$n_1 \ln n_1 + n_2 \ln n_2 + \ldots + n_{26} \ln n_{26} + \ln x_0,$$

where

$$0 \le \ln x_0 < \ln A \quad (A \text{ is an absolute constant}).$$

Hence $x = x_0 n_1^{n_1} n_2^{n_2} \ldots n_{26}^{n_{26}}$.

In the exact same way one can represent every number $x > 0$ in the form

$$x = x_0 n_1! n_2! \ldots n_{26}!.$$

**Second Main Lemma.** *Let a sequence of natural numbers $n_1, n_2, \ldots, n_k, \ldots$ be given.*

*Denote by $f_x(t)$ the sum*

$$e^{2\pi i n_1 t} + e^{2\pi i n_2 t} + \ldots + e^{2\pi i n_k t},$$

*where $n_k \le x < n_{k+1}$.*

*If for every $x > 0$*

$$\frac{1}{2\pi} \int_0^{2\pi} |f_x(t)|^{2u}\, dt < C \frac{\left[N\!\left(\frac{x}{u}\right)\right]^{2u}}{x}, \tag{1}$$

[Translator's note: with $f_x(t) = \sum_{j=1}^k e^{2\pi i n_j t}$ (which has period $1$), Parseval's identity requires $\int_0^1 |f_x(t)|^{2u}\, dt$ rather than $\frac{1}{2\pi} \int_0^{2\pi} |f_x(t)|^{2u}\, dt$, or else $e^{i n_j t}$ in place of $e^{2\pi i n_j t}$.] *where $C$ is a constant not depending on $x$, and $N(z)$ is the number of terms of the sequence $n_1, n_2, \ldots$ not exceeding $z$, then every number $x > 0$ decomposes into a sum of a bounded (independent of $x$) number of terms of the sequence $n_1, n_2, \ldots$ up to a summand bounded ($< A$) in magnitude ($A$ does not depend on $x$).*

*Proof.*

$$\begin{aligned}
f_x(t) &= \sum_{j=1}^k \cos 2\pi n_j t + i \sum_{j=1}^k \sin 2\pi n_j t, \\
[f_x(t)]^u &= A_0 + A_1 e^{2\pi i t} + A_2 e^{2\pi i \cdot 2 t} + \ldots + A_{u n_k} e^{2\pi i u n_k t},
\end{aligned}$$

where $A_j$ is the number of decompositions of $j$ into $u$ summands, terms of the sequence $n_1, n_2, \ldots, n_k, \ldots$ not exceeding $x$.

We have

$$\begin{aligned}
|f_x(t)|^{2u} &= \left(\sum_{j=1}^{u n_k} A_j \cos 2\pi j t\right)^2 + \left(\sum_{j=1}^{u n_k} A_j \sin 2\pi j t\right)^2 = \\
&= \sum_{j=1}^{u n_k} A_j^2 + \sum_{j=1}^{u n_k} \sum_{k=1}^{u n_k} 2 A_j A_k \cos 2\pi t (j - k), \\
\frac{1}{2\pi} \int_0^{2\pi} |f_x(t)|^{2u}\, dt &= \sum_{j=1}^{u n_k} A_j^2.
\end{aligned}$$

[Translator's note: in the double sum the condition $j < k$ (or $j \neq k$ without the factor $2$) is omitted; and as noted above, Parseval's identity holds for $\int_0^1 |f_x(t)|^{2u}\, dt$.]

[p. 16]

But

$$\sum_{j=1}^x A_j^2 \le \sum_{j=1}^{u n_k} A_j^2 < C \frac{\left[N\!\left(\frac{x}{u}\right)\right]^{2u}}{x}$$

(by the condition of the lemma). Further,

$$\sum_{j=1}^x A_j \ge \sum_{j=1}^x A_j^1 = \left[N\!\left(\frac{x}{u}\right)\right]^u,$$

where $A_j^1$ are the numbers of decompositions of the number $j$ into a sum of $u$ terms of the sequence $n_1, n_2, \ldots$ not exceeding $\frac{x}{u}$.

Denote by $\mu(x)$ the number of $A_j$ not equal to zero, where $j \le x$. Then

$$\sum_{j=1}^x A_j < \sqrt{\mu(x)} \sqrt{\sum_{j=1}^x A_j^2},$$

[Translator's note: printed $<$ for $\le$.] i.e.,

$$\left(\sum_{j=1}^x A_j\right)^2 < \mu(x) \sum_{j=1}^x A_j^2,$$

whence

$$\mu(x) > \frac{\left(\sum_{j=1}^x A_j\right)^2}{\sum_{j=1}^x A_j^2} > \frac{\left[N\!\left(\frac{x}{u}\right)\right]^{2u}}{C \frac{\left[N\!\left(\frac{x}{u}\right)\right]^{2u}}{x}} = \frac{x}{C},$$

i.e., $\mu(x) > \frac{x}{C}$ for every $x$.

We have obtained that the number of terms of the sequence formed from $u$-fold sums of terms of the sequence $n_1, n_2, \ldots$ not exceeding $x$ exceeds $\frac{x}{C}$ (for every $x$). Consequently, this last sequence has positive density $\ge \frac{1}{C}$.

The validity of the Second Main Lemma thus follows from the First Main Lemma.

**Corollary.** Condition (1) in the statement of the Second Main Lemma can be replaced by the condition

$$\frac{1}{x} \sum_{a=0}^{x-1} \left|f_x\!\left(\frac{a}{x}\right)\right|^{2u} < C \frac{N^{2u}\!\left(\frac{x}{u}\right)}{x}.$$

Indeed,

$$\frac{1}{x} \sum_{a=0}^{x-1} \left|f_x\!\left(\frac{a}{x}\right)\right|^{2u} = \sum_{j=1}^{u n_k} A_j^2 + 2 \sum_{j=1}^{u n_k} \sum_{k=1}^{u n_k} A_k A_j \left(\sum_{a=0}^{x-1} \cos 2\pi \frac{a}{x}(j - k)\right).$$

[Translator's note: the factor $\frac{1}{x}$ is missing before the inner sum over $a$, and the double sum over $j, k$ should range over $j < k$.]

But

$$\frac{1}{x} \sum_{a=0}^{x-1} \cos 2\pi \frac{a}{x}(j - k) = \begin{cases} 1 \\ 0 \end{cases},$$

according as $j - k$ is divisible by $x$ or is not divisible by $x$.

[p. 17]

We therefore have

$$\frac{1}{x} \sum_{a=0}^{x-1} \left|f_x\!\left(\frac{a}{x}\right)\right|^{2u} > \sum_{j=1}^{u n_k} A_j^2 = \frac{1}{2\pi} \int_0^{2\pi} |f_x(t)|^{2u}\, dt.$$

[Translator's note: the inequality is in general $\ge$, and the integral on the right should be $\int_0^1 |f_x(t)|^{2u}\, dt$.]

**van der Corput's Lemma.** *Let $g(v)$ be a function of a real variable $v$.*

*If $\Theta \le g(v + 1) - g(v) \le \pi$ and $g(v + 1) - 2g(v) + g(v - 1) > 0$, then*

$$\left|\sum_{v=1}^n e^{g(v)i}\right| < \frac{1}{\Theta} + C \quad (C \text{ is an absolute constant}).$$

*Proof.*

$$e^{g(v)i} = \frac{e^{g(v+1)i} - e^{g(v)i}}{[g(v+1) - g(v)]i} \cdot \frac{[g(v+1) - g(v)]i}{e^{[g(v+1) - g(v)]i} - 1}.$$

The function $\frac{z}{e^z - 1}$ is holomorphic inside the disk of radius $2\pi$. The last factor expands inside the disk of radius $2\pi$ into a convergent power series in powers of $[g(v + 1) - g(v)]i$ [Translator's note: the scan prints `$(v + 1) - g(v)]i$`, missing `[g` at the start of the line.], i.e.,

$$\begin{aligned}
e^{g(v)i} &= \frac{e^{g(v+1)i} - e^{g(v)i}}{[g(v+1) - g(v)]i} \sum_{k=1}^{\infty} a_k \{i[g(v+1) - g(v)]\}^k = \\
&= \frac{e^{g(v+1)i} - e^{g(v)i}}{i[g(v+1) - g(v)]} + \sum_{k=1}^{\infty} a_k \left(e^{g(v+1)i} - e^{g(v)i}\right)[g(v+1) - g(v)]^{k-1} i^{k-1}.
\end{aligned}$$

[Translator's note: in the first line the sum should start at $k = 0$ with $a_0 = 1$, which is separated out in the second line.]

According to the second mean value theorem, in view of the inequalities

$$\frac{1}{g(v+2) - g(v+1)} - \frac{1}{g(v+1) - g(v)} = \frac{2g(v+1) - g(v) - g(v+2)}{[g(v+2) - g(v+1)][g(v+1) - g(v)]} < 0,$$

$$[g(v+2) - g(v+1)]^k - [g(v+1) - g(v)]^k > 0,$$

we have

$$\left|\sum_{v=1}^n \frac{e^{i g(v+1)} - e^{i g(v)}}{i[g(v+1) - g(v)]}\right| < \max \frac{1}{g(v+1) - g(v)} = \frac{1}{\Theta},$$

$$\left|\sum_{v=1}^n \left(e^{i g(v+1)} - e^{i g(v)}\right)[g(v+1) - g(v)]^{k-1} i^{k-1}\right| < \max |g(v+1) - g(v)|^{k-1} < \pi^{k-1}.$$

[Translator's note: by Abel summation, the partial sums of $e^{i g(v+1)} - e^{i g(v)}$ are bounded in modulus by $2$, introducing an extra factor of $2$ on the right-hand sides.]

Hence

$$\sum_{v=1}^n e^{g(v)i} < \frac{1}{\Theta} + \sum_{k=1}^{\infty} |a_k| \pi^{k-1} = \frac{1}{\Theta} + C,$$

[Translator's note: absolute value bars are omitted around $\sum_{v=1}^n e^{g(v)i}$.] since the series $\sum_{k=1}^{\infty} |a_k| z^k$ converges inside the disk of radius $2\pi$.

**Weyl's Lemma.** *Set $p(n) = \gamma n^p + \alpha_1 n^{p-1} + \ldots$ to be a polynomial of $p$-th degree in $n$ with leading coefficient $\gamma$. Then*

$$\begin{aligned}
|\Sigma(n, p, \gamma)|^{2^{p-1}} &= \left|e^{p(1) 2\pi i} + e^{p(2) 2\pi i} + \ldots + e^{p(n) 2\pi i}\right|^{2^{p-1}} < \\
&< 4^{2^{p-1}} \left(n^{2^{p-1}} + n^{2^{p-1} - p} \sum_{1 \le h_i \le n} \frac{1}{\{p!\, h_1 \ldots h_{p-1} \gamma\}}\right),
\end{aligned}$$

[p. 18]

*where the symbol $\frac{1}{\{\alpha\}}$ denotes the smaller of the quantities: $n$, or the reciprocal of the difference between $\alpha$ and the nearest integer.*

*Proof.* For $p = 1$ we have

$$\left|\sum_{i=1}^n e^{p(i) 2\pi i}\right| = \left|\frac{e^{\gamma (n+1) 2\pi i} - 1}{e^{\gamma 2\pi i} - 1}\right| < \left|\frac{1}{\sin \gamma \pi}\right| < \frac{1}{\{\gamma\}},$$

i.e., for $p = 1$ the lemma is true.

Suppose it has been verified for a polynomial of $(p - 1)$-st degree.

Applying Schwarz's theorem, we obtain

$$\begin{aligned}
|\Sigma^2(n, p, \gamma)|^{2^{p-2}} &= \left|\sum_{j, k = 1, \ldots, n} e^{2\pi i [p(j) - p(k)]}\right|^{2^{p-2}} = \\
&= \left|\sum_{h = -(n-1)}^{n-1} \sum_{k=1}^{n-h} e^{2\pi i [p \gamma k^{p-1} h + \ldots]}\right|^{2^{p-2}} < \\
&< \left(\sum_{h = -n + 1}^{n-1} \left|\sum_{k=1}^{n-h} e^{2\pi i (p \gamma h k^{p-1} + \ldots)}\right|\right)^{2^{p-2}} < \\
&< (\sqrt{2n})^{2^{p-2}} \left(\sqrt{\sum_{h = -n + 1}^{n-1} \left|\sum_{k=1}^{n-h} e^{2\pi i (p \gamma h k^{p-1} + \ldots)}\right|^2}\right)^{2^{p-2}} < \\
&< (2n)^{2^{p-3}} (2n)^{2^{p-2}} \left(\sum_{h = -n + 1}^{n-1} \left|\sum_{k=1}^{n-h} e^{2\pi i (p \gamma h k^{p-1} + \ldots)}\right|^4\right)^{2^{p-3}} < \ldots
\end{aligned}$$

[Translator's note: in the last line the factor $(2n)^{2^{p-2}}$ is a misprint for $(2n)^{2^{p-4}}$; the next line gives the correct sum of exponents $2^{p-3} + 2^{p-4} + \ldots + 1$. Also for $h < 0$ the inner sum runs from $k = 1 - h$ to $n$.]

Continuing to apply Schwarz's theorem, we obtain

$$|\Sigma(n, p, \gamma)|^{2^{p-1}} < (2n)^{2^{p-3} + 2^{p-4} + \ldots + 1} \sum_{h = -n + 1}^{n-1} \left|\sum_{k=1}^{n-h} e^{2\pi i (p \gamma h k^{p-1} + \ldots)}\right|^{2^{p-2}}.$$

Assuming the lemma proved for a polynomial of $(p - 1)$-st degree, we obtain

$$\begin{aligned}
|\Sigma(n, p, \gamma)|^{2^{p-1}} &< \\
&< (2n)^{2^{p-2} - 1} \left\{2n \cdot 4^{2^{p-2}} n^{2^{p-2} - 1} + n^{2^{p-2} - p + 1} \sum_{-n \le h_i < n} \frac{1}{\{p \gamma h_{p-1} h_1 \ldots h_{p-2} (p - 1)!\}}\right\} < \\
&< 2^{2^{p-2} - 1 + 1} 4^{2^{p-2}} 2^p \left\{n^{2^{p-1} - 1} + n^{2^{p-1} - p} \sum_{-n \le h_i < n} \frac{1}{\{p!\, \gamma h_1 \ldots h_{p-1}\}}\right\} < \\
&< 4^{2^{p-1}} \left\{n^{2^{p-1} - 1} + n^{2^{p-1} - p} \sum_{1 \le h_i \le n} \frac{1}{\{p!\, \gamma h_1 \ldots h_{p-1}\}}\right\}.
\end{aligned}$$

[Translator's note: the statement on p. 17 printed $n^{2^{p-1}}$ for the first term inside the parentheses, whereas the proof here derives the sharper $n^{2^{p-1}-1}$.]

## Application to the proof of the generalized Waring's theorem.

**Theorem.** *Let a sequence of natural numbers $n_1, n_2, n_3, \ldots$ have density greater than $\alpha > 0$.*

*Every number $x > 0$ can be decomposed, up to a bounded summand, into a sum of a bounded number of $p$-th powers of terms of this sequence.*

The proof of this theorem is achieved by combining the method of I. M. Vinogradov with an application of the Second Main Lemma of the present paper.

[p. 19]

*Estimation of the sum $\sum_{n=1}^{x^{\frac{1}{p}}} e^{2\pi i \frac{a}{x} n^p}$.*

**1st case:** $a < \frac{x^{\frac{1}{p}}}{3p}$. Set $g(n) = \frac{2\pi a}{x} n^p$,

$$g(n + 1) - g(n) = \frac{2\pi a}{x} [(n + 1)^p - n^p] < \frac{2\pi a p}{x} (n + 1)^{p-1} < \pi$$

(if $\frac{2}{3}\left(1 + \frac{1}{n}\right)^{p-1} < 1$). Let us split $\sum_{n=1}^{x^{\frac{1}{p}}} e^{2\pi i \frac{a}{x} n^p}$ into two parts:

$$\Sigma' = \sum_{1}^{x^{\frac{1}{p}} / a^{\frac{1}{p}}} \quad \text{and} \quad \Sigma'' = \sum_{x^{\frac{1}{p}} / a^{\frac{1}{p}}}^{x^{\frac{1}{p}}}.$$

We have $\Sigma' < \frac{x^{\frac{1}{p}}}{a^{\frac{1}{p}}}$ [Translator's note: $|\Sigma'|$, and similarly $|\Sigma''|$ below.], while in the second sum

$$g(n + 1) - g(n) > \frac{2\pi a p}{x} \frac{x^{\frac{p-1}{p}}}{a^{\frac{p-1}{p}}} = 2\pi p \frac{a^{\frac{1}{p}}}{x^{\frac{1}{p}}}.$$

By virtue of van der Corput's lemma

$$\Sigma'' < \frac{x^{\frac{1}{p}}}{2 p \pi a^{\frac{1}{p}}} + C,$$

and the entire sum

$$\sum_{1}^{x^{\frac{1}{p}}} < \frac{2 x^{\frac{1}{p}}}{a^{\frac{1}{p}}}.$$

**2nd case:** $a \ge \frac{x^{\frac{1}{p}}}{3p}$. One can always choose a fraction $\frac{q}{y}$ ($q$ and $y$ coprime) such that $\frac{a}{x} - \frac{q}{y} = \frac{a'}{xy}$, where $|a'| < \frac{x^{\frac{1}{p}}}{2 p!}$, and moreover

$$y < 2 p!\, x^{\frac{p-1}{p}}.$$

**1st estimate** (for $y \le x^{\frac{1}{2p}}$).

Let us split the sum $\Sigma = \sum_{u=1}^{x^{\frac{1}{p}}} e^{2\pi i \frac{a}{x} n^p}$ [Translator's note: index printed $u = 1$ with summand $n^p$.] into a series of sums:

$$\Sigma = \sum_{\rho = 0}^{y - 1} \Sigma_\rho = \sum_{\rho = 0}^{y - 1} \sum_{u' = 0}^{\frac{x^{\frac{1}{p}} - \rho}{y}} e^{2\pi i \frac{a}{x} (\rho + u' y)^p}.$$

[p. 20]

Consider one of these sums $\Sigma_\rho$:

$$\begin{aligned}
\Sigma_\rho = \sum_{u' = 0}^{\frac{x^{\frac{1}{p}} - \rho}{y}} e^{2\pi i \frac{a}{x}(\rho + u' y)^p}
&= \sum_{u' = 0}^{\frac{x^{\frac{1}{p}} - \rho}{y}} e^{2\pi i \left(\frac{q}{y} + \frac{a'}{xy}\right)(\rho + u' y)^p} = \\
&= e^{2\pi i \left(\frac{q}{y} + \frac{a'}{xy}\right)\rho^p} \sum_{u' = 0}^{\frac{x^{\frac{1}{p}} - \rho}{y}} e^{2\pi i \frac{a'}{x}(y^{p-1} {u'}^{p-1} + \ldots)} = \\
&= e^{2\pi i \left(\frac{q}{y} + \frac{a'}{xy}\right)\rho^p} \sum_{u' = 0}^{\frac{x^{\frac{1}{p}} - \rho}{y}} e^{g(u')i},
\end{aligned}$$

[Translator's note: in the second line the exponent should read $y^{p-1} {u'}^p + \ldots$, matching the definition of $g(u')$ below.] where

$$g(u') = \frac{(\rho + u' y)^p - \rho^p}{y} \frac{2\pi a'}{x}.$$

We have

$$g(u' + 1) - g(u') < \frac{2\pi a'}{x} y^{p-1} (u' + 2)^{p-1} p < \frac{2\pi p a' y^{p-1} x^{\frac{p-1}{p}}}{x y^{p-1}} < \pi.$$

Let us split $\sum_{u'=0}^{\frac{x^{\frac{1}{p}} - \rho}{y}} e^{g(u')i}$ into two sums:

$$\Sigma_1 = \sum_{u' = 0}^{\frac{x^{\frac{1}{p}} - \rho}{y {a'}^{\frac{1}{p}}}} \quad \text{and} \quad \Sigma_2 = \sum_{\frac{x^{\frac{1}{p}} - \rho}{y {a'}^{\frac{1}{p}}}}^{\frac{x^{\frac{1}{p}} - \rho}{y}}.$$

The first sum is less than $\frac{x^{\frac{1}{p}}}{y {a'}^{\frac{1}{p}}}$; in the second sum

$$g(u + 1) - g(u) > \frac{a'}{x} 2 p \pi y^{p-1} u^{p-1} > 2 p \pi \frac{{a'}^{\frac{1}{p}}}{x^{\frac{1}{p}}}.$$

By van der Corput's lemma $\Sigma_2 < \frac{x^{\frac{1}{p}}}{p {a'}^{\frac{1}{p}}} + C$, i.e., the entire sum $\Sigma = \Sigma_1 + \Sigma_2$ [Translator's note: here $\Sigma = \Sigma_1 + \Sigma_2$ refers to $|\Sigma_\rho|$.] is less than $2 \frac{x^{\frac{1}{p}}}{{a'}^{\frac{1}{p}}}$. Hence follows the estimate

$$\left|\sum_{u=1}^{x^{\frac{1}{p}}} e^{2\pi i \frac{a}{p} u^p}\right| < \sum_{\rho = 0}^{y - 1} |\Sigma_\rho| < \frac{2 y x^{\frac{1}{p}}}{a^{\frac{1}{p}}}.$$

[Translator's note: two misprints in this display: $\frac{a}{p}$ for $\frac{a}{x}$ on the left, and $a^{\frac{1}{p}}$ for ${a'}^{\frac{1}{p}}$ on the right.]

[p. 21]

**2nd estimate** (for any $y$).

On the basis of Weyl's lemma

$$\left|\sum_{n=1}^{x^{\frac{1}{p}}} e^{2\pi i \frac{a}{x} n^p}\right|^{2^{p-1}} < 4^{2^{p-1}} \left[x^{\frac{2^{p-1}}{p}} + x^{\frac{2^{p-1}}{p} - 1} \sum \frac{1}{\left\{p!\, h_1 \ldots h_{p-1} \frac{a}{x}\right\}}\right].$$

Set

$$\left|\frac{a}{x} - \frac{q}{y}\right| < \frac{1}{2 p!\, x^{\frac{p-1}{p}}}, \quad y < 2 p!\, x^{\frac{p-1}{p}},$$

i.e.,

$$\frac{a}{x} = \frac{q}{y} + \frac{a'}{xy}, \quad a' < \frac{x^{\frac{1}{p}}}{2 p!}.$$

We have

$$\begin{aligned}
\frac{1}{\left\{p!\, h_1 \ldots h_{p-1} \frac{a}{x}\right\}} &= \frac{1}{\left\{p!\, h_1 \ldots h_{p-1} \frac{q}{y} + \frac{p!\, h_1 \ldots h_{p-1} a'}{xy}\right\}} = \\
&= \frac{1}{\left\{p!\, h_1 \ldots h_{p-1} \frac{q}{y} + \frac{\Theta}{y}\right\}} < 2 \frac{1}{\left\{p!\, h_1 \ldots h_{p-1} \frac{q}{y}\right\}}
\end{aligned}$$

(here $|\Theta| < \frac{1}{2}$).

Let us estimate

$$\sum_{1 \le h_i \le n} \frac{1}{\left\{p!\, h_1 \ldots h_{p-1} \frac{q}{y}\right\}}.$$

If $p!\, h_1 \ldots h_{p-1}$ is divisible by $y$, then $\frac{1}{\{\ \}} = x^{\frac{1}{p}}$. The number of such products $p!\, h_1 \ldots h_{p-1}$ which are divisible by $y$ is at most $\frac{p!\, x^{\frac{p-1}{p}} y^\varepsilon}{y} = \frac{p!\, x^{\frac{p-1}{p}}}{y^{1-\varepsilon}}$ ($\varepsilon$ is any $> 0$). The sum of all $\frac{1}{\{\ \}}$ extended over such products does not exceed $\frac{p!\, x}{y^{1-\varepsilon}}$.

Consider the case when $y$ is not a divisor of the product $p!\, h_1 \ldots h_{p-1}$. The remainders of each sequence of numbers $q(u + 1), q(u + 2), \ldots, q(u + y - 1)$ modulo $q$ [Translator's note: misprint for "modulo $y$".], where $q$ is coprime with $y$ and $u$ is a multiple of $y$, are, disregarding order, $1, 2, \ldots, y - 1$.

The corresponding values $\frac{1}{\left\{\frac{q}{y}(u + t)\right\}}$ are, up to order, $y, \frac{y}{2}, \frac{y}{3}, \ldots, \frac{y}{\left[\frac{y}{2}\right]}, \ldots, \frac{y}{3}, \frac{y}{2}, y$.

The sum of these values is less than $2 y \ln y$. The sum of the corresponding values $\frac{1}{\left\{\frac{a}{x}(u + t)\right\}}$ does not exceed twice the preceding one, i.e., $4 y \ln y$.

[p. 22]

The entire sequence of numbers from $1$ to $p!\, x^{\frac{p-1}{p}}$ (not counting multiples of $y$) can be partitioned into $\left[\frac{p!\, x^{\frac{p-1}{p}}}{y}\right]$ sequences of the preceding form and one incomplete similar sequence (from $\left[\frac{p!\, x^{\frac{p-1}{p}}}{y}\right] y + 1$ to $p!\, x^{\frac{p-1}{p}}$).

On the other hand, among the products $p!\, h_1 \ldots h_{p-1}$, which are all at most $p!\, x^{\frac{p-1}{p}}$, each number occurs at most $x^\varepsilon$ times ($\varepsilon$ arbitrarily small).

Therefore the entire sum of the expressions $\frac{1}{\{\ \}}$ corresponding to products $p!\, h_1 \ldots h_{p-1}$ not divisible by $y$ does not exceed

$$\left\{\left[\frac{p!\, x^{\frac{p-1}{p}}}{y}\right] + 1\right\} 4 y \ln y \cdot x^\varepsilon < p!\, x^{\frac{p-1}{p} + \varepsilon'} < 3 p!\, x^{\frac{p-1}{p} + \varepsilon'}$$

(where $\varepsilon'$ is any $> \varepsilon$).

Let us choose $\varepsilon' = \frac{1}{2p}$. We obtain for $\sum \frac{1}{\{\ \}}$ the estimate

$$\frac{1}{\left\{p!\, h_1 \ldots h_{p-1} \frac{a}{x}\right\}} < x^{1 - \frac{1}{2p}} + \frac{p!\, x}{y^{1 - \frac{1}{2p}}}.$$

[Translator's note: the summation sign $\sum$ is omitted on the left-hand side.]

Hence we obtain: for $a > \frac{x^{\frac{1}{p}}}{3p}$ and any $y$ less than $p!\, x^{\frac{p-1}{p}}$,

$$\begin{aligned}
\left(\left|\sum_{n=1}^{x^{\frac{1}{p}}} e^{2\pi i \frac{a}{x} n^p}\right|\right)^{2^{p-1}}
&< 4^{2^{p-1}} \left\{x^{\frac{2^{p-1} - 1}{p}} + x^{\frac{2^{p-1}}{p} - 1} \left(\frac{p!\, x}{y^{1 - \frac{1}{2p}}} + x^{1 - \frac{1}{2p}}\right)\right\} < \\
&< 4^{2^{p-1}} \left(2 x^{\frac{2^{p-1}}{p} - \frac{1}{p}} + \frac{p!\, x^{\frac{p-1}{p}}}{y^{1 - \frac{1}{2p}}}\right).
\end{aligned}$$

[Translator's note: in the second line the exponent of $x$ in the second term inside the parentheses should be $\frac{2^{p-1}}{p}$ rather than $\frac{p-1}{p}$, and in the first term $\frac{2^{p-1}}{p} - \frac{1}{2p}$ rather than $\frac{2^{p-1}}{p} - \frac{1}{p}$, as used in the summary below.]

Thus we obtain the following summary of estimates:

1. If $a \ge \frac{x^{\frac{1}{p}}}{3p}$ [Translator's note: misprint for $a < \frac{x^{\frac{1}{p}}}{3p}$.], then $\Sigma_a < \frac{2 x^{\frac{1}{p}}}{a^{\frac{1}{p}}}$.

2. If $a > \frac{x^{\frac{1}{p}}}{3p}$ and $y \le x^{\frac{1}{2p}}$, then, denoting the corresponding sum

$$\sum_{n=1}^{x^{\frac{1}{p}}} e^{2\pi i \frac{a}{x} n^p} = \sum_{n=1}^{x^{\frac{1}{p}}} e^{2\pi i \left(\frac{q}{y} + \frac{q'}{xy}\right) n^p}$$

[Translator's note: printed $q'$ for $a'$.] by $(a', y)$, we have

$$|(a', y)| < \min \left\{\frac{2 y x^{\frac{1}{p}}}{{a'}^{\frac{1}{p}}},\quad 5 x^{\frac{1}{p} - \frac{1}{p 2^p}} + 5 \frac{x^{\frac{1}{p}}}{y^{\frac{1 - \frac{1}{2p}}{2^{p-1}}}}\right\}.$$

[p. 23]

Finally, for $a \ge \frac{x^{\frac{1}{p}}}{3p}$ and $y > x^{\frac{1}{2p}}$ this sum is less than the expression

$$5 x^{\frac{1}{p} - \frac{1}{p 2^p}} + 5 \frac{x^{\frac{1}{p}}}{y^{\frac{1 - \frac{1}{2p}}{2^{p-1}}}}.$$

Let us now estimate

$$\sum_{a=1}^{\frac{x^{\frac{1}{p}}}{2 p!}} (\Sigma_a)^u + \sum_{y=1}^{2 p!\, x^{\frac{p-1}{p}}} \sum_{a'=1}^{\frac{x^{\frac{1}{p}}}{2 p!}} (a', y)^u < x^{\frac{u}{p}} \sum_{a=1}^{\infty} \left(\frac{2}{a^{\frac{1}{p}}}\right)^u + \sum_{y=1}^{2 p!\, x^{\frac{p-1}{p}}} \Sigma'_y,$$

where

$$\Sigma'_y = \sum_{a'=1}^{\frac{x^{\frac{1}{p}}}{2 p!}} (a', y)^u.$$

We have $a > \frac{x^{\frac{1}{p}}}{3p}$. If $y > x^{\frac{1 - \frac{1}{2p}}{2p}}$ [Translator's note: in fact $y > x^{1/(2p - 1)}$ makes the two terms equal; here the exponent $1 - \frac{1}{2p}$ is compared against the next line.], then on the basis of the last estimate, $|(a', y)| < 10 x^{\frac{1}{p} - \frac{1}{p 2^p}}$, so that $|(a', y)|^u$ for $u > p 2^p$ is less than $\frac{x^{\frac{u}{p}}}{x}$.

For $y \le x^{1 - \frac{1}{2p}}$ and $a > \frac{x^{\frac{1}{p}}}{3p}$

$$|(a', y)| > \min \left[\frac{10 x^{\frac{1}{p}}}{y^{\frac{1 - \frac{1}{2p}}{2^{p-1}}}},\quad \frac{2 x^{\frac{1}{p}} y}{{a'}^{\frac{1}{p}}}\right].$$

[Translator's note: misprint `>` for `<`.]

Let us split $\sum_{a'=1}^{\frac{x^{\frac{1}{p}}}{2 p!}} (a', y)^u$ into parts determined by the inequalities:

1) $5 {a'}^{\frac{1}{p}} \le y^{2 + \frac{1 - \frac{1}{2p}}{2^{p-1}}}$, i.e., $a' \le \frac{1}{5^p} y^{2p + \frac{2p - 1}{2^{p-1}}}$,

[Translator's note: the exponent of $y$ in the first inequality comes from equating $\frac{10 x^{1/p}}{y^{(1 - 1/(2p))/2^{p-1}}}$ and $\frac{2 x^{1/p} y}{{a'}^{1/p}}$, which gives $5 {a'}^{1/p} \le y^{1 + \frac{1 - 1/(2p)}{2^{p-1}}}$ (exponent $1 + \ldots$, printed $2 + \ldots$ here and $2p + \ldots$ below).]

and

2) $a' > \frac{1}{5^p} y^{2p + \frac{2p - 1}{2^{p-1}}}$.

In the first part of the sum $|(a', y)| < \frac{10 x^{\frac{1}{p}}}{y^{\frac{1 - \frac{1}{2p}}{2^{p-1}}}}$, in the second part

$$|(a', y)| < \frac{2 x^{\frac{1}{p}} y}{{a'}^{\frac{1}{p}}}.$$

[p. 24]

The sum of the terms of the first part is less than $\frac{x^{\frac{u}{p}} y^{2p + \frac{2p - 1}{2^{p-1}}}}{y^{\frac{2p - 1}{p 2^{p-1}} u}}$ [Translator's note: up to the constant factor $10^u / 5^p$.].

For $\frac{2p - 1}{p 2^{p-1}} u > 2p + \frac{2p - 1}{2^{p-1}} + 2$, for example for $u > 3 p 2^p$, it is less than $\frac{x^{\frac{u}{p}}}{y^2}$.

The sum of the terms of the second part is less than $x^{\frac{u}{p}} \sum \frac{(2y)^u}{{a'}^{\frac{u}{p}}}$, where the sum is extended over all values of $a'$ between $\frac{1}{5p} y^{2p + \frac{2p - 1}{2^{p-1}}}$ [Translator's note: printed $\frac{1}{5p}$ for $\frac{1}{5^p}$, here and in the lower limit of the integral below.] and $+\infty$. This sum is less than

$$x^{\frac{u}{p}} \int_{\frac{1}{5p} y^{2p + \frac{2p - 1}{2^{p-1}}}}^{\infty} \frac{(2y)^u}{{a'}^{\frac{u}{p}}}\, da' < \frac{K(u, p) x^{\frac{u}{p}}}{y^{u - 1 + \frac{(p - 1)u}{2^{p-1}}}}.$$

For $u > 3$ it is less than $\frac{K(u, p) x^{\frac{u}{p}}}{y^2}$ (where $K(u, p)$ is a constant depending only on $u$ and $p$).

$$\begin{aligned}
\sum_{a=1}^{\frac{x^{\frac{1}{p}}}{2 p!}} (\Sigma_a) &+ \sum_{y=1}^{2 p!\, x^{\frac{p-1}{p}}} \sum_{a'=1}^{\frac{x^{\frac{1}{p}}}{2 p!}} (a', y)^u < \\
&< 2^u x^{\frac{u}{p}} \sum_{a=1}^{\infty} \frac{1}{a^2} + K(u, p) x^{\frac{u}{p}} \sum_{y=1}^{\infty} \frac{1}{y^2} < K'(u, p) x^{\frac{u}{p}}
\end{aligned}$$

[Translator's note: the exponent $u$ is omitted on $(\Sigma_a)$ in the first term.] (for $u > 3 p 2^p$).

Hence follows the estimate of the main sum:

$$\frac{1}{x} \left|\sum_{a=0}^{x-1} \left(\sum_{n=1}^{x^{\frac{1}{p}}} e^{2\pi i \frac{a}{x} u^p}\right)^u\right| < \frac{x^{\frac{u}{p}}}{x} K'(u, p)$$

[Translator's note: printed $u^p$ for $n^p$ inside the inner sum, and as used on p. 25, the exponent is taken to be an even integer $2u$ with absolute value inside the sum over $a$.] (for $u \ge 3 p 2^p$).

**Proof of the generalized Waring's theorem.**

Consider a sequence of numbers $n_1, n_2, \ldots$ of density $\ge \alpha > 0$. The number of terms of this sequence not exceeding $x$ is at least $\frac{\alpha}{2} x$ (starting from sufficiently large $x$).

[p. 25]

The number of terms of the corresponding sequence of powers not exceeding $x$, starting from sufficiently large $x$, is at least $\frac{\alpha}{2} x^{\frac{1}{p}}$.

Denoting the latter number by $N(x)$, we have $N(x) > \frac{\alpha}{2} x^{\frac{1}{p}}$.

Denoting by $A_j$ the number of decompositions of $j$ into a sum of $p$-th powers of natural numbers, and by $A'_j$ the number of decompositions of $j$ into a sum of terms of the sequence $n_1^p, n_2^p, \ldots$, we have

$$\sum_{j=1}^x {A'_j}^2 < \sum_{j=1}^x A_j^2 < \frac{1}{x} \sum_{a=0}^{x-1} \left|\sum_{n=1}^{x^{\frac{1}{p}}} e^{2\pi i \frac{a}{x} n^p}\right|^{2u} < K'(u, p) \frac{x^{\frac{2u}{p}}}{x} < K_2(u, p) \frac{\left[N\!\left(\frac{x}{u}\right)\right]^{2u}}{x}.$$

Thus the conditions of the Second Main Lemma are satisfied.

This proves the theorem.
