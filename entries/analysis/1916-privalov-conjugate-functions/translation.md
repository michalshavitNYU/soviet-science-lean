<!-- AI-drafted translation from the French; equation, page, and footnote numbers follow the original. -->

*Translated from the French original in* Bulletin de la Société Mathématique de France, *tome 44
(1916), pp. 100–103 (author printed as "M. I. Priwaloff"), read from the page images of the
[NUMDAM](https://www.numdam.org/item/BSMF_1916__44__100_0/) scan. Draft translation by
Antigravity (AI), not yet checked by a second reader. Apparent misprints and sign conventions are
kept as printed and flagged in [square-bracketed translator's notes].*

[p. 100]

**ON CONJUGATE FUNCTIONS;**

**BY M. I. PRIWALOFF.**

Consider a function of a complex variable $F(z)$, holomorphic in the interior of a circle $C$ of
radius $1$.

Let

$$F(z) = U(x, y) + i V(x, y);$$

$U$ and $V$ being two conjugate harmonic functions regular in the interior of the circle $C$.

Let us denote by $f(\theta)$ and $g(\theta)$ the values of these functions on the circumference
of the circle $C$.

M. Fatou proved that, if $f(\theta)$ satisfies a Lipschitz condition, $g(\theta)$ satisfies a
condition of the same form (¹). The aim of this Note is to make M. Fatou's result more precise
and to prove the following proposition:

*If the function $f(\theta)$ satisfies a Lipschitz condition of exponent $\alpha \neq 1$,*

$$|f(\theta + \delta) - f(\theta)| < K |\delta|^\alpha, \tag{L}$$

[Translator's note: implicitly for $\delta \neq 0$, or with $\le$ in place of $<$, and with
$\alpha > 0$.] *the conjugate function $g(\theta)$ satisfies a condition of the same form, the
exponent having the same value $\alpha$.*

*If $f(\theta)$ has bounded derived numbers [i.e., bounded Dini derivatives], that is, if
$\alpha = 1$, the function $g(\theta)$ satisfies a Lipschitz condition of exponent as close to
$1$ as one wishes.*

We shall start from the formula

$$g(\theta) = -\frac{1}{2\pi} \int_{-\pi}^{+\pi} [f(t) - f(\theta)] \cot\frac{t - \theta}{2}\, dt,$$

established by M. Fatou [Translator's note: normalized so that $V(0, 0) = 0$], and we shall take
up his proof again while refining one of his inequalities.

---

(¹) *Acta mathematica*, t. XXX, p. 361.

[p. 101]

Giving $\theta$ the increment $\Delta\theta$, we shall have

$$g(\theta + \Delta\theta) = -\frac{1}{2\pi} \int_{-\pi}^{+\pi} [f(t) - f(\theta + \Delta\theta)] \cot\frac{t - \theta - \Delta\theta}{2}\, dt,$$

$$g(\theta + \Delta\theta) - g(\theta) = -\frac{1}{2\pi} \int_{-\pi}^{+\pi} \left[ \frac{f(t) - f(\theta + \Delta\theta)}{\tan\frac{t - \theta - \Delta\theta}{2}} - \frac{f(t) - f(\theta)}{\tan\frac{t - \theta}{2}} \right] dt. \tag{1}$$

[Translator's note: the original prints $\operatorname{tang}$ for $\tan$.]

The function under the $\int$ sign can be written

$$\frac{f(t) - f(\theta + \Delta\theta)}{\sin\frac{t - \theta}{2} \sin\frac{t - \theta - \Delta\theta}{2}} \sin\frac{\Delta\theta}{2} + \frac{f(\theta) - f(\theta + \Delta\theta)}{\tan\frac{t - \theta}{2}}. \tag{2}$$

Let us integrate first from $-\pi$ to $\theta - \varepsilon$ and from $\theta + \varepsilon$ to
$+\pi$, supposing

$$\varepsilon = 3|\Delta\theta|.$$

[Translator's note: by $2\pi$-periodicity of the integrands, the period interval is implicitly
taken centered at $\theta$, i.e. $(\theta - \pi, \theta + \pi)$ (equivalently $\theta = 0$),
so that $|t - \theta| \le \pi$ and $|\sin\frac{t - \theta}{2}|$ is bounded below by a constant
multiple of $|t - \theta|$ throughout both intervals.]

Applying condition (L) one has the inequalities

$$\begin{aligned}
\left| \frac{f(t) - f(\theta + \Delta\theta)}{\sin\frac{t - \theta}{2} \sin\frac{t - \theta - \Delta\theta}{2}} \sin\frac{\Delta\theta}{2} \right|
&< K_1 \frac{|t - \theta - \Delta\theta|^\alpha |\Delta\theta|}{|t - \theta| |t - \theta - \Delta\theta|} \\
&= K_1 \frac{|\Delta\theta|}{|t - \theta| |t - \theta - \Delta\theta|^{1-\alpha}} \\
&= K_1 \frac{|\Delta\theta|}{|t - \theta|^{2-\alpha} \left(\left|1 - \frac{\Delta\theta}{t - \theta}\right|\right)^{1-\alpha}} \\
&< K_2 \frac{|\Delta\theta|}{|t - \theta|^{2-\alpha}};
\end{aligned}$$

$\dfrac{1}{\left|1 - \dfrac{\Delta\theta}{t - \theta}\right|}$ being bounded in the intervals
$(-\pi, \theta - \varepsilon)$ and $(\theta + \varepsilon, +\pi)$.

Consequently the first term of (2), integrated from $-\pi$ to $\theta - \varepsilon$ and from
$\theta + \varepsilon$ to $+\pi$, will give for the integral (1) a contribution smaller in
absolute value than

$$\begin{aligned}
& C_1 |\Delta\theta|^\alpha &&\text{if } \alpha \neq 1 \text{ (¹),} \\
& C_1' |\Delta\theta| \log \frac{1}{|\Delta\theta|} &&\text{if } \alpha = 1.
\end{aligned}$$

---

(¹) [p. 101] We take $\alpha < 1$ because, in the case $\alpha > 1$, the function reduces to a
constant.

[p. 102]

The second term of (2), integrated between the same limits, will give zero as its result.

It remains for us to evaluate the upper bound [*limite supérieure*] of the integral (1) when the
limits of integration are $\theta - \varepsilon$ and $\theta + \varepsilon$. Taking relation (L)
into account again, one easily finds that the terms thus obtained have a sum smaller in absolute
value than

$$C_2 |\Delta\theta|^\alpha, \qquad \text{whatever } \alpha \text{ may be.}$$

One has therefore, in conclusion,

$$|g(\theta + \Delta\theta) - g(\theta)| < (C_1 + C_2) |\Delta\theta|^\alpha \qquad \text{if } \alpha \neq 1$$

and

$$|g(\theta + \Delta\theta) - g(\theta)| < C_1' |\Delta\theta| \log \frac{1}{|\Delta\theta|} + C_2 |\Delta\theta| < C |\Delta\theta|^{1-\eta} \qquad \text{if } \alpha = 1,$$

$\eta > 0$ being as small as one wishes. Q.E.D. [*C. Q. F. D.*]

In conclusion, let us prove that, in the case $\alpha = 1$, the exponent $\alpha$ of the
Lipschitz condition, for the conjugate function, can in reality be different from $1$.

Set

$$f(\theta) = \sum_{1}^{\infty} \frac{a_n \cos n\theta}{n^2},$$

where

$$a_1 > a_2 > a_3 \ldots \qquad \text{and} \qquad \lim_{n = \infty} a_n = 0.$$

Suppose

$$\sum_{1}^{\infty} \frac{a_n}{n} = +\infty.$$

The function $f(\theta)$, determined in this way, has a continuous derivative $f'(\theta)$:

$$f'(\theta) = \frac{df}{d\theta} = -\sum_{1}^{\infty} \frac{a_n \sin n\theta}{n};$$

the series on the right-hand side being uniformly convergent.

The conjugate function

$$g(\theta) = -\sum_{1}^{\infty} \frac{a_n \sin n\theta}{n^2}$$

[Translator's note: as printed. With Fatou's formula on p. 100 and $F(z) = U + iV = \sum_{n=1}^\infty \frac{a_n}{n^2} z^n$, the conjugate of $\cos n\theta$ is $+\sin n\theta$, so $g(\theta) = +\sum_{n=1}^\infty \frac{a_n \sin n\theta}{n^2}$; note that on p. 103 the differentiated series is written without the minus sign. The overall sign does not affect whether $g$ satisfies a Lipschitz condition of exponent $1$.] will not satisfy a Lipschitz condition of exponent equal to $1$.

[p. 103]

Indeed, in the contrary case

$$\sum_{1}^{\infty} \frac{a_n \cos n\theta}{n}$$

would be the Fourier series of a bounded function, which contradicts the assumption

$$\sum_{1}^{\infty} \frac{a_n}{n} = +\infty.$$
