<!-- AI-drafted translation from the French; section numbers, equation numbers, and page numbers follow the original. -->

*Translated from the French original in* Mémoires de l'Académie Impériale des Sciences de
St.-Pétersbourg *(Записки Императорской Академіи Наукъ), VIIIe série, Classe
physico-mathématique, vol. 12, no. 5 (1901), pp. 1–24 (read 25 April 1901, signed "A. Liapounoff"),
read from the page images of the Internet Archive / Biodiversity Heritage Library scan
([archive.org/details/zapiskiimperator1219unse](https://archive.org/details/zapiskiimperator1219unse),
leaves 361 and 363–386). Draft translation by Gemini (AI), not yet checked by a second reader.
The printed page numbers are given as [p. 1]–[p. 24]. Original section numbers (**1.**–**12.**),
equation numbers (1)–(10), footnotes, and notation are preserved; apparent misprints in the
original are kept or noted in [square-bracketed translator's notes].*

---

# A New Form of the Theorem on the Limit of Probability

by **A. Liapounoff**

*(Read 25 April 1901.)*

---

**[p. 1]**

**1.** Let

$$x_1, \quad x_2, \quad x_3, \quad \ldots$$

be an unlimited number of independent variables whose values, belonging to given sets of real
numbers, are due to chance.

Let further

$$\alpha_1, \quad \alpha_2, \quad \alpha_3, \quad \ldots$$

be the mathematical expectations of these variables, and

$$a_1, \quad a_2, \quad a_3, \quad \ldots$$

be the mathematical expectations of the quantities

$$(x_1 - \alpha_1)^2, \quad (x_2 - \alpha_2)^2, \quad (x_3 - \alpha_3)^2, \quad \ldots.$$

Finally, let $z_1$ and $z_2$ be any two given numbers, of which the second will be assumed the
larger.

In the Memoir that I published last year in the *Bulletin de l'Académie* (vol. XIII), I showed
that the limiting expression

$$\frac{1}{\sqrt{\pi}} \int_{z_1}^{z_2} e^{-z^2}\,dz$$

for the probability of the inequalities

$$z_1 < \frac{x_1 - \alpha_1 + x_2 - \alpha_2 + \ldots + x_n - \alpha_n}{\sqrt{2(a_1 + a_2 + \ldots + a_n)}} < z_2,$$

**[p. 2]** as $n$ increases indefinitely, is exact under very general conditions. Moreover, in the
*Comptes rendus* (21 January 1901), I subsequently pointed out the possibility of certain further
generalizations.

Now, in these generalizations one can go even further, and I now present, on the same subject, a
new Memoir, in which I give an exposition of the results I have obtained since.

These results are contained in the proposition that will be found stated in the following section.

It will be seen that this is a proposition of great generality. Yet, although it is much more
general than the one I established in the previous Memoir, the method that I employed there will
suffice to prove it. For this purpose it will only be necessary to modify suitably the estimation
of certain upper bounds and to rely on a proposition, a few special cases of which have already
appeared in the previous Memoir.

This proposition, which will play the role of a lemma in what follows, is formulated as follows:

*Let*

$$x', \quad x'', \quad x''', \quad \ldots$$

*be a sequence of positive numbers and $f(x)$ any function whose values*

$$f(x'), \quad f(x''), \quad f(x'''), \quad \ldots$$

*are all positive. Setting, in general,*

$$F(x') + F(x'') + F(x''') + \ldots = \sum F(x)$$

*and understanding by $l, m, n$ any numbers satisfying the inequalities*

$$l > m > n \geqq 0,$$

*one will have*

$$\left(\sum f(x)\, x^m\right)^{l-n} < \left(\sum f(x)\, x^n\right)^{l-m} \left(\sum f(x)\, x^l\right)^{m-n}.$$

It is quite easy to establish it.

To this end, one begins with the case in which $l, m, n$ are integers. In this case, the
expression

$$\left(\sum f(x)\, x^n\right)^{l-m} \left(\sum f(x)\, x^l\right)^{m-n} - \left(\sum f(x)\, x^m\right)^{l-n}$$

**[p. 3]** will appear in the form of a multiple sum, and to establish that it is always positive
[Translator's note: non-negative; equality holds when all $x$ are equal], one need only carry out
certain transformations that suggest themselves and then rely on the known proposition that, for
positive quantities, the geometric mean never exceeds the arithmetic mean.

This having been established, one will extend the lemma to the case where $l, m, n$ are arbitrary
rational numbers, by reducing this case to the preceding one, and from there it will be easy to
extend it to the general case, where $l, m, n$ are arbitrary numbers.

Most frequently in what follows we shall have to rely on the following special case of the lemma:

*If one has*

$$\sum f(x) = 1,$$

*one will have*

$$\left(\sum f(x)\, x^m\right)^l < \left(\sum f(x)\, x^l\right)^m,$$

*whenever the positive number $m$ is smaller than $l$.*

**2.** With the notation defined above, the proposition we are about to establish can be stated as
follows:

*Denoting by $\delta$ a positive number and by $d_i$ the mathematical expectation of the quantity*

$$|x_i - \alpha_i|^{2+\delta},$$

*whenever there exist fixed values of $\delta$ for which the ratio*

$$\frac{(d_1 + d_2 + \ldots + d_n)^2}{(a_1 + a_2 + \ldots + a_n)^{2+\delta}}$$

*tends to zero as $n$ increases indefinitely, the probability of the inequalities*

$$z_1 < \frac{x_1 - \alpha_1 + x_2 - \alpha_2 + \ldots + x_n - \alpha_n}{\sqrt{2(a_1 + a_2 + \ldots + a_n)}} < z_2$$

*will tend, for $n = \infty$, to the limit*

$$\frac{1}{\sqrt{\pi}} \int_{z_1}^{z_2} e^{-z^2}\,dz,$$

*and this uniformly for all values of $z_1$ and $z_2 > z_1$.*

**[p. 4]** Let us compare this proposition with the one we stated in the *Comptes rendus* on
21 January 1901.

The condition of the latter proposition was expressed by the equality

$$\lim_{n=\infty} \frac{(n L^{2+\delta})^2}{(a_1 + a_2 + \ldots + a_n)^{2+\delta}} = 0,$$

where $L^{2+\delta}$ denoted the largest among the quantities

$$d'_1, \quad d'_2, \quad \ldots, \quad d'_n,$$

$d'_i$ being the mathematical expectation of $|x_i|^{2+\delta}$. As for $\delta$, it was a
positive number upon which we there imposed the restriction of not exceeding $1$.

One sees therefore that our new condition is much more general, and this not only because the
number $\delta$ is no longer subject to the restriction $\delta \leqq 1$, and because instead of
the largest among certain quantities, namely

$$d_1, \quad d_2, \quad \ldots, \quad d_n,$$

one considers their arithmetic mean, but also because these quantities are the $d_i$; for it is
easy to see that, in its present form, this condition embraces more cases than if it contained
the $d'_i$ in place of the $d_i$.

Indeed, the inequality

$$|x_i - \alpha_i|^{2+\delta} < 2^{1+\delta}\left\{|x_i|^{2+\delta} + |\alpha_i|^{2+\delta}\right\}$$

gives

$$d_i < 2^{1+\delta}\left\{d'_i + |\alpha_i|^{2+\delta}\right\},$$

and since, by virtue of the lemma of the preceding section (special case), one has

$$|\alpha_i|^{2+\delta} < d'_i,$$

it follows that

$$d_i < 2^{2+\delta} d'_i.$$

From this one sees that the condition

$$\lim_{n=\infty} \frac{(d'_1 + d'_2 + \ldots + d'_n)^2}{(a_1 + a_2 + \ldots + a_n)^{2+\delta}} = 0$$

**[p. 5]** implies this one

$$\lim_{n=\infty} \frac{(d_1 + d_2 + \ldots + d_n)^2}{(a_1 + a_2 + \ldots + a_n)^{2+\delta}} = 0,$$

whereas the converse conclusion will not, in general, be true.

**3.** To elucidate completely the nature of our proposition, we must make two remarks.

In the first place, we shall remark that this proposition does not require at all that the
quantities $d_i$ exist for every $\delta$: it suffices that they exist only for sufficiently small
values of $\delta$, and that among these values there are some for which the condition stated in
its enunciation is fulfilled.

In the second place, it is important to remark that the condition of this proposition is of such a
nature that, if it is fulfilled for any given value of $\delta$, it will also be fulfilled for all
smaller values.

To establish this point, we remark that if the quantities $d_i$ exist for a given value of
$\delta$, they will also exist for every smaller value $^1$).

Let $\beta$ therefore be a positive number smaller than $\delta$, and $b_i$ the mathematical
expectation of the quantity

$$|x_i - \alpha_i|^{2+\beta}.$$

By virtue of our lemma, we shall have

$$(b_1 + b_2 + \ldots + b_n)^\delta < (a_1 + a_2 + \ldots + a_n)^{\delta - \beta} (d_1 + d_2 + \ldots + d_n)^\beta,$$

and from this one deduces

$$\left(\frac{(b_1 + b_2 + \ldots + b_n)^2}{(a_1 + a_2 + \ldots + a_n)^{2+\beta}}\right)^{\frac{1}{\beta}} < \left(\frac{(d_1 + d_2 + \ldots + d_n)^2}{(a_1 + a_2 + \ldots + a_n)^{2+\delta}}\right)^{\frac{1}{\delta}},$$

which indeed proves the truth of our assertion.

Therefore, although in the proposition the number $\delta$ is subject to no restriction other than
being positive, in the proof we may restrict ourselves to values of $\delta$ that do not exceed a
certain bound, and this bound may be chosen arbitrarily.

With this established, let us begin the proof.

> $^1$) One can prove, in full generality, that the existence of the mathematical expectation of
> $x^k$, where $x$ is a positive variable and $k$ is any given positive number, implies the
> existence of the mathematical expectations of all positive powers of $x$ that are less than $k$.

**[p. 6]**

**4.** Setting, for brevity,

$$a_1 + a_2 + \ldots + a_n = A,$$

let us denote by $P$ the probability of the inequalities

$$z_1\sqrt{2A} < x_1 - \alpha_1 + x_2 - \alpha_2 + \ldots + x_n - \alpha_n < z_2\sqrt{2A}$$

and put

$$P = \frac{1}{\sqrt{\pi}} \int_{z_1}^{z_2} e^{-z^2}\,dz + \Delta.$$

We must seek an upper bound for the absolute value of $\Delta$.

In this investigation, following the method of our previous Memoir, we shall regard the general
case as a certain limiting case of that in which the possible values, for each of the variables
$x_i$, are finite in number.

Let us therefore place ourselves in this special case and denote by $f_i(x)$ the probability of
the equality $x_i = x$, so that we have

$$(1) \qquad \begin{cases}
\displaystyle\sum f_i(x_i) = 1, & \displaystyle\sum f_i(x_i)(x_i - \alpha_i)^2 = a_i, \\[8pt]
\displaystyle\sum f_i(x_i)\,x_i = \alpha_i, & \displaystyle\sum f_i(x_i)\,|x_i - \alpha_i|^{2+\delta} = d_i,
\end{cases}$$

the sums being extended over all possible values of $x_i$.

Now, understanding by $\rho_i, \sigma_i$ the functions of $t$ defined by the formulas

$$(2) \qquad \begin{cases}
\displaystyle\rho_i \cos \sigma_i = \sum f_i(x_i) \cos(x_i - \alpha_i)t, \\[8pt]
\displaystyle\rho_i \sin \sigma_i = \sum f_i(x_i) \sin(x_i - \alpha_i)t,
\end{cases}$$

and by $\kappa, g, h$ real constants, let us put

$$\Pi = \frac{2}{\pi} \int_0^\infty \frac{\sin ht}{t}\, \rho_1 \rho_2 \ldots \rho_n \cos(\sigma_1 + \sigma_2 + \ldots + \sigma_n - gt)\, e^{-\kappa^2 t^2}\,dt$$

and suppose that, $\zeta_1$ and $\zeta_2$ being given by the formulas

**[p. 7]**

$$\zeta_1 = \frac{g - h}{\sqrt{2A}}, \qquad \zeta_2 = \frac{g + h}{\sqrt{2A}},$$

one has obtained, for the absolute value of the quantity

$$\Pi - \frac{1}{\sqrt{\pi}} \int_{\zeta_1}^{\zeta_2} e^{-z^2}\,dz = R$$

an upper bound $L$ independent of $g$ and $h$.

Then, by virtue of what was shown in our previous Memoir (no. 10) $^1$), $\kappa$ being assumed
positive and $\lambda$ being another positive number, one will have

$$(3) \qquad |\Delta| < \frac{4\lambda}{\sqrt{2\pi A}} + \frac{4\lambda^2}{\sqrt{2\pi e}\,A} + \frac{1}{\sqrt{\pi}} \frac{\kappa}{\lambda}\, e^{-\frac{\lambda^2}{\kappa^2}} + 2L,$$

whatever $\kappa$ and $\lambda$ may be, provided that one has

$$4\lambda \leqq (z_2 - z_1)\sqrt{2A}.$$

Moreover, by modifying the right-hand side of inequality (3) slightly, one can free oneself from
this last restriction.

Indeed, setting for brevity

$$\frac{4\lambda}{\sqrt{2A}} = \eta$$

and denoting by $\omega$ the right-hand side of (3), we have

$$|\Delta| < \omega$$

for all values of $z_1$ and $z_2$ satisfying the inequality

$$z_2 - z_1 \geqq \eta.$$

Now, if one has

$$z_2 - z_1 < \eta,$$

> $^1$) One sees that we have modified the notation: the quantities denoted in the previous Memoir
> by $\sigma_i, g$ are given, in the present notation, by the formulas
> $$\sigma_i + \alpha_i t, \qquad g + \alpha_1 + \alpha_2 + \ldots + \alpha_n.$$

**[p. 8]** the probability $P$ will be smaller than that of the inequalities

$$z_1\sqrt{2A} < x_1 - \alpha_1 + x_2 - \alpha_2 + \ldots + x_n - \alpha_n < (z_1 + \eta)\sqrt{2A},$$

and this latter probability is smaller than the quantity

$$\frac{1}{\sqrt{\pi}} \int_{z_1}^{z_1 + \eta} e^{-z^2}\,dz + \omega < \frac{\eta}{\sqrt{\pi}} + \omega.$$

Therefore, in this case, we shall have

$$\frac{1}{\sqrt{\pi}} \int_{z_1}^{z_2} e^{-z^2}\,dz + \Delta < \frac{\eta}{\sqrt{\pi}} + \omega,$$

which gives

$$\Delta < \frac{\eta}{\sqrt{\pi}} + \omega,$$

and since one has

$$\Delta > -\frac{1}{\sqrt{\pi}} \int_{z_1}^{z_2} e^{-z^2}\,dz > -\frac{\eta}{\sqrt{\pi}},$$

it follows that

$$|\Delta| < \frac{\eta}{\sqrt{\pi}} + \omega.$$

From this one sees that the inequality

$$(4) \qquad |\Delta| < \frac{8\lambda}{\sqrt{2\pi A}} + \frac{4\lambda^2}{\sqrt{2\pi e}\,A} + \frac{1}{\sqrt{\pi}} \frac{\kappa}{\lambda}\, e^{-\frac{\lambda^2}{\kappa^2}} + 2L$$

will hold for all positive numbers $\kappa$ and $\lambda$, and for all numbers $z_1$ and
$z_2 > z_1$.

The question having thus been reduced to the estimation of $L$, let us now turn to the expression
for $R$.

**5.** In view of the values of $\zeta_1$ and $\zeta_2$, it is easy to verify that one has

$$\frac{1}{\sqrt{\pi}} \int_{\zeta_1}^{\zeta_2} e^{-z^2}\,dz = \frac{2}{\pi} \int_0^\infty \frac{\sin ht}{t}\, \cos gt\, e^{-\frac{1}{2}At^2}\,dt.$$

**[p. 9]** Consequently, putting

$$T = \rho_1 \rho_2 \ldots \rho_n \cos(\sigma_1 + \sigma_2 + \ldots + \sigma_n - gt)\, e^{-\kappa^2 t^2} - \cos gt\, e^{-\frac{1}{2}At^2},$$

we shall have

$$R = \frac{2}{\pi} \int_0^\infty \frac{\sin ht}{t}\, T\,dt.$$

Let $\tau$ now be a positive number to be chosen later.

Presenting the quantity $R$ in the form

$$R = R_1 + R_2,$$

where

$$R_1 = \frac{2}{\pi} \int_\tau^\infty \frac{\sin ht}{t}\, T\,dt, \qquad R_2 = \frac{2}{\pi} \int_0^\tau \frac{\sin ht}{t}\, T\,dt,$$

we shall seek upper bounds for $|R_1|$ and $|R_2|$.

To this end, we remark that

$$|R_1| < \frac{2}{\pi} \int_\tau^\infty |T|\,\frac{dt}{t}, \qquad |R_2| < \frac{2}{\pi} \int_0^\tau |T|\,\frac{dt}{t},$$

and that the expression for $T$, the $\rho_i$ being assumed positive, leads to these two
inequalities:

$$|T| < \rho_1 \rho_2 \ldots \rho_n\, e^{-\kappa^2 t^2} + e^{-\frac{1}{2}At^2},$$

$$|T| < \rho_1 \rho_2 \ldots \rho_n \left(1 - e^{-\kappa^2 t^2}\right) + \left|\rho_1 \rho_2 \ldots \rho_n - e^{-\frac{1}{2}At^2}\right| + \left|\cos(\sigma_1 + \sigma_2 + \ldots + \sigma_n - gt) - \cos gt\right| e^{-\frac{1}{2}At^2},$$

the second of which gives

$$|T| < \kappa^2 t^2 \rho_1 \rho_2 \ldots \rho_n + \left|\rho_1 \rho_2 \ldots \rho_n - e^{-\frac{1}{2}At^2}\right| + |\sigma_1 + \sigma_2 + \ldots + \sigma_n|\, e^{-\frac{1}{2}At^2}.$$

We shall use the first [Translator's note: printed *pemière* for *première*] inequality for $R_1$
and the second for $R_2$.

**[p. 10]** Thus, as regards $R_1$, we shall have

$$|R_1| < \frac{2}{\pi} \int_\tau^\infty \rho_1 \rho_2 \ldots \rho_n\, e^{-\kappa^2 t^2}\,\frac{dt}{t} + \frac{2}{\pi\tau} \int_\tau^\infty e^{-\frac{1}{2}At^2}\,dt.$$

Moreover, $\tau_1$ being any number greater than $\tau$, we may write

$$\int_\tau^\infty \rho_1 \rho_2 \ldots \rho_n\, e^{-\kappa^2 t^2}\,\frac{dt}{t} < \frac{1}{\tau} \int_\tau^{\tau_1} \rho_1 \rho_2 \ldots \rho_n\,dt + \frac{1}{\tau_1} \int_{\tau_1}^\infty e^{-\kappa^2 t^2}\,dt,$$

since the $\rho_i$ never exceed $1$.

In this way, remarking that for $z > 0$ one has

$$\int_z^\infty e^{-z^2}\,dz < \frac{1}{2z}\, e^{-z^2},$$

we shall obtain

$$|R_1| < \frac{2}{\pi\tau} \int_\tau^{\tau_1} \rho_1 \rho_2 \ldots \rho_n\,dt + \frac{1}{\pi\kappa^2 \tau_1^2}\, e^{-\kappa^2 \tau_1^2} + \frac{2}{\pi A \tau^2}\, e^{-\frac{1}{2}A\tau^2},$$

and as regards $R_2$, we shall have

$$|R_2| < \frac{2\kappa^2}{\pi} \int_0^\tau t\,\rho_1 \rho_2 \ldots \rho_n\,dt + \frac{2}{\pi} \int_0^\tau Q\,\frac{dt}{t},$$

where

$$Q = \left|\rho_1 \rho_2 \ldots \rho_n - e^{-\frac{1}{2}At^2}\right| + |\sigma_1 + \sigma_2 + \ldots + \sigma_n|\, e^{-\frac{1}{2}At^2}.$$

One is thus led to seek an upper bound for $\rho_1 \rho_2 \ldots \rho_n$ in the interval
$(\tau, \tau_1)$ and upper bounds for the quantities

$$\rho_1 \rho_2 \ldots \rho_n, \qquad \left|\rho_1 \rho_2 \ldots \rho_n - e^{-\frac{1}{2}At^2}\right|, \qquad |\sigma_1 + \sigma_2 + \ldots + \sigma_n|$$

in the interval $(0, \tau)$.

**[p. 11]** It is in the estimation of these bounds that our present analysis will differ from
that of the previous Memoir.

**6.** From what we showed in no. 3, we may restrict ourselves to the assumption $\delta \leqq 1$,
and this assumption will be maintained throughout all the calculations that follow.

Under this assumption, whatever the real number $z$ may be, we shall have

$$(5) \qquad \cos z < 1 - \frac{1}{2} z^2 + \frac{1}{2^\delta}\,|z|^{2+\delta},$$

$$(6) \qquad |\sin z - z| < \frac{1}{2}\,|z|^{2+\delta},$$

as is seen from the formulas

$$\cos z = 1 - \frac{1}{2} z^2 + z^2 \sin^2 \frac{\theta z}{2},$$

$$\sin z = z - \frac{1}{2} z^2 \sin \theta' z,$$

where $\theta$ and $\theta'$ denote quantities lying between $0$ and $1$.

With this established, let us return to formulas (2).

From these formulas one deduces

$$\rho_i^2 = \sum \sum f_i(x)\, f_i(y) \cos(x - y)t,$$

where the summations, one with respect to $x$, the other with respect to $y$, extend over the set
of possible values of the variable $x_i$.

Therefore, by virtue of inequality (5), as well as of this one

$$|x - y|^{2+\delta} < 2^{1+\delta}\left\{|x - \alpha_i|^{2+\delta} + |y - \alpha_i|^{2+\delta}\right\},$$

and in view of formulas (1), one obtains

$$\rho_i^2 < 1 - a_i t^2 + 4 d_i t^{2+\delta},$$

whenever $t$ is positive, which we shall assume in what follows.

From this follows

$$\log \rho_i^2 < -a_i t^2 + 4 d_i t^{2+\delta}.$$

**[p. 12]** Therefore, setting

$$d_1 + d_2 + \ldots + d_n = D,$$

one obtains

$$(7) \qquad \rho_1 \rho_2 \ldots \rho_n < e^{-\frac{1}{2}At^2 + 2Dt^{2+\delta}}.$$

On the other hand, by virtue of the inequality

$$\cos z > 1 - \frac{1}{2} z^2,$$

one has

$$\rho_i^2 > 1 - a_i t^2,$$

which, if one has

$$a_i t^2 < 1,$$

gives

$$\log \rho_i^2 > -a_i t^2 - \frac{a_i^2 t^4}{2(1 - a_i t^2)}.$$

Moreover, if one assumes $t$ small enough so that

$$(8) \qquad a_i t^2 < k^2,$$

$k$ being the positive fraction defined by the equation

$$\frac{k^{2-\delta}}{2(1 - k^2)} = 4,$$

and if one uses our lemma, by virtue of which (special case)

$$a_i^{2+\delta} < d_i^2,$$

one will have

$$\frac{a_i^2 t^4}{2(1 - a_i t^2)} < \frac{k^{2-\delta}}{2(1 - k^2)}\,(a_i t^2)^{\frac{2+\delta}{2}} < 4 d_i t^{2+\delta},$$

and the inequality obtained will lead to this one:

$$\log \rho_i^2 > -a_i t^2 - 4 d_i t^{2+\delta}.$$

**[p. 13]** Therefore, if condition (8) is fulfilled for all values of $i$ in the sequence

$$1, \quad 2, \quad 3, \quad \ldots, \quad n,$$

we shall have

$$\rho_1 \rho_2 \ldots \rho_n > e^{-\frac{1}{2}At^2 - 2Dt^{2+\delta}}.$$

We shall assume the number $\tau$, which we introduced above, to be small enough so that

$$D \tau^{2+\delta} < k^{2+\delta}.$$

Then the inequality we have just obtained will hold for all values of $t$ in the interval
$(0, \tau)$.

Indeed, we shall have

$$d_1 \tau^{2+\delta} < k^{2+\delta}, \qquad d_2 \tau^{2+\delta} < k^{2+\delta}, \qquad \ldots, \qquad d_n \tau^{2+\delta} < k^{2+\delta},$$

and consequently

$$a_1 \tau^2 < k^2, \qquad a_2 \tau^2 < k^2, \qquad \ldots, \qquad a_n \tau^2 < k^2,$$

which shows that condition (8) will be fulfilled, in the interval $(0, \tau)$, for all values of $i$
not exceeding $n$.

Therefore, in the interval $(0, \tau)$, we shall have

$$e^{-\frac{1}{2}At^2} - \rho_1 \rho_2 \ldots \rho_n < 2Dt^{2+\delta}\, e^{-\frac{1}{2}At^2}.$$

On the other hand, inequality (7) gives, for the same interval,

$$\rho_1 \rho_2 \ldots \rho_n - e^{-\frac{1}{2}At^2} < 2Dt^{2+\delta}\, e^{-\frac{1}{2}At^2 + 2D\tau^\delta t^2}.$$

Consequently, if one puts

$$1 - 4\frac{D}{A}\tau^\delta = q,$$

it will follow that

$$\left|\rho_1 \rho_2 \ldots \rho_n - e^{-\frac{1}{2}At^2}\right| < 2Dt^{2+\delta}\, e^{-\frac{1}{2}qAt^2},$$

for all values of $t$ in the interval $(0, \tau)$.

**[p. 14]** At the same time, inequality (7) will give:

$$\begin{aligned}
\text{for the interval } (0, \tau), &\qquad \rho_1 \rho_2 \ldots \rho_n < e^{-\frac{1}{2}qAt^2}, \\
\text{for the interval } (0, \tau_1), &\qquad \rho_1 \rho_2 \ldots \rho_n < e^{-\frac{1}{2}q_1 At^2},
\end{aligned}$$

$q_1$ being given by the formula

$$q_1 = 1 - 4\frac{D}{A}\tau_1^\delta.$$

It remains to assign an upper bound for the quantity

$$|\sigma_1 + \sigma_2 + \ldots + \sigma_n|$$

in the interval $(0, \tau)$.

To this end, we remark that the first of formulas (2) gives

$$\rho_i \cos \sigma_i > 1 - \frac{1}{2} a_i t^2 > 1 - \frac{1}{2} k^2 > \frac{1}{2},$$

and that the second, which can be presented in the form

$$\rho_i \sin \sigma_i = \sum f_i(x_i)\left\{\sin(x_i - \alpha_i)t - (x_i - \alpha_i)t\right\},$$

by virtue of inequality (6), leads to

$$\rho_i |\sin \sigma_i| < \frac{1}{2} d_i t^{2+\delta}.$$

We therefore have

$$|\tan \sigma_i| < d_i t^{2+\delta},$$

and if one assumes that $\sigma_i$ vanishes for $t = 0$, it follows that

$$|\sigma_i| < d_i t^{2+\delta}.$$

In this way we obtain

$$|\sigma_1 + \sigma_2 + \ldots + \sigma_n| < Dt^{2+\delta} < Dt^{2+\delta}\, e^{2D\tau^\delta t^2},$$

for all values of $t$ in the interval $(0, \tau)$.

**7.** Let us return to the formulas of no. 5.

**[p. 15]** By virtue of the inequalities we have just obtained, which give

$$Q < 3Dt^{2+\delta}\, e^{-\frac{1}{2}qAt^2},$$

we shall have

$$|R_1| < \frac{2}{\pi\tau} \int_\tau^{\tau_1} e^{-\frac{1}{2}q_1 At^2}\,dt + \frac{1}{\pi\kappa^2 \tau_1^2}\, e^{-\kappa^2 \tau_1^2} + \frac{2}{\pi A \tau^2}\, e^{-\frac{1}{2}A\tau^2},$$

$$|R_2| < \frac{2\kappa^2}{\pi} \int_0^\tau t\, e^{-\frac{1}{2}qAt^2}\,dt + \frac{6D}{\pi} \int_0^\tau t^{1+\delta}\, e^{-\frac{1}{2}qAt^2}\,dt.$$

Now, in what follows, we shall assume the number $\tau_1$ small enough so that $q_1 > 0$. Then
$q > 0$ will also hold.

Therefore, replacing the upper limits in the integrals above by $\infty$ and remarking that

$$\int_\tau^\infty e^{-\frac{1}{2}q_1 At^2}\,dt < \frac{1}{q_1 A \tau}\, e^{-\frac{1}{2}q_1 A \tau^2},$$

$$\int_0^\infty t\, e^{-\frac{1}{2}qAt^2}\,dt = \frac{1}{qA},$$

$$\int_0^\infty t^{1+\delta}\, e^{-\frac{1}{2}qAt^2}\,dt = \frac{1}{2}\left(\frac{2}{qA}\right)^{\frac{2+\delta}{2}} \Gamma\!\left(\frac{\delta}{2} + 1\right) < \frac{1}{2}\left(\frac{2}{qA}\right)^{\frac{2+\delta}{2}},$$

we shall have the following inequalities:

$$|R_1| < \frac{2}{\pi q_1 A \tau^2}\, e^{-\frac{1}{2}q_1 A \tau^2} + \frac{1}{\pi\kappa^2 \tau_1^2}\, e^{-\kappa^2 \tau_1^2} + \frac{2}{\pi A \tau^2}\, e^{-\frac{1}{2}A\tau^2},$$

$$|R_2| < \frac{2\kappa^2}{\pi q A} + \frac{3}{\pi}\left(\frac{2}{q}\right)^{\frac{2+\delta}{2}} \frac{D}{\sqrt{A^{2+\delta}}},$$

the first of which, in view of $q_1 < 1$, we may replace by this one:

$$|R_1| < \frac{1}{\pi\kappa^2 \tau_1^2}\, e^{-\kappa^2 \tau_1^2} + \frac{4}{\pi q_1 A \tau^2}\, e^{-\frac{1}{2}q_1 A \tau^2}.$$

**[p. 16]** From this one sees that we may take

$$L = \frac{1}{\pi\kappa^2 \tau_1^2}\, e^{-\kappa^2 \tau_1^2} + \frac{3}{\pi}\left(\frac{2}{q}\right)^{\frac{2+\delta}{2}} \frac{D}{\sqrt{A^{2+\delta}}} + \frac{2\kappa^2}{\pi q A} + \frac{4}{\pi q_1 A \tau^2}\, e^{-\frac{1}{2}q_1 A \tau^2},$$

and that the inequality

$$|R| < L$$

will hold for all positive numbers $\tau$ and $\tau_1$, provided that

$$(9) \qquad 4\frac{D}{A}\tau_1^\delta < 1, \qquad \tau < \tau_1, \qquad D\tau^{2+\delta} < k^{2+\delta},$$

$k$ being the positive root of the equation

$$k^{2+\delta} = 8(1 - k^2).$$

[Translator's note: Misprint in the original for $k^{2-\delta} = 8(1 - k^2)$, which is the equation
$\frac{k^{2-\delta}}{2(1 - k^2)} = 4$ defining $k$ on p. 12.]

Moreover, these conditions being the only ones that must be fulfilled, one sees that inequality
(3) or inequality (4), with the value of $L$ given above, will hold not only in the special case
in which we placed ourselves in the preceding calculations, but also in all cases where the
mathematical expectations that we have denoted by $\alpha_i, a_i, d_i$ exist.

Thus the result obtained is completely general, and we can use it to establish our proposition in
full generality.

**8.** Assuming that the condition of the proposition is satisfied, we can choose for $\delta$ a
fixed positive value satisfying the inequality $\delta \leqq 1$, and such that the quantity

$$\frac{D^2}{A^{2+\delta}}$$

tends to zero for $n = \infty$.

Let us therefore suppose that the number $\delta$ has been chosen in this manner, and setting

$$\frac{D}{\sqrt{A^{2+\delta}}} = \varepsilon^{3\delta},$$

let us return to inequality (4), which holds, as we have seen, for all values of $z_1$ and
$z_2 > z_1$.

Let us denote the right-hand side of this inequality by $\Omega$.

In view of the value of $L$, we shall have

$$\Omega = \frac{8\lambda}{\sqrt{2\pi A}} + \frac{6}{\pi}\left(\frac{2}{q}\right)^{\frac{2+\delta}{2}} \varepsilon^{3\delta} + \frac{1}{\sqrt{\pi}} \frac{\kappa}{\lambda}\, e^{-\frac{\lambda^2}{\kappa^2}} + \frac{2}{\pi\kappa^2 \tau_1^2}\, e^{-\kappa^2 \tau_1^2} + \Omega',$$

**[p. 17]** where

$$\Omega' = \frac{4\kappa^2}{\pi q A} + \frac{4\lambda^2}{\sqrt{2\pi e}\,A} + \frac{8}{\pi q_1 A \tau^2}\, e^{-\frac{1}{2}q_1 A \tau^2},$$

$$q = 1 - 4\frac{D}{A}\tau^\delta, \qquad q_1 = 1 - 4\frac{D}{A}\tau_1^\delta,$$

and one sees that $\Omega$ will depend on four indeterminates

$$\kappa, \qquad \lambda, \qquad \tau, \qquad \tau_1.$$

These indeterminates are subject to conditions (9), together with that of being positive, and the
whole problem thus reduces to showing that, subject to these conditions, one can arrange things so
that $\Omega$ tends to zero when $\varepsilon$ tends to zero.

To this end, as regards $\tau$ and $\tau_1$, let us put

$$A \tau^2 \varepsilon^{2\delta} = \mu^2, \qquad \frac{\tau}{\tau_1} = \frac{\mu}{\mu_1} \varepsilon^{3-\delta},$$

understanding by $\mu$ and $\mu_1$ positive numbers independent of $n$.

Then we shall have

$$\frac{D}{A} \tau_1^\delta = \mu_1^\delta, \qquad D \tau^{2+\delta} = \mu^{2+\delta} \varepsilon^{(1-\delta)\delta},$$

and conditions (9) will take the form

$$4\mu_1^\delta < 1, \qquad \mu \varepsilon^{3-\delta} < \mu_1, \qquad \mu^{2+\delta} \varepsilon^{(1-\delta)\delta} < k^{2+\delta}.$$

One sees therefore that the numbers $\mu$ and $\mu_1$ can always be fixed so that these conditions
are satisfied, whatever $n$ may be.

With this established, and remarking that the formulas above give

$$\kappa^2 \tau_1^2 = \mu_1^2 \frac{\kappa^2}{A \varepsilon^6}, \qquad A \tau^2 = \frac{\mu^2}{\varepsilon^{2\delta}},$$

$$q = 1 - 4\mu^\delta \varepsilon^{(3-\delta)\delta}, \qquad q_1 = 1 - 4\mu_1^\delta,$$

the expression for $\Omega$ shows that, as $\varepsilon$ tends to zero, $\Omega$ will do likewise
whenever the quantities

$$(10) \qquad \frac{\lambda}{\sqrt{A}}, \qquad \frac{\kappa}{\lambda}, \qquad \frac{A\varepsilon^6}{\kappa^2}$$

tend to zero.

**[p. 18]** Now, the numbers $\kappa$ and $\lambda$ being subject only to the condition of being
positive, we may put

$$\frac{\lambda}{\sqrt{A}} = \frac{3\varepsilon^3}{\mu_1} \log \frac{E}{\varepsilon}, \qquad \frac{\kappa}{\lambda} = \left(3 \log \frac{E}{\varepsilon}\right)^{-\frac{1}{2}},$$

understanding by $E$ any fixed number that exceeds the values of $\varepsilon$ under consideration.

Then we shall have

$$\frac{A\varepsilon^6}{\kappa^2} = \mu_1^2 \left(3 \log \frac{E}{\varepsilon}\right)^{-1},$$

and quantities (10) will indeed tend to zero for $\varepsilon = 0$.

The possibility of obtaining for $\Omega$ an expression that tends to zero for $\varepsilon = 0$
having thus been proved, we may regard our proposition as proved; for the inequality

$$|\Delta| < \Omega,$$

which holds whatever $z_1$ and $z_2$ may be, and in which the right-hand side does not depend at
all on these numbers, shows not only that, under the conditions of the proposition, $\Delta$ will
tend to zero for $n = \infty$, but also that this quantity will tend to zero uniformly for all
values of $z_1$ and $z_2 > z_1$.

**9.** It is important to make a few remarks concerning the order of $\Omega$ under the
assumptions we have made regarding the numbers $\kappa, \lambda, \tau,$ and $\tau_1$.

By virtue of these assumptions, one finds

$$\Omega = \frac{24}{\sqrt{2\pi}} \frac{\varepsilon^3}{\mu_1} \log \frac{E}{\varepsilon} + \frac{6}{\pi}\left(\frac{2}{q}\right)^{\frac{2+\delta}{2}} \varepsilon^{3\delta} + \frac{1}{\sqrt{\pi}} \frac{\varepsilon^3}{E^3} \left(3 \log \frac{E}{\varepsilon}\right)^{-\frac{1}{2}} + \frac{2}{\pi} \frac{\varepsilon^3}{E^3} \left(3 \log \frac{E}{\varepsilon}\right)^{-1} + \Omega',$$

where $\Omega'$ is a quantity of the order of

$$\varepsilon^6 \left(\log \frac{E}{\varepsilon}\right)^2.$$

One sees [Translator's note: printed *Ou voit* for *On voit*] therefore that if $\delta < 1$,
$\Omega$ is of the order of $\varepsilon^{3\delta}$, and if $\delta = 1$, $\Omega$ is of the order
of

$$\varepsilon^3 \log \frac{E}{\varepsilon}.$$

As for the order of $\varepsilon$, it will depend in general on the choice of $\delta$, but in all
cases it will be at most equal to that of $n^{-\frac{1}{6}}$.

To establish this last point, one need only remark that by virtue of the lemma (special case)

**[p. 19]**

$$\left(\frac{a_1 + a_2 + \ldots + a_n}{n}\right)^{2+\delta} < \left(\frac{d_1 + d_2 + \ldots + d_n}{n}\right)^2,$$

and consequently

$$A^{2+\delta} < D^2 n^\delta,$$

which gives

$$\varepsilon^3 > \frac{1}{\sqrt{n}}.$$

From this one sees that the order of our expression for $\Omega$ can never surpass that of

$$\frac{\log n}{\sqrt{n}}.$$

However, it can attain it, which will occur under the assumption $\delta = 1$ if the quantities

$$d_1, \quad d_2, \quad d_3, \quad \ldots,$$

corresponding to this value of $\delta$, all remain below a certain bound and if, at the same
time, the quantity

$$\frac{a_1 + a_2 + \ldots + a_n}{n},$$

however large $n$ may be, cannot become smaller than a fixed positive number.

In all cases, the order of the expression above for $\Omega$ will depend on the choice of the
number $\delta$. This choice is, within certain limits, at our disposal and, in each particular
case, one may settle on a value of $\delta$ that is the most advantageous, that is to say, one
that leads to the highest order for $\Omega$. But it is impossible to give any somewhat precise
general indications in this regard.

Suppose, for example, that the condition of the theorem is fulfilled for $\delta = 1$, or even for
values of [Translator's note: printed *dé* for *de*] $\delta$ greater than $1$.

Then one may take for $\delta$, in the preceding formulas, any positive value not exceeding $1$.
Yet, without assuming anything further, one cannot decide which of these values is the most
advantageous.

In the case we just pointed out, it was $1$; but it is not always so, and in certain cases it may
be a value smaller than $1$.

To show this, let us point out an example.

Let, for every value of the positive integer $m$,

$$-m^{\frac{2}{5}}, \qquad -m^{-\frac{2}{5}}, \qquad 0, \qquad m^{-\frac{2}{5}}, \qquad m^{\frac{2}{5}}$$

be the possible values of $x_m$, and

**[p. 20]**

$$\frac{1}{4}\frac{1}{m^2}, \qquad \frac{1}{4}, \qquad \frac{1}{2}\left(1 - \frac{1}{m^2}\right), \qquad \frac{1}{4}, \qquad \frac{1}{4}\frac{1}{m^2}$$

the probabilities of these values.

We shall have

$$a_m = \frac{1}{2} m^{-\frac{6}{5}} + \frac{1}{2} m^{-\frac{4}{5}}, \qquad d_m = \frac{1}{2} m^{\frac{2(\delta - 3)}{5}} + \frac{1}{2} m^{-\frac{2(\delta + 2)}{5}}.$$

From this one sees that, as $n$ increases indefinitely, $A$ will be an infinitely large quantity of
the order of $n^{\frac{1}{5}}$. As for $D$, it will be an infinitely large quantity

$$\begin{aligned}
\text{of the order of } &\quad n^{\frac{1 - 2\delta}{5}}, &&\qquad \text{if } \delta < \frac{1}{2}, \\
\text{of the order of } &\quad \log n, &&\qquad \text{if } \delta = \frac{1}{2}, \\
\text{of the order of } &\quad n^{\frac{2\delta - 1}{5}}, &&\qquad \text{if } \delta > \frac{1}{2}.
\end{aligned}$$

Consequently, the quantity

$$\frac{D}{\sqrt{A^{2+\delta}}} = \varepsilon^{3\delta}$$

$$\begin{aligned}
\text{will be of the order of } &\quad n^{-\frac{\delta}{2}}, &&\qquad \text{if } \delta < \frac{1}{2}, \\
\text{will be of the order of } &\quad n^{-\frac{1}{4}} \log n, &&\qquad \text{if } \delta = \frac{1}{2}, \\
\text{will be of the order of } &\quad n^{-\frac{4 - 3\delta}{10}}, &&\qquad \text{if } \delta > \frac{1}{2}.
\end{aligned}$$

Therefore the condition of the proposition will be fulfilled for all values of $\delta$ smaller
than $\frac{4}{3}$. However, it is not $1$ at all, but $\frac{1}{2}$, that will be the most
advantageous value.

Let us remark that one may even encounter cases where there is no fixed value of $\delta$ that can
be called the most advantageous, and that, in this sort of investigation, one may be obliged to
consider values of $\delta$ that depend on the number $n$.

**10.** We shall now apply our proposition to a few important special cases.

In the first place, let us consider the case where

$$x_1, \quad x_2, \quad x_3, \quad \ldots$$

are values of one and the same variable $x$, values that it takes in various trials taking place
under the same conditions.

**[p. 21]** Then we shall have

$$\begin{aligned}
\alpha_1 &= \alpha_2 = \alpha_3 = \ldots = \alpha, \\
a_1 &= a_2 = a_3 = \ldots = a, \\
d_1 &= d_2 = d_3 = \ldots = d,
\end{aligned}$$

$\alpha, a, d$ being the mathematical expectations respectively of

$$x, \qquad (x - \alpha)^2, \qquad |x - \alpha|^{2+\delta},$$

and we shall have

$$\frac{(d_1 + d_2 + \ldots + d_n)^2}{(a_1 + a_2 + \ldots + a_n)^{2+\delta}} = \frac{d^2}{a^{2+\delta}}\, n^{-\delta}.$$

One sees therefore that the condition of the proposition will be fulfilled, whatever the number
$\delta$ may be, provided that the corresponding quantity $d$ exists.

Consequently we arrive at this proposition:

*Denoting by $\alpha$ the mathematical expectation of $x$, by $a$ that of $(x - \alpha)^2$, and by
$z_1$ and $z_2 > z_1$ any two given numbers, the probability that the arithmetic mean of the
values of $x$ in $n$ trials lies between the limits*

$$\alpha + z_1\sqrt{\frac{2a}{n}} \qquad \text{and} \qquad \alpha + z_2\sqrt{\frac{2a}{n}}$$

*will tend, for $n = \infty$, uniformly toward*

$$\frac{1}{\sqrt{\pi}} \int_{z_1}^{z_2} e^{-z^2}\,dz,$$

*whenever it is possible to assign a positive value of $\delta$, however small, for which the
mathematical expectation of the quantity $|x - \alpha|^{2+\delta}$ exists.*

**11.** Now we shall consider the case where the mathematical expectations of the quantities

$$|x_1 - \alpha_1|^m, \qquad |x_2 - \alpha_2|^m, \qquad |x_3 - \alpha_3|^m, \qquad \ldots,$$

exist, however large the positive number $m$ may be, and where, for any given value of $m$, these
expectations do not exceed a certain bound (which may, however, depend on the number $m$).

In this case, which is that of Chebyshev's theorem, our general proposition leads to this one:

**[p. 22]** *If, for every given value of the positive number $m$, the mathematical expectations
of the quantities*

$$|x_1 - \alpha_1|^m, \qquad |x_2 - \alpha_2|^m, \qquad |x_3 - \alpha_3|^m, \qquad \ldots$$

*all remain below a certain bound, the probability of the inequalities*

$$z_1 < \frac{x_1 - \alpha_1 + x_2 - \alpha_2 + \ldots + x_n - \alpha_n}{\sqrt{2(a_1 + a_2 + \ldots + a_n)}} < z_2,$$

*whatever the given numbers $z_1$ and $z_2 > z_1$ may be, will tend, for $n = \infty$, toward the
limit*

$$\frac{1}{\sqrt{\pi}} \int_{z_1}^{z_2} e^{-z^2}\,dz,$$

*and this uniformly, whenever it is possible to assign a fixed positive number $\beta$, however
small, such that the quantity*

$$\frac{n^\beta}{a_1 + a_2 + \ldots + a_n}$$

*tends to zero as $n$ increases indefinitely.*

To establish this theorem, in which one must obviously assume $\beta < 1$, one need only take

$$\delta = \frac{2(1 - \beta)}{\beta}.$$

Then, if one denotes the upper bound of the quantities

$$d_1, \quad d_2, \quad d_3, \quad \ldots$$

by $L$, one will have

$$\frac{(d_1 + d_2 + \ldots + d_n)^2}{(a_1 + a_2 + \ldots + a_n)^{2+\delta}} < L^2 \left(\frac{n^\beta}{a_1 + a_2 + \ldots + a_n}\right)^{\frac{2}{\beta}},$$

which shows that, under the hypotheses of the theorem under consideration, the condition of our
general proposition will be fulfilled.

The first of the two conditions of the theorem, that which concerns the mathematical expectations
of the quantities

$$|x_1 - \alpha_1|^m, \qquad |x_2 - \alpha_2|^m, \qquad |x_3 - \alpha_3|^m, \qquad \ldots,$$

was indicated by Chebyshev himself. As for the second, which concerns the quantities $a_i$, it is
not found in the statement that the great geometer gave to the theorem.

**[p. 23]** The necessity of a supplementary condition of this kind was pointed out by M. Markov.
But the condition we have stated here is more general than that of M. Markov, which consists in
requiring that the quantity

$$\frac{n}{a_1 + a_2 + \ldots + a_n}$$

have an upper bound.

M. Nekrasov, in the work he has just published on the probabilities of sums $^1$), asserts that
M. Markov's supplementary condition can be replaced by the still more general one requiring only
that the quantity

$$a_1 + a_2 + \ldots + a_n,$$

as $n$ increases indefinitely, grow beyond all bounds.

As we shall see in the next section, in certain cases this condition does indeed become
sufficient. But in general it does not suffice, as can be seen by examples, as has already been
remarked by M. Markov.

**12.** Let us return to our general proposition.

The condition of this proposition, as one sees immediately, requires that the series

$$a_1 + a_2 + a_3 + \ldots$$

be divergent, but in general it imposes no restriction on this divergence.

It is therefore natural to ask whether there exist cases where the said divergence, by itself,
becomes a sufficient condition.

Such cases are indeed possible, and to give an example of one, we shall consider the case of
Poisson's theorem concerning the law of large numbers.

Suppose therefore that, for each of the variables $x_i$, the possible values are $0$ and $1$.

Denoting the probability of the equality $x_i = 1$ by $p_i$, and consequently that of the equality
$x_i = 0$ by $1 - p_i$, we shall have

$$\alpha_i = p_i, \qquad a_i = p_i(1 - p_i), \qquad d_i = p_i(1 - p_i)^{2+\delta} + (1 - p_i)p_i^{2+\delta}.$$

From this follows

$$d_i < p_i(1 - p_i)^2 + (1 - p_i)p_i^2 = a_i$$

and consequently,

> $^1$) П. А. Некрасовъ. *Новыя основанія ученія о вѣроятностяхъ суммъ и среднихъ величинъ.*
> Москва, 1901 (отдѣльный оттискъ изъ *Математическаго Сборника*, т. XXI–XXII), стр. 292, 293.
> [P. A. Nekrasov, *New foundations of the theory of probabilities of sums and mean values*,
> Moscow, 1901 (offprint from *Matematicheskii Sbornik*, vols. XXI–XXII), pp. 292, 293.]

**[p. 24]**

$$\frac{(d_1 + d_2 + \ldots + d_n)^2}{(a_1 + a_2 + \ldots + a_n)^{2+\delta}} < \frac{1}{(a_1 + a_2 + \ldots + a_n)^\delta}.$$

[Translator's note: In the original, the opening parenthesis of $(a_1 + a_2 + \ldots + a_n)^{2+\delta}$
in the denominator is omitted by a typographical error.]

Therefore, in the case considered, the condition of our proposition will be satisfied whenever the
series

$$a_1 + a_2 + a_3 + \ldots$$

is divergent, whatever the nature of its divergence may be.

We can therefore state the following theorem:

*Consider an event whose probabilities, for the various trials, have values*

$$p_1, \quad p_2, \quad p_3, \quad \ldots$$

*fixed in advance, and denote by $m$ the number of its occurrences in $n$ trials. This being set,
whenever the series*

$$p_1(1 - p_1) + p_2(1 - p_2) + p_3(1 - p_3) + \ldots$$

*is divergent, the probability $P$ of the inequalities*

$$z_1 < \frac{m - (p_1 + p_2 + \ldots + p_n)}{\sqrt{2p_1(1 - p_1) + \ldots + 2p_n(1 - p_n)}} < z_2,$$

*$z_1$ and $z_2 > z_1$ being any given numbers, will tend, for $n = \infty$, toward the limit*

$$\frac{1}{\sqrt{\pi}} \int_{z_1}^{z_2} e^{-z^2}\,dz,$$

*and this uniformly for all values of $z_1$ and $z_2$.*

Let us add that the order of the difference

$$P - \frac{1}{\sqrt{\pi}} \int_{z_1}^{z_2} e^{-z^2}\,dz,$$

whatever $z_1$ and $z_2$ may be, will not be lower than that of the quantity

$$\frac{\log\,[p_1(1 - p_1) + \ldots + p_n(1 - p_n)]}{\sqrt{p_1(1 - p_1) + \ldots + p_n(1 - p_n)}}.$$
