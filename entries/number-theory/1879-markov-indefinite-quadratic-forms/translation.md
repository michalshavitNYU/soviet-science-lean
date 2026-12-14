<!-- AI-drafted translation from the French; equation and footnote numbers follow the original. -->

*Translated from the French original in* Mathematische Annalen *15 (1879), 381–406, read from the
page images of the Göttingen Digitization Centre (GDZ) scan
([PPN235181684_0015](https://gdz.sub.uni-goettingen.de/id/PPN235181684_0015), pages 2–27 of the
PDF). Draft translation by Gemini (AI), not yet checked by a second reader. Page numbers of the
original print are marked in brackets `[p. 381]`–`[p. 406]`. Apparent misprints are kept as
printed and flagged in [square-bracketed translator's notes].*

[p. 381]

# On Indefinite Binary Quadratic Forms

By **A. Markoff** in St. Petersburg.

In the memoir *"Sur les formes quadratiques"* by MM. A. Korkine and G. Zolotareff (\*), it was
mentioned that the exact bound [*limite précise*] of the minima for the set of binary forms

$$f = a x^2 + 2 b x y + c y^2,$$

whose determinant $b^2 - a c = D$ is positive, is equal to $\sqrt{\frac{4}{5} D}$. This quantity is
the minimum of the forms equivalent to

$$f_0 = \sqrt{\frac{4}{5} D}\,(x^2 - x y - y^2);$$

for all other forms $f$, the exact bound of their minima is

$$\sqrt{\frac{1}{2} D}.$$

The proof of these theorems having been communicated to me by M. A. Korkine, together with the form

$$f_1 = \sqrt{\frac{1}{2} D}\,(x^2 - 2 x y - y^2)$$

whose equivalents have $\sqrt{\frac{1}{2} D}$ as their minimum, I first set out to find the
quantity which must replace $\sqrt{\frac{1}{2} D}$ for all forms not equivalent to $f_0$ and $f_1$.
It follows from my researches that this quantity $\sqrt{\frac{100}{221} D}$ is the minimum of the
forms equivalent to

$$f_2 = \sqrt{\frac{4 D}{221}}\,(5 x^2 - 11 x y - 5 y^2).$$

So as not to dwell on particular cases, let us address the general questions and set out to find the
forms $f$ whose values cannot be less than $l \sqrt{D}$. We shall prove that for

---

(\*) *Mathematische Annalen*, Vol. VI, p. 366.

[p. 382]

$l > \frac{2}{3}$, the number of different classes of such forms $f$ is always finite, the
determinant $D$ and the coefficient $l$ being given.

This number grows indefinitely as $l$ approaches $\frac{2}{3}$ more and more closely.

As for the forms satisfying our condition for $l > \frac{2}{3}$, each of them becomes equal
(numerically) to its minimum for some finite values of $x$ and $y$, and the ratios among its
coefficients are rational numbers. It follows from this that if the numbers
$\frac{b}{a}, \frac{c}{a}$ are irrational, the difference

$$(f) - \frac{2}{3}\sqrt{D},$$

$(f)$ being the numerical value of $f$ (\*), can be made negative, or, if it is always positive,
among its values one will find ones as small as one wishes.

We shall also see that there exist an infinite number of forms pairwise non-equivalent of the same
determinant $D$, whose minimum is for all of them the same quantity $\frac{2}{3}\sqrt{D}$. As an
example may serve the form

$$\frac{2}{3}\sqrt{D}\,(x^2 - \sqrt{5}\,x y - y^2).$$

---

Before beginning the proof of the aforementioned theorems, let us make some remarks on the
transformation of forms.

Let

$$\varphi_0 = (a_0, b_0, c_0) = a_0 x_0^2 + 2 b_0 x_0 y_0 + c_0 y_0^2 \tag{1}$$

be a given form of positive determinant.

The corresponding equation

$$a_0 \xi^2 + 2 b_0 \xi + c_0 = 0 \tag{2}$$

has two real roots.

Let us expand one of them, $\xi_0$, in a continued fraction, so that

$$\pm \xi_0 = \alpha_0 + \cfrac{1}{\alpha_1 + \cfrac{1}{\alpha_2 + \ddots + \cfrac{1}{\alpha_{n-1} + \cfrac{1}{\xi_n}}}}, \tag{3}$$

$\alpha_0, \alpha_1, \alpha_2, \ldots, \alpha_{n-1}$ being positive integers ($\alpha_0$ may be
equal to zero).

---

(\*) In what follows we shall in general represent the absolute value of any quantity $A$ by $(A)$.

[p. 383]

The quantity $\xi_n$ is a root of the equation

$$a_n \xi^2 + 2 b_n \xi + c_n = 0, \tag{4}$$

which is obtained in the known manner.

Since the determinant $D = b_0^2 - a_0 c_0$ is positive, the roots of equation (2) are distinct,
and whatever their difference, one can always give $n$ a sufficiently large value so that
equation (4) has a single positive root.

In this case $a_n$ and $c_n$ will have opposite signs.

Let us consider the substitutions

$$\begin{cases}
x_0 = \pm(\alpha_0 x_1 + y_1), & y_0 = x_1, \\
x_1 = \alpha_1 x_2 + y_2, & y_1 = x_2, \\
x_2 = \alpha_2 x_3 + y_3, & y_2 = x_3, \\
\qquad \cdots \cdots \cdots & \cdots \cdots \\
x_{n-2} = \alpha_{n-2} x_{n-1} + y_{n-1}, & y_{n-2} = x_{n-1}, \\
x_{n-1} = \alpha_{n-1} x_n + y_n, & y_{n-1} = x_n,
\end{cases} \tag{5}$$

which correspond to the continued fraction $\xi_0$; the form $(a_0, b_0, c_0)$ will transform into

$$(a_n, b_n, c_n) = a_n x_n^2 + 2 b_n x_n y_n + c_n y_n^2,$$

where $a_n, b_n, c_n$ are the same as in equation (4). Thus every form $(a_0, b_0, c_0)$ can be
transformed into another $(a_n, b_n, c_n)$ in which $a_n$ and $c_n$ have opposite signs.

Let $h$ be the greatest integer contained in the absolute value of the negative root of
equation (4). By setting

$$x_n = X - h Y, \qquad y_n = Y,$$

the form $(a_n, b_n, c_n)$ changes into another,

$$(A, B, C) = A X^2 + 2 B X Y + C Y^2. \tag{6}$$

The positive root of the corresponding equation

$$A \xi^2 + 2 B \xi + C = 0$$

will be greater than unity and the numerical value of the negative root is less than unity.

Let us suppose then that the roots of equation

$$a_0 \xi^2 + 2 b_0 \xi + c_0 = 0 \tag{2}$$

satisfy this latter condition; for in the contrary case one can replace the form $(a_0, b_0, c_0)$
by its equivalent $(A, B, C)$.

[p. 384]

Let

$$\xi_0 = \alpha_0 + \cfrac{1}{\alpha_1 + \cfrac{1}{\alpha_2 + \ddots + \cfrac{1}{\alpha_{n-1} + \cfrac{1}{\xi_n}}}} \tag{7}$$

be the positive root of equation (2) and

$$-\frac{1}{\eta_0} = -\cfrac{1}{\alpha_{-1} + \cfrac{1}{\alpha_{-2} + \ddots + \cfrac{1}{\alpha_{-m} + \cfrac{1}{\eta_{-m}}}}} \tag{8}$$

be the negative root of the same equation.

The substitutions

$$\begin{cases}
x_0 = \alpha_0 x_1 + y_1, & y_0 = x_1, \\
x_1 = \alpha_1 x_2 + y_2, & y_1 = x_2, \\
x_2 = \alpha_2 x_3 + y_3, & y_2 = x_3, \\
\qquad \cdots \cdots \cdots & \cdots \cdots \\
x_{n-1} = \alpha_{n-1} x_n + y_n, & y_{n-1} = x_n,
\end{cases} \tag{9}$$

give the series of transformed forms

$$(a_1, b_1, c_1), \quad (a_2, b_2, c_2), \quad \ldots, \quad (a_n, b_n, c_n).$$

Denoting by $\frac{-1}{\eta_n}$ the negative root of the equation

$$a_n \xi^2 + 2 b_n \xi + c_n = 0, \tag{10}$$

it is clear that we shall have

$$\eta_n = \alpha_{n-1} + \cfrac{1}{\alpha_{n-2} + \ddots + \cfrac{1}{\alpha_0 + \cfrac{1}{\eta_0}}}, \tag{11}$$

and $\xi_n$ will be the positive root of the same equation.

The substitutions

$$\begin{cases}
x_0 = y_{-1}, & y_0 = -\alpha_{-1} y_{-1} + x_{-1}, \\
x_{-1} = y_{-2}, & y_{-1} = -\alpha_{-2} y_{-2} + x_{-2}, \\
\qquad \cdots \cdots & \cdots \cdots \cdots \cdots \\
x_{-m+1} = y_{-m}, & y_{-m+1} = -\alpha_{-m} y_{-m} + x_{-m}
\end{cases} \tag{12}$$

give the series of transformed forms

$$(a_{-1}, b_{-1}, c_{-1}), \quad (a_{-2}, b_{-2}, c_{-2}), \quad \ldots, \quad (a_{-m}, b_{-m}, c_{-m}).$$

[p. 385]

In this case the negative root of the equation

$$a_{-m} \xi^2 + 2 b_{-m} \xi + c_{-m} = 0 \tag{13}$$

is equal to $\frac{-1}{\eta_{-m}}$, and the positive root of the same equation, being denoted by
$\xi_{-m}$, gives the expansion

$$\xi_{-m} = \alpha_{-m} + \cfrac{1}{\alpha_{-m+1} + \ddots + \cfrac{1}{\alpha_{-1} + \cfrac{1}{\xi_0}}}. \tag{14}$$

Let us remark finally that the substitutions (9) and (12) can in general be represented by the
formulas

$$\begin{cases}
x_\mu = \alpha_\mu x_{\mu+1} + y_{\mu+1}, \\
y_\mu = x_{\mu+1},
\end{cases} \tag{15}$$

$\mu$ being any integer, positive or negative.

Hence if we consider any form $(a_\kappa, b_\kappa, c_\kappa)$ of the series

$$\cdots, (a_{-2}, b_{-2}, c_{-2}), (a_{-1}, b_{-1}, c_{-1}), (a_0, b_0, c_0), (a_1, b_1, c_1), (a_2, b_2, c_2), \cdots \tag{F}$$

which arises from the form $(a_0, b_0, c_0)$ by the transformations (15), the positive root of the
equation

$$a_\kappa \xi^2 + 2 b_\kappa \xi + c_\kappa = 0$$

is equal to

$$\alpha_\kappa + \cfrac{1}{\alpha_{\kappa+1} + \cfrac{1}{\alpha_{\kappa+2} + \ddots}}$$

and the negative root to

$$-\cfrac{1}{\alpha_{\kappa-1} + \cfrac{1}{\alpha_{\kappa-2} + \cfrac{1}{\alpha_{\kappa-3} + \ddots}}}.$$

The difference of these roots, that is, the quantity $2 \frac{\sqrt{D}}{(a_\kappa)}$, is equal to

$$\alpha_\kappa + \cfrac{1}{\alpha_{\kappa+1} + \cfrac{1}{\alpha_{\kappa+2} + \ddots}} + \cfrac{1}{\alpha_{\kappa-1} + \cfrac{1}{\alpha_{\kappa-2} + \ddots}}.$$

It is not difficult to prove that the absolute value of $(a_0, b_0, c_0)$ cannot fall below the
smallest of the numbers

$$\cdots, (a_{-3}), (a_{-2}), (a_{-1}), (a_0), (a_1), (a_2), (a_3), \cdots$$

whose sequence must be prolonged indefinitely in both directions.

To prove this, let us remark first that among the roots

$$\cdots, \xi_{-2}, \xi_{-1}, \xi_0, \xi_1, \xi_2, \cdots$$

[p. 386]

relative to the set of forms $(F)$, there will always exist at least one which exceeds $2$, if the
form $(a_0, b_0, c_0)$ is not equivalent to

$$\sqrt{\frac{4}{5} D} \left( x - y - \cfrac{y}{1 + \cfrac{1}{1 + \cfrac{1}{1 + \ddots}}} \right) \left( x + \cfrac{y}{1 + \cfrac{1}{1 + \cfrac{1}{1 + \ddots}}} \right),$$

that is, to the form

$$\sqrt{\frac{4}{5} D}\,(x^2 - x y - y^2).$$

We omit this form because one easily sees that its minimum is $\sqrt{\frac{4}{5} D}$.

All the forms $(F)$ are equivalent to one another, and each of them transforms into the others by
means of the aforementioned substitutions.

This being so, we may suppose

$$\xi_0 > 2.$$

We further exclude the cases $y_0 = 0$ and $a_0 = 0$; for in the case $y_0 = 0$ the absolute value
of the form $(a_0, b_0, c_0)$ cannot be less than $(a_0)$, and if $a_0 = 0$, the minimum of the
form $(a_0, b_0, c_0)$ is equal to zero.

By virtue of our notation we can write

$$\frac{\varphi_0}{a_0 y_0^2} = \frac{(a_0, b_0, c_0)}{a_0 y_0^2} = \left(\frac{x_0}{y_0} - \xi_0\right)\left(\frac{x_0}{y_0} + \frac{1}{\eta_0}\right). \tag{16}$$

As for $\frac{x_0}{y_0}$, one can make three assumptions:

$$\frac{x_0}{y_0} = 0, \qquad \frac{x_0}{y_0} > 0, \qquad \frac{x_0}{y_0} < 0,$$

which we shall discuss separately.

(I) $\frac{x_0}{y_0} = 0$.

Noting that

$$c_0 = a_{-1},$$

our form $\varphi_0 = (a_0, b_0, c_0)$ becomes

$$a_{-1} y_0^2;$$

hence

$$(\varphi_0) \ge (a_{-1}).$$

(II) $\frac{x_0}{y_0} > 0$.

Since we have

$$\frac{x_0}{y_0} + \frac{1}{\eta_0} \ge \frac{1}{(y_0)},$$

we deduce from formula (16) that the inequality

$$(\varphi_0) \le (a_0)$$

[p. 387]

is possible only under the condition

$$\left(\frac{x_0}{y_0} - \xi_0\right) \le \frac{1}{(y_0)}.$$

Since we have supposed $\xi_0 > 2$, there will follow from the inequality

$$\left(\frac{x_0}{y_0} - \xi_0\right) \le \frac{1}{(y_0)}$$

the following one:

$$\frac{x_0}{y_0} + \frac{1}{\eta_0} \ge 2.$$

Hence, if we have

$$(\varphi_0) \le (a_0),$$

it will follow from this that

$$\left(\frac{x_0}{y_0} - \xi_0\right) \le \frac{1}{2 y_0^2}.$$

This inequality shows that the value of $\frac{x_0}{y_0}$ is equal to one of the convergent
fractions to $\xi_0$.

Setting

$$\frac{x_0}{y_0} = \alpha_0, \quad \alpha_0 + \frac{1}{\alpha_1}, \quad \alpha_0 + \cfrac{1}{\alpha_1 + \cfrac{1}{\alpha_2}}, \quad \ldots,$$

the corresponding values of the form $\varphi_0$ are

$$a_1 i^2, \quad a_2 i^2, \quad a_3 i^2, \quad \ldots,$$

$i$ being the greatest common divisor of $x_0$ and $y_0$.

Hence if $\frac{x_0}{y_0}$ is positive, the numerical value of $(a_0, b_0, c_0)$ cannot be less
than the smallest of the numbers

$$(a_0), \quad (a_1), \quad a_2), \quad (a_3), \quad \ldots$$

[Translator's note: the opening parenthesis before $a_2$ is omitted in the original print.]

(III) $\frac{x_0}{y_0} < 0$.

We conclude from formula (16) that the inequality

$$(\varphi_0) \le (a_0)$$

is possible only under the condition

$$\left(\frac{x_0}{y_0} + \frac{1}{\eta_0}\right) < \frac{1}{2 y_0^2},$$

for evidently we have

$$-\frac{x_0}{y_0} + \xi_0 > 2.$$

As for the condition

$$\left(\frac{x_0}{y_0} + \frac{1}{\eta_0}\right) < \frac{1}{2 y_0^2},$$

it follows from it that $\frac{-x_0}{y_0}$ is equal to one of the convergent fractions to
$\frac{1}{\eta_0}$.

If we attribute to $\frac{-x_0}{y_0}$ successively the values

[p. 388]

$$\frac{1}{\alpha_{-1}}, \qquad \cfrac{1}{\alpha_{-1} + \cfrac{1}{\alpha_{-2}}}, \qquad \cfrac{1}{\alpha_{-1} + \cfrac{1}{\alpha_{-2} + \cfrac{1}{\alpha_{-3}}}}, \qquad \ldots,$$

the corresponding values of $\varphi_0$ are respectively

$$c_{-1} i^2 = a_{-2} i^2, \qquad a_{-3} i^2, \qquad a_{-4} i^2, \qquad \ldots,$$

$i$ being the greatest common divisor of $x_0$ and $y_0$.

Hence in the case $\frac{x_0}{y_0} < 0$, the absolute value of $(a_0, b_0, c_0)$ cannot fall below
the smallest of the numbers

$$(a_0), \quad (a_{-2}), \quad (a_{-3}), \quad (a_{-4}), \quad \ldots$$

It follows from all that we have said that, to search for the minimum of the form
$(a_0, b_0, c_0)$, it will suffice to consider the sequence

$$\cdots, \alpha_{-2}, \alpha_{-1}, \alpha_0, \alpha_1, \alpha_2, \cdots \tag{J}$$

whose connection with the form $(a_0, b_0, c_0)$ has been explained, and to seek the minimum
[Translator's note: as printed (*le minimum $\frac{2}{L}$*); this should read the *maximum* (or
supremum) $\frac{2}{L}$, corresponding to the minimum (or infimum) $L$ of $L_\kappa$.] $\frac{2}{L}$
of the sum

$$\alpha_\kappa + \cfrac{1}{\alpha_{\kappa+1} + \cfrac{1}{\alpha_{\kappa+2} + \ddots}} + \cfrac{1}{\alpha_{\kappa-1} + \cfrac{1}{\alpha_{\kappa-2} + \ddots}} = \frac{2}{L_\kappa}. \tag{17}$$

The minimum of $(a_0, b_0, c_0)$ is equal to $L \sqrt{D}$, and to each value of the index $\kappa$
corresponds a value of the form $(a_0, b_0, c_0)$

$$a_\kappa = L_\kappa \sqrt{D}.$$

[Translator's note: strictly $(a_\kappa) = L_\kappa \sqrt{D}$, since $a_\kappa$ alternates in
sign.]

Since the series $(F)$ is completely determined by the sequence $(J)$, we shall discuss in what
follows only the sequence $(J)$ and formula (17) which corresponds to it.

Let us remark further that if the coefficients $a'$ and $c'$ of any form

$$(a', b', c') = a' x'^2 + 2 b' x' y' + c' y'^2$$

have opposite signs and the positive root $\xi'$ of the corresponding equation

$$a' \xi^2 + 2 b' \xi + c' = 0$$

exceeds unity while the absolute value $\frac{1}{\eta'}$ of the negative root is less than unity
(\*), the forms $(a', b', c')$ and $(a_0, b_0, c_0)$ are equivalent to one another only under the
conditions expressed by the equations

---

(\*) Any form $(a', b', c')$ satisfying these conditions we shall call *reduced* [*réduite*].

[p. 389]

$$\xi' = \alpha_\kappa + \cfrac{1}{\alpha_{\kappa+1} + \cfrac{1}{\alpha_{\kappa+2} + \ddots}},$$
$$\eta' = \alpha_{\kappa-1} + \cfrac{1}{\alpha_{\kappa-2} + \cfrac{1}{\alpha_{\kappa-3} + \ddots}},$$

or by the following ones:

$$\xi' = \alpha_{\kappa-1} + \cfrac{1}{\alpha_{\kappa-2} + \cfrac{1}{\alpha_{\kappa-3} + \ddots}},$$
$$\eta' = \alpha_\kappa + \cfrac{1}{\alpha_{\kappa+1} + \cfrac{1}{\alpha_{\kappa+2} + \ddots}},$$

$\kappa$ being some index.

Indeed, let

$$\begin{aligned}
x &= \alpha x' + \beta y', \\
y &= \gamma x' + \delta y'
\end{aligned}$$

be the substitution by which the form $(a_0, b_0, c_0)$ can be transformed into $(a', b', c')$;
$\alpha, \beta, \gamma, \delta$ are integers and satisfy the condition

$$\alpha \delta - \beta \gamma = \pm 1,$$

which expresses the equivalence of the forms $(a_0, b_0, c_0)$ and $(a', b', c')$.

We shall consequently have

$$\frac{x}{y} = \frac{\alpha \frac{x'}{y'} + \beta'}{\gamma \frac{x'}{y'} + \delta'}$$

[Translator's note: the original prints $\beta', \delta'$ with primes instead of $\beta, \delta$.]

and

$$\pm \frac{x}{y} = \frac{(\alpha) \cdot \frac{\pm x'}{y'} + (\beta)}{(\gamma) \cdot \frac{\pm x'}{y'} + (\delta)}, \tag{18}$$

the $\pm$ signs in the first and second members of this equation being suitably chosen.

Expanding $\left(\frac{\alpha}{\gamma}\right)$ and $\left(\frac{\beta}{\delta}\right)$ in
continued fractions, it follows from the condition

$$\alpha \delta - \beta \gamma = \pm 1$$

that we shall find

$$\left(\frac{\beta}{\delta}\right) = \varepsilon_0 + \cfrac{1}{\varepsilon_1 + \ddots + \cfrac{1}{\varepsilon_{h-1} + \cfrac{1}{\varepsilon_h}}}$$

and

[p. 390]

$$\left(\frac{\alpha}{\gamma}\right) = \varepsilon_0 + \cfrac{1}{\varepsilon_1 + \ddots + \cfrac{1}{\varepsilon_{h-1}}},$$

$\varepsilon_0, \varepsilon_1, \ldots, \varepsilon_{h-1}, \varepsilon_h$ being positive integers
($\varepsilon_0$ and $\varepsilon_h$ may be equal to zero (\*)).

By means of these expansions, formula (18) can be replaced by the following:

$$\pm \frac{x}{y} = \varepsilon_0 + \cfrac{1}{\varepsilon_1 + \ddots + \cfrac{1}{\varepsilon_{h-1} + \cfrac{1}{\varepsilon_h \pm \frac{x'}{y'}}}}. \tag{19}$$

As for the values of $\varepsilon_0$ and $\varepsilon_h$, one can make four assumptions:

1) $\varepsilon_0 > 0, \varepsilon_h = 0$; 2) $\varepsilon_0 = 0, \varepsilon_h = 0$;
3) $\varepsilon_0 > 0, \varepsilon_h > 0$; 4) $\varepsilon_0 = 0, \varepsilon_h > 0$.

Let us discuss these cases separately.

1) $\varepsilon_0 > 0, \varepsilon_h = 0$.

By combining in various ways the roots of the equations

$$\begin{aligned}
a_0 \xi^2 + 2 b_0 \xi + c_0 &= 0, \\
a' \xi'^2 + 2 b' \xi' + c' &= 0
\end{aligned}$$

[Translator's note: the second equation prints $a' \xi'^2 + 2 b' \xi + c' = 0$ without the prime
on the linear $\xi$.]

to substitute in place of $\frac{x}{y}$ and $\frac{x'}{y'}$ in formula (19), and suitably choosing
the $\pm$ signs in the two members of this formula, one will easily see that with the conditions

$$\xi_0 > 1, \qquad \eta_0 > 1, \qquad \xi' > 1, \qquad \eta' > 1,$$

only the combination

$$\xi_0 = \varepsilon_0 + \cfrac{1}{\varepsilon_1 + \cfrac{1}{\varepsilon_2 + \ddots + \cfrac{1}{\varepsilon_{h-1} + \cfrac{1}{\xi'}}}}, \qquad
-\frac{1}{\eta_0} = \varepsilon_0 + \cfrac{1}{\varepsilon_1 + \cfrac{1}{\varepsilon_2 + \ddots + \cfrac{1}{\varepsilon_{h-1} - \eta'}}}$$

is compatible [*compertible*, sic].

Consequently

$$\eta' = \varepsilon_{h-1} + \cfrac{1}{\varepsilon_{h-2} + \ddots + \cfrac{1}{\varepsilon_0 + \cfrac{1}{\eta_0}}}.$$

If we compare these formulas with equations (7) and (8), we shall have

---

(\*) In the case $\varepsilon_h = 0$ we shall have [*an aura*, sic]
$$\left(\frac{\beta}{\delta}\right) = \varepsilon_0 + \cfrac{1}{\varepsilon_1 + \ddots + \cfrac{1}{\varepsilon_{h-2}}}.$$

[p. 391]

$$\varepsilon_0 = \alpha_0, \quad \varepsilon_1 = \alpha_1, \quad \ldots, \quad \varepsilon_{h-1} = \alpha_{h-1},$$
$$\xi' = \alpha_h + \cfrac{1}{\alpha_{h+1} + \cfrac{1}{\alpha_{h+2} + \ddots}}, \qquad \eta' = \alpha_{h-1} + \cfrac{1}{\alpha_{h-2} + \ddots}.$$

2) $\varepsilon_0 = 0, \varepsilon_h = 0$.

In the same manner as in the preceding case, we shall have

$$-\xi_0 = \cfrac{1}{\varepsilon_1 + \cfrac{1}{\varepsilon_2 + \ddots + \cfrac{1}{\varepsilon_{h-1} - \eta'}}}, \qquad
\eta_0 = \varepsilon_1 + \cfrac{1}{\varepsilon_2 + \ddots + \cfrac{1}{\varepsilon_{h-1} + \cfrac{1}{\xi'}}},$$
$$\eta' = \varepsilon_{h-1} + \cfrac{1}{\varepsilon_{h-2} + \ddots + \cfrac{1}{\varepsilon_1 + \cfrac{1}{\xi_0}}},$$
$$\varepsilon_1 = \alpha_{-1}, \quad \varepsilon_2 = \alpha_{-2}, \quad \ldots, \quad \varepsilon_{h-1} = \alpha_{-(h-1)},$$
$$\xi' = \alpha_{-h} + \cfrac{1}{\alpha_{-h-1} + \cfrac{1}{\alpha_{-h-2} + \ddots}}, \qquad \eta' = \alpha_{-h+1} + \cfrac{1}{\alpha_{-h+2} + \cfrac{1}{\alpha_{-h+3} + \ddots}}.$$

3) $\varepsilon_0 > 0, \varepsilon_h > 0$.

We shall have

$$\xi_0 = \varepsilon_0 + \cfrac{1}{\varepsilon_1 + \ddots + \cfrac{1}{\varepsilon_h + \cfrac{1}{\eta'}}}, \qquad
-\frac{1}{\eta_0} = \varepsilon_0 + \cfrac{1}{\varepsilon_1 + \ddots + \cfrac{1}{\varepsilon_h - \xi'}},$$
$$\xi' = \varepsilon_h + \cfrac{1}{\varepsilon_{h-1} + \ddots + \cfrac{1}{\varepsilon_0 + \cfrac{1}{\eta_0}}},$$
$$\varepsilon_0 = \alpha_0, \quad \varepsilon_1 = \alpha_1, \quad \ldots, \quad \varepsilon_h = \alpha_h,$$
$$\xi' = \alpha_h + \cfrac{1}{\alpha_{h-1} + \cfrac{1}{\alpha_{h-2} + \ddots}}, \qquad \eta' = \alpha_{h+1} + \cfrac{1}{\alpha_{h+2} + \cfrac{1}{\alpha_{h+3} + \ddots}}.$$

4) $\varepsilon_0 = 0, \varepsilon_h > 0$.

We shall have

$$-\xi_0 = \cfrac{1}{\varepsilon_1 + \cfrac{1}{\varepsilon_2 + \ddots + \cfrac{1}{\varepsilon_h - \xi'}}}, \qquad
\eta_0 = \varepsilon_1 + \cfrac{1}{\varepsilon_2 + \ddots + \cfrac{1}{\varepsilon_h + \cfrac{1}{\eta'}}},$$

[p. 392]

$$\varepsilon_1 = \alpha_{-1}, \quad \varepsilon_2 = \alpha_{-2}, \quad \ldots, \quad \varepsilon_h = \alpha_{-h},$$
$$\xi' = \alpha_{-h} + \cfrac{1}{\alpha_{-h+1} + \cfrac{1}{\alpha_{-h+2} + \ddots}}, \qquad \eta' = \alpha_{-h-1} + \cfrac{1}{\alpha_{-h-2} + \cfrac{1}{\alpha_{-h-3} + \ddots}}.$$

The stated proposition is therefore proved.

Now let us set out to find the composition of the sequence $(J)$ under the condition of having
for all indices $\kappa$

$$L_\kappa \ge \frac{2}{3}. \tag{20}$$

Let us remark first that this sequence will contain only the numbers $1$ and $2$; larger numbers
cannot appear among its elements; for supposing

$$\alpha_\kappa \ge 3,$$

formula (17) gives

$$\frac{2}{L_\kappa} > 3 \quad \text{and} \quad L_\kappa < \frac{2}{3}.$$

Next one easily sees that $1$s and $2$s cannot appear isolated; for if we have

$$\alpha_{\kappa-1} = 1, \quad \alpha_\kappa = 2, \quad \alpha_{\kappa+1} = 1,$$

formula (17) gives

$$L_\kappa < \frac{2}{3}.$$

Likewise, supposing

$$\alpha_{\kappa-1} < 3, \quad \alpha_\kappa = 2, \quad \alpha_{\kappa+1} = 1, \quad \alpha_{\kappa+2} = 2,$$

we shall have

$$\frac{2}{L_\kappa} > 2 + \cfrac{1}{1 + \cfrac{1}{2}} + \frac{1}{3} = 3 \quad \text{and} \quad L_\kappa < \frac{2}{3}.$$

Now let

$$\alpha_{\kappa-1} = 2, \quad \alpha_\kappa = 2, \quad \alpha_{\kappa+1} = 1, \quad \alpha_{\kappa+2} = 1.$$

Keeping our notation, we shall have

$$\frac{2}{L_\kappa} = 2 + \cfrac{1}{1 + \cfrac{1}{1 + \cfrac{1}{\xi_{\kappa+3}}}} + \cfrac{1}{2 + \cfrac{1}{\eta_{\kappa-1}}},$$
$$\frac{2}{L_{\kappa-1}} = 2 + \cfrac{1}{2 + \cfrac{1}{1 + \cfrac{1}{1 + \cfrac{1}{\xi_{\kappa+3}}}}} + \frac{1}{\eta_{\kappa-1}}.$$

Having regard to the identity

[p. 393]

$$\cfrac{1}{2 + \cfrac{1}{g}} + \cfrac{1}{1 + \cfrac{1}{1 + \cfrac{1}{g}}} = 1,$$

one easily sees that the conditions

$$L_\kappa \ge \frac{2}{3}, \qquad L_{\kappa-1} \ge \frac{2}{3}$$

are equivalent to the following:

$$\xi_{\kappa+3} \ge \eta_{\kappa-1}, \qquad \eta_{\kappa-1} \ge 1 + \cfrac{1}{1 + \cfrac{1}{1 + \cfrac{1}{\xi_{\kappa+3}}}}. \tag{21}$$

From this one easily deduces

$$\xi_{\kappa+3} \ge 1 + \cfrac{1}{1 + \cfrac{1}{1 + \cfrac{1}{\xi_{\kappa+3}}}}, \qquad
\eta_{\kappa-1} \ge 1 + \cfrac{1}{1 + \cfrac{1}{1 + \cfrac{1}{\eta_{\kappa-1}}}}. \tag{22}$$

We shall distinguish the following two cases:

1) $\xi_{\kappa+3} = 1 + \cfrac{1}{1 + \cfrac{1}{1 + \ddots}} = \dfrac{1 + \sqrt{5}}{2}$,

2) $\xi_{\kappa+3}$ is not equal to $\dfrac{1 + \sqrt{5}}{2}$.

In the case $\xi_{\kappa+3} = \frac{1 + \sqrt{5}}{2}$, the first of the inequalities (21) gives

$$\eta_{\kappa-1} \le \frac{1 + \sqrt{5}}{2}$$

and the second

$$\eta_{\kappa-1} \ge \frac{1 + \sqrt{5}}{2};$$

hence we must have

$$\eta_{\kappa-1} = \frac{1 + \sqrt{5}}{2}.$$

In the second case, $\eta_{\kappa-1}$ is not equal to $\frac{1 + \sqrt{5}}{2}$, for if we had

$$\eta_{\kappa-1} = \frac{1 + \sqrt{5}}{2},$$

the conditions (21) would give

$$\xi_{\kappa+3} = \frac{1 + \sqrt{5}}{2}.$$

Consequently we shall have in this case

[p. 394]

$$\begin{cases}
\xi_{\kappa+3} = \underbrace{1 + \cfrac{1}{1 + \cfrac{1}{1 + \ddots + \cfrac{1}{1 + \phantom{\frac{1}{1}}}}}}_{\mu - 2} \cfrac{1}{\xi_{\kappa+\mu+1} > 2}, \\[2ex]
\eta_{\kappa-1} = \underbrace{1 + \cfrac{1}{1 + \ddots + \cfrac{1}{1 + \phantom{\frac{1}{1}}}}}_{\mu'} \cfrac{1}{\xi_{\kappa-\mu'-1} > 2}, \\[2ex]
\xi_{\kappa+1} = \underbrace{1 + \cfrac{1}{1 + \ddots + \cfrac{1}{1 + \phantom{\frac{1}{1}}}}}_{\mu} \cfrac{1}{\xi_{\kappa+\mu+1} > 2},
\end{cases} \tag{23 (*)}$$

[Translator's note: in the middle line of (23), the original prints $\xi_{\kappa-\mu'-1} > 2$
where $\eta_{\kappa-\mu'-1} > 2$ is intended.]

$\mu$ and $\mu'$ being finite positive integers ($\mu'$ may be equal to zero).

Moreover it follows from inequalities (22) that

$$\mu = 2 r, \qquad \mu' = 2 r', \tag{24}$$

where $r$ and $r'$ are integers.

Substituting expressions (23) into inequalities (21), one finally deduces that only the following
three assumptions can be made:

$$\begin{cases}
1) & r = r' + 1, & \xi_{\kappa+2r+1} \ge \eta_{\kappa-2r'-1}, \\
2) & r = r', & \\
3) & r = r' - 1, & \xi_{\kappa+2r+1} < \eta_{\kappa-2r'-1}.
\end{cases} \tag{25}$$

In each of these assumptions, $L_\kappa$ and $L_{\kappa-1}$ are not less than $\frac{2}{3}$.

Now let

$$r' = 0$$

and consequently

$$r = 1;$$

we obtain in this case by virtue of formulas (23)

$$\begin{cases}
\xi_{\kappa+1} = 1 + \cfrac{1}{1 + \cfrac{1}{2 + \cfrac{1}{2 + \cfrac{1}{\xi_{\kappa+5}}}}}, & \eta_{\kappa-1} = 2 + \cfrac{1}{\eta_{\kappa-2}}, \\[2ex]
\xi_{\kappa+3} = 2 + \cfrac{1}{2 + \cfrac{1}{\xi_{\kappa+5}}}, & \eta_{\kappa+3} = 1 + \cfrac{1}{1 + \cfrac{1}{2 + \cfrac{1}{2 + \cfrac{1}{\eta_{\kappa-1}}}}}.
\end{cases} \tag{26}$$

---

(\*) By formulas (23) we wish to express that in the continued-fraction expansions of
$\xi_{\kappa+3}, \eta_{\kappa-1}, \xi_{\kappa+1}$, respectively the first $\mu - 2$, $\mu'$, $\mu$
quotients are equal to unity, the following ones being greater than unity.

[p. 395]

Thus we shall have

$$\frac{2}{L_{\kappa+3}} = 2 + \cfrac{1}{2 + \cfrac{1}{\xi_{\kappa+5}}} + \cfrac{1}{1 + \cfrac{1}{1 + \cfrac{1}{2 + \cfrac{1}{2 + \cfrac{1}{\eta_{\kappa-1}}}}}}.$$

This equation, together with the identity

$$\cfrac{1}{2 + \cfrac{1}{g}} + \cfrac{1}{1 + \cfrac{1}{1 + \cfrac{1}{g}}} = 1,$$

shows that the condition

$$L_{\kappa+3} \ge \frac{2}{3}$$

under the assumption $r' = 0$ is equivalent to the following:

$$\xi_{\kappa+5} \le 2 + \cfrac{1}{2 + \cfrac{1}{\eta_{\kappa-1}}}. \tag{27}$$

Formula (27) combined with (21) and (26) gives

$$\xi_{\kappa+3} \le 2 + \cfrac{1}{2 + \cfrac{1}{2 + \cfrac{1}{\xi_{\kappa+3}}}}, \qquad
\eta_{\kappa-1} \le 2 + \cfrac{1}{2 + \cfrac{1}{2 + \cfrac{1}{\eta_{\kappa-1}}}};$$

it follows from this that one must suppose

$$\xi_{\kappa+3} = 2 + \cfrac{1}{2 + \cfrac{1}{2 + \ddots}} = 1 + \sqrt{2} = \eta_{\kappa-1},$$

or else

$$\xi_{\kappa+3} = \underbrace{2 + \cfrac{1}{2 + \ddots + \cfrac{1}{2 + \phantom{\frac{1}{1}}}}}_{2\varrho} \cfrac{1}{\xi_{\kappa+2\varrho+3} < 2},$$
$$\eta_{\kappa-1} = \underbrace{2 + \cfrac{1}{2 + \ddots + \cfrac{1}{2 + \phantom{\frac{1}{1}}}}}_{2\varrho_1} \cfrac{1}{\eta_{\kappa-2\varrho_1-1} < 2},$$

$\varrho$ and $\varrho_1$ being positive integers.

From all these considerations it follows that the sought sequence $(J)$ will present one of the
following forms:

$$\begin{aligned}
\cdots, 1, 1, 1, 1, 1, 1, 1, \cdots \tag{$J_0$} \\
\cdots, 2, 2, 2, 2, 2, 2, 2, \cdots \tag{$J_1$}
\end{aligned}$$

[p. 396]

$$\begin{aligned}
\cdots, 1, 1, 1, 2, 2, 1, 1, 1, \cdots \tag{$J_\infty$} \\
\cdots, 2, 2, 2, 1, 1, 2, 2, 2, \cdots \tag{$J^\infty$} \\
\cdots, \underbrace{1, 1, \ldots, 1}_{2 r_{-2}}, 2, 2, \underbrace{1, 1, \ldots}_{2 r_{-1}}, 2, 2, \underbrace{1, 1, \ldots, 1}_{2 r_0}, 2, 2, \underbrace{1, 1, \ldots}_{2 r_1}, 2, 2, \underbrace{1, \ldots, 1}_{2 r_2}, \cdots \tag{$J'$}
\end{aligned}$$

The number $r_\kappa$ is in general finite, $\kappa$ being finite.

We suppose moreover that for some of the indices $\kappa$, $r_\kappa$ is not equal to zero; for
setting $r_\kappa = 0$ for every index $\kappa$, one would have the series $(J_1)$ instead of
$(J')$.

The series $(J_0)$ and $(J_1)$ satisfy the condition

$$L_\kappa > \frac{2}{3}$$

for every index $\kappa$; for for the first of these series

$$\frac{2}{L_\kappa} = 1 + \cfrac{1}{1 + \cfrac{1}{1 + \ddots}} + \cfrac{1}{1 + \cfrac{1}{1 + \ddots}} = \sqrt{5},$$

and for the second

$$\frac{2}{L_\kappa} = 2 + \cfrac{1}{2 + \cfrac{1}{2 + \cfrac{1}{2 + \ddots}}} + \cfrac{1}{2 + \cfrac{1}{2 + \cfrac{1}{2 + \ddots}}} = 2\sqrt{2}.$$

The series $(J_\infty)$ and $(J^\infty)$ also satisfy the condition

$$L_\kappa \ge \frac{2}{3}$$

for every index $\kappa$.

Moreover, these latter series satisfy for a certain index $\kappa$ the condition

$$L_\kappa = \frac{2}{3},$$

for, evidently, we have

$$2 + \cfrac{1}{2 + \cfrac{1}{1 + \cfrac{1}{1 + \cfrac{1}{1 + \ddots}}}} + \cfrac{1}{1 + \cfrac{1}{1 + \cfrac{1}{1 + \ddots}}} = 3$$

and

$$2 + \cfrac{1}{1 + \cfrac{1}{1 + \cfrac{1}{2 + \cfrac{1}{2 + \ddots}}}} + \cfrac{1}{2 + \cfrac{1}{2 + \cfrac{1}{2 + \ddots}}} = 3.$$

One of the forms $(F)$ which correspond to the series $(J_\infty)$ is the following:

[p. 397]

$$\frac{2}{3} \cdot \sqrt{D} \left(x - 2 y - \cfrac{y}{1 + \cfrac{1}{1 + \cfrac{1}{1 + \ddots}}}\right) \left(x + \cfrac{y}{2 + \cfrac{1}{1 + \cfrac{1}{1 + \ddots}}}\right),$$

that is,

$$\frac{2}{3} \sqrt{D} \left(x - y \frac{3 + \sqrt{5}}{2}\right) \left(x + y \frac{2}{3 + \sqrt{5}}\right) = \frac{2}{3} \cdot \sqrt{D}\,(x^2 - \sqrt{5}\,x y - y^2).$$

Thus we have found one of the forms whose minimum is equal to $\frac{2}{3} \cdot \sqrt{D}$.

In the same manner, by means of the series $(J^\infty)$, one obtains another form:

$$\frac{2}{3} \cdot \sqrt{D} \left\{x - 2 y - \cfrac{y}{2 + \cfrac{1}{2 + \cfrac{1}{2 + \ddots}}}\right\} \left\{x + \cfrac{y}{1 + \cfrac{1}{1 + \cfrac{1}{2 + \cfrac{1}{2 + \ddots}}}}\right\}$$
$$= \frac{2}{3} \sqrt{D} \cdot \left\{x^2 - (2\sqrt{2} - 1) x y - \sqrt{2}\,y^2\right\},$$

whose minimum is also equal to $\frac{2}{3} \cdot \sqrt{D}$.

Finally, if the sought sequence $(J)$ is to present the form $(J')$, it follows from the preceding
considerations that the series of numbers

$$\cdots, r_{-3}, r_{-2}, r_{-1}, r_0, r_1, r_2, r_3, \cdots \tag{R}$$

must satisfy the following conditions:

1) The differences

$$\cdots, r_{-3} - r_{-2}, \quad r_{-2} - r_{-1}, \quad r_{-1} - r_0, \quad r_0 - r_1, \quad r_1 - r_2, \quad \cdots$$

can only have the three values $+1, 0, -1$.

2) If for an index $\lambda$ one has

$$r_\lambda - r_{\lambda+1} = +1,$$

the first of the differences

$$r_{\lambda+2} - r_{\lambda-1}, \qquad r_{\lambda+3} - r_{\lambda-2}, \qquad r_{\lambda+4} - r_{\lambda-3}, \qquad \cdots$$

which does not vanish must be *positive*.

3) If for an index $\lambda$ one has

$$r_\lambda - r_{\lambda+1} = -1,$$

the first of the differences

$$r_{\lambda+2} - r_{\lambda-1}, \qquad r_{\lambda+3} - r_{\lambda-2}, \qquad r_{\lambda+4} - r_{\lambda-3}, \qquad \cdots$$

which does not vanish must be *negative* (\*).

---

(\*) p. 394. One must not exclude the cases where $r_\lambda - r_{\lambda+1} = \pm 1$ and for all
indices $\mu > 0$, $r_{\lambda-\mu} = r_{\lambda+\mu+1}$.

[p. 398]

Suppose now that these conditions are effectively satisfied.

In this case, by virtue of all that we have said, we shall have

$$L_{\kappa-1} \ge \frac{2}{3}, \qquad L_\kappa \ge \frac{2}{3},$$

if

$$\alpha_{\kappa-1} = 2, \quad \alpha_\kappa = 2, \quad \alpha_{\kappa+1} = 1, \quad \alpha_{\kappa+2} = 1.$$

In the same manner it is easy to see that the inequalities

$$L_\kappa \ge \frac{2}{3}, \qquad L_{\kappa+1} \ge \frac{2}{3}$$

will hold if one chooses $\kappa$ so as to have

$$\alpha_{\kappa-2} = 1, \quad \alpha_{\kappa-1} = 1, \quad \alpha_\kappa = 2, \quad \alpha_{\kappa+1} = 2.$$

Consequently, the inequality

$$L_\kappa \ge \frac{2}{3}$$

is satisfied in the two following cases:

1) $\alpha_{\kappa-1} = 2, \quad \alpha_\kappa = 2, \quad \alpha_{\kappa+1} = 1$;
2) $\alpha_{\kappa-1} = 1, \quad \alpha_\kappa = 2, \quad \alpha_{\kappa+1} = 2$.

In all other cases we shall have

$$\alpha_\kappa = 1,$$

or else

$$\alpha_{\kappa-1} = 2, \quad \alpha_\kappa = 2, \quad \alpha_{\kappa+1} = 2;$$

formula (17) immediately gives in either assumption

$$\frac{2}{L_\kappa} < 2 + \frac{1}{2} + \frac{1}{2} = 3 \quad \text{and} \quad L_\kappa > \frac{2}{3}.$$

It follows from this that the conditions stated above are sufficient.

By virtue of these conditions, the difference of any two numbers of the series $(R)$ cannot exceed
unity in absolute value.

Indeed, suppose that the contrary case occurs, namely, that the series $(R)$ contains two numbers
$w$ and $w' \le w - 2$.

This being supposed, we shall find in the series $(R)$, by virtue of its first property stated
above, one of the two following combinations:

$$w, \quad \underbrace{w - 1, w - 1, \ldots}_{s}, \quad w - 2, \tag{A}$$
$$w - 2, \quad \underbrace{w - 1, w - 1, \ldots}_{s}, \quad w, \tag{A'}$$

$s$ being a positive integer.

By virtue of the second property of the series $(R)$, to the left of the combination $(A)$ must be
found the combination

[p. 399]

$$w - 2, \quad \underbrace{w - 1, w - 1, \ldots}_{s - \kappa}, \tag{B}$$

and in the same way, by virtue of the third property, to the right of the combination $(A')$ must
appear the combination

$$\underbrace{w - 1, w - 1, \ldots}_{s - \kappa}, \quad w - 2, \tag{B'}$$

$\kappa$ being a positive integer.

Thus we obtain one of the following combinations:

$$w - 2, \quad \underbrace{w - 1, w - 1, \ldots}_{s - \kappa}, \quad w, \quad \underbrace{w - 1, w - 1, \ldots}_{s}, \quad w - 2, \tag{C}$$
$$w - 2, \quad \underbrace{w - 1, w - 1, \ldots}_{s}, \quad w, \quad \underbrace{w - 1, w - 1, \ldots}_{s - \kappa}, \quad w - 2, \tag{C'}$$

of which $(C)$ is in contradiction with the third property of the series $(R)$, and $(C')$ with the
second.

If we had $s = \kappa$, the combinations $(C)$ and $(C')$ would also find themselves in
contradiction with the first.

Consequently the series $(R)$ must present one of the following forms:

$$\begin{aligned}
\cdots, r^0, r^0, r^0, r^0, r^0, r^0, r^0, \cdots \tag{$R_1$} \\
\cdots, r^0 - 1, r^0 - 1, r^0 - 1, r^0, r^0 - 1, r^0 - 1, \cdots \tag{$R_\infty$} \\
\cdots, r^0, r^0, r^0, r^0 - 1, r^0, r^0, r^0, \cdots \tag{$R^\infty$} \\
\cdots, \underbrace{r^0 - 1, \ldots, r^0 - 1}_{s_{-2}}, r^0, \underbrace{r^0 - 1, \ldots}_{s_{-1}}, r_0, \underbrace{r^0 - 1, \ldots}_{s_0}, \\
r^0, \underbrace{r^0 - 1, \ldots}_{s_1}, r^0, \underbrace{r^0 - 1, \ldots}_{s_2}, \cdots \tag{$R'$}
\end{aligned}$$

[Translator's note: in $(R')$, the second occurrence of $r^0$ is printed $r_0$ with a subscript.]

$r^0$ being the largest of the numbers of the series $(R)$.

The number $s_\kappa$ is in general finite, $\kappa$ being finite. The series $(R_1)$,
$(R_\infty)$, and $(R^\infty)$ evidently satisfy our three conditions proved for the series $(R)$.

Consequently the entire question now consists in the properties of the series

$$\cdots, s_{-3}, s_{-2}, s_{-1}, s_0, s_1, s_2, s_3, \cdots$$

It is easy to see that the values of the differences

$$\cdots, s_{-3} - s_{-2}, \quad s_{-2} - s_{-1}, \quad s_{-1} - s_0, \quad s_0 - s_1, \quad s_1 - s_2, \quad \cdots$$

are $+1, 0, -1$.

Moreover, by virtue of the second property of the series $(R')$, whenever we have

$$s_\lambda - s_{\lambda+1} = -1,$$

the first of the differences

[p. 400]

$$s_{\lambda+2} - s_{\lambda-1}, \qquad s_{\lambda+3} - s_{\lambda-2}, \qquad s_{\lambda+4} - s_{\lambda-3}, \qquad \cdots$$

which is not equal to zero must be negative.

Likewise, by virtue of the third property, the first of the differences

$$s_{\lambda+2} - s_{\lambda-1}, \qquad s_{\lambda+3} - s_{\lambda-2}, \qquad s_{\lambda+4} - s_{\lambda-3}, \qquad \cdots$$

which does not vanish is positive, if we have

$$s_\lambda - s_{\lambda+1} = +1.$$

The series $(S)$ must therefore possess the same three properties as the series $(R)$.

It is evident moreover that the series $(R')$ must possess the mentioned properties when the
series $(S)$ possesses them.

Discussing the series $(S)$ in the same manner as $(R)$, we shall see that it must present one of
the following forms:

$$\begin{aligned}
\cdots, s^0, s^0, s^0, s^0, s^0, \cdots \tag{$S_1$} \\
\cdots, s^0 - 1, s^0 - 1, s^0 - 1, s^0, s^0 - 1, s^0 - 1, s^0 - 1, \cdots \tag{$S_\infty$} \\
\cdots, s^0, s^0, s^0, s^0, s^0 - 1, s^0, s^0, s^0, s^0, \cdots \tag{$S^\infty$} \\
\underbrace{s^0 - 1, \ldots}_{t_{-2}}, s_0, \underbrace{s^0 - 1, \ldots}_{t_{-1}}, s_0, \underbrace{s^0 - 1, \ldots}_{t_0}, s^0, \underbrace{s^0 - 1, \ldots}_{t_1}, s^0, \underbrace{s^0 - 1, \ldots}_{t_2}. \tag{$S'$}
\end{aligned}$$

[Translator's note: in $(S')$, the first two occurrences of $s^0$ are printed $s_0$ with a
subscript.]

The series

$$\cdots, t_{-2}, t_{-1}, t_0, t_1, t_2, \cdots \tag{T}$$

will have the mentioned properties of the series $(R)$ and $(S)$.

One can prolong these considerations as far as one wishes, and all the series

$$R, S, T, \cdots \tag{$\Phi$}$$

which will be obtained in this manner must possess the mentioned properties.

Furthermore, if one of the series $(\Phi)$ has these three properties, all the preceding ones will
have them as well, and the series $(J')$ satisfies the condition

$$L_\kappa \ge \frac{2}{3}$$

for every index $\kappa$.

Suppose first that we obtain in this way a series containing only equal numbers.

In this case the preceding series $(\Phi)$ and also the series $(J')$ are periodic.

It is easy to see moreover that whenever we have

$$\alpha_{\kappa-1} = 2, \quad \alpha_\kappa = 2, \quad \alpha_{\kappa+1} = 1, \quad \alpha_{\kappa+2} = 1,$$

the number $2 i$ of successive equalities

$$\alpha_{\kappa-2} = \alpha_{\kappa+3}, \quad \alpha_{\kappa-3} = \alpha_{\kappa+4}, \quad \ldots, \quad \alpha_{\kappa-2i-1} = \alpha_{\kappa+2i+2}$$

[p. 401]

must be less than the number of terms in the period of the series $(J')$; and if we have

$$\alpha_{\kappa-2} = 1, \quad \alpha_{\kappa-1} = 1, \quad \alpha_\kappa = 2, \quad \alpha_{\kappa+1} = 2,$$

the number $2 i$ of successive equalities

$$\alpha_{\kappa+2} = \alpha_{\kappa-3}, \quad \alpha_{\kappa+3} = \alpha_{\kappa-4}, \quad \ldots, \quad \alpha_{\kappa+2i+1} = \alpha_{\kappa-2i-2}$$

must also be less than the number of terms in the period of the series $(J')$.

Consequently $L_\kappa$ can have only a finite number of different values, and all these values
are greater than $\frac{2}{3}$.

Hence one can find an infinity of series $(J)$ for which the minima of $L_\kappa$ are greater than
$\frac{2}{3}$.

Now from what we have proved above, the following theorem results (\*):

If two reduced forms $(a_0, b_0, c_0)$ and $(a', b', c')$ are equivalent to one another and the
form $(a_0, b_0, c_0)$ corresponds to the series

$$\cdots, \alpha_{-3}, \alpha_{-2}, \alpha_{-1}, \alpha_0, \alpha_1, \alpha_2, \alpha_3, \cdots, \tag{J}$$

the form $(a', b', c')$ corresponds to the same series $(I)$ [Translator's note: misprint for
$(J)$.] or to the reversed series

$$\cdots, \alpha_3, \alpha_2, \alpha_1, \alpha_0, \alpha_{-1}, \alpha_{-2}, \alpha_{-3}, \cdots \tag{J}$$

[Translator's note: both the original and the reversed series are labeled $(J)$ in the print.]
The series $(J)$ [the reversed series] is composed of the same terms as the series $(J)$, with
this sole difference, that the terms are arranged in reverse order.

Hence one can find an infinity of classes of forms of determinant $D$ whose minima are greater
than $\frac{2}{3}\sqrt{D}$.

Suppose now that one of the series $(\Phi)$ can be put into the form

$$\cdots, \delta, \delta, \delta, \delta \pm 1, \delta, \delta, \delta, \cdots$$

Under this hypothesis, all the series which precede it in the set $(\Phi)$ are of the following
form:

$$\cdots, \omega_3, \omega_2, \omega_1, \omega, \omega \pm 1, \omega_1, \omega_2, \omega_3, \cdots,$$

and the series $(J')$ will present itself in the form

$$\cdots, \eta_3, \eta_3, \eta_2, \eta_2, \eta_1, \eta_1, 2, 2, 1, 1, \eta_1, \eta_1, \eta_2, \eta_2, \eta_3, \eta_3, \cdots$$

or in this other form:

$$\cdots, \eta_3, \eta_3, \eta_2, \eta_2, \eta_1, \eta_1, 1, 1, 2, 2, \eta_1, \eta_1, \eta_2, \eta_2, \eta_3, \eta_3, \cdots$$

Consequently the condition

$$L_\kappa \ge \frac{2}{3}$$

---

(\*) Page 389.

[p. 402]

will be satisfied with the sign $=$ for a certain index $\kappa$, for evidently we have

$$2 + \cfrac{1}{1 + \cfrac{1}{1 + \cfrac{1}{\eta_1 + \cfrac{1}{\eta_1 + \cfrac{1}{\eta_2 + \cfrac{1}{\eta_2 + \ddots}}}}}} + \cfrac{1}{2 + \cfrac{1}{\eta_1 + \cfrac{1}{\eta_1 + \cfrac{1}{\eta_2 + \cfrac{1}{\eta_2 + \ddots}}}}} = 3.$$

Hence one can find an infinity of series $(J)$ for which the minimum of $L_\kappa$ is equal to
$\frac{2}{3}$.

In other words, there are an infinity of classes of forms $(a, b, c)$ of a given determinant $D$
whose minimum is equal to $\frac{2}{3}\sqrt{D}$.

We shall finally find among the series $(J')$ those which satisfy a new condition

$$L_\kappa \ge l$$

[Translator's note: printed with a combined $\ge$ / $>$ symbol; p. 404 writes
$L_\kappa \ge l > \frac{2}{3}$.]

for every index $\kappa$, $l$ being a given number greater than $\frac{2}{3}$.

Let us set in the sought series $(J')$, for a certain index $\kappa$,

$$\alpha_{\kappa \mp 1} = 2, \quad \alpha_\kappa = 2, \quad \alpha_{\kappa \pm 1} = 1, \quad \alpha_{\kappa \pm 2} = 1,$$

and let $2 j$ also be the number of successive equalities

$$\alpha_{\kappa \mp 2} = \alpha_{\kappa \pm 3}, \quad \alpha_{\kappa \mp 3} = \alpha_{\kappa \pm 4}, \quad \ldots, \quad \alpha_{\kappa \mp 2j \mp 1} = \alpha_{\kappa \pm 2j \pm 2}.$$

This number $2 j$ cannot exceed a sufficiently large number $2 j'$, for whatever the numbers

$$\alpha_{\kappa \mp 2} = \alpha_{\kappa \pm 3} > 1, \quad \alpha_{\kappa \mp 3} = \alpha_{\kappa \pm 4} \ge 1, \quad \ldots, \quad \alpha_{\kappa \mp 2j \mp 1} = \alpha_{\kappa \pm 2j \pm 2} > 1,$$

[Translator's note: the first and last inequalities print $> 1$ instead of $\ge 1$, though the
middle one correctly prints $\ge 1$.]

the difference

$$\begin{aligned}
3 - \frac{2}{L_\kappa} &= 1 - \cfrac{1}{1 + \cfrac{1}{1 + \cfrac{1}{\alpha_{\kappa \pm 3} + \cfrac{1}{\alpha_{\kappa \pm 4} + \ddots + \cfrac{1}{\alpha_{\kappa \pm 2j \pm 2} + \ddots}}}}} \\
&\quad - \cfrac{1}{2 + \cfrac{1}{\alpha_{\kappa \mp 2} + \cfrac{1}{\alpha_{\kappa \mp 3} + \ddots + \cfrac{1}{\alpha_{\kappa \mp 2j \mp 1} + \ddots}}}}
\end{aligned}$$

will be as small as one wishes for sufficiently large values of $j$.

[p. 403]

Hence, denoting the maximum of $j$ by $j_0$, we shall have

$$j_0 \le j'.$$

One sees further that if we have

$$r_\lambda - r_{\lambda+1} = \pm 1$$

and

$$r_{\lambda-1} = r_{\lambda+2}, \quad r_{\lambda-2} = r_{\lambda+3}, \quad \ldots, \quad r_{\lambda-\varrho} = r_{\lambda+\varrho+1},$$

the number $\varrho$ must satisfy the condition

$$(\varrho + 2) r^0 \le j_0 + 1.$$

Let us now denote by $\varrho_0$ the maximum of $\varrho$, and by $\sigma_0, \tau_0, \ldots$ the
values which depend respectively on the series $S, T, \ldots$ in the same manner as $\varrho_0$
depends on the series $R$.

We shall have

$$\begin{cases}
j_0 < j' \\
(\varrho_0 + 2) r^0 \le j_0 + 1 \\
(\sigma_0 + 2) s^0 \le \varrho_0 + 1 \\
(\tau_0 + 2) t^0 \le \sigma_0 + 1 \\
\cdots \cdots \cdots \cdots \cdots
\end{cases} \tag{28}$$

[Translator's note: the first line of (28) prints $j_0 < j'$ rather than $j_0 \le j'$, which
appears just above (28) and again in (29).]

These inequalities show that one of the series

$$R, S, T, \cdots \tag{$\Phi$}$$

is composed solely of equal positive integers, that is, presents the following form:

$$\cdots, w^0, w^0, w^0, w^0, w^0, w^0, \cdots \tag{W}$$

Consequently the preceding series $(V)$ can be put into the form

$$\cdots, v^0, \underbrace{v^0 - 1, v^0 - 1, \ldots}_{w^0}, v^0, \underbrace{v^0 - 1, v^0 - 1, \ldots}_{w^0}, v^0, \underbrace{v^0 - 1, \ldots}_{w^0}, \cdots \tag{V}$$

As for the number of the series

$$R, S, T, \cdots, U, V, W,$$

it does not exceed $j' + 1$.

Indeed, in the contrary case the sequence of positive integers (the last of these numbers may be
equal to zero)

$$\varrho_0, \sigma_0, \tau_0, \ldots$$

satisfying inequalities (28) contains at least $j' + 1$ terms; which is impossible.

Suppose further that among the numbers $\varrho_0, \sigma_0, \tau_0, \ldots$, the two $\psi_0$ and
$\chi_0$ correspond respectively to the series $(U)$ and $(V)$.

Then instead of inequalities (28), we shall have

[p. 404]

$$\begin{cases}
j_0 \le j' \\
(\varrho_0 + 2) r^0 \le j_0 + 1 \\
(\sigma_0 + 2) s^0 \le \varrho_0 + 1 \\
\cdots \cdots \cdots \cdots \cdots \\
(\chi_0 + 2) v^0 \le \psi_0 + 1 \\
w^0 \le \chi_0 + 1
\end{cases} \tag{29 (*)}$$

Since the integers

$$j^0, r^0, \varrho_0, s^0, \sigma_0, \ldots, v^0, \chi_0, w^0$$

[Translator's note: printed $j^0$ with a superscript instead of $j_0$.]

which satisfy these conditions can have only a finite number of different values, the number of
sought series $(J')$ is also a finite number.

Consequently the number of series $(J)$ satisfying for every index $\kappa$ the condition

$$L_\kappa \ge l > \frac{2}{3}$$

is also finite; for we proved above that, excluding the series $(J')$, the condition

$$L_\kappa > \frac{2}{3}$$

for every index $\kappa$ is fulfilled only by the two series

$$\begin{aligned}
\cdots, 1, 1, 1, 1, \cdots \tag{$J_0$} \\
\cdots, 2, 2, 2, 2, \cdots \tag{$J_1$}
\end{aligned}$$

In other words, there are only a finite number of classes of forms $(a, b, c)$ of positive
determinant $D$ whose absolute values cannot be less than $l \sqrt{D}$, $l$ being a given number
greater than $\frac{2}{3}$.

Let us remark finally that these series $(J)$ are periodic.

Consequently, for any reduced form $(a', b', c')$ corresponding to one of these series, the
positive root $\xi'$ of the equation

$$a' \xi^2 + 2 b' \xi + c' = 0$$

can be expanded in a continued fraction of the form

$$\xi' = \beta_0 + \cfrac{1}{\beta_1 + \ddots + \cfrac{1}{\beta_{q-1} + \cfrac{1}{\xi'}}},$$

and the expansion of the negative root $\frac{-1}{\eta'}$ of the same equation will be of the form

---

(\*) If the series $(W)$ is the same as the series $(R)$, these inequalities become $j_0 \le j'$,
$r^0 \le j_0 + 1$.

[p. 405]

$$\frac{-1}{\eta'} = -\cfrac{1}{\beta_{q-1} + \cfrac{1}{\beta_{q-2} + \ddots + \cfrac{1}{\beta_0 + \cfrac{1}{\eta'}}}},$$

$\beta_0, \beta_1, \ldots, \beta_{q-1}, \beta_q$ [Translator's note: printed with an extra
$\beta_q$, although the period in the two continued fractions above has length $q$, namely
$\beta_0, \beta_1, \ldots, \beta_{q-1}$.] being the period of the corresponding series $(J)$.

It follows from this that $\frac{b'}{a'}$ and $\frac{c'}{a'}$ are rational numbers.

Furthermore, it is evident that this form $(a', b', c')$ becomes equal to its minimum for some
finite values of $x'$ and $y'$.

Hence whenever the absolute values of an indefinite binary form [Translator's note: the text
here and in the table heading prints *forme binaire indéterminée* ("indeterminate") instead of
*indéfinie* ("indefinite").]

$$a' x'^2 + 2 b' x' y' + c' y'^2$$

cannot be less than $l \sqrt{b'^2 - a' c'}$, $l$ being a given number greater than $\frac{2}{3}$,
the quantities $\frac{b'}{a'}$ and $\frac{c'}{a'}$ are rational and the minimum of this form
corresponds to some finite values of $x'$ and $y'$.

By successively determining the exact bounds of the minima of indefinite binary forms, we obtain
the following table:

| The absolute value of any indefinite form $(a, b, c)$ not equivalent to the form(s) | can be made less than the quantity | which is the minimum of the forms equivalent to |
|---|---|---|
| $f_0 = \sqrt{\frac{4}{5} D}\,(x^2 - x y - y^2)$ | $\sqrt{\frac{4}{5} D}$ | $f_0$ |
| $f_0, \; f_1 = \sqrt{\frac{D}{2}}\,(x^2 - 2 x y - y^2)$ | $\sqrt{\frac{1}{2} D}$ | $f_1$ |
| $f_0, \; f_1, \; f_2 = \sqrt{\frac{4 D}{221}}\,(5 x^2 - 11 x y - 5 y^2)$ | $\sqrt{\frac{100}{221} D}$ | $f_2$ |
| $f_0, \; f_1, \; f_2,$<br>$f_3 = \sqrt{\frac{4 D}{1517}}\,(13 x^2 - 29 x y - 13 y^2)$ | $\sqrt{\frac{676}{1517} D}$ | $f_3$ |
| $f_0, \; f_1, \; f_2, \; f_3,$<br>$f_4 = \sqrt{\frac{4 D}{7565}}\,(29 x^2 - 63 x y - 31 y^2)$ | $\sqrt{\frac{3364}{7565} D}$ | $f_4$ |

[p. 406]

| The absolute value of any indefinite form $(a, b, c)$ not equivalent to the form(s) | can be made less than the quantity | which is the minimum of the forms equivalent to |
|---|---|---|
| $f_0, \; f_1, \; f_2, \; f_3, \; f_4,$<br>$f_5 = \sqrt{\frac{D}{650}}\,(17 x^2 - 38 x y - 17 y^2)$ | $\sqrt{\frac{289}{650} D}$ | $f_5$ |
| $f_0, \; f_1, \; f_2, \; f_3, \; f_4, \; f_5,$<br>$f_6 = \sqrt{\frac{4 D}{71285}}\,(89 x^2 - 199 x y - 89 y^2)$ | $\sqrt{\frac{31684}{71285} D}$ | $f_6$ |
| $f_0, \; f_1, \; f_2, \; f_2, \; f_4, \; f_5, \; f_6,$<br>$f_7 = \sqrt{\frac{4 D}{257045}}\,(169 x^2 - 367 x y - 181 y^2)$ | $\sqrt{\frac{114244}{257045} D}$ | $f_7$ |
| $f_0, \; f_1, \; f_2, \; f_3, \; f_4, \; f_5, \; f_6, \; f_7,$<br>$f_8 = \sqrt{\frac{D}{21170}}\,(97 x^2 - 216 x y - 98 y^2)$ | $\sqrt{\frac{9409}{21170} D}$ | $f_8$ |
| $f_0, \; f_1, \; f_2, \; f_3, \; f_4, \; f_5, \; f_6, \; f_7, \; f_8,$<br>$f_9 = \sqrt{\frac{4 D}{488597}}\,(233 x^2 - 521 x y - 233 y^2)$ | $\sqrt{\frac{217156}{488597} D}$ | $f_9$ |

[Translator's note: in the row for $f_7$, the left column prints
$f_0, f_1, f_2, f_2, f_4, f_5, f_6$, repeating $f_2$ in place of $f_3$. Also, notice the phrasing of the table header: for each
row $f_k$, a form not equivalent to $f_0, \ldots, f_{k-1}$ has minimum at most the middle-column
value (which is attained by $f_k$), and if it is also not equivalent to $f_k$, its absolute value
can be made strictly less than that quantity.]

We propose to return in detail to this subject on another occasion.

St. Petersburg, 1879.
