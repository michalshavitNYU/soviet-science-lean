<!-- AI-drafted translation from the French; section, equation, and footnote numbers follow the original. -->

*Translated from the French original in* Journal de Mathématiques Pures et Appliquées, *1re série,
tome 17 (1852), pp. 366–390, read from the
[NUMDAM scan](https://www.numdam.org/item/JMPA_1852_1_17__366_0/). Draft translation by
Antigravity (AI), not yet checked by a second reader. Page numbers of the 1852 print are marked in
brackets `[p. 366]`–`[p. 390]`. Apparent misprints are kept as printed and flagged in
[square-bracketed translator's notes].*

[p. 366]

# MEMOIR ON PRIME NUMBERS;
## BY M. TCHEBICHEF.

*(Presented to the Imperial Academy of Saint Petersburg, in 1850.)*

### § I.

All questions depending on the law of distribution of prime numbers in the series

$$1,\quad 2,\quad 3,\quad 4,\quad 5,\quad 6,\quad 7,\quad 8,\quad 9,\quad 10,\quad 11,\quad 12,\quad \text{etc.},$$

present, in general, great difficulties. What one succeeds in concluding from the Tables of prime
numbers with a very high probability most often remains without rigorous proof. For example, the
Tables of prime numbers lead us to believe that, starting from $a > 3$, there is always a prime
number greater than $a$ and less than $2a - 2$ [which is the well-known *postulatum* of
M. Bertrand ($^*$)]; but, up to the present, the proof of this proposition has been lacking for
values of $a$ that surpass the limit of our Tables. The difficulty becomes even greater when one
sets narrower limits, or asks to assign the limit of $a$ above which the series

$$a + 1,\quad a + 2,\quad \ldots,\quad 2a - 2,$$

contains at least two, three, four, etc., prime numbers.

There is another kind of very difficult questions which also depend on the law of distribution of
prime numbers in the series

$$1,\quad 2,\quad 3,\quad 4,\quad 5,\quad 6,\quad 7,\quad 8,\quad 9,\quad 10,\quad 11,\quad \text{etc.},$$

[p. 367]

and whose resolution is very necessary. These are the questions concerning the numerical value of
series whose terms are functions of the prime numbers

$$2,\quad 3,\quad 5,\quad 7,\quad 11,\quad 13,\quad 17,\quad \text{etc.}$$

Euler proved that the series

$$\frac{1}{2^\alpha} + \frac{1}{3^\alpha} + \frac{1}{5^\alpha} + \frac{1}{7^\alpha} + \frac{1}{11^\alpha} + \frac{1}{13^\alpha} + \cdots$$

becomes divergent for the same values of $\alpha$ as those which make divergent the series

$$\frac{1}{2^\alpha} + \frac{1}{3^\alpha} + \frac{1}{4^\alpha} + \frac{1}{5^\alpha} + \frac{1}{6^\alpha} + \frac{1}{7^\alpha} + \cdots,$$

namely, for $\alpha \leqq 1$. But for certain forms of the term $u_n$, the convergence of the series

$$u_2 + u_3 + u_4 + u_5 + u_6 + u_7 + u_8 + \cdots$$

is no longer a necessary condition for the series

$$u_2 + u_3 + u_5 + u_7 + u_{11} + u_{13} + \cdots$$

to retain a finite value. Such is, for example, the case of

$$u_n = \frac{1}{n \log n}.$$

Indeed, the value of the series

$$\frac{1}{2 \log 2} + \frac{1}{3 \log 3} + \frac{1}{5 \log 5} + \frac{1}{7 \log 7} + \cdots,$$

as will be proved later, does not exceed $1{,}73$, whereas the series

$$\frac{1}{2 \log 2} + \frac{1}{3 \log 3} + \frac{1}{4 \log 4} + \frac{1}{5 \log 5} + \frac{1}{6 \log 6} + \cdots$$

is divergent. What, then, is the *criterium* of convergence for series composed solely of terms
with prime indices $2, 3,$

[p. 368]

$5, 7, 11$, etc.? And, in the case of their convergence, how can one assign the degree of
approximation of their values, computed from their first terms? The resolution of these questions
regarding series of the form

$$u_2 + u_3 + u_5 + u_7 + u_{11} + u_{13} + \cdots$$

is very interesting, for one encounters them in certain investigations on numbers.

This Memoir contains the resolution of the questions cited. I achieve this by treating the function
which denotes the sum of the logarithms of the prime numbers below a given limit. From an equation
which this function satisfies, one can assign two limits between which the value of this sum falls.
Among the various conclusions that we draw from it, we succeed in assigning limits between which
one always finds at least one prime number, which leads us very simply to prove the cited
*postulatum* of M. Bertrand. As for the evaluation of series of the form

$$u_2 + u_3 + u_5 + u_7 + u_{11} + \cdots,$$

we find the *criterium* for judging whether they are convergent or divergent, and in the former
case, we give the method for computing, to a certain degree of approximation, the difference between
the value of these series and the sum of their first terms. We also give a formula for computing,
by approximation, how many prime numbers do not exceed a given value, and we assign the limit of
the error of this formula, which one could not do up to now. In a Memoir which I had the honour of
presenting to the Academy of Saint Petersburg in 1848, I proved that, if one rejects, in the
expression for the totality of prime numbers not exceeding $x$, all terms which are zero relative to

$$\frac{x}{\log x},\quad \frac{x}{\log^2 x},\quad \frac{x}{\log^3 x},\quad \ldots,$$

when one lets $x = \infty$, this expression reduces to $\int_2^x \frac{dx}{\log x}$; but,

[p. 369]

for finite values of $x$, one remains uncertain as to the value of the terms rejected. As for
Legendre's formula, its degree of approximation is known only within the limits of the Tables of
prime numbers used to verify it.

---

### § II.

Let us agree to denote, in general, by $\theta(z)$ the sum of the (hyperbolic) [i.e., natural]
logarithms of all prime numbers not exceeding $z$. This function becomes equal to zero in the case
where $z$ is less than the smallest of the prime numbers, namely $2$. We shall often have occasion
to write it taking for $z$ a compound quantity, such as $\left(\frac{x}{2}\right)^{\frac{1}{2}}$
for example; we shall then simply write $\theta\left(\frac{x}{2}\right)^{\frac{1}{2}}$ instead of
$\theta\!\left[\left(\frac{x}{2}\right)^{\frac{1}{2}}\right]$. It is not difficult to verify that
the function $\theta$ satisfies the following equation:

$$\begin{aligned}
&\phantom{+{}} \theta(x) + \theta(x)^{\frac{1}{2}} + \theta(x)^{\frac{1}{3}} + \theta(x)^{\frac{1}{4}} + \cdots \\
&+ \theta\!\left(\frac{x}{2}\right) + \theta\!\left(\frac{x}{2}\right)^{\frac{1}{2}} + \theta\!\left(\frac{x}{2}\right)^{\frac{1}{3}} + \theta\!\left(\frac{x}{2}\right)^{\frac{1}{4}} + \cdots \\
&+ \theta\!\left(\frac{x}{3}\right) + \theta\!\left(\frac{x}{3}\right)^{\frac{1}{2}} + \theta\!\left(\frac{x}{3}\right)^{\frac{1}{3}} + \theta\!\left(\frac{x}{3}\right)^{\frac{1}{4}} + \cdots \\
&+ \theta\!\left(\frac{x}{4}\right) + \theta\!\left(\frac{x}{4}\right)^{\frac{1}{2}} + \theta\!\left(\frac{x}{4}\right)^{\frac{1}{3}} + \theta\!\left(\frac{x}{4}\right)^{\frac{1}{4}} + \cdots \\
&+ \cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots
\end{aligned}
= \log 1 \cdot 2 \cdot 3 \cdots [x],$$

where we use $[x]$ to denote the greatest whole number contained in the value of $x$. The series
contained in this equation are continued until the terms become zero.

To verify this equation, we observe that its two sides are composed of terms of the form
$K \log a$, where $a$ is a prime number and $K$ is some integer. On the left-hand

[p. 370]

side, $K$ will be equal to the number of terms in the series

$$\left\{
\begin{aligned}
&x, && \frac{x}{2}, && \frac{x}{3}, && \frac{x}{4}, && \ldots, \\
&(x)^{\frac{1}{2}}, && \left(\frac{x}{2}\right)^{\frac{1}{2}}, && \left(\frac{x}{3}\right)^{\frac{1}{2}}, && \left(\frac{x}{4}\right)^{\frac{1}{2}}, && \ldots, \\
&(x)^{\frac{1}{3}}, && \left(\frac{x}{2}\right)^{\frac{1}{3}}, && \left(\frac{x}{3}\right)^{\frac{1}{3}}, && \left(\frac{x}{4}\right)^{\frac{1}{3}}, && \ldots, \\
&(x)^{\frac{1}{4}}, && \left(\frac{x}{2}\right)^{\frac{1}{4}}, && \left(\frac{x}{3}\right)^{\frac{1}{4}}, && \left(\frac{x}{4}\right)^{\frac{1}{4}}, && \ldots, \\
&\cdots && \cdots && \cdots && \cdots && \cdots
\end{aligned}
\right. \tag{1}$$

which are not less than $a$; for, in general, the value of $\theta(z)$ [Translator's note: printed
$\theta\ z)$ without opening parenthesis] contains the term $\log a$ only in the case where
$z \leqq a$ [Translator's note: as printed (`ou z ≦ a`); mathematically this must read $z \geqq a$,
since $\theta(z)$ sums $\log a$ over primes $a \leqq z$]. As for the coefficient of $\log a$ on the
right-hand side, it is equal to the highest power of $a$ that divides $1 \cdot 2 \cdot 3 \cdots [x]$.
Now it turns out that this power [i.e., exponent] is also equal to the number of terms of the series
(1) that are not less than $a$; for the number of terms of the series

$$x,\quad \frac{x}{2},\quad \frac{x}{3},\quad \frac{x}{4},\quad \ldots,$$

that are not less than $a$ is equal to the number of terms of the series

$$1,\quad 2,\quad 3,\quad \ldots,\quad [x],$$

that are divisible by $a$.

The same relation holds between the number of terms of this series divisible by $a^2, a^3, a^4$,
etc., and the number of terms of the series

$$\begin{aligned}
&(x)^{\frac{1}{2}}, && \left(\frac{x}{2}\right)^{\frac{1}{2}}, && \left(\frac{x}{3}\right)^{\frac{1}{2}}, && \left(\frac{x}{4}\right)^{\frac{1}{2}}, && \ldots, \\
&(x)^{\frac{1}{3}}, && \left(\frac{x}{2}\right)^{\frac{1}{3}}, && \left(\frac{x}{3}\right)^{\frac{1}{3}}, && \left(\frac{x}{4}\right)^{\frac{1}{3}}, && \ldots, \\
&(x)^{\frac{1}{4}}, && \left(\frac{x}{2}\right)^{\frac{1}{4}}, && \left(\frac{x}{3}\right)^{\frac{1}{4}}, && \left(\frac{x}{4}\right)^{\frac{1}{4}}, && \ldots, \\
&\cdots && \cdots && \cdots && \cdots && \cdots
\end{aligned}$$

that are not less than $a$.

[p. 371]

Thus the two sides [Translator's note: printed *nombres* instead of *membres*] of our equation are
composed of the same terms, which proves its identity.

The equation we have just proved can be presented in this form

$$\psi(x) + \psi\!\left(\frac{x}{2}\right) + \psi\!\left(\frac{x}{3}\right) + \psi\!\left(\frac{x}{4}\right) + \cdots = T(x), \tag{2}$$

setting, for brevity,

$$\left\{
\begin{aligned}
&\theta(z) + \theta(z)^{\frac{1}{2}} + \theta(z)^{\frac{1}{3}} + \theta(z)^{\frac{1}{4}} + \cdots = \psi(z), \\
&\log 1 \cdot 2 \cdot 3 \cdots [x] = T(x).
\end{aligned}
\right. \tag{3}$$

[Translator's note: in the first line of Eq. (3), the leading $\theta$ before $(z)$ is omitted in
the 1852 print, which reads $(z) + \theta(z)^{\frac{1}{2}} + \cdots = \psi(z)$.]

Passing to the application of these formulas, we shall note that, by what we have said regarding
the value of $\theta(z)$ when $z$ is less than $2$, the function $\psi(z)$ becomes zero when one
sets $z < 2$, and consequently equation (2) will present no exception within the limits

$$x = 0,\qquad x = 2,$$

if one takes zero for the value of $T(x)$ when $x$ is less than $2$.

---

### § III.

From this equation it is not difficult to find several inequalities satisfied by the function
$\psi(x)$. Those we shall use in this Memoir are the following:

$$\psi(x) > T(x) + T\!\left(\frac{x}{30}\right) - T\!\left(\frac{x}{2}\right) - T\!\left(\frac{x}{3}\right) - T\!\left(\frac{x}{5}\right),$$

$$\psi(x) - \psi\!\left(\frac{x}{6}\right) < T(x) + T\!\left(\frac{x}{30}\right) - T\!\left(\frac{x}{2}\right) - T\!\left(\frac{x}{3}\right) - T\!\left(\frac{x}{5}\right).$$

To prove these inequalities, we seek from equation (2) the value of

$$T(x) + T\!\left(\frac{x}{30}\right) - T\!\left(\frac{x}{2}\right) - T\!\left(\frac{x}{3}\right) - T\!\left(\frac{x}{5}\right),$$

[p. 372]

which leads us to this equation

$$\left\{
\begin{aligned}
&\phantom{+{}} \psi(x) + \psi\!\left(\frac{x}{2}\right) + \psi\!\left(\frac{x}{3}\right) + \psi\!\left(\frac{x}{4}\right) + \cdots \\
&+ \psi\!\left(\frac{x}{30}\right) + \psi\!\left(\frac{x}{2 \cdot 30}\right) + \psi\!\left(\frac{x}{3 \cdot 30}\right) + \psi\!\left(\frac{x}{4 \cdot 30}\right) + \cdots \\
&- \psi\!\left(\frac{x}{2}\right) - \psi\!\left(\frac{x}{2 \cdot 2}\right) - \psi\!\left(\frac{x}{3 \cdot 2}\right) - \psi\!\left(\frac{x}{4 \cdot 2}\right) - \cdots \\
&- \psi\!\left(\frac{x}{3}\right) - \psi\!\left(\frac{x}{2 \cdot 3}\right) - \psi\!\left(\frac{x}{3 \cdot 3}\right) - \psi\!\left(\frac{x}{4 \cdot 3}\right) - \cdots \\
&- \psi\!\left(\frac{x}{5}\right) - \psi\!\left(\frac{x}{2 \cdot 5}\right) - \psi\!\left(\frac{x}{3 \cdot 5}\right) - \psi\!\left(\frac{x}{4 \cdot 5}\right) - \cdots \\
&= T(x) + T\!\left(\frac{x}{30}\right) - T\!\left(\frac{x}{2}\right) - T\!\left(\frac{x}{3}\right) - T\!\left(\frac{x}{5}\right),
\end{aligned}
\right. \tag{4}$$

whose left-hand side reduces to

$$A_1 \psi(x) + A_2 \psi\!\left(\frac{x}{2}\right) + A_3 \psi\!\left(\frac{x}{3}\right) + A_4 \psi\!\left(\frac{x}{4}\right) + \cdots + A_n \psi\!\left(\frac{x}{n}\right) + \cdots,$$

$A_1, A_2, A_3, A_4, \ldots, A_n$, etc., being numerical coefficients. Now, by examining the value
of these coefficients, it is not difficult to verify that in general

$$\begin{aligned}
A_n &= 1, && \text{if } n = 30m + 1,\ 7,\ 11,\ 13,\ 17,\ 19,\ 23,\ 29, \\
A_n &= 0, && \text{if } n = 30m + 2,\ 3,\ 4,\ 5,\ 8,\ 9,\ 14,\ 16, \\
    &     && \phantom{\text{if } n = 30m +{}} 21,\ 22,\ 25,\ 26,\ 27,\ 28, \\
A_n &= -1, && \text{if } n = 30m + 6,\ 10,\ 12,\ 15,\ 18,\ 20,\ 24, \\
A_n &= -1, && \text{if } n = 30m + 30.
\end{aligned}$$

Indeed, in the first case, $n$ being divisible by none of the numbers $2, 3, 5$, the term
$\psi\!\left(\frac{x}{n}\right)$ is found only in the first line of equation (4). In the second
case, $n$ is divisible by one of the numbers $2, 3, 5$; thus, besides the term
$\psi\!\left(\frac{x}{n}\right)$ of the first line, one of the

[p. 373]

last three lines will contain $-\psi\!\left(\frac{x}{n}\right)$, and after reduction one finds $0$
for the coefficient of $\psi\!\left(\frac{x}{n}\right)$. In the third case, $n$ is divisible by two
of the numbers $2, 3, 5$. Thus the last three lines of equation (4) will contain two terms equal to
$-\psi\!\left(\frac{x}{n}\right)$, and since the first line contains $\psi\!\left(\frac{x}{n}\right)$
taken positively, there remains in the result only $-\psi\!\left(\frac{x}{n}\right)$. One arrives at
the same conclusion in the last case, where $n$ is divisible by $30$; for then the term
$\pm\psi\!\left(\frac{x}{n}\right)$ occurs in all five lines, twice with the sign $+$ and three
times with the sign $-$.

Therefore, for

$$\begin{aligned}
n = 30m +\ &1,\ 2,\ 3,\ 4,\ 5,\ 6,\ 7,\ 8,\ 9,\ 10,\ 11,\ 12, \\
           &13,\ 14,\ 15,\ 16,\ 17,\ 18,\ 19,\ 20,\ 21,\ 22,\ 23,\ 24, \\
           &25,\ 26,\ 27,\ 28,\ 29,\ 30,
\end{aligned}$$

we find

$$\begin{aligned}
A_n =\ &1,\ 0,\ 0,\ 0,\ 0,\ -1,\ 1,\ 0,\ 0,\ -1,\ 1,\ -1,\ 1,\ 0,\ -1, \\
       &0,\ 1,\ -1,\ 1,\ -1,\ 0,\ 0,\ 1,\ -1,\ 0,\ 0,\ 0,\ 0,\ 1,\ -1,
\end{aligned}$$

which proves that equation (4) reduces to

$$\begin{aligned}
&\psi(x) - \psi\!\left(\frac{x}{6}\right) + \psi\!\left(\frac{x}{7}\right) - \psi\!\left(\frac{x}{10}\right) + \psi\!\left(\frac{x}{11}\right) - \psi\!\left(\frac{x}{12}\right) + \cdots \\
&= T(x) + T\!\left(\frac{x}{30}\right) - T\!\left(\frac{x}{2}\right) - T\!\left(\frac{x}{3}\right) - T\!\left(\frac{x}{5}\right),
\end{aligned}$$

where all terms on the left-hand side have coefficient $1$, alternately with the sign $+$ and $-$.
Moreover, since by the nature of the function $\psi(x)$ the series

$$\psi(x) - \psi\!\left(\frac{x}{6}\right) + \psi\!\left(\frac{x}{7}\right) - \psi\!\left(\frac{x}{10}\right) + \psi\!\left(\frac{x}{11}\right) - \psi\!\left(\frac{x}{12}\right) + \cdots$$

is decreasing [in absolute value of its terms], its value will lie between the limits $\psi(x)$ and

[p. 374]

$\psi(x) - \psi\!\left(\frac{x}{6}\right)$. Hence, by the preceding equation, one will necessarily
have

$$\psi(x) \geqq T(x) + T\!\left(\frac{x}{30}\right) - T\!\left(\frac{x}{2}\right) - T\!\left(\frac{x}{3}\right) - T\!\left(\frac{x}{5}\right),$$

$$\psi(x) - \psi\!\left(\frac{x}{6}\right) \leqq T(x) + T\!\left(\frac{x}{30}\right) - T\!\left(\frac{x}{2}\right) - T\!\left(\frac{x}{3}\right) - T\!\left(\frac{x}{5}\right).$$

---

### § IV.

Let us now examine the function $T(x)$ which enters into these formulas. By equation (3), and
denoting by $a$ the greatest whole number contained in the value of $x$, which we suppose not less
than $1$, we have

$$T(x) = \log 1 \cdot 2 \cdot 3 \cdots a,$$

or, what amounts to the same thing,

$$T(x) = \log 1 \cdot 2 \cdot 3 \cdots a(a + 1) - \log(a + 1).$$

Now, it is known that

$$\log 1 \cdot 2 \cdot 3 \cdots a < \log\sqrt{2\pi} + a \log a - a + \frac{1}{2}\log a + \frac{1}{12a},$$

$$\log 1 \cdot 2 \cdot 3 \cdots a(a + 1) > \log\sqrt{2\pi} + (a + 1)\log(a + 1) - (a + 1) + \frac{1}{2}\log(a + 1);$$

hence

$$T(x) < \log\sqrt{2\pi} + a \log a - a + \frac{1}{2}\log a + \frac{1}{12a},$$

$$T(x) > \log\sqrt{2\pi} + (a + 1)\log(a + 1) - (a + 1) - \frac{1}{2}\log(a + 1),$$

and, consequently,

$$T(x) < \log\sqrt{2\pi} + x \log x - x + \frac{1}{2}\log x + \frac{1}{12},$$

$$T(x) > \log\sqrt{2\pi} + x \log x - x - \frac{1}{2}\log x;$$

for, $a$ being the greatest whole number contained in the value of $x$,

[p. 375]

which we suppose not less than $1$, we find

$$a \leqq x > a + 1,\qquad a \geqq 1,$$

[Translator's note: printed $a \leqq x > a + 1$; the second inequality sign should read $<$, i.e.,
$a \leqq x < a + 1$.] which evidently implies the conditions

$$x \log x - x + \frac{1}{2}\log x + \frac{1}{12} \geqq a \log a - a + \frac{1}{2}\log a + \frac{1}{12a},$$

$$x \log x - x - \frac{1}{2}\log x \leqq (a + 1)\log(a + 1) - (a + 1) - \frac{1}{2}\log(a + 1).$$

The inequalities we have just proved with respect to $T(x)$ give us

$$\begin{aligned}
T(x) + T\!\left(\frac{x}{30}\right) &< 2\log\sqrt{2\pi} + \frac{2}{12} + \frac{31}{30} x \log x - \log 30^{\frac{1}{30}} \cdot x \\
&\phantom{{}<{}} - \frac{31}{30} x + \log x - \frac{1}{2}\log 30, \\[6pt]
T(x) + T\!\left(\frac{x}{30}\right) &> 2\log\sqrt{2\pi} + \frac{31}{30} x \log x - \log 30^{\frac{1}{30}} \cdot x \\
&\phantom{{}>{}} - \frac{31}{30} x - \log x + \frac{1}{2}\log 30, \\[6pt]
T\!\left(\frac{x}{2}\right) + T\!\left(\frac{x}{3}\right) + T\!\left(\frac{x}{5}\right) &< 3\log\sqrt{2\pi} + \frac{3}{12} + \frac{31}{30} x \log x \\
&\phantom{{}<{}} - \log 2^{\frac{1}{2}} 3^{\frac{1}{3}} 5^{\frac{1}{5}} \cdot x - \frac{31}{30} x + \frac{3}{2}\log x - \frac{1}{2}\log 30, \\[6pt]
T\!\left(\frac{x}{2}\right) + T\!\left(\frac{x}{3}\right) + T\!\left(\frac{x}{5}\right) &> 3\log\sqrt{2\pi} + \frac{31}{30} x \log x \\
&\phantom{{}>{}} - \log 2^{\frac{1}{2}} 3^{\frac{1}{3}} 5^{\frac{1}{5}} \cdot x - \frac{31}{30} x - \frac{3}{2}\log x + \frac{1}{2}\log 30.
\end{aligned}$$

Combining these inequalities by subtraction, namely the first with the last, and the second with
the third, we shall find

$$\begin{aligned}
T(x) + T\!\left(\frac{x}{30}\right) - T\!\left(\frac{x}{2}\right) - T\!\left(\frac{x}{3}\right) - T\!\left(\frac{x}{5}\right)
&< \log\frac{2^{\frac{1}{2}} 3^{\frac{1}{3}} 5^{\frac{1}{5}}}{30^{\frac{1}{30}}} \cdot x \\
&\phantom{{}<{}} + \frac{5}{2}\log x - \frac{1}{2}\log 1800\pi + \frac{2}{12},
\end{aligned}$$

[p. 376]

$$\begin{aligned}
T(x) + T\!\left(\frac{x}{30}\right) - T\!\left(\frac{x}{2}\right) - T\!\left(\frac{x}{3}\right) - T\!\left(\frac{x}{5}\right)
&> \log\frac{2^{\frac{1}{2}} 3^{\frac{1}{3}} 5^{\frac{1}{5}}}{30^{\frac{1}{30}}} \cdot x \\
&\phantom{{}>{}} - \frac{5}{2}\log x + \frac{1}{2}\log\frac{450}{\pi} - \frac{3}{12},
\end{aligned}$$

which we shall write in the form

$$\begin{aligned}
T(x) + T\!\left(\frac{x}{30}\right) - T\!\left(\frac{x}{2}\right) - T\!\left(\frac{x}{3}\right) - T\!\left(\frac{x}{5}\right)
&< Ax + \frac{5}{2}\log x - \frac{1}{2}\log 1800\pi + \frac{2}{12}, \\
T(x) + T\!\left(\frac{x}{30}\right) - T\!\left(\frac{x}{2}\right) - T\!\left(\frac{x}{3}\right) - T\!\left(\frac{x}{5}\right)
&> Ax - \frac{5}{2}\log x + \frac{1}{2}\log\frac{450}{\pi} - \frac{3}{12},
\end{aligned}$$

setting, for brevity,

$$A = \log\frac{2^{\frac{1}{2}} 3^{\frac{1}{3}} 5^{\frac{1}{5}}}{30^{\frac{1}{30}}} = 0{,}92129202. \tag{5}$$

The analysis we have used to prove these inequalities assumes $x \geqq 30$; for, in treating
$T(x)$, we took $x \geqq 1$, and then we replaced $x$ by

$$\frac{x}{2},\quad \frac{x}{3},\quad \frac{x}{5}\quad \text{and}\quad \frac{x}{30}.$$

But it is not difficult to verify that one will obtain formulas applicable to all values of $x$
greater than $1$ if one replaces the preceding inequalities by these simpler ones,

$$T(x) + T\!\left(\frac{x}{30}\right) - T\!\left(\frac{x}{2}\right) - T\!\left(\frac{x}{3}\right) - T\!\left(\frac{x}{5}\right) < Ax + \frac{5}{2}\log x,$$

$$T(x) + T\!\left(\frac{x}{30}\right) - T\!\left(\frac{x}{2}\right) - T\!\left(\frac{x}{3}\right) - T\!\left(\frac{x}{5}\right) > Ax - \frac{5}{2}\log x - 1;$$

for, by examining these inequalities for values of $x$ taken within the limits $1$ and $30$, one
will very easily recognize that they present no exception.

[p. 377]

---

### § V.

Combining these inequalities with those we deduced above for $\psi(x)$ (§ III), we arrive at these
two formulas,

$$\psi(x) > Ax - \frac{5}{2}\log x - 1,\qquad \psi(x) - \psi\!\left(\frac{x}{6}\right) < Ax + \frac{5}{2}\log x,$$

the first of which gives us a value that remains below $\psi(x)$. As for the second, it will serve
us to assign the other bound for $\psi(x)$. To achieve this, we note that

$$f(x) = \frac{6}{5}Ax + \frac{5}{4\log 6}\log^2 x + \frac{5}{4}\log x$$

[Translator's note: printed $fx$ without parentheses.] is a function that satisfies the equation

$$f(x) - f\!\left(\frac{x}{6}\right) = Ax + \frac{5}{2}\log x.$$

Now this equation, subtracted from the inequality

$$\psi(x) - \psi\!\left(\frac{x}{6}\right) < Ax + \frac{5}{2}\log x,$$

gives

$$\psi(x) - \psi\!\left(\frac{x}{6}\right) - f(x) + f\!\left(\frac{x}{6}\right) < 0,$$

or, what amounts to the same thing,

$$\psi(x) - f(x) < \psi\!\left(\frac{x}{6}\right) - f\!\left(\frac{x}{6}\right).$$

Successively replacing $x$ in this formula by $\frac{x}{6}, \frac{x}{6^2}, \ldots, \frac{x}{6^m}$,
we shall find

$$\begin{aligned}
\psi(x) - f(x) &< \psi\!\left(\frac{x}{6}\right) - f\!\left(\frac{x}{6}\right) < \psi\!\left(\frac{x}{6^2}\right) - f\!\left(\frac{x}{6^2}\right) \cdots \\
&< \psi\!\left(\frac{x}{6^{m+1}}\right) - f\!\left(\frac{x}{6^{m+1}}\right).
\end{aligned}$$

If we now suppose that $m$ is the greatest whole number

[p. 378]

satisfying the condition $\frac{x}{6^m} \geqq 1$, the quantity $\frac{x}{6^{m+1}}$ will fall
between $1$ and $\frac{1}{6}$, and, examining the value taken by $\psi(z) - f(z)$ within the limits
$z = 1$, $z = \frac{1}{6}$, one will recognize that $\psi(z) = 0$, and that $-f(z)$ remains below
$1$. Hence

$$\psi\!\left(\frac{x}{6^{m+1}}\right) - f\!\left(\frac{x}{6^{m+1}}\right) < 1,$$

and, by the preceding inequalities,

$$\psi(x) - f(x) < 1.$$

Finally, substituting for $f(x)$ its value, we shall have

$$\psi(x) < \frac{6}{5}Ax + \frac{5}{4\log 6}\log^2 x + \frac{5}{4}\log x + 1.$$

From the formulas we have just found, it will not be difficult to assign two limits between which
the value of $\theta(x)$ falls, that is, the sum of the logarithms of all prime numbers not
exceeding $x$.

Indeed, by formula (3), we find

$$\begin{aligned}
\psi(x) - \psi(\sqrt{x}) &= \theta(x) + \theta(x)^{\frac{1}{3}} + \theta(x)^{\frac{1}{5}} + \cdots, \\
\psi(x) - 2\psi(\sqrt{x}) &= \theta(x) - \left[\theta(x)^{\frac{1}{2}} - \theta(x)^{\frac{1}{3}}\right] - \left[\theta(x)^{\frac{1}{4}} - \theta(x)^{\frac{1}{5}}\right] - \cdots,
\end{aligned}$$

which proves that

$$\theta(x) \leqq \psi(x) - \psi(\sqrt{x}),\qquad \theta(x) \geqq \psi(x) - 2\psi(\sqrt{x}), \tag{6}$$

for the terms

$$\theta(x)^{\frac{1}{3}},\quad \theta(x)^{\frac{1}{5}},\quad \ldots,\quad \theta(x)^{\frac{1}{2}} - \theta(x)^{\frac{1}{3}},\quad \theta(x)^{\frac{1}{4}} - \theta(x)^{\frac{1}{5}},\quad \ldots$$

are evidently positive or zero.

But we have just found

$$\begin{aligned}
\psi(x) &< \frac{6}{5}Ax + \frac{5}{4\log 6}\log^2 x + \frac{5}{4}\log x + 1, \\
\psi(x) &> Ax - \frac{5}{2}\log x - 1,
\end{aligned}$$

[p. 379]

which gives

$$\begin{aligned}
\psi(\sqrt{x}) &< \frac{6}{5}A x^{\frac{1}{2}} + \frac{5}{16\log 6}\log^2 x + \frac{5}{8}\log x + 1, \\
\psi(\sqrt{x}) &> A x^{\frac{1}{2}} - \frac{5}{4}\log x - 1,
\end{aligned}$$

and, consequently,

$$\begin{aligned}
\psi(x) - \psi(\sqrt{x}) &< \frac{6}{5}Ax - A x^{\frac{1}{2}} + \frac{5}{4\log 6}\log^2 x + \frac{5}{2}\log x + 2, \\
\psi(x) - 2\psi(\sqrt{x}) &> Ax - \frac{12}{5}A x^{\frac{1}{2}} - \frac{5}{8\log 6}\log^2 x - \frac{15}{4}\log x - 3.
\end{aligned}$$

Hence, by formula (6),

$$\left\{
\begin{aligned}
\theta(x) &< \frac{6}{5}Ax - A x^{\frac{1}{2}} + \frac{5}{4\log 6}\log^2 x + \frac{5}{2}\log x + 2, \\
\theta(x) &> Ax - \frac{12}{5}A x^{\frac{1}{2}} - \frac{5}{8\log 6}\log^2 x - \frac{15}{4}\log x - 3.
\end{aligned}
\right. \tag{7}$$

Thus we arrive at the consequence that the sum of the logarithms of all prime numbers not exceeding
$x$ is contained between the limits

$$\begin{aligned}
&\frac{6}{5}Ax - A x^{\frac{1}{2}} + \frac{5}{4\log 6}\log^2 x + \frac{5}{2}\log x + 2, \\
&Ax - \frac{12}{5}A x^{\frac{1}{2}} - \frac{5}{8\log 6}\log^2 x - \frac{15}{4}\log x - 3.
\end{aligned}$$

---

### § VI.

Let us now see what can be drawn from these formulas concerning the totality of prime numbers
contained within given limits. Let $L$ and $l$ be the two limits in question, and suppose there are
$m$ prime numbers greater than $l$ and not exceeding $L$: the sum of the logarithms of these numbers
will lie within the limits $m \log l$, $m \log L$. Hence, in the notation we use, we shall have

$$\begin{aligned}
\theta(L) - \theta(l) &> m \log l, \\
\theta(L) - \theta(l) &< m \log L,
\end{aligned}$$

[p. 380]

and, consequently,

$$m < \frac{\theta(L) - \theta(l)}{\log l},\qquad m > \frac{\theta(L) - \theta(l)}{\log L}.$$

But, by formula (7), we find that the value $\theta(L) - \theta(l)$ is less than

$$A\!\left(\frac{6}{5}L - l\right) - A\!\left(L^{\frac{1}{2}} - \frac{12}{5}l^{\frac{1}{2}}\right) + \frac{5}{8\log 6}\!\left(2\log^2 L + \log^2 l\right) + \frac{5}{4}(2\log L + 3\log l) + 5,$$

and exceeds

$$A\!\left(L - \frac{6}{5}l\right) - A\!\left(\frac{12}{5}L^{\frac{1}{2}} - l^{\frac{1}{2}}\right) - \frac{5}{8\log 6}\!\left(\log^2 L + \log^2 l\right) - \frac{5}{4}(3\log L + 2\log l) - 5.$$

[Translator's note: as printed in the 1852 text; the coefficient $2$ before $\log^2 l$ is omitted
here, though it is correctly restored two lines below in the lower bound for $m$:
$\log^2 L + 2\log^2 l$.]

Hence

$$m < \frac{A\!\left(\frac{6}{5}L - l\right) - A\!\left(L^{\frac{1}{2}} - \frac{12}{5}l^{\frac{1}{2}}\right) + \frac{5}{8\log 6}\!\left(2\log^2 L + \log^2 l\right) + \frac{5}{4}(2\log L + 3\log l) + 5}{\log l},$$

$$m > \frac{A\!\left(L - \frac{6}{5}l\right) - A\!\left(\frac{12}{5}L^{\frac{1}{2}} - l^{\frac{1}{2}}\right) - \frac{5}{8\log 6}\!\left(\log^2 L + 2\log^2 l\right) - \frac{5}{4}(3\log L + 2\log l) - 5}{\log L}.$$

Thus we find two limits between which falls the quantity $m$, denoting how many prime numbers are
greater than $l$ but do not exceed $L$. The last of these formulas proves to us that, within the
limits $l$ and $L$, one finds more than $k$ prime numbers if $k$, $L$, and $l$ satisfy this
condition

$$k < \frac{A\!\left(L - \frac{6}{5}l\right) - A\!\left(\frac{12}{5}L^{\frac{1}{2}} - l^{\frac{1}{2}}\right) - \frac{5}{8\log 6}\!\left(\log^2 L + 2\log^2 l\right) - \frac{5}{4}(3\log L + 2\log l) - 5}{\log L},$$

and since $l < L$, one satisfies this condition by setting

$$k = \frac{A\!\left(L - \frac{6}{5}l\right) - \frac{12}{5}A L^{\frac{1}{2}} - \frac{5}{8\log 6}\!\left(\log^2 L + 2\log^2 L\right) - \frac{5}{4}(3\log L + 2\log L) - 5}{\log L},$$

and, consequently, by taking

$$l = \frac{5}{6}L - 2 L^{\frac{1}{2}} - \frac{25\log^2 L}{16\log 6 \cdot A} - \frac{5}{6A}\!\left(\frac{25}{4} + k\right)\log L - \frac{25}{6A}.$$

[p. 381]

Therefore, if one takes this value of $l$, one is sure to find more than $k$ prime numbers within
the limits $l$ and $L$. One must also adjoin the condition that $l$ and $L$ are not less than $1$,
which we assumed with respect to $x$ in treating the function $\theta(x)$.

In the particular case $k = 0$, we conclude that there is necessarily a prime number contained
within the limits $l$ and $L$ if one takes

$$l = \frac{5}{6}L - 2 L^{\frac{1}{2}} - \frac{25\log^2 L}{16\log 6 \cdot A} - \frac{125\log L}{24A} - \frac{25}{6A}.$$

This leads us very simply to prove rigorously the cited *postulatum* of M. Bertrand. It is not
difficult to verify that the limits $a$ and $2a - 2$, in the case $a > 160$, contain these two
limits

$$l = \frac{5}{6}L - 2 L^{\frac{1}{2}} - \frac{25\log^2 L}{16\log 6 \cdot A} - \frac{125\log L}{24A} - \frac{25}{6A},\qquad L,$$

$L$ being a suitably chosen value. Indeed, for these limits to fall between

$$a,\qquad 2a - 2,$$

one need only verify these conditions:

$$2a - 2 > L,$$

$$a < \frac{5}{6}L - 2 L^{\frac{1}{2}} - \frac{25\log^2 L}{16\log 6 \cdot A} - \frac{125\log L}{24A} - \frac{25}{6A}.$$

Now one evidently satisfies the first by taking $L = 2a - 3$. As for the second, it becomes, for
$L = 2a - 3$,

$$a < \frac{5}{6}(2a - 3) - 2\sqrt{2a - 3} - \frac{25\log^2(2a - 3)}{16\log 6 \cdot A} - \frac{125\log(2a - 3)}{24A} - \frac{25}{6A},$$

which is true for all values of $a$ that surpass the largest root of the equation

$$x = \frac{5}{6}(2x - 3) - 2\sqrt{2x - 3} - \frac{25\log^2(2x - 3)}{16\log 6 \cdot A} - \frac{125\log(2x - 3)}{24A} - \frac{25}{6A},$$

and this root we find to lie between the limits $159$ and $160$.

[p. 382]

Hence, whenever $a$ exceeds $160$, one can assign between $a$ and $2a - 2$ two new limits

$$l = \frac{5}{6}L - 2 L^{\frac{1}{2}} - \frac{25\log^2 L}{16\log 6 \cdot A} - \frac{125\log L}{24A} - \frac{25}{6A},\qquad L,$$

and since these necessarily contain a prime number, one will be certain to find a prime number
which exceeds $a$ and remains less than $2a - 2$, which proves M. Bertrand's *postulatum* for all
values of $a$ exceeding $160$. As for values of $a$ that are not greater than $160$, this
*postulatum* is verified directly with the aid of the Tables of prime numbers.

---

### § VII.

By means of the function $\theta(x)$ that we use to denote the sum of the logarithms of all prime
numbers not exceeding $x$, one can easily express the sum

$$F(\alpha) + F(\beta) + F(\gamma) + \cdots + F(\rho) = U,$$

where $\alpha, \beta, \gamma, \ldots, \rho$ are the prime numbers contained within the given
limits. Indeed, if $\alpha, \beta, \gamma, \ldots, \rho$ are contained within the limits $l$ and
$L$, this sum can be expressed thus:

$$\begin{aligned}
&\phantom{+{}} \frac{\theta(l) - \theta(l - 1)}{\log l} F(l) + \frac{\theta(l + 1) - \theta(l)}{\log(l + 1)} F(l + 1) \\
&+ \frac{\theta(l + 2) - \theta(l + 1)}{\log(l + 2)} F(l + 2) + \cdots + \frac{\theta(L) - \theta(L - 1)}{\log L} F(L);
\end{aligned}$$

for, in general, the function $\frac{\theta(x) - \theta(x - 1)}{\log x}$, for integer $x$, reduces
to $0$ if $x$ is a composite number, and to $1$ if $x$ is a prime number. Hence

$$\begin{aligned}
U &= \frac{\theta(l) - \theta(l - 1)}{\log l} F(l) + \frac{\theta(l + 1) - \theta(l)}{\log(l + 1)} F(l + 1) \\
&\phantom{={}} + \frac{\theta(l + 2) - \theta(l + 1)}{\log(l + 2)} F(l + 2) + \cdots + \frac{\theta(L) - \theta(L - 1)}{\log L} F(L),
\end{aligned}$$

[p. 383]

or, what amounts to the same thing,

$$\begin{aligned}
U &= -\theta(l - 1)\frac{F(l)}{\log l} + \left[\frac{F(l)}{\log l} - \frac{F(l + 1)}{\log(l + 1)}\right]\theta(l) \\
&\phantom{={}} + \left[\frac{F(l + 1)}{\log(l + 1)} - \frac{F(l + 2)}{\log(l + 2)}\right]\theta(l + 1) + \cdots \\
&\phantom{={}} + \left[\frac{F(L)}{\log L} - \frac{F(L + 1)}{\log(L + 1)}\right]\theta(L) + \frac{F(L + 1)}{\log(L + 1)}\theta(L).
\end{aligned}$$

Now, if we suppose that the function $\frac{F(x)}{\log x}$, within the limits $x = l - 1$ and
$x = L + 1$, remains constantly positive and decreasing, the sign of $\theta(l - 1)$ in the
expression for $U$ will be $-$, and the sign of each of the functions

$$\theta(l),\quad \theta(l + 1),\quad \ldots,\quad \theta(L)$$

will be $+$. Consequently, by inequalities (7), and setting, for brevity,

$$\left\{
\begin{aligned}
\theta_1(x) &= \frac{6}{5}Ax - A x^{\frac{1}{2}} + \frac{5}{4\log 6}\log^2 x + \frac{5}{2}\log x + 2, \\
\theta_2(x) &= Ax - \frac{12}{5}A x^{\frac{1}{2}} - \frac{5}{8\log 6}\log^2 x - \frac{15}{4}\log x - 3,
\end{aligned}
\right. \tag{8}$$

we shall obtain a value less than $U$ if, in its expression, we replace $\theta(l - 1)$ by
$\theta_1(l - 1)$, and $\theta(l), \theta(l + 1), \ldots, \theta(L)$ by
$\theta_2(l), \theta_2(l + 1), \ldots, \theta_2(L)$. On the contrary, by replacing $\theta(l - 1)$
by $\theta_2(l - 1)$, and $\theta(l), \theta(l + 1), \ldots, \theta(L)$ by
$\theta_1(l), \theta_1(l + 1), \ldots, \theta_1(L)$, we shall find a value greater than $U$. Hence

$$\begin{aligned}
U &> -\theta_1(l - 1)\frac{F(l)}{\log l} + \left[\frac{F(l)}{\log l} - \frac{F(l + 1)}{\log(l + 1)}\right]\theta_2(l) \\
&\phantom{{}>{}} + \left[\frac{F(l + 1)}{\log(l + 1)} - \frac{F(l + 2)}{\log(l + 2)}\right]\theta_2(l + 1) + \cdots \\
&\phantom{{}>{}} + \left[\frac{F(L)}{\log L} - \frac{F(L + 1)}{\log(L + 1)}\right]\theta_2(L) + \frac{F(L + 1)}{\log(L + 1)}\theta_2(L), \\[6pt]
U &< -\theta_2(l - 1)\frac{F(l)}{\log l} + \left[\frac{F(l)}{\log l} - \frac{F(l + 1)}{\log(l + 1)}\right]\theta_1(l) \\
&\phantom{{}<{}} + \left[\frac{F(l + 1)}{\log(l + 1)} - \frac{F(l + 2)}{\log(l + 2)}\right]\theta_1(l + 1) + \cdots \\
&\phantom{{}<{}} + \left[\frac{F(L)}{\log L} - \frac{F(L + 1)}{\log(L + 1)}\right]\theta_1(L) + \frac{F(L + 1)}{\log(L + 1)}\theta_1(L),
\end{aligned}$$

[Translator's note: in the last lines of both displays above, the 1852 print writes $\theta_2 L$ and
$\theta_1 L$ without parentheses around $L$.]

[p. 384]

and since the right-hand sides are identical with the sums

$$\theta_2(l - 1)\frac{F(l)}{\log l} - \theta_1(l - 1)\frac{F(l)}{\log l} + \sum_{x=l}^{x=L} F(x)\frac{\theta_2(x) - \theta_2(x - 1)}{\log x},$$

$$\theta_1(l - 1)\frac{F(l)}{\log l} - \theta_2(l - 1)\frac{F(l)}{\log l} + \sum_{x=l}^{x=L} F(x)\frac{\theta_1(x) - \theta_1(x - 1)}{\log x},$$

we shall conclude from this

$$\left\{
\begin{aligned}
U &> \theta_2(l - 1)\frac{F(l)}{\log l} - \theta_1(l - 1)\frac{F(l)}{\log l} + \sum_{x=l}^{x=L} F(x)\frac{\theta_2(x) - \theta_2(x - 1)}{\log x}, \\
U &< \theta_1(l - 1)\frac{F(l)}{\log l} - \theta_2(l - 1)\frac{F(l)}{\log l} + \sum_{x=l}^{x=L} F(x)\frac{\theta_1(x) - \theta_1(x - 1)}{\log x}.
\end{aligned}
\right. \tag{9}$$

From the formulas we have just found, it is not difficult to prove this theorem:

**THEOREM.** *If the function $F(x)$, past a certain limit of $x$, remains positive, the
convergence of the series*

$$\frac{F(2)}{\log 2} + \frac{F(3)}{\log 3} + \frac{F(4)}{\log 4} + \frac{F(5)}{\log 5} + \frac{F(6)}{\log 6} + \cdots$$

*is a necessary and sufficient condition for the series*

$$F(2) + F(3) + F(5) + F(7) + F(11) + F(13) + \cdots$$

*to be likewise convergent.*

[Translator's note: the statement of the theorem omits the monotonicity condition that
$F(x)/\log x$ be decreasing past some limit, which is immediately assumed in the first sentence of
the proof below and is necessary for the theorem to hold.]

*Proof.* Suppose that $l$ is the limit of $x$ above which $F(x)$ keeps the sign $+$,
$\frac{F(x)}{\log x}$ [printed $\frac{Fx}{\log x}$] representing a decreasing function, and that
$\alpha, \beta, \gamma, \ldots, \rho$ are the prime numbers contained within the limits $l$ and $L$.
Setting

$$\begin{aligned}
S &= F(2) + F(3) + F(5) + \cdots + F(\alpha) + F(\beta) + F(\gamma) + \cdots \\
&\phantom{={}} + F(\rho) = S_0 + F(\alpha) + F(\beta) + F(\gamma) + \cdots + F(\rho),
\end{aligned}$$

[p. 385]

we shall conclude by equation (9),

$$\begin{aligned}
S &> S_0 + \theta_2(l - 1)\frac{F(l)}{\log l} - \theta_1(l - 1)\frac{F(l)}{\log l} + \sum_{x=l}^{x=L} F(x)\frac{\theta_2(x) - \theta_2(x - 1)}{\log x}, \\
S &< S_0 + \theta_1(l - 1)\frac{F(l)}{\log l} - \theta_2(l - 1)\frac{F(l)}{\log l} + \sum_{x=l}^{x=L} F(x)\frac{\theta_1(x) - \theta_1(x - 1)}{\log x}.
\end{aligned}$$

These inequalities show that, in the case where the expressions

$$\sum_{x=l}^{x=L} F(x)\frac{\theta_2(x) - \theta_2(x - 1)}{\log x},\qquad \sum_{x=l}^{x=L} F(x)\frac{\theta_1(x) - \theta_1(x - 1)}{\log x},$$

remain finite for $L = \infty$, the series

$$F(2) + F(3) + F(5) + F(7) + \cdots$$

will be convergent; on the contrary, if the supposition $L = \infty$ makes the value of these
expressions infinite, the series

$$F(2) + F(3) + F(5) + F(7) + \cdots$$

will be divergent.

Substituting the values of $\theta_1(x)$, $\theta_2(x)$ from equation (8) into the preceding
expressions reduces them to

$$\sum_{x=l}^{x=L} \left\{
\begin{aligned}
&A - \frac{12}{5}A(\sqrt{x} - \sqrt{x - 1}) - \frac{5}{8\log 6}\left[\log^2 x - \log^2(x - 1)\right] \\
&- \frac{15}{4}\left[\log x - \log(x - 1)\right]
\end{aligned}
\right\} \frac{F(x)}{\log x},$$

$$\sum_{x=l}^{x=L} \left\{
\begin{aligned}
&\frac{6}{5}A - A(\sqrt{x} - \sqrt{x - 1}) + \frac{5}{4\log 6}\left[\log^2 x - \log^2(x - 1)\right] \\
&+ \frac{5}{2}\left[\log x - \log(x - 1)\right]
\end{aligned}
\right\} \frac{F(x)}{\log x},$$

and since the functions

$$\sqrt{x} - \sqrt{x - 1},\qquad \log^2 x - \log^2(x - 1),\qquad \log x - \log(x - 1),$$

become infinitely small for very large values of $x$,

[p. 386]

we conclude that in the case where

$$\sum_{x=l}^{x=\infty} \frac{F(x)}{\log x}$$

has a finite value, the expressions

$$\sum_{x=l}^{x=L} F(x)\frac{\theta_1(x) - \theta_1(x - 1)}{\log x},\qquad \sum_{x=l}^{x=L} F(x)\frac{\theta_2(x) - \theta_2(x - 1)}{\log x},$$

for $L = \infty$, will likewise be finite; on the contrary, for $L = \infty$, they will be
infinitely large if the sum

$$\sum_{x=l}^{x=L} \frac{F(x)}{\log x},$$

as $L$ increases, converges toward infinity. Now the first case always takes place if the series

$$\frac{F(2)}{\log 2} + \frac{F(3)}{\log 3} + \frac{F(4)}{\log 4} + \frac{F(5)}{\log 5} + \frac{F(6)}{\log 6} + \cdots$$

is convergent, and the second presupposes the divergence of this series, which proves the theorem
stated. Thus we conclude from this that the series

$$\frac{1}{2\log 2} + \frac{1}{3\log 3} + \frac{1}{5\log 5} + \frac{1}{7\log 7} + \frac{1}{11\log 11} + \cdots,$$

$$\begin{aligned}
&\frac{1}{2\log^2(\log 2)} + \frac{1}{3\log^2(\log 3)} + \frac{1}{5\log^2(\log 5)} + \frac{1}{7\log^2(\log 7)} \\
&\qquad + \frac{1}{11\log^2(\log 11)} + \cdots
\end{aligned}$$

are convergent, whereas the following two

$$\frac{1}{2} + \frac{1}{3} + \frac{1}{5} + \frac{1}{7} + \frac{1}{11} + \cdots,$$

$$\begin{aligned}
&\frac{1}{2\log(\log 2)} + \frac{1}{3\log(\log 3)} + \frac{1}{5\log(\log 5)} + \frac{1}{7\log(\log 7)} \\
&\qquad + \frac{1}{11\log(\log 11)} + \cdots
\end{aligned}$$

are divergent.

[p. 387]

---

### § VIII.

When the series

$$F(2) + F(3) + F(5) + F(7) + \cdots$$

is convergent, we shall find its value, to as great an approximation as one wishes, by computing
the sum of its first terms. Denoting by $S_0$ the sum of all terms that precede $F(\alpha)$,
$\alpha$ being the smallest of the prime numbers contained in the series

$$l,\quad l + 1,\quad l + 2,\quad \ldots,$$

and $l$ an integer above which all values of $x$ make $\frac{F(x)}{\log x}$ positive and
decreasing, we shall put the series

$$F(2) + F(3) + F(5) + F(7) + F(11) + \cdots = S$$

in this form:

$$S = S_0 + F(\alpha) + F(\beta) + F(\gamma) + \cdots = S_0 + U.$$

This established, we shall seek the limits between which $U$ falls by letting $L = \infty$ in
formulas (9). In this way we shall find

$$\left\{
\begin{aligned}
U &> \theta_2(l - 1)\frac{F(l)}{\log l} - \theta_1(l - 1)\frac{F(l)}{\log l} + \sum_{x=l}^{x=\infty} \frac{\theta_2(x) - \theta_2(x - 1)}{\log x} F(x), \\
U &< \theta_1(l - 1)\frac{F(l)}{\log l} - \theta_2(l - 1)\frac{F(l)}{\log l} + \sum_{x=l}^{x=\infty} \frac{\theta_1(x) - \theta_1(x - 1)}{\log x} F(x).
\end{aligned}
\right. \tag{10}$$

The half-sum of these expressions will give an approximate value of $U$, and their half-difference
will be the limit of the error of this value. This limit will be all the smaller as the number $l$,
and consequently the number of terms in the sum $S_0$, is more considerable.

To give an example of these computations, we shall seek the

[p. 388]

approximate value of the series

$$S = \frac{1}{2\log 2} + \frac{1}{3\log 3} + \frac{1}{5\log 5} + \frac{1}{7\log 7} + \frac{1}{11\log 11} + \cdots.$$

Taking

$$l = 100,$$

$$S_0 = \frac{1}{2\log 2} + \frac{1}{3\log 3} + \frac{1}{5\log 5} + \frac{1}{7\log 7} + \frac{1}{11\log 11} + \cdots + \frac{1}{97\log 97},$$

$$S = S_0 + U,$$

$U$ being determined by the series

$$U = \frac{1}{101\log 101} + \frac{1}{103\log 103} + \frac{1}{107\log 107} + \cdots,$$

we shall find, by the Tables of prime numbers,

$$S_0 = 1{,}42,$$

and inequalities (10) for

$$F(x) = \frac{1}{x\log x},\qquad l = 100,$$

will give us

$$U > \frac{\theta_2(99)}{100\log^2 100} - \frac{\theta_1(99)}{100\log^2 100} + \sum_{x=100}^{x=\infty} \frac{\theta_2(x) - \theta_1(x - 1)}{x\log^2 x} > 0{,}14,$$

[Translator's note: as printed in the 1852 text; the numerator inside the sum should read
$\theta_2(x) - \theta_2(x - 1)$, matching Eq. (10).]

$$U < \frac{\theta_1(99)}{100\log^2 100} - \frac{\theta_2(99)}{100\log^2 100} + \sum_{x=100}^{x=\infty} \frac{\theta_1(x) - \theta_1(x - 1)}{x\log^2 x} < 0{,}28.$$

From these inequalities we conclude that the value of $U$ differs from

$$\frac{0{,}28 + 0{,}14}{2} = 0{,}21$$

by a quantity smaller than

$$\frac{0{,}28 - 0{,}14}{2} = 0{,}07.$$

Hence

$$1{,}42 + 0{,}21 = 1{,}63$$

[p. 389]

will be the value of the series

$$\frac{1}{2\log 2} + \frac{1}{3\log 3} + \frac{1}{5\log 5} + \frac{1}{7\log 7} + \frac{1}{11\log 11} + \cdots,$$

accurate to within $0{,}1$.

---

### § IX.

The totality of prime numbers contained within given limits is deduced, as a special case, from the
value of the series

$$F(\alpha) + F(\beta) + F(\gamma) + \cdots + F(\rho),$$

which we have examined in the preceding paragraphs. Indeed, if one takes

$$F(x) = 1,$$

the sum

$$F(\alpha) + F(\beta) + F(\gamma) + \cdots + F(\rho)$$

will reduce to as many units as there are terms in the series of prime numbers

$$\alpha,\quad \beta,\quad \gamma,\quad \ldots,\quad \rho.$$

Thus formulas (9), in the case $F(x) = 1$, will determine the limits between which falls the
totality of prime numbers contained between $l$ and $L$. These limits are narrower than those we
found in § VI by virtue of the inequalities satisfied by the function $\theta(x)$. In the
particular case $l = 2$, we find that

$$\left\{
\begin{aligned}
&\frac{\theta_2(1)}{\log 2} - \frac{\theta_1(1)}{\log 2} + \sum_{x=2}^{x=L} \frac{\theta_2(x) - \theta_2(x - 1)}{\log x}, \\
&\frac{\theta_1(1)}{\log 2} - \frac{\theta_2(1)}{\log 2} + \sum_{x=2}^{x=L} \frac{\theta_1(x) - \theta_1(x - 1)}{\log x}
\end{aligned}
\right. \tag{11}$$

are limits between which falls the totality of prime numbers from $2$ to $L$, or, what amounts to
the same thing, the totality of

[p. 390]

prime numbers not exceeding $L$. By computing the half-sum of these limits (11), we shall obtain an
approximate value of the totality of prime numbers not exceeding $L$. As for the error of this
value, it cannot surpass the half-difference of expressions (11). By very simple computations, one
finds that the ratio of the half-difference of expressions (11) to their half-sum becomes equal to
$\frac{1}{11}$ when one lets $L = \infty$. Hence, for very large values of $L$, this ratio will be
less than $\frac{1}{10}$, and consequently, if one computes by our formulas the totality of prime
numbers not exceeding a given, very large limit, the error will be less than $\frac{1}{10}$ of the
sought quantity.

---

($^*$) *Journal de l'École Polytechnique*, xxx$^e$ cahier.
