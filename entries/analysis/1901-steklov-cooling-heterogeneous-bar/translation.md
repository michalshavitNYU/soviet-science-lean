<!-- AI-drafted translation from the French; section, equation, and footnote numbers follow the original. -->

*Translated from the French original in* Annales de la Faculté des Sciences de Toulouse, *2e série,
tome 3, n° 3 (1901), pp. 281–313, read from the page images of the
[NUMDAM scan](https://www.numdam.org/item/AFST_1901_2_3_3_281_0/) (pages 2–34 of the PDF).
Draft translation by Gemini (AI), not yet checked by a second reader. Footnotes are numbered
consecutively across the memoir (the original restarts footnote numbering on each page). Apparent
misprints in the original are preserved and flagged in [square-bracketed translator's notes].*

**PROBLEM OF COOLING OF A HETEROGENEOUS BAR,**

**BY M. W. STEKLOFF.**

---

**1.** The object of this Memoir is to study the classical problem of cooling of a heterogeneous
bar and to generalize certain theorems that I stated in 1898 in the *Comptes rendus de l'Académie
des Sciences* (¹).

Let us take the direction of the bar as the $\xi$-axis; let $0$ and $X$ be the coordinates of the
endpoints of the bar.

The problem reduces to the integration of the partial differential equation

$$g \frac{\partial U}{\partial t} = \frac{\partial}{\partial \xi} n \frac{\partial U}{\partial \xi} - l U, \tag{1}$$

joined to the conditions

$$\begin{cases} n \dfrac{\partial U}{\partial \xi} - h U = 0 & \text{for } \xi = 0, \\[6pt] n \dfrac{\partial U}{\partial \xi} + H U = 0 & \text{for } \xi = X, \end{cases} \tag{2}$$

$$U = f(\xi) \quad \text{for } t = 0. \tag{3}$$

In these equations, $t$ denotes time, $U$ the temperature of the bar, $g$ the specific heat, $n$
the coefficient of conductivity, $l$ the coefficient of emissivity in each cross-section of the
bar; $h$ and $H$ are positive constants, $f(\xi)$ is a given function of the variable $\xi$ in the
interval from $0$ to $X$.

As for $g, n, l$, they remain positive in the interval considered.

Let us remark further that $g$ and $n$ *do not vanish* in this interval.

Let us put

$$U = A e^{-kt} V,$$

$V$ being a function independent of $t$, $A$ being an arbitrary constant, $k$ being a positive
number.

The problem will reduce to the integration of the equation

$$\frac{d}{d\xi} n \frac{dV}{d\xi} + (g k - l) V = 0, \tag{4}$$

joined to the boundary conditions

$$\begin{cases} n \dfrac{dV}{d\xi} - h V = 0 & \text{for } \xi = 0, \\[6pt] n \dfrac{dV}{d\xi} + H V = 0 & \text{for } \xi = X. \end{cases} \tag{5}$$

There exists an infinity of positive numbers

$$k_1,\quad k_2,\quad k_3,\quad \ldots,\quad k_n,\quad \ldots,$$

and corresponding functions

$$V_1,\quad V_2,\quad V_3,\quad \ldots,\quad V_n,\quad \ldots,$$

satisfying equations (4) and (5).

The solution of the problem will be represented in the form of the series

$$U = \sum_{n=1}^{\infty} A_n e^{-k_n t} V_n,$$

if we choose the $A_n$ ($n = 1, 2, \ldots$) so that one has

$$\sum_{n=1}^{\infty} A_n V_n = f(\xi)$$

in the interval from $0$ to $X$.

The existence of the numbers $k_n$ ($n = 1, 2, \ldots$) was proved for the first time by Liouville
and Sturm (in 1836 in the *Journal de Liouville*, vol. I), but the problem of expanding an
arbitrary function in a series proceeding according to the functions $V_n$ has so far been solved
with full rigor only in a few particular cases (²).

The general solution of this problem, under certain fairly general conditions on the given
function $f$, will be the object of the Memoir that follows.

---

**2.** Let us put

$$dx = \frac{d\xi}{n},$$

and take $x$ as the new independent variable.

Let us put further

$$p_1(\xi) = n g, \qquad q_1(\xi) = n l,$$

$p_1(\xi)$ and $q_1(\xi)$ being positive functions, the first of which does not vanish in the
interval $(0, X)$.

Let us denote by $p$ and $q$ what $p_1(\xi)$ and $q_1(\xi)$ become when $\xi$ is replaced by its
expression in terms of $x$.

Equation (4) then becomes

$$\frac{d^2 V}{dx^2} + (k p - q) V = 0. \tag{6}$$

Let us denote by $a$ and $b$ the values of $x$ corresponding to $\xi = 0$ and $\xi = X$.

The boundary conditions (5) will be transformed into the following:

$$\begin{cases} \dfrac{dV}{dx} - h V = 0 & \text{for } x = a, \\[6pt] \dfrac{dV}{dx} + H V = 0 & \text{for } x = b. \end{cases} \tag{7}$$

It is clear that

$$a \geqq 0, \qquad b > 0, \qquad b - a > 0.$$

---

**3.** Let us denote, in general, by $F'$ and $F''$ the derivatives of the first and second order
of any function $F$.

Consider the equation

$$V'' - q V + f = 0, \qquad a < x < b, \tag{8}$$

joined to the conditions

$$\begin{aligned} V'(a) - h V(a) &= 0, \\ V'(b) + H V(b) &= 0, \end{aligned} \tag{9}$$

$f$ being any function continuous in the interval $(a, b)$.

Let us denote by $v_1, v_2$ two independent solutions of the equation

$$V'' - q V = 0. \tag{10}$$

The general integral of equation (8) will be given by the formula

$$V = M_1 v_1 + M_2 v_2,$$

where

$$\begin{aligned} M_1 &= C_1 + \int_a^x \frac{f v_2}{\Delta}\,dx, \\ M_2 &= C_2 - \int_a^x \frac{f v_1}{\Delta}\,dx, \end{aligned}$$

$C_1$ and $C_2$ being arbitrary constants,

$$\Delta = \begin{vmatrix} v_1 & v_2 \\ v_1' & v_2' \end{vmatrix} = \text{const.},$$

by Liouville's theorem.

It remains only to satisfy conditions (9).

Let us put, for brevity,

$$\Delta\, m(x) = v_1 \int_a^x f v_2\,dx - v_2 \int_a^x f v_1\,dx.$$

One can write

$$V = C_1 v_1 + C_2 v_2 + m(x).$$

It is evident that

$$m(a) = 0, \qquad m'(a) = 0.$$

Substituting this expression for $V$ into (9), there will come

$$\begin{aligned} C_1 [v_1'(a) - h v_1(a)] + C_2 [v_2'(a) - h v_2(a)] &= 0, \\ C_1 [v_1'(b) + H v_1(b)] + C_2 [v_2'(b) + H v_2(b)] &= n(b), \end{aligned}$$

where we have put

$$-n(b) = m'(b) + H m(b).$$

One can always assume that the determinant

$$D = \begin{vmatrix} v_1'(a) - h v_1(a) & v_2'(a) - h v_2(a) \\ v_1'(b) + H v_1(b) & v_2'(b) + H v_2(b) \end{vmatrix}$$

is different from zero.

One then finds

$$\begin{aligned} C_1 &= -\frac{v_2'(a) - h v_2(a)}{D} n(b) = A_1 n(b), \\ C_2 &= \phantom{-}\frac{v_1'(a) - h v_1(a)}{D} n(b) = A_2 n(b). \end{aligned}$$

The sought integral of equation (8) will be represented in the following form:

$$V = A_1 n(b) v_1 + A_2 n(b) v_2 + m(x).$$

Let us denote by $M$ the maximum of the absolute values of $v_1, v_2, v_1'$ and $v_2'$ in the
interval $(a, b)$.

One has

$$\begin{aligned} |m(x)| &< \frac{2 M^2}{|\Delta|} \int_a^x |f|\,dx < \frac{2 M^2 \sqrt{b - a}}{|\Delta|} \left(\int_a^b f^2\,dx\right)^{\frac{1}{2}}, \\ |m'(x)| &< \frac{2 M^2}{|\Delta|} \int_a^x |f|\,dx < \frac{2 M^2 \sqrt{b - a}}{|\Delta|} \left(\int_a^b f^2\,dx\right)^{\frac{1}{2}}. \end{aligned}$$

On the other hand,

$$|A_1 n(b) v_1| < |A_1| M \bigl[|m'(b)| + H |m(b)|\bigr].$$

Consequently,

$$|A_1 n(b) v_1| < Q_1 \left(\int_a^b f^2\,dx\right)^{\frac{1}{2}},$$

$Q_1$ being a fixed number independent of $f$.

We shall find similarly

$$|A_2 n(b) v_2| < Q_1 \left(\int_a^b f^2\,dx\right)^{\frac{1}{2}}.$$

It follows that

$$V^2 < Q \int_a^b f^2\,dx, \tag{11}$$

$Q$ being a number of the same kind as $Q_1$.

---

**4.** This being established, let us consider the equation

$$V'' + (k p - q) V + f = 0, \tag{12}$$

joined to the conditions

$$\begin{cases} V'(a) - h V(a) = 0, \\ V'(b) + H V(b) = 0. \end{cases} \tag{13}$$

Let us propose to expand $V$ in increasing powers of $k$:

$$V = v_0 + k v_1 + k^2 v_2 + \ldots + k^n v_n + \ldots.$$

One finds the equations

$$\begin{cases} v_0'' - q v_0 + f = 0 \\ v_n'' - q v_n + p v_{n-1} = 0 \end{cases} \qquad (a < x < b), \tag{14}$$

with the boundary conditions

$$\begin{cases} v_n'(a) - h v_n(a) = 0 \\ v_n'(b) + H v_n(b) = 0 \end{cases} \qquad (n = 0, 1, 2, \ldots). \tag{15}$$

One can calculate all the $v_n$ ($n = 0, 1, 2, \ldots$) by the method indicated in the preceding
section.

Consider the integral

$$W_{m,n} = \int_a^b p v_m v_n\,dx.$$

It is easy to prove that

$$W_{m,n} = W_{m+1, n-1} = \ldots = W_{m+s, n-s}, \tag{16}$$

$s$ being any integer smaller than $n$ [Translator's note: or equal to $n$].

One has, indeed, by virtue of (14),

$$W_{m,n} = \int_a^b q v_{m+1} v_n\,dx - \int_a^b v_n v_{m+1}''\,dx; \tag{17}$$

but

$$\begin{aligned} \int_a^b v_n v_{m+1}''\,dx &= [v_n v_{m+1}']_a^b - \int_a^b v_n' v_{m+1}'\,dx, \\ \int_a^b v_n' v_{m+1}'\,dx &= [v_n' v_{m+1}]_a^b - \int_a^b v_{m+1} v_n''\,dx \\ &= [v_n' v_{m+1}]_a^b - \int_a^b q v_{m+1} v_n\,dx + \int_a^b p v_{m+1} v_n\,dx; \end{aligned}$$

[Translator's note: in the last integral above, $v_n$ is a misprint for $v_{n-1}$, since
$v_n'' = q v_n - p v_{n-1}$ by (14). The same misprint repeats in the next two displays.]
that is to say,

$$\int_a^b v_n v_{m+1}''\,dx = \int_a^b q v_{m+1} v_n\,dx - \int_a^b p v_{m+1} v_n\,dx,$$

since, by virtue of (15),

$$[v_n' v_{m+1} - v_n v_{m+1}']_a^b = 0.$$

The integral (17) will therefore become

$$W_{m,n} = \int_a^b p v_{m+1} v_n\,dx = W_{m+1, n-1},$$

which proves the equalities (17) [Translator's note: as printed; should refer to (16)].

Let us now put

$$m + n = 2s;$$

there will come

$$W_{m,n} = \int_a^b p V_s^2\,dx > 0.$$

[Translator's note: printed with capital $V_s$ instead of lowercase $v_s$.]

We shall denote this integral simply by $W_{2s}$.

Let us next put

$$m + n = 2s - 1.$$

One will have

$$W_{m,n} = \int_a^b p v_{s-1} v_s\,dx. \tag{18}$$

We shall denote this integral by $W_{2s-1}$.

It is easy to see that *all the $W_k$ ($k = 0, 1, 2, \ldots$) are positive.*

One has, indeed,

$$\begin{aligned} W_{2s-1} &= \int_a^b p v_{s-1} v_s\,dx = \int_a^b v_s (q v_s - v_s'')\,dx \\ &= \int_a^b q v_s^2\,dx - [v_s v_s']_a^b + \int_a^b (v_s')^2\,dx > 0, \end{aligned} \tag{18'}$$

since, by virtue of (15),

$$-[v_s v_s']_a^b = H v_s^2(b) + h v_s^2(a) > 0.$$

---

**5.** Equality (18) [Translator's note: by (16), $W_{2s} = W_{s-1, s+1} = \int_a^b p v_{s-1} v_{s+1}\,dx$, to which Cauchy–Schwarz is applied] immediately gives

$$W_{2s}^2 < W_{2s+2} W_{2s-2},$$

or

$$\frac{\sqrt{W_{2s}}}{\sqrt{W_{2s-2}}} < \frac{\sqrt{W_{2s+2}}}{\sqrt{W_{2s}}},$$

and this whatever the index $s$.

One has, on the other hand, taking into account inequality (11),

$$v_s^2 < Q \int_a^b p^2 v_{s-1}^2\,dx < Q B \int_a^b p v_{s-1}^2\,dx = Q B W_{2s-2}, \tag{19}$$

$B$ being the maximum of $p$ in the given interval.

From this inequality one deduces

$$W_{2s} < Q B^2 (b - a) W_{2s-2} = N^2 W_{2s-2},$$

and this whatever the index $s$.

One thus obtains the following inequalities:

$$\frac{\sqrt{W_2}}{\sqrt{W_0}} < \frac{\sqrt{W_4}}{\sqrt{W_2}} < \ldots < \frac{\sqrt{W_{2s}}}{\sqrt{W_{2s-2}}} < \ldots < N. \tag{20}$$

---

**6.** Let us now denote by $\rho$ the radius of convergence of the series

$$v_0 + k v_1 + k^2 v_2 + \ldots + k^n v_n + \ldots.$$

Inequality (19) teaches us that

$$\rho \geqq \lim_{n=\infty} \frac{\sqrt{W_{2n-2}}}{\sqrt{W_{2n}}}.$$

On the other hand, the same radius $\rho$ cannot exceed the radius of convergence of the series

$$\int_a^b p v_0^2\,dx + k \int_a^b p v_0 v_1\,dx + \ldots + k^n \int_a^b p v_0 v_n\,dx + \ldots,$$

which one can, relying on equalities (16), present in the following form:

$$W_0 + k W_1 + \ldots + k^n W_n + \ldots.$$

It follows that

$$\rho \leqq \lim_{k=\infty} \frac{\sqrt{W_{2n-2}}}{\sqrt{W_{2n}}}.$$

[Translator's note: printed $\lim_{k=\infty}$, a misprint for $\lim_{n=\infty}$.]

One therefore has precisely

$$\rho = \lim_{n=\infty} \frac{\sqrt{W_{2n-2}}}{\sqrt{W_{2n}}}.$$

One can therefore state the following theorem:

THEOREM. — *The integral of equation (12) satisfying the boundary conditions (13), considered as a
function of the parameter $k$, is a holomorphic function of $k$ inside the circle, described about
the point $k = 0$ as center, of radius*

$$\rho = \lim_{n=\infty} \frac{\sqrt{W_{2n-2}}}{\sqrt{W_{2n}}}.$$

---

**7.** Let us now treat the problem of integrating equation (12) from another point of view.

Let us denote by $w_1$ and $w_2$ two independent particular solutions of the equation

$$V'' + (k p - q) V = 0.$$

It is known that $w_1$ and $w_2$ are functions of $x$ and of $k$, continuous together with their
derivatives with respect to $x$ in the interval from $a$ to $b$ for all values of the parameter $k$.

The general integral of equation (12) will be represented in the form

$$V = D_1 w_1 + D_2 w_2,$$

where

$$\begin{aligned} D_1 &= C_1 + \int_a^x \frac{f w_2}{\Delta}\,dx, \\ D_2 &= C_2 - \int_a^x \frac{f w_1}{\Delta}\,dx, \end{aligned}$$

$C_1$ and $C_2$ being arbitrary constants,

$$\Delta = \begin{vmatrix} w_1 & w_2 \\ w_1' & w_2' \end{vmatrix} = \text{const.},$$

by Liouville's theorem.

One can therefore write

$$V = C_1 w_1 + C_2 w_2 + \mathcal{F}(x),$$

where we have put

$$\mathcal{F}(x) = w_1 \int_a^x \frac{f w_2}{\Delta}\,dx - w_2 \int_a^x \frac{f w_1}{\Delta}\,dx.$$

This expression for $V$ will satisfy conditions (13) if we put

$$\begin{aligned} C_1 [w_1'(a) - h w_1(a)] + C_2 [w_2'(a) - h w_2(a)] &= 0, \\ C_1 [w_1'(b) + H w_1(b)] + C_2 [w_2'(b) + H w_2(b)] &= k(b), \\ k(b) = -[\mathcal{F}'(b) + H \mathcal{F}(b)]. & \end{aligned}$$

These equations give

$$C_1 = \frac{Q_1}{\varpi(k)}, \qquad C_2 = \frac{Q_2}{\varpi(k)},$$

$Q_1$ and $Q_2$ being well-determined constants,

$$\varpi(k) = \begin{vmatrix} w_1'(a) - h w_1(a) & w_2'(a) - h w_2(a) \\ w_1'(b) + H w_1(b) & w_2'(b) + H w_2(b) \end{vmatrix}.$$

One can therefore write

$$V = \frac{Q_1 w_1 + Q_2 w_2}{\varpi(k)} + \mathcal{F}(x) = \frac{W}{\varpi(k)}, \tag{21}$$

$W$ being a function of $x$ and of $k$, holomorphic in $k$, however large $k$ may be.

It is known that the equation

$$\varpi(k) = 0$$

admits only an infinity of simple, real, and positive roots (³), which we shall denote successively
by

$$k_1,\quad k_2,\quad k_3,\quad \ldots,\quad k_n,\quad \ldots. \tag{22}$$

The functions $p, q$ and the constants $h, H$ being given, the numbers $k_n$ ($n = 1, 2, \ldots$)
will depend only on the interval $(a, b)$.

We have seen (theorem of §6) that the function $V$ can be holomorphic only for values of $k$
smaller than

$$\lim_{n=\infty} \frac{\sqrt{W_{2n-2}}}{\sqrt{W_{2n}}}.$$

On the other hand, $W$ is a function holomorphic in $k$ however large $k$ may be.

One immediately deduces the following theorem:

THEOREM. — *The integral of equation (12) satisfying conditions (13), considered as a function of
$k$, is a meromorphic function of $k$ having only simple, real, and positive poles which all belong
to the sequence of numbers $k_n$ ($n = 1, 2, \ldots$).*

---

**8.** The function $W$ [in formula (21)] evidently satisfies the equation

$$W'' + (k p - q) W + f \varpi(k) = 0,$$

and the boundary conditions

$$\begin{aligned} W'(a) - h W(a) &= 0, \\ W'(b) + H W(b) &= 0. \end{aligned}$$

If one puts

$$k = k_n,$$

$k_n$ being any number of the sequence (22), one obtains a function $V_n$ satisfying the conditions

$$\begin{aligned} V_n'' + (k_n p - q) V_n &= 0, \qquad a < x < b, \\ V_n'(a) - h V_n(a) &= 0, \\ V_n'(b) + H V_n(b) &= 0. \end{aligned}$$

One thus recovers this known theorem:

THEOREM. — *Every given interval $a, b$ gives rise to an infinity of positive numbers*

$$k_1,\quad k_2,\quad \ldots,\quad k_n,\quad \ldots,$$

*and corresponding functions*

$$V_1,\quad V_2,\quad \ldots,\quad V_n,\quad \ldots$$

*satisfying the equations*

$$V_n'' + (k_n p - q) V_n = 0, \qquad a < x < b \qquad (n = 1, 2, \ldots) \tag{23}$$

*joined to the boundary conditions*

$$\begin{cases} V_n'(a) - h V_n(a) = 0 \\ V_n'(b) + H V_n(b) = 0 \end{cases} \qquad (n = 1, 2, \ldots). \tag{24}$$

*The constants $h, H$ and the functions $p, q$ being given, the numbers $k_n$ ($n = 1, 2, \ldots$)
will depend only on the interval $(a, b)$.*

*Each of the functions $V_n$ will be well determined if we add further the following condition:*

$$\int_a^b p V_n^2\,dx = 1 \qquad (n = 1, 2, \ldots). \tag{25}$$

*The functions $V_n$ ($n = 1, 2, \ldots$) satisfy the conditions*

$$\int_a^b p V_n V_m\,dx = 0 \qquad \text{if } m \gtrless n. \tag{26}$$

---

**9.** Let us now return to the particular solutions $v_1$ and $v_2$ of equation (10).

It is easy to see that the general integral of equation (23) can be represented in the following
form:

$$V_n = D_1 v_1 + D_2 v_2,$$

if one puts

$$\begin{aligned} D_1 &= C_1 + k_n \int_a^b \frac{p v_2 V_n}{\Delta}\,dx, \\ D_2 &= C_2 - k_n \int_a^b \frac{p v_1 V_n}{\Delta}\,dx. \end{aligned}$$

[Translator's note: the upper limits of integration in $D_1$ and $D_2$ are printed $b$ instead of
$x$; in $r(x)$ immediately below, they are correctly printed $x$.]

Let us put further

$$r(x) = k_n \left(v_1 \int_a^x \frac{p v_2 V_n}{\Delta}\,dx - v_2 \int_a^x \frac{p v_1 V_n}{\Delta}\,dx\right);$$

one will have

$$V_n = C_1 v_1 + C_2 v_2 + r(x). \tag{27}$$

Let us introduce the following notations:

$$\begin{aligned} a_1 &= v_1'(a) - h v_1(a), & a_2 &= v_2'(a) - h v_2(a), \\ b_1 &= v_1'(b) + H v_1(b), & b_2 &= v_2'(b) + H v_2(b), \end{aligned}$$

$$-s(b) = r'(b) + H r(b).$$

It is evident that it suffices to put

$$\begin{aligned} C_1 a_1 + C_2 a_2 &= 0, \\ C_1 b_1 + C_2 b_2 &= s(b) \end{aligned}$$

in order that conditions (24) be satisfied.

These equations give

$$C_1 = -\frac{a_2}{D} s(b), \qquad C_2 = \frac{a_1}{D} s(b),$$

where we have put

$$D = \begin{vmatrix} a_1 & a_2 \\ b_1 & b_2 \end{vmatrix}.$$

Substituting the found values of $C_1$ and $C_2$ into (27), there will come

$$V_n = k_n \left(M_1 \int_a^b p v_2 V_n\,dx - M_2 \int_a^b p v_1 V_n\,dx + \frac{v_1}{\Delta} \int_a^x p v_2 V_n\,dx - \frac{v_2}{\Delta} \int_a^x p v_1 V_n\,dx\right), \tag{28}$$

where

$$M_1 = \frac{b_1 (a_1 v_2 - a_2 v_1)}{D \Delta}, \qquad M_2 = \frac{b_2 (a_1 v_2 - a_2 v_1)}{D \Delta}.$$

From equality (28) one deduces, repeating the reasoning of §3,

$$|V_n| < N k_n, \tag{29}$$

$N$ being a fixed number.

---

**10.** Let $u$ and $V$ be two functions of $x$, continuous in the interval $(a, b)$.

Suppose further that $V$ does not vanish in this interval.

Consider the identity of M. E. Picard:

$$\frac{(V u' - V' u)^2}{V^2} + \frac{d}{dx}\left(\frac{u^2 V'}{V}\right) - \frac{u^2}{V}(V'' + k^2 V) = u'^2 - k^2 u^2, \tag{30}$$

$k$ being any constant.

Let us put

$$V = \frac{\sin k(b - x) - \sin k(a - x)}{\sin k(b - a)}.$$

The function $V$ satisfies the conditions

$$\begin{gathered} V'' + k^2 V = 0, \qquad a < x < b, \\ V(a) = 1, \qquad V(b) = 1, \end{gathered}$$

remains continuous, positive, and does not vanish in the interval $(a, b)$ for all positive values
of $k$ smaller than

$$\frac{\pi}{b - a}.$$

Identity (30) reduces to

$$\frac{(V u' - V' u)^2}{V^2} + \frac{d}{dx}\left(\frac{u^2 V'}{V}\right) = u'^2 - k^2 u^2,$$

holding whatever the function $u$.

This identity gives

$$\int_a^b \frac{(V u' - V' u)^2}{V^2}\,dx + \left[\frac{u^2 V'}{V}\right]_a^b = \int_a^b u'^2\,dx - k^2 \int_a^b u^2\,dx.$$

Suppose that $u$ vanishes for $x = a$ and for $x = b$.

One will have, from what we have said,

$$\int_a^b u'^2\,dx - k^2 \int_a^b u^2\,dx > 0$$

for all values of $k^2$ smaller than

$$\frac{\pi^2}{(b - a)^2},$$

that is to say,

$$K = \frac{\displaystyle\int_a^b u'^2\,dx}{\displaystyle\int_a^b u^2\,dx} \geqq \frac{\pi^2}{(b - a)^2}.$$

It is easy to prove that the number

$$\frac{\pi^2}{(b - a)^2}$$

represents the *exact lower bound* [*limite inférieure précise*] of the ratio $K$.

To be assured of this, it suffices to take for $u$ the function satisfying the conditions

$$\begin{gathered} u'' + \frac{\pi^2}{(b - a)^2} u = 0, \qquad a < x < b, \\ u(a) = 0, \qquad u(b) = 0, \end{gathered}$$

that is to say, the function

$$u = B \sin \frac{\pi(x - a)}{b - a},$$

$B$ being an arbitrary constant.

We can therefore state the following theorem:

THEOREM. — *The* EXACT *lower bound of the ratio*

$$\frac{\displaystyle\int_a^b u'^2\,dx}{\displaystyle\int_a^b u^2\,dx}$$

*is equal to*

$$\frac{\pi^2}{(b - a)^2},$$

*whatever the function $u$, continuous and admitting a derivative in the interval from $a$ to $b$
and vanishing at $a$ and $b$.*

---

**11.** Now let $u$ be a function satisfying the condition

$$\int_a^b u\,dx = 0. \tag{31}$$

Let us put

$$w = \int_a^x u\,dx.$$

It is clear that $w$ remains continuous, admits a derivative in the interval $(b, a)$ [Translator's
note: printed $(b, a)$ for $(a, b)$], and vanishes at $a$ and $b$.

One has, by the preceding theorem,

$$\frac{\displaystyle\int_a^b w'^2\,dx}{\displaystyle\int_a^b w^2\,dx} \geqq \frac{\pi^2}{(b - a)^2}. \tag{32}$$

On the other hand, assuming that $u$ admits a derivative in the interval $(a, b)$,

$$\int_a^b u^2\,dx = -\int_a^b w u'\,dx,$$

whence

$$\frac{\displaystyle\int_a^b u^2\,dx}{\displaystyle\int_a^b w^2\,dx} = \frac{\displaystyle\int_a^b w'^2\,dx}{\displaystyle\int_a^b w^2\,dx} \leqq \frac{\displaystyle\int_a^b u'^2\,dx}{\displaystyle\int_a^b u^2\,dx}.$$

One therefore has, by virtue of (32),

$$K = \frac{\displaystyle\int_a^b u'^2\,dx}{\displaystyle\int_a^b u^2\,dx} \geqq \frac{\pi^2}{(b - a)^2}.$$

It is easy to prove that the number

$$\frac{\pi^2}{(b - a)^2}$$

represents the *exact* lower bound of the ratio considered.

Let us take, indeed, for $u$ a function satisfying the conditions

$$\begin{gathered} u'' + k^2 u = 0, \qquad a < x < b, \\ u'(a) = 0, \qquad u'(b) = 0. \end{gathered}$$

Such a function exists for

$$k^2 = \frac{\pi^2}{(b - a)^2}$$

and evidently satisfies condition (31).

One finds in this case

$$K = \frac{\pi^2}{(b - a)^2}.$$

One thus arrives at the following theorem:

THEOREM. — *The exact lower bound of the ratio*

$$\frac{\displaystyle\int_a^b u'^2\,dx}{\displaystyle\int_a^b u^2\,dx}$$

*is equal to*

$$\frac{\pi^2}{(b - a)^2},$$

*whatever the function $u$, continuous, admitting a derivative in the interval $(a, b)$, and
satisfying the condition*

$$\int_a^b u\,dx = 0.$$

Let us remark that one could, by the indicated method, compute the exact lower bound of the
considered ratio in many other cases, but here we shall not treat this question.

---

**12.** Let us decompose the given interval $(a, b)$ into $n$ partial intervals

$$(a, a_1),\quad (a_1, a_2),\quad \ldots,\quad (a_s, a_{s+1}),\quad \ldots,\quad (a_{n-1}, b).$$

Suppose that $u$ satisfies the conditions

$$\int_a^{a_1} u\,dx = 0,\quad \ldots,\quad \int_{a_s}^{a_{s+1}} u\,dx = 0,\quad \ldots,\quad \int_{a_{n-1}}^b u\,dx = 0.$$

By the preceding theorem,

$$\frac{\displaystyle\int_{a_s}^{a_{s+1}} u'^2\,dx}{\displaystyle\int_{a_s}^{a_{s+1}} u^2\,dx} \geqq \frac{\pi^2}{(a_{s+1} - a_s)^2} = \frac{\pi^2}{l_s^2}. \tag{33}$$

On the other hand,

$$\frac{\displaystyle\int_a^b u'^2\,dx}{\displaystyle\int_a^b u^2\,dx} = \frac{\displaystyle\int_a^{a_1} u'^2\,dx + \int_{a_1}^{a_2} u'^2\,dx + \ldots + \int_{a_{n-1}}^b u'^2\,dx}{\displaystyle\int_a^{a_1} u^2\,dx + \int_{a_1}^{a_2} u^2\,dx + \ldots + \int_{a_{n-1}}^b u^2\,dx}.$$

It follows, by virtue of (33), that

$$\frac{\displaystyle\int_a^b u'^2\,dx}{\displaystyle\int_a^b u^2\,dx} > \frac{\pi_2}{l^2},$$

[Translator's note: printed $\pi_2$ for $\pi^2$, and strict inequality $>$ where $\geqq$ holds in
general.] $l$ being the largest of the numbers $l_s$ ($s = 1, 2, \ldots, n$) [Translator's note:
indexed $s = 0, 1, \ldots, n - 1$ below].

The following theorem is therefore proved:

THEOREM. — *Let $u$ be a function continuous and admitting a derivative in the given interval
$(a_0, a_n)$. Let us decompose this interval into $n$ partial intervals*

$$(a_s, a_{s+1}) \qquad (s = 0, 1, 2, \ldots, n - 1).$$

*If the function $u$ satisfies the conditions*

$$\int_{a_s}^{a_{s+1}} u\,dx = 0 \qquad (s = 0, 1, 2, \ldots, n - 1),$$

*the ratio*

$$\frac{\displaystyle\int_a^b u'^2\,dx}{\displaystyle\int_a^b u^2\,dx}$$

*will be greater than $\dfrac{\pi^2}{l^2}$, $l$ denoting the largest of the numbers*

$$a_{s+1} - a_s \qquad (s = 0, 1, 2, \ldots, n - 1).$$

If we supposed, for greater simplicity, that all the partial intervals are equal to one another,
one would have

$$\frac{\displaystyle\int_a^b u'^2\,dx}{\displaystyle\int_a^b u^2\,dx} > \frac{\pi^2 n^2}{(b - a)^2}. \tag{34}$$

---

**13.** Let us return to equation (12) of §4.

We know that $V$ will be holomorphic in $k$, provided that

$$|k| < \lim_{n=\infty} \frac{\sqrt{W_{2n-2}}}{\sqrt{W_{2n}}}.$$

Let us replace $f$ by the following function:

$$\alpha_1 f_1 + \alpha_2 f_2 + \ldots + \alpha_{n+1} f_{n+1},$$

$f_s$ ($s = 1, 2, \ldots, n + 1$) being any functions continuous in the interval $(a, b)$,
$\alpha_s$ ($s = 1, 2, \ldots, n + 1$) being undetermined constants.

All the $v_n$ ($n = 1, 2, \ldots$) in the series (§4)

$$v_0 + k v_1 + \ldots + k^n v_n + \ldots \tag{35}$$

will be linear functions of the constants $\alpha_s$.

One can write

$$v_s = \alpha_1 v_{s1} + \alpha_2 v_{s2} + \ldots + \alpha_{n+1} v_{s,n+1}.$$

Let us decompose the given interval into partial intervals

$$(a, a_1),\quad (a_1, a_2),\quad \ldots,\quad (a_{n-1}, b).$$

One can always dispose of the $\alpha_s$ so that one has

$$a_1 \int_{a_s}^{a_{s+1}} v_{s1}\,dx + \alpha_2 \int_{a_s}^{a_{s+1}} v_{s2}\,dx + \ldots + \alpha_{n+1} \int_{a_s}^{a_{s+1}} v_{s,n+1}\,dx = 0 \qquad (s = 0, 1, 2, \ldots, n - 1).$$

[Translator's note: the first coefficient is printed $a_1$ instead of $\alpha_1$; also the same
letter $s$ is used both for the fixed iterate index of $v_s$ and for the subinterval index
$a_s, a_{s+1}$.]

These conditions being fulfilled, one finds, by choosing the partial intervals suitably and relying
on the theorem of the preceding section,

$$\frac{\displaystyle\int_a^b v_s'^2\,dx}{\displaystyle\int_a^b v_s^2\,dx} > \frac{\pi^2 n^2}{(b - a)^2}. \tag{36}$$

Let us return to the integral $W_{2s}$.

One has, taking (18) [Translator's note: and (18')] into account,

$$W_s < \beta \int_a^b v_s^2\,dx, \qquad W_{2s-1} > \int_a^b v_s'^2\,dx.$$

[Translator's note: printed $W_s$ for $W_{2s}$, with $\beta$ denoting the upper bound of $p$,
called $B$ in §5.]

One therefore has, by virtue of (36),

$$\frac{W_{2s-1}}{W_{2s}} > \frac{\pi^2 n^2}{\beta (b - a)^2} = K n^2,$$

$K$ being an assignable number.

On the other hand,

$$\frac{W_{2s-1}}{W_{2s}} < \frac{\sqrt{W_{2s-2}}}{W_{2s}}.$$

[Translator's note: printed $\frac{\sqrt{W_{2s-2}}}{W_{2s}}$, missing the radical on the
denominator; by Cauchy–Schwarz on $W_{2s-1} = \int p v_{s-1} v_s\,dx$, one has
$W_{2s-1} \leqq \sqrt{W_{2s-2}} \sqrt{W_{2s}}$, so
$\frac{W_{2s-1}}{W_{2s}} \leqq \frac{\sqrt{W_{2s-2}}}{\sqrt{W_{2s}}}$.]

One can therefore dispose of the $\alpha_s$ so that one has

$$\frac{\sqrt{W_{2s}}}{\sqrt{W_{2s-2}}} < \frac{1}{K n^2}.$$

But this inequality entails the inequalities [see formula (20)]

$$\frac{\sqrt{W_2}}{\sqrt{W_0}} < \frac{\sqrt{W_4}}{\sqrt{W_2}} < \ldots < \frac{\sqrt{W_{2n-2}}}{\sqrt{W_{2n-4}}} < \frac{1}{K n^2}.$$

It follows that one can choose the $\alpha_s$ so that one has

$$\rho = \lim_{n=\infty} \frac{\sqrt{W_{2n}}}{\sqrt{W_{2n-2}}} < \frac{1}{K n^2}.$$

[Translator's note: here $\rho$ is inverted; in §6,
$\rho = \lim_{n=\infty} \frac{\sqrt{W_{2n-2}}}{\sqrt{W_{2n}}}$, so the inequality above gives
$1/\rho < \frac{1}{K n^2}$, i.e., $\rho > K n^2$. Also note the reuse of $n$ as both the number of
subintervals and the limit index.]

But, by the theorem of §6, $\rho$ is the radius of convergence of the series (35).

One thus arrives at the following theorem:

THEOREM. — *One can always choose the function $f$ in equation (12) in such a way that the
function $V$, satisfying conditions (12) and (13), is holomorphic in $k$ for values of $k$ as
large as one wishes.*

---

**14.** One can deduce from these theorems some important consequences: one can prove, for
example, the known theorem that the function $\varpi(k)$ admits an *infinity* of real roots, but
we do not insist on this point.

We shall confine ourselves to the proof of the following theorem:

THEOREM. — *The roots $k_n$ of the function $\varpi(k)$, from a certain sufficiently large number
$n$ onward, satisfy the following inequalities:*

$$k_n > M n^2,$$

*$M$ being an assignable number.*

Let us put

$$U = \alpha_1 V_1 + \alpha_2 V_2 + \ldots + \alpha_n V_n,$$

$\alpha_s$ ($s = 1, 2, \ldots, n + 1$) [Translator's note: printed $n + 1$, a misprint for $n$]
being undetermined constants,

$$W = \int_a^b U'^2\,dx, \qquad V = \int_a^b U^2\,dx.$$

One finds

$$W = \sum \alpha_s^2 \int_a^b V_s'^2\,dx + 2 \sum \alpha_m \alpha_n \int_a^b V_m' V_n'\,dx.$$

Now one has, taking into account the known properties of the functions $V_n$,

$$\begin{aligned} \int_a^b V_s'^2\,dx &= -[H V_s^2(b) + h V_s^2(a)] - \int_a^b q V_s^2\,dx + k_s, \\ \int_a^b V_m' V_n'\,dx &= -H V_m(b) V_n(b) - h V_m(a) V_n(a) - \int_a^b q V_m V_n\,dx. \end{aligned}$$

One can therefore write

$$W = \sum \alpha_s^2 k_s - H \left[\sum \alpha_s V_s(b)\right]^2 - h \left[\sum \alpha_s V_s(a)\right]^2 - \int_a^b q \left(\sum \alpha_s V_s\right)^2 dx.$$

This equality shows that

$$W < \sum \alpha_s^2 k_s, \tag{37}$$

since $q$ remains positive in the interval $(a, b)$.

Let us now consider the integral

$$K = \int_a^b p U^2\,dx.$$

One easily finds

$$K = \sum \alpha_s^2.$$

Therefore, by virtue of (37),

$$\frac{W}{K} < \frac{\sum \alpha_s^2 k_s}{\sum \alpha_s^2} < k_n,$$

whatever the constants $\alpha_s$ ($s = 1, 2, \ldots, n$).

From this inequality one immediately deduces

$$k_n > \frac{W}{B V}.$$

On the other hand, by the theorem of §12, one can dispose of the $\alpha_s$ so that one has

$$\frac{W}{V} > \frac{\pi^2}{(b - a)^2}(n - 1)^2 = K n^2,$$

$K$ being an assignable number [Translator's note: $K$ is reused here with a different meaning
from $K = \int_a^b p U^2\,dx$ above, with $K n^2$ meaning a constant multiple of $n^2$ for $n \ge 2$].

One will therefore have

$$k_n > \frac{K}{B} n^2 = M n^2, \tag{38}$$

which proves the theorem stated at the beginning of this section.

---

**15.** Suppose now that the function $f$, in the equation

$$V'' + (k p - q) V + f = 0,$$

satisfies the condition

$$\int_a^b f V_s\,dx = 0. \tag{39}$$

[Translator's note: printed $V_s$ in (39), then $V_n$ in the derivation immediately below.]

The preceding equation gives

$$\int_a^b V'' V_n\,dx + k \int_a^b p V V_n\,dx - \int_a^b q V V_n\,dx = 0.$$

Now, by virtue of (23), (24), and (13),

$$\int_a^b V'' V_n\,dx = [V_n V' - V_n' V]_a^b + \int_a^b V V_n''\,dx = \int_a^b q V V_n\,dx - k_n \int_a^b p V V_n\,dx.$$

Consequently,

$$(k - k_n) \int_a^b p V V_n\,dx = 0,$$

or, by virtue of (21),

$$\frac{k - k_n}{\varpi(k)} \int_a^b p W V_n\,dx = 0.$$

Suppose that $k = k_n$ is a pole of the meromorphic function $V$.

Supposing further that $k$ tends toward $k_n$ and passing to the limit, one arrives, relying on the
theorem of §8, at this impossible equation:

$$M \int_a^b p V_n^2\,dx = 0,$$

$M$ being a constant different from zero.

It is therefore absurd to suppose that $k_n$ is a singular point [*point critique*] of the
function $V$ if $f$ satisfies condition (39).

One can therefore state the following theorem:

THEOREM. — *If the function $f$ satisfies the condition*

$$\int_a^b f V_n\,dx = 0,$$

*the point $k = k_n$ is a regular point* [point simple] *of the function $V$ satisfying conditions
(12) and (13) of §4.*

There immediately follows the following theorem:

THEOREM. — *If the function $f$ satisfies the conditions*

$$\int_a^b f V_1\,dx = 0, \qquad \int_a^b f V_2\,dx = 0, \qquad \ldots, \qquad \int_a^b f V_n\,dx = 0,$$

*the function $V$ is a holomorphic function of $k$, provided that*

$$|k| < k_n.$$

[Translator's note: strictly speaking, $|k| < k_{n+1}$, since $k_1, \ldots, k_n$ are all removable
singularities, so the first possible pole is $k_{n+1} > k_n$; this also justifies the strict
inequality $> k_n$ in the next theorem.]

Comparing this theorem with that of §6, one further obtains this theorem:

THEOREM. — *If the function $f$ satisfies the conditions of the preceding theorem, the ratio*

$$\lim_{n=\infty} \frac{\sqrt{W_{2n-2}}}{\sqrt{W_{2n}}}$$

*is greater than $k_n$.*

[Translator's note: $n$ is reused here both as the limit index in $W_{2n-2}, W_{2n}$ and as the
fixed index of $k_n$.]

It follows, by virtue of (20) (§6) [Translator's note: formula (20) is in §5], that in the case
considered,

$$\frac{W_0}{W_2} = \frac{\displaystyle\int_a^b p v_0^2\,dx}{\displaystyle\int_a^b p v_1^2\,dx} > k_n^2.$$

---

**16.** This being established, consider a function $f$ of the variable $x$, continuous and
admitting a derivative in the interval $(a, b)$.

Let us put

$$f = \sum_{s=1}^{n} A_s V_s + R_n, \tag{40}$$

where

$$A_s = \int_a^b p f V_s\,dx \qquad (s = 1, 2, \ldots, n).$$

It is evident that $R_n$ remains continuous, admits a derivative in the given interval, and
satisfies the conditions

$$\int_a^b p R_n V_s\,dx = 0 \qquad (s = 1, 2, \ldots, n). \tag{41}$$

Equality (40) gives

$$S_n = \int_a^b p R_n^2\,dx = \int_a^b p f^2\,dx - \sum_{s=1}^{n} A_s^2.$$

Let us remark that this equality will hold whatever the function $f$, provided that the integral

$$\int_a^b p f^2\,dx$$

has a well-determined meaning.

One concludes from it that *$S_n$ decreases as the index $n$ increases indefinitely, and that the
series*

$$\sum_{s=1}^{\infty} A_s^2$$

*converges, whatever the function $f$ satisfying the condition just mentioned.*

Equation (40) further gives us

$$\int_a^b R_n'^2\,dx = \int_a^b f'^2\,dx - 2 \sum A_s \int_a^b f' V_s'\,dx + 2 \sum A_n A_m \int_a^b V_n' V_m'\,dx + \sum A_s^2 \int_a^b V_s'^2\,dx.$$

[Translator's note: here and in the next two displays, $\sum A_n A_m$ denotes the sum over
unordered distinct pairs $m \ne n$ in $\{1, \ldots, n\}$ (reusing $n$ as a summation index).]

Let us transform the right-hand side of this equality.

One has

$$\begin{aligned} \int_a^b f' V_s'\,dx &= -[H f(b) V_s(b) + h f(a) V_s(a)] - \int_a^b q f V_s\,dx + k_s A_s, \\ \int_a^b V_n' V_m'\,dx &= -[H V_n(b) V_m(b) + h V_n(a) V_m(a)] - \int_a^b q V_n V_m\,dx, \\ \int_a^b V_s'^2\,dx &= -[H V_s^2(b) + h V_s^2(a)] - \int_a^b q V_s^2\,dx + k_s. \end{aligned}$$

Consequently,

$$\begin{aligned} \int_a^b R_n'^2\,dx = \int_a^b f'^2\,dx &- H \left[\sum A_s^2 V_s^2(b) + 2 \sum A_s f(b) V_s(b) - 2 \sum A_n A_m V_n(b) V_m(b)\right] \\ &- h \left[\sum A_s^2 V_s^2(a) + 2 \sum A_s f(a) V_s(a) - 2 \sum A_n A_m V_n(a) V_m(b)\right] \\ &+ 2 \sum A_s \int_a^b q f V_s\,dx - 2 \sum A_n A_m \int_a^b q V_n V_m\,dx - \sum A_s^2 \int_a^b q V_s^2\,dx \\ &- \sum k_s A_s^2. \end{aligned}$$

[Translator's note: in the brackets multiplying $-H$ and $-h$, the signs of the $2 \sum$ terms
should be reversed — i.e., $\sum A_s^2 V_s^2 - 2 \sum A_s f V_s + 2 \sum A_n A_m V_n V_m =
R_n^2 - f^2$ — and in the second bracket $V_m(b)$ is a misprint for $V_m(a)$. The same sign
reversal appears in the next display; the resulting identity for $T_n$ below is exact.]

On the other hand, it is easy to verify that

$$\sum A_s^2 V_s^2(x) + 2 \sum A_s f(x) V_s(x) - 2 \sum A_n A_m V_n(x) V_m(x) = R_n^2(x) - f^2(x),$$

$$2 \sum A_s \int_a^b q f V_s\,dx - 2 \sum A_n A_m \int_a^b q V_n V_m\,dx - \sum A_s^2 \int_a^b q V_s^2\,dx = \int_a^b q f^2\,dx - \int_a^b q R_n^2\,dx.$$

One therefore has

$$\begin{aligned} T_n &= \int_a^b R_n'^2\,dx + H R_n^2(b) + h R_n^2(a) + \int_a^b q R_n^2\,dx \\ &= \int_a^b f'^2\,dx + H f^2(b) + h f^2(a) + \int_a^b q f^2\,dx - \sum_{s=1}^{n} k_s A_s^2. \end{aligned}$$

This equality teaches us that *$T_n$ decreases as the index $n$ increases indefinitely, and that
the series*

$$\sum_{s=1}^{\infty} k_s A_s^2$$

*converges, provided that the continuous function $f$ admits a derivative in the interval
$(a, b)$.*

---

**17.** Let us now seek a function $V$ satisfying the equation

$$V'' + (k p - q) V + p R_n = 0,$$

joined to the boundary conditions

$$\begin{aligned} V'(a) - h V(a) &= 0, \\ V'(b) + H V(b) &= 0. \end{aligned}$$

Let us put

$$V = v_0 + k v_1 + k^2 v_2 + \ldots + k^n v_n + \ldots.$$

Since $R_p$ [Translator's note: printed $R_p$, a misprint for $p R_n$] satisfies conditions (41),
one finds, taking into account the theorem of §15,

$$\frac{W_0}{W_2} = \frac{\displaystyle\int_a^b p v_0^2\,dx}{\displaystyle\int_a^b p v_1^2\,dx} > k_n^2;$$

whence

$$\frac{S_n}{W_0} > k_n^2,$$

since

$$W_0^2 < W_2 S_n.$$

[Translator's note: indeed, $W_0 = \int_a^b p v_0^2\,dx = \int_a^b v_0(q v_1 - v_1'')\,dx =
\int_a^b v_1(q v_0 - v_0'')\,dx = \int_a^b p R_n v_1\,dx$, so Cauchy–Schwarz gives
$W_0^2 \leqq W_2 S_n$.]

Now one has

$$\int_a^b v_0'^2\,dx + H v_0^2(b) + h v_0^2(a) = -\int_a^b q v_0^2\,dx + \int_a^b p R_n v_0\,dx.$$

One concludes from this, remarking that $q$ remains positive in the interval $(a, b)$,

$$\int_a^b v_0'^2\,dx + H v_0^2(b) + h v_0^2(a) < \sqrt{W_0}\sqrt{S_n}. \tag{42}$$

[Translator's note: in fact the full left-hand side including $\int_a^b q v_0^2\,dx$ is bounded
by $\int_a^b p R_n v_0\,dx \leqq \sqrt{W_0}\sqrt{S_n}$, which is what is used in the bound on
$S_n^2$ on the next page.]

On the other hand, by means of the equations

$$\begin{gathered} v_0'' - q v_0 + p R_n = 0, \qquad a < x < b, \\ v_0'(a) - h v_0(a) = 0, \\ v_0'(b) + H v_0(b) = 0, \end{gathered}$$

one easily finds

$$S_n = -H R_n(b) v_0(b) - h R_n(a) v_0(a) - \int_a^b R_n' v_0'\,dx + \int_a^b q v_0 R_n\,dx;$$

[Translator's note: the signs of the first three terms on the right should be $+$, since
$S_n = \int_a^b p R_n^2\,dx = \int_a^b R_n(q v_0 - v_0'')\,dx = -[R_n v_0']_a^b +
\int_a^b R_n' v_0'\,dx + \int_a^b q v_0 R_n\,dx = H R_n(b) v_0(b) + h R_n(a) v_0(a) +
\int_a^b R_n' v_0'\,dx + \int_a^b q v_0 R_n\,dx$. The Cauchy–Schwarz bound on $S_n^2$ that follows
holds regardless.]

whence

$$S_n^2 < \left[H R_n^2(b) + h R_n^2(a) + \int_a^b R_n'^2\,dx + \int_a^b q R_n^2\,dx\right] \left[H v_0^2(b) + h v_0^2(a) + \int_a^b v_0'^2\,dx + \int_a^b q v_0^2\,dx\right]$$

and, by virtue of (42),

$$\frac{S_n}{\displaystyle\int_a^b R_n'^2\,dx + H R_n^2(b) + h R_n^2(a) + \int_a^b q R_n^2\,dx} < \frac{\sqrt{W_0}}{\sqrt{S_n}} < \frac{1}{k_n}.$$

From this inequality, remarking that

$$T_n = \int_a^b R_n'^2\,dx + H R_n^2(b) + h R_n^2(a) + \int_a^b q R_n^2\,dx,$$

one deduces the following inequality:

$$\frac{S_n}{T_n} < \frac{1}{k_n},$$

which will hold whatever the index $n$.

It follows that *$S_n$ tends toward zero as $n$ increases indefinitely*, since $T_n$ decreases and
$k_n$ tends toward infinity by the theorem of §14.

One thus finds

$$\lim_{n=\infty} S_n = 0,$$

that is to say,

$$\int_a^b p f^2\,dx = \sum_{s=1}^{\infty} A_s^2. \tag{43}$$

[Translator's note: the limits $a, b$ are omitted on the integral sign in (43) on p. 305, and
restored in the theorem of §18 on p. 306.]

---

**18.** We have supposed that $f$ admits a derivative in the given interval, but this latter
restriction has nothing essential about it.

Equality (43) will hold whatever the function $f$, continuous in the interval considered.

It suffices, for the proof, to apply the known theorem of M. E. Picard on the expansion of a
continuous function in an absolutely and uniformly convergent series proceeding according to
polynomials.

Repeating verbatim the proof that served to prove the analogous theorem for the harmonic functions
of M. Poincaré (⁴) as well as for the fundamental functions (⁵), one will easily prove this
general theorem:

THEOREM. — *Whatever the function $f$, continuous in the given interval from $a$ to $b$ ($b > a$),
one always has*

$$\int_a^b p f^2\,dx = \sum_{s=1}^{\infty} A_s^2.$$

Let us remark that one can establish this equality for every bounded [*limitée*] function $f$ in
the given interval by employing the indicated method (⁶); but no matter.

---

**19.** Let $\psi$ now be any other function satisfying a single condition

$$\int_a^b \psi^2\,dx < Q,$$

$Q$ being a fixed number.

Let us multiply equation (40) by $\psi$ and integrate it from $x = x_0$ to any value of $x$,
$x_0$ and $x$ being comprised in the interval $(a, b)$.

One finds

$$\int_{x_0}^{x} f \psi\,dx = \sum_{s=1}^{n} A_s \int_{x_0}^{x} \psi V_s\,dx + r_n,$$

where we have put

$$r_n = \int_{x_0}^{x} R_n \psi\,dx.$$

It is evident that

$$|r_n| < N \sqrt{S_n},$$

$N$ being a fixed number.

One concludes from this, taking into account the theorem of the preceding section, that

$$\lim_{n=\infty} r_n = 0,$$

that is to say,

$$\int_{x_0}^{x} f \psi\,dx = \sum_{s=1}^{\infty} A_s \int_{x_0}^{x} \psi V_s\,dx. \tag{44}$$

Let us prove that *this series converges uniformly in the given interval*.

Let us denote by $P$ the sum of this series, by $P_n$ the sum of its first $n$ terms.

One has

$$|P - P_n| = |r_n|.$$

[Translator's note: the opening vertical bar on $|P - P_n|$ is omitted in the print.]

Since $S_n = \int_a^b p R_n^2\,dx$ tends toward zero as $n$ increases indefinitely, one can always
find a number $\nu$ independent of $x$ and such that one has, for $n > \nu$,

$$|P - P_n| < \varepsilon,$$

whatever the positive number $\varepsilon$.

Therefore, *series (44) converges uniformly in the given interval*.

One can state the following theorem:

THEOREM. — *Let $f$ be a function continuous in the given interval $(a, b)$, $\psi$ another
function subjected to a single condition*

$$\int_a^b \psi^2\,dx < Q,$$

*$Q$ being an assignable number.*

*These conditions being fulfilled, the function*

$$\int_{x_0}^{x} f \psi\,dx, \qquad a \leqq x_0 \leqq b, \qquad a \leqq x \leqq b,$$

*is expandable in a uniformly convergent series of the following form:*

$$\int_{x_0}^{x} f \psi\,dx = \sum_{s=1}^{\infty} A_s \int_{x_0}^{x} \psi V_s\,dx, \qquad A_s = \int_a^b p f V_s\,dx.$$

Let us put, in particular,

$$x_0 = a, \qquad x = b.$$

One finds

$$\int_a^b f \psi\,dx = \sum_{s=1}^{\infty} A_s B_s, \tag{45}$$

where we have put

$$B_s = \int_a^b \psi V_s\,dx.$$

It is easy to see that *series (45) converges absolutely*.

One has, indeed,

$$|A_s B_s| < \frac{1}{2}(A_s^2 + B_s^2).$$

The series

$$\sum_{s=1}^{\infty} A_s^2, \qquad \sum_{s=1}^{\infty} B_s^2$$

converge (*see* §16).

The same holds for the series

$$\sum_{s=1}^{\infty} |A_s B_s|.$$

Therefore, *series (45) converges absolutely*.

---

**20.** Suppose now that $f$ admits derivatives of the first two orders in the interval $(a, b)$
and satisfies the conditions

$$\begin{cases} f'(a) - h f(a) = 0, \\ f'(b) + H f(b) = 0. \end{cases} \tag{46}$$

In this case *$T_n$ tends toward zero as $n$ increases indefinitely*.

I take the opportunity to prove this proposition, interesting in itself:

By means of the preceding theorem one finds

$$\int_a^b f f''\,dx = \sum_{s=1}^{\infty} A_s B_s,$$

where

$$B_s = \int_a^b f'' V_s\,dx.$$

Now, by virtue of (23), (24), and (46),

$$B_s = \int_a^b f q V_s\,dx - k_s A_s.$$

On the other hand,

$$\int_a^b f f''\,dx = -[H f^2(b) + h f^2(a)] - \int_a^b f'^2\,dx.$$

One therefore has

$$\int_a^b f'^2\,dx + H f^2(b) + h f^2(a) + \sum_{s=1}^{\infty} A_s \int_a^b f q V_s\,dx = \sum_{s=1}^{\infty} k_s A_s^2,$$

whence

$$\int_a^b f'^2\,dx + H f^2(b) + h f^2(a) + \int_a^b q f^2\,dx = \sum_{s=1}^{\infty} k_s A_s^2,$$

since, by the theorem of the preceding section,

$$\sum_{s=1}^{\infty} A_s \int_a^b q f V_s\,dx = \int_a^b q f^2\,dx.$$

---

**21.** Suppose now that the continuous function $f$ is chosen so that the series

$$\sum_{s=1}^{\infty} A_s V_s$$

converges *uniformly* in the given interval $(a, b)$.

In this case

$$R = \lim_{n=\infty} R_n$$

represents a continuous function in this interval.

One can write, consequently,

$$\lim \int_a^b p R_n^2\,dx = \int_a^b p R^2\,dx = 0,$$

that is to say,

$$R = 0.$$

It follows that

$$f = \sum_{s=1}^{\infty} A_s V_s.$$

We therefore obtain the following theorem:

THEOREM. — *The series*

$$\sum_{s=1}^{\infty} A_s V_s, \qquad A_s = \int_a^b p f V_s\,dx \tag{47}$$

*will represent the given function $f$ whenever it is uniformly convergent.*

---

**22.** It remains only to find sufficient conditions for the uniform convergence of series (47).

Suppose that $f$ satisfies the conditions of §20.

One then finds

$$k_n A_n = k_n \int_a^b p f V_n\,dx = \int_a^b q f V_n\,dx - \int_a^b f V_n''\,dx = \int_a^b (q f - f'') V_n\,dx = C_n, \tag{48}$$

whence, taking (28) into account,

$$A_n V_n = C_n \left(M_1 \int_a^b p v_2 V_n\,dx - M_2 \int_a^b p v_1 V_n\,dx + \frac{v_1}{\Delta} \int_a^x p v_2 V_n\,dx - \frac{v_2}{\Delta} \int_a^x p v_1 V_n\,dx\right).$$

Let us denote by $r_n$ the remainder of series (47), and by $r_{1n}, r_{2n}, \rho_{1n}, \rho_{2n}$
the remainders of the series

$$\begin{aligned} &\sum_{n=1}^{\infty} C_n \int_a^b p v_1 V_n\,dx, & &\sum_{n=1}^{\infty} C_n \int_a^b p v_2 V_n\,dx, \\ &\sum_{n=1}^{\infty} C_n \int_a^x p v_1 V_n\,dx, & &\sum_{n=1}^{\infty} C_n \int_a^x p v_2 V_n\,dx. \end{aligned}$$

One will have

$$r_n = M_1 r_{2n} - M_2 r_{1n} + \frac{v_1}{\Delta} \rho_{2n} - \frac{v_2}{\Delta} \rho_{1n}.$$

By the theorem of §19 [Translator's note: applied to the function $(q f - f'') / p$, whose
Fourier–Steklov coefficients are $C_n$], one can find a number $\nu$ independent of $x$ and such
that one has, for $n > \nu$,

$$|r_{2n}| < \varepsilon', \qquad |r_{1n}| < \varepsilon', \qquad |\rho_{2n}| < \varepsilon', \qquad |\rho_{1n}| < \varepsilon'.$$

One will therefore have

$$|r_n| < M \varepsilon' = \varepsilon \qquad \text{for } n > \nu,$$

$M$ denoting the maximum of the absolute values of $M_1, M_2, \dfrac{v_1}{\Delta},
\dfrac{v_2}{\Delta}$ in the interval $(a, b)$ [Translator's note: strictly, $4$ times that maximum],
$\varepsilon$ being any positive number given in advance.

Therefore the series

$$\sum_{s=1}^{\infty} A_s V_s$$

converges uniformly in the interval $(a, b)$, provided that $f$ satisfies the conditions stated at
the beginning of §20.

One thus obtains this theorem:

THEOREM. — *The series*

$$\sum_{s=1}^{\infty} A_s V_s, \qquad A_s = \int_a^b p f V_s\,dx$$

*converges uniformly in the given interval $(a, b)$, provided that the continuous function $f$
admits derivatives of the first two orders in this interval and satisfies the boundary conditions*

$$\begin{aligned} f'(a) - h f(a) &= 0, \\ f'(b) + H f(b) &= 0. \end{aligned}$$

---

**23.** Suppose further that $f$ admits derivatives of the first three orders in the interval
$(a, b)$ and that $q$ admits the first derivative in this interval.

One will have, by virtue of (29) and (48),

$$|A_n V_n| < k_n \frac{|C_n|}{k_n} < \frac{k_n}{2} \left(C_n^2 + \frac{1}{k_n^2}\right).$$

[Translator's note: the factor $N$ from (29), $|V_n| < N k_n$, is omitted here, giving
$|A_n V_n| < N |C_n| \leqq \frac{N}{2}(k_n C_n^2 + 1/k_n)$.]

The series

$$\sum_{n=1}^{\infty} k_n C_n^2$$

converges by the lemma of §16 [Translator's note: applied to $(q f - f'') / p$, assuming $p$ is
also differentiable]; the series

$$\sum_{n=1}^{\infty} \frac{1}{k_n}$$

will converge likewise, by virtue of (38).

One concludes from this that *the series*

$$\sum_{s=1}^{\infty} A_s V_s$$

*converges absolutely and uniformly in the interval from $a$ to $b$.*

Let us remark finally that *the series*

$$\sum_{s=1}^{\infty} A_s V_s(a) \qquad \text{and} \qquad \sum_{s=1}^{\infty} A_s V_s(b)$$

*converge absolutely, whatever the continuous function $f$ admitting a derivative of the first
order in the given interval $(a, b)$.*

This follows immediately from the fact that

$$|A_n V_n(b)| < k_n \bigl[|A_n D_n| + |A_n E_n|\bigr] B,$$

where we have put

$$D_n = \int_a^b p v_1 V_n\,dx, \qquad E_n = \int_a^b p v_2 V_n\,dx.$$

In the preceding inequality $B$ denotes the maximum of the absolute values of

$$M_1 + \frac{v_1}{\Delta} \qquad \text{and} \qquad M_2 + \frac{v_2}{\Delta}$$

in the interval $(a, b)$ [Translator's note: evaluating (28) at $x = b$ gives
$V_n(b) = k_n \bigl[(M_1(b) + v_1(b)/\Delta) E_n - (M_2(b) + v_2(b)/\Delta) D_n\bigr]$, and
$B$ is reused here with a different meaning from $\max p$ in §5].

The series

$$\sum_{n=1}^{\infty} k_n A_n^2, \qquad \sum_{n=1}^{\infty} k_n D_n^2, \qquad \sum_{n=1}^{\infty} k_n E_n^2$$

converge by the lemma of §16.

Therefore, *the series*

$$\sum_{n=1}^{\infty} A_n V_n(b)$$

*converges absolutely.*

One will prove in the same way the absolute convergence of the series

$$\sum_{n=1}^{\infty} A_n V_n(a).$$

---

**24.** Simple comparison of the theorems of §§21 and 22 leads us to the following theorem:

THEOREM. — *The continuous function $f$ is expandable in a uniformly convergent series of the
following form:*

$$f = \sum_{s=1}^{\infty} A_s V_s, \qquad A_s = \int_a^b p f V_s\,dx, \tag{49}$$

*provided that this function admits derivatives of the first two orders in the given interval
$(a, b)$ and satisfies the boundary conditions*

$$\begin{cases} f'(a) - h f(a) = 0, \\ f'(b) + H f(b) = 0. \end{cases} \tag{50}$$

*If $f$ admits also the derivative of the third order, series (49) converges not only uniformly,
but also absolutely.*

---

**25.** Let $f$ now be any function having derivatives of the first two orders in the interval
$(a, b)$, but not satisfying conditions (50).

Let us take the function

$$f_1 = f + A x + B,$$

$A$ and $B$ being any constants.

One can choose them so that one has

$$\begin{aligned} f_1'(a) - h f_1(a) &= 0, \\ f_1'(b) + H f_1(b) &= 0. \end{aligned}$$

One then finds

$$\begin{cases} A = \dfrac{H [h f(a) - f'(a)] - h [H f(b) + f'(b)]}{H + h + H h (b - a)}, \\[10pt] B = \dfrac{(h a - 1) [H f(b) + f'(b)] - (1 + H b) [h f(a) - f'(a)]}{H + h + H h (b - a)}. \end{cases} \tag{51}$$

Understanding by $A$ and $B$ in $f_1$ the values found and applying to $f_1$ the theorem of the
preceding section, one obtains the expansion

$$f_1 = \sum_{s=1}^{\infty} A_s V_s, \qquad A_s = \int_a^b p f_1 V_s\,dx,$$

which proves the following theorem:

THEOREM. — *Every function $f$, continuous and admitting derivatives of the first two orders in
the given interval $(a, b)$, expands in a uniformly convergent series proceeding according to the
functions $V_s$ ($s = 1, 2, \ldots$) of the following form:*

$$f = -A x - B + \sum_{s=1}^{\infty} V_s \int_a^b (f + A x + B) p V_s\,dx,$$

*$A$ and $B$ being well-determined constants defined by equations (51).*

Let us remark that the results obtained also apply to the limiting cases of $h = 0$ and of
$h = \infty$ [Translator's note: i.e., $h = H = 0$ and $h = H = \infty$].

In the first case the functions $V_n$, satisfying equations (12) [Translator's note: should read
(23)], satisfy the conditions

$$V_n'(a) = 0, \qquad V_n'(b) = 0,$$

in the second case the conditions

$$V_n(a) = 0, \qquad V_n(b) = 0.$$

Making particular hypotheses with respect to $p, q, H$ and $h$, we shall obtain the various
expansions of the given function in series proceeding according to trigonometric functions, Lamé
functions, etc.

---

(¹) W. STEKLOFF, *Sur le problème de refroidissement d'une barre hétérogène* (*Comptes rendus*,
17 janvier 1898). *See* also my work bearing the same title, inserted in the *Communications de la
Société mathématique de Kharkow* in 1896.

(²) *See* C. JORDAN, *Cours d'Analyse*, vol. III, pp. 394–412. Paris; 1887.

(³) *See*, for example, C. JORDAN, *Cours d'Analyse*, vol. III, pp. 394–412. Paris; 1887.

(⁴) W. STEKLOFF, *Sur les fonctions harmoniques de M. H. Poincaré* (*Annales de la Faculté des
Sciences de Toulouse*, vol. II, pp. 285–287; 1900).

(⁵) W. STEKLOFF, *Les méthodes générales pour résoudre les problèmes fondamentaux de la Physique
mathématique* (Edition of the Mathematical Society of Kharkow, pp. 250–255. Kharkow; 1901).

(⁶) W. STEKLOFF, *Les méthodes générales, etc.*, pp. 255–257. Kharkow; 1901.
