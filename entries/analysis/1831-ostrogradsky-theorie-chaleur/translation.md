<!-- AI-drafted translation from the French; page markers and equation numbers follow the 1831 original. -->

*Translated from the French original,* Note sur la théorie de la chaleur, *by M. Ostrogradsky (read 5 November 1828), published in* Mémoires de l'Académie Impériale des Sciences de Saint-Pétersbourg, *6e série, Sciences mathématiques, physiques et naturelles, Tome I (1831), pp. 129–138, read from the page images of the scan on the [Internet Archive](https://archive.org/details/mmoiresdelacad11831akad). Draft translation by Antigravity (AI), not yet checked by a second reader. Original page numbers are marked in `[p. …]`. Apparent misprints in the original are preserved and flagged in [square-bracketed translator's notes].*

[p. 129]

# NOTE ON THE THEORY OF HEAT

**BY M. OSTROGRADSKY.**

*(Read on 5 November 1828.)*

Questions of mathematical physics lead most often: 1°, to integrating a partial differential equation [*équation aux différences partielles*] which holds for all points of the space in which the phenomenon takes place; 2°, to satisfying a differential equation which subsists only at the boundary [*limite*] of this space, that is to say, at the surface [*superficie*] of the extent in which the phenomenon occurs; 3°, one knows all the particulars of the phenomenon at a given instant.

One first seeks a particular solution which satisfies the equation relative to the interior as well as that relative to the surface: it happens that one finds an infinity of them; each of them contains, as a factor, an arbitrary constant: one adds together all the particular solutions, and one seeks to determine the arbitrary factors so as to satisfy the known state of the phenomenon corresponding to the given instant. It is to fulfill this last part of the problem that this note is intended.

[p. 130]

Let us imagine in the interior of a space bounded by an arbitrary surface a differential element $\omega$; let us denote by $x, y, z$ the rectangular coordinates of this element, and by $p, q, r$ functions of $x, y, z$ which remain finite throughout the whole extent of the space we have just imagined.

Let us consider the triple integral

$$\int \left(\frac{dp}{dx} + \frac{dq}{dy} + \frac{dr}{dz}\right) \omega$$

one may suppose $\omega = dz \, dy \, dx$.

Let us first take the integral

$$\int dx \, dy \int \frac{dr}{dz} \, dz.$$

To evaluate it, let us imagine a quadrangular prism perpendicular to the $xy$-plane, having as its base, on this plane, the parallelogram $dy \, dx$; this prism will traverse the volume completely, and will penetrate its surface at several points; the number of these points will necessarily be even, inasmuch as the volume is supposed bounded on all sides. Let us denote by $z_1, z_2, z_3, \dots, z_{2n}$ the values of $z$ corresponding to the points where the prism penetrates the surface; we shall suppose these quantities arranged in order of their magnitude, $z$ [Translator's note: printed $z$ instead of $z_1$.] being the smallest. Let $R_1, R_2, R_3, \dots, R_{2n}$ be what $r$ becomes when one sets successively $z = z_1$, $z = z_2$, $z = z_{2n}$ [Translator's note: printed without an ellipsis between $z = z_2$ and $z = z_{2n}$.]. We shall have

$$\int dy \, dx \int \frac{dr}{dz} \, dz = \int (R_2 + R_4 + \cdots + R_{2n}) \, dy \, dx - \int (R_1 + R_3 + \cdots R_{2n-1}) \, dy \, dx$$

[Translator's note: the plus sign before $R_{2n-1}$ is omitted in the print.] let us denote by $\nu$ the angle that the normal to the surface, extended outward from the volume, makes with the positive $z$-semi-axes [Translator's note: *demi-axes* is printed in the plural here and on p. 131.], and by $s$ a differential element of the same surface: we shall have

$$\int \frac{dr}{dz} \omega = \int R \cos \nu \cdot s;$$

the integral on the right-hand side of the last equation refers only to the points of the surface.

[p. 131]

If one denotes by $P$ and $Q$ what $p$ and $q$ become at the surface of the volume, and by $\mu$ and $\lambda$ [Translator's note: printed in the order "$\mu$ and $\lambda$" before "the positive $x$- and $y$-semi-axes"; the equations immediately below show that $\lambda$ corresponds to $x$ and $\mu$ to $y$.] the angles that the normal to the surface, extended from inside to outside the spheroid, makes with the positive $x$- and $y$-semi-axes, one will also have:

$$\int \frac{dp}{dx} \omega = \int P \cos \lambda \, s$$

$$\int \frac{dq}{dy} \omega = \int Q \cos \mu \, s,$$

and consequently

$$\int \left(\frac{dp}{dx} + \frac{dq}{dy} + \frac{dr}{dz}\right) \omega = \int (P \cos \lambda + Q \cos \mu + R \cos \nu) s. \tag{1}$$

The integral on the right-hand side of this equation must be extended only to the points of the surface.

This being established, let us denote by $u$ and $u'$ two functions of $x, y$, and $z$; by $\alpha, \beta, \gamma$, $\alpha', \beta', \gamma'$ the characteristics such that the product

$$\alpha^k \beta^m \gamma^n \alpha'^{k'} \beta'^{m'} \gamma'^{n'} u u'$$

will represent the differential

$$\frac{d^{k+m+n} u}{dx^k \, dy^m \, dz^n} \cdot \frac{d^{k'+m'+n'} u}{dx^{k'} \, dy^{m'} \, dz^{n'}};$$

[Translator's note: the second numerator is printed with $u$ instead of $u'$.] so that $\alpha$ and $\alpha'$ represent the signs of differentiation with respect to $x$, $\beta$ and $\beta'$ with respect to $y$, $\gamma$ and $\gamma'$ with respect to $z$; moreover $\alpha, \beta, \gamma$ refer only to the function $u$, and $\alpha', \beta', \gamma'$ to the function $u'$. Let us denote by

$$f(\alpha, \beta, \gamma, \alpha', \beta', \gamma'), \qquad F(\alpha, \beta, \gamma, \alpha', \beta', \gamma')$$

two rational and entire functions [i.e., polynomials] of $\alpha, \beta, \gamma, \alpha', \beta', \gamma'$, of which the first has the property of vanishing when one sets simultaneously

$$\alpha + \alpha' = 0, \qquad \beta + \beta' = 0, \qquad \gamma + \gamma' = 0,$$

and let us consider the differential equation

$$0 = \left[f(\alpha, \beta, \gamma, \alpha', \beta', \gamma') - \vartheta F(\alpha, \beta, \gamma, \alpha', \beta', \gamma')\right] u u'; \tag{2}$$

$\vartheta$ being an arbitrary constant, let us suppose

[p. 132]

$$f(\alpha, \beta, \gamma, \alpha', \beta', \gamma') = (\alpha + \alpha') f_1 + (\beta + \beta') f_2 + (\gamma + \gamma') f_3 \tag{3}$$

$f_1, f_2, f_3$ will be, by the property of $f(\alpha, \beta, \gamma, \alpha', \beta', \gamma')$, rational and entire functions of $\alpha, \beta, \gamma, \alpha', \beta', \gamma'$. Multiplying the preceding equation by $u u' \omega$ and integrating the result throughout the whole extent of the body, one will have by virtue of equation (1)

$$\int f(\alpha, \beta, \gamma, \alpha', \beta', \gamma') u u' \omega = \int (\cos \lambda \, f_1 + \cos \mu \, f_2 + \cos \nu \, f_3) u u' s$$

$\cos \lambda, \cos \mu, \cos \nu$ must be placed before the functions $f_1, f_2, f_3$ so that the differentiations which these functions contain do not affect these cosines; it follows from the last equation that, if one multiplies equation (2) by $\omega$ and integrates it throughout the whole extent of the spheroid, one will obtain

$$\vartheta \int F(\alpha, \beta, \gamma, \alpha', \beta', \gamma') u u' \omega = \int (\cos \lambda \, f_1 + \cos \mu \, f_2 + \cos \nu \, f_3) s. \tag{4}$$

[Translator's note: the factor $u u'$ is omitted before $s$ on the right-hand side of equation (4).]

To show an application of this equation, let us denote by $f(\alpha, \beta, \gamma)$ a rational and entire function of $\alpha, \beta, \gamma$, and let us suppose that one has the differential equation

$$[f(\alpha, \beta, \gamma) - \vartheta] u = 0 \tag{5}$$

for all points of a volume; let us suppose moreover that the quantity $u$ must satisfy linear partial differential equations for a given relation between $x, y$, and $z$; this relation, in physical questions, is most often the equation of the surface of the volume. Let us denote by

$$\nabla_1 u = 0 \qquad \nabla_2 u = 0 \cdots\cdots \tag{6}$$

these equations at the surface.

The quantity $u$ is a function of $x, y, z$ and of the constant quantity $\vartheta$; it is important to find a function $u' = \varphi(x, y, z, \vartheta')$ of the same quantities $x, y, z$ and of a quantity $\vartheta'$, a function such that the integral $\int u u' \omega$, taken throughout the whole extent of the spheroid, is zero whenever one assigns to the quantity $\vartheta'$ a value different from $\vartheta$, and that this integral be different from zero if one sets $\vartheta' = \vartheta$.

It is not difficult to see that this function $u'$ must satisfy the differential equation

[p. 133]

$$[f(-\alpha', -\beta', -\gamma') - \vartheta] u' = 0; \tag{7}$$

[Translator's note: printed with $\vartheta$ instead of $\vartheta'$ in equation (7).] for, multiplying equation (5) by $u'$, equation (7) by $u$, and subtracting the latter result from the former, one will first have

$$[f(\alpha, \beta, \gamma) - f(-\alpha', -\beta', -\gamma')] u u' = (\vartheta - \vartheta') u u',$$

next, since the function $f(\alpha, \beta, \gamma) - f(-\alpha', -\beta', -\gamma')$ vanishes on setting $\alpha + \alpha' = 0$, $\beta + \beta' = 0$, $\gamma + \gamma' = 0$, one may suppose

$$f(\alpha, \beta, \gamma) - f(-\alpha', -\beta', -\gamma') = (\alpha + \alpha') f_1 + (\beta + \beta') f_2 + (\gamma + \gamma') f_3; \tag{8}$$

$f_1, f_2, f_3$ will be entire functions of $\alpha, \beta, \gamma, \alpha', \beta', \gamma'$; one will have by virtue of equation (4)

$$(\vartheta - \vartheta') \int u u' \omega = \int (\cos \lambda \, f_1 + \cos \mu \, f_2 + \cos \nu \, f_3) u u' s;$$

$\lambda, \mu, \nu$ are the angles that the normal to the surface expressed by the given relation between $x, y, z$ makes with the positive coordinate semi-axes; the integral on the right-hand side refers to all the values of $x, y, z$ that satisfy the given relation.

Since the quantity $u$ [Translator's note: printed $u$ instead of $u'$.] is not completely determined by equation (7), one may further suppose that this quantity satisfies the following equation

$$(\cos \lambda \, f_1 + \cos \mu \, f_2 + \cos \nu \, f_3) u u' \tag{9}$$

[Translator's note: "$= 0$" is omitted at the end of equation (9).] for all the values of $x, y, z$ that satisfy the given relation. One will then have

$$0 = (\vartheta - \vartheta') \int u u' \omega$$

therefore: if $\vartheta'$ is different from $\vartheta$,

$$0 = \int u u' \omega \tag{10}$$

$$(\vartheta - \vartheta') \int u u' \omega = \int (\cos \lambda \, f_1 + \cos \mu \, f_2 + \cos \nu \, f_3) u u' s$$

[Translator's note: Ostrogradsky now considers the limiting case $\vartheta' \to \vartheta$, where the two sides of the preceding identity vanish together.] disappear at the same time, but the ratio

$$\frac{(\cos \lambda \, f_1 + \cos \mu \, f_2 + \cos \nu \, f_3) u u'}{\vartheta - \vartheta'},$$

[Translator's note: printed without the surface integral sign $\int \cdots s$ in the numerator.] in problems of mathematical physics, converges toward a finite limit different from zero as $\vartheta - \vartheta'$ and $(\cos \lambda \, f_1 + \cos \mu \, f_2 + \cos \nu \, f_3) u u'$

[p. 134]

both approach zero, and this limit is the value of the definite integral $\int u u' \omega$.

Let us apply these general results to the theory of heat. Let us denote by $v$ the temperature of a solid spheroid at the end of the time $t$ elapsed since the spheroid has been radiating into the atmospheric air; it is known that the quantity $v$ is determined by the following equations:

$$\frac{dv}{dt} = \frac{d^2 v}{dx^2} + \frac{d^2 v}{dy^2} + \frac{d^2 v}{dz^2} \quad (\text{for all points of the spheroid}) \tag{11}$$

$$\frac{dv}{dx} \cos \lambda + \frac{dv}{dy} \cos \mu + \frac{dv}{dz} \cos \nu + h v = 0 \quad (\text{for the surface of the spheroid}) \tag{12}$$

$$v = f(x, y, z) \quad (\text{for } t = 0): \tag{13}$$

$\lambda, \mu, \nu$ are the angles that the normal to the surface, extended outward from the spheroid, makes with the positive coordinate semi-axes; $h$ is a constant quantity; it has been supposed that the temperature of the ambient air is equal to zero.

Let us suppose, in order to find a particular value of $v$,

$$v = e^{-\vartheta^2 t} u \tag{14}$$

we shall have, making use of the notations we have adopted,

$$(\alpha^2 + \beta^2 + \vartheta^2 + \vartheta^2) u = 0 \quad (\text{for all points}) \tag{15}$$

[Translator's note: misprint in equation (15): the third term inside the parentheses is printed $\vartheta^2$ instead of $\gamma^2$; it should read $(\alpha^2 + \beta^2 + \gamma^2 + \vartheta^2) u = 0$.]

$$(\cos \lambda \, \alpha + \cos \mu \, \beta + \cos \nu \, \gamma + h) u \quad (\text{for the points at the surface}). \tag{16}$$

[Translator's note: "$= 0$" is omitted at the end of equation (16).]

It is impossible that the quantity $u$, $u = 0$ excepted, should satisfy the two equations (15) and (16) while leaving $\vartheta$ arbitrary; $\vartheta$ will be, in general, a function of three quantities $p, q, r$ determined by three transcendental equations. These equations will have an infinity of roots $p, q, r$; there will therefore be an infinity of quantities $u$ corresponding to the different values of $\vartheta$, values which themselves answer to the various roots $p, q, r$.

Denoting by $\vartheta_1, \vartheta_2, \vartheta_3$, etc. the values of $\vartheta$ of which we speak, and by $u_1, u_2, u_3 \cdots$ the corresponding values of $u$, one may suppose

$$v = e^{-\vartheta_1^2 t} u_1 + e^{-\vartheta_2^2 t} u_2 + e^{-\vartheta_3^2 t} u_3 + \cdots\cdots$$

[p. 135]

From the form of the equations that determine the quantities $u$, one sees that if one satisfies these equations by setting

$$u = \varphi(x, y, z, \vartheta)$$

the value

$$u = A \varphi(x, y, z, \vartheta)$$

will satisfy them still, $A$ being a constant quantity; therefore the quantities $u$ will not be completely determined, for each of them will contain an arbitrary constant as a factor.

Let us suppose $t = 0$; we shall have $f(x, y, z) = u_1 + u_2 + u_3$, etc.

This is the place to seek a quantity $u'$, such that upon multiplying the series

$$u_1 + u_2 + u_3 + \text{etc.}$$

by this quantity, and integrating the result throughout the whole extent of the spheroid, the integration causes all the terms to disappear with the exception of a single one.

Let us still let $\vartheta$ denote any one of the quantities $\vartheta_1, \vartheta_2, \vartheta_3$, etc.; the corresponding quantity $u$ of the series $u_1, u_2, u_3$, etc. will be determined by the equations

$$0 = \left(\frac{d^2 u}{dx^2} + \frac{d^2 u}{dy^2} + \frac{d^2 u}{dz^2} + \vartheta^2\right) u \quad (\text{for all points of the spheroid})$$

[Translator's note: misprint: $u$ is printed both inside the derivatives and outside the parentheses; it should read $\frac{d^2 u}{dx^2} + \frac{d^2 u}{dy^2} + \frac{d^2 u}{dz^2} + \vartheta^2 u = 0$.]

$$0 = \frac{du}{dx} \cos \lambda + \frac{du}{dy} \cos \omega + \frac{du}{dz} \cos \nu + h u \quad (\text{for the surface})$$

[Translator's note: printed $\cos \omega$ instead of $\cos \mu$.] therefore, paying attention to equations (7), (8), and (9), the quantity $u'$ which makes the integral $\int u u' \omega$ equal to zero satisfies the equations

$$0 = (\alpha'^2 + \beta'^2 + \gamma'^2 + \vartheta'^2) u \quad (\text{for all points})$$

[Translator's note: printed with $u$ instead of $u'$.]

$$0 = [\cos \lambda (\alpha - \alpha') + \cos \mu (\beta - \beta') + \cos \nu (\gamma - \gamma')] u u' \quad (\text{for the points at the surface})$$

now, since

$$(\cos \lambda \cdot \alpha + \cos \mu \cdot \beta + \cos \nu \cdot \gamma) u = -h u,$$

one will have for the points at the surface

$$(\cos \lambda \cdot \alpha' + \cos \mu \cdot \beta + \cos \nu \cdot \gamma' + h) u'$$

[Translator's note: printed with $\beta$ instead of $\beta'$ and without "$= 0$".] in other words, the quantity $u'$ must satisfy the equations

$$0 = \frac{d^2 u'}{dx^2} + \frac{d^2 u'}{dy^2} + \frac{d^2 u'}{dz^2} + \vartheta'^2 u \quad (\text{for all points}) \tag{17}$$

[Translator's note: the last term of equation (17) is printed $\vartheta'^2 u$ instead of $\vartheta'^2 u'$.]

[p. 136]

$$0 = \frac{du}{dx} \cos \lambda + \frac{du'}{dy} \cos \mu + \frac{du'}{dz} \cos \nu + h u' \quad (\text{for the surface}); \tag{18}$$

[Translator's note: the first term of equation (18) is printed $\frac{du}{dx}$ instead of $\frac{du'}{dx}$.] therefore the values of $\vartheta$ [Translator's note: printed $\vartheta$ instead of $\vartheta'$.] will likewise be represented by $\vartheta_1, \vartheta_2, \vartheta_3 \cdots$; as for the corresponding quantities $u'$, we shall denote them by $u'_1, u'_2, u'_3$, etc.; these quantities will differ from $u_1, u_2, u_3$, etc. only by constant factors.

It follows from what we have said that one will have

$$\int f(x, y, z) u' \omega = \int u u' \omega$$

or

$$1 = \frac{\int f(x, y, z) u' \omega}{\int u u' \omega}. \tag{19}$$

Let us denote by $\Sigma \, e^{-\vartheta^2 t} u$ the sum $e^{-\vartheta_1^2 t} u_1 + e^{-\vartheta_2^2 t} u_2 + e^{-\vartheta_3^2 t} u_3 + \text{etc.}$; one will be able to write, by reason of equation (19),

$$v = \Sigma \, \frac{u e^{-\vartheta^2 t} \int f(x, y, z) u' \omega}{\int u u' \omega} \tag{20}$$

the sign $\Sigma$ extends over all the values of $\vartheta$.

The constant factors contained in the quantities $u$ and $u'$ disappear in equation (20), and by this very means the initial state of the problem is fulfilled. Setting $t = 0$, one will have this remarkable equation

$$f(x, y, z) = \Sigma \, \frac{u \int f(x, y, z) u' \omega}{\int u u' \omega} \tag{21}$$

which encompasses, in a general way, almost everything that is known concerning series, and which gives the means of expanding in a series a function $f(x, y, z)$ of the three quantities $x, y, z$, in such a way that each term $u$ of the series satisfies the equations

$$0 = \frac{d^2 u}{dx^2} + \frac{d^2 u}{dy^2} + \frac{d^2 u}{dz^2} + \vartheta^2 u \quad (\text{for all points of the body})$$

$$0 = \frac{du}{dx} \cos \lambda + \frac{du}{dy} \cos \mu + \frac{du}{dz} \cos \nu + h u \quad (\text{for the points at the surface})$$

moreover, the expansion will in general give the value of the function only for the points of the body; the function may fail to be represented by this expansion if one considers a point situated outside the body or even at its surface.

[p. 137]

I believe that the series $\Sigma \, \frac{u \int f(x, y, z) u' \omega}{\int u u' \omega}$ is always convergent, but the demonstration of this remarkable property is very difficult in general; one can verify the convergence in some particular cases, for example in the case of the series $\frac{1}{2\pi} \int_0^{2\pi} f(a) \, da + \frac{1}{\pi} \int_0^{2\pi} f(a) \, da \sum_{i=1}^{i=\infty} \cos i(x - a)$, which is one of the simplest and most useful that are contained in the general series; indeed, one need only consider the limit toward which the function

$$\frac{1}{2\pi} \int_0^{2\pi} f(a) \, da + \frac{1}{\pi} \int_0^{2\pi} f(a) \, da \sum_{i=1}^{i=n} \cos i(a - a)$$

[Translator's note: printed $\cos i(a - a)$ instead of $\cos i(x - a)$.] converges as $n$ increases; now since

$$\sum_{i=1}^{i=n} \cos i(x - a) = \frac{\sin\left(n - \frac{1}{2}\right)(x - a)}{2 \sin \frac{x - a}{2}} - \frac{1}{2}$$

[Translator's note: misprint in the Dirichlet kernel formula: printed $n - \frac{1}{2}$ (and below $\varepsilon = \frac{2}{2n - 1}$) instead of $n + \frac{1}{2}$ (and $\varepsilon = \frac{2}{2n + 1}$). The identity for $\sum_{i=1}^n \cos i\theta$ has $n + \frac{1}{2}$ in the numerator.] the preceding function may be replaced by the following:

$$\frac{1}{2\pi} \int_0^{2\pi} \frac{f(a) \sin\left(\frac{x - a}{\varepsilon}\right)}{\sin\left(\frac{x - a}{2}\right)} \, da,$$

$\varepsilon$ being a very small quantity $= \frac{2}{2n - 1}$; it is easy to see that the portion of the last integral in which $a$ differs sensibly from $x$ is zero, because the arc $\frac{x - a}{\varepsilon}$ varies very rapidly and passes from $0$ to $2\pi$ before the function $\frac{f(a)}{\sin\left(\frac{x - a}{2}\right)}$ has varied sensibly; hence one may disregard the variability of the factor $\frac{f(a)}{\sin\left(\frac{x - a}{2}\right)}$ in all elements of the integral where $a$ differs sensibly from $x$; one may moreover regard the function $f(a)$ as constant even when $a$ differs from $x$ only by an insensible quantity: but the quantity $\frac{1}{\sin\left(\frac{x - a}{2}\right)}$ then varies very rapidly and it will be impossible to regard it as constant; one will have

[p. 138]

$$\frac{1}{2\pi} \int_0^{2\pi} \frac{f(a) \sin\left(\frac{x - a}{\varepsilon}\right)}{\sin\left(\frac{x - a}{2}\right)} \, da = \frac{f(x)}{2\pi} \int_0^{2\pi} \frac{\sin\left(\frac{x - a}{\varepsilon}\right)}{\sin\left(\frac{x - a}{2}\right)} \, da = f(x)$$

and consequently

$$f(x) = \frac{1}{2\pi} \int_0^{2\pi} f(a) \, da + \frac{1}{\pi} \int_0^{2\pi} f(a) \, da \sum_{i=1}^{i=\infty} \cos i(x - a). \tag{22}$$

I shall remark in closing that the quantity $\vartheta^2$ which enters into equation (20) is necessarily real; this is a consequence of the principle of the communication of heat, but so general a truth ought to be made evident by mathematical analysis; which indeed comes about, for

$$v = \left(\frac{1}{2\pi}\right)^3 \int_{-\infty}^{+\infty} f(a, b, c) \cos(x - a)\alpha \cos(y - b)\beta \cos(z - c)\gamma \, e^{-(\alpha^2 + \beta^2 + \gamma^2) t} \, d\alpha \, d\beta \, d\gamma \, da \, db \, dc$$

or else: setting for brevity $(x - a)^2 + (y - b)^2 + (z - c)^2 = \varrho^2$,

$$v = \frac{1}{2\pi^2} \int_0^\infty e^{-r^2 t} r \, dr \int_{-\infty}^{+\infty} f(a, b, c) \frac{\sin r\varrho}{\varrho} \, da \, db \, dc \tag{23}$$

now it is evident that in these equations the quantities $\alpha^2 + \beta^2 + \gamma^2$ and $r^2$ are real and positive. One has

$$\int_{-\infty}^{+\infty} f(a, b, c) \frac{\sin r\varrho}{\varrho} \, da \, db \, dc$$

$$= \int_0^\infty \int_0^\pi \int_0^{2\pi} \varphi(x + \varrho \cos p \sin q, \, y + \varrho \sin p \sin q, \, z + \varrho \cos q) \varrho \sin r\varrho \sin q \, dp \, dq \, d\varrho$$

[Translator's note: the integrand switches from $f(a, b, c)$ to $\varphi(\dots)$ here and in equation (24).] so that, supposing

$$\Delta = \varrho \int_0^\pi \int_0^{2\pi} \varphi(x + \varrho \cos p \sin q, \, y + \varrho \sin p \sin q, \, z + \varrho \cos q) \sin q \, dp \, dq, \tag{24}$$

$$u = \int_0^\infty \Delta \sin r\varrho \, d\varrho \tag{25}$$

one will have

$$v = \frac{1}{2\pi^2} \int_0^\infty e^{-r^2 t} u \, v \, dv \tag{26}$$

[Translator's note: misprint in equation (26): printed $u \, v \, dv$ instead of $u \, r \, dr$.] everything reduces to finding the quantity $\Delta$, which satisfies the equation

$$\frac{d^2 \Delta}{d\varrho^2} = \frac{d^2 \Delta}{dx^2} + \frac{d^2 \Delta}{dy^2} + \frac{d^2 \Delta}{dz^2} \tag{22}$$

[Translator's note: the final equation is numbered (22) in the original instead of (27).] which presents itself in the theory of sound.
