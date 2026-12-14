<!-- AI-drafted partial translation from the German; section numbers, equation numbers, and footnotes follow the original. -->

*Translated from the German original in* Journal für die reine und angewandte Mathematik *(Crelle's Journal), vol. 80 (1875), pp. 1–32, read from the page images of the Göttingen Digitalisierungszentrum (GDZ) scan ([PPN243919689\_0080](http://resolver.sub.uni-goettingen.de/purl?PPN243919689_0080); [EuDML](http://eudml.org/doc/148281)). Draft translation by Gemini (AI), not yet checked by a second reader. This is a **partial translation** covering the Introduction (pp. 1–5), §. I in full (pp. 5–12), and the second part of §. III containing the heat-equation counterexample and analyticity characterization (pp. 21–24); §§ II, III (first part, pp. 18–21), and IV (pp. 24–32) remain to be translated. Printed page numbers are given as [p. 1] etc. Apparent misprints are kept as printed and flagged in [square-bracketed translator's notes].*

---

**[p. 1]**

## On the theory of partial differential equations \*).

**(By Frau *Sophie von Kowalevsky*.)**

### Introduction.

Let an algebraic differential equation

$$G\left(x, y, \frac{dy}{dx}, \cdots \frac{d^n y}{dx^n}\right) = 0 \tag{1.}$$

be given, where $G$ denotes an entire rational function [i.e., polynomial] of the independent variable $x$, of the quantity $y$ to be determined as a function of it, and of its derivatives with respect to $x$ up to the $n$-th order.

An *analytic* function is completely determined as soon as any regular branch of it is given. It therefore comes down to determining, in the most general way, a power series

$$\sum_{\nu=0}^{\infty} b_\nu \frac{(x - a)^\nu}{\nu!},$$

where $a, b_0, b_1, \ldots$ denote constants, so that, substituted for $y$, it satisfies the given differential equation and converges within a certain domain surrounding the point $a$.

It must therefore happen, when one substitutes this series for $y$ into the expression $G\left(x, y, \frac{dy}{dx}, \cdots \frac{d^n y}{dx^n}\right)$ and expands it in powers of $x - a$, that every individual coefficient of this expansion vanishes.

Thus one first obtains between $a, b_0, b_1, \ldots b_n$ the equation

$$G(a, b_0, b_1, \ldots b_n) = 0. \tag{2.}$$

Now, if $y$ is any regular function of $x$, the $\lambda$-th derivative of

$$G\left(x, y, \frac{dy}{dx}, \cdots \frac{d^n y}{dx^n}\right)$$

has the form

$$G'\left(x, y, \frac{dy}{dx}, \cdots \frac{d^n y}{dx^n}\right)\frac{d^{n+\lambda} y}{dx^{n+\lambda}} + H_\lambda\left(x, y, \frac{dy}{dx}, \cdots \frac{d^{n+\lambda-1} y}{dx^{n+\lambda-1}}\right),$$

where $G'$ denotes the partial derivative of $G$ with respect to $\frac{d^n y}{dx^n}$, and $H_\lambda$ denotes an

> \*) This treatise has appeared simultaneously as an inaugural dissertation for obtaining the doctoral degree at the Philosophical Faculty of Göttingen.

**[p. 2]** entire rational function of $x, y, \frac{dy}{dx}, \cdots \frac{d^{n+\lambda-1} y}{dx^{n+\lambda-1}}$. Thus (for $\lambda = 1, 2, \ldots \infty$) we must have

$$G'(a, b_0, b_1, \ldots b_n) b_{n+\lambda} + H_\lambda(a, b_0, b_1, \ldots b_{n+\lambda-1}) = 0 \tag{3.}$$

if the coefficient of $(x - a)^\lambda$ in the aforementioned expansion of

$$G\left(x, y, \frac{dy}{dx}, \cdots \frac{d^n y}{dx^n}\right)$$

is to vanish. Conversely, the series assumed for $y$ satisfies equation (1.) *formally* if equation (2.) and all equations (3.) are fulfilled.

By equations (3.), however, all coefficients $b_\nu$ whose index is $> n$ are uniquely determined as soon as $a, b_0, b_1, \ldots b_n$ are given and at the same time $G'(a, b_0, b_1, \ldots b_n)$ has a value different from zero.

Thus one obtains the theorem:

"If one chooses the constants

$$a, \quad b_0, \quad b_1, \quad \ldots \quad b_n$$

arbitrarily, yet in such a way that the equation

$$G(a, b_0, b_1, \ldots b_n) = 0$$

has a simple root $b_n$, then the quantities

$$b_{n+1}, \quad b_{n+2}, \quad \ldots$$

can always be determined in a unique manner so that

$$\sum_{\nu=0}^{\infty} b_\nu \frac{(x - a)^\nu}{\nu!},$$

substituted for $y$, *formally* satisfies equation (1.)."

*However, this series is also always convergent within a certain domain and, when $x$ is taken within that domain, represents a function satisfying the given differential equation. From every such series there further arises a definite (single-valued or multi-valued) analytic function, every regular branch of which likewise satisfies the given differential equation* \*).

> \*) This theorem is first stated in the *Weierstrass* memoir "Zur Theorie der analytischen Facultäten" (*Crelle's Journal*, vol. 51, p. 43), and was proved shortly thereafter also by Messrs. *Briot* and *Bouquet* (*Journal de l'École polytechnique*, cah. 36). It remains valid when the expression on the left-hand side of equation (1.) is a single-valued function expandable in an everywhere-convergent power series of the quantities $x, y, \frac{dy}{dx}, \cdots \frac{d^n y}{dx^n}$.

**[p. 3]** Conversely, every analytic function $y$ satisfying the given differential equation has infinitely many regular branches determinable by the stated procedure, unless it is a so-called singular solution of the differential equation, i.e., satisfies in addition the equation

$$G'\left(x, y, \frac{dy}{dx}, \cdots \frac{d^n y}{dx^n}\right) = 0.$$

In this case, however, by combining the two equations

$$G = 0, \qquad G' = 0$$

one can obtain for the determination of the function $y$ either an algebraic equation or a differential equation of which it is not a singular solution.

Analogous theorems hold further when, for the determination of several functions of one independent variable, a system of equally many algebraic differential equations is given.

Such a system can always be brought into the form [Translator's note: the original equation numbering skips `(4.)`, jumping directly from `(3.)` on p. 2 to `(5.)` here.]

$$\begin{cases} G'(x, y_0, y_1, \ldots y_n)\dfrac{dy_1}{dx} - G_1(x, y_0, y_1, \ldots y_n) = 0, \\[6pt] \cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots \\[6pt] G'(x, y_0, y_1, \ldots y_n)\dfrac{dy_n}{dx} - G_n(x, y_0, y_1, \ldots y_n) = 0 \end{cases} \tag{5.}$$

where $y_1, \ldots y_n$ are the functions to be determined, $y_0$ is an auxiliary quantity connected with $x, y_1, \ldots y_n$ by an irreducible algebraic equation

$$G(x, y_0, y_1, \ldots y_n) = 0, \tag{6.}$$

$G, G_1, \ldots G_n$ are entire rational functions of $x, y_0, y_1, \ldots y_n$, and $G'$ is the partial derivative of $G$ with respect to $y_0$ \*).

If one then sets, for $\lambda = 0, 1, \ldots n$,

$$y_\lambda = \sum_{\mu=0}^{\infty} b_{\lambda,\mu} \frac{(x - a)^\mu}{\mu!}, \tag{7.}$$

and chooses

$$a, \quad b_{1,0}, \quad b_{2,0}, \quad \ldots \quad b_{n,0}$$

in such a way that the equation

$$G(a, b_{0,0}, b_{1,0}, \ldots b_{n,0}) = 0$$

> \*) How every system of algebraic differential equations can be reduced to this "canonical" form is taught by *Jacobi* in the memoirs: "De investigando ordine systematis differentialium vulgarium cujuscunque" (*Borchardt's Journal*, vol. 64, p. 237) and "De aequationum differentialium systemate non normali ad formam normalem revocanda" (*Vorlesungen über Dynamik*, Appendix, p. 55).

**[p. 4]** solved for $b_{0,0}$, has a finite, simple root, and takes this root for $b_{0,0}$, then—by expanding the expressions on the left-hand sides of equations (5.), (6.) in powers of $x - a$ and setting the coefficients of the individual powers equal to zero—the quantities

$$\begin{matrix} b_{0,1}, & b_{0,2}, & \ldots \\ b_{1,1}, & b_{1,2}, & \ldots \\ \cdot & \cdot & \cdot \\ b_{n,1}, & b_{n,2}, & \ldots \end{matrix}$$

can be determined in a unique manner so that equations (5.), (6.) are *formally* satisfied.

Then, however, the resulting $n + 1$ series (7.) are also always convergent within a certain domain and, when $x$ is restricted to this domain, represent a system of $n + 1$ functions which genuinely satisfy the equations in question.

From this there then arises a system of (single-valued or multi-valued) analytic functions of such a nature that any $n + 1$ associated regular branches of them likewise satisfy equations (5.), (6.).

Conversely, if a system of $n + 1$ analytic functions satisfies equations (5.), (6.), but not at the same time the equation

$$\frac{\partial G(x, y_0, y_1, \ldots y_n)}{\partial y_0}$$

[Translator's note: printed without `= 0` here and in the next paragraph.] (i.e., if it does not form a singular solution of the system of partial differential equations [Translator's note: printed *partiellen Differentialgleichungen*, a slip for *gewöhnlichen Differentialgleichungen*, as (5.)–(6.) is a system of ordinary differential equations]), then, excluding special values of $a$, every system of associated elements \*) of these functions can be expressed by series formed in the manner described.

The singular solutions, however, are obtained by combining the given equations (5.), (6.) with the equation

$$\frac{\partial G(x, y_0, y_1, \ldots y_n)}{\partial y_0}.$$

These theorems, in the given formulation, I take from the lectures of Herr *Weierstrass*, my revered teacher. In the pre-

> \*) Cf. §. III. at the beginning.

**[p. 5]** sent work I have now occupied myself with the problem of investigating whether and to what extent they can be extended to the case in which partial algebraic differential equations are given for the determination of analytic functions of several variables.

---

### §. I.

I first consider the following system of partial differential equations, in which $x, x_1, \ldots x_r$ denote independent variables and $\varphi_1, \ldots \varphi_n$ denote functions of them to be determined, while the $G_{\alpha\beta}^{(\gamma)}(\varphi_1, \ldots \varphi_n)$ are to be given functions of $\varphi_1, \ldots \varphi_n$ represented in the form of ordinary power series convergent within a certain domain:

$$\begin{cases} \dfrac{\partial \varphi_1}{\partial x} = \displaystyle\sum_{\beta=1}^{n} G_{1,\beta}^{(1)}(\varphi_1, \ldots \varphi_n)\frac{\partial \varphi_\beta}{\partial x_1} + \cdots + \sum_{\beta=1}^{n} G_{r,\beta}^{(1)}(\varphi_1, \ldots \varphi_n)\frac{\partial \varphi_\beta}{\partial x_r}, \\[10pt] \cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots \\[10pt] \dfrac{\partial \varphi_n}{\partial x} = \displaystyle\sum_{\beta=1}^{n} G_{1,\beta}^{(n)}(\varphi_1, \ldots \varphi_n)\frac{\partial \varphi_\beta}{\partial x_1} + \cdots + \sum_{\beta=1}^{n} G_{r,\beta}^{(n)}(\varphi_1, \ldots \varphi_n)\frac{\partial \varphi_\beta}{\partial x_r}. \end{cases} \tag{1.}$$

In order to be able to express myself more concisely, I shall always understand in what follows by a power series of several variables $(x, x_1, \ldots x_r)$ one that contains only whole and positive [i.e., nonnegative integer] powers of these quantities. Assuming this, the following theorems hold:

A. If

$$\varphi(x_1, \ldots x_r)_{1,0}, \quad \ldots \quad \varphi(x_1, \ldots x_r)_{n,0}$$

are $n$ arbitrarily chosen power series which possess a common, even if bounded, domain of convergence and all vanish at the point

$$(x_1 = 0, \quad x_2 = 0, \quad \ldots \quad x_r = 0),$$

— then there exist $n$ definite power series of $(x, x_1, \ldots x_r)$ which for $x = 0$ reduce respectively to

$$\varphi(x_1, \ldots x_r)_{1,0}, \quad \ldots \quad \varphi(x_1, \ldots x_r)_{n,0}$$

and, substituted for $\varphi_1, \ldots \varphi_n$ in the given differential equations, *formally* satisfy them.

B. These $n$ series are all unconditionally convergent in a certain domain and represent functions which genuinely satisfy the differential equations (1.).

**[p. 6]** If one substitutes into equations (1.) for $\varphi_1, \ldots \varphi_n$ series of the form

$$\begin{aligned} \varphi_1 &= \varphi(x_1, \ldots x_r)_{1,0} + \sum_{\nu=1}^{\infty} \varphi(x_1, \ldots x_r)_{1,\nu} \frac{x^\nu}{\nu!}, \\ &\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots \\ \varphi_n &= \varphi(x_1, \ldots x_r)_{n,0} + \sum_{\nu=1}^{\infty} \varphi(x_1, \ldots x_r)_{n,\nu} \frac{x^\nu}{\nu!}, \end{aligned}$$

then, by expanding the expressions on both sides in each equation in powers of $x$, one obtains first

$$\begin{aligned} \varphi(x_1, \ldots x_r)_{1,1} &= \sum_{\beta=1}^{n} G_{1,\beta}^{(1)}(\varphi_{1,0}, \ldots \varphi_{n,0})\frac{\partial \varphi_{\beta,0}}{\partial x_1} + \cdots + \sum_{\beta=1}^{n} G_{r,\beta}^{(1)}(\varphi_{1,0}, \ldots \varphi_{n,0})\frac{\partial \varphi_{\beta,0}}{\partial x_r}, \\ &\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots \\ \varphi(x_1, \ldots x_r)_{n,1} &= \sum_{\beta=1}^{n} G_{1,\beta}^{(n)}(\varphi_{1,0}, \ldots \varphi_{n,0})\frac{\partial \varphi_{\beta,0}}{\partial x_1} + \cdots + \sum_{\beta=1}^{n} G_{r,\beta}^{(n)}(\varphi_{1,0}, \ldots \varphi_{n,0})\frac{\partial \varphi_{\beta,0}}{\partial x_r}, \end{aligned}$$

and then each of the functions

$$\varphi(x_1, \ldots x_r)_{1,\nu}, \quad \ldots \quad \varphi(x_1, \ldots x_r)_{n,\nu}$$

expressed as an entire rational function of a certain number of the derivatives of $\varphi_{1,0}, \ldots \varphi_{n,0}$ with respect to $x_1, \ldots x_r$, whose coefficients are power series of $\varphi_{1,0}, \ldots \varphi_{n,0}$. Here it is to be remarked that every coefficient of the latter is composed out of a finite number of the coefficients of the expressions $G_{\alpha,\beta}^{(\gamma)}$ solely by addition and multiplication.

If now

$$\begin{cases} \varphi(x_1, \ldots x_r)_{1,0} = \displaystyle\sum_{\nu_1=0\ldots\infty, \ldots \nu_r=0\ldots\infty} \left(\varphi_{0,\nu_1,\ldots\nu_r}^{(1)} \frac{x_1^{\nu_1}}{\nu_1!} \cdots \frac{x_r^{\nu_r}}{\nu_r!}\right), \\[10pt] \cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots \\[10pt] \varphi(x_1, \ldots x_r)_{n,0} = \displaystyle\sum_{\nu_1=0\ldots\infty, \ldots \nu_r=0\ldots\infty} \left(\varphi_{0,\nu_1,\ldots\nu_r}^{(n)} \frac{x_1^{\nu_1}}{\nu_1!} \cdots \frac{x_r^{\nu_r}}{\nu_r!}\right), \end{cases} \tag{2.}$$

and one sets

$$\varphi(x_1, \ldots x_r)_{a,\nu} = \sum_{\nu_1=0\ldots\infty, \ldots \nu_r=0\ldots\infty} \left(\varphi_{\nu,\nu_1,\ldots\nu_r}^{(\alpha)} \frac{x_1^{\nu_1}}{\nu_1!} \cdots \frac{x_r^{\nu_r}}{\nu_r!}\right) \qquad (\alpha = 1, \ldots n), \tag{3.}$$

[Translator's note: the subscript on the left-hand side of (3.) is printed $a, \nu$ instead of $\alpha, \nu$.] then each of the quantities

$$\varphi_{\nu,\nu_1,\ldots\nu_r}^{(\alpha)} \qquad (\alpha = 1, \ldots n)$$

results as an entire rational function of a finite number of the quantities

$$\varphi_{0,\mu_1,\ldots\mu_r}^{(\alpha)} \qquad (\alpha = 1, \ldots n)$$

**[p. 7]** and of the coefficients of the

$$G_{\alpha,\beta}^{(\gamma)}(\varphi_1, \ldots \varphi_n),$$

and the given differential equations are then formally satisfied if one sets

$$\begin{cases} \varphi_\alpha &= \displaystyle\sum_{\mu=0\ldots\infty}\left(\varphi(x_1, \ldots x_r)_{\alpha,\mu} \frac{x^\mu}{\mu!}\right), \\[10pt] &= \displaystyle\sum_{\mu=0\ldots\infty,\, \mu_1=0\ldots\infty, \ldots \mu_r=0\ldots\infty}\left(\varphi_{\mu,\mu_1,\ldots\mu_r}^{(\alpha)} \frac{x^\mu}{\mu!} \cdot \frac{x_1^{\mu_1}}{\mu_1!} \cdots \frac{x_r^{\mu_r}}{\mu_r!}\right) \end{cases} \qquad (\alpha = 1, \ldots n). \tag{4.}$$

Now, in order to prove that these series are all unconditionally convergent within a certain domain, I replace the given system of differential equations by another of the same form:

$$\begin{cases} \dfrac{\partial \psi_1}{\partial x} = \displaystyle\sum_{\beta=1}^{n} \overline{G}_{1,\beta}^{(n)}(\psi_1, \ldots \psi_n)\frac{\partial \psi_\beta}{\partial x_1} + \cdots + \sum_{\beta=1}^{n} \overline{G}_{r,\beta}^{(1)}(\psi_1, \ldots \psi_n)\frac{\partial \psi_\beta}{\partial x_r}, \\[10pt] \cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots \\[10pt] \dfrac{\partial \psi_n}{\partial x} = \displaystyle\sum_{\beta=1}^{n} \overline{G}_{1,\beta}^{(n)}(\psi_1, \ldots \psi_n)\frac{\partial \psi_\beta}{\partial x_1} + \cdots + \sum_{\beta=1}^{n} \overline{G}_{r,\beta}^{(n)}(\psi_1, \ldots \psi_n)\frac{\partial \psi_\beta}{\partial x_r}, \end{cases} \tag{5.}$$

[Translator's note: in the first line of (5.), the first coefficient is printed $\overline{G}_{1,\beta}^{(n)}$ instead of $\overline{G}_{1,\beta}^{(1)}$.] in which, in each of the series $\overline{G}_{\alpha,\beta}^{(\gamma)}(\psi_1, \ldots \psi_n)$, every individual coefficient is positive and not smaller than the absolute value of the corresponding coefficient in $G_{\alpha,\beta}^{(\gamma)}(\psi_1, \ldots \psi_n)$. At the same time, in place of each of the series $\varphi(x_1, \ldots x_r)_{\alpha,0}$ ($\alpha = 1, \ldots n$) I take another series $\psi(x_1, \ldots x_r)_{\alpha,0}$, in which likewise every individual coefficient is positive and not smaller than the absolute value of the corresponding coefficient in $\varphi(x_1, \ldots x_r)_{\alpha,0}$. If then

$$\psi_{\mu,\mu_1,\ldots\mu_r}^{(\alpha)}$$

denotes the expression which now takes the place of

$$\varphi_{\mu,\mu_1,\ldots\mu_r}^{(\alpha)},$$

it is clear from what has been said about the composition of the latter from the coefficients of the series $G_{\alpha,\beta}^{(\gamma)}$ and $\psi_{\alpha,0}$ [Translator's note: printed $\psi_{\alpha,0}$, should be $\varphi_{\alpha,0}$] that the former will be positive and not smaller than the absolute value of the other. If one can therefore prove of the series $\psi_1, \ldots \psi_n$, where

$$\psi_\alpha = \sum_{\mu=0\ldots\infty,\, \mu_1=0\ldots\infty, \ldots \mu_r=0\ldots\infty}\left(\psi_{\mu,\mu_1,\ldots\mu_r}^{(\alpha)} \frac{x^\mu}{\mu!} \cdot \frac{x_1^{\mu_1}}{\mu_1!} \cdots \frac{x_r^{\mu_r}}{\mu_r!}\right) \qquad (\alpha = 1, \ldots n),$$

**[p. 8]** that they are all convergent within a certain domain, then the same is established for the series $\varphi_1, \ldots \varphi_n$.

Assuming this, let a positive quantity $g$ be chosen, as is always possible, so that all the series $G_{\alpha,\beta}^{(\gamma)}(\varphi_1, \ldots \varphi_n)$ converge when

$$\varphi_1 = \varphi_2 = \cdots = \varphi = g$$

[Translator's note: the last $\varphi$ is printed without the subscript $n$.] is set; then one can choose a second, likewise positive, quantity $G$ so that from the fraction

$$\frac{G}{1 - \dfrac{\psi_1 + \psi_2 + \cdots + \psi_n}{g}},$$

when it is expanded in ascending powers of $\psi_1, \ldots \psi_n$, there arises a series $\overline{G}(\psi_1, \ldots \psi_n)$ in which every individual coefficient is positive and greater than the absolute value of the corresponding coefficient in each of the series $G_{\alpha,\beta}^{(\gamma)}(\varphi_1, \ldots \varphi_n)$.

Likewise one can choose two positive quantities $g'$ and $\rho$ so that in the series which arises from the expansion of the fraction

$$\frac{g'(x_1 + x_2 + \cdots + x_r)}{1 - \dfrac{x_1 + x_2 + \cdots + x_r}{\rho}}$$

in ascending powers of $x_1, \ldots x_\rho$ [Translator's note: printed $x_\rho$, should be $x_r$] and which may be denoted by $\psi(x_1, \ldots x)_0$ [Translator's note: the final $x$ is printed without the subscript $r$], every coefficient is positive and greater than the absolute value of the corresponding coefficient in each of the series

$$\varphi(x_1, \ldots x_r)_{1,0}, \quad \ldots \quad \varphi(x_1, \ldots x_r)_{n,0}.$$

If then in the system (5.) all the series are taken to be

$$\overline{G}_{\alpha,\beta}^{(\gamma)}(\psi_1, \ldots \psi_n) = \overline{G}(\psi_1, \ldots \psi_n),$$

and at the same time it is stipulated that for $x = 0$ each of the functions $\psi_\alpha$ shall reduce to

$$\psi(x_1, \ldots x_r)_0,$$

then the conditions just stated are fulfilled, and it therefore only needs to be proved that the series $\psi_1, \ldots \psi_n$ thus defined are convergent within a certain domain.

Under the assumptions made, however, all the series $\psi_1, \ldots \psi_n$ become equal to one another and functions solely of $x$ and of

$$\left(\frac{x_1 + x_2 + \cdots + x_r}{\rho}\right).$$

**[p. 9]** The system (5.) therefore reduces, if one sets

$$\psi = \frac{\psi_1 + \cdots + \psi_n}{g}, \qquad y = \frac{x_1 + \cdots + x_r}{\rho},$$

so that $\psi_\alpha = \frac{g}{n}\psi$ (for $\alpha = 1 \ldots n$), to the single partial differential equation

$$\frac{\partial \psi}{\partial x} = \frac{a}{1 - \psi}\frac{\partial \psi}{\partial y}, \tag{6.}$$

where $a$ denotes a positive constant.

To this must still be added the condition that for $x = 0$

$$\psi \quad \text{shall reduce to} \quad \frac{by}{1 - y},$$

where $b$ likewise denotes a constant.

Equation (6.) states nothing further than that there exists a relation between the quantities $\psi$ and $(1 - \psi) y + a x$. This relation, however, becomes completely determined by the stipulation that $\psi$ shall reduce to $\frac{by}{1 - y}$ for $x = 0$; and one obtains between $\psi, x, y$ the equation

$$(1 - \psi) y + a x = \frac{1 - \psi}{b + \psi}\psi,$$

from which one obtains

$$\psi = \frac{1 - (1 - b) y - a x - \sqrt{(1 - (1 + b) y - a x)^2 - 4 a b x}}{2(1 - y)},$$

with the condition that in expanding this expression in powers of $x, y$, the initial term in the expansion of the square root shall be $1$.

The power series of $x, y$ thus resulting now has a definite domain of convergence, and at the same time its coefficients are positive throughout, as one sees immediately when one carries out the expansion of $\psi$ according to the method set forth above. Therefore the power series of $(x, x_1, \ldots x_r)$ into which $\psi$ transforms under the substitution

$$y = \frac{x_1 + \cdots + x_r}{\rho}$$

will also possess a definite domain of convergence. For every system of values $(x, x_1, \ldots x_r)$ contained within this domain, the series $\varphi_1, \ldots \varphi_n$ are then certainly also all unconditionally convergent. They therefore possess in any case a common domain of convergence and, when

**[p. 10]** one restricts the variables $(x, x_1, \ldots x_r)$ to a region lying within it in such a way that for every system of values $(x, x_1, \ldots x_r)$ contained in the latter, the system of corresponding values of $(\varphi_1, \ldots \varphi_n)$ belongs to the common domain of convergence of the series $G_{\alpha,\beta}^{(\gamma)}$, they represent functions of $(x, x_1, \ldots x_r)$ which satisfy the given differential equations and at the same time reduce for $x = 0$ to

$$\varphi(x_1, \ldots x_r)_{1,0}, \quad \ldots \quad \varphi(x_1, \ldots x_r)_{n,0};$$

Q.E.D.

*Addenda:*

A) It has been assumed that $\varphi(x_1, \ldots x_r)_{1,0}, \ldots \varphi(x_1, \ldots x_r)_{n,0}$ all vanish when each of the quantities $(x, x_1, \ldots x_r)$ receives the value zero. The theorems developed retain their validity, however, if only the functions $\varphi_{\alpha,0}$ are chosen such that the system of values

$$\varphi(0 \ldots 0)_{1,0}, \quad \ldots \quad \varphi(0 \ldots 0)_{n,0}$$

belongs to the common domain of convergence of the series $G_{\alpha,\beta}^{(\gamma)}$, as follows immediately from the given proof if one introduces

$$\varphi_1 - \varphi(0 \ldots 0)_{1,0}, \quad \ldots \quad \varphi_n - \varphi(0 \ldots 0)_{n,0}$$

as the functions to be determined.

B) Further, all the theorems remain valid if, in place of the system of differential equations considered, the following one is given, in which all the functions $G_{\alpha,\beta}^{(\gamma)}(\varphi_1, \ldots \varphi_n)$ have the same character as in the former:

$$\begin{cases} \dfrac{\partial \varphi_1}{\partial x} = \displaystyle\sum_{\nu=1\ldots r,\, \beta=1\ldots n} \left(G_{\nu,\beta}^{(1)}(\varphi_1, \ldots \varphi_n)\frac{\partial \varphi_\beta}{\partial x_\nu}\right) + G_{0,0}^{(1)}(\varphi_1, \ldots \varphi_n), \\[10pt] \cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots \\[10pt] \dfrac{\partial \varphi_n}{\partial x} = \displaystyle\sum_{\nu=1\ldots r,\, \beta=1\ldots n} \left(G_{\nu,\beta}^{(n)}(\varphi_1, \ldots \varphi_n)\frac{\partial \varphi_\beta}{\partial x_\nu}\right) + G_{0,0}^{(n)}(\varphi_1, \ldots \varphi_n). \end{cases} \tag{$1^a.$}$$

This follows at once if one adjoins to the foregoing equations a new one

$$\frac{\partial \varphi_0}{\partial x} = 0$$

with the stipulation that for $x = 0$

$$\varphi_0 = x_1$$

**[p. 11]** shall hold, so that one may multiply each of the terms $G_{0,0}^{(p)}$ by $\frac{\partial \varphi_0}{\partial x_1}$, and in this way obtains a system of equations of the form (1.). —

C) Next, the theorems in question retain their validity even when, in the systems of equations (1.) and ($1^a.$), the functions $G_{\alpha,\beta}^{(\gamma)}$ are all or in part quotients of two power series. In this case one only has to choose the system of values

$$\varphi(0 \ldots 0)_{1,0}, \quad \ldots \quad \varphi(0 \ldots 0)_{n,0}$$

so that it belongs to the common domain of convergence of all numerators and denominators and none of the denominators vanishes when one sets

$$\varphi_1 = \varphi(0 \ldots 0)_{1,0}, \quad \ldots \quad \varphi_n = \varphi(0 \ldots 0)_{n,0}.$$

For when these conditions are fulfilled, the functions $G_{\alpha,\beta}^{(\gamma)}$ can all be expanded in power series of

$$\varphi_1 - \varphi(0 \ldots 0)_{1,0}, \quad \ldots \quad \varphi_n - \varphi(0 \ldots 0)_{n,0},$$

whereby the system of equations is given the originally assumed form.

D) If one now observes that the series resulting for $\varphi_1, \ldots \varphi_n$ by the procedure set forth are completely determined by the requirement that they satisfy the given differential equations and reduce for $x = 0$ respectively to

$$\varphi(x_1, \ldots x_r)_{1,0}, \quad \ldots \quad \varphi(x_1, \ldots x_r)_{n,0},$$

then finally, summarizing all of the foregoing, one obtains the following result:

Let there be given a system of partial [Translator's note: damaged type printed *paeller* in the scan] differential equations of the form

$$\begin{cases} G^{(1)}(\varphi_1, \ldots \varphi_n)\dfrac{\partial \varphi_1}{\partial x} = \displaystyle\sum_{\alpha=1\ldots r,\, \beta=1\ldots n} \left(G_{\alpha,\beta}^{(1)}(\varphi_1, \ldots \varphi_n)\frac{\partial \varphi_\beta}{\partial x_\alpha}\right) + G_{0,0}^{(1)}(\varphi_1, \ldots \varphi_n), \\[10pt] \cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots\cdots \\[10pt] G^{(n)}(\varphi_1, \ldots \varphi_n)\dfrac{\partial \varphi_n}{\partial x} = \displaystyle\sum_{\alpha=1\ldots r,\, \beta=1\ldots n} \left(G_{\alpha,\beta}^{(n)}(\varphi_1, \ldots \varphi_n)\frac{\partial \varphi_\beta}{\partial x_\alpha}\right) + G_{0,0}^{(n)}(\varphi_1, \ldots \varphi_n), \end{cases} \tag{$1^b.$}$$

in which the $G_{\alpha,\beta}^{(\gamma)}$ and $G^{(\gamma)}$ are all power series of $\varphi_1, \ldots \varphi_n$, and let $n$ power series of $x, x_1, \ldots x_r$

$$\varphi_1(x, x_1, \ldots x_r), \quad \ldots \quad \varphi_n(x, x_1, \ldots x_r)$$

**[p. 12]** be constructed in any manner such that, substituted for $\varphi_1, \ldots \varphi_n$, they formally satisfy the differential equations, so that in each of these equations the expressions on the left- and right-hand sides, when expanded in powers of $x, x_1, \ldots x_r$, agree in the coefficients of corresponding terms; then those series will always converge within a certain domain and represent analytic functions that genuinely satisfy the differential equations, as soon as the following conditions are fulfilled:

a) The series

$$\varphi(0, x_1, \ldots x_r)_1, \quad \ldots \quad \varphi(0, x_1, \ldots x_r)_n$$

must possess a common domain of convergence;

b) the system of values

$$\varphi(0, 0, \ldots 0)_1, \quad \ldots \quad \varphi(0, 0, \ldots 0)_n$$

must be contained within the common domain of convergence of the functions

$$G_{\alpha,\beta}^{(\gamma)}(\varphi_1, \ldots \varphi_n), \quad G^{(\gamma)}(\varphi_1, \ldots \varphi_n);$$

c) none of the functions $G^{(\gamma)}(\varphi_1, \ldots \varphi_n)$ may vanish at the point

$$(\varphi_1 = \varphi(0 \ldots 0)_1, \quad \ldots \quad \varphi_n = \varphi(0 \ldots 0)_n).$$

If in particular the $G_{\alpha,\beta}^{(\gamma)}, G^{(\gamma)}$ are all entire functions or everywhere-convergent series of $\varphi_1, \ldots \varphi_n$, then condition b) is automatically fulfilled.

---

*[§. II (pp. 12–18) and the first part of §. III (pp. 18–21), which prove the theorem for a single $n$-th order algebraic PDE in normal form and show how any single PDE can be brought into normal form by a linear change of independent variables, are omitted in this partial translation.]*

---

**[p. 21]** *(From §. III, second part)*

The transformation of the given differential equation described in the foregoing might appear unnecessary in the case where, although the $n$-th derivative of $\varphi$ with respect to $x$ does not occur in this equation, yet another one $\frac{\partial^m \varphi}{\partial x^m}$ (where $m < n$, but $> 0$) does occur, and moreover in the remaining derivatives

$$\frac{\partial^{\alpha+\alpha_1+\cdots+\alpha_r}\varphi}{\partial x^\alpha \partial x_1^{\alpha_1} \cdots \partial x_r^{\alpha_r}}$$

we have $\alpha < m$.

For if one assumes as above

$$\varphi = \sum \overset{(\nu)}{\varphi}(x_1, \ldots x_r | a_1, \ldots a_r) \frac{(x - a)^\nu}{\nu!},$$

and expands the expression on the left-hand side of the equation in powers of $x - a$, one obtains first an equation between

$$\overset{(0)}{\varphi}, \quad \overset{(1)}{\varphi}, \quad \ldots \quad \overset{(m)}{\varphi}$$

and a certain number of the derivatives of the first $m$ of these functions with respect to $x_1, \ldots x_r$. If one then chooses the series $\overset{(0)}{\varphi}, \overset{(1)}{\varphi}, \ldots \overset{(m-1)}{\varphi}$ arbitrarily, yet so that the equation into which the one just mentioned turns when one sets $x_1 = a_1, \ldots x_r = a_r$, solved for $\overset{(m)}{\varphi}$, has a finite, simple root, then one can determine $\overset{(m)}{\varphi}$ as a power series of $x_1 - a_1, \ldots x_r - a_r$ so that it satisfies the former equation and reduces to that root for $x_1 = a_1, \ldots x_r = a_r$.

The remaining coefficients of the aforementioned expansion then furnish, for the computation of the remaining functions

$$\overset{(m+\nu)}{\varphi}(x_1, \ldots x_r | a_1, \ldots a_r),$$

**[p. 22]** the necessary equations by which they are all uniquely determined.

One thus obtains, quite in the manner set forth above, a power series

$$\varphi(x, x_1, \ldots x_r | a, a_1, \ldots a_r)$$

which, substituted for $\varphi$, formally satisfies the given differential equation.

However, I have noticed that if this series is to be convergent, the functions $\overset{(0)}{\varphi}, \ldots \overset{(m-1)}{\varphi}$ cannot be chosen arbitrarily, but are subject to such restrictions that one may say in general that the series

$$\varphi(x, x_1, \ldots x_r | a, a_1, \ldots a_r)$$

converges at *no* point $(x, x_1, \ldots x_r)$, however close to the point $(a, a_1, \ldots a_r)$ one may take it.

I content myself here with demonstrating this by an example.

Let the differential equation

$$\frac{\partial \varphi}{\partial x} = \frac{\partial^2 \varphi}{\partial y^2}$$

be given. If $\varphi_0(y | b)$ is any power series of $y - b$, then the series

$$\sum_{\nu=0}^{\infty} \frac{d^{2\nu}\varphi_0(y | b)}{dy^{2\nu}} \cdot \frac{(x - a)^\nu}{\nu!}$$

satisfies this differential equation formally, and reduces for $x = a$ to $\varphi_0(y | b)$; it possesses, however, a domain of convergence only for a quite special choice of $\varphi_0(y | b)$, whereas in general it has no definite, finite sum for any system of values $(x, y)$.

Let, for example, $a = 0, b = 0$,

$$\varphi_0(y | b) = \frac{1}{1 - y}.$$

Then

$$\frac{d^n \varphi}{dy^n} = \frac{n!}{(1 - y)^{n+1}},$$

[Translator's note: $\varphi$ is printed without the subscript $0$.] and the above series turns into

$$\sum_{\nu=0}^{\infty} \frac{2\nu!}{\nu!} \frac{x^\nu}{(1 - y)^{2\nu+1}},$$

[Translator's note: $2\nu!$ is printed without parentheses, meaning $(2\nu)!$, as written explicitly on pp. 23–24.] of which it is easy to see that it is divergent, however small $x, y$ are taken.

**[p. 23]** In order to show in general what condition the function $\varphi_0(y | b)$ must satisfy so that an element $\varphi(x, y | a, b)$ satisfying the given differential equation and reducing to $\varphi_0(y | b)$ for $x = a$ may exist, I remark that the differential equation has the normal form with respect to the variable $y$; hence, if one chooses two functions

$$\overset{(0)}{\varphi}(x | a), \qquad \overset{(1)}{\varphi}(x | a)$$

arbitrarily, then by the foregoing one can determine $\varphi(x, y | a, b)$ so that this function satisfies the given differential equation and for $y = b$

$$\varphi(x, y | a, b) \quad \text{reduces to} \quad \overset{(0)}{\varphi}(x | a)$$

and

$$\frac{\partial \varphi(x, y | a, b)}{\partial y} \quad \text{reduces to} \quad \overset{(1)}{\varphi}(x | a).$$

Indeed, since in this case $\overset{(2)}{\varphi}(x | a)$ has only the single value $\dfrac{\partial \overset{(0)}{\varphi}(x | a)}{\partial x}$, one obtains

$$\sum_{\nu=0}^{\infty} \frac{\partial^\nu \overset{(0)}{\varphi}(x | a)}{\partial x^\nu} \frac{(y - b)^{2\nu}}{(2\nu)!} + \sum_{\nu=0}^{\infty} \frac{\partial^\nu \overset{(1)}{\varphi}(x | a)}{\partial x^\nu} \frac{(y - b)^{2\nu+1}}{(2\nu+1)!}$$

as the *most general* expression for $\varphi(x, y | a, b)$.

If now

$$\overset{(0)}{\varphi}(x | a) = \sum_{\nu=0}^{\infty} c_\nu (x - a)^\nu$$

and

$$\overset{(1)}{\varphi}(x | a) = \sum_{\nu=0}^{\infty} c'_\nu (x - a)^\nu,$$

then it follows that

$$\varphi_0(y | b) = \varphi(a, y | a, b) = \sum_{\nu=0}^{\infty} \frac{\nu!}{(2\nu)!} c_\nu (y - b)^{2\nu} + \sum_{\nu=0}^{\infty} \frac{\nu!}{(2\nu+1)!} c'_\nu (y - b)^{2\nu+1}.$$

If one now denotes by $\rho$ a positive quantity smaller than the radius of the common domain of convergence of the series $\overset{(0)}{\varphi}, \overset{(1)}{\varphi}$, and by $|c_\nu|, |c'_\nu|$ the absolute values of $c_\nu, c'_\nu$, then a positive quantity $g$ can be specified such that for every value of $\nu$

$$|c_\nu| < g \rho^{-\nu}, \qquad |c'_\nu| < g \rho^{-\nu}.$$

**[p. 24]** Therefore $\varphi_0(y | b)$ must be chosen so that, for two definite quantities $g, \rho$, in absolute value

$$\begin{aligned} &\text{the coefficient of } (y - b)^{2\nu} &&\text{is smaller than } \frac{\nu!}{(2\nu)!} g \rho^{-\nu}, \\ &\text{the coefficient of } (y - b)^{2\nu+1} &&\text{is smaller than } \frac{\nu!}{(2\nu)!} g \rho^{-\nu}. \end{aligned}$$

[Translator's note: the second line prints $\frac{\nu!}{(2\nu)!} g \rho^{-\nu}$ rather than the sharper $\frac{\nu!}{(2\nu+1)!} g \rho^{-\nu}$ that follows directly from p. 23; since $(2\nu)! \le (2\nu+1)!$, the printed inequality remains valid.]

From this it follows that the series

$$\sum \frac{d^{2\nu}\varphi_0(y | b)}{dy^{2\nu}} \frac{(x - a)^\nu}{\nu!}$$

is never convergent, however small one may take $x - a, y - b$, if the series $\varphi_0(y | b)$ possesses only a bounded domain of convergence. But even if $\varphi_0(y | b)$ is an everywhere-convergent series, the foregoing series can be everywhere divergent. This is the case, for example, if one takes

$$\varphi_0(y | b) = \sum_{\nu=0}^{\infty} \frac{(y - b)^\nu}{(\nu!)^{\frac{1}{3}}},$$

because then the conditions just stated for the coefficients of the series $\varphi_0(y | b)$ are not fulfilled.

---

*[§. IV (pp. 24–32), which extends the existence theorem to general systems of $m$ algebraic partial differential equations of orders $n_1, \ldots, n_m$ in normal form and concludes with a remark on transcendental PDEs dated "Berlin, im Juli 1874", is omitted in this partial translation.]*
