# A quartic lower bound in one nest

Internal research record, 2 December 2026.

For every integer $D\ge 78$, put

$$
m=\left\lfloor\frac{D-6}{12}\right\rfloor,\qquad
n=\left\lfloor\frac{m^2}{28}\right\rfloor .
$$

**One real planar polynomial vector field of total degree exactly $D$ has at least $2n^2$ hyperbolic limit cycles in a single nest around the origin.** The cycles bifurcate simultaneously from regular ovals of one period annulus. The coefficients can be rational. The displayed lower bound is asymptotic to $D^4/8{,}128{,}512$. It gives the same lower bound for the unrestricted count and exceeds the order $D^3\log D$.

The gain comes from the restriction of planar polynomials to two sides of a sheared rectangle. On $y=x^m+s$, the planar monomial $x^b(y-s)^a$ restricts to $x^{ma+b}$. This allows an entire polynomial of degree $m^2$ in the contour parameter to be prescribed on a side using planar degree at most $2m$. The two sides trace a closed contour in a separate complex plane. Its residue integral has order $m^2$ groups of order $m^2$ sign changes. Both polynomials in the rational integrand benefit from the degree saving.

## 1. Sign changes on a complex contour

This step uses the separated scales of Lu, Ni and Wu's *A cubic lower bound for Hilbert numbers via nested limit cycles*, §2. We give the argument for the contour used here. The independent parameter $t$ will later be proportional to the energy of an oval. [Released source](../../logcubed-restart-20261201/r28-cubic-hilbert-title/paper.tex)

For $j=1,\ldots,n$, let $r_j=\tau^{n+1-j}$, where $0<\tau<1$. Set $d=12n$ and

$$
A(w)=\prod_{j=1}^n(w^2-10r_j w+4r_j^2),\qquad
B(w)=\prod_{j=1}^n(w^2-r_j w+r_j^2),\qquad P(w,t)=A(w)-tB(w).
$$

Let $C$ bound the region

$$
-1<\Im w<1,\qquad (\Im w)^2-1<\Re w<0 .
$$

Its positive traversal follows $w_0(x)=ix$ from $x=-1$ to $1$, then $w_1(x)=x^2-1+ix$ from $x=1$ to $-1$. Near zero its interior is the left half-plane. With $P_w$ denoting the derivative at fixed $t$, define

$$
J(t)=\Im\oint_C w^d\frac{P_w(w,t)}{P(w,t)}\,dw
    =2\pi\Re\sum_{\zeta\ {\rm inside}\ C:\,P(\zeta,t)=0}\zeta^d .
$$

We verify $2n$ sign brackets in each of the disjoint windows $t=4^{n-j}s,\ 6\le s\le9$. At scale $k$, put $w=r_k u$ and divide by $r_k^{2k}\prod_{\ell>k}r_\ell^2$. At $\tau=0$ the result is $4^{n-k}u^{2(k-1)}[a(u)-\lambda b(u)]$, where $a=u^2-10u+4$, $b=u^2-u+1$, and $\lambda=4^{k-j}s$. Indeed the factors with $\ell<k$ tend after division to $u^2$, and the factors with $\ell>k$ have limiting constants $4$ and $1$. All the normalized factors extend polynomially to $\tau=0$.

The two nonzero roots solve

$$
(\lambda-1)u^2+(10-\lambda)u+\lambda-4=0 .
$$

The discriminant is $84-3\lambda^2$, the sum of the roots is $(\lambda-10)/(\lambda-1)$, and their product is $(\lambda-4)/(\lambda-1)$.

| Scale | Range of $\lambda$ | Locations in the $u$-plane |
|---|---|---|
| $k\le j-2$ | $0<\lambda\le 9/16$ | Both roots real and positive |
| $k=j-1$ | $3/2\le\lambda\le9/4$ | Real with opposite signs |
| $k=j$ | $6\le\lambda\le9$ | Conjugate pair with negative real part |
| $k\ge j+1$ | $\lambda\ge24$ | Conjugate pair with positive real part |

For fixed $n$, simplicity gives root branches analytic in $s,\tau$ near each point of $[6,9]\times\{0\}$, by the implicit function theorem. A finite cover and labeling by sign of the imaginary part or order on the real axis give convergence in $C^1[6,9]$ for each $k,j$. Their moduli and absolute real parts stay bounded away from zero. For small $\tau$ the $n$ scale annuli are disjoint, and the $2n$ branches exhaust the roots because $1-t\ne0$. All have $|w|<1/4$. In that disk, membership in $C$'s interior is exactly $\Re w<0$. The active pair and, when $j>1$, the smaller negative real root are therefore the only contributors. In particular no pole lies on $C$ on these windows.

Write $\theta(s)\in(\pi/2,\pi)$ for the argument of the upper active root at $\tau=0$. In $C^1[6,9]$,

$$
\frac{J(4^{n-j}s)}{2\pi r_j^d}\longrightarrow
2\left(\frac{s-4}{s-1}\right)^{d/2}\cos(d\theta(s)),\qquad
\cos\theta(s)=\frac{s-10}{2\sqrt{(s-1)(s-4)}} .
$$

The smaller real root contributes $O(\tau^d)$ in this normalization, including its $s$-derivative. The derivative of $\cos\theta$ is $(15s-42)/(4[(s-1)(s-4)]^{3/2})>0$. The change in $\theta$ from $6$ to $9$ has magnitude at least $7/(4\sqrt{10})>\pi/6$, by the derivative bound for $\arccos$. Thus the open range of $d\theta/\pi$ contains at least $2n$ half-integers. Choose disjoint closed intervals strictly inside each window around the corresponding simple zeros of the limit, with opposite endpoint signs and derivative bounded away from zero. Fix one sufficiently small $\tau>0$ preserving both properties for every $j$. The change from $s$ to $t$ has positive constant derivative. There are $2n^2$ brackets.

## 2. Prescribing both sides with low planar degree

Put $v=y-x^m$ and $H=(1-x^2)v(1-v)$. The open box $-1<x<1,\ 0<v<1$ maps by this polynomial shear to a bounded domain in the physical plane. For $0<h<1/4$, its level $H=h$ is one regular oval $\Gamma_h$ around $(0,1/2)$. Its lower and upper arcs are

$$
x\in[-\sqrt{1-4h},\sqrt{1-4h}],\qquad
y_\pm=x^m+v_\pm,\qquad
v_\pm=\frac{1\pm\sqrt{1-4h/(1-x^2)}}2 .
$$

The coordinate change $(x,y)\mapsto(x,v)$ has determinant one. In the open box the only critical point is $(x,v)=(0,1/2)$, at level $1/4$. The bounded interiors are the superlevel sets in the box and are strictly nested. The counterclockwise orientation traverses the lower arc with increasing $x$.

Given $f(x,t)=\sum_{k=0}^{m^2}c_k(t)x^k$ with coefficients affine in $t$, define for $s=0,1$

$$
L_s f(x,y,t)=\sum_{k=0}^{m^2}c_k(t)x^{b_k}(y-s)^{a_k},\qquad
k=ma_k+b_k,\quad 0\le b_k<m .
$$

Every monomial has planar degree at most $2m$. On $v=s$ the value equals $f(x,t)$ identically. Two independent prescriptions $f_0,f_1$ give one polynomial

$$
E(f_0,f_1)=(1-v)L_0 f_0+vL_1 f_1 ,
$$

of planar degree at most $3m$ at fixed $t$, still affine in $t$.

For $s=0,1$ take the complex polynomials

$$
p_s(x,t)=P(w_s(x),t),\qquad
b_s(x,t)=w_s(x)^d P_w(w_s(x),t)\, w_s'(x) .
$$

In $x$ their degrees are at most $4n$ and $2(d+2n-1)+1=28n-1$, respectively. Hence both fit the bound $m^2$, including the derivative of the parabolic side. Write $\mathcal P=E(p_0,p_1)$ and $\mathcal B=E(b_0,b_1)$. For an independent real argument $t$, set

$$
K_\delta(x,y,t)=
\frac{\Im(\mathcal B(x,y,t)\overline{\mathcal P(x,y,t)})}
     {|\mathcal P(x,y,t)|^2+\delta^2},\qquad \delta>0 .
$$

On $v=s$ this is $\Im(b_s\overline{p_s})/(|p_s|^2+\delta^2)$. On the compact product of either side with the union of the brackets, $|p_s|$ has a positive minimum. The side prescriptions and their $t$-derivatives therefore tend uniformly to $\Im(b_s/p_s)$ and its derivative as $\delta\downarrow0$. The boundary integral of $K_\delta\,dx$ over the positively oriented physical box tends to $J(t)$ in $C^1$. The vertical sides contribute zero and the upper arc is traversed in reverse. Fix one $\delta>0$ preserving the endpoint signs and derivative bounds.

## 3. Transfer to regular ovals in one polynomial field

Take $\sigma>0$ and use the input $t=H/\sigma$. Choose $\sigma$ so small that $0<\sigma t<1/4$ throughout the selected windows. With $\delta$ already fixed, define

$$
M_\sigma(h)=\oint_{\Gamma_h}K_\delta(x,y,H/\sigma)\,dx .
$$

To track the derivative, first keep energy and input independent. Write $k(x,v,t)=K_\delta(x,x^m+v,t)$, $\Phi(h,t)=\oint_{\Gamma_h}k\,dx$, and $\Omega_h=\{(x,v)\in(-1,1)\times(0,1):(1-x^2)v(1-v)>h\}$. Green's formula gives

$$
\Phi(h,t)=-\iint_{\Omega_h}k_v(x,v,t)\,dx\,dv .
$$

At $h=0$ this gives the regularized boundary integral over the box. As $h\downarrow0$, the area omitted from the box tends to zero. For fixed $\delta$, $k_v$ and $k_{vt}$ are bounded on the closed box times the union of brackets. Thus $\Phi(h,t)\to\Phi(0,t)$ and $\Phi_t(h,t)\to\Phi_t(0,t)$ uniformly there.

For $0<h<1/4$ the levels are regular, so these area integrals are differentiable in $h$. The area derivative estimate, with $L=\sqrt{1-4h}$, is

$$
|\Phi_h(h,t)|
\le 2\|k_v\|_\infty \int_{-L}^{L}
\frac{dx}{\sqrt{1-x^2}\sqrt{L^2-x^2}}
\le \frac{\pi\|k_v\|_\infty}{\sqrt h}.
$$

Indeed $\partial_h v_\pm=\mp[(1-x^2)(L^2-x^2)]^{-1/2}$. The two arcs meet at each endpoint. Equivalently, changing variables from $v$ to energy on the two half-boxes gives the displayed density on an energy slice. For $t\ge6$, $\sigma\Phi_h(\sigma t,t)=O(\sqrt{\sigma})$ uniformly. Along the physical oval $H=\sigma t$ the input is exactly $t$, whence

$$
M_\sigma(\sigma t)=\Phi(\sigma t,t)\longrightarrow\Phi(0,t)
\quad\hbox{in }C^1\hbox{ on the brackets}.
$$

The chain rule includes both $\Phi_t$ and $\sigma\Phi_h$. One sufficiently small $\sigma$ preserves all $2n^2$ simple zeros. Passage from $t$ to $h=\sigma t$ preserves their simplicity.

Evaluate $\mathcal P,\mathcal B$ at $t=H/\sigma$ and write $S=|\mathcal P|^2+\delta^2,\ R=\Im(\mathcal B\overline{\mathcal P})$ for the resulting real polynomials. Define a real polynomial one-form and its associated field by

$$
\alpha_\varepsilon=S\,dH-\varepsilon R\,dx+
                         \varepsilon^2 x^D\,dx
                  =E_\varepsilon\,dx+G_\varepsilon\,dy,\qquad
X_\varepsilon=(G_\varepsilon,-E_\varepsilon).
$$

At $\varepsilon=0$ this field traverses the ovals counterclockwise and $S\ge\delta^2$ everywhere. Along an orbit, division of the form by $S$ gives
$dH=\varepsilon K_\delta\,dx-\varepsilon^2 x^D dx/S$, with the input evaluated at the current point. Take the first return to the section $x=0,\ 0<v<1/2$, in coordinate $h$. At a compact neighborhood of each selected regular oval its displacement is

$$
\Pi_\varepsilon(h)-h
   =\varepsilon M_\sigma(h)+O_{C^1}(\varepsilon^2).
$$

Indeed the periodic orbit at $\varepsilon=0$ is transverse to this section and meets it once. Integration along the return trajectory gives the energy change. Smooth dependence of the trajectory and return time, also in the initial energy, gives the expansion after division by $S$. All parameters, including the potentially small $\sigma$, are fixed at this step. A simple zero yields a fixed point whose positive multiplier differs from one, by the implicit function theorem applied to the displacement divided by $\varepsilon$. Choose pairwise disjoint compact annular neighborhoods of the selected ovals. One small positive $\varepsilon$ works in all of them. Each continued orbit winds once in its annular neighborhood about $(0,1/2)$, by continuity from its oval. Hence all are distinct and their interiors are strictly ordered. Translating $(0,1/2)$ to the origin preserves their multipliers and the degree.

## 4. Total degree and count

| Polynomial or coefficient | Upper bound on total degree in $x,y$ |
|---|---:|
| $H$ | $2m+2$ |
| Either lifted polynomial at fixed input | $3m$ |
| Either after substituting $H/\sigma$ | $5m+2$ |
| $S$ and $R$ | $10m+4$ |
| Each coefficient of $S\,dH$ | $12m+5$ |

The substitution costs one copy of $\deg H$ since the dependence on the input is affine. The definition of $m$ gives $12m+5<D$. The coefficient of $x^D$ in the second component is exactly $-\varepsilon^2$, and the second-order term leaves the first variation intact. This gives exact degree for every sufficiently small nonzero $\varepsilon$. The choices are made for each fixed $D$, in the order $\tau,\delta,\sigma,\varepsilon$. Each is common to the entire nest and may be chosen positive dyadic, giving rational coefficients throughout.

There are $n$ windows with $2n$ disjoint brackets apiece. As $m\sim D/12$ and $n\sim m^2/28$, the count has leading coefficient $2/(28^2\,12^4)$ at order $D^4$. Unrestricted counting includes this configuration as it stands.

## Evidence and comparisons

The verification record gives a fixed-parameter certificate for three simple zeros on regular ovals, the reproducible command and the primary-source comparisons. [Verification record](verification.md)
