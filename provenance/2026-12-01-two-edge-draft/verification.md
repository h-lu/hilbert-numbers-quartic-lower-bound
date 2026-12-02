# Verification of the quartic construction

The [research proof](README.md) gives the all-degree result. Its two independent estimates are the number of real sign changes of a fixed contour integral and the planar degree required to reproduce that integral on regular ovals. At $D=10{,}000$, for example, $m=832,\ n=24{,}722$, giving $1{,}222{,}354{,}568$ cycles in one nest. The released formula gives $250{,}000{,}000$ at that degree. Both numbers are evaluations of proven lower bounds.

## Finite checks

From the repository root, run the following command with Python, SymPy and python-flint installed. The script uses explicit exceptions, which also operate in optimized Python. [Check script](check.py)

~~~sh
python3 -B -O research/supercubic-hilbert/r01/check.py
~~~

1. For $m=6,8,13$, exact polynomial arithmetic checks every monomial through $x^{m^2}$ on both sides, including powers exactly divisible by $m$. It verifies both the boundary identity and the planar degree bound.
2. For $n=2,d=24,\tau=2^{-12}$, the resultant in $x$ of the real and imaginary parts of $P(w_s(x),t)$ has zero real roots on either closed window, for each side. Thus the contour integral is continuous across both windows. Arb isolates all four pencil roots at $t=c\,s$, where $c=1,4$ and $s=6,13/2,7,15/2,9$. Every isolating ball lies in $|w|<1/4$ and strictly on one side of the imaginary axis. The two windows enclose respectively three and two roots. Both sequences of enclosed real power sums have signs $-,+,-,+,-$. These checks concern the spectral contour.
3. For $D=78,m=6,n=1,d=12$, the script constructs the actual bivariate numerator and denominator by both edge prescriptions, substitutes $H/\sigma$, and expands the polynomial field. It tests the leading coefficient at $\varepsilon=1/7$. The proof's degree calculation holds for every $\varepsilon\ne0$.
4. In the same $D=78$ family set $\tau=1/4,\ \delta=2^{-64},\ \sigma=2^{-2048}$. Rational interval estimates certify three simple zeros of the first variation on *regular ovals*. The three brackets in the input $t=h/\sigma$ are

   $$
   [6,49/8],\qquad [27/4,55/8],\qquad [67/8,17/2].
   $$

   A single sufficiently small positive $\varepsilon$ gives all three hyperbolic cycles by the return-map argument. The script certifies the first variation and separately evaluates the field degree. The interval of admissible return-map perturbations follows analytically.

### Bounds used in the regular-oval check

At $n=1$ both conjugate roots of the pencil are enclosed on $[6,9]$. Their sum and product are $\tau(t-10)/(t-1)$ and $\tau^2(t-4)/(t-1)$. The power-sum recurrence gives their twelfth-power sum as $T(t)=g(t)/(t-1)^{12}$ with an exact rational polynomial $g$. The script checks opposite endpoint signs with $|T|>2^{-40}$ and a fixed derivative sign with $|T'|>2^{-40}$ on each bracket. For the derivative, it writes the signed derivative numerator minus $2^{-40}(t-1)^{13}$ in the Bernstein basis on the bracket and verifies that every coefficient is positive. The ideal contour integral is $2\pi T$.

Both poles have modulus below $1/4$ and real part at most $-1/64$. On the straight side their distances are at least $1/64$. On the parabolic side $|w|^2=1-x^2+x^4\ge3/4$. Consequently the modulus of the pencil on both sides exceeds $\lambda=2^{-10}$. On the same sides $|b_s|\le64,\ |\partial_t b_s|\le7,\ |\partial_t p_s|\le2$, by the explicit quadratics and $|w_s'|\le\sqrt5$. Subtracting the regularized side integrand from $\Im(b_s/p_s)$, and differentiating that difference at fixed $x$, bounds the integrated errors in value and derivative by

$$
4\delta^2\,64/\lambda^3,\qquad
4\delta^2(7/\lambda^3+384/\lambda^4).
$$

For the passage into the box put $a=2^{-800}$. In $|x|\le1-a$, $v_-=1-v_+\le2h/a$. The two end strips have total width $2a$, so the missing area is at most $2a+8h/a$. The code bounds $|k_v|$ and $|k_{vt}|$ by coefficient sums over $|x|\le1,\ 0\le v\le1,\ 6\le t\le9$, using $|\mathcal P|^2+\delta^2\ge\delta^2$. Green's formula bounds the value error by the missing area times the first bound. The $t$-derivative error is at most the missing area times the second bound plus $4\sqrt{\sigma}\|k_v\|_\infty$ from the motion of the oval. The script verifies that the combined errors are each below $2^{-41}$. All these inequalities use rational arithmetic.

## Sources and scope

| Primary source | What was checked |
|---|---|
| Lu, Ni and Wu, *A cubic lower bound for Hilbert numbers via nested limit cycles*, theorem and §§2–3. [Released source](../../logcubed-restart-20261201/r28-cubic-hilbert-title/paper.tex) | Exact-degree cubic seed, pencil coefficients, scale classification, phase interval and the radial repetition used there. Here the polynomial interpolation on the two physical sides supplies the gain. |
| Itenberg and Shustin, *Singular points and limit cycles of planar polynomial vector fields*, Duke Math. J. 102 (2000), Theorem 2.1 and its Newton-triangle subdivision. [Publisher](https://doi.org/10.1215/S0012-7094-00-10211-6) | The construction gives order $D^2\log D$ for the unrestricted count by gluing. A subdivision of independent regions supplies no factor in the present count. |
| Eshkobilov, Kadyrov and Mamayusupov, *Limit-Cycle Replication via Chebyshev Pullbacks and a Quadratic Ceiling for Separable Schemes*, preprint, Theorem 1, Remark 1 and Lemma 5. [Primary text](https://arxiv.org/pdf/2604.12883) | $r^2$ copies at degree $r(q+1)-1$ for a degree-$q$ seed. The ratio of the replicated cubic count to the cube of the new degree scales as $1/r$. For a quartic seed the analogous ratio scales as $1/r^2$. |
| Qin and Sun, *Hierarchical Melnikov Realization*, preprint, Theorem 1.1, Corollary 1.2 and Lemma 6.1. [Primary text](https://arxiv.org/html/2610.12218v1) | Their center grid gives order $D^2(\log D)^2$ across several annuli. Lemma 6.1 states the common-parameter passage from finitely many simple first-variation zeros to hyperbolic cycles. Here §3 derives that passage on the chosen regular ovals. |
| Liu, Qin and Sun, *A power lower bound for the Hilbert numbers of planar polynomial vector fields*, preprint, Theorems 1.1, 2.7 and 2.8. [Primary text](https://arxiv.org/html/2611.37789v1) | Their construction obtains the exponent $2\log(367)/\log(101+\sqrt{10593})$ using transitions near a saddle polycycle. The boundary in the quartic proof is used solely to evaluate a limit of integrals. The actual first returns are on regular ovals after $\sigma$ is fixed. |

The proof and checks establish an existence lower bound. The primary-source comparison covers the named mechanisms. Optimality and exhaustive priority are open questions outside this verification.
