"""Independent contour, residue and moving-oval diagnostics for the quartic construction."""

from flint import acb, acb_poly, arb, ctx


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def contour_moment(density):
    """Integrate the meromorphic density on the two oriented paths, divided by 2 pi i."""
    imaginary = acb(0, 1)

    def straight(x, _analytic):
        return imaginary * density(imaginary * x)

    def parabolic(x, _analytic):
        return (2 * x + imaginary) * density(x * x - 1 + imaginary * x)

    line = acb.integral(straight, -1, 1)
    parabola = acb.integral(parabolic, 1, -1)
    return (line + parabola) / (2 * arb.pi() * imaginary)


def three_scale_pencil(tau):
    w = acb_poly([0, 1])
    a, b = acb_poly([1]), acb_poly([1])
    for radius in (tau**3, tau**2, tau):
        a *= w**2 - 10 * radius * w + 4 * radius**2
        b *= w**2 - radius * w + radius**2
    return a, b


def check_winding():
    with ctx.workprec(128):
        a, b = three_scale_pencil(arb(1) / 256)
        for t, count in ((112, 2), (28, 3), (7, 3)):
            p = a - t * b
            dp = p.derivative()
            winding = contour_moment(lambda w: dp(w) / p(w))
            require(abs(winding - count) < arb(2) ** -60, f"winding at t={t}: {winding}")
    print("Three-scale oriented quadrature gives winding 2, 3, 3 at t=112, 28, 7.")


def check_weighted_residues():
    with ctx.workprec(448):
        tau = arb(1) / 256
        d, t = 36, 7
        a, b = three_scale_pencil(tau)
        p = a - t * b
        dp, db = p.derivative(), b.derivative()
        roots = p.roots(tol=arb(2) ** -360, maxprec=896)
        require(len(roots) == 6, "six isolated roots required")
        inside = []
        for z in roots:
            # All six balls are strictly to the right of the parabola, within its endpoints.
            require(abs(z.imag) < 1 and z.real > z.imag**2 - 1, f"parabola test: {z}")
            require(z.real < 0 or z.real > 0, f"diameter test: {z}")
            if z.real < 0:
                inside.append(z)
        require(len(inside) == 3, "wrong number of enclosed roots")

        power_sum = sum(z**d for z in inside)
        # Implicit differentiation of P(z,t)=0 gives z'(t)=B(z)/P_w(z,t).
        power_slope = sum(d * z ** (d - 1) * b(z) / dp(z) for z in inside)

        def moment_derivative(w):
            denominator = p(w)
            quotient_derivative = (dp(w) * b(w) - db(w) * denominator) / denominator**2
            return w**d * quotient_derivative

        moment = contour_moment(lambda w: w**d * dp(w) / p(w))
        slope = contour_moment(moment_derivative)
        scale = tau**d
        comparisons = (("value", moment, power_sum), ("slope", slope, power_slope))
        for label, direct, reference in comparisons:
            error = abs((direct - reference) / scale)
            require(direct.overlaps(reference), f"disjoint contour and root enclosures for {label}")
            require(error < arb(2) ** -60, f"normalized {label} discrepancy: {error}")
            normalized = reference.real / scale
            require(abs(normalized) > arb(2) ** -40, f"inconclusive {label} sign")
            print(f"Normalized moment {label} from the roots: {normalized.str(12)}")
    print("Both absolute discrepancies divided by (1/256)^36 are below 2^-60.")


def check_moving_oval():
    # Use k(x,v,t)=(1+t)v. Its positively oriented oval integral is -(1+t) times area.
    with ctx.workprec(160):
        t = 7
        for exponent in (5, 16):
            sigma = arb(2) ** -exponent
            q = 1 - 4 * sigma * t

            def differentiated_arc(angle, analytic):
                sine, cosine = angle.sin(), angle.cos()
                g = 1 - q * sine**2
                root = g.sqrt(analytic=analytic)
                # Differentiate the arc integral after x=sqrt(q)*sin(angle).
                arc_factor_derivative = (1 - q * sine**2 / 2) / (g * root)
                return cosine**2 * (-q / root + 4 * sigma * (1 + t) * arc_factor_derivative)

            direct = 2 * acb.integral(differentiated_arc, 0, arb.pi() / 2)
            elliptic_k = acb(q).elliptic_k()
            area = 2 * (acb(q).elliptic_e() - (1 - q) * elliptic_k)
            fixed_energy = -area
            moving_energy = 4 * sigma * (1 + t) * elliptic_k
            green = fixed_energy + moving_energy
            require(direct.overlaps(green), "disjoint arc and Green derivative enclosures")
            require(abs(direct - green) < arb(2) ** -60, "Green derivative")
            require(abs(direct - fixed_energy) > arb(2) ** -12, "missing chain term went undetected")
            if exponent == 5:
                require(direct.real > 0 and fixed_energy.real < 0, "one-term slope should have wrong sign")
            print(f"Moving-arc slope at sigma=2^-{exponent}: {direct.real.str(12)}")
    print("Omitting the energy-motion term reverses the derivative sign at sigma=2^-5.")


if __name__ == "__main__":
    check_winding()
    check_weighted_residues()
    check_moving_oval()
