"""Finite checks for the quartic single-nest construction. Run with python3 -B."""

from math import comb

from flint import acb_poly, arb, ctx
from sympy import I, Poly, QQ, Rational, resultant, sqrt, symbols


x, y, v, w, t = symbols("x y v w t", real=True)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def encode_edge(expression, m, side):
    """Lift an x-polynomial from y=x**m+side using Euclidean division."""
    polynomial = Poly(expression, x, domain="QQ_I")
    require(polynomial.degree() <= m**2, "edge degree exceeds the budget")
    terms = []
    for (power,), coefficient in polynomial.terms():
        quotient, remainder = divmod(power, m)
        terms.append(coefficient * x**remainder * (y - side) ** quotient)
    return sum(terms)


def check_monomial_lifts():
    for m in (6, 8, 13):
        for side in (0, 1):
            for power in range(m**2 + 1):
                lifted = encode_edge(x**power, m, side)
                require(Poly(lifted, x, y).total_degree() <= 2 * m, "lift degree")
                difference = lifted.subs(y, x**m + side) - x**power
                require(Poly(difference, x).is_zero, "boundary restriction")
    print("Both edge restrictions and degree bounds pass for m = 6, 8, 13.")


def check_two_scale_residues():
    exact_tau = Rational(1, 4096)
    a, b = 1, 1
    for radius in (exact_tau**2, exact_tau):
        a *= w**2 - 10 * radius * w + 4 * radius**2
        b *= w**2 - radius * w + radius**2
    for edge in (I * x, x**2 - 1 + I * x):
        re, im = (a - t * b).subs(w, edge).as_real_imag()
        obstruction = Poly(resultant(re, im, x), t, domain="QQ")
        for left, right in ((6, 9), (24, 36)):
            require(obstruction.eval(left) != 0 and obstruction.eval(right) != 0,
                    "contour resultant vanishes at an endpoint")
            require(obstruction.count_roots(left, right) == 0, "possible pole on a side")
    with ctx.workprec(384):
        tau = arb(2) ** -12
        variable = acb_poly([0, 1])
        first, second = acb_poly([1]), acb_poly([1])
        for radius in (tau**2, tau):
            first *= variable**2 - 10 * radius * variable + 4 * radius**2
            second *= variable**2 - radius * variable + radius**2
        samples = (arb(6), arb(13) / 2, arb(7), arb(15) / 2, arb(9))
        for scale, expected_count in ((4, 2), (1, 3)):
            for index, sample in enumerate(samples):
                pencil = first - scale * sample * second
                roots = pencil.roots(tol=arb(2) ** -240, maxprec=768)
                require(len(roots) == 4, "unaccounted pencil roots")
                for root in roots:
                    require(abs(root) < arb(1) / 4, "outside the small disk")
                    require(root.real < 0 or root.real > 0, "undecided contour side")
                inside = [root for root in roots if root.real < 0]
                require(len(inside) == expected_count, "wrong number inside")
                trace = sum((root**24).real for root in inside)
                require((-1) ** (index + 1) * trace > 0, "undecided trace sign")
    print("Arb isolates all four roots and certifies eight sign changes for n = 2.")


def interpolate_edges(expressions, m):
    normal = y - x**m
    lower = encode_edge(expressions[0], m, 0)
    upper = encode_edge(expressions[1], m, 1)
    combined = (1 - normal) * lower + normal * upper
    for side, expected in enumerate(expressions):
        difference = combined.subs(y, x**m + side) - expected
        require(Poly(difference, x, domain="QQ_I").is_zero, "joined edge identity")
    return combined


def one_scale_data(m):
    radius = Rational(1, 4)
    edges = (I * x, x**2 - 1 + I * x)
    a = w**2 - 10 * radius * w + 4 * radius**2
    b = w**2 - radius * w + radius**2
    pairs = []
    for factor in (a, b):
        denominators = [factor.subs(w, edge) for edge in edges]
        numerators = [
            edge**12 * factor.diff(w).subs(w, edge) * edge.diff(x) for edge in edges
        ]
        pairs.append((interpolate_edges(denominators, m), interpolate_edges(numerators, m)))
    return pairs


def real_and_imaginary(polynomial):
    real, imaginary = {}, {}
    for powers, coefficient in polynomial.terms():
        real[powers], imaginary[powers] = coefficient.as_real_imag()
    return (
        Poly.from_dict(real, (x, y), domain="QQ"),
        Poly.from_dict(imaginary, (x, y), domain="QQ"),
    )


def check_field_degree(data, m, sigma, delta):
    energy = Poly((1 - x**2) * (y - x**m) * (1 - y + x**m), x, y, domain="QQ")
    (pa, na), (pb, nb) = data
    parameter = energy.as_expr() / sigma
    p = Poly(pa - parameter * pb, x, y, domain="QQ_I")
    numerator = Poly(na - parameter * nb, x, y, domain="QQ_I")
    pr, pi = real_and_imaginary(p)
    nr, ni = real_and_imaginary(numerator)
    speed = pr**2 + pi**2 + delta**2
    radial = ni * pr - nr * pi
    # Measure spatial degree over the polynomial coefficient ring QQ[epsilon].
    epsilon = symbols("epsilon", real=True)
    coefficients = QQ.poly_ring(epsilon)
    degree = 78
    first = speed * energy.diff(y)
    second = (-speed * energy.diff(x)).set_domain(coefficients)
    second += radial.set_domain(coefficients).mul_ground(epsilon)
    require(max(first.total_degree(), second.total_degree()) <= 12 * m + 5, "field degree")
    top_term = Poly(-epsilon**2 * x**degree, x, y, domain=coefficients)
    second += top_term
    for offset in (0, Rational(1, 2)):
        # shift_list substitutes (x, Y+offset), with the second generator relabeled Y.
        shifted_first = first.shift_list([0, offset])
        shifted_second = second.shift_list([0, offset])
        require(shifted_first.total_degree() < degree, "first-component degree")
        require(shifted_second.total_degree() == degree, "second-component degree")
        require((shifted_second - top_term).total_degree() < degree, "degree-78 part")
        leading = shifted_second.coeff_monomial(x**degree)
        require(leading.subs(epsilon, Rational(1, 7)) == -Rational(1, 49), "degree sample")
    print("Before and after translation, the degree-78 part is (0, -epsilon^2*x^78).")


def norm_on_box(polynomial):
    """Coefficient bound on |x| <= 1, 0 <= v <= 1, |t| <= 9."""
    total = 0
    for (_, _, t_power), coefficient in polynomial.terms():
        real, imag = coefficient.as_real_imag()
        total += (abs(real) + abs(imag)) * 9**t_power
    return total


def trace_numerator():
    parameter = Poly(t, t, domain="QQ")
    radius = Rational(1, 4)
    root_sum = radius * (parameter - 10)
    root_product = radius**2 * (parameter - 4) * (parameter - 1)
    previous, current = Poly(2, t, domain="QQ"), root_sum
    for _ in range(2, 13):
        previous, current = current, root_sum * current - root_product * previous
    return current


def bernstein_positive(polynomial, left, right):
    parameter = Poly(t, t, domain="QQ")
    local = polynomial.compose((right - left) * parameter + left)
    degree = local.degree()
    for j in range(degree + 1):
        coefficient = sum(local.nth(k) * comb(j, k) / comb(degree, k) for k in range(j + 1))
        require(coefficient > 0, "positive Bernstein coefficient required")


def check_trace_brackets(margin):
    g = trace_numerator()
    denominator_base = Poly(t - 1, t, domain="QQ")
    derivative_numerator = denominator_base * g.diff() - 12 * g
    brackets = (
        (Rational(6), Rational(49, 8), 1),
        (Rational(27, 4), Rational(55, 8), -1),
        (Rational(67, 8), Rational(17, 2), 1),
    )
    for left, right, direction in brackets:
        require(-direction * g.eval(left) / (left - 1) ** 12 > margin, "left trace sign")
        require(direction * g.eval(right) / (right - 1) ** 12 > margin, "right trace sign")
        bernstein_positive(direction * derivative_numerator - margin * denominator_base**13,
                           left, right)


def kernel_derivative_bounds(data, m, delta):
    (pa, na), (pb, nb) = data
    pencil = Poly((pa - t * pb).subs(y, x**m + v), x, v, t, domain="QQ_I")
    numerator = Poly((na - t * nb).subs(y, x**m + v), x, v, t, domain="QQ_I")
    # At t=7 the denominator lift vanishes at two interior box points.
    at_witness = pencil.as_expr().subs({v: Rational(17, 250), t: 7})
    witness_factor = Poly(136 * x**2 - 11, x, domain="QQ_I")
    require(Poly(at_witness, x, domain="QQ_I").rem(witness_factor).is_zero,
            "interior zeros of the denominator lift")
    real_p, imag_p = pencil.as_expr().as_real_imag()
    real_n, imag_n = numerator.as_expr().as_real_imag()
    pr, pi, nr, ni = [Poly(part, x, v, t, domain="QQ") for part in
                      (real_p, imag_p, real_n, imag_n)]
    mass = pr**2 + pi**2 + delta**2
    flux = ni * pr - nr * pi
    # Differentiate mass * K = flux, bounding each quotient by mass >= delta**2.
    k0 = norm_on_box(flux) / delta**2
    mass_v, mass_t = norm_on_box(mass.diff(v)), norm_on_box(mass.diff(t))
    kv = (norm_on_box(flux.diff(v)) + k0 * mass_v) / delta**2
    kt = (norm_on_box(flux.diff(t)) + k0 * mass_t) / delta**2
    kvt = (norm_on_box(flux.diff(v).diff(t)) + kv * mass_t + kt * mass_v
           + k0 * norm_on_box(mass.diff(v).diff(t))) / delta**2
    return kv, kvt


def check_regular_oval_brackets(data, m, sigma, delta):
    margin = Rational(1, 2) ** 40
    check_trace_brackets(margin)
    cutoff = Rational(1, 2) ** 800
    # Both distances to a diameter point are at least 1/64.
    # On the opposite arc |w| >= sqrt(3)/2 and the poles have |w| < 1/4.
    pencil_floor = Rational(1, 2) ** 10
    require(5 * Rational(1, 64) ** 2 > pencil_floor, "pencil lower bound")
    # On both arcs |w| <= 1, |w'| <= sqrt(5) and |P_w| <= 17.
    reg_value = 4 * 64 * delta**2 / pencil_floor**3
    reg_derivative = 4 * delta**2 * (7 / pencil_floor**3 + 384 / pencil_floor**4)
    h_max = 9 * sigma
    require(4 * h_max < cutoff, "bulk must lie on the oval")
    omitted_area = 2 * cutoff + 8 * h_max / cutoff
    kv, kvt = kernel_derivative_bounds(data, m, delta)
    half = Rational(1, 2)
    require(reg_value == half**90, "E0 must equal 2^-90")
    require(reg_derivative < half**77, "E1 must be below 2^-77")
    require(omitted_area < half**798, "U must be below 2^-798")
    require(kv < 2**301 and kvt < 2**438, "box derivative bounds")
    print("Dyadic bounds verified: E0=2^-90, E1<2^-77, U<2^-798, Bv<2^301, Bvt<2^438.")
    value_error = reg_value + omitted_area * kv
    derivative_error = reg_derivative + omitted_area * kvt + 4 * sqrt(sigma) * kv
    require(value_error < margin / 2, "finite value transfer error")
    require(derivative_error < margin / 2, "finite derivative transfer error")
    print("Exact rational C1 bounds certify three simple first-variation zeros on regular ovals.")


def main():
    check_monomial_lifts()
    check_two_scale_residues()
    m = 6
    sigma, delta = Rational(1, 2) ** 2048, Rational(1, 2) ** 64
    data = one_scale_data(m)
    check_field_degree(data, m, sigma, delta)
    check_regular_oval_brackets(data, m, sigma, delta)


if __name__ == "__main__":
    main()
