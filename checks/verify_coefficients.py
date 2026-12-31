# SPDX-License-Identifier: MIT
"""Reconstruct the polynomial certificates in the appendix, using only integers.

A coefficient (a, b) stands for a + b*phi. Keys (i, j) stand for X**i Y**j.
No input is read from Lean. The Lean proofs do not import this calculation.
"""

from math import prod


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


class Polynomial:
    def __init__(self, terms):
        self.terms = {k: c for k, c in terms.items() if c != (0, 0)}

    def __add__(self, other):
        out = self.terms.copy()
        for key, (c, d) in as_poly(other).terms.items():
            a, b = out.get(key, (0, 0))
            out[key] = (a + c, b + d)
        return Polynomial(out)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({k: (-a, -b) for k, (a, b) in self.terms.items()})

    def __sub__(self, other):
        return self + (-as_poly(other))

    def __rsub__(self, other):
        return as_poly(other) + (-self)

    def __mul__(self, other):
        out = {}
        for (i, j), (a, b) in self.terms.items():
            for (k, l), (c, d) in as_poly(other).terms.items():
                key = (i + k, j + l)
                u, v = out.get(key, (0, 0))
                out[key] = u + a*c + b*d, v + a*d + b*c + b*d
        return Polynomial(out)

    __rmul__ = __mul__

    def __pow__(self, power):
        check(power >= 0, "negative power")
        value = as_poly(1)
        for _ in range(power):
            value *= self
        return value

    def derivative(self):
        return Polynomial({(i-1, j): (i*a, i*b)
                           for (i, j), (a, b) in self.terms.items() if i})

    def cancel_x(self, n):
        check(all(i >= n for i, _ in self.terms), "nonzero remainder at zero")
        return Polynomial({(i-n, j): c for (i, j), c in self.terms.items()})

    def substitute(self, x, y=0):
        return sum((x**i * y**j * Polynomial({(0, 0): c})
                    for (i, j), c in self.terms.items()), as_poly(0))

    def degree(self):
        return max(i + j for i, j in self.terms)


def as_poly(value):
    if isinstance(value, Polynomial):
        return value
    return Polynomial({(0, 0): (value, 0)})


X = Polynomial({(1, 0): (1, 0)})
Y = Polynomial({(0, 1): (1, 0)})
phi = Polynomial({(0, 0): (0, 1)})
m = phi - 1

# Multiplicities of the factors X + phi**i in the common denominators.
df = (3, 3, 3)
dplus = (0, 0, 0, 2, 2)
dA = (3, 3, 3, 2, 2)
d0 = (2, 2, 2, 1, 1)


def D(powers, index=0, remove=0):
    return prod((X + phi**i)**(power - (remove if i == index else 0))
                for i, power in enumerate(powers, 1))


# Each function returns a numerator after multiplying by D(powers).
def P(powers, i):
    return X * D(powers, i, 1)


def W(powers, i):
    return X * phi**i * D(powers, i, 2)


def dW(powers, i):
    return X * phi**i * (phi**i - X) * D(powers, i, 3)


def H(g, powers):
    return 2*phi**3*g(powers, 3) - phi*sum(g(powers, i) for i in (1, 2, 3))


def L(g, powers, i):
    return g(powers, i) - g(powers, i + 2)


def J(powers):
    return -m*H(W, powers) + sum(L(P, powers, i) for i in (1, 2, 3))


def B(powers):
    return (m**2*H(W, powers) + L(P, powers, 1)
            - L(P, powers, 2) - L(P, powers, 3))


def positive(pair):
    """The interval [3/2, 2] already decides all signs used here."""
    a, b = pair
    return min(2*a + 3*b, 2*a + 4*b) > 0


def univariate():
    f = (H(W, df) + H(dW, df)).cancel_x(2)
    a = (J(dA) + m*H(dW, dA)
         - sum(L(W, dA, i) for i in (1, 2, 3))).cancel_x(2)
    b = B(d0).cancel_x(2)
    check(a.degree() == 9, "degree n_A")
    check(f.terms[0, 0] == (4524, 7320) and f.terms[5, 0] == (60, 96),
          "endpoint coefficients n_f")
    denom = D(df)
    da = f*D(dplus)
    uf = f*denom.derivative() - f.derivative()*denom
    ua = a*da.derivative() - a.derivative()*da
    va = 2*ua*da.derivative() - ua.derivative()*da
    rows = [
        ("n_f", f, 5), ("n_B", b, 4),
        ("D_a + n_A", da + a, 9), ("D_a - n_A", da - a, 9),
        ("256 D_f - n_f", 256*denom - f, 9),
        ("256 D_f - X^4 n_f", 256*denom - X**4*f, 9),
        ("U_f", uf, 13), ("U_a", ua, 16), ("V_a", va, 24),
    ]
    for name, polynomial, degree in rows:
        check(set(polynomial.terms) == {(i, 0) for i in range(degree + 1)}, name)
        check(all(map(positive, polynomial.terms.values())), name)
        print(f"PASS {name:18} degree {degree:2}  positive {degree+1:2}")


def divide(numerator):
    quotient = as_poly(0)
    remainder = numerator
    while remainder.terms:
        j = max(k for i, k in remainder.terms)
        check(j > 0, "nonzero remainder after division by Y - phi^2 X")
        top = Polynomial({(i, k-1): c for (i, k), c in remainder.terms.items()
                          if k == j})
        quotient += top
        remainder -= top*(Y - phi**2*X)
    return quotient


def bivariate():
    R = H(W, d0) + H(P, d0)
    T = J(d0).cancel_x(1)
    U = B(d0).cancel_x(1)
    check((R.degree(), T.degree(), U.degree()) == (8, 5, 5), "R, T and U")
    Z = 2*Y - X
    den = D(d0)
    numerator = ((R + Z*(T + U))*den.substitute(Y)
                 - (R.substitute(Y) + Z*T.substitute(Y))*den)
    q = divide(numerator)
    check(len(q.terms) == 74 and {i+j for i, j in q.terms} == set(range(1, 14)),
          "wrong quotient support")
    print("PASS exact division, 74 terms in Q, homogeneous degrees 1 to 13")
    for b in (0, 2):
        cone = q.substitute(16*X + b*Y, 23*X + Y)
        counts = [0, 0]
        for (i, j), (a, c) in cone.terms.items():
            negative = b == 2 and j > 0
            check(positive((-a, -c) if negative else (a, c)), (b, i, j))
            counts[int(negative)] += 1
        check(counts == ([89, 0] if b == 0 else [13, 91]), "cone counts")
        check(cone.terms[13, 0] == (-211054565309546496, 148450889567305728),
              "coefficient of u^13")
        if b == 0:
            check(cone.terms[0, 8] == (10336, 16724), "coefficient of v^8")
        print(f"PASS cone b={b}, positive {counts[0]}, negative {counts[1]}")


if __name__ == "__main__":
    univariate()
    bivariate()
