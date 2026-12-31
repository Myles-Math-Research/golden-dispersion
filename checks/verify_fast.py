# SPDX-License-Identifier: MIT
"""Finite checks of the unit-slope kernel. Python 3.10+, standard library.

Use the original shifts, independently of the expanded polynomials in Lean.
The slope and convexity checks sample finite sets only. Invoke without -O.
"""

from dataclasses import dataclass
from fractions import Fraction as R


@dataclass(frozen=True)
class Q:
    """a + b phi, phi^2 = phi+1."""
    a: R
    b: R = R(0)

    def __add__(self, x):
        if not isinstance(x, Q):
            x = Q(x)
        return Q(self.a+x.a, self.b+x.b)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        if not isinstance(x, Q):
            return Q(self.a*x, self.b*x)
        return Q(self.a*x.a + self.b*x.b,
                 self.a*x.b + self.b*x.a + self.b*x.b)

    __rmul__ = __mul__

    def __truediv__(self, x):
        if not isinstance(x, Q):
            return self * R(1, x)
        d = x.a*(x.a+x.b) - x.b*x.b
        return self * Q(x.a+x.b, -x.b) * R(1, d)

    def sign(self):
        a, b = 2*self.a+self.b, self.b
        if a*b >= 0:
            return (a+b > 0) - (a+b < 0)
        return (1 if a > 0 else -1) * (1 if a*a > 5*b*b else -1)


phi = Q(0, 1)
m, rho = phi-1, 2*phi-3
D = phi+2


def weights(z):
    """At t=log z. List indices 0,...,4 mean shifts by 1,...,5 log phi."""
    P = [z/(z+c) for c in (phi, phi+1, 2*phi+1, 3*phi+2, 5*phi+3)]
    W = [p*(1-p) for p in P]
    dW = [w*(1-2*p) for w, p in zip(W, P)]

    def H(v):
        return (2*(2*phi+1)*v[2] - phi*sum(v[:3]))/D

    def L(v):
        return [(v[i]-v[i+2])/D for i in range(3)]

    h0, h, dh = map(H, (P, W, dW))
    a, b, c = L(P)
    j = -m*h+a+b+c
    B = m*m*h+a-b-c
    A = j+m*dh-sum(L(W))
    return h0+h, j, h+dh, A, B


def center():
    # C(rho)-2C(m)-E(rho) is linear in three h0 and six L0 values.
    # Its other coefficient 1-rho-2*(1-m) vanishes separately.
    assert (1-rho-2*(1-m)).sign() == 0
    for i in range(9):
        H, L = (lambda j: int(i == (0, 1, 3).index(j))), (lambda j: int(i == j+3))
        J = lambda j: -m*H(j)+L(j)+L(j+1)+L(j+2)
        K = lambda j: m*m*H(j)+L(j)-L(j+1)-L(j+2)
        C = lambda j, x: -x*(H(0)-H(j))-J(0)+J(j)
        assert (C(3, rho)-2*C(1, m)-K(0)+K(3)).sign() == 0
    print("center value: 9 basis coefficients and 1 affine coefficient vanish")


def slope(z, r):
    mid = (1+r)/2
    h1, j1, _, _, b1 = weights(z*r)
    h2, j2, _, _, _ = weights(z*mid)
    # The constant offset of C' cancels.
    return h1+j1/r-h2-j2/mid, b1/r


def samples():
    scales = [Q(R(2)**i) for i in (-60, -20, -8, -4, -2, -1, 0, 1, 2, 4, 8, 20, 60)]
    left = [Q(R(1, 2**60)), Q(R(1, 10)), rho-R(1, 2**36)]
    middle = [rho+R(1, 2**36), Q(R(1, 3)), Q(R(8, 15))]
    right = [Q(R(i, 30)) for i in range(17, 31)]
    neg = 0
    slopes = []
    for z in scales:
        _, _, f, A, B = weights(z)
        assert min(f.sign(), B.sign(), (f-A).sign(), (f+A).sign()) > 0
        neg += A.sign() < 0
        slopes.append((z, f/(z*z), A/f))
        plain, atom = slope(z, rho)
        assert (plain+atom).sign() == 0 and plain.sign() < 0
        for r in left + middle:
            assert sum(slope(z, r)).sign() == (rho-r).sign()
        signs = [sum(slope(z, r)).sign() for r in right]
        assert signs == sorted(signs) and signs[-1] == 1
    assert 0 < neg < len(scales)
    for (x, w, a), (y, v, b), (z, u, c) in zip(slopes, slopes[1:], slopes[2:]):
        assert min((w-v).sign(), (v-u).sign(), (a-b).sign(), (b-c).sign()) > 0
        assert ((a-b)*(z-y)-(b-c)*(y-x)).sign() > 0
    print("sampled slopes:", len(scales)*(len(left+middle+right)+1),
          "scales:", len(scales), "negative A:", neg)
    print("nonzero center derivatives after dropping the endpoint term:", len(scales))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    center()
    samples()
