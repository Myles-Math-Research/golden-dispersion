# SPDX-License-Identifier: MIT
"""Exact checks of the sparse Fibonacci blocks and the moving phase.

Uses the Python standard library only. This script enumerates finite test
cases. Run without -O. The proof is in Golden/Proof.lean.
"""

from fractions import Fraction as R
from math import ceil, floor, isqrt, lcm


def qfloor(a, b, d):
    """floor((a + b sqrt(5))/d), with a,b integers and positive d."""
    assert d > 0
    root = isqrt(5*b*b)
    # For b < 0 the square root is irrational and must be rounded downward.
    return (a + (root if b >= 0 else -root-1)) // d


def row_values(a, b, d, width, n):
    """g((a + b sqrt(5))/d + k phi), k = 0,...,n-1."""
    D = lcm(d, 2, width.denominator)
    A, B = a*(D//d), b*(D//d)
    U = int(width*D)
    out = []
    for _ in range(n):
        out.append(qfloor(A+U, B, D)-qfloor(A, B, D))
        A += D//2
        B += D//2
    return out


def blocks(m):
    """Sparse convergents and the width interval after m stages."""
    F, H = 0, 1
    pairs = []
    l, h = R(3, 2), R(8, 5)
    for _ in range(m):
        F, H = 21*H + 13*F, 34*H + 21*F
        assert H*H - H*F - F*F == 1
        assert (h-l)*F >= 2
        c = ceil(l*F)
        l, h = (c + R(1, 4))/F, (c + R(1, 3))/F
        pairs.append((F, H))
    return pairs, l, h


def check_special_blocks():
    tested = 0
    for m in (1, 2, 3):
        pairs, l, h = blocks(m)
        fm, hm = pairs[-1]
        B = sum(F for F, _ in pairs)
        # theta = q^(-m)/16 = (2H_m-F_m-F_m sqrt(5))/32.
        aa, bb = 2*hm-fm, -fm
        for width in (l, (l+h)/2, h):
            # Subtract B phi before the first special block.
            vals = row_values(aa-16*B, bb-16*B, 32, width, B)
            pos = 0
            for F, H in pairs:
                z = floor(width*F)
                assert R(1, 4) <= width*F-z <= R(1, 3)
                grid = [((k*H+z)//F - k*H//F) for k in range(F)]
                assert vals[pos:pos+F] == grid
                assert sum(grid) == z
                pos += F
                tested += F
            assert pos == B and sum(vals) <= width*B-R(m, 4)
            if m == 2 and width == l:
                # Wrong starting phase theta. In decreasing order the
                # second block visits its zero grid residue from the left.
                bad = row_values(aa, bb, 32, width, B)
                assert sum(bad) == sum(vals)+1
                assert sum(bad[:fm]) == floor(width*fm)
                assert bad[fm] == 2
                print("CONTROL missing prefix shift:", width,
                      "correct", sum(vals), "wrong", sum(bad))
    print("PASS exact special rows", tested, "at m = 1, 2, 3")


def check_move():
    # m=1, q=(47+21 sqrt(5))/2. Positive delta = t phi - z.
    t = 10946
    z = qfloor(t, t, 2)
    J = qfloor(16*47, 16*21, 1)
    # 0 < t phi - z < q^(-1)/128.
    assert qfloor(47-128*(t-2*z), -21-128*t, 256) == 0
    _, width, _ = blocks(1)
    hits = low = attempts = 0
    for idx in range(width.denominator):
        x = idx*width
        d = lcm(x.denominator, 16)
        a = int(d*x)
        vals = row_values(a, 0, d, width, t+J)
        first = sum(vals[:t])
        is_low = first < width*t+1
        low += is_low
        current, hit = first, False
        for i in range(1, J+1):
            current += vals[t+i-1] - vals[i-1]
            attempts += 1
            assert current <= first+1
            # 0 < fractional part of x+i phi < q^(-1)/8.
            p, q = a+i*(d//2), i*(d//2)
            n = qfloor(p, q, d)
            if qfloor(47*(d//16)-p, -21*(d//16)-q, d)+n == 0:
                hit = True
                hits += 1
                if is_low:
                    assert current < width*t+2
        assert hit
    assert low > 0
    print("PASS moving phase:", attempts, "shifts,", hits, "hits,",
          low, "low initial phases")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check_special_blocks()
    check_move()
