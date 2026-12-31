# SPDX-License-Identifier: MIT
"""Exact finite diagnostics for dispersion. Python 3.10+, standard library only.

These are exhaustive only on the specified finite grids and permutations.
The synthetic log-window profile tests a logical implication, without
claiming realizability by a point configuration.
"""

from collections import Counter
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations, permutations, product
from math import isqrt


def check(test, context):
    if not test:
        raise AssertionError(context)


def rectangles(points, side):
    """Literal open rectangles. Point coordinates are integers."""
    xs = sorted({0, side, *(x for x, y in points)})
    ys = sorted({0, side, *(y for x, y in points)})
    return max((r-l)*(t-b) for l, r in combinations(xs, 2)
               for b, t in combinations(ys, 2)
               if not any(l < x < r and b < y < t for x, y in points))


def visible(points, a, b):
    return not any((a[0]-x)*(b[0]-x) < 0 and (a[1]-y)*(b[1]-y) < 0
                   for x, y in points)


def visibility(points, side):
    for a, b in combinations(sorted(points), 2):
        if not visible(points, a, b):
            continue
        lo, hi = sorted((a[1], b[1]))
        ys = [y for x, y in points if a[0] < x < b[0]]
        bottom = max([0] + [y for y in ys if y < lo])
        top = min([side] + [y for y in ys if hi < y])
        yield (a, b), (b[0]-a[0], hi-lo, lo-bottom, top-hi, top-bottom)


def sweep(points, side):
    area = rectangles(points, side)
    edges = dict(visibility(points, side))
    check(all(w*h <= area for w, v, d, u, h in edges.values()), 'rectangle cap')
    # Even coordinates plus all integer s include every linear breakpoint
    # and an interior value for each nontrivial interval. For integral s,
    # the strip state is constant on each [eta, eta+1).
    for s in range(1, side+2):
        predicted = {e: min(d, u, s-v, h-s)
                     for e, (w, v, d, u, h) in edges.items() if v < s < h}
        actual = Counter()
        for eta in range(side-s):
            row = sorted((x, y) for x, y in points if eta < y <= eta+s)
            actual.update(zip(row, row[1:]))
        check(actual == predicted, ('direct strip mismatch', points, s))
        check(sum(actual.values()) <= len(points)*s, 'duration count')
        check(len(actual) <= 3*len(points), 'active count')
        covered = sum((b[0]-a[0])*n for (a, b), n in actual.items())
        if 2*area <= side*s and s <= side:
            check(s*covered >= (side-s)*(side*s-2*area), 'coverage')
    return side+1


def grids():
    n_cases = n_heights = 0
    for n in range(1, 7):
        for perm in permutations(range(1, n+1)):
            ps = tuple((2*i, 2*j) for i, j in enumerate(perm, 1))
            n_heights += sweep(ps, 2*(n+1))
            n_cases += 1
    print(f'PASS  {n_cases} generic permutations, {n_heights} exact sweep heights')

    all_points = tuple(product(range(3), repeat=2))
    count = 0
    for size in range(1, 10):
        for ps in combinations(all_points, size):
            # Scale the 2-by-2 input by 100, perturb by a bounded integer
            # affine map, compare to the 200-by-200 square.
            moved = tuple((2+96*x+y, 2+96*y+x) for x, y in ps)
            check(len({x for x, _ in moved}) == len({y for _, y in moved}) == size,
                  'generic perturbation')
            h = max(abs(100*p[j] - q[j]) for p, q in zip(ps, moved) for j in (0, 1))
            check(abs(rectangles(moved, 200) - 10000*rectangles(ps, 2)) <= 4*h*200,
                  'dispersion perturbation')
            count += 1
    print(f'PASS  {count} grid subsets with boundary and coordinate ties')

    cols = [(1 if i <= 7 else 2, i) for i in range(1, 15)]
    pairs = [(a, b) for a, b in combinations(cols, 2) if a[0] < b[0] and
             not any(a[0] < c[0] < b[0] for c in cols)]
    check(len(pairs) == 49 > 3*len(cols), 'genericity negative control')
    print('CONTROL  tied abscissae give 49 strict-between pairs > 3*14 in one strip')


def anchor_descent(ps, side, anchor, other, tau):
    x, y = anchor
    start = other
    depth = 0
    check(tau < y < side-tau and abs(y-other[1]) <= tau, 'initial margin')
    while True:
        check(visible(ps, anchor, other), 'visible after descent')
        check(abs(y-other[1]) <= tau, 'anchor drift')
        lo, hi = sorted((y, other[1]))
        blockers = [(u, v) for u, v in ps if (u-x)*(u-other[0]) < 0]
        upper = min([side] + [v for u, v in blockers if v > hi])
        lower = max([0] + [v for u, v in blockers if v < lo])
        h = upper-lower
        if h > tau and 2*(hi-lo) <= h:
            check(2*max(hi-lo, Fraction(tau, 2)) <= h, 'fixed-width log interval')
            return depth
        target = lower if other[1] > y else upper
        nxt = next(p for p in blockers if p[1] == target)
        check(abs(x-nxt[0]) < abs(x-other[0]) <= abs(x-start[0]), 'strict transverse descent')
        other = nxt
        depth += 1


def descent():
    anchor = (100, 100)
    chain = [anchor] + [(100+18-k, 100+(-1)**(k+1)*((k+1)//2)) for k in range(1, 18)]
    depth = anchor_descent(chain, 200, anchor, chain[1], 32)
    check(depth == 15, 'alternating blockers')
    count = 0
    for perm in permutations(range(1, 7)):
        ps = [(i, 10+j) for i, j in enumerate(perm, 1)]
        for a, b in combinations(ps, 2):
            if visible(ps, a, b):
                for u, v in ((a, b), (b, a)):
                    anchor_descent(ps, 30, u, v, 6)
                    count += 1
    print(f'PASS  {count} directed visible anchors and {depth} alternating descent steps')


# Quadratic arithmetic. (m,n) denotes m+n*phi, phi^2=phi+1.
def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def prod(a, b):
    x, y = a
    z, w = b
    return x*z+y*w, x*w+y*z+y*w


def sign(a):
    x, y = a
    # Twice the value is 2*x+y + y*sqrt(5).
    u = 2*x+y
    if not y or u*y >= 0:
        return (u+y > 0) - (u+y < 0)
    return (1 if u > 0 else -1) * (1 if u*u > 5*y*y else -1)


def compare(a, b):
    return sign(sub(a, b))


def conj(a):
    m, n = a
    return m+n, -n


def lattice(R):
    # Twice the original coordinates, so (1,1) is the non-lattice midpoint.
    ps = []
    for i, j in product(range(-R, R+1), repeat=2):
        x = 2*i, 2*j
        y = conj(x)
        if all(compare((-2*R, 0), t) < 0 < compare((2*R, 0), t) for t in (x, y)):
            ps.append((x, y))
    return ps


def maxarea_in_box(ps, xbd, ybd):
    xs = sorted(set([x for x, y in ps]+xbd), key=cmp_to_key(compare))
    ys = sorted(set([y for x, y in ps]+ybd), key=cmp_to_key(compare))
    xr, yr = ({v: i for i, v in enumerate(seq)} for seq in (xs, ys))
    ranks = [(xr[x], yr[y]) for x, y in ps]
    best = (0, 0)
    for i, j in combinations(range(len(xs)), 2):
        rows = sorted([0, len(ys)-1] + [y for x, y in ranks if i < x < j])
        w = sub(xs[j], xs[i])
        for b, t in zip(rows, rows[1:]):
            value = prod(w, sub(ys[t], ys[b]))
            if compare(value, best) > 0:
                best = value
    return best


def maxarea(ps, R):
    bd = [(-2*R, 0), (2*R, 0)]
    return maxarea_in_box(ps, bd, bd)


def strip_construction():
    # Here coordinates are unscaled. The box has width 1 and height
    # (N+1) sqrt(5). The point on row k uses m=ceil(k phi).
    zero = (0, 0)
    pts = []
    sizes = [*range(1, 26), 34, 55, 89]
    for k in range(1, max(sizes)+1):
        m = next(i for i in range(k, 2*k+1) if sign((i, -k)) >= 0)
        x = m, -k
        y = conj(x)
        check(compare(zero, x) < 0 < compare((1, 0), x), 'strict x in strip')
        check(sub(y, x) == (-k, 2*k), 'row difference')
        pts.append((x, y))
        if k not in sizes:
            continue
        height = -k-1, 2*k+2
        check(len(set(pts)) == k and compare(y, height) < 0, 'strip cardinality')
        area = maxarea_in_box(pts, [zero, (1, 0)], [zero, height])
        check(compare(area, (1, 2)) <= 0, 'strip dispersion')
    print(f'PASS  {len(sizes)} exact vertical strips, N up to {max(sizes)}')


def count_lattice(R):
    # The j=0 row and the two rows for each 0 < j sqrt(5) < 2R.
    end = isqrt((4*R*R-1)//5)
    return 2*R-1 + 2*sum(2*R+j-1-2*((j+isqrt(5*j*j))//2)
                         for j in range(1, end+1))


def defects(R):
    # Original coordinates (4k+1/2, 4k+1/2). Each has the nearest
    # designated lattice anchor (4k,4k), and the whole unit window fits.
    n = (R-2)//4
    return [((8*k+1, 0), (8*k+1, 0)) for k in range(-n, n+1)]


def local_counts():
    # A center chosen uniformly in (-R,R)^2 sees the patch in (-1,1)^2
    # after translation. Extra sites are 4 apart. Each site affects area
    # 4 of centers; seeing both site and anchor requires area (2-1/2)^2.
    print("R, lattice sites, added sites, P(see addition), P(see designated pair)")
    for R in (9, 100, 1000, 10000):
        m, n = len(defects(R)), count_lattice(R)
        check(m < R and n > R*R, "vanishing relative count")
        print(R, n, m, Fraction(m, R*R), Fraction(9*m, 16*R*R))


def lattice_checks():
    cases = []
    for R in (3, 5, 7, 9):
        ps = lattice(R)
        midpoint = ((1, 0), (1, 0))
        check(midpoint not in ps and ((0, 0), (0, 0)) in ps, 'extra point')
        check(((2, 0), (2, 0)) in ps, 'second lattice point')
        check(prod(midpoint[0], midpoint[1]) == (1, 0), 'extra point product')
        for a, b in combinations(ps, 2):
            norm = prod(sub(a[0], b[0]), sub(a[1], b[1]))
            check(norm[1] == 0 and abs(norm[0]) >= 4, 'unimodular lattice separation')
        plain = maxarea(ps, R)
        check(count_lattice(R) == len(ps), 'row count')
        added = defects(R)
        for x, y in added:
            a = sub(x, (1, 0))
            check((a, a) in ps and (x, y) not in ps, 'designated pair')
            # Coordinates are doubled. In original units, no third point
            # lies between the abscissae within 3/2 of the anchor height.
            # Thus all strips containing both sites at heights [1,101/100]
            # see this pair as neighbors, regardless of R.
            for u, v in ps+added:
                if compare(a, u) < 0 < compare(x, u):
                    dy = sub(v, a)
                    check(compare(dy, (-3, 0)) <= 0 or compare((3, 0), dy) <= 0,
                          'fixed narrow strip')
        extra = maxarea(ps + added, R)
        check(plain == extra == (4, 8), 'empty-area equality after insertion')
        cases.append((R, len(ps)))
    print('PASS  exact golden square patches (R, count)', cases)
    print('CONTROL  insertions preserve sampled maxima, pair product 1/4 at heights [1,101/100]')
    local_counts()

    big = lattice(11)
    small = lattice(2)
    xr, yr = ({v: i for i, v in enumerate(sorted({p[j] for p in big},
              key=cmp_to_key(compare)))} for j in (0, 1))
    rank = {p: (xr[p[0]], yr[p[1]]) for p in big}
    count = 0
    for a, b in permutations(small, 2):
        if not visible(rank.values(), rank[a], rank[b]):
            continue
        u, v = sub(b[0], a[0]), sub(b[1], a[1])
        check(prod(u, v) in [(4, 0), (-4, 0)], 'visible product')
        for axis, factors in ((1, ((-1, 1), (0, -1))), (0, ((0, -1), (-1, 1)))):
            cross = 1-axis
            blockers = [p for p in big if
                        (rank[p][cross]-rank[a][cross])*(rank[p][cross]-rank[b][cross]) < 0 and
                        (rank[p][axis]-rank[a][axis])*(rank[b][axis]-rank[a][axis]) < 0]
            first = min(blockers, key=lambda p: abs(rank[p][axis]-rank[a][axis]))
            check(sub(first[0], a[0]) == prod(u, factors[0]) and
                  sub(first[1], a[1]) == prod(v, factors[1]), 'nearest blocker map')
            count += 1
    print(f'PASS  {count} exact directed blocker operations')


def profiles():
    # Synthetic nonnegative defect density equal to 1 on [-1/10,1/10].
    # Average on [-L,L] tends to zero even with full error on the narrow window.
    values = [Fraction(1, 10*L) for L in (1, 10, 100, 1000, 10000)]
    check(values[-1] == Fraction(1, 100000), 'log mean')
    print('CONTROL  synthetic fixed-window mean 1, broad means', *(str(v) for v in values))


if __name__ == '__main__':
    grids()
    descent()
    lattice_checks()
    strip_construction()
    profiles()
