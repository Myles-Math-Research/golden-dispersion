# How small can the largest empty rectangle be?

[中文](README.zh.md) · [Paper](paper/paper.pdf) · [Lean verification target](Verify.lean) · [Reproduction guide](VERIFICATION.md)

Place $N$ sensors in a square. How large a rectangular region could escape every sensor? A regular grid leaves a long empty corridor between columns. A slice of a lattice based on the golden ratio does much better. This project bounds how much a finite configuration can improve on the limiting constant and shows what a typical small patch of a nearly optimal pattern must look like.

## Results

For an $N$-point subset $P$ of the closed unit square, write $\mathrm{disp}(P)$ for the largest area of an open axis-parallel rectangle avoiding $P$. Points on its edges are allowed. Let $d_N$ be the infimum over these sets and $\gamma=1+2/\sqrt5$.

**Finite size.** For absolute $c,C>0$ and every sufficiently large $N$,

$$
c\,\frac{\log N}{N}\ \le\ \gamma-Nd_N\ \le\ \frac C{\sqrt N}.
$$

The right inequality and nonnegativity hold for every $N\ge 1$. This gives a power rate with exponent $1/2$ and rules out an error of order $1/N$. The exact order for unrestricted sets remains open.

**Local pattern.** Suppose $N\,\mathrm{disp}(P_N)\to\gamma$. Pick a uniformly random location $U$ in the square and look at $\sqrt N(P_N-U)$ in fixed bounded windows. Every point in the support of every subsequential limiting law is a translate of

$$
\Lambda_s=\left\{\left(s(i+j\varphi),\frac{i+j(1-\varphi)}{s\sqrt5}\right)\ \middle|\ i,j\in\mathbb Z\right\},\qquad \varphi=\frac{1+\sqrt5}{2},\quad s>0.
$$

The limit law mixes shapes with uniform translation on each lattice torus. The parameter $s$ is periodic under multiplication by $\varphi^2$. Each individual shape occurs. We leave open which mixtures deterministic point sets can realize. Exceptional centres can see a different pattern, even after adding only a vanishing fraction of points.

## Where the improvement comes from

[Huang, Corollary 1.4](https://arxiv.org/pdf/2612.48008v1#page=3) established the limit and bounded the gap above by $14/\log N$ for $N\ge2$. [Kelvin Research](https://github.com/blakestone-x/math/blob/bc7048163447cf66ec2077034471b7555c997328/Discrete-Geometry/Kelvin-Huang-Optimal-Square-Dispersion-Golden-Neighbor-Log-Scale-Rigidity-20261231/manuscript.tex) controlled neighbours on average across logarithmic scales. That average can miss an entire fixed band.

We choose the observation scale first. Three different weights preserve the golden equality in the moving-strip argument. An induction controls the boundary error from a weight that changes sign. A local equality then propagates from one visible pair to the whole lattice. The reverse estimate constructs golden-lattice windows of prescribed area with a logarithmic shortage of points. Section 9 explains the weaker direct consequence of [Korsky's one-sided span estimate](https://arxiv.org/pdf/2609.07196v2#page=2).

## Lean proofs

> *I need someone to Lean on*

The entry above checks `Golden.Verified.two_sided`, `power`, `local_support` and `random_centre`. The last theorem starts from convergence of finite vectors of test integrals and identifies each support point. The paper proves tightness, stationarity, the Haar mixture and examples of realizability separately. See the [proof map and trust boundary](VERIFICATION.md).

For a quick exact check with Python 3.10 or newer, run

~~~sh
python3 -B verify.py --arithmetic-only
~~~

For the full test use the [pinned environment](VERIFICATION.md) and run `python3 -B verify.py`. The [paper build](paper/BUILD.md) is independent of Lean.

## Status and reuse

OpenAI Codex agents developed the arguments, wrote and checked the code, reviewed sources and prepared the manuscript. This preprint has not been peer reviewed.

- [MIT](LICENSE) covers the original Lean files, `verify.py`, `checks/` and build configuration. Retain the copyright and permission notice when redistributing copies or substantial portions. The two PDF helper scripts retain their [own MIT notice](paper/STYLE-LICENSE).
- [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) covers the original manuscript, figures and explanatory text, including the READMEs. Credit *Finite-size bounds and local rigidity for square dispersion*, version 1.0.0, link to the [source](https://github.com/Myles-Math-Research/golden-dispersion) and licence, and indicate changes.
- The official JMLR style, Lean, Mathlib and cited works retain their own terms. See [scope and third-party materials](NOTICE.md).
