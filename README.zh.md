# 近乎最优的布点一定呈现黄金格子吗？

[English](README.md) · [英文论文](paper/paper.pdf) · [Lean 验收文件](Verify.lean) · [复验说明](VERIFICATION.md)

在正方形中安放 $N$ 个传感器，能漏掉的最大长方形有多大？把传感器排成整齐方阵，相邻两列之间会留下贯穿整个正方形的空道。按黄金比例构造的格子能把这条空道也堵住。这个离散几何问题还有一个反向问题。如果布点已经接近最优，局部看上去还能有多少种样子？

## 结论

对闭单位正方形里的 $N$ 个不同点 $P$，用 $\mathrm{disp}(P)$ 表示内部没有点的轴平行开矩形的最大面积。边上有点仍算空。令 $d_N$ 为所有这类点集的最优值，$\gamma=1+2/\sqrt5$。

**有限点数的误差。** 存在绝对常数 $c,C>0$，对每个充分大的 $N$ 都有

$$
c\,\frac{\log N}{N}\ \le\ \gamma-Nd_N\ \le\ \frac C{\sqrt N}.
$$

右侧及非负性对每个 $N\ge1$ 成立。因而幂指数可以取 $1/2$，也能排除 $1/N$ 级误差。对任意点集的最优值，确切阶仍未知。

**典型位置的局部形状。** 只要 $N\,\mathrm{disp}(P_N)\to\gamma$，在正方形中均匀随机选一个位置 $U$，把距离放大 $\sqrt N$ 倍，在固定大小的窗口里观察。任何子列极限分布的每个支撑点，都是下列黄金格子的平移

$$
\Lambda_s=\left\{\left(s(i+j\varphi),\frac{i+j(1-\varphi)}{s\sqrt5}\right)\ \middle|\ i,j\in\mathbb Z\right\},\qquad \varphi=\frac{1+\sqrt5}{2},\quad s>0.
$$

横向拉伸时纵向反向压缩，格子每个基本单元的面积始终为一。把 $s$ 乘 $\varphi^2$ 会得到同一格子。极限分布可以按形状混合，每个形状的平移在基本单元上均匀分布。每种单独的形状都能实现。哪些混合能由确定性点列实现仍未解决。若预先指定观察中心，只多放占比趋于零的一批点就能改变局部图案。

## 与前作的关系

[Huang 推论 1.4](https://arxiv.org/pdf/2612.48008v1#page=3) 已证明极限常数，并在 $N\ge2$ 时给出 $14/\log N$ 的误差上界。[Kelvin Research 同日稿](https://github.com/blakestone-x/math/blob/bc7048163447cf66ec2077034471b7555c997328/Discrete-Geometry/Kelvin-Huang-Optimal-Square-Dispersion-Golden-Neighbor-Log-Scale-Rigidity-20261231/manuscript.tex) 控制了对数尺度上的平均邻对偏差。这种平均可能漏掉整段固定尺度。

本文先指定观察尺度，再用三个不同的权函数保住黄金形状的取等条件。一个权函数会变号，边界误差由点数归纳控制。局部取等关系可以从一对可见邻点传播到整张格子。另一个方向在指定面积的格窗中构造对数级的点数短缺。论文第 9 节解释了 [Korsky 的单侧间隙定理](https://arxiv.org/pdf/2609.07196v2#page=2) 可以直接推出的较弱下界。

## 怎样复验

[Lean 验收文件](Verify.lean) 核验两侧误差、幂界、局部支撑点分类和从有限组测试积分的分布收敛到分类的推导。紧性、平稳性、均匀平移混合和单一形状的实现另有纸证。各步骤见[核验范围和依赖](VERIFICATION.md)。

用 Python 3.10 或更新版本运行下面的命令，可复算多项式系数和有限反测。完整复编按[锁定版本说明](VERIFICATION.md)运行 `python3 -B verify.py`。论文可按[排版说明](paper/BUILD.md)单独重建。

~~~sh
python3 -B verify.py --arithmetic-only
~~~

## 状态与许可

OpenAI Codex 智能体参与了推导、源码编写与检查、文献检索和论文撰写。预印本未经同行评审。

原创 Lean 源码、`verify.py`、`checks/` 及构建配置采用 [MIT](LICENSE)，再分发时保留版权及许可声明。论文、原图和说明文字采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。引用时请注明 *Finite-size bounds and local rigidity for square dispersion*、版本 1.0.0、[出处](https://github.com/Myles-Math-Research/golden-dispersion)和许可，改编时标明修改。排版辅助脚本及第三方材料见[许可范围](NOTICE.md)。
