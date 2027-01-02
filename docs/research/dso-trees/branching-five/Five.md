# 含直叶的三度中心树在五处的障碍

设 $K$ 是一棵有限树，其顶点全为待构造树的三度中心，中心间按 $K$ 直接相连。给每个中心 $v$ 接 $a_v$ 片直叶和 $b_v$ 条长度至少二的悬挂路径，要求 $a_v+b_v+\deg_K v=3$。记长臂长度为 $\ell_i$，令 $q=\sum_i(\ell_i-1)$，$n=|V(K)|$。

对任一中心树匹配 $J$，设 $V(J)$ 为其所覆盖的顶点集。定义
$$
c_v=\begin{cases}3&b_v>0,\\1&b_v=0,\ a_v>0,\\0&b_v=a_v=0,\end{cases}
\qquad
u_v=\begin{cases}-13b_v&b_v>0,\\a_v&b_v=0,\ a_v>0,\\1&b_v=a_v=0.\end{cases}
$$
计算
$$
W(J)=2|J|+\sum_{v\notin V(J)}c_v,\qquad
W_*=\max_J W(J),\qquad
B=\sum_{W(J)=W_*}(-1)^{|J|}\prod_{v\notin V(J)}u_v.
$$
若 $W_*+q$ 为奇数且 $5\nmid B$，则原树的 diminished Sombor 能量无理。

**分支树推论。** 假设 $K$ 有至少三个中心，叶中心各接一片直叶和一条长臂，二度中心各接一条长臂，三度中心不再接臂。设 $H$ 是 $K$ 的三度顶点所诱导的森林，$\mu(H)$ 是其最大匹配数目，空森林按一计。若 $5\nmid\mu(H)$，则能量无理。特别地，此结论覆盖 $H$ 无边和 $H$ 有完美匹配两个情形。结论允许中心树任意分支，无需假定删去叶中心后的子树有完美匹配。

[原题 Task 3](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202) · [路径在 100 处的压缩](https://github.com/ElonSG/trureturing/blob/331a514bbcf5db2a94b18c5ceaf047529595611c/docs/research/dso-trees/all-cubic-paths/Hundred.md) · [二进路径判据](https://github.com/ElonSG/trureturing/blob/58fbef897011bee44fed5243448bf1108a07e7a5/docs/research/dso-trees/arm-parity/ArmParity.md)

## 精确取值

按 $6/\sqrt2$ 缩放矩阵，中心边和臂内边平方权为 $9$，长臂首边为 $234/25$，末边为 $10$，直叶边为 $45/4$。设 $M(t)$ 为这些平方权的匹配生成多项式。能量有理时，由[森林范数条件](https://github.com/ElonSG/trureturing/blob/5a85714df92c183f71e036db2f9da7be1f0e2e6d/docs/research/dso-trees/spider-norm/SpiderProof.md)及反转，有
$$
M(t)=A(t)^2+2tB_1(t)^2,\qquad A,B_1\in\mathbb Q[t].
$$
具体地，在整数平方权尺度 $6s/\sqrt2$ 下取约化特征多项式 $P$。取 $s=10$ 即可。记 $m=\deg P$，则 $P(Y)=Y^mM(-s^2/Y)$。将 $Y=-s^2/t$ 代入范数恒等式并除以 $Y^m$ 得上述形式。特别地 $M(-1/100)$ 必须为有理数域中 $x^2-2y^2$ 的值。

在 $X=10$ 处，含 $\ell$ 个非中心顶点的长臂的特征多项式取值为 $10\cdot9^{\ell-1}$。这是由首两值 $10,90$ 和递推 $T_{j+2}=10T_{j+1}-9T_j$ 得到的。除以 $10^\ell$ 后，每条长臂贡献 $(9/10)^{\ell-1}$。若中心选取该臂首边，选取项相对未选项的比例为 $-(234/25)T_{\ell-1}/(10T_\ell)=-13/125$。选取直叶边的比例为 $-9/80$。中心边则贡献 $-9/100$。

固定中心树的匹配 $J$ 后，未被 $J$ 覆盖的中心只能选择一条悬挂边或不选。故
$$
M(-1/100)=(9/10)^q
\sum_J(-9/100)^{|J|}
\prod_{v\notin V(J)}\left(1-\frac{13b_v}{125}-\frac{9a_v}{80}\right).
$$
每个中心乘 $2000$，每条选中的中心边乘 $2000^2$，得到整数
$$
T=\sum_J(-360000)^{|J|}\prod_{v\notin V(J)}
(2000-208b_v-225a_v),\qquad M(-1/100)=(9/10)^q T/2000^n .
$$

## 最高层及范数排除

各顶点整数因子的五进估值为 $3-c_v$。除以该幂后模五的余数为 $u_v$。三种情形分别由 $-208b_v$、$80-9a_v$ 和 $16$ 给出，均为单位。中心边因子 $-360000=5^4(-576)$，单位为 $-1$ 模五。故匹配 $J$ 对应的项估值为
$$
4|J|+\sum_{v\notin V(J)}(3-c_v)=3n-W(J).
$$
令 $e=3n-W_*$，则 $T=5^e C$，其中 $C\equiv B\pmod5$。当 $5\nmid B$ 时乘以平方 $(2000^n10^q)^2$ 得到
$$
5^{e+3n+q}C\,16^n2^q9^q .
$$
其五进估值奇偶性与 $W_*+q$ 相同。

任何非零有理范数 $x^2-2y^2$ 的五进估值均为偶数。清分母后，若 $5\mid x^2-2y^2$，则二是模五非平方，故 $5\mid x$ 且 $5\mid y$。每次可把估值减少二。若最终得到 $x^2-2y^2=5C_0z^2$，其中 $5\nmid C_0$、$z\ne0$，同一论证给出 $5\mid z$，继而三者同除以五得到更小的非零分母，矛盾。一般判据因此成立。

## 分支树推论

令 $l$ 为叶中心数，$K'$ 为删去所有叶中心后剩余的树，$k=|V(K')|\ge1$。原中心树中三度顶点数为 $l-2$，故长臂总数 $b$ 等于 $k+2$。

若能量有理，在二处清除直叶平方权的分母，得到 $4^l M$ 模二为平方。这是因为 $(2^l A)^2$ 与 $2t(2^l B_1)^2$ 的最低系数二进估值一偶一奇，二者不能抵消。模二保留的匹配必须使用全部 $l$ 条直叶边，因为它们不相交。因而 $t^l$ 系数为一，迫使 $l$ 偶。$t^{l+1}$ 系数的奇偶性由删去这 $l$ 条边的端点后剩余的奇权边决定。这些边包括 $K'$ 的 $k-1$ 条边，以及长臂内部的 $\sum_i(\ell_i-2)$ 条边。故
$$
[t^{l+1}](4^l M)\equiv k-1+q-b=q-3\pmod2.
$$
平方多项式没有奇数次项，所以 $q$ 奇。又 $b=n-(l-2)$ 与 $n$ 同奇偶。若 $b$ 奇，已经可由尺度 $60/\sqrt2$ 的五进主星判据排除，因模五仅存 $b$ 条不相交的首边，约化特征多项式在一处的重数为奇数。故只需考虑 $b$ 偶。

对于 $H$ 外的每个中心，$c_v=3$。若匹配选中一条含该中心的边，去掉这条边至少使 $W$ 增加一。因此最大层的匹配完全在 $H$ 中；在 $H$ 中，最大层就是最大匹配。令 $m_H$ 为其大小，则
$$
W_*=3b+2m_H,\qquad
B=(-1)^{m_H}(-13)^b\mu(H).
$$
若 $b$ 偶而 $5\nmid\mu(H)$，便有 $W_*+q$ 奇、$5\nmid B$。这证明了推论。无边森林只有空匹配，森林中的完美匹配亦唯一，因为两个不同完美匹配的对称差必有圈。

例如令 $K$ 的两个相邻三度顶点各接两个叶中心，再给四个叶中心各接一片直叶和任意一条长臂。此时 $K'=H$ 是单边，有唯一完美匹配，所以所有臂长均被排除。

## 形式化范围与复放

`FiveNorm.lean` 证明有理范数的整数下降。 `FiveLayer.lean` 验证系数分解及最低估值层。 `FiveEval.lean` 将估值障碍接入既有森林范数。 `FiveCenters.lean` 验证简化后的最高层与最大匹配数判据。 `FiveTree.lean` 验证二进前两项和条件性中心树结论。原树的匹配恒等式、与中心树的对应及已知奇重根应用由上文给出。 `FiveLayer.obstruction` 和 `FiveLayer.branching` 的输入含精确取值恒等式。

使用 Lean 4.35.0、Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 和已发布的 `MixedLift` 及其依赖。

```sh
set -eu
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in FiveNorm FiveLayer FiveEval FiveCenters FiveTree; do
  lean -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
done
```

`CheckFive.rs` 独立构造中心树和原树，从边表获取真实度数，在整数平方权尺度 $60/\sqrt2$ 按根树递推核对上述取值的最低五进层。而中心树的最高层使用另一个动态规划计算，允许最高层合计为零。启用溢出检查，仅保留有限模数下无溢出的样本。259 个样本全部通过，其中 214 个有三度分支点，7 个最高层相消为零。

```sh
rustc -O -Dwarnings -C overflow-checks=yes CheckFive.rs -o CheckFive
./CheckFive
```
