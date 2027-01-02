# 无直叶三度中心树的臂长阈值判据

[原问题 Task 3](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202) 询问每棵有边的树是否具有无理的 diminished Sombor 能量。

令 $H$ 为至少三个顶点的树，最大度不超过三。给每个顶点接 $3-\deg_H x$ 条悬挂路径，每条长度至少二。骨架叶的双臂长度记为 $a_x<b_x$。若两臂等长，[等长双臂定理](https://github.com/ElonSG/trureturing/blob/58f470063523ffc1fb5ed01cc4d8a63e68b47963/docs/research/dso-trees/TwinArms.lean) 已排除有理能量。二度点的单臂长记为 $l_x$。

**判据。** 取任意整数 $B\ge2$。对每个非叶点 $t$，记 $m_t$ 为其相邻骨架叶中 $b_x<B$ 的个数。要求每个非叶点满足
$$
1+[\deg_H t=2\text{ 且 }l_t\le B]-m_t\ne0\pmod3.
$$
其中方括号表示条件成立时取一，否则取零。在这个条件下，若
$$
\#\{x:a_x\le B\le b_x\}+\#\{x:l_x>B\}
$$
为奇数，则能量无理。

例如没有二度点时，只要每个非叶点都不恰好邻接一片 $b_x<B$ 的叶，即可用双臂区间覆盖 $B$ 的次数进行检验。此前的[最短长臂判据](https://github.com/ElonSG/trureturing/blob/b2fc2f11e4253d89b98ed0fd78e04b2a2c8d93f2/docs/research/dso-trees/multiple-centers/Note.md) 固定最短臂长度，本文允许更高阈值，并消去两臂都比阈值短的骨架叶。特别地，前一篇[奇路径端点限制](https://github.com/ElonSG/trureturing/blob/58f470063523ffc1fb5ed01cc4d8a63e68b47963/docs/research/dso-trees/odd-path-endpoint/Endpoint.md) 中的 $N=4315$ 例子在 $B=6$ 时可排除。

## 精确取值

按 $6/\sqrt2$ 缩放，记平方权的匹配多项式为 $M$。若能量有理，由[森林范数条件](https://github.com/ElonSG/trureturing/blob/5a85714df92c183f71e036db2f9da7be1f0e2e6d/docs/research/dso-trees/spider-norm/SpiderProof.md) 得 $M(t)=A(t)^2+2tC(t)^2$，其中 $A,C\in\mathbb Q[t]$。令 $j=B-1$，$X=10+3^{2j+1}$。则 $M(-1/X^2)$ 是有理范数 $A^2-2(C/X)^2$。因二在模三为非平方，非零范数的三进赋值须偶。

设 $T_l$ 为臂上 $l$ 个非中心顶点的特征多项式。沿用 [奇路径的臂递推](https://github.com/ElonSG/trureturing/blob/58f470063523ffc1fb5ed01cc4d8a63e68b47963/docs/research/dso-trees/odd-path-endpoint/Endpoint.md) 的记号，
$$
T_1(X)=X,\quad T_2(X)=X^2-10,\quad T_{l+1}(X)=XT_l(X)-9T_{l-1}(X).
$$
归纳给出 $T_l(10)=10\cdot9^{l-1}$。写 $d=3^{2j+1}$。对 $l\ge2$，有
$$
T_l(10+d)=10\cdot9^{l-1}+d g_l,\qquad g_l\equiv2\pmod3.
$$
首值 $g_2=20+d$，$g_3=281+30d+d^2$。随后 $g_{l+1}=T_l(10)+(10+d)g_l-9g_{l-1}$，模三不变。

记 $e_l=\min(2(l-1),2j+1)$，$w_l=T_l(X)/3^{e_l}$。因此 $w_l$ 是单位，且
$$
w_l\equiv\begin{cases}
10\pmod{27}&l<B,\\
7\pmod9&l=B,\\
2\pmod3&l>B.
\end{cases}
$$
对于 $l=1$，首行由 $X\equiv10\pmod{27}$ 得到。令 $u_l=3^{2+e_{l-1}-e_l}w_{l-1}$，只在 $l\ge2$ 使用。如果 $l\le B$，则 $u_l=w_{l-1}\equiv10\pmod{27}$；否则 $u_l\equiv0\pmod3$。

从整树匹配展开提取 $\prod_l T_l(X)/X^l$ 后，骨架边的因子为 $-9/X^2$。未覆盖的骨架点的对角是
$$
D_x=1-\frac{26}{25X}\sum_{l\text{ at }x}u_l/w_l.
$$
这是因为长臂首边的平方权为 $234/25$，选中它使臂因子乘 $-234T_{l-1}/(25XT_l)$。三度点无臂，对角为一。单臂点的对角为 $1+[l_x\le B]$ 模三。

双臂叶的对角分子在分母 $25Xw_aw_b$ 下为
$$
25Xw_aw_b-26(u_aw_b+w_au_b).
$$
若 $b<B$，该分子模二十七为九，故 $v_3(D_x)=2$ 且 $D_x/9\equiv1\pmod3$。若 $b=B$，分子模九为三，故 $v_3(D_x)=1$。若 $b>B$，则 $D_x\equiv1+[a\le B]$ 模三，故为单位。

## 骨架消去

因 $H$ 至少三个点，任意两个骨架叶互不相邻。先提取全部双臂叶因子 $D_x$。消去各叶后，邻点的对角减去 $9/(X^2D_x)$，因为选中这条边时，边因子替代该叶的对角。每个邻点最多选择一条这种边。此减项只有在 $b_x<B$ 时模三非零，此时正好为一。因此所得对角的约化恰是判据中的表达式。

若所有这些约化非零，剩余骨架的匹配和是三进单位，因为边因子被九整除，只剩空匹配项。故整树取值非零，且
$$
v_3(M(-1/X^2))=\sum_l e_l +2\#\{x:b_x<B\}+\#\{x:b_x=B\}.
$$
一片双臂叶对右侧奇偶性的贡献为 $[a_x\le B\le b_x]$。一片单臂点贡献 $[l_x>B]$。判据成立。

## 两个 4315 例子与旧条件

取 $N=4315$，内部路径有 $8629$ 个顶点，从一编号。第一个点的两片骨架叶配 $(2,3)$ 和 $(2,4)$，第二个点配 $(6,8)$，第三、第五个点各配 $(5,7)$。其余 $8626$ 片叶同配 $(5,6)$，即 [先前的例子](https://github.com/ElonSG/trureturing/blob/58f470063523ffc1fb5ed01cc4d8a63e68b47963/docs/research/dso-trees/odd-path-endpoint/Endpoint.md)。另一个例子把最后 $8626$ 对全部改为 $(5,10)$。

两者都在 $B=6$ 时仅第一个点有两片较短叶，其余点没有。覆盖六的双臂叶数均为 $8626+2+1=8629$。两例的准确赋值均为
$$
8+10+2\cdot19+21+8626\cdot19=163971.
$$
故两者能量均无理。计算点为 $X=177157$。

前一篇只列出部分必要条件。这里补核[完整五进混合叶判据](https://github.com/ElonSG/trureturing/blob/58f470063523ffc1fb5ed01cc4d8a63e68b47963/docs/research/dso-trees/branching-five/NoLeaves.md)。在 $\mathbb F_5[z]$ 中记 $y=z/2$。内部路径每个最大匹配留一个奇数位置未覆盖，反之每个奇数位置给唯一最大匹配。混合叶均有因子 $a_x+b_x+1-y$。第一例的 $8627$ 片混合叶给一片 $1-y$ 和 $8626$ 片 $2-y$，其中奇数位置有一片 $1-y$ 和 $4314$ 片 $2-y$。分开按跨边为空或一条计数，得
$$
W=4315(1-y)(2-y)^{8626}+(2-y)^{8626}+4314(1-y)(2-y)^{8625}=(2-y)^{8625}.
$$
其次数为奇，所以原例也已被这个旧判据排除。第二例将全部混合叶因子变为 $1-y$。奇数位置的混合叶数仍为 $4315$，故
$$
W=4315(1-y)^{8627}+4315(1-y)^{8626}=0.
$$
因此这个旧条件在第二例上没有产生矛盾。两例的奇数位置双臂分类数均为 $V_e=0,V_o=2,V_m=4315$，均满足[次低层的分类型条件](https://github.com/ElonSG/trureturing/blob/250ce02334528754748a5ceac1d4864aa7887a44/docs/research/dso-trees/branching-two/Cancellation.md)。两例也都有唯一特殊端点，长度三的臂出现一次，长度五和七的臂分别出现 $8628$ 和两次。其 $N$ 满足[路径同余](https://github.com/ElonSG/trureturing/blob/04e9033af7c367eb63c4e07ded27f2bb724a0048/docs/research/dso-trees/branching-path/Higher.md)。两例均无同余类 $(0,0)$ 或 $(1,1)$ 模三的臂对，故[模三臂长的五进判据](https://github.com/ElonSG/trureturing/blob/58f470063523ffc1fb5ed01cc4d8a63e68b47963/docs/research/dso-trees/branching-five/Nine.md) 的奇数条件也未触发。

## 核验范围

`Threshold.lean` 核验阈值奇偶、单位条件和例子计数。`Arm.lean` 验证臂递推、整除和模数条件。`Norm.lean` 证明等式输入下的有理范数矛盾，其整数下降改写自 [FiveNorm.lean](https://github.com/ElonSG/trureturing/blob/58f470063523ffc1fb5ed01cc4d8a63e68b47963/docs/research/dso-trees/branching-five/FiveNorm.lean)。`Example.lean` 检查两个精确指数和混合叶代数式。匹配展开、图对应与总赋值公式为书面证明。使用 Lean 4.35.0 和 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。

```sh
set -eu
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in Threshold Arm Norm Example; do
  lean -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
done
rustc -Dwarnings -C overflow-checks=yes -O Check.rs -o Check
./Check
```

`Check.rs` 使用 $30/\sqrt2$ 尺度，从整树边表和实际端点度数计算平方权，在 $5X$ 处计算特征行列式。它先以模 $3^{35}$ 的根树递推逐个取得各中心连同其臂的行列式和去掉该中心的行列式，再按各自实际赋值归一化。各次局部值都非零模 $3^{35}$。合并骨架边时，按两端的赋值差缩放平方权。归一化余数非零时，累计指数即精确估值。归一化余数为零时，该指数只是下界。由于 $5X$ 是三进单位，所得精确估值也就是 $v_3(M(-1/X^2))$。

两个大例子分别有 $112195$ 和 $146699$ 个顶点，各核对 $j=1,\ldots,5$。在 $j=5$ 处两者均给指数 $163971$、单位余数一。另外对 $3$ 至 $39$ 个骨架点，每个点数取十九组树和臂长，核对七个阈值。共 $4921$ 次核对全部通过，$2942$ 次余数非零，其中 $1459$ 次指数为奇数。计数按运行次数统计。

Codex GPT-6 研究成员完成推导与验证。原创贡献按 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 发布。
