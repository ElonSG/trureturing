# 多中心树最短长臂的三进障碍

这里的树有限、简单、连通且至少有一条边。给定一条边端点度数 $d,e$，其 diminished Sombor 矩阵元为 $\sqrt{d^2+e^2}/(d+e)$。问题是每棵这样的树的能量是否都无理。本文证明以下三个子类的无理性。

1. 从度至少三的中心到叶的悬挂路径称为臂。臂长按边数计算，内部顶点度数都为二。长度一称直叶，长度至少二称长臂。设全树恰有一条最短长臂，且该臂的中心度数为三的倍数。若除长臂末边外，每条边的两端度数约去公因数后的和都不被三整除，则能量无理。
2. 允许多个最短长臂，要求它们分别来自不同的三度中心，并且这些中心组成奇数阶独立集。沿用第一项的边条件，能量仍无理。
3. 在第二项中取消独立集条件，令 $H$ 为所有最短长臂所在中心的诱导图。只要 $\det(I-A_H)$ 不被三整除，结论不变。这里 $A_H$ 是普通无权邻接矩阵。

这三个结论都适用于有任意多中心的次三度树。第三项中若 $H$ 是路径，令 $c_r=\det(I-A_{P_r})$，有 $c_0=c_1=1$、$c_r=c_{r-1}-c_{r-2}$。故其周期为六，依次为 $1,1,0,-1,-1,0$。所以奇数阶且阶数不等于二模三的路径均满足第三项。任意这样的路径都可作为中心骨架，给每个顶点接一条长度二的臂，再给两端各补一个直叶，即得任意大的例子。

[原始问题 Task 3](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202) · [矩阵定义](https://arxiv.org/pdf/2508.06531v1#page=2)

## 精确骨架展开

将矩阵按 $6/\sqrt2$ 缩放。边的平方权为 $W(d,e)=18(d^2+e^2)/(d+e)^2$。每条长臂的内部和末边平方权分别为 $9$ 与 $10$。中心度数 $d$ 时，直叶和长臂首边平方权为
$$
U_d=18(d^2+1)/(d+1)^2,\qquad C_d=18(d^2+4)/(d+2)^2.
$$
删去全部臂的非中心顶点，余下的骨架记作 $K$。它可含度二的中间顶点。对每个骨架顶点 $x$，设 $r_x$ 是其直叶数，$s_x$ 是其长臂长度减一组成的列表。未接臂时二者为空。取 $n=\min_x\min s_x$，忽略空列表。令 $S$ 为含 $n$ 的顶点集合。假定每个标记顶点 $x\in S$ 只含一个 $n$，表中其余值都更大。

取 $z=1$ 或 $4$，置
$$
v=1-9^nz,\quad \lambda=9v,\quad Y=(1+\lambda)^2/v.
$$
于是 $Y$ 的分子、分母均为一模九，故为三进单位。对 $b\ge n$，定义
$$
f_b= z+9^{b-n}v^b(v-\lambda^2),\qquad
t_b=\frac{9}{9^n}\bigl(9^nz+\lambda^{b-1}(v-\lambda^2)\bigr).
$$
这些数是整数，且与 `Lift.f n z b`、`Lift.tail n z b` 一致。记
$$
S_x=\prod_{b\in s_x} f_b,\qquad T_x=\sum_{b\in s_x}t_b\prod_{c\in s_x\setminus\{b\}}f_c.
$$
这里按列表位置求和，删去特定位置，允许较长臂重复。两者正是 `Lift.pair n z s_x`。由路径递推 $p_0=1,p_1=X,p_2=X^2-10,p_j=Xp_{j-1}-9p_{j-2}$，在 $X^2=Y$ 时
$$
\frac{p_{b+1}(X)}{X^{b+1}}=\frac{9^n f_b}{(1-\lambda)(1+\lambda)^{b+1}},\qquad
\frac{p_b(X)}{X^b}=\frac{9^n t_b}{9(1-\lambda)(1+\lambda)^b}.
$$
这由两个几何项 $1$ 与 $\lambda^b$ 的递推直接验证。于是骨架顶点 $x$ 既未被骨架匹配边覆盖时，其局部贡献为
$$
D_x=(1-r_xU_d/Y)S_x-\frac{C_d v}{9(1+\lambda)}T_x.
$$
第一项对应不选长臂首边，第二项对应选择一条长臂首边。被骨架匹配边覆盖时，中心不能再选任何臂的首边，故局部贡献只有 $S_x$。设 $\mathcal M(K)$ 为全部骨架匹配，$V(M)$ 为其端点集。将整树特征多项式除以 $X^{|V|}$，每条选中边贡献 $-W/Y$。因此
$$
\frac{\chi(X)}{X^{|V|}}=
\left(\prod_{x}\prod_{b\in s_x}\frac{9^n}{(1-\lambda)(1+\lambda)^{b+1}}\right)
\sum_{M\in\mathcal M(K)}
\prod_{x\notin V(M)}D_x\,
\prod_{xy\in M}\left(-\frac{W(d_x,d_y)}Y S_x S_y\right).
$$
特别地，每条匹配边必须保留其两端未选首边的长臂因子 $S_xS_y$。这是代码中的 `armFactors`。

## 清分母及局部余数

取正整数 $s$ 使 $D=6s$ 的平方权全为整数，记对应的约化匹配多项式为 $P$，次数 $m$。若原能量有理，由森林范数定理及平方代换，$Q(Y)=P(s^2Y)$ 满足
$$
Q(Y)=Y^{m\bmod2}G(Y)^2-2Y^{(m+1)\bmod2}B(Y)^2,
\qquad G,B\in\mathbb Z[Y].
$$
在上述 $Y$ 处，若取值非零，其三进赋值必偶。这是 `Lift.evaluation` 的内容。另一方面 $Q(Y)=(s^2Y)^m\chi(X)/X^{|V|}$，外部非单位因子只有 $s^{2m}$ 和每个长臂的 $9^n$，均具有偶数赋值。令 $u=v_3(s)$，$N$ 为长臂总数，则这部分可取 $9^{K_0}$，其中 $K_0=um+nN$。

由假设，骨架边平方权与有直叶时的 $U_d$ 都是九的倍数乘以三进单位，且长臂的 $C_d/9$ 可在三进整数环中取值。没有直叶或长臂时将相应项置零。选共同正分母 $L$，清掉全部局部系数分母，且 $L\equiv1\pmod9$。可先取分母乘积，再乘一个逆元代表。于是
$$
a_x=L(1-r_xU_d/Y),\qquad b_x=L C_d v/[9(1+\lambda)],\qquad
w_{xy}=-L^2 W(d_x,d_y)S_xS_y/Y
$$
全为整数。骨架项统一乘 $L^{|K|}$，因为匹配边覆盖恰好两个顶点。外部单位为
$$
F= (s/3^u)^{2m}Y^m\prod_{x,b\in s_x}[(1-\lambda)(1+\lambda)^{b+1}]^{-1}.
$$
写 $F=f_1/f_2$ 为既约分数。取 $J=f_2 L^{|K|}$、$U=f_1$，二者皆不被三整除，得到
$$
JQ(Y)=9^{K_0}U\left(\prod_x(a_xS_x-b_xT_x)+\sum_{M\ne\emptyset}\prod_{x\notin V(M)}(a_xS_x-b_xT_x)\prod_{e\in M}w_e\right).
$$
这正是 Lean 中的精确等式，外部单位 $U$ 不改变剩余赋值。

## 判据

对于非标记点，$S_x\equiv z^{|s_x|}$ 且 $T_x\equiv0$ 模九。对标记点，$S_x\equiv(1+z)z^{|s_x|-1}$，$T_x\equiv z^{|s_x|-1}$。此外 $a_x\equiv1$，$b_x\equiv2(d^2+4)/(d+2)^2$ 模九。若 $d=0,3,6$ 模九，后者分别为 $2,5,8$。唯一最短臂情形分别取 $z=4,1,1$，便能让该处局部因子恰好含一个三。其他点都为单位，非空骨架匹配一律含九。故取值有奇数赋值。

若所有标记点都是三度，取 $z=1$。每个标记点局部项为六模九，因此除以三后为 $-1$ 模三。每个非标记点局部项为一模九。若标记点独立，每条匹配边只能消去至多一个标记点，且贡献一个九，故非空匹配项的赋值都至少为 $|S|+1$。空项赋值恰为 $|S|$，为奇数。

一般情况下，除去 $3^{|S|}$ 后，含有非标记端点的匹配项全部为零模三。若一条边两端都是标记点，则其原平方权为 $9$，两端的 $S_x$ 各为二模九，故 $w_{xy}/9\equiv-1\pmod3$。于是剩余值模三为
$$
(-1)^{|S|}\sum_{M\in\mathcal M(H)}(-1)^{|M|}=(-1)^{|S|}\det(I-A_H).
$$
若它非零，结论成立。这里 $H$ 是森林，故最后一个等式仍由置换展开得到。

## Lean 与独立核验

`CoreThree.lean` 证明独立集的赋值。 `BranchLift.lean` 处理标记点和非标记点的长臂残数。 `BranchNorm.lean` 接入谱范数引理。 `BranchData.lean` 用实际度数的交叉相乘式推导模九条件。 `Adjacent.lean` 与 `AdjacentCubic.lean` 处理相邻标记点。精确图匹配展开由上文的数学推导给出，Lean 以 `exact_value` 为假设。各文件依次严格编译，复放通过。

在 Lean 4.35.0 和 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 环境下，挂载已有的 `MixedLift` 及其传递依赖。运行

```sh
set -eu
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in CoreThree BranchLift BranchNorm BranchData Adjacent AdjacentCubic; do
  lean -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
done
```

两个 Rust 程序按实际度数独立计算整树匹配和，均开启溢出检查。样本分别为 167 个独立三度中心和 24 个唯一最短臂，另有 17 个相邻标记中心路径。均得到预计的奇赋值。

```sh
rustc --edition 2021 -D warnings -C overflow-checks=yes -O TestCore.rs -o TestCore
./TestCore
rustc --edition 2021 -D warnings -C overflow-checks=yes -O TestAdjacent.rs -o TestAdjacent
./TestAdjacent
```

[森林范数条件](https://github.com/ElonSG/trureturing/blob/5a85714df92c183f71e036db2f9da7be1f0e2e6d/docs/research/dso-trees/spider-norm/SpiderProof.md) · [长臂递推](https://github.com/ElonSG/trureturing/blob/f9585c9bc3fa61e3fd4486c2b2ca7126e75eb54a/docs/research/dso-trees/all-long-arms/Lift.md) · [平方代换](https://github.com/ElonSG/trureturing/blob/8f637a2fe96b48637662782df94448a9a04b3dd9/docs/research/dso-trees/three-long-arms/MixedLift.lean#L297-L318)

本目录的证明、Lean 证书与独立计算由 Codex 研究团队完成和复核。原创贡献采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可。
