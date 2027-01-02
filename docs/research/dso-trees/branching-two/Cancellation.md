# 无直叶三度中心树的第二个五进层

沿用 [NoLeaves.md](https://github.com/ElonSG/trureturing/blob/daeaf37aa437f4450f0bdc00992c1ea9991ed497/docs/research/dso-trees/branching-five/NoLeaves.md) 的骨架 $H$。它是至少两个顶点的树，最大度不超过三。每个顶点 $x$ 接 $b_x=3-\deg_H x$ 条长臂，每条臂的边数 $\ell$ 至少为二。记 $T$ 为三度顶点的诱导森林，$r=|T|$，$n=|H|$，$k=n-r$，$q=\sum(\ell-1)$。记 $\nu$ 为 $T$ 的最大匹配大小，$N$ 为其最大匹配数。对 $x\notin T$ 定义
$$
n_x=\sum_{t\in T\cap N_H(x)} \#\{M\subseteq E(T-t): M\text{ 是大小为 }\nu\text{ 的匹配}\}.
$$
同一匹配可以贡献多次。令 $U=\sum_{b_x=1}n_x$，$V=\sum_{b_x=2}n_x$。

**判据。** 若 $k$ 为奇数且 $5\mid N$，能量有理必有
$$
N/5+2U+V\equiv0\pmod5.
$$
因此非零余数排除所有臂长。特别地，若 $H$ 无二度点且 $T$ 是 $2m+1$ 个点的路径，能量有理必有 $m+1\equiv15\pmod{25}$。这覆盖 $5\mid N$ 的四个剩余类，也排除所有 $25\mid N$ 的此类路径。剩余类 $15$ 在本判据下仍待判定。

[原题 Task 3](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202) · [森林范数条件](https://github.com/ElonSG/trureturing/blob/5a85714df92c183f71e036db2f9da7be1f0e2e6d/docs/research/dso-trees/spider-norm/SpiderProof.md) · [中心树的精确取值](https://github.com/ElonSG/trureturing/blob/daeaf37aa437f4450f0bdc00992c1ea9991ed497/docs/research/dso-trees/branching-five/Five.md)

## 两层展开

按 $6/\sqrt2$ 缩放，令 $M$ 为平方权的匹配生成多项式。假设能量有理，则 $M(t)=A(t)^2+2tB(t)^2$，其中 $A,B\in\mathbb Q[t]$。由 [NoLeaves.md](https://github.com/ElonSG/trureturing/blob/daeaf37aa437f4450f0bdc00992c1ea9991ed497/docs/research/dso-trees/branching-five/NoLeaves.md) 的二进条件，$q$ 必奇。取 $t=-1/100$，故 $M(t)$ 是有理范数 $a^2-2b^2$。由 [Five.md](https://github.com/ElonSG/trureturing/blob/daeaf37aa437f4450f0bdc00992c1ea9991ed497/docs/research/dso-trees/branching-five/Five.md) 的长臂消去恒等式，
$$
M(-1/100)=(9/10)^q\ 2000^{-n}
\sum_{J}(-360000)^{|J|}\prod_{x\notin V(J)}(2000-208b_x),
$$
其中 $J$ 枚举骨架匹配。写 $d_x=2000-208b_x$。有臂点的 $d_x$ 是五进单位，内部点的 $d_x=5^3\cdot16$，边权因子为 $5^4(-576)$。

设 $J$ 含 $i$ 条内部边、$c$ 条跨边和 $a$ 条两端均带臂的边。其项的估值为
$$
4(i+c+a)+3(r-2i-c)=(3r-2\nu)+2(\nu-i)+c+4a.
$$
除去 $5^{3r-2\nu}$ 后记剩余整数为 $D$。最低层由 $T$ 的全部最大匹配贡献，合计 $CN$，其中
$$
C=(-576)^\nu 16^{r-2\nu}\prod_{x\notin T}d_x.
$$
次低层恰有 $i=\nu,c=1,a=0$。这个跨边从 $T$ 的未覆盖点 $t$ 连向带臂点 $x$。相对 $C$ 的单位倍率为 $-576/(16d_x)$，按 $b_x=1,2$ 分别为 $2,1$ 模五。每个 $x$ 恰能选 $n_x$ 次。其余项均含 $25$，所以
$$
D\equiv C(N+5(2U+V))\pmod{25}.
$$

当 $5\mid N$ 而修正项非零模五时，$v_5(D)=1$。于是
$$
v_5(M(-1/100))=3r-2\nu+1-3n-q=-3k-2\nu+1-q
$$
为奇数。二是模五非平方，非零有理范数的五进赋值必偶，矛盾。

## 奇路径

当 $T=P_{2m+1}$ 时，每个最大匹配恰留一个未覆盖点。这个点须在奇数位置，反之每个奇数位置都给唯一最大匹配，因为去掉它后两段偶路径各有唯一完美匹配。故 $N=m+1$。没有二度点时，两个路径端点各接两个骨架叶，其他路径点各接一个，故 $U=0$，$V=m+3=N+2$。这里取 $m\ge1$，路径的两个端点互异。此时 $k=2m+3$ 为奇数。若 $5\nmid N$，由 [NoLeaves.md](https://github.com/ElonSG/trureturing/blob/daeaf37aa437f4450f0bdc00992c1ea9991ed497/docs/research/dso-trees/branching-five/NoLeaves.md) 已排除。若 $5\mid N$，必要条件 $N/5+N+2\equiv0\pmod5$ 等价于 $N\equiv15\pmod{25}$。

例如 $P_9$ 给出 $N=5,V=7$，修正项为 $8$。此时有 11 个骨架叶，每个接两条任意长臂，故原树有 20 个三度中心。

## 泛参数的附加条件

保留 $k$ 奇与 $5\mid N$，取 $Y=25u$，$t=-1/Y$，改用 $\mathbb Q(u)$ 上的五进 Gauss 赋值。对长臂用 [NoLeaves.md](https://github.com/ElonSG/trureturing/blob/daeaf37aa437f4450f0bdc00992c1ea9991ed497/docs/research/dso-trees/branching-five/NoLeaves.md) 的臂比递推。模五有 $r_2=-u/2$，$r_3=2/9$，两步递推回到原值。各臂因子的赋值仍为 $1-\ell$。令
$$
d'_x=125D_x\bmod5,\qquad E=(-9/u)\bmod5=1/u.
$$
单偶、单奇、双偶、双奇和混合五类带臂点的 $d'_x$ 分别为 $2,3/u,4,1/u,2(u-1)/u$，均非零。令对应的 $n_x$ 合计为 $U_e,U_o,V_e,V_o,V_m$。剥去各臂因子、带臂点对角因子及内部边的最大层，所得归一化和为
$$
N+5\sum_{x\notin T}n_x\frac{-9/u}{125D_x}\pmod{25}.
$$
这里面沿用同一匹配分类，跨边恰多一个五因子。若
$$
N/5+2U_o+V_o+(3U_e+4V_e)/u+3V_m/(u-1)
$$
非零，则整树赋值为 $-q-3k-2\nu+1$，是奇数。因 $2/u$ 在 $\mathbb F_5(u)$ 中不是平方，范数 $A^2-(2/u)(B/5)^2$ 的两个非零项不能在同一最低赋值处抵消，故赋值必偶。分式恒零时，依次从 $u=0,1$ 的极点和常数项读出必要条件
$$
3U_e+4V_e=0,\qquad V_m=0,\qquad N/5+2U_o+V_o=0\qquad\text{于 }\mathbb F_5.
$$
在 $u=4$ 取值即得第一个判据。无二度点且 $N\equiv15\pmod{25}$ 的奇路径仍须满足 $V_e\equiv V_m\equiv0$ 及 $V_o\equiv2\pmod5$。

## 核验

`Cancel.lean` 证明两层分类、端点倍率、次低层非零时的范数矛盾及奇路径剩余类。其输入含上述精确取值和模二十五恒等式。Reduction.lean 核验泛参数的臂比、倍率和分式系数。匹配计数、图展开及 Gauss 赋值为书面证明。复用 [FiveNorm.lean](https://github.com/ElonSG/trureturing/blob/daeaf37aa437f4450f0bdc00992c1ea9991ed497/docs/research/dso-trees/branching-five/FiveNorm.lean) 和 [FiveEval.lean](https://github.com/ElonSG/trureturing/blob/daeaf37aa437f4450f0bdc00992c1ea9991ed497/docs/research/dso-trees/branching-five/FiveEval.lean) 的有理范数下降与分母清除。使用 Lean 4.35.0 和 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。

```sh
set -eu
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in FiveNorm Cancel Reduction; do
  lean -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
done
rustc -Dwarnings -C overflow-checks=yes -O CancellationCheck.rs -o Check
./Check
```

`CancellationCheck.rs` 独立从边表计算实际度数及平方权，在 $30/\sqrt2$ 尺度取 $X=50$。为控制模数，给带臂中心指数 $-1$，末端叶指数 $2$，其余顶点指数 $1$。将对角除以相应的五次幂，边平方权除以两端指数之和对应的五次幂，所有输入仍是整数。指数总和为 $v-2k+n+2$，其中 $v=2n+q+2$ 为原树顶点数。故归一化行列式为
$$
5^{r-2\nu}2^{v-q}9^q16^{-n}D.
$$
程序通过根树递推独立核验 $D$ 模二十五，另用最大匹配动态规划重算 $N,n_x$。993 次核验全部通过，其中 172 次满足 $5\mid N$，66 次同时满足 $q,k$ 奇且修正项非零。奇路径样本取 $1\le m\le99$，每条路径七组臂长，另取 300 个通过确定性规则生成的骨架与臂长。计数按运行次数统计。

Codex 研究成员完成并核验本结果。原创贡献适用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。
