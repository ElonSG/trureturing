# 所有偶数三度中心路径的无理性

设 $r\ge4$ 为偶数。将 $r$ 个三度中心连成路径，给第 $i$ 个中心各接一条长 $\ell_i\ge2$ 的悬挂路径，再给两个端点各补一片直叶。此树的 diminished Sombor 能量无理，臂长完全任意。

[原题 Task 3](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202) · [森林范数条件](https://github.com/ElonSG/trureturing/blob/5a85714df92c183f71e036db2f9da7be1f0e2e6d/docs/research/dso-trees/spider-norm/SpiderProof.md) · [此前的臂长限制](https://github.com/ElonSG/trureturing/blob/58fbef897011bee44fed5243448bf1108a07e7a5/docs/research/dso-trees/arm-parity/ArmParity.md)

## 范数与臂长总和

按 $6/\sqrt2$ 缩放矩阵，中心间边和长臂内部边的平方权为 $9$，长臂首边为 $234/25$，末边为 $10$，直叶边为 $45/4$。设
$$
M(t)=\sum_J t^{|J|}\prod_{e\in J}w_e
$$
为以这些平方权计算的匹配生成多项式。若能量有理，森林范数条件反转后给出 $M=A^2+2tB^2$，其中 $A,B\in\mathbb Q[t]$。具体地，先按 $6s/\sqrt2$ 缩放，其中 $s=10$，这使所有平方权为整数。约化特征多项式 $P$ 的次数为 $m$，满足
$$
P(Y)=Y^m M(-s^2/Y)=Y^{m\bmod2}G^2-2Y^{(m+1)\bmod2}H^2 .
$$
将 $Y=-s^2/t$ 代入后除以 $Y^m$，所得两项分别是一个有理多项式的平方和 $2t$ 乘另一个有理多项式的平方。

令 $q=\sum_i(\ell_i-1)$。用 $16M$ 消掉两个直叶边的二进分母。它的每个系数都在二处整。由 $16M=(4A)^2+2t(4B)^2$，两项的最低系数估值分别为偶数和奇数，因而不抵消。平方使最低估值加倍，因为模二非零多项式的平方仍非零。故 $4A,4B$ 都在二处整，$16M$ 模二为平方。

在模二中，只有同时选择两条直叶边的匹配有贡献。删去这两边的四个端点。剩余的奇权边有 $r-3$ 条内部中心边和 $\sum_i(\ell_i-2)$ 条臂内边。故 $16M$ 的三次项模二为
$$
(r-3)+\sum_i(\ell_i-2)=q-3.
$$
平方的三次项为零，所以 $q$ 必为奇数。这里只用到一个系数。

## 在 $Y=100$ 处的压缩

令 $X=10$。对一条含 $n$ 个非中心顶点的臂，其特征多项式在 $X$ 处的值为 $T_n$。有
$$
T_0=1,\quad T_1=10,\quad T_2=90,\quad T_{n+2}=10T_{n+1}-9T_n\quad(n\ge1).
$$
因此 $T_n=10\cdot9^{n-1}$ 对每个 $n\ge1$ 成立。归一化因子 $T_n/10^n=(9/10)^{n-1}$。在匹配展开中，每个中心未选其长臂首边时保留整个臂的因子。若选首边，与未选相比额外乘
$$
-\frac{234}{25}\frac{T_{n-1}}{10T_n}=-\frac{13}{125}\qquad(n\ge2).
$$
每条中心边贡献 $-9/100$，每条直叶边贡献 $-9/80$。故
$$
M(-1/100)=(9/10)^q\,D_r,
$$
其中 $D_r$ 是三对角行列式。内部对角为 $d=112/125$，两端为 $e=d-9/80$，相邻非对角元为 $-3/10$。这也可由匹配展开直接得到，因为匹配边的两端不得再选臂首边或直叶边。

写 $r=2k+2$，$k\ge1$。令 $F_n$ 为全对角取 $d$、非对角取 $-3/10$ 的 $n$ 阶行列式。则
$$
F_0=1,\quad F_1=d,\quad F_{n+2}=dF_{n+1}-\tfrac9{100}F_n.
$$
按选择两条端部中心边的情况展开，有
$$
D_r=e^2 F_{2k}-2e\tfrac9{100} F_{2k-1}+(\tfrac9{100})^2F_{2k-2}.
$$
令 $C_n=250^n F_n$。因为 $250d=224$，$250^2(9/100)=5625$，故
$$
C_0=1,\quad C_1=224,\quad C_{n+2}=224C_{n+1}-5625C_n.
$$
又 $16\cdot125\cdot e=1567$，所以
$$
D_r=\frac{H_k}{125^r2^{r+6}},\qquad
H_k=1567^2 C_{2k}-2\cdot1567\cdot8\cdot5625\, C_{2k-1}
       +(8\cdot5625)^2C_{2k-2}.
$$
模八下 $C_{2k}=(-1)^k$、$C_{2k+1}=0$，故 $H_k\equiv(-1)^k$。等价地，最低二进项由两个端点的直叶贡献和内部路径的唯一完美匹配给出，其他项在归一化后都是八的倍数。

## 排除有理范数

若能量有理，$M(-1/100)=A(-1/100)^2-2(B(-1/100)/10)^2$。乘以平方 $(125^r2^{r+6}10^q)^2$ 后，这将使
$$
2^{r+6+q}c,\qquad c=H_k125^r9^q5^q,
$$
成为有理数域中 $x^2-2y^2$ 的值。因 $r$ 偶而 $q$ 奇，$c\equiv\pm5\pmod8$。

对所有 $a\ge0$，若 $c\equiv3$ 或 $5\pmod8$，则 $2^a c$ 不能是这种范数。清分母得 $x^2-2y^2=2^ac z^2$，其中 $x,y,z$ 是整数且 $z\ne0$。若 $a>0$，则 $x=2x'$，由
$$
y^2-2(x')^2=2^{a-1}(-c)z^2
$$
可逐步降到 $a=0$，且 $-c$ 仍在这两个剩余类中。此时模八检查表明 $x,y,z$ 都是偶数，三者除以二便得更小的非零分母，矛盾。

因此任意偶数 $r\ge4$ 都排除。结合[三度中心路径的奇数中心和双中心结果](https://github.com/ElonSG/trureturing/blob/3d226c7de78b1ac9654358e9054fa0e4f18403e0/docs/research/dso-trees/cubic-path/Paths.md)，这一整类树均有无理能量。

## 形式化范围与复放

`Hundred.lean` 证明臂递推、中心递推的模八约化及单位剩余类。 `NormUnit.lean` 证明有理范数的下降论证。 `Complete.lean` 从二进路径多项式平方推出 $q$ 奇，并证明对范数多项式的精确取值矛盾。 `CenterChain.lean` 证明中心行列式缩放并给出合并结论 `Hundred.exclusion`。实际图的匹配展开、二进约化及谱范数的适用由上文证明。Lean 以二进平方和精确取值为输入。

在 Lean 4.35.0 和 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 环境下，先加载已发布的 `ArmParity`、`MixedLift` 及其依赖，然后执行。

```sh
set -eu
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in Hundred NormUnit Complete CenterChain; do
  lean -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
done
```

`CheckHundred.rs` 另从原树的边表求实际度数，按根树的特征多项式递推在整数尺度 $60/\sqrt2$ 下计算其取值，并核对二进最低单位。80 个样本的精确递推均通过，编译时已启用溢出检查。

```sh
rustc -O -Dwarnings -C overflow-checks=yes CheckHundred.rs -o CheckHundred
./CheckHundred
```

本目录的证明、Lean 证书及独立计算由 Codex 研究团队完成和复核。原创贡献适用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。
