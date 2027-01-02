# 无直叶奇路径骨架的进一步同余限制

沿用 [无直叶三度骨架](https://github.com/ElonSG/trureturing/blob/daeaf37aa437f4450f0bdc00992c1ea9991ed497/docs/research/dso-trees/branching-five/NoLeaves.md) 的记号。假设骨架 $H$ 没有二度点，内部三度点诱导图 $T$ 是有 $2N-1$ 个顶点的路径，$N\ge2$。每个骨架叶接两条长度至少二的悬挂路径。最大匹配恰留一个未覆盖点。位置必须为奇数，而且每个奇数位置对应唯一最大匹配，故最大匹配数为 $N$。

**结论。** 若 $5\mid N$ 且能量有理，必有 $N\equiv2140\pmod{2175}$。若 $N\equiv7\pmod9$，另须 $N\equiv41290\pmod{123975}$ 与 $N\equiv16\pmod{27}$。若还满足 $N\equiv90\pmod{125}$，则必须有 $N\equiv90\pmod{625}$。剩余的无限个 $N$ 以及一般树仍待判定。

[原题 Task 3](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202) 询问每一棵含至少一边的树是否有无理的 diminished Sombor 能量。以下是其特定子族的必要条件。

## 精确消元

令 $M$ 为 $6/\sqrt2$ 尺度的平方权匹配多项式，$q=\sum(\ell-1)$，$k=2N+1$，$j=2N-3$。按 [长臂精确取值](https://github.com/ElonSG/trureturing/blob/daeaf37aa437f4450f0bdc00992c1ea9991ed497/docs/research/dso-trees/branching-five/Five.md) 在 $t=-1/100$ 消去所有长臂。它们总给因子 $(9/10)^q$。每个骨架叶的对角值为 $D=1-2(13/125)=99/125$，骨架每条边给选中因子 $-9/100$。

再消去每个骨架叶。每消去一叶给整个和因子 $D$，并对其邻点的对角值减去 $(9/100)/D=5/44$。理由是选中该边时，叶的对角值 $D$ 由该边因子取代。$T$ 的两个端点各相邻两个骨架叶，内部点各相邻一个。所以消元后的端点对角值为 $34/44$，内部对角值为 $39/44$。

将两个端点各乘 $110$，所有其他路径点各乘 $220/3$。边负因子随两端乘积缩放，整数对角端点为 $85$、内部为 $65$，整数平方边权端边为 $726$、内边为 $484$，故
$$
M(-1/100)=(9/10)^q(99/125)^k(3/220)^j\,\frac{f_N}{110^2},
$$
其中 $f_N$ 为该整数路径的加权匹配行列式。具体地，
$$
C=\begin{pmatrix}65&-484\\1&0\end{pmatrix},\qquad
f_N=(85,-726)C^{2N-4}\binom{4799}{85}.
$$
起始列对应一个端点及第一个内部点，$4799=65\cdot85-726$。每加入一个内部点用 $C$ 递推，最后一对系数加入另一端点。以上公式适用于 $N=2$，此时内部点只有一个。

## 估值与同余

由[森林范数必要条件](https://github.com/ElonSG/trureturing/blob/5a85714df92c183f71e036db2f9da7be1f0e2e6d/docs/research/dso-trees/spider-norm/SpiderProof.md)，若能量有理，$M(-1/100)$ 是有理范数 $a^2-2b^2$。在 $p=3,5,19,29$，二均非平方。若范数非零，其赋值必偶，因为赋值相等的两项的单位余数不能相消。若某一次推理须用 $v_p(f_N)$ 确定为某个有限奇数或偶数，对应的模数条件已保证 $f_N\ne0$，故允许范数为零的情形也不会遗漏。

- 在三处，外部因子的赋值为 $2q+2k+j$，为奇数。因此 $f_N$ 必被三整除。若 $f_N$ 被九整除，也必须被二十七整除。
- 在十九和二十九处，外部因子均为单位。因此若 $f_N$ 被该素数整除，也必须被其平方整除。
- 在五处，外部因子的赋值为 $-q-3k-j-2=-q-8N-2$。由二进条件，能量有理必有 $q$ 奇。故 $25\mid f_N$ 时须 $125\mid f_N$。同理，$625\mid f_N$ 时必须有 $3125\mid f_N$，否则总赋值为奇。

将一段完整周期的矩阵幂约化为单位标量乘单位矩阵。表中最后一列由每个周期内的有限枚举得出，表示 $f_N$ 为零的同余类。任何 $N\ge2$ 都可减到 $2\le N\le d+1$ 的对应代表。

| 模数 | $d$ | $C^{2d}$ 的标量 | $f_N=0$ |
|---:|---:|---:|:---|
| 3 | 3 | 1 | $N\equiv1\pmod 3$ |
| 9 | 9 | 1 | $N\equiv7\pmod 9$ |
| 27 | 27 | 1 | $N\equiv16\pmod{27}$ |
| 19 | 9 | 1 | $N\equiv7\pmod 9$ |
| 361 | 171 | 1 | $N\equiv79\pmod{171}$ |
| 29 | 3 | 25 | $N\equiv1\pmod 3$ |
| 841 | 87 | 605 | $N\equiv52\pmod{87}$ |
| 25 | 5 | 1 | $N\equiv0\pmod5$ |
| 125 | 25 | 1 | $N\equiv15\pmod{25}$ |
| 625 | 125 | 1 | $N\equiv90\pmod{125}$ |
| 3125 | 625 | 1 | $N\equiv90\pmod{625}$ |

首先 $3\mid f_N$，故 $N\equiv1\pmod3$。因此 $29\mid f_N$，必须 $841\mid f_N$，即 $N\equiv52\pmod{87}$。此处专门讨论 $5\mid N$。由模二十五与模一百二十五两行可得 $N\equiv15\pmod{25}$，与模八十七条件合并，得到 $N\equiv2140\pmod{2175}$。这里 $25$ 与 $87$ 互素。

若 $N\equiv7\pmod9$，则 $9\mid f_N$，所以 $N\equiv16\pmod{27}$。同时 $19\mid f_N$，所以 $N\equiv79\pmod{171}$。合并得 $N\equiv41290\pmod{123975}$，还须满足模二十七条件。模五的额外结论直接来自最后两行。

## 核验

`Higher.lean` 验证矩阵幂的周期和各有限余数表。`Coeff.lean` 核验对角、边权和初值的精确算术，并在上述整除条件下证明同余结论。图匹配变换和赋值推理为书面证明。使用 Lean 4.35.0 和 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。

```sh
set -eu
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in Higher Coeff; do
  lean -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
done
rustc -Dwarnings -C overflow-checks=yes -O Check.rs -o Check
./Check
```

`Check.rs` 在 $30/\sqrt2$ 尺度从整树边表计算真实度数及平方边权，对 $X=50$ 的特征多项式作根树递推。在合并主路径之前，分别提取每个双臂叶子树的 $p$ 次幂，再从路径内部点提取 $3$，或从全部路径点提取 $5$。所得总提取指数与 $50^v M(-1/100)$ 上式一致，$v$ 为整树顶点数。用去掉相应素因子的单位核对右侧，包括独立计算的 $f_N$。对 $N=2,\ldots,100,115,132,2140,41290$ 各取三组臂长，每组取模 $27,3125,361,841$，共 1236 次核验全部通过。

Codex 研究成员完成并核验本结果。原创贡献适用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。
