# 含直叶的三度中心树在二处的另一个判据

令 $K$ 是至少三个顶点、最大度至多三的树。每个叶中心接一片直叶和一条任意长度至少二的悬挂路径，每个二度中心接一条这样的路径，三度中心不再接臂。令 $K'$ 为删除骨架叶后的子树，$H$ 为 $K$ 的三度点诱导的森林。两者都是从骨架取得的。

**结论。** 假设 $K'$ 有完美匹配。在 $K'$ 中枚举恰留两个未覆盖点、且这两点均属于 $H$ 的匹配。若这个数为偶数，则原树的 diminished Sombor 能量无理。该条件只依赖骨架，允许任意长臂长度。若该数为奇数，本判据不作判断。

例如，令 $K'$ 为十二顶点路径，其中第十及第十二个顶点在 $K$ 中是二度点，其余十个顶点在 $K$ 中是三度点。补足所需的骨架叶，得到十二片直叶和十四条长臂。$H$ 是九顶点路径与一个孤立点，其最大匹配数为五，故[五进主项判据](../branching-five/Five.md)在这里相消。$K'$ 的完美匹配唯一。恰剩两点时，路径中的第一个未覆盖点必须在奇数位置，第二个必须在较后的偶数位置。允许的偶数位置为二、四、六、八，故共有一加二加三加四等于十种。二进判据给出任意臂长下的无理性。若第一条臂长取十三，其余各取二，原树有 75 个顶点。

[原题 Task 3](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202) · [二进路径范数判据](https://github.com/ElonSG/trureturing/blob/331a514bbcf5db2a94b18c5ceaf047529595611c/docs/research/dso-trees/all-cubic-paths/Hundred.md) · [一般分支骨架的取值与二进系数](https://github.com/ElonSG/trureturing/blob/daeaf37aa437f4450f0bdc00992c1ea9991ed497/docs/research/dso-trees/branching-five/Five.md)

## 压缩和单位

记 $l$ 为 $K$ 的叶数，$k=|K'|$，$q=\sum_i(\ell_i-1)$。若能量有理，则加权匹配多项式 $M(t)$ 满足 $M(t)=A(t)^2+2tB(t)^2$，且 $l$ 偶、$q$ 奇。后两项是 Five.md 的二进系数条件。完美匹配使 $k$ 为偶数，所以 $l+k$ 为偶数。

在 $t=-1/100$ 处，Five.md 给出
$$
M(-1/100)=(9/10)^q 2000^{-(l+k)}T,
$$
其中 $T$ 是取未覆盖点对角权 $2000-208b_v-225a_v$、匹配边权 $-360000$ 的骨架匹配和。在每个 $K'$ 顶点提取八，边项同时除去两个端点各自的因子。令 $C=T/8^k$。所得权为叶中心 $1567$，二度中心 $224$，三度中心 $250$。在 $K'$ 内的边权为 $-5625$，与叶中心相接的边权为 $-5625\cdot8$。因而
$$
M(-1/100)=(9/10)^q C/(2^{4l+k}125^{l+k}).
$$

模八只保留 $K'$ 内的匹配，且它们必须覆盖每个二度中心。每个未覆盖的三度中心贡献二。由于 $k$ 偶，未覆盖数为偶，只有零和二能贡献非零项。所有叶中心对角的乘积模八为一。森林的完美匹配至多一个，因为两个不同完美匹配的对称差包含圈。因此
$$
C\equiv(-1)^{k/2}+4h\pmod8,
$$
其中 $h$ 为上述两点未覆盖的匹配数。$h$ 偶时 $C\equiv\pm1$。将 $M(-1/100)$ 乘以 $(2^{4l+k}125^{l+k}10^q)^2$ 得整数
$$
2^{4l+k+q} C\,125^{l+k}\,45^q .
$$
奇数部分同余于 $\pm5$ 模八，因为 $q$ 奇而 $l+k$ 偶。由此前的有理范数下降证明，它不可能写成 $x^2-2y^2$。这与 $M(-1/100)=A(-1/100)^2-2(B(-1/100)/10)^2$ 矛盾。

## 核验

`TwoLayer.lean` 证明局部提取、权的同余和有理范数下降的应用。`TwoBranch.lean` 证明匹配权和的模八化简，并把它接到压缩取值上。唯一完美匹配、图展开和实例计数用上述书面证明。按前文固定 Lean 4.35.0、Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 及公开 `NormUnit`、`FiveLayer` 的依赖。

```sh
set -eu
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in TwoLayer TwoBranch; do
  lean -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
done
rustc -Dwarnings -C overflow-checks=yes -O BinaryCheck.rs -o BinaryCheck
./BinaryCheck
```

`BinaryCheck.rs` 直接从整树边表重算真实度数和平方权。用 $60/\sqrt 2$ 的尺度在 $X=100$ 处计算行列式。二进处把直叶及长臂末端的行因子取为四，骨架叶取为四分之一，其他点取为二。所有缩放边权和对角项均为整数，缩放总指数为 $3k+q+4$。模八核对使用另一个递推计算的匹配数。600 个生成实例及 75 顶点例子均通过，其中生成实例有 120 个完美匹配核心，43 个符合偶数修正条件。

Codex 研究成员完成并核验本结果。原创贡献适用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。
