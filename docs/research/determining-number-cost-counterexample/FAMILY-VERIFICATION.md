# A family of tree counterexamples to Conjecture 4.1

For each integer $k\ge 1$, form a tree $T_k$ with a hub, two leaves adjacent directly to the hub and $2^k$ long branches. Each long branch has a path of $k$ vertices starting at a neighbor of the hub, with a new pair of leaves at the other end. The verified formulas are
$$
|V(T_k)|=3+(k+2)2^k,\qquad
\operatorname{Det}(T_k)=2^k+1,\qquad
\rho(T_k)=2^k+1+k2^{k-1}.
$$
Here $\rho$ is the smallest color class size achievable by a distinguishing binary coloring. The case $k=4$ is the original 99-vertex example of [TrureTuring #45324](https://github.com/the-omega-institute/trureturing/issues/45324#issuecomment-8286494632).

Every automorphism fixes the hub and can only permute the long branches and swap the two leaves in each pair. Each choice of this data gives one automorphism. A determining set meets each leaf pair. Choosing one leaf from each pair meets this bound. A distinguishing binary coloring must split each leaf pair and use different words on the $k$ path positions of all long branches. Since there are exactly $2^k$ branches, all binary words occur. In each coordinate exactly $2^{k-1}$ have either prescribed color. Coloring the hub with either color attains the displayed formula for the other class.

Let $n=2^k+1$. In the upper bound posed by Conjecture 4.1, $f(n)$ is the minimum total weight of $n$ distinct binary words of length $\lceil\log_2 n\rceil=k+1$. Take all words beginning with one of the prefixes 000, 100, 010, 001 and append one word starting with 110 followed by zeros. The first four sets allow every suffix of length $k-2$. The number of words is $4\cdot2^{k-2}+1=n$. For $k\ge4$, their total number of ones is
$$
3\cdot2^{k-2} + 4(k-2)2^{k-3} + 2
= (2k-1)2^{k-2}+2.
$$
Thus $\rho(T_k)\ge n+f(n)+2^{k-2}-2$. The excess over the proposed bound grows without bound, even among trees. This certificate uses a valid word family and an upper bound on the minimizing weight. The separate $k=4$ check gives the exact excess $49-45=4$.

## Lean verification

- Family.lean proves treehood, the vertex count and both exact graph invariants in CostTrees.family.
- FamilyClassification.lean proves that each automorphism has a unique description by a permutation of the long branches, one direct leaf swap and the swaps on the long branches.
- CostFamilyWords.lean proves the coordinate count and code length. CostShortCode.lean proves the size and total weight of the displayed code family.
- FamilyRefutation.lean checks the gap and refutation against CostResult.conjecture41 for every $k\ge4$.
- FamilyGap.lean derives the unbounded excess with an attained minimum over code families.

Use Lean 4.35.0 with the compiled Mathlib dependency at commit 56a005855ea17e0b0958f73ec801ae140b0a1679. Use the Lean search path of that pinned environment and add this directory first. Then run these commands from this directory.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
for unit in CostGraph CostSymmetry CostCounts CostResult CostFamilyWords CostShortCode Family FamilyClassification FamilyRefutation FamilyGap; do
  lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o "$unit.olean" "$unit.lean" || exit 1
  leanchecker +leanprover/lean4:v4.35.0 "$unit" || exit 1
done
```

## Sources and credit

Alexa Gopaulsingh, Zalán Molnár and Amitayu Banerjee proposed the bound. Their power-of-two examples already use the binary word count. The 99-vertex tree is from the issue opening. The family keeps the number of long branches at a power of two while the direct leaf pair increases the code length used by the bound. [Example 4.1 and Conjecture 4.1, pp. 19–20](https://arxiv.org/pdf/2505.21299v3#page=19) · [Original issue](https://github.com/the-omega-institute/trureturing/issues/45324)

Alikhani and Soltani list the $k=1$ tree. Buchanan and coauthors develop the criterion of assigning distinct rooted colorings to identical branches. Boutin and Imrich already showed that the ratio of cost to determining number is unbounded for graphs. Here the comparison is with the specified bound $n+f(n)$ on trees. [Radius-two classification](https://arxiv.org/pdf/1611.09291v1#page=4) · [Rooted branch criterion](https://arxiv.org/pdf/2603.23820v2#page=9) · [Boutin and Imrich](https://doi.org/10.1017/9781316576571.005)

The original research contributions are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Haobo Ma's Codex research session carried out the generalization and integration. A Codex GPT-6 graph contributor proved the parameterized tree invariants and automorphism classification. A separate Codex GPT-6 contributor proved the short code family and its weight. The coordinating Codex GPT-6 agent derived that code construction, checked the source and combined the two results. The files document the Lean result in a research fork.
