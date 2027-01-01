# Kalarkop–Kaemawichanurat Conjecture 1

Research checkpoint from the prospective work registered in [trureturing #46003](https://github.com/the-omega-institute/trureturing/issues/46003). The proposed 13-vertex graph and the closed-neighborhood argument came from the GPT Pro contribution credited in that issue. This checkpoint implements the source model and independently verifies the proposed construction.

## Source and model

The fixed source is David Ashok Kalarkop and Pawaton Kaemawichanurat, *On irredundance coloring and irredundance compelling coloring of graphs*, arXiv:2311.06161v2, submitted 29 November 2023. Conjecture 1 is printed on p. 21:

> Any IRC-colorable graph \(G\) admits an IRC-coloring using \(\chi(G)\) number of colors.

Pages 1–2 give the finite simple undirected connected graph conventions, proper coloring, closed neighborhoods, private neighbors, irredundance and rainbow committees. Definition 2, p. 5, defines IRC coloring. A color in the model means a used color, so the proper map into \(\operatorname{Fin}(k)\) is surjective. A rainbow committee has exactly one vertex of each of those colors. The proof represents an irredundant committee by the existence, for every selected vertex \(v\), of a vertex in \(N[v]\) absent from \(N[u]\) for each other selected \(u\). This is the source's closed-neighborhood definition, including the case in which \(v\) itself is its private neighbor. Mathlib provides undirected loopless `SimpleGraph`, `Connected`, `Coloring` and the minimum `chromaticNumber`. [Source definitions](https://arxiv.org/pdf/2311.06161v2#page=1) · [Definition 2](https://arxiv.org/pdf/2311.06161v2#page=5) · [Conjecture 1](https://arxiv.org/pdf/2311.06161v2#page=21)

The source uses finite connected graphs. The Lean proposition `KalarkopIRC.claim` quantifies over any type in `Type` equipped with a `Fintype` and any connected `SimpleGraph` on it. Every finite abstract graph can be represented by labels in such a type. The antecedent requires some proper IRC coloring. The conclusion requires a proper IRC coloring whose number of colors is the ordinary chromatic number. The resulting negation is `KalarkopIRC.result : ¬ claim`. [Lean source](KalarkopIRC.lean)

## Witness and verification

Use the four parts \(X=\{0,1,2,3\}\), \(A=\{4,5,6\}\), \(B=\{7,8,9\}\), and \(C=\{10,11,12\}\). Start with the complete bipartite graphs \(X\)–\(A\) and \(B\)–\(C\). Add exactly \(4\!-\!7,4\!-\!10,0\!-\!7,1\!-\!10\), as in the registered proposal.

- The paths from vertex 0 show connectedness. The triangle on \(\{4,7,10\}\) gives three as a lower bound for the chromatic number. The proper coloring, in vertex order 0 through 12, is \(2,1,1,1,0,0,0,1,1,1,2,2,2\).
- Giving each part one color is IRC. Each part has two vertices with no added incident edge. For a committee vertex \(u\), choose such a vertex in the opposite part that differs from that part's committee representative. Its closed neighborhood contains \(u\) and misses every other member of the committee.
- For every IRC coloring, fix a vertex \(u\) in a part that has no added incident edge. If another vertex \(v\) in that part were colored differently, any opposite-part vertex \(t\) would give three pairwise distinct colors on \(u,v,t\). Surjectivity extends them to a rainbow committee. Every element of \(N[u]\) belongs to \(N[v]\cup N[t]\), so \(u\) has no private neighbor in this committee. Thus each original part is monochromatic in every IRC coloring. There is an edge between each pair of parts, which requires at least four colors.

The independent shell replay checks all 25 edges and paths, the proper three-coloring, the triangle, all 108 rainbow committees for the part coloring, nine distinct same-part neighborhood obstructions, and all six cross-part color inequalities. [Replay](ReplayIRC.sh) · [Output](irc-replay.log)

## Reproduce

Use the pinned Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. Use the corresponding Mathlib build products on LEAN_PATH. The exact compiler and kernel-check commands are:

```sh
set -eu
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o KalarkopIRC.olean KalarkopIRC.lean
leanchecker +leanprover/lean4:v4.35.0 KalarkopIRC
sh ReplayIRC.sh
```

The verification log records the compiler and independent kernel checker exits. Axiom reports are included. The probe followed the locally recorded start and the registered 35-minute limit, using at most one compiler invocation at a time. Repository admission and review are pending. The journal edition and the sole located citing work were checked in metadata only, so publication priority remains undetermined. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/46003) · [Verification log](IRCVerification.log)

The Codex (GPT-6) team formalized and verified the registered construction on behalf of Haobo Ma. The original Lean proof and reproduction material in this checkpoint are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
