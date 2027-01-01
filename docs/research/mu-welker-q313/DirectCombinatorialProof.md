# A direct combinatorial proof of Mu–Welker Corollary 3.12

Research note, 1 January 2027. Lili Mu and Volkmar Welker, *Simplicial Complexes of Antichains in Root Posets and Related Combinatorics of Dyck Paths*, arXiv:2609.14054v1, Corollary 3.12 and Question 3.13, p. 13. The source proves the corollary using the two-variable polynomial transform. The proof below uses only operations on classical Dyck words and finite subsets of their valleys. The idea of partitioning paths by containing facets comes from the companion rational interval proof. [Source](https://arxiv.org/pdf/2609.14054v1#page=13) · [Rational interval argument](https://github.com/the-omega-institute/trureturing/issues/8361#issuecomment-8282896132)

Fix a classical semilength \(n\geq 1\) and indices \(0\leq j\leq i\leq n-1\). Let \(A_{i,k}\) count Dyck words \(w\) with \(k\) valleys and \(\mu(w)=i\), using the peak statistic of p. 9. Let \(B_{i,k}\) count \(UUDD\)-avoiding words \(F\) with \(i\) valleys and \(i-k\) successive valleys, as defined on p. 11. A valley \((x,y)\) is successive when \((x-2,y)\) is a valley or the origin. Let \(N(F)\) be the set of nonsuccessive valleys. Thus \(B_{i,k}\) has \(|N(F)|=k\). [Definitions](https://arxiv.org/pdf/2609.14054v1#page=9)

The two statements of Corollary 3.12, in source order, are
\[
B_{i,j}=\sum_{k=0}^{j}(-1)^{j-k}\binom{i-k}{j-k}A_{i,k},
\qquad
A_{i,j}=\sum_{k=0}^{j}\binom{i-k}{i-j}B_{i,k}.
\]

## Completion and collapse

Divide a word \(w\) at every valley, with both endpoints included. Each resulting block is \(U^uD^d\) with \(u,d\geq 1\). For \(m=\min(u,d)\), replace the block by
\[
  (UD)^{m-1}U^{u-m+1}D^{d-m+1}.
\]
Each \(UD\) returns to the nonnegative starting height. The final peak first rises and then descends to the original nonnegative endpoint. The lengths and endpoints agree with the original block, including the signed heights. Each junction between blocks is still \(DU\). There are \(m\) peaks in the replacement, all with at least one side of length one, so the completed word \(F\) avoids \(UUDD\). Its valley count is \(\sum m-1=\mu(w)\). All valleys introduced by completion are successive, because each is preceded by a \(UD\) between that valley and the preceding breakpoint. Consequently the retained set \(S=V(w)\) satisfies
\[
 N(F)\subseteq S\subseteq V(F).
\]

Conversely, take any avoiding word \(F\) and any \(S\) between \(N(F)\) and \(V(F)\). Keep the endpoints and valleys in \(S\). Between consecutive kept breakpoints, replace the intervening letters by all the rises followed by all the falls. This preserves the endpoints and produces a legal Dyck block. The internal valleys of the original piece are precisely the deleted valleys there. Each was successive, so its preceding block between consecutive original breakpoints was exactly \(UD\). The final peak in the piece has counts \(\alpha,\beta\geq1\), with \(\min(\alpha,\beta)=1\) because \(F\) avoids \(UUDD\). Thus the whole piece was
\[
 (UD)^tU^\alpha D^\beta.
\]
The collapsed block has counts \(u=t+\alpha\), \(d=t+\beta\), so \(m=t+1\). Applying completion to this block reproduces the original piece exactly. In the other direction, collapsing the new valleys recovers the original single peak with its counts. This proves the bijection \(w\leftrightarrow(F,S)\), with \(|S|=|V(w)|\) and \(|V(F)|=\mu(w)\).

## The two counts

For the second printed identity, fix \(F\) with \(i\) valleys and \(|N(F)|=k\). To choose \(S\) of size \(j\) containing \(N(F)\), omit \(i-j\) out of the \(i-k\) successive valleys of \(F\). There are \(\binom{i-k}{i-j}\) choices. The bijection identifies each with a different word counted by \(A_{i,j}\).

For the first printed identity, interpret a summand with index \(k\) as signed triples \((F,S,T)\) where \((F,S)\) is the completion pair for a word counted by \(A_{i,k}\), and
\[
  N(F)\subseteq S\subseteq T\subseteq V(F),\qquad |T|=j .
\]
There are \(\binom{i-k}{j-k}\) choices of \(T\) for any fixed word, and the sign is \((-1)^{j-|S|}\). If \(T\setminus N(F)\) is nonempty, choose its leftmost valley \(p\) and toggle \(p\) in \(S\). The results \(F,T\) and \(p\) are fixed. The new \(S\) still contains \(N(F)\) and lies in \(T\), so the inverse collapse produces a valid word in the same row. Toggling twice recovers the original triple, and the two signs are opposite. The survivors have \(T=N(F)\), necessarily \(S=T\) and \(|N(F)|=j\), hence sign \(+1\). They correspond bijectively to the words counted by \(B_{i,j}\).

At \(j=0\), surviving triples are exactly the pairs with no nonsuccessive valley. At \(n=1\), the sole word \(UD\) maps to itself with \(S=T=\varnothing\), and both identities read \(1=1\). If the empty word is adjoined using \(\mu(\varnothing)=0\), the same singleton argument gives the \((0,0)\) entry. The original formula for \(\mu\) uses a nonempty peak decomposition.

## Independent finite replay

The companion Rust replay enumerates legal words directly, computes both families of counts from their definitions, checks completion and collapse in both directions for every eligible subset, and pairs every signed triple or checks its surviving sign. The proof above establishes the identities for arbitrary \(n\). [Replay source](Q313Replay.rs) · [Observed output](replay.log)

For a two-term cancellation, take semilength 4 and the word `UUDUUDDD`. Its two peak blocks have counts (2,1) and (2,3). Their completion is `UUDUDUDD`; its valleys are (3,1) and (5,1). With \(T\) the full valley set and \(S=\{(3,1)\}\), the distinguished valley is (5,1). Toggling produces \(S=T\). The first triple has sign −1 and the second has sign +1. At \(n=4,i=2,j=2\), the replay gives \(A_{2,0}=0,A_{2,1}=2,A_{2,2}=3\) and \(B_{2,0}=0,B_{2,1}=2,B_{2,2}=1\). The alternating sum is \(0-2+3=1\) and the positive sum is \(0+2+1=3\).

Reproduce from this directory:

```sh
rustc --edition 2021 -O -D warnings Q313Replay.rs -o q313-replay
./q313-replay
```
