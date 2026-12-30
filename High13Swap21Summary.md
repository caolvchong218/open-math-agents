# Order 61, exterior counts for cores of orders 21 and 22

This note records the algebra used in the Lean modules
[High13Swap22Final](Lean/High13Swap22Final.lean) and
[High13Swap21Final](Lean/High13Swap21Final.lean).
The local column bounds enter as hypotheses. Their proofs use separate
exchange arguments.

Let \(U\) be the support of a minimal obstruction \(E\) in the ambient graph
\(G\), let \(m=|U|\), and put \(Z=V\setminus U\). Write
\(k_u=|N_G(u)\cap U|\), \(r_u=|N_G(u)\cap Z|\),
\(p_u=4-r_u\), \(P=\sum_{u\in U}p_u\).
For \(z\in Z\) let \(t_z=|N_G(z)\cap U|\), \(\delta_z=12-d_G(z)\)
and \(Q(t)=(t-1)(t-2)\). The cut gives
\[
 \sum_{z\in Z}t_z=4m-P.
\]
A link at \(u\in U\) is a neighbour joined to \(u\) by a triangle
inside \(U\). Write \(\ell_u\) for their number. We know
\(8\le\ell_u\le k_u\le d_G(u)\le12\). A bare edge lies in no ambient
triangle. The number \(\beta_u\) of bare edges from \(u\) to \(U\)
satisfies \(\beta_u\le k_u-\ell_u\).

For an exterior vertex \(z\), count the starting points \(u\in U\setminus
N_G(z)\) for which there is exactly one common neighbour of \(u,z\) and
it belongs to \(U\). Call this count \(S_z^*\). Its subcount \(S_z\)
requires \(d_G(u)\ge10\) and the unique intermediary to be a link at
\(u\). Also put
\[
 E_z=\sum_{u\in U\setminus N_G(z)}(c_G(u,z)-2)_+,\qquad
 M_z=\sum_{u\in U\cap N_G(z)}c_G(u,z).
\]
The cost \(C_z\) is exactly the nonnegative expression
[weight21](Lean/High13Swap21Defs.lean). It includes the exterior degree
penalty, the charges for active starting points, spill \(4E_z\), and
charges for nonbare edges and their common neighbours. The global
estimate proved in [budget22](Lean/High13Swap22Final.lean) is
\[
 \sum_z C_z+16P\le32m+4\sum_z S_z .
\]
It holds for \(m=21,22\) under the strong triangle count, its pointwise
analogue and the hot-label bound specified there.

## A core of order 22

The column estimate \(4S_z+16t_z\le18+C_z\) would force
\[
 32m \le 18(61-m).
\]
This fails by exactly two units when \(m=22\).

## A core of order 21

The refined count records
\[
 A_z=E_z+M_z+Q(t_z)+\delta_z t_z-S_z^*,\qquad
 \sum_z A_z+17P+\sum_{u\in U}p_u(p_u-1)\le80 .
\]
The last inequality follows from counting walks of length two,
as formalized by [Outside.Next.total](Lean/High13OutsideNext.lean).

For each active starting point at \(z\), charge 0 if \(\beta_u=0\),
1 if \(\beta_u=1\) and the unique link is not hot, and 4 otherwise.
A link is hot when it has at least four spokes, in the sense of
[High13Swap22Defs](Lean/High13Swap22Defs.lean).
Let \(T_z\) be the sum of those charges and \(4\sum_{u\in U\cap N_G(z)}\beta_u\).
The pointwise inequality used in this branch is
\[
 10S_z+36t_z\le38+2C_z+2(E_z+M_z+Q(t_z)+\delta_z t_z)+T_z .
\]

The cost of discarding a starting point depends on its degree. Let
\(b_u=13-d_G(u)\). Reversing the unique path, every fixed link can
contribute at most \(b_u\) exterior endpoints. Thus the loss at \(u\)
is at most \(b_u(k_u-\ell_u)\) for \(d_G(u)\ge10\) and \(b_u k_u\)
otherwise. The charge from active points vanishes for \(d_G(u)<10\).
At degree at least 10, it is bounded by
\[
 B_u=
 \begin{cases}
 0& \beta_u=0,\\
 b_u(\ell_u+3H_u)& \beta_u=1,\\
 4b_u\ell_u&\beta_u\ge2,
 \end{cases}
 \qquad
 H_u=\begin{cases}
 2&\ell_u=8,\\
 5&\ell_u>8,\ d_G(u)=12,\\
 \ell_u&\text{otherwise}.
 \end{cases}
\]
Here \(b_u H_u\) is the upper bound on active arrivals with a hot label.
Writing \(D_u\) for the loss bound above, the finite arithmetic check
[High13Swap21Mass](Lean/High13Swap21Mass.lean) gives
\[
 2D_u+4r_u\beta_u+B_u\le29p_u,\qquad
 2\sum_z(S_z^*-S_z)+\sum_z T_z\le29P.
\]
Summing the pointwise inequalities now yields
\[
 3024-36P\le 3024-37P-2\sum_u p_u(p_u-1).
\]
Consequently \(P=0\), and every \(\beta_u\) is zero. In this case the
clean column bound \(4S_z+16t_z\le16+C_z\) gives
\(32m\le16(61-m)\), impossible at \(m=21\).


## Why a 20-point core cannot have two vertices with ten links each

This separate reduction uses [High13Swap20Column](Lean/High13Swap20Column.lean)
and [High13Swap20Budget](Lean/High13Swap20Budget.lean). Now \(|Z|=41\).
Let \(B=\{u\in U:\beta_u>0\}\), and let \(s_z\) count the raw starting
points outside \(B\). Removing these endpoints allows one to apply the
exchange bounds without any bare edge inside the chosen set.
Write \(R_z=\sum_{h\in U\cap N(z)}\beta_h\). The local column estimate is
\[
 8s_z+20t_z\le24+8E_z+4M_z+4Q(t_z)+4\delta_z t_z+
   r(z)t_z+\operatorname{tariffPlus}(z)+4R_z ,
\]
where \(r(z)\) stands for the nonnegative exterior rate in
[High13Swap61Defs](Lean/High13Swap61Defs.lean). For \(m=20\) the walk bound
is \(\sum_z A_z+17P+J\le42\), with \(J=\sum_u p_u(p_u-1)\).
The crude bound \(S_z^*\le(\delta_z+1)t_z\) implies \(18P+J\le122\),
so \(P\le6\). Combining the column estimate, four times this walk bound,
and the earlier exterior cost bound gives
\[
 60P+4J\le192+8\sum_z(S_z^*-s_z)+4\sum_z R_z .
\]
Suppose two vertices each have at least ten links. Then \(P\ge4\)
and \(J>0\). At most two units of \(P\) can come from other sources,
since \(p_u\ge(\ell_u-8)+(12-d_G(u))+\beta_u\).
If \(B\) is empty, the right side is 192 and we have a contradiction.

Otherwise the internal bare edges consist of one edge, \(P=6\), and
the two vertices in \(B\) have degree 12 and bare degree 1. Hence
\[
 8\sum_z(S_z^*-s_z)+4\sum_z R_z
 \le\sum_{u\in B}(8k_u+4r_u)
 \le168+2J.
\]
The last inequality uses \(8k_u+4r_u=80+4p_u\le84+2p_u(p_u-1)\).
Substituting again gives \(360+4J\le360+2J\), a contradiction.

## A two-star argument

In a 20-vertex minimal obstruction, a pair with no common neighbour
has two disjoint neighbourhoods of size at least eight.
Each can be enlarged by the opposite centre without acquiring a big
maximal clique. The two enlarged sets cover all but at most two vertices.
If they missed only one, the single-star construction would solve the
hitting problem. Call the two remaining vertices \(s,t\). The
[two-star construction](Lean/High13TwoStars.lean) makes them nonadjacent.
Their common neighbourhood \(C\) has at least five vertices by
[High13Swap20Color](Lean/High13Swap20Color.lean). Indeed, any graph on at
most four vertices has a two-coloring of its maximal cliques of size at
least two. A maximal independent set and its complement give the two
colors unless an edge escapes it, in which case the graph is a path on
four vertices and its bipartition works.

For \(|C|\le9\), [High13Swap20Exclusive](Lean/High13Swap20Exclusive.lean)
shows \(X=N_E(s)\setminus N_E(t)\) has at least four vertices.
If \(X\) has no edge, activate just the common vertices for the first
star and every neighbour for the second. If \(x\in X\) is adjacent to
all other vertices of \(X\), activate \(x\) and the common vertices
not adjacent to \(x\) for the first star. Every unhit clique through
\(s\) could then be enlarged by \(x\).

Thus a smaller \(X\) would have three vertices and consist of one edge
\(xb\) and an isolated vertex \(y\). The triangle \(sxb\) must be
maximal. Consequently
\(C\cap N_E(x)\cap N_E(y)\) and \(C\cap N_E(b)\cap N_E(y)\) are
disjoint. One has size at most four. Choose \(x\) so that it is
\(T=C\cap N_E(x)\cap N_E(y)\). The same small coloring of \(T\), with
isolated vertices assigned to the first star, provides the missing
activation choices. [High13Swap20Pair](Lean/High13Swap20Pair.lean)
checks that all maximal cliques through either star are hit. This
contradiction proves the claim. Interchanging \(s,t\) gives the other
inequality. Thus \(|C|\ge6\) would force two vertices with at least
ten links each. The separate five-vertex case requires a further
argument.
