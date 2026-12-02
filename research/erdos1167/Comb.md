# A restricted binary step-up for triples

This is a mathematical draft for [Erdős 1167](https://www.erdosproblems.com/1167).
It has no Lean proof. No priority claim is made. All infinite sizes refer to
cardinals, with choice. The two targets are listed in red, blue order.

Let $m\ge4$ be an integer, and let $\kappa,\lambda$ be infinite. Suppose
there is a coloring $c$ of triples on $\lambda$ with no red $m$ and no
blue $\kappa$. Then there is a coloring of quadruples on $2^\lambda$
with no red $m+1$ and no blue $\kappa$, under **any one** of these conditions.

1. $\kappa$ is regular.
2. The levels $\lambda$ can be labeled with $\theta$ labels such that no
   red $(m-1)$-set of $c$ has constant label, where $\theta$ is infinite
   and $(2^\theta)^+<\kappa$.
3. $\lambda=\kappa$.

Without any extra condition, the same argument excludes red $m+2$ and
blue $\kappa$. This leaves a gap of one vertex from the question.

## Basic facts

On the binary strings of ordinal length $\lambda$, fix an arbitrary
well-order $<$. A family of at least two strings splits at the least
coordinate where they do not all agree. Iterate on both children of
each split, using intersections at limit stages and stopping at size
zero or one. Levels of splits along a path strictly increase.

An infinite comb consists of one point peeled off at each of a
well-ordered sequence of splits along a path, with all later points
on the other side at each such split. A comb of size $\kappa$ contains
one of size $\kappa$ in which the points increase in the fixed
well-order. Indeed, color pairs by agreement or disagreement between
the two well-orders. The Erdős–Dushnik–Miller theorem gives agreement
of size $\kappa$ or infinite disagreement. The latter gives an
infinite descending sequence. We may restrict the increasing comb to
order type $\kappa$.

For infinite $\theta$, every family of size $>2^\theta$ contains
a comb of size $\theta^+$. Otherwise every point reaches a singleton
after fewer than $\theta^+$ splits along its path. The sequence of
binary choices up to that stage identifies the point, and there are
at most $\theta^+\cdot 2^\theta=2^\theta$ such sequences.

## The coloring

Color a quadruple blue if the first split divides it two against two.
Otherwise write $x,y,\{z,w\}$ in order of peeling, and let $a<b<d$
be the three levels of its splits. Red requires $y<z,w$ and either

* $x<y$ and $c(a,b,d)$ is red, or
* a special condition specific to each proof below.

Everything else is blue. In all versions a blue $\kappa$-comb is
impossible. Use the increasing subcomb of order type $\kappa$. Any
three split levels on it give a quadruple on appending a later point,
so those three levels have color blue under $c$.

Any red set of size $s\ge5$ is a finite comb. At every split at least
one side has size one, since a two-against-two quadruple is blue.
Write its peeling order as $x_1,\ldots,x_{s-2},\{x_{s-1},x_s\}$
with split levels $a_1<\cdots<a_{s-1}$. Put the last two points
in increasing well-order. Using quadruples with $x_1$ as outermost
point, we get $x_2<\cdots<x_s$. Indeed, each $x_j$ for
$2\le j\le s-2$ must precede any two later points. All special
conditions below require $x>y$. Thus $a_2,\ldots,a_{s-1}$ form
a red $(s-2)$-set of $c$ (append $x_s$ to any three selected points).
If $x_1<x_2$, all $s-1$ levels form a red set.

## Regular target

The special condition is that $x$ lies strictly between $z$ and $w$.
If $s=m+1$ and $x_1>x_2$, then $x_1$ must lie between every two
of the $s-2\ge3$ remaining points. This is impossible, so red sets
of size $m+1$ are excluded.

Take a blue set of order type $\kappa$. At any split of a family
containing a tail of this set, both children cannot be unbounded in
the set. Otherwise split one child again, take an unbounded grandchild
and choose $y$ from its sibling. In the grandchild pick $z>y$, in
the other child pick $x>z$, and in the grandchild pick $w>x$.
This is a red quadruple. Following the child containing a tail
therefore produces $\kappa$ splits, since at limit stages smaller
than $\kappa$ the intersection still contains a tail by regularity.
This gives the forbidden blue comb.

## Labeled levels

The special condition is $x>z,w$ and equality of the labels of $b,d$.
If a red $(m+1)$-set has $x_1>x_2$, quadruples beginning with
$x_1,x_2$ force $x_1$ to be last in the fixed well-order. Now any
pair of levels among $a_2,\ldots,a_m$ occurs as $b,d$ with $x=x_1$,
by appending $x_{m+1}$. They all have the same label, contradicting
the hypothesis on red $(m-1)$-sets. The case $x_1<x_2$ was already
excluded.

In a blue set, for each split and any point $x$ in one child, at
most $2^\theta$ points in the other child precede $x$. Otherwise
those points contain an increasing $\theta^+$-comb, with two split
levels of the same label. These two points followed by a later
point give $y,z,w$ satisfying the special condition with $x$.
Consequently at least one child has size at most $(2^\theta)^+$.
Indeed, if both were larger, take the point of index $(2^\theta)^+$
(counting from zero) in each child and compare them.

Starting with a blue set of size $\kappa$, follow the larger child.
At every stage $\xi<\kappa$, including limits, at most
$|\xi|\cdot (2^\theta)^+<\kappa$ points have been lost. This gives
a forbidden comb, even if $\kappa$ is singular.

## Equal cardinals

Assume $\lambda=\kappa$ singular and put $\theta=\operatorname{cf}\kappa$.
If $2^\theta<\kappa$, then $(2^\theta)^+<\kappa$. Divide $\kappa$
into $\theta$ consecutive intervals of size less than $\kappa$.
Use interval indices as labels. Replace $c$ by the coloring red just
when the first level lies in an earlier interval than the last two
and the latter two share an interval. It has no red four and no
constant-label red triple. A blue set has at most one point per
interval after its first occupied interval, hence size less than
$\kappa$. Apply the preceding proof.

If $\kappa\le2^\theta$, embed $\kappa$ in the binary strings of
length $\theta$. Color a triple red if its lexicographic middle is
least in a fixed well-order. No four are red (compare the two
consecutive triples). In a blue set, each point lies on one side
of all well-order later points in lex order. Sorting by this choice
gives two subsets monotone in lex order along the well-order.
No monotone sequence has length $\theta^+$, since at each split
one child contains a tail of such a sequence and regularity preserves
this property at limits below $\theta^+$. This would force too
many distinct splitting coordinates. Apply the regular-target
case with $\theta^+$ in place of $\kappa$.

## One extra finite vertex

For the weaker general bound let the special condition be just
$x>z,w$. Red $m+2$ is excluded by the basic red-set argument.
The labeled proof with one label works for blue when
$(2^{\aleph_0})^+<\kappa$, but there is a simpler uniform bound.
For a fixed $x$ on one side of a split, the earlier points in the
other child cannot be infinite. Indeed every infinite family contains
an infinite comb by following an infinite child for $\omega$ steps,
and hence an increasing infinite comb. Its first three points give
the special condition with $x$. Thus at least one child is countable,
by comparing the two points of index $\omega$ if both exist. For
uncountable $\kappa$ follow the larger child as before. For
$\kappa=\aleph_0$ use the regular-target case.

In particular if $m\ge5$ and $\lambda\not\to(\kappa)^2_2$,
the desired quadruple witness always exists. Take a binary pair
coloring $p$ witnessing this assumption. Color a triple $a<b<d$
red just when $p(a,b)=0$ and $p(b,d)=1$. There is no red four,
by the two consecutive triples. In a blue set, each point either
has all incoming pairs of color one or all outgoing pairs of color
zero. Partitioning by these alternatives gives two sets homogeneous
for $p$, so a blue $\kappa$-set is impossible. Use the general
bound with finite input target four, giving finite output target six.

## Two other reductions

For every finite $r\ge2$, if one target (say blue) exceeds
$\lambda$, the premise of the binary problem fails. Use the
lex-middle least rule above for triples on the strings of length
$\lambda$, and color $(r+1)$-sets by the color of their first three
points in the fixed well-order. A red $(r+2)$-set would have its
first four points red on triples, by appending the last $r-2$
points. A blue set of size $\lambda^+$, restricted to order type
$\lambda^+$ in the well-order, would be blue on triples by the same
extension argument. Both are impossible.

For pairs ($r=2$), suppose the red target is $\lambda$ singular
and the blue target is greater than $\theta=\operatorname{cf}\lambda$.
Then the premise also fails. Label the $\lambda$ levels by intervals
as in the equal-cardinals proof. Color a triple by comparing the
labels of its two split levels, red for equal and blue for different.
Override the result with red when the lex-middle point is least in
the well-order, and blue when it is greatest.

An infinite blue family has a subfamily of the same size monotone
in lex along the fixed well-order, by the lex-middle least argument.
For a red family the same holds, since each point is to one side of
all *earlier* points. On a monotone subfamily all triples are colored
by the comparing rule. Each pair of nested splits is witnessed by a
triple (take one point off the path at the first split and one from
each side of the second split). In a red subfamily every split level
therefore shares the label of the root. If this interval has size
$\mu$, the subfamily cannot have size greater than
$\max(\mu,\aleph_0)$, by the monotone sequence tail argument applied
to the successor of that cardinal. In a blue subfamily no path repeats
a label, and by the same tail argument its size is at most $\theta$.
These conclusions exclude the two specified targets.
