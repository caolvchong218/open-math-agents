# Sharp integer diameter for saturated weak Sidon configurations

This is an auxiliary result motivated by [Erdős 757](https://www.erdosproblems.com/757). For background see [Ma and Tang, §2](https://arxiv.org/pdf/2602.23282) and [the recursive 5/9 construction by an anonymous contributor](https://www.erdosproblemaday.com/day/757-reader-five-ninths-refereed). It does not improve that bound. This AI-assisted draft makes no claim of priority and has not been peer reviewed.

Write n≥3 for the size of a real (4,5)-set A, in which any four points determine at least five positive differences. Let m be the number of three-term arithmetic progressions with distinct points, and h the largest Sidon subset size (doublings are included in the Sidon test). An integer model is an injective labeling of the points by integers preserving all pair-sum equalities, including doubles, in both directions. Let W be the minimum diameter of a model. Call A saturated when m=n−2.

## Results

For every n≥8, the maximum W over saturated sets is exactly 2^(n−2)−2. The same holds for n=6. We classify all maximizers. For n≥8 they have h=n−3, so even exponential width can accompany a large Sidon subset.

For every saturated set with n≥6 we have the finer inequality

    W ≤ 2^m − 2^(m−h).

In general, W ≤ 2^m binom(n(n+1)/2,2). This last estimate can reorder the points. In the saturated case every model is affine, so W is the diameter after primitive integer normalization, and the order can be preserved.

## The midpoint graph

Distinct unordered pairs of distinct points cannot have equal sums. Such an equality would be a parallelogram on four points, repeating two distances. Thus each point centers at most one progression. The two extreme points center none. Furthermore two progressions cannot share two points. On a quadruple they would produce either two distinct repeated distances or one distance repeated at least three times. Conversely these two exclusions imply the (4,5) property: two equal distances from disjoint pairs give a parallelogram, and from intersecting pairs give a progression. A subset is Sidon exactly when it contains no progression.

Draw two arrows from each center to its endpoints. The remaining points are terminals. Prescribe coordinates on the terminals. The m midpoint equations have center matrix L with diagonal 2 and entry −1 for each arrow to another center. By multilinearity in its rows, det L counts choices of one outgoing arrow per center which produce no directed cycle. Indeed each selected row is a unit row at the center minus the unit row at its chosen neighbor (zero for a terminal). A cycle gives a row dependence. Otherwise sorting by distance to the terminals makes the matrix triangular with diagonal one. There is always at least one good choice, by choosing the smaller endpoint. Therefore 1≤det L≤2^m. Every solution is unique for its terminal values and lies between their minimum and maximum: a maximum at a center propagates to both its neighbors and thus to a terminal.

With N=n(n+1)/2, there are at most H=binom(N,2) unwanted equalities between sums. Each would cut out a proper linear hyperplane in the terminal variables since the original coordinates avoid it. On the terminal grid {0,…,H} each removes at most a 1/(H+1) fraction by solving for one variable. Avoid all of them and multiply the resulting solution by det L. Cramer's rule gives integers of diameter at most H·2^m, and the exclusion of new equalities of doubles gives injectivity.

In the saturated case there are just two terminals, the extrema. Normalizing them to 0 and 1 determines the configuration uniquely, so every model is affine. Multiplication by det L gives an integer model of that diameter. Dividing by the gcd gives primitive diameter W, which divides det L. No smaller model is possible by Bézout's identity applied to the primitive labels with minimum zero.

## The missing choices

For m≥2 a directed cycle must occur. Otherwise one could build up all centers from the two terminals. The first center is their midpoint. The next would use two of these three points, sharing a pair with their progression. A shortest cycle of length s has no chord to another cycle vertex, since that would give a shorter cycle. Its s points are Sidon because the unique progression centered at each uses a point off the cycle. Thus s≤h. Fixing the cycle arrows prohibits 2^(m−s) choices, proving the finer inequality.

In fact s≤m−1. Otherwise all other arrows go to the two terminals, and their labels must alternate around the cycle (adjacent uses of one terminal would share a pair). This is impossible for odd m, and for even m≥4 uniqueness of the solution forces repetition after two steps. Two-cycles themselves are impossible since two progressions would share a pair. Thus W≤2^m−2.

If W=2^m−2, necessarily det L=W and s=m−1. No other directed cycle is possible: any other would meet the first and would give a bad choice incompatible with following the first cycle. At least one arrow from the cycle must reach the remaining center by the alternation argument. That center therefore points to the two terminals, and is their midpoint. We have proved the necessity of a three-anchor model.

## Classification and attainment

Write M=2^s−1, with s=m−1. In the primitive model the anchors are 0,M,2M. Index cycle points in arrow order, with indices taken modulo s. Then

    2 x_i = x_(i+1) + t_i M,   t_i in {0,1,2},
    x_i = sum_{j=0}^{s−1} 2^(s−1−j) t_(i+j).

The labels t are proper cyclic colorings (adjacent labels differ), and gcd(x_0,M)=1 since x_i ≡ 2^i x_0 mod M. Conversely these two conditions suffice for every s≥3. Indeed all x_i lie strictly between the endpoints, distinct modulo M and disjoint from the anchors. Scale residues modulo M by the inverse of x_0. Distinct cycle points now have distinct binary unit residues, and different pairs of them have distinct two-bit residues strictly below M. These cannot match an anchor plus a cycle point or two anchors. The first of these latter types can collide only with the same cycle point, forcing the same anchor, and the distinct anchor-pair sums are different. The displayed equations together with the anchor progression already give m distinct centers. Proper coloring ensures these progressions share at most one point pairwise. This proves saturation, the (4,5) condition and primitivity. The models coincide up to affine equivalence exactly under rotations and simultaneous label complementation t→2−t, because the directed cycle is unique and an affine bijection either preserves or exchanges the extrema.

For s odd start with (1,0,2,0,2,…) truncated to length s. Then x_0=2^(s−1)+(2^s−2)/3, so 6x_0 ≡1 mod M. For s even the same word gives x_0=2^(s−1)+(2^s−4)/3, so 6x_0 ≡−3 mod M. The only possible common prime is 3, and inspecting powers of 2 modulo 9 shows this occurs exactly for s≡4 mod 6. For such s≥10 replace t_(s−3)=0 by 1. This preserves proper coloring, adds 4 to x_0, removes divisibility by 3, and gives 6x_0≡21 mod M. Since 3 does not divide s, 7 does not divide M. This constructs every size claimed. At n=8 the set is {0,21,22,26,31,42,44,62}.

For s≥5 the cycle itself supplies s Sidon points. Every anchor label occurs (or the alternation contradiction returns). Taking one anchor therefore costs at least one cycle point. Taking two requires breaking at least ceil(s/2)≥3 distinct adjacent pairs, since the remaining label occurs at most floor(s/2) times. Each removed cycle point breaks at most two pairs. All three anchors cannot be taken. Hence h=s=n−3.

## Small sizes and replay

Sizes four and five cannot be saturated (a cycle must have length at least three and strictly less than m). Size three gives width two. Size seven has maximum 28, for instance {0,8,9,14,16,18,28}. Models.py checks widths 30 and 29 exhaustively before finding four primitive sets at width 28, and tests the construction through size 103. The accompanying SaturatedSidon.tex also proves the size-seven result analytically. Eight.lean checks the eight-point example and its minimum span, not the general theorem.
