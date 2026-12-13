# When private cycles on a forest have the rainbow triangle threshold

**QingCaiA · 13 December 2026**
Mathematical development, formal proof, verification and writing with OpenAI Codex. [Lean correspondence](CLAIMS.md) · [Prior work](PRIORITY.md) · [Attribution](NOTICE.md)

## 1. A test on the forbidden graph

For a finite simple graph $H$ and an integer $k\ge1$, let $g(H,k)$ be the least start $N$ such that at **every** $n\ge N$, for **every** ordered $k$-tuple of nonnegative integers of sum $\binom n2$, there **exists** an edge colouring of $K_n$ having exactly those counts and avoiding a rainbow copy of $H$. Set $g=\infty$ in the absence of a start. A copy is an injection preserving edges. All its edges, including those in different components, must have pairwise distinct colours. Extra edges are immaterial. This is [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2).

Keep the target fixed throughout, and write

$$
F(k)=\sqrt{k^3/\ln k},\qquad S(k)=(k^4/\ln k)^{1/3}.
$$

Consider the following family $\mathcal B$.

1. Take any finite forest $K$, including isolated vertices.
2. Add a nonempty collection of simple cycles. Each meets the existing graph in just one vertex, which must belong to **the original forest**. Each added cycle has its own other vertices, and lengths at least three can be prescribed independently.
3. Add isolated vertices or new leaves repeatedly, with arbitrary existing vertices as parents. In particular a tree can be attached inside a cycle.

Call the cycles in step 2 petals. There is no bound on the number of petals at one vertex. The forest can branch and need not be connected. Each graph so presented has degeneracy two. In any nonempty vertex subset, use the last added vertex if step 3 is represented, otherwise a private cycle vertex if present, otherwise a forest leaf or isolate. The vertex set of any petal witnesses the reverse inequality.

**Test.** Look for a subset $Q$ of the target with all three properties

* $H-Q$ is a forest.
* Each vertex of $H$, including those in $Q$, has at most one neighbour in $Q$.
* $H[Q]$ has at most **one edge in total**.

The middle requirement makes $Q$ an [open packing](https://combinatorialpress.com/jcmcc-articles/volume-029/open-packing-in-graphs/). All three requirements are intrinsic. No construction history or ordering of vertices enters this test.

**Theorem 1.** For $H\in\mathcal B$ the test passes if and only if $g(H,k)=\Theta_H(F(k))$. More precisely, on passing, some positive integer $D$ gives eventually
$$
F(k)/D < g(H,k) \le 801 F(k).
$$
On failure, eventually $g(H,k)\le131S(k)$, and for each fixed $M\ge0$ eventually $M g(H,k)<F(k)$. The failure bound holds for **every** target. Thus the test is necessary without any sparsity assumption. Within $\mathcal B$ failure is equivalent to the displayed eventual upper bound at $131S$. We do not determine a matching lower bound on that branch.

**Theorem 2.** In a disjoint union of two pieces the test passes exactly if both pass and at least one can pass with an independent $Q$. For any fixed number of copies at least two, the test passes exactly if the single graph can pass with an independent $Q$. These are statements about the test for arbitrary graphs. Theorem 1 converts the first into an order criterion whenever the union belongs to $\mathcal B$.

**Theorem 3.** Take the edge $05$, add the triangles $012,034,567$, and call the resulting graph $D_8$. It has the triangle order. For any fixed $s\ge2$, $sD_8$ has degeneracy two and satisfies the first two requirements of the test, but
$$
g(sD_8,k)\le131 S(k),\qquad
M g(sD_8,k)< g(D_8,k)
$$
eventually for each fixed $M\ge0$. In particular a general rule taking the minimum of the component orders fails.

![One component and two copies, with the compulsory edges highlighted](copies.svg)

The last requirement of the test comes directly from keeping a monochromatic clique in an earlier construction. The main forcing problem is to obtain sufficiency. The previous [forest embedding](https://github.com/QingCaiA/rainbow-cactus-order/tree/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233) could connect interchangeable roots by paths of length at least three. An unmodified application leaves short connections and several prescribed neighbours of the same root unresolved. We construct ordered sets in which the **next** vertex can satisfy both an old forest edge and a prescribed spoke. Different vertices can reuse the same set. We then convert a passing set into the needed order.

## 2. Necessity and the two inherited forcing inputs

Here and below we state the precise previous lemmas we use. Their complete proofs are included in the library. The arguments from these lemmas to the new results are given below.

**The monochromatic part.** By [the packet plan](Rainbow/PacketPlan.lean) and [its realization](Rainbow/ModuleColor.lean), for all sufficiently large $k$, every $n\ge130 S(k)$ and every quota vector, one realization has a set $Y$ such that the complement has no rainbow cycle and $c(u,a)=c(u,b)$ for all $u$ and $a,b\in Y$. In particular $Y$ is monochromatic by symmetry. The plan pays for a clique on $u=|Y|$ vertices in one label and splits every remaining count into an internal allocation and packets of size $u$. The total number of packets is $n-u$, paying for one monochromatic row into $Y$ from each outside vertex. The logarithmic reserve proving this integer assertion is the [triangle-chain construction, §2](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/PAPER.md), with the full row equality retained in [the corridor version](https://github.com/QingCaiA/rainbow-cycle-corridors/blob/ca5cbb778cd7c2cc741b6fe204103fc8d966ec11/Rainbow/ModuleColor.lean).

Pull $Y$ back through any rainbow embedding. A cycle outside its preimage is impossible. Two different edges from any one vertex into the preimage would have equal colours. Any two edges wholly inside would also have equal colours, even if disjoint. This proves all three requirements simultaneously. On failure take the start $\lceil130 S(k)\rceil$, at most $131S(k)$ eventually. For the strict comparison, $F^2=S^2(k/\ln k)^{1/3}$ and the last factor eventually exceeds $(131M+1)^2$. This excludes every positive-constant lower bound at scale $F$.

**Notation for forcing.** A symmetric colouring on $S_0$ has $n$ vertices. The diagonal never counts. Every colour has at most $A$ unordered edges, and every colour of a designated palette $B$ has at most $b$. Let $N(v)$ be the set of other vertices joined to $v$ in $B$ and put $\mu=\sum_v |N(v)|$. Assume
$$
1\le b\le A\le b^2,\qquad n^2\le b^3.
$$
Fix $h\ge3$. Say a vertex is available if for every ban of at most $h$ other vertices and at most $h$ colours, and every length from three to $h$, a rainbow cycle of that length through the vertex survives. Let $T$ be all available vertices.

**Root estimate.** We use [no_roots](Rainbow/Roots.lean), with the bound of [the rooted-cycle argument, §§2–3](https://github.com/QingCaiA/rainbow-cactus-order/blob/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233/PAPER.md). In the absence of available vertices,
$$
\mu\le R_h b^2 + U_h A(1+\ln n).
$$
Here $R_h,U_h$ are the functions quadratic and logarithmic evaluated at rootRate $h$. The version used takes a separate small-colour cap $a$ and requires $n\le b^2$, $n^2a\le b^4$. These follow with $a=b$. Use $\ln0=0$ in empty induced hosts. The estimate allows a different failed request at every vertex.

Availability passes to supersets, so $S_0\setminus T$ has none relative to itself. Fix $d$. Unless
$$
 |T|>(5h^2+2)b \quad\text{or}\quad
 |\{v\in T: |N(v)|>db\}|>h, \tag{1}
$$
the sum of full small degrees on $T$ is at most $(5h^2+2)db^2+hn$. Deleting $T$ loses at most twice this. Hence (1) follows from
$$
 \mu> [R_h+2(5h^2+2)d+2h+4] b^2+U_h A(1+\ln n). \tag{2}
$$
This dichotomy is inherited. We use substantially larger fixed $d$ and $h$ when the number of requested groups increases.

**Peeling.** Retain vertices seeing more than $2h$ colours in the current set. A round loses at most $5hb$ vertices. Indeed, in the discarded set of size $u$ a colour seen at $t$ vertices contributes at most $\min(t^2,2b^2)\le3bt/2$ ordered pairs. Sum using $\sum t\le 2hu$, then compare with $u(u-1)$. A round also loses at most $40h^2 b^2$ in small mass, since each removed vertex had small degree at most $2hb$. A surviving vertex can choose a neighbour in the preceding layer avoiding both kinds of bans. Exclude the colours towards forbidden vertices as well as forbidden colours. See [Peel](Rainbow/Peel.lean) and [Embed](Rainbow/Embed.lean).

In the first case of (1), peel $T$ for $h$ rounds. A survivor remains. Embed any forest of size at most $h/2$ within $T$ by moving outward a layer per vertex. To start a component choose a fresh point using the survivor, with no new edge required. Every image is available. Add the petals sequentially, excluding all old vertices except the intended root and all used colours. The union has at most twice as many edges as vertices, so $2|V(H)|\le h$ suffices. This part requires no new test. We next handle the second case.

## 3. Two prescribed neighbourhoods

For $Z\subseteq N(w)$, write $x\longrightarrow (w,Z)$ when, after any bans $U,F'$ of at most $h$ vertices and colours respectively, some $z\in Z\setminus U$ has $c(x,z),c(w,z)$ distinct and both outside $F'$. The auxiliary predicate permits queries on the diagonal. In applications $x$ is already occupied and banned. Write $C_h=32(h+1)$.

**Lemma 4 (opposite failures).** Let $Y\subseteq N(v)$, $Z\subseteq N(w)$. If every $y\in Y$ fails towards $(w,Z)$ and every $z\in Z$ fails towards $(v,Y)$, then
$$
\min(|Y|,|Z|)\le C_h b.
$$
The two sets may intersect and the two roots may coincide.

**Proof.** For the first direction put the blocking colours at $y$ on a list. Mark at $y$ the forbidden vertices and those vertices of $N(w)$ reached from $w$ in a listed colour. These cost at most $h+hb$. For each $z\in Z$, mark at $z$ every neighbour in colour $c(w,z)$, at most $b$ since this spoke is small. For an off-diagonal pair escaping both marks the joining colour must be on the list at $y$. Indeed the spoke at $w$ is allowed and collision with it was marked at the other end.

Repeat in reverse and unite lists and marks at each vertex of $T'=Y\cup Z$. Their sizes are at most $q=2h$ and $e=2(h+hb+b)$. Off the diagonal and the two directions of marks, the joining colour is listed at both endpoints. A colour listed at $t$ points contributes at most $\min(t^2,2b^2)\le2bt$ ordered pairs. Consequently
$$
 |Y||Z|\le |T'|(1+2e+2qb).
$$
If both sizes exceeded $C_h b$, the right side would be smaller than the left, since $2(1+2e+2qb)\le C_h b$. This is [rectangle](Rainbow/Opposite.lean) applied in [opposite](Rainbow/Balance.lean). $\square$

In arbitrary $Y,Z$, apply the lemma to the two failing subsets. Failure persists if the allowed middle set shrinks. Thus in at least one direction at most $C_h b$ points fail towards the entire opposite set. Taking the same pool twice shows that one may remove the failures into itself at cost at most $C_h b$. Denote successive pools by $P^0,P^1,\dots,P^h$, with $P^0$ the starting set. They are nested.

## 4. Ordered choices

**Lemma 5.** Suppose at least $2^m$ distinct centres have pools $Y_v\subseteq N(v)$ of size greater than
$$
 (m+1)(h+1) C_h b .
$$
There are distinct centres $t_0,\ldots,t_{m-1}$ among them and nested pools $P_i^0\supseteq\cdots\supseteq P_i^h$ inside their respective original pools with these properties.

* For each $i$ a vertex in $P_i^h$ can be chosen avoiding any $h$ vertices and using an unbanned spoke to $t_i$ after excluding any $h$ colours.
* For $i\le j<m$, $0\le d<h$, every $x\in P_i^{d+1}$ satisfies $x\longrightarrow(t_j,P_j^d)$.

**Proof.** Induct on $m$, with empty output for zero. For $m+1$ desired centres, first perform the $h$ self-removals in every current pool. Between any two centres direct an arc towards the second when at most $C_h b$ points in the first deep pool fail towards the second deep pool. At least one direction exists. The average incoming degree off the diagonal is at least $(|T|-1)/2$ on the centre set $T$. Choose a last centre $w$ with at least $2^m$ incoming neighbours. Keep all its layers unchanged.

For each incoming centre take the successful subset of its deep pool as the new initial pool. Total loss is at most $(h+1) C_h b$ per retained centre. Induction supplies the first $m$ centres. All their retained points can still move into the deepest pool at $w$, hence into every shallower pool there. The self-removals give the equal-index assertion. At each last choice the deepest pool still has more than $h+hb$ points. At most $h$ are forbidden as vertices and at most $hb$ have forbidden spoke colours. This completes the induction. $\square$

The order is essential to the argument. Mere largeness of two prescribed neighbourhoods gives no pointwise assertion about both directions. Keeping the last centre fixed before recursing ensures that earlier answers never rely on vertices subsequently discarded at a later centre.

## 5. From a set of roots to a feasible order

The following certificate suffices in the second case of (1) for an arbitrary target. Choose $R$ spanning at most one edge, and assign every vertex a nonnegative integer rank. Require distinct ranks on $R$. Every neighbour in $R$ of an outside vertex must have that vertex's rank. In every nonempty subset of the outside vertices require a point with at most one neighbour there, with that neighbour's rank at most its own. This is [Layout and UniqueEdge](Rainbow/Layout.lean).

Take $m$ exceeding all ranks and $h\ge2^m$, $2|V(H)|\le h$, $|E(H)|\le h$. Use (2) with $d=(m+1)(h+1)C_h$. In the concentrated case apply Lemma 5. Put each member of $R$ at the centre of its rank. At most one colour is spent. Place outside vertices in reverse deletion order. At a new vertex of rank $j$ there is at most one earlier outside neighbour, of rank $i\le j$, and at most one prescribed centre, necessarily $t_j$. Use the second assertion of Lemma 5 with the old neighbour, or the first in its absence. Every vertex choice consumes one depth, beginning with depth $h$ and moving down. Ban all occupied vertices and used colours. If a spoke is not prescribed, simply ignore it. The new colours actually used are distinct and fresh. The formal proof even allows banning the colours assigned to all target edge positions by an arbitrary total extension of the partial map. Only the bound on their number matters. See [JoinPoint](Rainbow/JoinPoint.lean) and [Place](Rainbow/Place.lean).

**Lemma 6.** On a forest with private petals, a passing set $Q$ gives such a certificate. It suffices that $Q$ hits the petals and satisfies the packing and one-edge conditions on the full target.

**Proof.** Start with $A=Q\cap V(K)$ as selected centres. Root the forest arbitrarily and use depth $d(x)$. The owner of a vertex outside $A$ is its unique neighbour in $A$ if present, otherwise itself. Vertices in $A$ own themselves. Give each owner $u$ a distinct rank ordered first by
$$
 2d(u)+\mathbf 1_{u\notin A}
$$
and then by any tie-breaking numbering. Every base vertex uses its owner's rank. On an edge from parent $x$ to child $y$ both outside $A$, the primary key at $x$ is at most $2d(x)+2$. The child cannot use its parent as owner. Its key is at least $2d(x)+3$, since any selected neighbour is its own child. Hence in any ordinary subset a maximum-rank vertex has at most its parent remaining. Two different ordinary base vertices with equal rank necessarily already share a selected base neighbour.

Add petals one at a time at base vertex $x$. Maintain the additional invariant that an ordinary base vertex sharing rank with any selected vertex is adjacent to it.

* If $x\in Q$, keep $x$ as the only selected point on this petal and give all new points its rank.
* Otherwise choose any $Q$-point $z$ on the petal. Select only $z$ from the new vertices. If it is adjacent to $x$, give all new points the rank of $x$. This rank cannot have been assigned to an earlier selected point, since the invariant would give $x$ two distinct neighbours in $Q$. Nor can another ordinary base vertex have this rank, since this would already give $x$ a selected base neighbour. Thus both distinctness and the invariant persist.
* If $z$ is not adjacent to $x$, give all new points a common rank strictly above all current ranks. The edges to $x$ do not join it to the new selected point.

All selected vertices belong to $Q$, so the one-edge bound persists. A subset of ordinary points meeting the new private vertices can be reduced there first. On either arc towards the chosen point take the last present private vertex before the cut, traversing away from $x$. Its only possible remaining neighbour lies towards $x$ and has no larger rank. When $x$ itself is selected, the remaining path can be peeled from either end. A subset entirely inside the previous graph is unchanged. This proves the hereditary condition. See [Owners](Rainbow/Owners.lean), [Strip](Rainbow/Strip.lean), [Attach](Rainbow/Attach.lean) and [compile_test](Rainbow/Criterion.lean). $\square$

## 6. Returning to the prescribed counts

Apply Lemma 6 before adding the final trees. Choose $h\ge3$ also at least twice the final order and at least $2^m$. First peel the entire host $h$ rounds. By §2 the loss is at most $40 h^3 b^2$. Impose (2) with this added cost. The remaining set is nonempty and meets (2) with the same caps. In the dispersed case use the forest and petals directly. In the concentrated case use the certificate. In both cases extend to the final trees by moving outward through the preliminary layers. This includes new isolated vertices. No availability assumption on a private cycle vertex is needed for these extensions.

For clarity, use the inherited integer budget [eventual_strong](Rainbow/Budget.lean). Write $R_*$ for the coefficient of $b^2$ in (2) plus $40h^3$, $U=U_h$, $P=18R_*+1$, $D=24P(3U+1)$. At $n=\lfloor F(k)/D\rfloor$ take $b=\lfloor k/P\rfloor$, $A=\lfloor n^2/k\rfloor+1$. Give $b$ edges to each of $p=\lfloor k/2\rfloor$ labels and divide the rest as evenly as possible. For large $k$ the remaining total is nonnegative and every remaining count is at most $A$. Then $b\le A\le b^2$, $n^2\le b^3$. Indeed $2k\le n$, $k\le2Pb$, $D^2 A\ln k\le2k^2$ and $\ln k\ge8P^3$ eventually. Since $k\le3p$, $Pb\le k$ and $1+\ln n\le3\ln k$, the comparisons in [compare_mass](Rainbow/Budget.lean) give

$$
Ppb\ge k^2/6,\qquad P R_* b^2\le k^2/18,\qquad PU A(1+\ln n)\le k^2/12.
$$

Even the unordered small total suffices, and $\mu$ counts it twice.

Thus a single feasible histogram, chosen before the colouring, forces the copy in every realization. [joint](Rainbow/ForcingTree.lean) allows the bounded target and certificate to be chosen afterwards. One bad order rules out every start through that order. Conversely [cyclic_upper](Rainbow/Threshold.lean), based on the monochromatic cuts of [Wu and Yan, §4](https://arxiv.org/pdf/2309.05606v1#page=7), works at every order from $\lceil800F(k)\rceil$ by avoiding all rainbow cycles. Rounding gives the two bounds in Theorem 1, without monotonicity of feasibility at individual orders.

## 7. Several components

For pieces with no crossing edges, restrict a passing set to each. Every surviving cycle would also survive in the whole graph, and the one internal edge can belong to at most one piece. Conversely take passing sets with at least one independent. Their union works, since a cycle stays in one piece and no vertex sees the opposite set. For repeated copies, two different pieces already force one independent restriction, and conversely one independent solution can be repeated throughout. This proves Theorem 2. [Separated](Rainbow/Separated.lean) and [Copies](Rainbow/Copies.lean) work without the family hypothesis for the set statements.

In $D_8$, $\{0,5\}$ passes, with the remainder a matching. Every open packing hitting all cycles contains $0$. Otherwise the first two triangles require distinct neighbours of $0$. With $0$ selected, omitting $5$ forces a neighbour of $5$ on its triangle, again giving two selected neighbours. Thus the edge $05$ is compulsory. Taking this pair in each copy works for the older open packing condition, whereas two compulsory edges defeat the new test. Combine the two sides of Theorem 1 with the strict comparison in §2. This proves Theorem 3, including the separation for all fixed multipliers. The [earlier union theorem](https://github.com/QingCaiA/rainbow-union-transfer/tree/ee0198f28d267d4bea0c6c1b47c874f969a0beb7) has a robustness hypothesis. Our example explains why knowing the separate growth orders cannot replace it.

## 8. Limits

The packing and internal edge requirements have a common witness. Separate witnesses would not justify the proof. The concentrated-case certificate alone gives no general solution in the dispersed case. For example the [known three-page book](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1) admits deletion of a spine endpoint and has the smaller four-thirds order. Shared edges, cycles through several base attachment points and networks of paths with multiple demands are outside the positive theorem unless a valid presentation is given. No general converse, finite list of orders, sharp leading constant, or determination of priority is asserted.
