#let ink = rgb("#172f46")
#let teal = rgb("#00675e")
#let orange = rgb("#a33d18")
#let quiet = rgb("#465c6a")
#let rule = rgb("#c4d4d4")
#let pale = rgb("#edf6f4")
#set document(title: "Frobenius seaweeds in the four classical families", author: "Matan Sokolovsky")
#set page(paper: "a4", margin: (top: 21mm, left: 22mm, right: 22mm, bottom: 22mm),
  header: [
    #set text(font: "DejaVu Sans", size: 8pt, weight: 600, fill: teal)
    FROBENIUS SEAWEEDS #h(1fr) TYPES A, B, C, D
    #v(-3pt)
    #line(length: 100%, stroke: 0.5pt + rule)
  ],
  footer: [
    #line(length: 100%, stroke: 0.5pt + rule)
    #v(-3pt)
    #set text(font: "DejaVu Sans", size: 8pt, fill: quiet)
    PROOF AND LEAN 4 FORMALIZATION #h(1fr) #context counter(page).display("1 / 1", both: true)
  ])
#set text(font: "Libertinus Serif", size: 11.7pt, fill: ink, lang: "en")
#set par(leading: 0.58em, justify: true)
#show raw: set text(font: "DejaVu Sans Mono", size: 8.7pt, fill: teal)
#show heading.where(level: 1): it => block(above: 0pt, below: 11pt)[
  #set text(size: 23pt, weight: "bold", fill: ink)
  #it.body
]
#show heading.where(level: 2): it => block(above: 13pt, below: 6pt)[
  #set text(size: 14.2pt, weight: "bold", fill: teal)
  #it.body
]
#let callout(body) = block(width: 100%, above: 11pt, below: 11pt, inset: (x: 13pt, y: 9pt),
  fill: pale, stroke: (left: teal + 2.2pt), body)
#let small(body) = block(above: 5pt, below: 6pt)[
  #set text(font: "DejaVu Sans", size: 8.6pt, fill: quiet)
  #set par(leading: 0.55em, justify: false)
  #body
]
#let tag(body) = text(font: "DejaVu Sans", size: 8pt, fill: orange, weight: "bold", body)
#let section(num, title) = [
  #tag(num)
  #v(7pt)
  #heading(level: 1, title)
]
#let ind = math.op("ind")
#let codim = math.op("codim")
#let rk = math.op("rank")
#let q = math.frak("q")
#let p = math.frak("p")
#let g = math.frak("g")

#section[01   /   THE RESULT][Frobenius seaweeds in the four classical families]

#text(font: "DejaVu Sans", size: 9.5pt, fill: quiet)[Matan Sokolovsky]
#v(4pt)

A Lie algebra $q$ is *Frobenius* if some functional $f in q^*$ makes the form $B_f (x,y) = f([x,y])$ nondegenerate. More generally its *index* is $ind q = min_(f in q^*) dim ker B_f$. Fix a split simple Lie algebra $g$ of rank $r$ with Cartan subalgebra $frak(h)$ and simple roots $Pi$. Every ordered pair $S,T subset.eq Pi$ gives the *standard seaweed* $q(S,T) = p_S inter p_T^-$, the intersection of the standard upper parabolic of $S$ with the standard lower parabolic of $T$. Let
$ N_X (r) = \#{(S,T) : q(S,T) "is Frobenius"} $
for $g$ of type $X_r$, $X in {A,B,C,D}$. In type A these are the block-triangular intersections in $frak(s l)_(r+1)$, and $N_A (r) = F(r+1)$ is #link("https://oeis.org/A230439")[OEIS A230439] ("contractible tight meanders of width $n$"), equivalently the number of ordered pairs of compositions of $n=r+1$ for which the product of the two block reversals is a single cycle. The first values are
$ F(1), F(2), dots = 1, 2, 6, 14, 34, 68, 150, 296, 586, 1140, dots $
We use $N_A (0) = 1$, $N_B (0) = N_C (0) = 0$, $N_D (0) = N_D (1) = 0$, and $D_2 = A_1 times A_1$.

#callout[
  *Theorem.* There are power series $E, M$ (from type A) and, for each $X$, power series $H_X, L_X$ with nonnegative integer coefficients, all convergent at $z = 50\/87$, such that
  $ sum_(r >= 0) N_X (r) z^r = H_X (z) + (2 L_X (z) E(z))/(1 - M(z)). $
  The equation $M(rho)=1$ has a unique positive root, and $lambda = 1\/rho$ satisfies $1.748648520 < lambda < 1.7486485248$. There are $R > rho$, $0 < theta < 1$ and $B >= 0$ such that for all four families and all $r >= 0$,
  $ abs(N_X (r) \/ lambda^r - C_X) <= B theta^r, quad C_X = (2 L_X (rho) E(rho))/(rho M'(rho)) > 0, $
  and $sum_r N_X (r) z^r - C_X \/ (1 - z\/rho)$ is analytic on $abs(z) < R$. Moreover $N_B = N_C$ term by term, and
  $ lim_(r -> oo) N_X (r) / N_Y (r) = L_X (rho) / L_Y (rho). $
]

So all four families grow at the same rate $lambda approx 1.74864852$, with a simple dominant pole, no polynomial factor and an exponentially small relative error. Only the prefactor depends on the family, through one terminal series $L_X$. In type A, $H_A = G$ and $L_A = E$, and the theorem reads $F(n) = c lambda^n (1 + O(theta^n))$ with $c = rho C_A = 2 E(rho)^2 \/ M'(rho)$.

Everything in the theorem except the eight-decimal interval for $lambda$ is proved in Lean 4 with Mathlib, starting from the matrix Lie algebras. Lean proves $lambda > 1.74$; the sharper interval is a separate certified integer computation (Section 06). Exact values are tabulated to $n = 200$ in type A and to rank 80 in types B, C and D (Section 07).

== Background

Seaweed (biparabolic) subalgebras of $frak(g l)_n$ were introduced by Dergachev and Kirillov, who computed their index by a meander graph [DK]. Panyushev defined them in any reductive Lie algebra and gave an inductive reduction of the index [Pa]. The general index formula in terms of Kostant cascades was conjectured by Tauvel and Yu [TY] and proved by Joseph [Jo]. Panyushev and Yakimova introduced meander graphs in types C and D, showed that types B and C have equal indices on corresponding pairs, and counted the Frobenius seaweeds of $frak(s p)_(2r)$ for $r <= 7$ [PY1, PY2]. Coll, Hyatt and Magnant give another meander model in type C [CHM], and Duflo and Yu count Frobenius seaweeds of $frak(s l)_n$ with a fixed number of parts [DY]. We make no priority claim for the index formula, the meander criteria or the equality of the B and C indices; for the index formula only the formal proof is new.

The asymptotics in type A have been studied before. Jibladze asked for them when he introduced the sequence [MO]. Elashvili, in joint work with Jibladze, announced a conjecture on their growth in 2014 [El]; their manuscript [EJ] is unpublished and we have not seen it. A 2023 talk by Jibladze on joint work with Elashvili and Zagier gives the base $1.748648 dots$ [Ji]. The type A growth rate is therefore their conjecture. What we add is a proof, the simple pole with an exponentially small error, the extension to types B, C and D with their prefactor ratios, exact counts, and a formal proof from the matrix definitions. We know of no published proof of these asymptotics, but we cannot exclude that [EJ] or later unpublished work contains one.

#v(14pt)
#section[02   /   DEFINITIONS][Matrix models and the index]

Work over a field $K$ of characteristic zero. A *row* of rank $r$ is a Boolean word of length $r$; a true letter marks an *omitted* simple root. A pair of rows $(a,b)$ gives $q = p_a inter p_b^-$, where $p_a$ contains the Borel subalgebra and the negative root spaces generated by the selected roots of $a$, and $p_b^-$ is defined symmetrically. There are $4^r$ pairs.

#block(above: 9pt, below: 9pt)[
  #set text(size: 10.8pt)
  #table(columns: (12%, 30%, 58%), inset: (x: 6pt, y: 5pt), stroke: (x: none, y: 0.45pt + rule),
    align: (center, left, left),
    [*Type*], [*Algebra*], [*Matrix model of $q(a,b)$*],
    [$A_r$], [$frak(s l)_(r+1)$], [trace zero, upper block-triangular for the composition of $a$, lower block-triangular for that of $b$],
    [$B_r$], [$frak(s o)_(2r+1)$], [$x^top J + J x = 0$ with $J$ antidiagonal symmetric, preserving two coordinate flags],
    [$C_r$], [$frak(s p)_(2r)$], [the same with $J$ antidiagonal alternating],
    [$D_r$], [$frak(s o)_(2r)$], [the same with $J$ symmetric; the fork roots $alpha_(r-1), alpha_r$ handled together])
]

In type A the omitted roots of a row are the cuts of a composition of $n = r+1$; block $k$ of the upper row allows entries $(i,j)$ with $i$ in an earlier or the same block as $j$. In types B, C, D omitting root $k$ (one-based, $k < r$ outside the fork) makes the flag contain the span of the first $k$ coordinates, and the opposite flag uses reflected coordinates. In D, neither fork omission adds a terminal space, both add the space of dimension $r-1$, and exactly one adds a maximal isotropic space of dimension $r$, exchanging the last coordinate with its mirror for the root $e_(r-1) + e_r$.

== The cascade formula

For a set $A$ of simple roots let $U_A$ be the span, in the real span of the roots, of the *Kostant cascade* of the subsystem generated by $A$: take the highest root of each connected component, discard all roots not orthogonal to it, and recurse. Write $U = U_S$ and $V = U_T$.

#callout[
  *Index formula* (Tauvel–Yu, Joseph). $ ind q(S,T) = codim(U + V) + dim(U inter V). $
  In particular $q(S,T)$ is Frobenius exactly when $U$ and $V$ are complementary.
]

The concrete spans are as follows, in coordinates $e_1, dots, e_r$ (in type A, in the sum-zero hyperplane of $RR^n$ spanned by $e_1, dots, e_n$).

- A block $[s,t]$ of a row, with reversal $sigma(i) = s+t-i$, contributes its *arcs* $e_i - e_(sigma(i))$ for $i < sigma(i)$.
- In B and C a row whose last selected roots form a tail $B_k$ or $C_k$ on the last $k$ coordinates contributes all $k$ coordinate vectors: the cascade of $C_k$ is ${2 e_i}$, and that of $B_k$ is $e_i plus.minus e_(i+1)$ on successive pairs, with $e_k$ for odd $k$. Hence *B and C have the same spans, and the same index, on every pair.*
- In D a tail $D_t$ ($t >= 2$) contributes $e_i plus.minus e_(i+1)$ on successive pairs, hence the first $2 floor(t\/2)$ tail coordinates. For odd $t$ the last coordinate stays free.

#v(14pt)
#section[03   /   THE INDEX][The index formula via cascades]

The formula is a known theorem [TY, Jo]; we only claim a formal proof. The argument used in Lean is elementary and avoids orbit classification and semi-invariants. We sketch it for $q = frak(n)_S^+ plus.o frak(h) plus.o frak(n)_T^-$ of dimension $n$, with $a = dim U$, $b = dim V$ and $c = dim(U + V)$. Let $w_A$ be the longest Weyl element of the subsystem of $A$, and put $delta = r + a + b - 2c$.

*1. Cascades and reflections.* The cascade roots are mutually orthogonal and the product of their reflections is $w_A$. In Euclidean coordinates $w_A = 1 - 2 P_A$, with $P_A$ the orthogonal projection onto $U_A$. Hence
$ ker(w_S - w_T) = (U inter V) plus.o (U^perp inter V^perp), quad dim ker(w_S - w_T) = delta = codim(U+V) + dim(U inter V). $

*2. Upper bound.* Choose root vectors $e_alpha$ and set $f_t (e_beta) = t^(abs("ht" beta))$ on the signed cascade roots of $frak(n)_S^+$ and $frak(n)_T^-$, and zero elsewhere. After rescaling each root input by $t^(-abs("ht" alpha))$, the Kirillov matrix converges as $t -> oo$: mixed-sign entries vanish, each noncascade root pairs with a unique partner of the same sign into an invertible $2 times 2$ block, and the Cartan meets the cascade roots in a block of rank $c$. The limit has rank $n - delta$, so $ind q <= delta$.

*3. The doubled Levi.* Let $frak(d) = frak(l)_S plus.o frak(l)_T$, with the difference of the two invariant forms. The two projections embed $q$ in $frak(d)$ as a Lagrangian subalgebra, since $dim frak(d) = 2n$ and the form vanishes on the image. Then $frak(d) \/ q tilde.equiv q^*$, and for $x in frak(d)$ the map $pi compose op("ad")(x)|_q$ is the Kirillov map of $f_x = ⟨ x, dot ⟩$. Every functional arises this way.

*4. One transformation.* Let $W$ be the product of the cascade reflection representatives in both Levis, and choose an integral grading element $h$ with $W h = -h$, positive on $X = frak(n)_S^+ plus.o frak(n)_T^-$ and negative on $Y = frak(n)_S^- plus.o frak(n)_T^+$. For $g = exp((log s) op("ad") h) W$ with suitable $s > 0$,
$ q + g q + frak(a) = frak(d), quad U_0 = q inter g q subset.eq frak(a), quad dim U_0 = delta, $
where $frak(a)$ is the doubled Cartan: the root parts of $q$ and $g q$ are complementary graphs, and on $frak(a)$ the obstruction is $ker(w_S - w_T)$.

*5. Differentiation.* Let $k = n - delta + 1$ and consider the $k$-minors of $pi Z|_q$ as polynomials in an endomorphism $Z$ of $frak(d)$. Left and right derivatives along $op("ad") x$ satisfy $[L_x, L_y] = -L_([x,y])$, $[L_x, R_y] = 0$ and $L_(g x) = R_x$ at $g$. Sorting the letters of any derivative word into $q$, $g q$ and $frak(a)$ shows that all derivatives of all these minors vanish at $Z = g$. Analyticity transports the vanishing to $exp(t op("ad") x)$ for every $x in frak(d)$, and the coefficient of $t^k$ is a $k$-minor of $pi compose op("ad")(x)|_q$. Hence every Kirillov rank is at most $n - delta$, and $ind q >= delta$.

*6. Fields.* The proof runs over $RR$. The structure constants in the matrix bases are rational, and a generic-rank argument moves the index to $QQ$ and then to every field of characteristic zero.

#small[In Lean the type A proof works with literal matrix units and block reversals (`LineUpper`, `LineLower`), and the B, C, D proof with the antidiagonal forms and coordinate flags (`BCDUpper`, `BCDLower`). The final statements are `Standard.matrix_index` and `Standard.rank_formula`. They use the explicit spans listed in Section 02; that these are the spans of the Kostant cascades is the classical computation recalled there, not a Lean theorem. `Standard.rank_formula` identifies the index with $dim q$ minus the maximal rank of $(f([b_i, b_j]))_(i j)$ in any basis.]

#v(14pt)
#section[04   /   COMBINATORIAL MODELS][Paths, pinned forests and the fork]

With the spans of Section 02, Frobenius means that the arcs of both rows, together with the tail coordinates, form a basis of the coordinate space. Draw the arcs as edges on vertices $1, dots, r$ (on $1, dots, n$ in type A), keeping parallel edges from the two rows separate. Every vertex lies on at most one arc per row, so components are paths or even cycles. A cycle gives dependent differences, and the differences on a tree with $v$ vertices span a space of dimension $v - 1$.

== Type A: a single meander path

The differences must span the $(n-1)$-dimensional sum-zero space, so the graph is a spanning tree, hence a single path. On a path the product $sigma_a sigma_b$ of the two block reversals moves two steps at a time and turns at the ends, so it has one orbit; on a cycle it has two. This recovers the Dergachev–Kirillov criterion: $(a,b)$ is counted by $F(n)$ exactly when $sigma_a sigma_b$ is an $n$-cycle (fixed points count as cycles, so $F(1) = 1$). A single path has exactly two odd blocks, and a common internal cut is impossible.

#align(center, image("joint.pdf", width: 93%))
#small[*A joint at vertex 5.* The upper row is $(1,4,4)$ and the lower row is $(4,4,1)$. The two orange cut marks adjacent to 5 separate the paths $1,4,3,2,5$ and $5,8,7,6,9$. Their shared vertex is counted once.]

== Types B and C: forests with pins

In each row the omitted roots among $alpha_1, dots, alpha_(r-1)$ are block endpoints. If $alpha_r$ is omitted the row is *full*, a composition of $r$; otherwise it is *short*, a composition of some $m < r$ followed by a tail of length $k = r - m$ whose coordinates are *pins*. Two full rows span only differences, and two short rows share the pin $e_r$, so exactly one row is short. With $r$ vectors on $r$ vertices the graph is a forest and each component needs exactly one pin:

#callout[
  *B/C criterion.* $q$ is Frobenius iff exactly one row is short and every component of the arc graph on $1, dots, r$ is a path containing exactly one of the $k$ pins.
]

By the remark in Section 02 the criterion, and therefore the index of every pair, is the same in B and C [PY1]. A forest has exactly $k$ odd parts.

== Type D: the fork rule and crossings

The omitted roots among $alpha_1, dots, alpha_(r-2)$ are block endpoints. If neither fork root $alpha_(r-1) = e_(r-1) - e_r$, $alpha_r = e_(r-1) + e_r$ is selected, the row ends with blocks at $r-1$ and $r$; if exactly one is selected it ends at $r$, and selecting only $alpha_r$ flips the sign of $e_r$, turning the arc at $r$ into a sum. These are full rows; a full composition ending in a part of size at least two arises twice. If both fork roots are selected the row is short with tail $D_t$, $t = r - m >= 2$, pinning the first $2 floor(t\/2)$ tail vertices; for odd $t$ the vertex $r$ is free.

Two short rows share the pin $r-1$. With one short row the criterion is that of B/C with the pins above: sign changes along a path turn sums into differences. With two full rows there are no pins and the graph must be a single cycle whose signs are inconsistent, which forces all parts even and opposite fork choices. Halving all parts turns such a cycle into a type A path on $r\/2$ vertices (compare [PY2, Proposition 5.2]), so these *crossings* number
$ X(r) = [2 | r, r > 0] dot 2 F(r\/2), quad sum_r X(r) z^r = 2 z^2 N_A (z^2). $

#v(14pt)
#section[05   /   RENEWAL][One kernel for all four families]

Encode a pair by a ternary word over ${0, A, B}$: the letter at position $i$ records whether a block of the upper row, of the lower row or of neither ends there. In type A the word has length $n - 1 = r$ (the internal gaps); in B, C, D it has length $r$ and includes the full row's endpoint. A *joint* is a pair of consecutive letters $A B$ or $B A$; in D only joints within the first $m$ letters are *eligible*. A word is *joint-free* if it has no eligible joint.

== Splitting at a joint

Suppose letters $j-1, j$ are $B, A$. Restrict to the vertices $1, dots, j$ and $j, dots$. In the left piece the last lower block becomes a singleton, in the right piece the first upper block does. Every edge is kept exactly once, and the pieces share only vertex $j$, which has degree at most one in each. Since $j - 1 <= m$, no pin lies left of $j$ (in type A the whole graph is one path), so every vertex of the left piece must reach $j$: the left piece is a single type A path, and the right piece satisfies the same criterion as the whole. Conversely any such path and terminal piece glue back. Splitting at the *last* eligible joint is unique and leaves a joint-free terminal piece. In type A this local gluing step also follows from the replacement rule of Archer, Geary and Laudone [AGL, Theorem 2.4]; the new part is the choice of the first or last joint, which yields the renewal equation below.

== The series

Give a type A word of length $k$ weight $z^k$ and a B, C or D word of rank $r$ weight $z^r$. All series below count admissible words only.

#block(above: 9pt, below: 9pt)[
  #set text(size: 10.8pt)
  #table(columns: (14%, 86%), inset: (x: 7pt, y: 5pt), stroke: (x: none, y: 0.45pt + rule),
    align: (center, left),
    [$G$], [Joint-free type A paths, including the empty word.],
    [$E$], [Joint-free type A paths beginning with $A$.],
    [$M$], [Joint-free type A paths beginning with $A$ and ending with $A$ or $B$.],
    [$V$], [All type A paths beginning with $A$; splitting at the first joint gives $V = E + M V$.],
    [$H_X$], [Joint-free terminal configurations of type $X$: $H_A = G$; in D, with sign multiplicity and including the crossings.],
    [$L_X$], [Joint-free terminals beginning with a specified cut colour (in D, with positive short endpoint): $L_A = E$.])
]

Row exchange swaps the two colours, and reflection identifies left pieces ending in a prescribed cut with paths counted by $V$. Hence, as formal power series,
#callout[
  $ N_X (z) = H_X (z) + 2 L_X (z) V(z) = H_X (z) + (2 L_X (z) E(z))/(1 - M(z)). $
]
For type A this is the first-joint split $sum_(n >= 1) F(n) z^n = z G(z) + 2 z E(z)^2 \/ (1 - M(z))$. Eliminating the common kernel $E\/(1-M)$ gives the *comparison identity*, which involves no division:
$ L_Y (N_X - H_X) = L_X (N_Y - H_Y). $
At rank 4 the four counts are $34, 22, 22, 22$ and at rank 5 they are $68, 52, 52, 56$, so only B and C coincide.

#v(14pt)
#section[06   /   ANALYSIS][The common simple pole]

== Growth of the joint-free series

Scan a type A word, tracking in each row the parity of the current block if it ended at the next gap. In two successive positions a joint-free word has at most seven patterns, and for any incoming parities exactly three of them close no odd block. With at most $j$ odd blocks left, the number $N(k,j)$ of joint-free words on $k$ gaps satisfies $N(k+2, j) <= 3 N(k,j) + 4 N(k, j-1)$, and induction gives
$ N(k,j) <= 3^(floor(k\/2)+1) (k+1)^j. $
Paths have two odd blocks, so $G, E, M$ converge for $abs(z) < 1\/sqrt(3)$.

For a terminal piece let $h$ be the number of odd blocks completed through the short endpoint, with current row endpoints $a <= b$. A path with two permanently open ends could never reach a pin, so
$ h <= b - a . $
After sixteen odd blocks every colour change therefore has distance at least sixteen. Encode the word by a type A prefix up to the sixteenth odd block (budget 18), a script of skips and cuts priced by distance, and a few bits for the tail, which past the short endpoint consists of singletons except possibly a last block of size 2 or 3 in D. Counting scripts by $S(t) = 1 + 3 S(t-2) + S(t-16) + S(t-17)$ gives, with $q = 26\/15$,
$ 0 <= L_X (r) <= H_X (r) <= 36002 thin q^r (r+1)^(20). $
Since $q dot 50\/87 < 1$, all series converge absolutely at $50\/87$.

== A finite certificate places the root

Let $t_k <= M_k = [z^k] M$ be the following lower bounds, each given by explicit witness words.

#block(above: 8pt, below: 8pt)[
  #set text(size: 10.8pt)
  #table(columns: (10%,) + (9%,)*10, align: center, stroke: (x: none, y: 0.4pt + rule),
    fill: (x,y) => if calc.even(y) {pale}, inset: 4pt,
    [$k$],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],
    [$t_k$],[1],[0],[0],[1],[0],[3],[0],[4],[2],[13],
    [$k$],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],
    [$t_k$],[4],[14],[14],[49],[30],[73],[58],[181],[154],[324])
]

The 925 witnesses are binary strings with first and last bit 1 and no two consecutive 1s, placing each 1 in row $A$ at odd positions and in row $B$ at even positions, kept when the product has one orbit. Exact arithmetic gives $M(50\/87) >= sum_(k <= 20) t_k (50\/87)^k > 1.003$. Since $M(0) = 0$ and $M$ increases, $M(rho) = 1$ has a unique positive root, and $lambda = 1\/rho > 87\/50 = 1.74$.

== The pole and the error term

All coefficients of $M$ are nonnegative and $M_1 = 1$. If $abs(z) <= rho$ and $M(z) = 1$, equality in the triangle inequality forces $z = rho$. As $M'(rho) > 0$ the zero is simple, and the numerator $2 L_X (rho) E(rho)$ is positive since $L_X$ has a positive coefficient. Zeros of $1 - M$ are isolated, so, as in the supercritical sequence schema [FS, §V.2], for some $R > rho$ common to the four families,
$ N_X (z) = C_X / (1 - z\/rho) + h_X (z), quad C_X = (2 L_X (rho) E(rho))/(rho M'(rho)), $
with $h_X$ analytic on $abs(z) < R$. Cauchy's estimate gives $N_X (r) rho^r = C_X + O(theta^r)$ with $theta = rho\/R$, and therefore $N_X (r) \/ N_Y (r) -> C_X \/ C_Y = L_X (rho) \/ L_Y (rho)$.

#small[*The real route used in Lean.* Write $P = M(rho z)$, $D = N_X (rho z)$, $T = (1 - P)\/(1 - z)$ and $U = (1 - z) D$. Then $T U = J = (1 - P) H_X (rho z) + 2 L_X (rho z) E(rho z)$, and $P, J, T$ are absolutely summable with weights $s^k$ for some $s > 1$; $T(1) = rho M'(rho) > 0$. For $0 < a < P_1$ put $Q = (P - a z)\/(1 - a z)$ and $S = Q - d z T$ with small $d > 0$, so that $sum abs(S_k) s^k < 1$. From $1 - S = L T$ with $L = (1 - z)\/(1 - a z) + d z$ we get $U = S U + L J$, and induction bounds $s^k abs(U_k)$. Thus $D_k = rho^k N_X (k)$ approaches $U(1) = J(1) \/ T(1) = C_X$ exponentially. The meromorphic continuation follows afterwards.]

== Constants

The theorem needs only $lambda > 1.74$. A separate computation (`lean/numerics/Fold.cpp`, proof in `Fold.md`) tracks the matchings of partially drawn paths, merges the 1,492,611 states with equal matchings and bounds every omitted continuation in outward-rounded 128-bit arithmetic. With $D = 2^(60)$ it gives $D M(1\/1.748648520) >= 1152921505523083041 > D$ and $D M(1\/1.7486485248) <= 1152921502508059904 < D$, hence
#callout[
  $ 1.748648520 < lambda < 1.7486485248. $
]
The exact values give numerical estimates of the prefactors, not certified: $C_A approx 14.27865$, so $c = rho C_A approx 8.16553$ for $F(n) tilde.op c lambda^n$, from $n$ near 200. In B, C and D the values to rank 80 still converge visibly, roughly like $0.88^r$; extrapolation gives $C_B = C_C approx 48.38$ and $C_D approx 61.14$, uncertain in the last digit, so $N_B \/ N_A -> L(rho)\/E(rho) approx 3.39$ and $N_D \/ N_A approx 4.28$.

#v(14pt)
#section[07   /   EXACT VALUES][Computation and validation]

== Algorithm

The counts are computed by Panyushev's reduction [Pa] on pairs of residual compositions. For unequal head parts $q < y$, put $d = y - q$ and $b = q mod d$; drop $q$ and replace $y$ by the two parts $d - b$ and $b$, omitting zeros. This preserves the index and, in B, C, D, the tail. Equal heads split off a summand of positive index (in B, C, D they isolate a pin-free prefix). A type A pair is Frobenius when it reduces to $((1),(1))$; a forest when it reaches an empty short row opposite $1^k$, or in D with $r$ free opposite $1^* (2 | 3)$.

The dynamic program works modulo a 24-bit prime. Type A uses an echelon basis of suffix distributions for each remaining budget and odd count. One set of forest passes serves B, C and D. Write $K_e, K_o$ for the ordered counts with every tail vertex pinned, by parity of the positive deficit $k$, and $H$ for odd $k >= 3$ with the last vertex free, before choosing signs. Then
$ N_B = N_C = K_e + K_o, quad N_D (r) = 2 K_e (r) - K_o (r-1) + 2 H(r) + X(r). $
The factor 2 is the fork sign of the full row; a full row ending in a singleton has only one sign. With even deficit those configurations correspond to $K_o (r-1)$ by removing that singleton, and with odd deficit a final singleton would isolate the free vertex. The kernels use AVX2 and OpenMP, with an optional CUDA path.

== Folding a forest into a path

Double every part of both rows. Append $T_k = (1, underbrace(2 dots 2, k-1), 1)$ to the short row, or $T_(k-1)$ followed by a part 2 for $H$. This gives a bijection onto type A paths on $2r$ vertices with the indicated ending and all other parts even. The first singleton marks the split, so removing the ending and halving recovers both rows. Both odd parts lie in the ending, leaving the prefix ungraded.

Indeed a doubled reversal exchanges copies across each old edge and joins the two copies of each odd centre. The final 2 for $H$ likewise joins the copies of the free vertex. Before adding the twos between pins, a cycle or a pinless path lifts to closed components, and a one-pin path to a strand between copies of its pin. The twos concatenate these strands in order. Conversely the exposed ends lie consecutively on the boundary of the unfilled side, so their matching is noncrossing. A path joining pins $i < j$ would give two strands between their copies, the inner one joining ends $2i$ and $2j-1$. All intervening ends match internally. The added twos pair this entire interval internally too, closing a cycle.

== Sharing suffixes across ranks

Let $X_0$ be the sum of all words in positive parts, including the empty word. Start with $X_0 ⊗ X_0$ and give each reduction weight $z^q$. Degree plus the weight of either word is invariant, so terms exceeding the budget on either side may be discarded. A terminal of degree $t$ and remaining weight $k$ counts at rank $t+k$. Only the word weight determines deficit parity.

Put the row losing its head first, restoring the other orientation by symmetry. Group the results by its suffix $X_i$ and the new opposite head $a = d-b$. The opposite suffix is either $X_j$ directly or, for $b>0$, the letter $b$ followed by $X_j$. Factor the row $R_(i a)$ of coefficients of the latter words over formal series,
$ R_(i a) = sum_(p>0) L_(i a,p) C_p, quad X_p = sum_(b,j) C_(p,b j) b X_j. $
Thus $L_(i a,p)$ adds to the coefficient of the direct suffix $X_p$. The word equations are well defined by length.

At degree $t$ the reductions use only earlier degrees since $q>0$. Subtract known products and eliminate against $C_p(0)$ in creation order. When a residual first survives at degree $w$ with pivot coefficient $c$, define the new $C_p$ as the *whole residual series* divided by $c z^w$. Its originating row has multiplier $c z^w$, and all other multipliers of this pivot start at degree at least $w$. Hence at $t>w$ first extend these originating rows in creation order to obtain $[z^(t-w)] C_p$. Each uses only earlier pivots, even for equal birth degrees. The remaining rows can now be eliminated.

For truncation, bound the cost of $X_j$ below by zero for $j=0$ and one otherwise. Refine by taking the minimum of $s+b$ plus the child bound for each known term $z^s b X_i$, charging at least $s+1$ for unseen degrees from $s$ onwards. Coordinates over budget may be filled with zeros in a pivot, since every later elimination uses that same extension and keeps the residual. Only $X_0$ contains the empty word, so it suffices to test its partner against $1^k$ and $1^* (2 | 3)$.

== Certificates

Residues are combined by the Chinese remainder theorem. The number of primes is fixed in advance by a proved interval for each value. For the first 64 ranks, prefix and tail bounds count configurations ignoring connectivity. Beyond that the renewal of Section 05 is used: with $M_1, dots, M_(64)$ exact and majorants for the unknown joint-free coefficients, each new value lies in an interval of width below $2^(143.64)$ in type A (six primes) and below $2^(167.74)$ in the forests (seven primes at rank 200). No growth estimate enters.

== Validation

- Type A agrees with the OEIS b-file for $n <= 100$ and with the 111 terms in [MO]; the values for $112 <= n <= 200$ come only from this computation.
- All 89,478,477 ordered pairs through rank 12 in all four types were classified by three independent programs: cascade ranks from the root systems, the graph criteria, and the joint decomposition with the terminal codes. All agreed, and the 48 counts match the data.
- A separate computation from matrix brackets (symbolic Pfaffians) agrees on all 349,516 pairs of positive rank through 8.
- $N_B (r) = N_C (r)$ is twice Table 1 of [PY1] for $r <= 7$.
- `python3 code/a230439.py --test` rebuilds both kernels and checks every type through rank 32.

#block(above: 9pt, below: 9pt, breakable: false)[
  #set text(size: 10.2pt)
  #table(columns: (8%, 30%, 31%, 31%), align: (right, right, right, right), stroke: (x: none, y: 0.4pt + rule),
    fill: (x,y) => if y == 0 {pale}, inset: 4pt,
    [$r$], [$N_A (r) = F(r+1)$], [$N_B (r) = N_C (r)$], [$N_D (r)$],
    [0], [1], [0], [0],
    [1], [2], [2], [0],
    [2], [6], [4], [4],
    [3], [14], [10], [14],
    [4], [34], [22], [22],
    [5], [68], [52], [56],
    [6], [150], [112], [128],
    [7], [296], [244], [268],
    [8], [586], [512], [584],
    [9], [1140], [1060], [1190],
    [10], [2182], [2164], [2514],
    [11], [4130], [4344], [4944],
    [12], [7678], [8660], [10114],
    [20], [901014], [1562398], [1872156],
    [40], [72719208250], [216293184780], [270100736088],
    [80], [372297678714099281570], [1260072944976529423936], [1592145509900253561094])
]
#small[Consistency at small rank: $B_1 = C_1 = A_1$, $D_2 = A_1 times A_1$ gives $2 dot 2$, and $D_3 = A_3$ gives $F(4) = 14$. The complete tables are `data/values.csv` ($n <= 200$), `data/values-BC.csv` and `data/values-D.csv` ($r <= 80$).]

#v(14pt)
#section[08   /   VERIFICATION][What Lean checks]

The project uses Lean 4.19.0 and Mathlib v4.19.0. Every theorem below depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry` and no native evaluation. The 925 witnesses are checked by `decide +kernel`. The statement files `EndToEnd.lean` and `EndToEndBCD.lean` restate the main results with literal matrices, block reversals, the form equation, coordinate flags and an arbitrary functional $f$ on all matrices applied to $x y - y x$.

#block(above: 9pt, below: 9pt)[
  #set text(size: 10.2pt)
  #table(columns: (36%, 64%), inset: (x: 6pt, y: 5pt), stroke: (x: none, y: 0.4pt + rule),
    align: (left, left),
    [*Claim*], [*Lean theorem*],
    [Index formula with the spans of Section 02, all four families, every field of characteristic zero], [`Standard.matrix_index`, `Standard.rank_formula`],
    [Matrix model of B, C, D], [`Standard.standard_flags`],
    [Type A: Frobenius iff one orbit of $sigma_a sigma_b$], [`Standard.Line.parabolic_orbit`],
    [Frobenius iff the combinatorial test], [`Standard.matrix_frobenius`],
    [Count equals the model count], [`Standard.count_frobenius`, `Standard.canonical`],
    [B and C have equal index on every pair], [`Standard.bc_index_eq`, `TypeB.equal_C`],
    [Terminal codes are complete], [`Cert.c_complete`, `Cert.d_complete`],
    [Splitting at a joint preserves the test], [`JR.C_joint`, `JR.D_joint`],
    [Crossing count in D], [`TypeD.crossing_count`],
    [Renewal identity; comparison identity], [`Boundary.generating_function`, `Boundary.comparison`],
    [Root: existence, uniqueness, $lambda > 1.74$], [`lower`, `unique_positive_root`, `growth_lower`],
    [Estimate, positive constant, simple pole], [`Boundary.estimate`, `Boundary.dominant_pole`],
    [Ratio limits], [`Boundary.relative_limit`],
    [The theorem for all four families, with common $theta, B, R$], [`Family.unified`],
    [Type A in the vertex index $n$], [`main_result`, `dominant_pole`, `TypeA.prefactor_eq`],
    [End-to-end statements], [`A230439.count`, `A230439.BCD.count`])
]
#small[Names are in the namespace `Seaweed` except the end-to-end ones. The Lean constant is $2 L_X (rho) E(rho) \/ sum_k k M_k rho^k$, and $sum_k k M_k rho^k = rho M'(rho)$. Run `lake env lean Audit.lean` in `lean/` to print the statements and their axioms.]

== Formal and informal parts

*Formal:* the index formula from the matrix definitions, with the explicit spans of Section 02; the meander, forest and fork criteria; the identification of each count with its model; the renewal and comparison identities; existence and uniqueness of $rho$ with $lambda > 1.74$; the uniform exponential estimate, the simple dominant pole on a common disk and the ratio limits.

*Outside Lean:* the fold and series algorithm of Section 07, the identification of those spans with Kostant cascades (a standard computation), the interval $1.748648520 < lambda < 1.7486485248$ (a certified integer computation), the exact values beyond what Lean evaluates (the program of Section 07 with its CRT and interval certificates, cross-checked as described), and the numerical prefactors, which are estimates.

#v(14pt)
#section[09   /   OPEN PROBLEMS][What remains]

- *D-finiteness.* Is $sum F(n) z^n$ D-finite? A written argument, with exact computations and needing independent review, excludes every eventual polynomial-coefficient recurrence of shift order at most ten.
- *Closed form.* A written construction, building on the arithmetic-term technique of [PS], gives a fixed expression for $F(n)$ of size independent of $n$, using addition, subtraction, multiplication, integer powers and floor division. It is impractical, and says nothing about a short special-function expression.
- *The secondary singularity.* In type A a computer-assisted, written argument places exactly one further pole in $abs(z) <= 0.678$, a simple negative pole $xi$ with $-0.676 < xi < -0.674$, which would give the optimal error $theta approx rho\/abs(xi) approx 0.85$. In B, C and D the terminal factors $L_X, H_X$ may contribute nearer singularities: the data to rank 80 suggest corrections decaying like $0.88^r$. Locating them, and proving the prefactors $C_X$ to more digits, is open.
- *Prefactor ratios.* Is there a closed expression for $L(rho)\/E(rho)$ or $L_D (rho)\/E(rho)$?
- *Further exact values.* Ranks beyond 80 in B, C and D need far more memory than the type A computation to rank 200.

== References

#set par(justify: false)
#set text(size: 10.5pt)
- [AGL] K. Archer, A. Geary, R. P. Laudone, Seaweed algebras with restricted part sizes, arXiv:2512.05890 (v3, 2026).
- [CHM] V. E. Coll, M. Hyatt, C. Magnant, Symplectic meanders, _Comm. Algebra_ 45 (2017), no. 11, 4717–4729, doi:10.1080/00927872.2016.1278012.
- [DK] V. Dergachev, A. Kirillov, Index of Lie algebras of seaweed type, _J. Lie Theory_ 10 (2000), no. 2, 331–343.
- [DY] M. Duflo, R. W. T. Yu, On compositions associated to Frobenius parabolic and seaweed subalgebras of $frak(s l)_n (k)$, _J. Lie Theory_ 25 (2015), no. 4, 1191–1213, arXiv:1409.7554.
- [EJ] A. Elashvili, M. Jibladze, Combinatorics of biparabolic Lie subalgebras of the $A_n$ series, unpublished manuscript, cited as [EJ] in V. Delecroix, Asymptotics of lieanders with fixed composition sizes, arXiv:1812.03912.
- [El] A. Elashvili, Asymptotic behaviour of Lieandric numbers (joint work with M. Jibladze), abstract, 30th International Colloquium on Group Theoretical Methods in Physics (Group30), Ghent, July 2014, Book of Abstracts, p. 44.
- [FS] P. Flajolet, R. Sedgewick, _Analytic Combinatorics_, Cambridge University Press, 2009.
- [Ji] M. Jibladze, Questions in combinatorics arising from the index of certain series of Lie algebras (report on ongoing work with A. Elashvili and D. Zagier), slides, Oberseminar Algebra, Universität Jena, 13 June 2023, #link("https://rmi.tsu.ge/~jib/talks/Jena2023/Jibladze.pdf")[rmi.tsu.ge/\~jib/talks/Jena2023/Jibladze.pdf].
- [Jo] A. Joseph, On semi-invariants and index for biparabolic (seaweed) algebras, I, _J. Algebra_ 305 (2006), no. 1, 487–515, doi:10.1016/j.jalgebra.2005.12.029.
- [MO] M. Jibladze, "Special" meanders, MathOverflow question 146802, 3 November 2013, #link("https://mathoverflow.net/q/146802")[mathoverflow.net/q/146802].
- [Pa] D. I. Panyushev, Inductive formulas for the index of seaweed Lie algebras, _Mosc. Math. J._ 1 (2001), no. 2, 221–241.
- [PS] M. Prunescu, L. Sauras-Altuzarra, Computational considerations on the representation of number-theoretic functions by arithmetic terms, _J. Logic Comput._ 35 (2025), no. 3, exaf012, doi:10.1093/logcom/exaf012, arXiv:2407.12928.
- [PY1] D. Panyushev, O. Yakimova, On seaweed subalgebras and meander graphs in type C, _Pacific J. Math._ 285 (2016), no. 2, 485–499, doi:10.2140/pjm.2016.285.485, arXiv:1601.00305.
- [PY2] D. Panyushev, O. Yakimova, On seaweed subalgebras and meander graphs in type D, _J. Pure Appl. Algebra_ 222 (2018), no. 11, 3414–3431, doi:10.1016/j.jpaa.2017.12.015, arXiv:1702.07879.
- [TY] P. Tauvel, R. W. T. Yu, Sur l'indice de certaines algèbres de Lie, _Ann. Inst. Fourier_ 54 (2004), no. 6, 1793–1810, doi:10.5802/aif.2066.
- OEIS Foundation, The On-Line Encyclopedia of Integer Sequences, A230439 (contributed by M. Jibladze, 2013), #link("https://oeis.org/A230439")[oeis.org/A230439].

#v(8pt)
#small[OpenAI ChatGPT/Codex and Anthropic Claude assisted with the proof, formalization, code, computations and writing. Manuscript licensed CC BY 4.0. Source, Lean proof, code and data: #link("https://github.com/matan-omko/a230439")[github.com/matan-omko/a230439].]
