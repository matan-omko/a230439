# Ordered Frobenius seaweeds of type D

We count ordered pairs of subsets for the fixed Cartan and Bourbaki simple roots. No diagram automorphism is quotiented out. The index calculation is over an algebraically closed field of characteristic zero.

## From roots to pins and signed edges

Use [Panyushev and Yakimova, *On seaweed subalgebras and meander graphs in type D*](https://arxiv.org/pdf/1702.07879#page=13), equations (4.2)–(4.4). In the Tauvel–Yu–Joseph formula, write $a,b$ for the dimensions of the two cascade spans and $c$ for the dimension of their sum. The index equals
$$
(r-c)+(a+b-c).
$$
Thus the two cascade bases together must be a basis of the ambient coordinate space. This applies to the semisimple case $D_2$ by taking the two $A_1$ factors separately.

In each row use the missing simple roots among indices $1,\ldots,r-2$ as right endpoints of blocks on $1,\ldots,r$. Write $m$ for the latest such endpoint, initially zero. The fork consists of $e_{r-1}-e_r$ and $e_{r-1}+e_r$.

* If neither fork root occurs, finish the row with endpoints $r-1,r$. If exactly one occurs, finish at $r$. These are **full rows**. Reflect each block, taking $e_i-e_j$ for every reversal edge $i<j$. When only the plus fork occurs, flip the sign of coordinate $r$, making the edge incident to $r$ a sum. Consequently every full composition has multiplicity two except those ending in 1, which have multiplicity one.
* If both occur, stop at $m$. These **short rows** are arbitrary compositions of $m=r-t$ with $t\ge2$, including the empty composition at $m=0$. The last Levi factor is $D_t$. Its cascade contains both sums and differences on successive coordinate pairs. Change basis within each pair to the two individual coordinate vectors. Draw these vectors as pins on $m+1,\ldots,m+2\lfloor t/2\rfloor$. Odd $t$ leaves $r$ free.

All earlier blocks are ordinary type A components. These rules are reversible, including the sign choice. Two short rows both pin $r-1$, violating independence.

With one short row, cycles cannot touch $r$, so their difference vectors are dependent. Each remaining component is a path, with singletons allowed. Changing coordinate signs down a path converts every signed edge to a difference up to scalar. A path on $v$ vertices contributes $v-1$ independent differences and needs exactly one pin to give a basis. This proves the forest criterion and shows both choices of the full-row sign work whenever available.

With two full rows there are no pins. Every component must be a cycle, since a path lacks one vector. This forces all parts even. A cycle gives a basis exactly when its edge equations have inconsistent signs around the cycle, forcing all coordinates of an orthogonal vector to vanish. Hence there is just one cycle and opposite fork choices at $r$. See also [Proposition 5.2](https://arxiv.org/pdf/1702.07879#page=20). Halve all parts. Each original reversal interchanges odd and even positions and induces the halved reversal on the indices of consecutive pairs. The product on odd positions is the product of the halved reversals. Each original alternating cycle gives exactly one orbit there, including a double edge. Thus the crossing count is
$$
X(r)=[2\mid r]\cdot 2F_A(r/2).
$$

## Reduction and exact counts

Write $K_e,K_o$ for ordered forest counts with every tail vertex pinned, by even or odd positive deficit. These are the two parity classes of B and C by [Panyushev and Yakimova, type C](https://arxiv.org/pdf/1601.00305), Theorem 3.2 and §§4–5. In their reflected graph a path with one pin doubles to a stable path, two pins close a cycle, and no pins give two exchanged paths. The same index formula holds in B. Let $H$ count odd deficits at least three with the last vertex free. These three counts ignore sign multiplicities.

Equal heads isolate a pin-free prefix. For unequal heads $q<y$ put $k=y-q$, $b=q\bmod k$. Drop $q$ and replace $y$ by $(k-b,b)$, omitting zero. This preserves the tail and all its incidences after contraction. To see this, number the surviving positions of the larger head $q+j$ with $1\le j\le k$. Its reflection sends $q+j$ to $p=k+1-j$. If still in the deleted prefix, alternating the smaller and larger reflections advances $p$ by $k$ until it exits. The surviving partner $q+j'$ therefore has
$$
j'\equiv 1-j-q\pmod k,\qquad 1\le j'\le k.
$$
This is reversal separately on the first $k-b$ and last $b$ positions. A fixed point encountered on the way turns the walk back, giving an absent edge in the contracted graph. No component disappears inside the deleted prefix, since iterating the smaller then larger reflection there advances by $k$, even when a reflection fixes its input. Equivalently each deleted chain is suppressed or becomes a free end. No pin is deleted. Repeating this procedure costs at most the original rank in steps.

When the short row is empty, all pins force singleton parts in the fully pinned case. With $r$ free, it must be joined to a pin and every other edge between pins is forbidden. Hence precisely $1^*(2\mid3)$ works. For an odd deficit a final singleton in the original full row would isolate the free vertex. For an even deficit it isolates a pin. Removing that singleton gives a bijection to $K_o(r-1)$, inverted by appending a singleton. Therefore
$$
\boxed{F_D(r)=X(r)+2K_e(r)-K_o(r-1)+2H(r).}
$$
No sign needs to be carried during reduction. $K_e,K_o$ are the two deficit-parity classes of the B/C count; $X,K_e,K_o,H$ are all computed by the same reduction DP as types A, B, C.

## Last joint and rank indexing

For the one-short-row case encode all block endpoints, including the full endpoint $r$, as a ternary word of length $r$. A common endpoint would separate a pin-free prefix. Keep the sign bit. Put $m=r-t$ and consider joints **only in the first $m$ letters**. A joint means opposite cuts at gaps $j-1,j$.

Split there into a type A gap word of length $j-1$ and a D word of rank $r-j+1$. The two pieces share vertex $j$. The cut at $j-1$ gives a singleton at the left piece's right end in that row. The cut at $j$ gives a singleton at the right piece's left end in the opposite row. Each edge is retained exactly once. Since $j\le m$, all pins lie strictly to the right. Every vertex in the left piece must connect to $j$, so the left piece is a single path. Pruning that path down to $j$ preserves the right forest. Conversely one can attach any such path at $j$ without merging pins or forming a cycle. The short endpoint becomes $m-j+1\ge1$, deficit is unchanged, and availability of the full-row sign is unchanged since the cut at $r-1$ is retained.

Let $J$ count joint-free D forests with their signs **plus** the crossings. Let $I$ count just the joint-free forests with positive short endpoint and first letter a specified cut colour. Take the last eligible joint. The right piece is counted by $I$ after normalizing its first colour. Reflect and colour-normalize the left piece to obtain a type A path beginning with a specified cut, counted by $V$. The colour of the joint and the two normalized pieces recover the whole pair. The positive short endpoint condition ensures this joint is eligible after gluing. Thus, with rank as degree for D and gap count for A,
$$
D(z)=J(z)+2I(z)V(z)=J(z)+\frac{2I(z)E(z)}{1-M(z)}.
$$
This describes exactly the disjoint union called `Normal` in Lean. The rank-three pair short $(1)$ and full $(3)$ shows $I_3>0$.

## A finite description of the boundary

Write $q=26/15$. We prove
$$
0\le I_r\le J_r\le36002\,q^r(r+1)^{20}.
$$
The crossing contribution is at most $2\cdot 3^{\lfloor r/2\rfloor}\le2q^r$ by the type A ternary alphabet.

For a forest, let $h$ count odd completed blocks in the two original rows. In total there are $t$ missing short-row incidences in the tail and one missing incidence per odd block. Each path has two missing incidences and exactly one pin. Consequently the total number of odd parts is $t$ for even deficit and $t-2$ for odd deficit. In particular any partial count $h$ is at most $t$.

Sweep block endpoints through $m$. With rows drawn to endpoints $a\le b\le m$, the only missing incidences on $[1,b]$ are the $h$ permanent ones at odd centres and $b-a$ open ones in the unfinished row. A path cannot have two permanent ends, since it would be closed off from all pins. Thus
$$
h\le b-a.
$$
At a change of colour between successive cuts, $b-a$ is their distance. Once 16 odd parts have closed, every subsequent colour change through $m$ therefore has distance at least 16.

For a joint-free forest take the prefix ending at the sixteenth odd closure or at $m$ if it never occurs. Its length $i$ can be zero. With implicit closure as a type A gap word, at most two additional odd parts appear. The two-gap bound of type A with budget 18 gives at most
$$
3^{\lfloor i/2\rfloor+1}(i+1)^{18}\le3 q^i(i+1)^{18}
$$
such prefixes. The remaining letters through $m$ are decoded by the following instructions, shared with type C (`TypeC.Code`, see [PROOF-B-C.md](PROOF-B-C.md)).

* A skip prints two blanks, costing 2.
* Print a same-colour cut immediately or after one blank, costing 2 either way. Prepending skips encodes distance $d$ for $d+(d\bmod 2)$ units. Each extra unit corresponds to a distinct odd block.
* Print a changed-colour cut after 15 or 16 blanks, costing 16 or 17. With skips this covers all required switches at exact distance cost.

The script budget is at most $m-i+t=r-i$. For budget $s$ the number of scripts is bounded by $1000 q^s$, by induction using the empty script, the three instructions of cost two and the two longer instructions. Indeed
$$
1+1000(3q^{-2}+q^{-16}+q^{-17})<1000.
$$

After $m$ specify the full colour and the number of blanks before its first remaining endpoint. All blocks **after that endpoint** lie entirely in the tail, so every one must be a singleton except possibly the last. For odd deficit the last may have size 2 or 3, as any larger such block joins two pins. Temporarily replace this exceptional final block by singletons. Thus the decoder can print only full-colour endpoints after the blanks. Erasing zero, one or two penultimate cuts restores the actual word. This covers $m=0$ as well, using the first endpoint as given. The sign is one further bit.

There are at most $r+1$ prefix lengths, $2(r+1)$ choices of colour and blank count, three restoration choices and two signs. Multiplying the bounds gives $36000 q^r(r+1)^{20}$ for the forest term. The code need not be unique. In Lean the existence of a code is required, and each distinct word with its sign is counted just once. Validity is checked independently by reduction. The construction proves that adding this existence condition removes no valid word.

## Asymptotic theorem

Since $q(50/87)<1$, both boundary series converge absolutely at $50/87$. The type A proof gives the same convergence for $E,M$ and a unique positive root $M(\rho)=1$ with $\rho<50/87$, using its 925 explicit witnesses. With $M_1=1$, nonnegative coefficients and equality in the triangle inequality force $z=\rho$ for any solution of $M(z)=1$ in the closed disk of radius $\rho$. The derivative $M'(\rho)$ is positive, and $I_3,E_1>0$. The pole is simple and cannot cancel. Analyticity on a larger disk and isolation of zeros allow a circle of radius $R>\rho$ enclosing no other pole. Removing the principal term and applying Cauchy's estimate gives
$$
F_D(r)=\rho^{-r}\left(c_D+O((\rho/R)^r)\right),\qquad
c_D=\frac{2I(\rho)E(\rho)}{\rho M'(\rho)}>0.
$$
There is no polynomial factor. In particular the growth rate equals the type A rate, with the same certified lower bound $87/50$.

The Lean source starts at the finite model in last-joint form. It uses `Renewal.exponential_boundary` (the type A renewal theorem with an independent outer factor, in `lean/IndexOne/Exponential.lean`), then the type A `analytic_remainder` and `pole_order` lemmas. The Lie-theoretic identification, contraction, last-joint bijection and completeness of the code above are mathematical proofs outside Lean. The formal source (`lean/IndexOne/TypeD.lean`) has not been compiled.
