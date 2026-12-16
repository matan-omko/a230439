# Frobenius seaweeds in types B and C

Types B and C share one combinatorial model, one count and one proof. Lean: `IndexOne/TypeC.lean` (the last-joint model), `IndexOne/TypeB.lean` (pairs of root indicators to that model) and `IndexOne/Marked.lean` (gluing lemma).

## Index and the forest criterion

Use Bourbaki numbering and ordered pairs $(S,T)$ of subsets for standard seaweeds containing the fixed Cartan. In a row for $S$, take the indices outside $S$ as successive right endpoints of blocks, starting at zero. Thus the row is a composition of any integer from zero through the rank $r$; there is no implicit cut at $r$, and a missing last simple root gives a full composition. Repeat for $T$.

The index input is [Panyushev and Yakimova, *On seaweed subalgebras and meander graphs in type C*](https://arxiv.org/pdf/1601.00305), §§2–3, Theorem 3.2, Lemmas 4.1–4.3, §5 and its Conclusion. Their type B and C index functions coincide on these coordinates: the inductions are identical, with the same parabolic base
$$
r-\sum_i a_i+\sum_i\lfloor a_i/2\rfloor .
$$
So the identity on the two cut sets preserves the index **pair by pair**, and $F_B(r)=F_C(r)$.

Draw each block reversal by edges between distinct reflected vertices, retaining parallel edges. On $2r$ vertices extend each partial row by a central block twice its deficiency and then its reflected row. The index counts cycles plus half the number of paths moved by central reflection. At $r>0$ exactly one row must be full for index zero: two deficient rows give a central cycle (parallel central edges), and two full rows give disjoint reflected halves.

Write the short endpoint as $m=r-k$, with $k\ge1$. In the left half the last $k$ vertices have no short-row edges; call them pins. The full diagram joins each pin to its copy. Thus a half-cycle survives, a path with no pin is duplicated, and a path with two pins closes into a cycle. A path with one pin doubles into a stable path. This proves the **forest test**: every component of the half-graph on $r$ vertices must be a path with exactly one pin, singletons included (also Lemmas 4.2–4.3 of the cited paper). In particular there are $k$ paths. The $2k$ missing edge incidences consist of $k$ absent short-row incidences and one for each odd part, so there are exactly $k$ odd parts. A common cut isolates a nonempty pin-free initial interval, so common cuts never occur.

## Reduction

For head parts $q<y$ put $d=y-q$, $b=q\bmod d$. Drop $q$, replace $y$ by $(d-b,b)$ omitting zero, and drop the rank by $q$. This is §3, Step 2 and Remark 3.1 of the cited paper: a step with $q>d$ subtracts $d$ from both heads, preserving the difference, and at $q\le d$ the final step replaces the larger head by $(d-q,q)$, giving $(d)$ if $q=d$. Each sum loses $q$, preserving the deficit. Equal heads yield a positive-index direct summand. With one row empty the parabolic formula accepts exactly an empty short row opposite $1^k$ at remaining rank $k$. This reduction is the `accepts` test in Lean and the basis of the exact counts.

## Last joint

Record a pair by a ternary word of length $r$ (blank, upper cut, lower cut), including the cut at $r$. A joint is a pair of consecutive opposite cuts at $j-1,j$. Split the word before position $j$.

The left word describes a type A diagram on $[1,j]$ with an implicit final cut in each row. The right word describes a type C candidate on $[j,r]$. The row cut at $j-1$ gets an artificial singleton at the left piece's end. The other row ends a block at $j$ and gets a singleton at the right piece's start. All edges are preserved exactly once, and the two graphs meet at one vertex of degree at most one in each piece. The left piece has no pin strictly before $j$, since the short endpoint is at least $j-1$. If the short row ends at $j-1$, the right piece has empty short row and includes $j$ as a pin.

In a valid forest all vertices of the left piece must therefore be connected to $j$, making a single path. Removing its vertices strictly before $j$ leaves the right forest valid. Conversely the left path and the right forest glue at degree at most one on each side of $j$, with the pin set unchanged. This includes $j=r$. In terms of invariant Boolean colourings: every assignment on the pins has a unique extension exactly when each component has one pin; `Marked.rooted_append` proves this gluing law for a joint, and `Seaweed.TypeB.rooted_append` specializes it to block reversals.

Take the **last** joint, so the right word is joint-free. Let $H$ count all joint-free forests and $L$ those starting with the first colour, by rank. By row swap the other colour contributes equally. Reflection and row swap identify the left words ending in a prescribed cut with the type A words counted by $V$, whose degree is the number of gaps. The split is unique. This gives the model `Seaweed.TypeC.Normal` and
$$
\sum_{r\ge1}F_C(r)z^r=H(z)+2L(z)V(z)=H(z)+\frac{2L(z)E(z)}{1-M(z)},
$$
using the type A renewal $V=E+MV$; $E,M,V$ are precisely the type A series, with no extra factor of $z$.

In Lean, `Seaweed.TypeB.Pair n` is two compositions of $n+1$ (a true bit marks an omitted root, including the last). `Test` keeps pairs whose columns round-trip through the ternary alphabet (this rejects common cuts) and whose word is `Good`: either joint-free and `TypeC.Terminal`, or an A path prefix and a normalized terminal suffix split at a joint (`FirstJoint.unique_split` on the reversal). `TypeB.ordered` equals `TypeC.ordered` (`equal_C`), so the B theorems are the C theorems transported.

## The tail bound and the Lean certificate

At a cut draw just the blocks completed up to then. Suppose the current row endpoints are $a\le b$. Let $h$ be the number of odd blocks drawn. Each such block has a permanent missing incidence at its centre. The $b-a$ vertices exposed to the unfinished row supply the remaining missing incidences on $[1,b]$. When $b\le m$, no path can have two permanent missing incidences, since it could never reach a pin. Thus
$$
h\le b-a .
$$
In particular, after 16 odd parts are complete, every switch between consecutive nonblank letters through $m$ has distance at least 16.

In a joint-free forest stop at the sixteenth closed odd block up to $m$, or at $m$ if there are fewer. Let $i$ be the stopping position, possibly zero. The first $i$ letters have type A `Total` at most 18 because implicit closure adds at most two more odd parts. With $q=26/15$, the type A two-gap bound with budget 18 (`irred_bound_k`, the general budget already handled by the induction in `IndexOne/Tiles.lean`) gives at most
$$
3^{\lfloor i/2\rfloor+1}(i+1)^{18}\le 3q^i(i+1)^{18}
$$
prefixes. The bound allows prefixes that do not form paths.

Encode the subsequent cuts through $m$ by instructions. A skip outputs two blanks for price 2. For a same-colour distance $d$, use skips followed by a cut immediately or after one blank, both priced 2; total $d+(d\bmod 2)$, the extra unit paid by the odd block just closed. For a switch $d\ge16$, use skips then an opposite cut at distance 16 or 17, priced at that distance. The total price is at most $m-i+k=r-i$. The row with the full block crossing into the tail can have only singletons after its first cut past $m$, since any later nonsingleton would join two pins. Thus the number of blanks before that cut and its colour determine the entire ending. This also works when $m=0$.

The number $S(t)$ of scripts with budget at most $t$ satisfies
$$
S(t)=1+3S(t-2)+S(t-16)+S(t-17),\qquad S(t)=0\quad(t<0).
$$
Since $1+1000(3q^{-2}+q^{-16}+q^{-17})\le1000$, induction gives $S(t)\le1000q^t$. The code (`TypeC.Code`) stores $i$, the prefix, a script, a colour and a blank count. Summing over $i$ gives
$$
0\le L_r\le H_r\le6000\,q^r(r+1)^{20}.
$$
Lean requires the existence of such a code in `Terminal`; the construction above proves completeness, i.e. the condition removes no valid word (paper only). Only the decoded word is counted, and the independent reduction test enforces validity even for extraneous descriptions.

**CRT bound for the exact counts.** The same exposure bound bounds each table cell. Beyond $m$ the full row has its first further cut at $m+j$ and then only singletons. If its last cut through $m$ was at $m-e$ and $o$ odd parts closed through $m$, then $k=o+((e+j)\bmod 2)+(k-j)$, so $j\in\{o,o+1\}$, $j>0$. A DP over the distances since the latest cuts and $o$, pruning by $h\le b-a$ and the remaining budget and ignoring connectivity, gives per-cell upper bounds; these fix the number of 24-bit primes.

## Asymptotics

Since $q\cdot 50/87<1$, both boundary series converge absolutely at $50/87$. The type A 925-witness certificate gives $M(50/87)>1$, and with nonnegative coefficients, $M_0=0$, $M_1=1$, a unique positive $\rho<50/87$ with $M(\rho)=1$. Equality in the triangle inequality excludes all other zeros of $1-M$ on the closed disk of radius $\rho$. Both $L_1$ and $E_1$ are positive and $M'(\rho)>0$, so the pole is simple and survives; isolation of zeros gives a larger disk with only that pole. Subtracting the principal term and Cauchy's estimate give, for some $0<\theta<1$,
$$
F_B(r)=F_C(r)=\rho^{-r}\bigl(c_{BC}+O(\theta^r)\bigr),\qquad
c_{BC}=\frac{2L(\rho)E(\rho)}{\rho M'(\rho)}>0 .
$$
The base is exactly the type A base $\lambda=1/\rho\approx1.74864852$, with no polynomial factor. Lean takes the real route: `Renewal.exponential_boundary` (the type A renewal theorem with the second $E$ in the numerator replaced by an independent $L$; the original `Renewal.exponential` is its case $L=E$) gives the estimate, then the type A `analytic_remainder` and `pole_order` give the meromorphic continuation.
