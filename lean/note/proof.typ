#let ink = rgb("#172f46")
#let teal = rgb("#00675e")
#let orange = rgb("#a33d18")
#let quiet = rgb("#465c6a")
#let rule = rgb("#c4d4d4")
#let pale = rgb("#edf6f4")
#set document(title: "Index-one pairs of compositions", author: "Mathematical proof and Lean 4 formalization")
#set page(paper: "a4", margin: (top: 21mm, left: 22mm, right: 22mm, bottom: 22mm),
  header: [
    #set text(font: "DejaVu Sans", size: 8pt, weight: 600, fill: teal)
    INDEX-ONE PAIRS OF COMPOSITIONS #h(1fr) ENUMERATION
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
#section[01   /   THE RESULT][Index-one pairs of compositions]

Let $F(n)$ count ordered pairs of compositions of $n$ for which the product of the two block reversals is a single cycle. We count fixed points as cycles, so $F(1)=1$. The key is to split the diagram where consecutive gaps carry cuts in opposite rows. These splits give an exact generating function with a simple dominant pole.

#callout[
  *Theorem.* For the explicit series $E$ and $M$ defined on page 2, there is a unique positive solution $rho$ of $M(rho)=1$. Set
  $ lambda = 1/rho, quad c = (2 E(rho)^2)/(M'(rho)) > 0. $
  There are constants $C >= 0$ and $0 < theta < 1$ such that for every $n >= 1$,
  $ abs(F(n)/lambda^n - c) <= C theta^n. $
  In particular $F(n) tilde.op c lambda^n$, and both $F(n)^(1/n)$ and $F(n+1)/F(n)$ tend to $lambda$. The generating function has no other singularity on $abs(z) = rho$.
]

== From permutations to paths

Write the two rows as $A$ and $B$. For every block $[s,e]$, its reversal sends $i$ to $s+e-i$. Draw one edge for each transposition, keeping parallel edges from the two rows separate. Every component is an alternating path or an alternating even cycle. An isolated vertex counts as a path. On a path the product moves two steps at a time, turning at the ends to visit every vertex in one orbit. On a cycle it has two orbits, one on each parity class. Thus a pair is counted precisely when the graph is a single path.

Each odd block gives one fixed point of its reversal. A single path therefore has exactly two odd blocks in total, counting both fixed points at an isolated vertex. A common internal cut is impossible because both permutations would preserve a proper initial interval.

#align(center, image("joint.pdf", width: 93%))
#small[*A split at vertex 5.* The upper row is $(1,4,4)$ and the lower row is $(4,4,1)$. The two orange cut marks adjacent to 5 separate the paths $1,4,3,2,5$ and $5,8,7,6,9$. Their shared vertex is counted once.]

#pagebreak()
#section[02   /   DECOMPOSITION][The first joint gives a renewal equation]

Encode a pair on $k+1$ vertices by a word of length $k$. The letter at position $i$ is $A$, $B$ or $0$ according as the gap after $i$ contains an upper cut, a lower cut or no cut. Call a word *admissible* if the diagram is a single path. A *joint* is a boundary between consecutive letters in the pattern $A B$ or $B A$. A word is *irreducible* if it has no joint.

== Why splitting works in both directions

Suppose the letters at $j-1,j$ are $B,A$. Restrict to vertices $1,dots,j$ and $j,dots,k+1$. In the left piece the last lower block becomes a singleton. In the right piece the first upper block becomes a singleton. Every original edge is retained in exactly one piece. The two edge sets meet only at vertex $j$, which has degree at most one in each piece. Consequently their union is a single path exactly when each piece is a single path. The converse glues the two singleton ends at $j$ and recovers the original cuts.

The split is ordinary concatenation of the gap words. In particular lengths add, and no joint internal to either piece changes. This makes the split at the *first* joint unique.

== The four auxiliary series

Use weight $z^k$ throughout. Let $W(z)=sum_(k>=0) F(k+1) z^k$. The following series count only admissible words. A condition on a first or last letter excludes the empty word.

#block(above: 9pt, below: 9pt)[
  #set text(size: 11pt)
  #table(columns: (16%, 84%), inset: (x: 7pt, y: 5pt), stroke: (x: none, y: 0.45pt + rule),
    align: (center, left),
    [$G$], [Irreducible words, including the empty word.],
    [$V$], [All words beginning with $A$.],
    [$E$], [Irreducible words beginning with $A$.],
    [$M$], [Irreducible words beginning with $A$ and ending with $A$ or $B$.])
]

Reflection reverses a word, and exchanging the rows interchanges $A$ and $B$. Both preserve admissibility and irreducibility. For $W$, an irreducible prefix ending at the first joint has two possible last letters, each contributing $E$. The suffix must start in the other row and contributes $V$. For $V$, the prefix must also start with $A$, so its contribution is $M$. Hence
$ W = G+2 E V, quad V = E+M V. $
Since $M(0)=0$, these are formal power series identities and give
#callout[
  $ sum_(n>=1) F(n) z^n = z W(z) = z G(z) + (2 z E(z)^2)/(1-M(z)). $
]
To evaluate any coefficient of $G$, $E$ or $M$, enumerate the ternary words of the requested length with no joint and test a single product orbit. For example the word $A 0 0 B$ contributes once to each of the three series in degree 4. The next step bounds the growth of all three series at once.

#pagebreak()
#section[03   /   THE EXPONENTIAL GAP][Counting words without a joint]

Scan the word from left to right, tracking in each row the parity of the length of the current block *if it ended at the next gap*. Both parities start odd. A cut charges one unit if the block it closes is odd and resets that row's parity to odd. Without a cut, the parity toggles. At the end, count the two final blocks as well.

== Two gaps at a time

In two successive positions an irreducible word has at most seven possible patterns,
$ 0 0, quad A 0, quad 0 A, quad B 0, quad 0 B, quad A A, quad B B. $
For any two incoming parities, exactly three patterns cost zero. They are the empty pattern and one placement of a single cut for each row, at the position where the block would be even. Cutting twice in one row closes a singleton on the second cut.

Let $N(k,j)$ be the maximum, over both incoming parities, of the number of irreducible words on $k$ gaps with at most $j$ odd blocks remaining in the budget. Ignoring restrictions between pairs of gaps gives
$ N(k+2,j) <= 3 N(k,j) + 4 N(k,j-1), quad N(k,-1)=0. $
A simultaneous induction on $k$, with $j>=0$ arbitrary, yields
$ N(k,j) <= 3^(floor(k/2)+1) (k+1)^j. $
Indeed the cases $k=0,1$ are immediate. For $j=0$ only the first term contributes. For $j>=1$ use $3(k+1)^j+4(k+1)^(j-1) <= 3(k+3)^j$. Thus $G,E,M$ are all analytic for $abs(z) < 1/sqrt(3)$ by taking $j=2$.

== A finite certificate places the root

Let $M_k = [z^k] M(z)$. The following are lower bounds $t_k <= M_k$. Every witness is a word beginning with $A$ and ending in a cut. There is no need to certify completeness.

#block(above: 8pt, below: 8pt)[
  #set text(size: 10.8pt)
  #table(columns: (10%,) + (9%,)*10, align: center, stroke: (x: none, y: 0.4pt + rule),
    fill: (x,y) => if calc.even(y) {pale}, inset: 4pt,
    [$k$],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],
    [$t_k$],[1],[0],[0],[1],[0],[3],[0],[4],[2],[13],
    [$k$],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],
    [$t_k$],[4],[14],[14],[49],[30],[73],[58],[181],[154],[324])
]

The 925 witnesses can be reproduced by enumerating binary strings with first and last bit 1 and no consecutive 1s. Place each 1 in row $A$ at odd positions and row $B$ at even positions. Retain words with two odd blocks and a product orbit visiting every vertex. The supplied Lean code checks validity and distinctness directly.

#callout[
  Put $r = 50/87 < 1/sqrt(3)$. Exact arithmetic gives
  $ M(r) >= sum_(k=1)^20 t_k r^k > 1.003 > 1. $
  Since $M(0)=0$ and $M_1=1$, there is a unique positive root $rho$ of $M(rho)=1$, and $lambda = 1/rho > 1.74$.
]

#pagebreak()
#section[04   /   ASYMPTOTICS][Why the error is exponentially small]

All coefficients of $M$ are nonnegative. If $abs(z) < rho$, then $abs(M(z)) <= M(abs(z)) < 1$. If $abs(z) = rho$ and $M(z) = 1$, equality holds in the triangle inequality. Every nonzero summand must be real and positive. In particular the term $M_1 z = z$ forces $z=rho$. Also $M'(rho) >= 1$ and $E(rho) >= rho > 0$.

The denominator $1-M$ is analytic on a larger disk. Its zeros are isolated, so for some $R > rho$ the only zero in $abs(z) <= R$ is the simple zero at $rho$. Choose $R < 1/sqrt(3)$. The generating function on page 2 therefore has the decomposition
$ sum_(n>=1) F(n) z^n = c/(1-z/rho) + H(z), quad c=(2 E(rho)^2)/(M'(rho)), $
where $H$ is analytic on a neighborhood of the closed disk of radius $R$. The equality of series holds for $abs(z) < rho$. Cauchy's estimate gives $F(n)=c rho^(-n) + O(R^(-n))$. This proves the theorem with $theta=rho/R$.

== The coefficient argument used in Lean

The formal proof obtains the estimate directly over the reals and then proves the meromorphic continuation. Write
$ P=M(rho z), quad D=W(rho z), quad T=(1-P)/(1-z), quad U=(1-z)D, $
$ T U = J, quad J = (1-P) G(rho z) + 2 E(rho z)^2. $
The coefficients of $P,J,T$ are absolutely summable with weights $s^k$ for some $s>1$. Indeed $P(1)=1$ and $T_k=sum_(i>k) P_i$ decays exponentially. In particular $T(1)=sum_i i P_i = rho M'(rho)>0$.

Take $0<a<min(1,P_1)$ and $Q=(P-a z)/(1-a z)$. Then $Q_0=0$, $Q(1)=1$ and $Q_k>0$ for all $k>=1$. For small $d>0$, $S=Q-d z T$ has $sum_k abs(S_k)<1$. To see this, choose a finite initial segment containing more than half the mass of $z T$. On that segment choose $d$ small enough to keep all coefficients nonnegative. The decrease there strictly exceeds the possible increase on the tail. By continuity $q=sum_k abs(S_k)s^k<1$ still holds for some $s>1$.

The identity $1-S=L T$, where $L=(1-z)/(1-a z) + d z$, gives $U=S U + L J$. Decrease $s$ towards 1 if needed so that $L J$ is absolutely summable at $s$. Since $S_0=0$, induction bounds $s^k abs(U_k)$ by $sum_i s^i abs((L J)_i)/(1-q)$. Thus $D_k=sum_(i<=k) U_i$ approaches $U(1)=J(1)/T(1)$ exponentially.

#callout[
  *Indexing check.* The coefficient $D_k$ equals $rho^k F(k+1)$. Multiplication by $rho$ changes the limit to $rho J(1)/T(1)=2 E(rho)^2/M'(rho)$, as claimed.
]

#pagebreak()
#section[05   /   NUMERICAL BOUNDS][Locating the growth constant]

The asymptotic theorem only needs the lower certificate from page 3. Two separate computations give more precise bounds. This page describes the additional numerical evidence and its error bounds. The programs and their recorded outputs are in the `numerics` directory.

== An elementary two-sided check

In a word counted by $M_k$, the outer singletons use up the two odd blocks. All internal cuts of $A$ occur at odd positions and all those of $B$ at even positions. Thus a binary string specifies the word. Its first and last bits equal 1 and no two 1s are consecutive. After drawing all edges, the absence of a cycle suffices for connectivity since there is exactly one path component.

For a prefix of length 20, draw the arcs of all blocks that have already closed. Discard it if this creates a cycle, since later blocks cannot remove a cycle. Counting surviving prefixes gives $a=2337$ ending in 0 and $b=1102$ ending in 1. Reflection and row exchange give the same counts at the other end. For $k>=40$ these two ends are disjoint. With
$ T=mat(1,1;1,0), quad v=vec(a,b), quad M_k <= v^top T^(k-39) v, $
the matrix counts all ways to bridge the two ends without adjacent 1s. Summing the resulting geometric series gives, at $x=25/44$,
$ sum_(k>=40) M_k x^k <= x^40 ((1+x)a^2+2a b+x b^2)/(1-x-x^2) < 0.019983. $
Direct enumeration through degree 39 contributes less than $0.972397$. Hence $M(25/44)<1$, giving $1.74 < lambda < 1.76$. The Python program `coarse.py` performs these tests with exact fractions.

== A sharper enclosure

A second method tracks which ends of the partially drawn paths are connected. Identical matchings share the same continuation count. The program `Fold.cpp` retains 1,492,611 states and bounds every omitted continuation. Its proof and arithmetic bounds are in `Fold.md`. With $D=2^60 = 1152921504606846976$, the integer calculation gives
$ D M(1/1.748648520) &>= 1152921505523083041 > D, \
  D M(1/1.7486485248) &<= 1152921502508059904 < D. $
#callout[
  $ 1.748648520 < lambda < 1.7486485248. $
  This pins down $lambda$ to eight decimal places. The sharper interval is computed outside Lean. The formal theorem uses the exact root equation and proves $lambda>1.74$.
]

#pagebreak()
#section[06   /   VERIFICATION][What Lean checks]

The project targets Lean 4.19.0 with Mathlib v4.19.0. The theorem `Seaweed.main_result` starts from the ordered-pair count and has no hypotheses. It proves existence and uniqueness of the positive root, the lower bound, positivity of the prefactor, the uniform exponential error estimate at every positive index, and the three limits on page 1.

== Relation to the question

`Composition n` is a Boolean function on the $n-1$ internal gaps. For each vertex $i$ numbered from zero, count the consecutive uncut gaps $l$ to its left and $r$ to its right. Its block is $[i-l,i+r]$, so the mirror is $i-l+r$. The definition `IndexOne` requires that the product can take any vertex to any other by iteration. This is equivalent to the orbit of vertex zero covering the full set because the product is a permutation of a finite set.

#block(above: 9pt, below: 9pt)[
  #set text(size: 10.7pt)
  #table(columns: (34%, 66%), inset: (x: 6pt, y: 6pt), stroke: (x: none, y: 0.4pt + rule),
    align: (left, left),
    [*Lean declaration*], [*What it establishes*],
    [`indexOnePairs_succ`], [The unrestricted count on $k+1$ vertices equals the ternary path-word count at length $k$.],
    [`F_rec`, `V_rec`], [The two exact coefficient identities at the first joint.],
    [`irred_bound`], [The irreducible-word bound $3^(floor(k/2)+1)(k+1)^2$.],
    [`lower`, `root_exists`], [The finite lower certificate and an interior solution of the root equation.],
    [`Renewal.exponential`], [Exponential decay of the normalized error under the hypotheses verified for these coefficients.],
    [`main_result`], [The asymptotic for the original count and the two growth limits.],
    [`dominant_pole`], [An analytic remainder on a larger disk and a pole of meromorphic order $-1$ at the unique positive root.])
]

All unqualified names in the table belong to the `Seaweed` namespace. The formal prefactor uses a sum in place of the derivative. The formulas agree because
$ c = rho dot (2 E(rho)^2)/(sum_(k>=0) k M_k rho^k) = rho dot (2 E(rho)^2)/(rho M'(rho)) = (2 E(rho)^2)/(M'(rho)). $

#callout[
  *Audit.* A clean compilation of the sources and the axiom reports for the main result and the pole theorem are included in `verification.txt`. Both use only `propext`, `Classical.choice` and `Quot.sound`. The 925 finite witnesses are checked with `decide +kernel`. Neither the numerical refinements nor the supplied data are premises of the proof.
]
