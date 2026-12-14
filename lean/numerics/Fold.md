# A certified eight-decimal growth constant

This separate integer calculation refines the bounds on the positive solution
of $M(1/\lambda)=1$. It is independent of the Lean verification of the asymptotic theorem.

```sh
g++ -O3 -std=c++17 Fold.cpp -o fold
./fold
```

The program uses unsigned 128-bit integers, supported by GCC and Clang on x86-64.
It builds 1,492,611 states. With $D=2^{60}=1152921504606846976$ it gives

| $x$ | Lower bound on $D M(x)$ | Upper bound on $D M(x)$ |
|---|---:|---:|
| $100000000/174864852$ | 1152921505523083041 | 1152921516323524637 |
| $10000000000/17486485248$ | 1152921491707620317 | 1152921502508059904 |

The first lower bound exceeds $D$ and the second upper bound is below $D$.
Strict monotonicity of $M$ gives

$$
1.748648520 < \lambda < 1.7486485248.
$$

## From cuts to runs

The coefficient of $x^k$ in $M$ counts irreducible paths with $k+1$ vertices
whose first singleton is in row A and whose last part in either row is a
singleton. These use both odd parts, including for $k=1$. Therefore row A
has its internal cuts at odd positions and row B at even positions. The
first and last cuts are at positions $1$ and $k$. No two cuts are adjacent.

Record the distances between successive cuts. Each distance is at least
two. An even distance continues in the current row and an odd one switches
rows. Append a final distance of one to close the opposite row at $k+1$.
This is a bijection before the connectivity test. The distances sum to $k$.
Group them into runs, each consisting of zero or more positive even
distances followed by an odd distance $e$. Only the last run has $e=1$.

## The matching carried between runs

At the start of a run let $d$ be the distance from the preceding cut of the
other row. Initially $d=1$, measuring from the boundary at zero. Exactly
$d$ vertices have one exposed end each. The edges already drawn join these
ends in pairs except for one connected to the first singleton. Store the
matching in left-to-right order, with that one end recorded as its own
partner. Reject any closed cycle immediately. Linking two ends in the
same path creates a cycle. Otherwise join their former partners, passing
on the distinguished status if needed. This is exactly `splice`. At the
end, a single exposed end and no cycle means one connected path.

Suppose the run contains even blocks of total length $L$ and ends with
distance $e$. In the current row the even blocks are independent nested
matchings, each pairing the first position to the last, the second to the
penultimate, and so on. The other row now closes a single block of length
$d+L+e$. Its reflection identifies positions read from the two ends inward.
The rightmost $e$ vertices become the new exposed ends, or the terminal
singleton when $e=1$.

## Reading the two sides of the reflection

Choose $e$ first. Label the $e$ output ends in right-to-left order. Match
the first $\min(d,e)$ incoming positions to the corresponding output
positions. The unmatched portion of the longer side has even length
$m=|d-e|$, in outside-to-inside order. The state stores the $e$ output
ends followed by this residual list. When $e>d$, extra output ends each
have a separate residual position as partner. This initializes a run in
`begin_run`.

* To stop choosing even blocks, pair the residual list from its two ends
  inward. Reverse the order of the output ends for the next run. This is
  `finish`.
* To continue, take the next even block of length $q$ from the shorter side.
  Its nested matching is independent of reading direction. Link its first
  $\min(m,q)$ positions to the corresponding residual positions, leaving
  the longer list's suffix of length $|m-q|$. This is `advance_even`.
* When $m=0$, any remaining nonempty middle would be completely matched
  internally, forming at least one cycle. Only stopping can succeed.

At every step the shorter side is determined by the preceding choices.
Thus a given ordered list of even blocks yields exactly one sequence of
choices, read from whichever end is required at each step. Conversely,
place each chosen block at the specified end of the remaining list. The
choice to stop fills the middle with no blocks. Whether the residual side
is the left or the right need not be stored, since both sides are read
inward and the operations are identical. This proves the bijection even
after merging states with the same matching. All transitions have weight
$x^e$ or $x^q$, except for stopping a run, which has weight one. The sum
of weights of successful continuations from the initial state is $M(x)$.

## Rigorous bounds on omitted states and arithmetic

For $0\le x\le0.572$ the total weight of even choices is
$A=x^2/(1-x^2)<0.487$ and that of nonterminal odd choices is
$B=x^3/(1-x^2)<0.279$. Ignoring all cycle tests, a state between runs
has continuation weight at most $x/(1-A-B)<2.45$. Inside a run with $e$
already paid, the remaining even choices multiply the larger of this
bound and one by at most $1/(1-A)$. Consequently every state's true
value lies in $[0,5]$.

Retain states reached at total cost at most $K=60$, where cost is the
exponent of $x$. For every retained state check all transitions with
cost at most $K$, even those that take a walk past total cost $K$.
A missing successor stays bounded by $[0,5]$. All outgoing choices
of cost greater than $K$ together contribute at most
$5 x^{K+1}/(1-x)\le 15x^{K+1}$.

Initialize each interval to $[0,5]$. Each update sums the weighted
intervals of the successors, adds the tail enclosure and intersects
with the current interval. Every individual update preserves containment.
The result after twenty sweeps is a proof regardless of convergence speed.

Each bound is scaled by $D$. Powers are rounded down and up after each
multiplication by the rational argument. Weighted sums use scale $D^2$
and round outward on division by $D$. Each sum has at most 31 explicit
terms bounded by $5D^2$ and a tail bounded by $15D^2$. Adding even the
rounding offset leaves the sum below $171D^2<2^{128}$. The two arguments
have denominators below $2^{35}$, so power computation fits as well.
The final scaled values fit in 64 bits. A run starts with $d,e\le K$,
its residual length never exceeds $K$, and adding a block temporarily
uses at most $3K=180$ indices. All fit in the unsigned byte representation.
