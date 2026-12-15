# Renewal-interval lift (used for 141–144; planned for 200)

The only large input to this argument is the table through 140 in `crt/F140.txt`, produced by `cert.py` from six direct CRT residues. It uses the first-joint renewal formula of the [main proof](../paper/IndexOne-proof.pdf) (page 2). All interval calculations in `renew.py` and `lift.py` are integer calculations. Logarithms are for reporting.

## Endpoint counts

Write \(D_k\) for unrestricted admissible gap words of length k that start in A and end in a cut, with \(D_0=0\). Splitting at the first joint gives \(D=M+MD\) under convolution. After the joint the starting side is prescribed, and reflection or swapping the sides does not change the count. A word with no joint contributes to M.

For \(k>0\), at size \(k+1\) the two end singleton blocks account for both odd parts. With U the sum of all even words, choose either

- \(((1)U(1),U)\) for two upper singleton ends, or
- \(((1)U,U(1))\) for upper then lower.

The solver symmetrizes these seeds, then divides out that doubling. In the suffix basis for \(U(1)\), the suffix after the final singleton is exactly epsilon. The endpoint solver uses a separate basis row for that literal word. Its first output (size 1) is ignored. Three 24-bit primes suffice by the disjoint-cut bound through 65. The exact M table ends in \(M_{63}=1,254,961,908\), \(M_{64}=2,264,277,967\).

## Upper bounds on joint-free words

`jstrong.cpp` and `em.cpp` use the endpoint sweep described under "Upper bounds" in [README.md](README.md), with a cutoff on the *exposed interval*. Use L=22. Between two proper cuts on opposite sides, a distance-one step is forbidden. At the last endpoint there is no proper cut, so a final crossing by one is counted separately. Same-side steps by one are allowed.

For each exposed vertex, retain its partner under paths in the processed graph or zero if unmatched. Adding an arc between two already paired vertices closes a cycle and kills that term. Otherwise splice their partners. At a crossing with old exposure d and new exposure x, the new block has size d+x. If both d and x are at most L, splice the whole block, even when d+x exceeds L. If the exposure exceeds L, discard its matching and keep the length parity. A crossing out of such a state starts a blank matching. This only forgets connections, so no acyclic graph can be rejected because of the truncation. The odd-block counts and joint restrictions remain exact. Scores count pairs of compositions, never choices of internal paths.

The first counter bounds G. The second requires an initial cut at 1, and separately counts completions whose last proper cut is one step before the end. Divide those counts by two, rounding down, since both choices of initial side are included among genuine paths. This bounds E and M. Each row in `tables/strong22.tsv` and `tables/em22.tsv` is indexed by the vertex count. The corresponding gap index is one less.

## Integer enclosure

Use \(F_0=0\), \(X(z)=\sum_{k\ge0}F_{k+1}z^k\), and \(q=F_{140}/F_{139}\). The renewal formula implies

\[
X=G+2E^2+M(X-G).
\]

Multiply by \(1-qz\) and take coefficient \(h=n-1\). With negative indices zero, this gives

\[
F_n=qF_{n-1}+G_h-qG_{h-1}
 +2\big((E^2)_h-q(E^2)_{h-1}\big)
 +\sum_{i=1}^h M_i\big(F_{n-i}-qF_{n-i-1}-G_{h-i}+qG_{h-i-1}\big).
\]

Bound G and E between zero and the two counters' upper bounds. For \(i\le64\) use the exact \(M_i\). For larger i use the interval from zero to the M upper bound, taking care of both possible signs of the parenthesis.

**Why the width can be certified before the run.** For \(n\le200\), any term involving an unknown earlier F has an exact multiplier because \(n-i>140\) implies \(i<60\). It translates both rational endpoints equally. Every term with an uncertain multiplier has both F values already known. The width can therefore be computed with zero placeholders after 140. Allow one extra integer for rounding. During reconstruction insert actual previous F values instead.

The largest certified count of candidate integers in any one of these intervals is
17,142,768,590,467,942,958,359,976,243,299,688,240,501,379.
The first six 24-bit primes from `primes24.py` have product
22,300,388,967,603,114,152,165,719,208,796,738,180,561,187.
For an interval [a,b] and CRT residue r modulo P the unique answer is \(a+((r-a)\bmod P)\), checked against b. No asymptotic fit or primality probability is involved.

`lift.py check` repeats the argument with anchor 120, reconstructs 121 through 140 from only five of the saved residues and checks each against the direct six-prime reconstruction.
