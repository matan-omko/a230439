# Frobenius seaweeds in types B, C, D: exact counts and asymptotics

## Background: type A, solved

F_A(n) is the number of ordered pairs of compositions of n whose meander is a single path, which is
OEIS A230439. These pairs are exactly the Frobenius seaweed subalgebras of sl_n.

The type A results are in this repository: the paper source in `paper/proof.typ`, the Lean proof
in `lean/` and the solver in `code/`:

- **Asymptotics, proved in Lean 4 / Mathlib.**
  - Splitting a pair at its first "joint" (adjacent cuts in opposite rows) gives the renewal identity
    Σ F_A(n) zⁿ = zG + 2zE²/(1−M).
  - G, E and M count joint-free pieces and are analytic for |z| < 1/√3.
  - Hence F_A(n) = c·λⁿ(1+O(θⁿ)), with λ ≈ 1.748648520 and c = 2E(ρ)²/M′(ρ).
- **Exact values for n ≤ 200.** The solver is a modular dynamic program over pairs of residual
  compositions in Panyushev's reduction, with incremental linear bases, CRT over 24-bit primes, a
  renewal-interval certificate and a CUDA path.

## Definition, uniform for all types

Let g be a simple Lie algebra of type X_r with X ∈ {B, C, D}:

| Type | Algebra |
|---|---|
| B_r | so(2r+1) |
| C_r | sp(2r) |
| D_r | so(2r), r ≥ 3 (also r = 2) |

Fix a Cartan subalgebra h, a root system Φ = Φ⁺ ∪ Φ⁻ and simple roots Π (|Π| = r).

- For S ⊆ Π, the parabolic p_S contains the Borel subalgebra b⁺ and the root spaces g_{−α} for α in
  the span of S.
- p⁻_T is defined the same way, starting from b⁻.

The **standard seaweed** is

    q(S|T) = p_S ∩ p⁻_T = h ⊕ ⊕_{α ∈ Φ⁺ ∩ ℤT} g_α ⊕ ⊕_{α ∈ Φ⁻ ∩ ℤS} g_α.

Its index is ind q = dim q − max_{ξ∈q*} rank(ξ([x_i, x_j])). The seaweed q is **Frobenius** if
ind q = 0.

    F_X(r) = #{ (S, T) ∈ 2^Π × 2^Π : q(S|T) is Frobenius }   (ordered pairs, 4^r in total)

**Sanity check:** the same definition in type A_{r−1} (sl_r) gives F_A(r), i.e. A230439.

**Ground truth** from the definition: exact rank over F_p with a random ξ, verified on type A.

| r | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| F_B(r) | 2 | 4 | 10 | 22 |
| F_C(r) | 2 | 4 | 10 | 22 |
| F_D(r) | – | 4 | 14 | 22 |

Consistency checks: B₁ = C₁ = A₁; D₂ = A₁×A₁ gives 2·2; D₃ = A₃ gives F_A(4) = 14.

**Conventions to state clearly:**
- ordered pairs, not counted up to Dynkin-diagram symmetry;
- only standard seaweeds containing h;
- fixed simple roots as in Bourbaki.

`python3 seaweed.py X r0 r1` (numpy, sympy) recomputes this table for X ∈ {B, C, D}.

## Questions

1. A meander-type criterion for Frobenius in each type (B and C via Panyushev's partial
   compositions with a tail; D has an extra rule), checked against brute force. Is F_B = F_C?
2. Exact counts F_X(r) for r up to at least 100.
3. An analogue of the type A joint decomposition, and F_X(r) = c_X·λ_X^r(1+O(θ^r)). Is λ_X the
   type A λ, with only c_X different, or is there a polynomial factor? Formalize in Lean 4 /
   Mathlib in the style of the type A project, without sorry.
