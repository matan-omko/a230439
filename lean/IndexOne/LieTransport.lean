import IndexOne.LieTransportBase
import IndexOne.LieDeriv
import IndexOne.LieWords
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Analytic transport of polynomial vanishing

Along a left exponential curve, each one-variable derivative is evaluation of the
next algebraic left derivative. The Taylor expansion at zero therefore suffices
to transport the vanishing of all left words. No analyticity or differentiability
hypotheses about the test polynomials are needed.
-/

namespace Seaweed.LieDeriv
open Module

set_option synthInstance.maxHeartbeats 80000

variable {K D H : Type*} [RCLike K] [NormedAddCommGroup D] [NormedSpace K D]
    [FiniteDimensional K D]

theorem analytic_exp_curve (A g : End K D) (f : poly K D) :
    AnalyticOnNhd K (fun t : K => ev (expEnd (t • A) * g) f) Set.univ := by
  intro t _
  induction f using poly_induction with
  | lin ℓ => exact analyticAt_expEnd_mul A g ℓ t
  | c k =>
    simp only [AlgHom.commutes]
    exact analyticAt_const
  | add f h hf hh =>
    simp only [map_add]
    exact hf.add hh
  | mul f h hf hh =>
    simp only [map_mul]
    exact hf.mul hh

variable (ρ : D →ₗ[K] End K D)

theorem deriv_exp_curve (x : D) (g : End K D) (f : poly K D) (t : K) :
    HasDerivAt (fun s : K => ev (expEnd (s • ρ x) * g) f)
      (ev (expEnd (t • ρ x) * g) (Llin ρ x f)) t := by
  rw [Llin_apply]
  induction f using poly_induction with
  | lin ℓ =>
    rw [L_var]
    exact hasDerivAt_expEnd_mul (ρ x) g ℓ t
  | c k =>
    simp only [Derivation.map_algebraMap, AlgHom.commutes, map_zero]
    exact hasDerivAt_const _ _
  | add f h hf hh =>
    simp only [map_add]
    exact hf.add hh
  | mul f h hf hh =>
    simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]
    convert hf.mul hh using 1
    rw [add_comm, mul_comm]

theorem iteratedDeriv_exp_curve (x : D) (g : End K D) (f : poly K D) (n : ℕ) :
    iteratedDeriv n (fun t : K => ev (expEnd (t • ρ x) * g) f) =
      fun t => ev (expEnd (t • ρ x) * g) ((Llin ρ x ^ n) f) := by
  induction n with
  | zero => rw [iteratedDeriv_zero,pow_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, pow_succ']
    exact funext fun t => (deriv_exp_curve ρ x g ((Llin ρ x ^ n) f) t).deriv

/-- Vanishing of the powers in one direction propagates to the whole curve. -/
theorem exp_step (x : D) (t : K) (g : End K D) (f : poly K D)
    (hz : ∀ n : ℕ, ev g ((Llin ρ x ^ n) f) = 0) :
    ev (expEnd (t • ρ x) * g) f = 0 := by
  refine analytic_zero (analytic_exp_curve (ρ x) g f) ?_ t
  intro n
  simp only [iteratedDeriv_exp_curve,zero_smul,expEnd_zero,one_mul,hz]

/-- Discharge the one-variable hypothesis of the abstract word argument. -/
theorem exp_step_data (d : LieWords.Data K D (poly K D) H) (hL : d.L = Llin ρ)
    (x : D) (t : K) (g : End K D) :
    d.Step (ev g).toLinearMap (ev (expEnd (t • ρ x) * g)).toLinearMap := by
  refine ⟨x, ?_⟩
  rw [hL]
  exact exp_step ρ x t g

theorem exp_transport (d : LieWords.Data K D (poly K D) H) (hL : d.L = Llin ρ)
    (x : D) (t : K) (g : End K D) {f : poly K D} (hf : d.VanishAt (ev g).toLinearMap f) :
    d.VanishAt (ev (expEnd (t • ρ x) * g)).toLinearMap f :=
  d.transport (exp_step_data ρ d hL x t g) hf

end Seaweed.LieDeriv
