import IndexOne.RestrictedMasks
import IndexOne.Canonical

/-!
# An explicit type A generating series and the growth equation

All three input sequences are finite sums over cut words and families
of invariant-set candidates. Their restrictions inspect only the letters.
The type A coefficient uses n gaps, hence the original vertex size is n+1.
-/
noncomputable section
namespace Seaweed.MaskBridge
open Boundary

def g (n : ℕ) := (restricted Irred n).toNat
def e (n : ℕ) := (restricted (fun w => Irred w ∧ Starts true w) n).toNat
def m (n : ℕ) :=
  (restricted (fun w => Irred w ∧ Starts true w ∧ ∃ b, Ends b w) n).toNat

theorem g_eq : g = G := by
  funext n
  rw [g, ← restricted_G, Int.toNat_natCast]

theorem e_eq : e = E := by
  funext n
  rw [e, ← restricted_E, Int.toNat_natCast]

theorem m_eq : m = M := by
  funext n
  rw [m, ← restricted_M, Int.toNat_natCast]

theorem explicit_series :
    series (fun r => indexOnePairs (r+1)) = series g +
      2 * series e ^ 2 * (1 - series m)⁻¹ := by
  rw [g_eq,e_eq,m_eq,sq, ← mul_assoc]
  exact TypeA.model.generating_function

def root (x : ℝ) := 0 < x ∧ HasSum (fun n => (m n : ℝ) * x^n) 1

theorem root_iff (x : ℝ) : root x ↔ IsRoot x := by
  rw [root,m_eq]
  rfl

theorem explicit_root : ∃! ρ : ℝ, root ρ := by
  obtain ⟨ρ,hρ,hu,_⟩ := Family.classical_unified
  exact ⟨ρ,(root_iff ρ).mpr hρ,fun x h => hu x ((root_iff x).mp h)⟩

end Seaweed.MaskBridge
