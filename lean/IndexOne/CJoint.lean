import IndexOne.TypeB
import IndexOne.Parts
import IndexOne.Exposure

/-!
# Removing the last-joint split from the B/C test

The forward and reverse directions below separate the geometric joint law
from the terminal coding theorem. The right side of `rawC_iff` runs the
head reduction once on the full, unoriented word. It contains no script
witness, joint choice or normalized pieces.
-/
namespace Seaweed.Cert
open TypeC (parts accepts Terminal)
open TypeB (orient)

def CJointLaw : Prop :=
  ∀ {u v : Word}, Joint u v →
    (accepts (u ++ v).length (parts true 0 (u ++ v)) (parts false 0 (u ++ v)) = true ↔
      Path u ∧ accepts v.length (parts true 0 v) (parts false 0 v) = true)

private theorem last_split {w : Word} (h : ¬ Irred w) :
    ∃ u v, w = u ++ v ∧ Irred v ∧ Joint u v := by
  obtain ⟨x,y,e,hx,b,hb,hb'⟩ :=
    FirstJoint.exists_split w.reverse (fun hw => h ((FirstJoint.irreducible_reverse w).mp hw))
  refine ⟨y.reverse,x.reverse,?_,(FirstJoint.irreducible_reverse _).mpr hx,!b,?_,?_⟩
  · simpa using congrArg List.reverse e
  · exact (TypeB.end_rev _ _).mpr hb'
  · simpa [Starts,Ends] using hb

private theorem ends_append_iff {u v : Word} (h : Joint u v) (b : Bool) :
    Ends b (u ++ v) ↔ Ends b v := by
  have hv : v.reverse ≠ [] := by simpa using FirstJoint.right_nonempty h
  simpa [Ends,Starts] using FirstJoint.starts_append b hv u.reverse

private theorem ends_orient_iff (w : Word) (b : Bool) :
    (∃ c, Ends c (orient b w)) ↔ ∃ c, Ends c w := by
  cases b
  · change (∃ c, Ends c (swap w)) ↔ _
    simp only [FirstJoint.ends_swap]
    constructor
    · rintro ⟨c,h⟩
      exact ⟨!c,h⟩
    · rintro ⟨c,h⟩
      exact ⟨!c,by simpa using h⟩
  · rfl

private theorem accepts_orient (w : Word) (b : Bool) :
    accepts (orient b w).length (parts true 0 (orient b w)) (parts false 0 (orient b w)) = true ↔
      accepts w.length (parts true 0 w) (parts false 0 w) = true := by
  rw [TypeB.orient_length]
  cases b
  · simp only [orient, Bool.false_eq_true, if_false, parts_swap, Bool.not_true, Bool.not_false]
    exact ⟨c_swap, c_swap⟩
  · rfl

theorem rawC_iff
    (hcode : ∀ w : Word, Irred w → (∃ b, Ends b w) →
      accepts w.length (parts true 0 w) (parts false 0 w) = true →
      ∃ c : TypeC.Code w.length, TypeC.decode w.length c = w)
    (hjoint : CJointLaw) (w : Word) :
    TypeB.Good w ↔ (∃ b, Ends b w) ∧
      accepts w.length (parts true 0 w) (parts false 0 w) = true := by
  constructor
  · rintro (h | ⟨b,u,v,rfl,hu,hv,hp,ht⟩)
    · exact ⟨h.2.1,h.2.2.1⟩
    · have hj : Joint u v := ⟨!b,hu,by simpa using hv⟩
      obtain ⟨c,hc⟩ := (ends_orient_iff v b).mp ht.2.1
      exact ⟨⟨c,(ends_append_iff hj c).mpr hc⟩,
        (hjoint hj).mpr ⟨hp,(accepts_orient v b).mp ht.2.2.1⟩⟩
  · rintro ⟨he,ha⟩
    by_cases hi : Irred w
    · exact .inl ⟨hi,he,ha,hcode w hi he ha⟩
    obtain ⟨u,v,rfl,hv,hj⟩ := last_split hi
    obtain ⟨hp,hr⟩ := (hjoint hj).mp ha
    obtain ⟨c,hc⟩ := he
    have hev : ∃ d, Ends d v := ⟨c,(ends_append_iff hj c).mp hc⟩
    obtain ⟨b,hu,hs⟩ := hj
    have hi' := (TypeB.orient_irred (!b) _).mpr hv
    have he' := (ends_orient_iff v (!b)).mpr hev
    have ha' := (accepts_orient v (!b)).mpr hr
    exact .inr ⟨!b,u,v,rfl,by simpa using hu,hs,hp,hi',he',ha',hcode _ hi' he' ha'⟩

end Seaweed.Cert
