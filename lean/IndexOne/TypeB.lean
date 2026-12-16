import IndexOne.TypeC
import IndexOne.Marked

/-!
Ordered pairs of omitted-root indicators. We check the whole word when
irreducible. Otherwise we check the prefix by A and the normalized suffix
by the B/C terminal procedure. The correspondence between this test and
the Lie index is mathematical input (bcd/PROOF-B-C.md), not an axiom in Lean.
-/

noncomputable section
namespace Seaweed.TypeB

/-- Specialize the general marked-component gluing lemma to A block reversals. -/
theorem rooted_append {u v : Word} (j : Joint u v) (m : ℕ) :
    Marked.Rooted revAt (u ++ v) (u.length + m) ↔ Connected u ∧ Marked.Rooted revAt v m :=
  Marked.rooted_append revAt (u := u) (v := v) revAt_le (invar_append j) m

/-- Switch rows if the specified colour is false. -/
def orient (b : Bool) (w : Word) : Word := if b then w else swap w

@[simp] theorem orient_length (b : Bool) (w : Word) :
    (orient b w).length = w.length := by cases b <;> simp [orient, swap]

@[simp] theorem orient_twice (b : Bool) (w : Word) : orient b (orient b w) = w := by
  cases b
  · exact FirstJoint.swap_invol w
  · rfl

theorem orient_start (b : Bool) (w : Word) : Starts b (orient b w) ↔ Starts true w := by
  cases b
  · exact FirstJoint.starts_swap false w
  · rfl

theorem orient_path (b : Bool) (w : Word) : Path (orient b w) ↔ Path w := by
  cases b
  · exact path_swap w
  · rfl

theorem orient_irred (b : Bool) (w : Word) : Irred (orient b w) ↔ Irred w := by
  cases b
  · exact FirstJoint.irreducible_swap w
  · rfl

theorem end_rev (b : Bool) (w : Word) : Ends b w.reverse ↔ Starts b w := by
  simp [Ends, Starts]

/-- The normalized suffix test forces this to be the last joint. -/
def Good (w : Word) : Prop :=
  TypeC.Terminal w ∨ ∃ (b : Bool) (u v : Word), w = u ++ v ∧ Ends (!b) u ∧ Starts b v ∧
    Path u ∧ TypeC.Terminal (orient b v)

private theorem backwards {u v : Word} (h : Joint u v) : Joint v.reverse u.reverse := by
  obtain ⟨b, hu, hv⟩ := h
  exact ⟨!b, (end_rev _ _).mpr hv, by simpa [Starts, Ends] using hu⟩

theorem last_unique {u v x y : Word} (e : u ++ v = x ++ y)
    (j : Joint u v) (k : Joint x y) (hv : Irred v) (hy : Irred y) :
    u = x ∧ v = y := by
  have er : v.reverse ++ u.reverse = y.reverse ++ x.reverse := by
    simpa only [List.reverse_append] using congrArg List.reverse e
  obtain ⟨a, b⟩ := FirstJoint.unique_split er ((FirstJoint.irreducible_reverse _).mpr hv) (backwards j)
    ((FirstJoint.irreducible_reverse _).mpr hy) (backwards k)
  exact ⟨by simpa using congrArg List.reverse b, by simpa using congrArg List.reverse a⟩

private def prefixWord (b : Bool) (u : Word) := (orient (!b) u).reverse

private theorem join_ok {b : Bool} {u v : Word} (hu : Starts true u) (hv : Starts true v) :
    Joint (prefixWord b u) (orient b v) :=
  ⟨!b, (end_rev _ _).mpr ((orient_start (!b) u).mpr hu),
    by simpa using (orient_start b v).mpr hv⟩

def assemble (n : ℕ) : TypeC.Normal n → AtLength Good n
  | .inl w => ⟨w.val, w.property.1, .inl w.property.2⟩
  | .inr (b, ⟨i,v,u⟩) =>
    ⟨prefixWord b u.val ++ orient b v.val,
      by simp only [prefixWord, List.length_append, List.length_reverse, orient_length,
           u.property.1, v.property.1]; omega,
      .inr ⟨b, prefixWord b u.val, orient b v.val, rfl, (end_rev _ _).mpr ((orient_start (!b) u.val).mpr u.property.2.2),
        (orient_start b _).mpr v.property.2.2,
        (path_reverse _).mpr ((orient_path (!b) _).mpr u.property.2.1),
        by rw [orient_twice]; exact v.property.2.1⟩⟩

theorem assemble_bijective (n : ℕ) : Function.Bijective (assemble n) := by
  constructor
  · intro p q h
    have e := congrArg Subtype.val h
    rcases p with w | ⟨b,i,v,u⟩ <;> rcases q with z | ⟨c,k,y,x⟩
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact (w.property.2.1 (prefixWord c x.val) (orient c y.val) e
        (join_ok (b := c) x.property.2.2 y.property.2.2)).elim
    · exact (z.property.2.1 (prefixWord b u.val) (orient b v.val) e.symm
        (join_ok (b := b) u.property.2.2 v.property.2.2)).elim
    · obtain ⟨eu,ev⟩ := last_unique
        (u := prefixWord b u.val) (v := orient b v.val) (x := prefixWord c x.val) (y := orient c y.val)
        e (join_ok u.property.2.2 v.property.2.2) (join_ok x.property.2.2 y.property.2.2)
        ((orient_irred _ _).mpr v.property.2.1.1) ((orient_irred _ _).mpr y.property.2.1.1)
      have eb : b = c := by
        have hb := (orient_start b _).mpr v.property.2.2
        rw [ev] at hb
        have hc := (orient_start c _).mpr y.property.2.2
        exact Option.some.inj (Option.some.inj (hb.symm.trans hc))
      subst c
      have ey : v.val = y.val := by simpa only [orient_twice] using congrArg (orient b) ev
      have ex : u.val = x.val := by
        simpa only [prefixWord, List.reverse_reverse, orient_twice] using
          congrArg (fun a : Word => orient (!b) a.reverse) eu
      have ei : i = k := Fin.ext (v.property.1.symm.trans
        ((congrArg List.length ey).trans y.property.1))
      subst k
      have hv : v = y := Subtype.ext ey
      have hu : u = x := Subtype.ext ex
      subst y x
      rfl
  · rintro ⟨w,hn,hw⟩
    rcases hw with h | ⟨b,u,v,rfl,he,hs,hp,ht⟩
    · exact ⟨.inl ⟨w,hn,h⟩,rfl⟩
    · rw [List.length_append] at hn
      have hstart (a : Bool) (s : Word) (h : Starts a s) : Starts true (orient a s) :=
        (orient_start a (orient a s)).mp (by rw [orient_twice]; exact h)
      refine ⟨.inr (b, ⟨⟨v.length,by omega⟩,
        ⟨orient b v, orient_length _ _, ht, hstart _ _ hs⟩,
        ⟨orient (!b) u.reverse, by simp only [orient_length, List.length_reverse]; omega,
          (orient_path (!b) u.reverse).mpr ((path_reverse u).mpr hp),
          hstart (!b) u.reverse (by simpa [Starts, Ends] using he)⟩⟩), ?_⟩
      apply Subtype.ext
      change prefixWord b (orient (!b) u.reverse) ++ orient b (orient b v) = u ++ v
      simp only [prefixWord, orient_twice, List.reverse_reverse]

/-- A true bit indicates an omitted root, including the last simple root.
The round trip rejects common cuts, which have no ternary letter. -/
abbrev Pair (n : ℕ) := Composition (n+1) × Composition (n+1)

def Test (n : ℕ) (p : Pair n) : Prop :=
  let cols := (CutPair.columns n p).val
  let w := cols.map CutPair.decode
  w.map CutPair.encode = cols ∧ Good w

def ordered (n : ℕ) := Nat.card {p : Pair n // Test n p}

def expand (n : ℕ) (w : AtLength Good n) : {p : Pair n // Test n p} :=
  let cols : List.Vector (Bool × Bool) n :=
    ⟨w.val.map CutPair.encode, by rw [List.length_map, w.property.1]⟩
  ⟨(CutPair.columns n).symm cols, by
    dsimp only [Test]
    rw [Equiv.apply_symm_apply]
    change ((w.val.map CutPair.encode).map CutPair.decode).map CutPair.encode =
      w.val.map CutPair.encode ∧ Good ((w.val.map CutPair.encode).map CutPair.decode)
    rw [CutPair.decode_encode]
    exact ⟨rfl,w.property.2⟩⟩

private theorem expand_cols (n : ℕ) (w : AtLength Good n) :
    (CutPair.columns n (expand n w).val).val = w.val.map CutPair.encode := by
  simp [expand]

theorem expand_bijective (n : ℕ) : Function.Bijective (expand n) := by
  constructor
  · intro x y e
    have he : x.val.map CutPair.encode = y.val.map CutPair.encode := by
      rw [← expand_cols n x, ← expand_cols n y, e]
    apply Subtype.ext
    simpa only [CutPair.decode_encode] using congrArg (List.map CutPair.decode) he
  · rintro ⟨p,h⟩
    let w : AtLength Good n := ⟨(CutPair.columns n p).val.map CutPair.decode,
      by rw [List.length_map]; exact (CutPair.columns n p).property, h.2⟩
    refine ⟨w, Subtype.ext ((CutPair.columns n).injective ?_)⟩
    apply Subtype.ext
    rw [expand_cols]
    exact h.1

theorem equal_C (n : ℕ) : ordered n = TypeC.ordered n :=
  Nat.card_congr ((Equiv.ofBijective _ (assemble_bijective n)).trans
    (Equiv.ofBijective _ (expand_bijective n))).symm

theorem renewal (n : ℕ) :
    ordered n = TypeC.H n + 2 * ∑ i ∈ Finset.range (n+1), TypeC.L i * V (n-i) := by
  rw [equal_C, TypeC.renewal]

theorem main_result :
    ∃ ρ : ℝ, IsRoot ρ ∧ (∀ x, IsRoot x → x = ρ) ∧ 87/50 < ρ⁻¹ ∧
      0 < TypeC.constant ρ ∧ ∃ θ B : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧
        ∀ n : ℕ, |(ordered n : ℝ) / (ρ⁻¹)^n - TypeC.constant ρ| ≤ B * θ^n := by
  simpa only [equal_C] using TypeC.main_result

theorem dominant_pole {ρ : ℝ} (hs : IsRoot ρ) :
    ∃ R : ℝ, ρ < R ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h {z | ‖z‖ < R} ∧
      (∀ z : ℂ, ‖z‖ < ρ →
        HasSum (fun n : ℕ => (ordered n : ℂ) * z^n)
          (h z + (TypeC.constant ρ : ℂ) / (1 - z / ρ))) ∧
      (∃ hm : MeromorphicAt (fun z => h z + (TypeC.constant ρ : ℂ) / (1 - z / ρ)) (ρ : ℂ),
        hm.order = ((-1 : ℤ) : WithTop ℤ)) := by
  simpa only [equal_C] using TypeC.dominant_pole hs

end Seaweed.TypeB

#print axioms Seaweed.TypeB.main_result
#print axioms Seaweed.TypeB.dominant_pole
