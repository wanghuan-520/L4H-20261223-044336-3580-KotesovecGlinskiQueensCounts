import MirrorLower

namespace QueenWitnesses

open Finset

abbrev Placement (n : ℕ) := {s : Finset GlinskiCell // glinskiQueens n s}

def positive (s : Finset GlinskiCell) : Prop :=
  ∃ p ∈ s, p.1 = 1 ∧ p.2.1 < p.2.2

abbrev Representative (n : ℕ) := {s : Placement n // positive s.val}

/-- All first-coordinate values are used by every full placement. -/
theorem covers_first {n : ℕ} {s : Finset GlinskiCell} (h : glinskiQueens n s) :
    s.image Prod.fst = Icc (1 - (n : ℤ)) ((n : ℤ) - 1) := by
  have hi : Set.InjOn Prod.fst (s : Set GlinskiCell) := by
    intro p hp q hq eq
    by_contra neq
    exact (h.2.2 p hp q hq neq).1 eq
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have hb := (h.2.1 p hp).2.1
    rw [mem_Icc]
    omega
  · rw [card_image_of_injOn hi, h.1, Int.card_Icc]
    omega

theorem positive_or_reflect {n : ℕ} (hn : 2 ≤ n) (s : Placement n) :
    positive s.val ∨ positive (s.val.image reflect) := by
  have loc : (1 : ℤ) ∈ s.val.image Prod.fst := by
    rw [covers_first s.property,mem_Icc]
    omega
  obtain ⟨p,hp,px⟩ := mem_image.mp loc
  have plane := (s.property.2.1 p hp).1
  change p.1 + p.2.1 + p.2.2 = 0 at plane
  have ne : p.2.1 ≠ p.2.2 := by
    change p.1 = 1 at px
    omega
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact Or.inl ⟨p,hp,px,lt⟩
  · exact Or.inr ⟨reflect p,mem_image_of_mem reflect hp,px,gt⟩

theorem board_reflect_eq (s : Finset GlinskiCell) : (s.image reflect).image reflect = s := by
  simp [image_image, reflect_involutive]

noncomputable def representatives (n : ℕ) (hn : 2 ≤ n) :
    Bool × Representative n ≃ Placement n := by
  let f (a : Bool × Representative n) : Placement n :=
    if a.1 then ⟨a.2.val.val.image reflect, reflect_queens a.2.val.property⟩ else a.2.val
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨a,s⟩ ⟨b,t⟩ h
    have e := congrArg (fun z : Placement n => z.val) h
    cases a <;> cases b
    · exact Prod.ext rfl (Subtype.ext (Subtype.ext e))
    · exact False.elim (complement s.val.property s.property t.property e)
    · exact False.elim (complement t.val.property t.property s.property e.symm)
    · change s.val.val.image reflect = t.val.val.image reflect at e
      exact Prod.ext rfl (Subtype.ext (Subtype.ext
        (by simpa only [board_reflect_eq] using
          congrArg (fun z : Finset GlinskiCell => z.image reflect) e)))
  · intro s
    rcases positive_or_reflect hn s with h | h
    · exact ⟨(false,⟨s,h⟩),rfl⟩
    · refine ⟨(true,⟨⟨s.val.image reflect, reflect_queens s.property⟩, h⟩),Subtype.ext ?_⟩
      exact board_reflect_eq s.val

theorem count_even {n : ℕ} (hn : 2 ≤ n) : Even (glinskiCount n) := by
  let _ := finiteBoards n
  change Even (Nat.card (Placement n))
  rw [← Nat.card_congr (representatives n hn), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  exact ⟨Nat.card (Representative n), Nat.two_mul _⟩

#print axioms count_even

end QueenWitnesses
