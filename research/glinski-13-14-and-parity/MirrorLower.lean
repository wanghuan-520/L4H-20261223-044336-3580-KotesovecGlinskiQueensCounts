import QueenWitnesses
import Mathlib.Data.List.Sort

namespace QueenWitnesses

open Finset

def reflect (p : GlinskiCell) : GlinskiCell := (p.1, p.2.2, p.2.1)

theorem reflect_involutive : Function.Involutive reflect := by
  rintro ⟨x, y, z⟩
  rfl

theorem reflect_queens {n : ℕ} {s : Finset GlinskiCell} (h : glinskiQueens n s) :
    glinskiQueens n (s.image reflect) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_image_of_injective _ reflect_involutive.injective, h.1]
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨e, a, b, c⟩ := h.2.1 q hq
    exact ⟨by simp only [reflect]; omega, a, c, b⟩
  · intro p hp q hq ne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
    have npq : x ≠ y := fun e => ne (congrArg reflect e)
    obtain ⟨a,b,c,d,e,f⟩ := h.2.2 x hx y hy npq
    simp only [glinskiSeparate, reflect]
    omega

theorem complement {n : ℕ} {a b : Finset GlinskiCell}
    (h : glinskiQueens n a) (positive : ∃ p ∈ a, p.1 = 1 ∧ p.2.1 < p.2.2)
    (positive' : ∃ p ∈ b, p.1 = 1 ∧ p.2.1 < p.2.2) : a ≠ b.image reflect := by
  intro e
  obtain ⟨p,hp,hx,hs⟩ := positive
  obtain ⟨q,hq,hx',hs'⟩ := positive'
  have hq' : reflect q ∈ a := e.symm ▸ mem_image_of_mem _ hq
  have r : p ≠ reflect q := by
    intro eq
    rw [eq] at hs
    change q.2.2 < q.2.1 at hs
    exact (not_lt_of_ge (le_of_lt hs')) hs
  exact (h.2.2 p hp (reflect q) hq' r).1 (hx.trans hx'.symm)

/-- An orientation for witnesses which puts them on one side of reflection. -/
def Oriented (n w : ℕ) : Prop :=
  ∃ p ∈ board n w, p.1 = 1 ∧ p.2.1 < p.2.2

instance (n w : ℕ) : Decidable (Oriented n w) := by
  unfold Oriented
  infer_instance

theorem increasing_nodup {xs : List ℕ} (h : xs.IsChain (· < ·)) : xs.Nodup :=
  (List.sortedLT_iff_isChain.mpr h).pairwise.imp (fun e => Nat.ne_of_lt e)

theorem mirror_lower (n : ℕ) (masks : List ℕ) (nd : masks.Nodup)
    (valid : ∀ w ∈ masks, Valid n w ∧ Oriented n w) :
    2 * masks.length ≤ glinskiCount n := by
  let _ := finiteBoards n
  let certified (w : masks.toFinset) := valid w.val (List.mem_toFinset.mp w.property)
  let f (arg : Bool × masks.toFinset) : {s : Finset GlinskiCell // glinskiQueens n s} :=
    if arg.1 then
      ⟨(board n arg.2.val).image reflect, reflect_queens (certified arg.2).1.1⟩
    else
      ⟨board n arg.2.val, (certified arg.2).1.1⟩
  have recover_eq (w v : masks.toFinset) (e : board n w.val = board n v.val) : w = v := by
    apply Subtype.ext
    exact (certified w).1.2.symm.trans ((congrArg (recover n) e).trans (certified v).1.2)
  have reflect_eq (w v : masks.toFinset)
      (e : (board n w.val).image reflect = (board n v.val).image reflect) : w = v := by
    apply recover_eq
    simpa [image_image, Function.comp_def, reflect_involutive] using
      congrArg (fun t : Finset GlinskiCell => t.image reflect) e
  have hf : Function.Injective f := by
    rintro ⟨a,w⟩ ⟨b,v⟩ he
    have eq := congrArg (fun s : {s : Finset GlinskiCell // glinskiQueens n s} => s.val) he
    cases a <;> cases b
    · exact Prod.ext rfl (recover_eq w v eq)
    · exact False.elim (complement (certified w).1.1 (certified w).2 (certified v).2 eq)
    · exact False.elim (complement (certified v).1.1 (certified v).2 (certified w).2 eq.symm)
    · exact Prod.ext rfl (reflect_eq w v eq)
  have le := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_coe, List.toFinset_card_of_nodup nd] at le

end QueenWitnesses
