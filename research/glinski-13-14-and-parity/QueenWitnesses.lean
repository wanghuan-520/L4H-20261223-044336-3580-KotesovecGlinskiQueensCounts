import Target
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace QueenWitnesses

open Finset

private instance insideDecidable (n : ℕ) (p : GlinskiCell) : Decidable (glinskiInside n p) := by
  unfold glinskiInside
  infer_instance

private instance separateDecidable (p q : GlinskiCell) : Decidable (glinskiSeparate p q) := by
  unfold glinskiSeparate
  infer_instance

private instance queensDecidable (n : ℕ) (s : Finset GlinskiCell) : Decidable (glinskiQueens n s) := by
  unfold glinskiQueens
  infer_instance

def coordinate (side index : ℕ) : ℤ := (index : ℤ) - (side - 1 : ℕ)

def grid (n : ℕ) : List GlinskiCell :=
  (List.range (2*n-1)).flatMap fun i =>
    (List.range (2*n-1)).map fun j => (coordinate n i, coordinate n j,
      -coordinate n i - coordinate n j)

/-- Place distinct bit positions at distinct grid coordinates. -/
def slot (n : ℕ) (p : GlinskiCell) : ℕ :=
  (p.1 + (n - 1 : ℕ)).toNat * (2*n-1) + (p.2.1 + (n - 1 : ℕ)).toNat

def board (n w : ℕ) : Finset GlinskiCell :=
  ((grid n).filter fun p => w.testBit (slot n p)).toFinset

def recover (n : ℕ) (s : Finset GlinskiCell) : ℕ :=
  ∑ p ∈ s, 2 ^ slot n p

/-- Both claims are evaluated by the Lean kernel for every supplied mask. -/
def Valid (n w : ℕ) : Prop :=
  glinskiQueens n (board n w) ∧ recover n (board n w) = w

instance (n w : ℕ) : Decidable (Valid n w) := by
  unfold Valid
  infer_instance

theorem finiteBoards (n : ℕ) : Finite {s : Finset GlinskiCell // glinskiQueens n s} := by
  let axis := Icc (-(n : ℤ)) (n : ℤ)
  let candidates := (axis ×ˢ axis ×ˢ axis).powerset
  have contained (p : {s : Finset GlinskiCell // glinskiQueens n s}) :
      p.val ∈ candidates := by
    apply mem_powerset.mpr
    intro q hq
    obtain ⟨_, hx, hy, hz⟩ := p.property.2.1 q hq
    simp only [axis, mem_product, mem_Icc]
    omega
  exact Finite.of_injective
    (fun p : {s : Finset GlinskiCell // glinskiQueens n s} => (⟨p.val, contained p⟩ : candidates))
    (fun _ _ h => Subtype.ext (congrArg (fun q : candidates => q.val) h))

theorem lower (n : ℕ) (masks : List ℕ) (nd : masks.Nodup)
    (valid : ∀ w ∈ masks, Valid n w) : masks.length ≤ glinskiCount n := by
  let _ := finiteBoards n
  let f (w : masks.toFinset) : {s : Finset GlinskiCell // glinskiQueens n s} :=
    ⟨board n w.val, (valid w.val (List.mem_toFinset.mp w.property)).1⟩
  have hf : Function.Injective f := by
    intro w v e
    apply Subtype.ext
    have left := (valid w.val (List.mem_toFinset.mp w.property)).2
    have right := (valid v.val (List.mem_toFinset.mp v.property)).2
    exact left.symm.trans ((congrArg (fun p : {s : Finset GlinskiCell // glinskiQueens n s} =>
      recover n p.val) e).trans right)
  have le := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup nd] at le

end QueenWitnesses
