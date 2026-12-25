import Parity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Nodup

namespace QueenWitnesses

open Finset

def rows (n w : ℕ) : List GlinskiCell := (List.range (2*n-1)).map fun i =>
  let x := coordinate n i
  let y := coordinate n ((w >>> (5*i)) &&& 31)
  (x,y,-x-y)

def symbol (n : ℕ) (p : GlinskiCell) : ℕ :=
  (p.2.1 + (n-1 : ℕ)).toNat <<< (5 * (p.1 + (n-1 : ℕ)).toNat)

def rowBoard (n w : ℕ) := (rows n w).toFinset

def project (i : Fin 6) (p : GlinskiCell) : ℤ :=
  ![p.1,p.2.1,p.2.2,p.1-p.2.1,p.2.1-p.2.2,p.2.2-p.1] i

private instance (n : ℕ) (p : GlinskiCell) : Decidable (glinskiInside n p) := by
  unfold glinskiInside
  infer_instance

def ValidRows (n w : ℕ) : Prop :=
  let ys := rows n w
  (∀ i : Fin 6, (ys.map (project i)).Nodup) ∧
  (∀ p ∈ ys, glinskiInside n p) ∧
  (ys.map (symbol n)).sum = w ∧
  ∃ p ∈ ys, p.1 = 1 ∧ p.2.1 < p.2.2

instance (n w : ℕ) : Decidable (ValidRows n w) := by
  unfold ValidRows
  infer_instance

private theorem verified {n w : ℕ} (h : ValidRows n w) :
    glinskiQueens n (rowBoard n w) ∧
    (∑ p ∈ rowBoard n w, symbol n p) = w ∧
    positive (rowBoard n w) := by
  obtain ⟨axes, inside, encoded, oriented⟩ := h
  have nodup : (rows n w).Nodup := List.Nodup.of_map _ (axes 0)
  have size : (rowBoard n w).card = 2*n-1 := by
    rw [rowBoard, List.toFinset_card_of_nodup nodup]
    simp [rows]
  have injects (i : Fin 6) : Set.InjOn (project i) (rowBoard n w : Set GlinskiCell) := by
    apply injOn_of_card_image_eq
    have eq : (rowBoard n w).image (project i) = ((rows n w).map (project i)).toFinset := by
      ext p
      simp [rowBoard]
    rw [eq, List.toFinset_card_of_nodup (axes i), rowBoard, List.toFinset_card_of_nodup nodup,
      List.length_map]
  refine ⟨⟨size, fun p hp => inside p (List.mem_toFinset.mp hp), ?_⟩, ?_, ?_⟩
  · intro p hp q hq ne
    have separate (i : Fin 6) : project i p ≠ project i q :=
      fun eq => ne (injects i hp hq eq)
    exact ⟨separate 0, separate 1, separate 2, separate 3, separate 4, separate 5⟩
  · rw [rowBoard, List.sum_toFinset _ nodup]
    exact encoded
  · obtain ⟨p, hp, h1, h2⟩ := oriented
    exact ⟨p, List.mem_toFinset.mpr hp, h1, h2⟩

theorem rows_lower (n : ℕ) (hn : 2 ≤ n) (masks : List ℕ) (nd : masks.Nodup)
    (valid : ∀ w ∈ masks, ValidRows n w) : 2 * masks.length ≤ glinskiCount n := by
  let _ := finiteBoards n
  let f (w : masks.toFinset) : Representative n :=
    let h := verified (valid w.val (List.mem_toFinset.mp w.property))
    ⟨⟨rowBoard n w.val, h.1⟩, h.2.2⟩
  have hf : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    have hx := (verified (valid x.val (List.mem_toFinset.mp x.property))).2.1
    have hy := (verified (valid y.val (List.mem_toFinset.mp y.property))).2.1
    exact hx.symm.trans ((congrArg (fun p : Representative n => ∑ q ∈ p.val.val, symbol n q) e).trans hy)
  have le := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup nd] at le
  change 2 * masks.length ≤ Nat.card (Placement n)
  rw [← Nat.card_congr (representatives n hn), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  omega

end QueenWitnesses
