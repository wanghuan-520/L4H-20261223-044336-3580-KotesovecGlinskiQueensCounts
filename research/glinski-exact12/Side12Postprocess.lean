import Valid12
import Card12

namespace Q.Twelve

open Finset

private def reflectCells : List Cell → ℕ
  | [] => 0
  | p :: ps => 2 ^ idx (flip p) ||| reflectCells ps

private theorem reflectCells_bit {p : Cell} {ps : List Cell} (hp : p ∈ ps) :
    bitOn (reflectCells ps) (idx (flip p)) := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
      rcases List.mem_cons.mp hp with rfl | hq
      · simp [reflectCells, bitOn, Nat.testBit_or, Nat.testBit_two_pow_self]
      · have bit : (reflectCells qs).testBit (idx (flip p)) = true := ih hq
        simp [reflectCells, bitOn, Nat.testBit_or, bit]

private def reflectedMask (w : ℕ) : ℕ :=
  reflectCells (marked w)

set_option maxHeartbeats 2000000 in
private theorem wins_reflect : wins.all (fun w => wins.contains (reflectedMask w)) = true := by
  decide +kernel

theorem countFromFirstSix
    (U : ∀ s, glinskiQueens 12 s → (∃ p ∈ s, p.1 = -11 ∧ p.2.1 < 6) →
      ∃ w ∈ wins, ∀ q ∈ s, bitOn w (idx q)) :
    glinskiCount 12 = 72 := by
  rw [← size]
  apply countWins validWins noDup
  intro s sol
  have good := complete.mpr sol
  have left : (-11 : ℤ) ∈ line 12 := by decide
  rw [← good.2.2] at left
  obtain ⟨p, hp, row⟩ := mem_image.mp left
  by_cases firstHalf : p.2.1 < 6
  · exact U s sol ⟨p, hp, row, firstHalf⟩
  have inside := (sol.2.1 p hp).1
  have flippedHalf : (flip p).2.1 < 6 := by
    change p.2.2 < 6
    omega
  obtain ⟨w, hw, bits⟩ :=
    U (s.image flip) (complete.mp (flipGood good))
      ⟨flip p, mem_image_of_mem flip hp, row, flippedHalf⟩
  refine ⟨reflectedMask w, List.contains_iff_mem.mp (List.all_eq_true.mp wins_reflect w hw),
    ?_⟩
  intro q hq
  have hflip : flip q ∈ s.image flip := mem_image_of_mem flip hq
  have markedFlip : flip q ∈ marked w :=
    List.mem_filter.mpr
      ⟨present12 _ (mem_pool.mpr ((complete.mp (flipGood good)).2.1 _ hflip)), bits _ hflip⟩
  simpa only [reflectedMask, back] using reflectCells_bit markedFlip

#print axioms countFromFirstSix

end Q.Twelve
