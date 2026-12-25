import Index12

namespace Q.Twelve

open Finset

def checkLine12 (lane : Lane) (i : Fin 3) (j : ℤ) : Bool :=
  points12.all fun p =>
    !(axis i p == j) ||
      (lane.mask.testBit (idx p) &&
        lane.choices.any (fun m => m.bit == idx p && verify p m))

theorem lineSound12 {lane : Lane} {i : Fin 3} {j : ℤ}
    (hj : j ∈ line 12) (h : checkLine12 lane i j = true) : certified 12 idx lane := by
  intro s sol
  rw [← fill sol i] at hj
  obtain ⟨p, hp, eq⟩ := mem_image.mp hj
  have b := List.all_eq_true.mp h p (present12 p (mem_pool.mpr (sol.2.1 p hp)))
  simp only [eq, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    List.any_eq_true, beq_iff_eq] at b
  obtain ⟨mask, m, hm, e, t⟩ := b
  exact ⟨p, hp, mask, m, hm, e, validMove t sol hp⟩

end Q.Twelve
