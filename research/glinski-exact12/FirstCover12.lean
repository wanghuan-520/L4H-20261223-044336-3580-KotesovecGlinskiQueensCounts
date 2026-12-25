import Covered12
import Index12

namespace Q.Twelve

theorem coveredFromFirst
    {wins : List ℕ} {lanes : List Lane}
    (certs : ∀ lane ∈ lanes, certified 12 idx lane)
    {p : Cell} {move : Move}
    (validMoveCheck : verify p move = true)
    (covered : Covered wins lanes move.compatible (2 ^ idx p))
    {s : Finset Cell} (sol : glinskiQueens 12 s) (hp : p ∈ s) :
    ∃ w ∈ wins, ∀ q ∈ s, bitOn w (idx q) := by
  apply covered 12 idx certs s sol
  intro q hq
  by_cases e : q = p
  · subst q
    right
    simp [bitOn]
  exact Or.inl (validMove validMoveCheck sol hp q hq e)

end Q.Twelve
