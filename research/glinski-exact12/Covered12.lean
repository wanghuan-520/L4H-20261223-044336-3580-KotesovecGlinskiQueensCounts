import Cover12
import Divide11

namespace Q.Twelve

def Covered (wins : List ℕ) (lanes : List Lane) (available selected : ℕ) : Prop :=
  ∀ (n : ℕ) (index : Cell → ℕ), (∀ l ∈ lanes, certified n index l) →
    ∀ s, glinskiQueens n s → feasible index s available selected →
      ∃ w ∈ wins, ∀ q ∈ s, bitOn w (index q)

theorem checkedBlock {wins : List ℕ} {lanes : List Lane} {a b t d r : ℕ}
    (ok : checkTree wins lanes d a b t = some r) : Covered wins lanes a b :=
  fun _ _ h _ sol f => cover wins h ok sol f

/-- A split is sound when the listed lane has not yet been covered and every
legal candidate listed in that lane leads to a covered state. -/
theorem splitBlock {wins : List ℕ} {lanes : List Lane} {a b : ℕ}
    {lane : Lane} {children : List (ℕ × ℕ)}
    (hl : lane ∈ lanes) (zero : b &&& lane.mask = 0)
    (e : kids a b lane = children)
    (childrenCover : ∀ p ∈ children, Covered wins lanes p.1 p.2) :
    Covered wins lanes a b := by
  intro n index cert s sol f
  obtain ⟨p, hp, mask, m, hm, bit, compat⟩ := cert lane hl s sol
  have ha : bitOn a m.bit := by
    rw [bit]
    apply (f p hp).resolve_right
    intro x
    have u := congrArg (fun k : ℕ => k.testBit (index p)) zero
    simp [bitOn] at x mask
    simp [Nat.testBit_and, x, mask] at u
  rw [← e] at childrenCover
  apply childrenCover _ (List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, ha⟩, rfl⟩)
    n index cert s sol
  intro q hq
  by_cases eq : q = p
  · subst q
    right
    simp [bitOn, Nat.testBit_or, bit]
  have g := compat q hq eq
  rcases f q hq with x | x
  · left
    show (a &&& m.compatible).testBit (index q) = true
    rw [Nat.testBit_and]
    exact Bool.and_eq_true_iff.mpr ⟨x, g⟩
  · right
    unfold bitOn at *
    simp [Nat.testBit_or, x]

end Q.Twelve
