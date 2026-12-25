import RowCertificates

namespace QueenWitnesses

/-- A projection value may be used once. The occupied positions are one natural-number bitset. -/
def distinctBits : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: rest, used => !(used.testBit a) && distinctBits rest (used ||| 2^a)

theorem distinctBits_sound {xs : List ℕ} {used : ℕ} (h : distinctBits xs used = true) :
    xs.Nodup ∧ ∀ a ∈ xs, used.testBit a = false := by
  induction xs generalizing used with
  | nil => simp
  | cons a xs ih =>
    simp only [distinctBits, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨nd, outside⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨?_, nd⟩, ?_⟩
    · intro hm
      have eq := outside a hm
      simp [Nat.testBit_two_pow_self] at eq
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h.1
      · have no := outside z hz
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at no
        exact no.1

private instance (n : ℕ) (p : GlinskiCell) : Decidable (glinskiInside n p) := by
  unfold glinskiInside
  infer_instance

def FastRowsOK (n w : ℕ) : Prop :=
  let ys := rows n w
  (∀ i : Fin 6,
    distinctBits (ys.map (fun p => (project i p + (2*n : ℕ)).toNat)) 0 = true) ∧
  (∀ p ∈ ys, glinskiInside n p) ∧
  (ys.map (symbol n)).sum = w ∧
  ∃ p ∈ ys, p.1 = 1 ∧ p.2.1 < p.2.2

instance (n w : ℕ) : Decidable (FastRowsOK n w) := by
  unfold FastRowsOK
  infer_instance

theorem fastRows_sound {n w : ℕ} (h : FastRowsOK n w) : ValidRows n w := by
  obtain ⟨axes, rest⟩ := h
  refine ⟨?_, rest⟩
  intro i
  apply List.Nodup.of_map fun z : ℤ => (z + (2*n : ℕ)).toNat
  rw [List.map_map]
  exact (distinctBits_sound (axes i)).1

theorem fast_rows_lower (n : ℕ) (hn : 2 ≤ n) (masks : List ℕ) (nd : masks.Nodup)
    (valid : ∀ w ∈ masks, FastRowsOK n w) : 2 * masks.length ≤ glinskiCount n :=
  rows_lower n hn masks nd (fun w hw => fastRows_sound (valid w hw))

end QueenWitnesses
