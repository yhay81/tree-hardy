import TreeLean.Proof.TextbookNorm

/-! # The cost of reaching the first cap at a positive level

In a same-level comparison, the first iterate of a positive-level Veblen
function already exceeds one. Thus the middle argument of `φ_K(1,0)`
does not cost an extra iteration when `K > 0`. The ordinary level-free
norm remains a sufficient bound for every term. -/

namespace TreeLean

open VT

noncomputable section

open Classical in
def accessSize : VT → ℕ
  | .zero => 0
  | .add p r => accessSize p + accessSize r
  | .phi k args g =>
    if 0 < k ∧ args = [VT.one] ∧ g = VT.zero then 2 else tn (.phi k args g)

theorem accessSize_zero : accessSize VT.zero = 0 := rfl
theorem accessSize_add (p r) : accessSize (.add p r) = accessSize p + accessSize r := rfl
theorem accessSize_one : accessSize VT.one = 2 := by
  simp [VT.one, accessSize, tn_phi, tn_zero]

theorem accessSize_le_tn : ∀ t, accessSize t ≤ tn t
  | .zero => by rw [tn_zero, accessSize_zero]
  | .add p r => by rw [accessSize_add, tn_add]; exact Nat.add_le_add (accessSize_le_tn p) (accessSize_le_tn r)
  | .phi k A g => by rw [accessSize]; split <;> first | exact tn_phi_ge .. | exact le_rfl

theorem accessSize_phi_ge (k A g) : 2 ≤ accessSize (.phi k A g) := by
  rw [accessSize]; split <;> first | exact le_rfl | exact tn_phi_ge ..

theorem accessSize_length_le (k A g) : A.length ≤ accessSize (.phi k A g) := by
  rw [accessSize]; split
  · rename_i h; simp [h.2.1]
  · have := tn_length_le k A g; omega

theorem accessSize_last_lt (k A g) : accessSize g < accessSize (.phi k A g) := by
  rw [accessSize.eq_3]; split
  · rename_i h; simp [h.2.2, accessSize_zero]
  · exact (accessSize_le_tn _).trans_lt (tn_last_lt ..)

theorem accessSize_arg {k A g x} (hx : x ∈ A) :
    accessSize x < accessSize (.phi k A g) ∨
      (0 < k ∧ x = VT.one ∧ accessSize (.phi k A g) = 2) := by
  rw [accessSize.eq_3]; split
  · rename_i h; exact .inr ⟨h.1, by simpa [h.2.1] using hx, rfl⟩
  · exact .inl ((accessSize_le_tn _).trans_lt (tn_arg_lt hx))

theorem accessSize_arg_le {k A g x} (hx : x ∈ A) : accessSize x ≤ accessSize (.phi k A g) := by
  rcases accessSize_arg (k := k) (g := g) hx with h | ⟨_, rfl, he⟩
  · exact h.le
  · rw [accessSize_one, he]

end
end TreeLean
