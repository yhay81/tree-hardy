import TreeLean.C.CanonicalShiftSix

/-! # Canonical first steps at the remaining small label counts -/

open Ordinal
namespace TreeLean.GapOne
open OrdinaryDiagonal C C.FiniteLabel

theorem zero_or_one_of_norm_le_three {r : VT} (hr : NF r) (hs : ts r ≤ 3) : r = VT.zero ∨ r = VT.one := by
  by_cases hz : r = VT.zero
  · exact .inl hz
  right
  apply C.OneLabel.one_of_norm_two hr
  have h2 := two_le_ts hr hz
  cases r with
  | zero => contradiction
  | add p r =>
    obtain ⟨hp,hpn,hr,hr0,_⟩ := (NF_add_iff ..).1 hr
    have h1 := two_le_ts hpn (by rintro rfl; cases hp)
    have h2 := two_le_ts hr hr0
    rw [ts_add] at hs; omega
  | phi l A g =>
    rw [ts_phi] at hs ⊢
    cases A with
    | nil => simp only [List.length_nil] at hs ⊢; omega
    | cons a A =>
      obtain ⟨ha,_,_,hhead⟩ := (NF_phi_iff ..).1 hr
      have := two_le_ts (ha a (by simp)).1 (by simpa using hhead)
      simp only [List.map_cons,List.sum_cons,List.length_cons] at hs
      have := Nat.mul_le_mul (show 3 ≤ A.length+1+2 by omega) (show 3 ≤ 1+l+(ts a+(A.map ts).sum)+ts g by omega)
      omega

/-- If high principals of norm at most B all equal p, a term in the same
window that reaches p consists of p followed by its remaining summands. -/
theorem power_window {p : VT} {e : Ordinal.{0}} (hfix : ω^e = p.repr) (hp : 0 < p.repr)
    {B : ℕ} {R : Ordinal.{0}}
    (high : ∀ l A g, NF (.phi l A g) → (VT.phi l A g).repr < R →
      ts (.phi l A g) ≤ B → p.repr ≤ (VT.phi l A g).repr → VT.phi l A g = p)
    (t : VT) (ht : NF t) (hc : t.repr < R) (hs : ts t ≤ B) (hh : p.repr ≤ t.repr) :
    ∃ r, NF r ∧ t.repr = p.repr + r.repr ∧ ts t = ts p + ts r := by
  cases t with
  | zero => rw [repr_zero] at hh; exact False.elim (hp.not_ge hh)
  | phi l A g =>
    rw [high l A g ht hc hs hh]
    exact ⟨_,NF_zero,by simp [repr_zero],by simp [show ts VT.zero = 0 by rw [ts]]⟩
  | add a r =>
    obtain ⟨hphi,ha,hr,_,_⟩ := (NF_add_iff ..).1 ht
    have hha : p.repr ≤ a.repr := by
      by_contra! h
      apply hh.not_gt
      rw [← hfix] at h ⊢
      exact repr_lt_of_lead ht (by simp) (by simpa [VT.lead] using h)
    rw [repr_add] at hc
    rw [ts_add] at hs
    cases a with
    | phi l A g =>
      obtain rfl := high l A g ha ((le_add_right le_rfl).trans_lt hc) (by omega) hha
      exact ⟨r,hr,repr_add ..,ts_add ..⟩
    | _ => cases hphi

theorem principal_window {p : VT} (hfix : ω^p.repr = p.repr) (hp : 0 < p.repr)
    {B : ℕ} {R : Ordinal.{0}}
    (high : ∀ l A g, NF (.phi l A g) → (VT.phi l A g).repr < R →
      ts (.phi l A g) ≤ B → p.repr ≤ (VT.phi l A g).repr → VT.phi l A g = p)
    (t : VT) (ht : NF t) (hc : t.repr < R) (hs : ts t ≤ B) (hh : p.repr ≤ t.repr) :
    ∃ r, NF r ∧ t.repr = p.repr + r.repr ∧ ts t = ts p + ts r :=
  power_window hfix hp high t ht hc hs hh

end TreeLean.GapOne
