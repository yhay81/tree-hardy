import TreeLean.C.WeakTreeComparison

namespace TreeLean.C.OneLabel
open Ordinal

theorem norm_two {t : VT} (ht : NF t) (hn : t ≠ VT.zero) : 2 ≤ ts t :=
  two_le_ts t (NF_ne_zero_isZ ht hn)

theorem zero_of_norm_zero {t : VT} (ht : NF t) (h : ts t = 0) : t = VT.zero := by
  by_contra hn
  have := norm_two ht hn
  omega

theorem one_of_norm_two {t : VT} (ht : NF t) (h : ts t = 2) : t = VT.one := by
  cases t with
  | zero => simp [ts] at h
  | add p r =>
    obtain ⟨hp,hpn,hr,hr0,_⟩ := (NF_add_iff ..).1 ht
    have hp0 : p ≠ VT.zero := by rintro rfl; cases hp
    have := norm_two hpn hp0
    have := norm_two hr hr0
    rw [ts_add] at h
    omega
  | phi l A g =>
    have hg := ((NF_phi_iff ..).1 ht).2.1
    rw [ts_phi] at h
    have hh : A.length = 0 ∧ l = 0 ∧ ts g = 0 := by
      constructor
      · nlinarith
      · constructor <;> nlinarith
    obtain ⟨ha,rfl,hg0⟩ := hh
    rw [List.eq_nil_of_length_eq_zero ha, zero_of_norm_zero hg hg0]
    rfl

end TreeLean.C.OneLabel
