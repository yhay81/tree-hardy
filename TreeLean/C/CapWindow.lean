import TreeLean.C.WeakTreeComparison

/-! # Normal forms near the minimum norm of a high-arity Veblen term -/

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

private theorem argument_norm {A : List VT} {a : VT} (ha : a ∈ A) :
    ts a ≤ (A.map ts).sum := le_sum_of_mem (List.mem_map_of_mem ha)

private theorem level_zero {l : ℕ} {A : List VT} {g : VT} (ht : NF (.phi l A g))
    (h : (VT.phi l A g).repr < levelBase 1 0) : l = 0 :=
  Nat.eq_zero_of_le_zero ((levOK_phi_iff 0 l A g).1 (levOK_of_repr_lt 0 _ ht h)).1

/-- Below the small Veblen ordinal, reaching `cap k` needs at least its own norm. -/
theorem below_cap_of_norm_lt (k : ℕ) (t : VT) (ht : NF t)
    (hS : t.repr < levelBase 1 0) (h : ts t < 3*k+9) : t.repr < (cap k).repr := by
  induction t using VT.ind with
  | hz => rw [repr_zero]; exact cap_pos _
  | ha p r ihp ihr =>
    obtain ⟨_,hp,hr,_,_⟩ := (NF_add_iff ..).1 ht
    rw [ts_add] at h
    rw [repr_add] at hS ⊢
    have hp' := ihp hp ((le_add_right le_rfl).trans_lt hS) (by omega)
    have hr' := ihr hr ((le_add_left le_rfl).trans_lt hS) (by omega)
    rw [← cap_fix k] at hp' hr' ⊢
    exact isPrincipal_add_omega0_opow _ hp' hr'
  | hp l A g ihA ihg =>
    obtain rfl := level_zero ht hS
    obtain ⟨ha,hg,hgv,hhead⟩ := (NF_phi_iff ..).1 ht
    rw [ts_phi] at h
    rw [repr_phi]
    apply phi_lt_cap
    · rw [List.length_map]
      cases A with
      | nil => simp
      | cons a as =>
        have hn : a ≠ VT.zero := by simpa using hhead
        have h2 := norm_two (ha a (by simp)).1 hn
        simp only [List.length_cons,List.map_cons,List.sum_cons] at h ⊢
        nlinarith
    · intro v hv
      obtain ⟨a,hm,rfl⟩ := List.mem_map.1 hv
      have := argument_norm hm
      exact ihA a hm (ha a hm).1 ((ha a hm).2.trans hS) (by nlinarith)
    · exact ihg hg (hgv.trans hS) (by nlinarith)

/-- In the norm window below `4(k+2)`, a principal term at or above `cap k`
must itself be one of the caps. There is only room for the leading argument 1. -/
private theorem principal_window (k l : ℕ) (A : List VT) (g : VT) (ht : NF (.phi l A g))
    (hS : (VT.phi l A g).repr < levelBase 1 0) (hhigh : (cap k).repr ≤ (VT.phi l A g).repr)
    (hn : ts (.phi l A g) < 4*(k+2)) : ∃ d, VT.phi l A g = cap (k+d) := by
  obtain rfl := level_zero ht hS
  obtain ⟨ha,hg,hgv,hhead⟩ := (NF_phi_iff ..).1 ht
  rw [ts_phi] at hn
  have hlen : k < A.length := by
    by_contra! h
    apply (not_lt_of_ge hhigh)
    rw [repr_phi]
    apply phi_lt_cap
    · simpa using h
    · intro v hv
      obtain ⟨a,hm,rfl⟩ := List.mem_map.1 hv
      have := argument_norm hm
      exact below_cap_of_norm_lt k a (ha a hm).1 ((ha a hm).2.trans hS) (by nlinarith)
    · exact below_cap_of_norm_lt k g hg (hgv.trans hS) (by nlinarith)
  have htotal : (A.map ts).sum + ts g ≤ 2 := by
    by_contra! hb
    have := Nat.mul_le_mul (show k+2 ≤ A.length+2 by omega)
      (show 4 ≤ 1+0+(A.map ts).sum+ts g by omega)
    omega
  cases A with
  | nil => simp at hlen
  | cons a as =>
    have ha2 := norm_two (ha a (by simp)).1 (by simpa using hhead)
    simp only [List.map_cons,List.sum_cons] at htotal
    have he := one_of_norm_two (ha a (by simp)).1 (by omega)
    have hg0 := zero_of_norm_zero hg (by omega)
    have has : as = List.replicate as.length VT.zero := by
      apply List.eq_replicate_iff.2
      refine ⟨rfl,fun x hx => ?_⟩
      have := argument_norm hx
      exact zero_of_norm_zero (ha x (List.mem_cons_of_mem _ hx)).1 (by omega)
    simp only [List.length_cons] at hlen
    refine ⟨as.length-k, ?_⟩
    unfold cap
    rw [show k+(as.length-k) = as.length by omega, ← has, he, hg0]

/-- Every term in the same window consists of one cap followed by a small tail. -/
theorem cap_window (k : ℕ) (t : VT) (ht : NF t) (hS : t.repr < levelBase 1 0)
    (hhigh : (cap k).repr ≤ t.repr) (hn : ts t < 4*(k+2)) :
    ∃ d r, NF r ∧ r.repr < (cap k).repr ∧
      t.repr = (cap (k+d)).repr + r.repr ∧ ts t = 3*(k+d)+9+ts r := by
  cases t with
  | zero => rw [repr_zero] at hhigh; exact False.elim ((cap_pos k).not_ge hhigh)
  | phi l A g =>
    obtain ⟨d,he⟩ := principal_window k l A g ht hS hhigh hn
    exact ⟨d,.zero,NF_zero,repr_zero ▸ cap_pos k,by rw [he,repr_zero,add_zero],
      by simp only [he,cap_norm,show ts VT.zero = 0 by rw [ts],add_zero]⟩
  | add p r =>
    obtain ⟨hp,hpn,hr,_,_⟩ := (NF_add_iff ..).1 ht
    have hph : (cap k).repr ≤ p.repr := by
      by_contra! hl
      apply (not_lt_of_ge hhigh)
      rw [← cap_fix k] at hl ⊢
      exact repr_lt_of_lead ht (by simp) hl
    rw [repr_add] at hS ⊢
    rw [ts_add] at hn ⊢
    cases p with
    | phi l A g =>
      obtain ⟨d,he⟩ := principal_window k l A g hpn ((le_add_right le_rfl).trans_lt hS)
        hph (by omega)
      rw [he,cap_norm] at hn
      exact ⟨d,r,hr,below_cap_of_norm_lt k r hr ((le_add_left le_rfl).trans_lt hS) (by omega),
        by rw [he],by rw [he,cap_norm]⟩
    | _ => cases hp

end TreeLean.C.OneLabel
