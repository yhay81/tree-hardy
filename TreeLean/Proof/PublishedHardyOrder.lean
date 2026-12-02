import TreeLean.Proof.PublishedHardyCodes

/-! Normal forms and order basics for hereditary base-`Ω` polynomial names. -/

namespace TreeLean.FDW.Codes
open Ordinal Order Theta
noncomputable section

/-- Sums are in Cantor normal form; all digits are recursively normal. -/
def Normal : VT → Prop
  | .zero => True
  | .add p r => p.isPhi = true ∧ Normal p ∧ Normal r ∧ r ≠ .zero ∧ raw r.lead ≤ raw p
  | .phi _ A g => (∀ a ∈ A, Normal a) ∧ Normal g
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

theorem rawkey_pad (p : ℕ) (A : List VT) (g : VT) :
    pack (((List.replicate p VT.zero ++ A) ++ [g]).map raw) = pack ((A ++ [g]).map raw) := by
  induction p with
  | zero => simp
  | succ p ih =>
    simpa only [List.replicate_succ, List.cons_append, List.map_cons, pack, raw, mul_zero, zero_add] using ih

theorem pack_head_lt {u v : VT} {A B : List VT} (h : raw u < raw v) (hl : A.length = B.length) :
    pack ((u :: A).map raw) < pack ((v :: B).map raw) := by
  simp only [List.map_cons, pack, List.length_map, ← hl]
  apply lt_of_lt_of_le _ (le_self_add : big ^ A.length * raw v ≤ _)
  calc big ^ A.length * raw u + pack (A.map raw) < big ^ A.length * raw u + big ^ A.length :=
         (add_lt_add_iff_left _).2 (by simpa only [List.length_map] using pack_bound (l := A.map raw) small)
    _ = big ^ A.length * (raw u + 1) := by rw [mul_add, mul_one]
    _ ≤ big ^ A.length * raw v := mul_le_mul_right (succ_le_iff.2 h) _

theorem pad_normal {q A g x} (p : ℕ) (hn : Normal (.phi q A g))
    (h : x ∈ (List.replicate p VT.zero ++ A) ++ [g]) :
    Normal x ∧ sizeOf x < sizeOf (.phi q A g : VT) ∧ (x = .zero ∨ x ∈ A ++ [g]) := by
  rw [Normal] at hn
  rcases List.mem_append.1 h with hx | hx
  · rcases mem_pad hx with rfl | h
    · exact ⟨by rw [Normal]; trivial, size_zero_lt .., Or.inl rfl⟩
    · exact ⟨hn.1 x h, size_arg_lt h, Or.inr (List.mem_append_left _ h)⟩
  · obtain rfl := List.mem_singleton.1 hx
    exact ⟨hn.2, size_last_lt .., Or.inr (by simp)⟩

theorem smaller_arg {q m A B g d} (h : arg m B d < arg q A g)
    (hall : ∀ y ∈ B ++ [d], raw y < raw (.phi q A g)) :
    raw (.phi m B d) < raw (.phi q A g) := by
  have hc := raw_candidate q A g
  rw [raw_phi, raw_phi]
  apply (collapse_lt_iff h (below q small).le).2
  rw [← raw_phi]
  rcases lt_or_ge (arg q A g) big with hlo | hhi
  · have hb := h.trans hlo
    apply (affordable_small hb).2
    have hz : dig big 0 (pack ((B ++ [d]).map raw)) = raw d := by
      clear hb h hall
      induction B with
      | nil =>
        simp only [List.nil_append, List.map_cons, List.map_nil, pack, List.length_nil, pow_zero,
          one_mul, add_zero, dig_zero, mod_eq_of_lt ((raw_below _).trans top_lt_big)]
      | cons b B ih =>
        simp only [List.cons_append, List.map_cons, pack]
        rw [dig_mul_add (by simp)]
        exact ih
    have hd : dig big 0 (arg m B d) = raw d := by rw [arg, dig_W_mul_add, hz]
    rw [dig_zero, mod_eq_of_lt hb] at hd
    rw [hd]; exact hall _ (by simp)
  · apply affordable_poly _ _ (high_candidate_epsilon hhi hc) hc.1.le
    intro v hv; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact hall x hx

theorem positive {t : VT} (ht : Normal t) (h : t ≠ .zero) : 0 < raw t ∧ 0 < raw t := by
  have hp : 0 < raw t := by
    induction t using VT.ind with
    | hz => contradiction
    | hp q A g _ _ => exact (raw_candidate q A g).2.2.1.1
    | ha p r _ ihr =>
      rw [Normal] at ht
      have hr := ihr ht.2.2.1 ht.2.2.2.1
      rw [raw]; exact hr.trans_le le_add_self
  exact ⟨hp, hp⟩

theorem leading {t : VT} (ht : Normal t) (hne : t ≠ .zero) {z : Ordinal.{0}}
    (h : raw t.lead < ω ^ z) : raw t < ω ^ z := by
  induction t using VT.ind with
  | hz => contradiction
  | hp => simpa only [VT.lead] using h
  | ha p r _ ihr =>
    rw [Normal] at ht
    simp only [VT.lead] at h
    rw [raw]
    exact isPrincipal_add_omega0_opow _ h
      (ihr ht.2.2.1 ht.2.2.2.1 (ht.2.2.2.2.trans_lt h))

theorem raw_power {t : VT} (ht : t.isPhi = true) : ∃ z : Ordinal.{0}, raw t = ω ^ z := by
  cases t with
  | phi q A g => exact (raw_candidate q A g).2.1
  | _ => cases ht

theorem sum_below {p r t : VT} (hs : Normal (.add p r)) (ht : t.isPhi = true)
    (h : raw p < raw t) : raw (.add p r) < raw t := by
  obtain ⟨z, hz⟩ := raw_power ht
  rw [hz]
  exact leading hs (by simp) (by simpa only [VT.lead, ← hz] using h)

end
end TreeLean.FDW.Codes
