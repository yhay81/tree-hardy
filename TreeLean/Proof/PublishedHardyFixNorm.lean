import TreeLean.Proof.PublishedHardyTailNorm
import TreeLean.Proof.PublishedHardyPositions

/-! The FIX test when the terminal limit coefficient equals a larger
collapse. Positions above it keep their digits; lower positions vanish. -/

namespace TreeLean.FDW.Codes
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy
noncomputable section

theorem position_fix {k : ℕ} {V a : Ordinal.{0}} {c : VT} (mult : big^(k+1) ∣ V)
    (hc : Normal c) (hP : V+big^k*raw c < endpoint)
    (high : V+big^k*raw c < a) (w : collapse a = raw c) (nz : raw c ≠ 0)
    (aff : affordable (V+big^k) (raw c)) :
    fixTest (V+big^k*raw c) (V+big^k) c := by
  let P := V+big^k*raw c
  have cb := (raw_below c).trans top_lt_big
  have d := digit_at mult cb
  have hl : raw c < collapse P := d ▸ ((collapse_isLeast hP.le).1.2.2.1.2.2.2 k).1
  have ep := later_epsilon high (w.trans_lt hl) (w.trans_ne nz)
  rw [w] at ep
  have ho : ω < raw c := by
    exact (by simpa only [opow_one] using (isNormal_opow one_lt_omega0).strictMono (eps_one_lt ep) : ω < ω^raw c).trans_eq ep
  rw [fixTest_iff _ hc]
  refine ⟨aff,fun h => (lt_irrefl _ (d ▸ (h.2.2.2 k).1)),?_,a,?_,high,w⟩
  · have hb := lt_add_one (raw c)
    have hω := ho.trans hb
    refine ⟨(eps_pos ep).trans hb,
      ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hP).trans hω,fun _ => hω,fun j => ⟨?_,fun _ => (natCast_lt_omega0 _).trans hω⟩⟩
    rcases lt_trichotomy j k with hj|rfl|hj
    · obtain ⟨v,hv⟩ := mult
      have hval : P=big^k*(big*v+raw c) := by simp only [P,hv,pow_succ,mul_assoc,mul_add]
      change dig big j P < _
      rw [hval,← add_zero (big^k*_),dig_mul_add hj,dig_zero_arg]; exact (eps_pos ep).trans hb
    · rw [d]; exact hb
    · have hv := dd_prefix_of_tail mult (show big^k < big^(k+1) from pow_lt_pow' goodOmega_omegaOne (Nat.lt_succ_self _))
        (by exact (add_le_add_right (by simpa using le_mul_left (big^k) (eps_pos ep)) V).trans hP.le) ep cb.le aff
      have hd := dig_lt_of_DD goodOmega_omegaOne ep cb.le hv j
      have hlo : big^k*raw c < big^j := (by
        have hh := mul_lt_mul_of_pos_left cb (pow_pos' goodOmega_omegaOne k)
        rw [← pow_succ] at hh
        exact hh.trans_le (pow_le_pow' goodOmega_omegaOne hj))
      have hhi := hlo.trans_le (pow_le_pow' goodOmega_omegaOne (Nat.le_succ j))
      rw [dig,(add_div_mod_of_lt (pow_principal goodOmega_omegaOne _) (pow_ne_zero' goodOmega_omegaOne _) hhi).2,
        (add_div_mod_of_lt (pow_principal goodOmega_omegaOne _) (pow_ne_zero' goodOmega_omegaOne _) hlo).1]
      exact hd.trans hb
  · exact (collapse_arg_below (w.trans_lt (raw_below _)) (w.trans_ne nz)).le

theorem highPart_const (q : ℕ) (A : List VT) (v : Ordinal.{0}) :
    polyValue q (A.map raw) v = highPart q 1 (A.map raw)+v := by
  simp only [polyValue,pack_append (A.map raw),List.length_singleton,pack,List.length_nil,pow_zero,one_mul,add_zero,
    highPart,add_assoc]

theorem strict_of_sum {rel : Bool} {F : Ordinal.{0} → Ordinal.{0}} [WrittenExtension F] {p r : VT} (hn : Normal (.add p r)) (hl : IsSuccLimit (raw r))
    (reg : StrictAt (raw r) F rel) : StrictAt (raw (.add p r)) F rel := by
  intro t h n hcost
  have hs := hn
  rw [Normal] at hs
  obtain ⟨e,he⟩ : ∃ e : Ordinal.{0}, raw p=ω^e := by
    cases p with
    | phi q A g => exact (raw_candidate ..).2.1
    | _ => cases hs.1
  have ub : raw (.add p r) < ω^e*ω := by
    rw [← opow_add_one]; exact leading hn (by simp) (by
      simp only [VT.lead,he]; exact (isNormal_opow one_lt_omega0).strictMono (lt_add_one _))
  rw [raw,buchholz_sum p r hn hl]
  by_cases hp : raw p ≤ termValue F t
  · obtain ⟨v,hv,hs⟩ := written_drop_head e t (h.trans ((raw_below _).trans top_lt_big)) (h.trans ub)
    rw [← he] at hv
    have eq : raw p+termValue F v=termValue F t := hv ▸ Ordinal.add_sub_cancel_of_le hp
    rw [← eq]
    apply (add_lt_add_iff_left _).2 (reg v _ n (hs.trans hcost))
    exact (add_lt_add_iff_left (raw p)).1 (eq.trans_lt (by simpa only [raw] using h))
  · exact (lt_of_not_ge hp).trans_le le_self_add

theorem written_copies_strict {rel : Bool} {F : Ordinal.{0} → Ordinal.{0}} [WrittenExtension F] (e : Ordinal.{0}) (t : Term rel) (hb : termValue F t < big)
    (h : termValue F t < ω^e*ω) : termValue F t < ω^e*(cost t : Ordinal.{0}) := by
  have sum {a b : Term rel} {k : ℕ} (hv : termValue F a+termValue F b < big)
      (ht : termValue F a+termValue F b < ω^e*ω) (hk : cost a+cost b < k) :
      termValue F a+termValue F b < ω^e*k := by
    have bound := add_le_add (written_copies e a (le_self_add.trans_lt hv) (le_self_add.trans_lt ht))
      (written_copies e b (le_add_self.trans_lt hv) (le_add_self.trans_lt ht))
    rw [← mul_add,← Nat.cast_add] at bound
    exact bound.trans_lt (mul_lt_mul_of_pos_left (by exact_mod_cast hk) (opow_pos _ omega0_pos))
  cases t with
  | row en q d flag c =>
    rw [row_zero_of_countable _ en q d flag c hb]
    exact mul_pos (opow_pos _ omega0_pos) (by exact_mod_cast cost_pos (.row en q d flag c))
  | zero => simpa only [termValue,cost,Nat.cast_one,mul_one] using opow_pos e omega0_pos
  | add a b => exact sum hb h (by simp only [cost]; omega)
  | marker en q flag =>
    have hpos : ω^e < ω^e*(cost (.marker en q flag) : Ordinal.{0}) := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left (show (1 : Ordinal.{0}) < (cost (.marker en q flag) : ℕ) by
        exact_mod_cast (show 1 < cost (.marker en q flag) by change 1 < 2; decide)) (opow_pos e omega0_pos)
    rcases WrittenExtension.range_shape (F := F) (markerArg F q flag) with hc|hz
    · obtain ⟨b,he⟩ := hc
      change F _ < _ at h ⊢
      rw [he] at h ⊢; rw [← opow_add_one] at h
      exact ((isNormal_opow one_lt_omega0).monotone (lt_succ_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 h))).trans_lt hpos
    · exact hz.trans_lt ((opow_pos _ omega0_pos).trans hpos)
  | theta p =>
    have hpos : ω^e < ω^e*(cost (.theta p) : Ordinal.{0}) := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left (show (1 : Ordinal.{0}) < (cost (.theta p) : ℕ) by
        exact_mod_cast (show 1 < cost (.theta p) by have := cost_pos p; simp only [cost]; omega)) (opow_pos e omega0_pos)
    rcases WrittenExtension.range_shape (F := F) (termValue F p) with hc|hz
    · obtain ⟨b,he⟩ := hc
      change F _ < _ at h ⊢
      rw [he] at h ⊢; rw [← opow_add_one] at h
      exact ((isNormal_opow one_lt_omega0).monotone (lt_succ_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 h))).trans_lt hpos
    · exact hz.trans_lt ((opow_pos _ omega0_pos).trans hpos)
  | digit e c r =>
    rw [termValue] at h hb ⊢
    rcases digit_below_big hb with he|hc
    · rw [he,opow_zero,one_mul] at h hb ⊢; exact sum hb h (by simp only [cost]; omega)
    · rw [hc,mul_zero,zero_add] at h hb ⊢
      apply (written_copies _ r hb h).trans_lt (mul_lt_mul_of_pos_left _ (opow_pos _ omega0_pos))
      exact_mod_cast (show cost r < cost (.digit e c r) by simp only [cost]; omega)

end
end TreeLean.FDW.Codes
