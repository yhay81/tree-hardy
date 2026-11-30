import TreeLean.Proof.PublishedHardyCodes

/-! Strict order preservation of the reverse hereditary polynomial translation. -/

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

abbrev val (t : VT) := (encode t).repr

private theorem val_zero : val .zero = 0 := by simp [val,encode,repr_zero]
private theorem val_add (p r : VT) : val (.add p r) = val p+val r := by simp [val,encode,repr_add]

private def children (A : List VT) (g : VT) := A++[g]
private theorem fold_value (A : List VT) (g : VT) :
    ((A.map encode).foldr VT.add (encode g)).repr = (A.map val).sum+val g := by
  induction A with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.foldr_cons,repr_add,ih,List.sum_cons,add_assoc,val]

private theorem val_phi (q : ℕ) (A : List VT) (g : VT) :
    val (.phi q A g) = Phi (levelBase (q+1)) (A.map val) ((A.map val).sum+val g+1) := by
  simp only [val,encode,repr_phi,VT.succ,repr_add,repr_one1,List.map_map,fold_value]
  rfl

private theorem val_eps (q : ℕ) (A : List VT) (g : VT) : ω^val (.phi q A g)=val (.phi q A g) := by
  rw [val_phi]
  obtain ⟨x,hx⟩ := Phi_mem_range (A.map val) (nf_levelBase (q+1)) ((A.map val).sum+val g+1)
  rw [← hx,levelBase_eps]

private theorem sum_mem_le {l : List Ordinal.{0}} {x} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_self_add
    · exact (ih h).trans le_add_self

theorem val_child {q A g x} (h : x ∈ A++[g]) : val x < val (.phi q A g) := by
  rw [val_phi]
  apply lt_of_lt_of_le _ (le_Phi (nf_levelBase _) _ _)
  apply lt_of_le_of_lt _ (lt_add_one _)
  rcases List.mem_append.1 h with ha | hg
  · exact (sum_mem_le (List.mem_map_of_mem (f := val) ha)).trans le_self_add
  · exact List.mem_singleton.1 hg ▸ le_add_self

private theorem sum_lt {l : List Ordinal.{0}} {b : Ordinal.{0}} (he : ω^b=b)
    (h : ∀ x ∈ l, x < b) : l.sum < b := by
  induction l with
  | nil => exact eps_pos he
  | cons a l ih => exact eps_principal he (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem rawkey_pad (p : ℕ) (A : List VT) (g : VT) :
    pack (((List.replicate p VT.zero++A)++[g]).map raw) = pack ((A++[g]).map raw) := by
  induction p with
  | zero => simp
  | succ p ih => simpa only [List.replicate_succ,List.cons_append,List.map_cons,pack,raw,mul_zero,zero_add] using ih

private theorem pack_head_lt {u v : VT} {A B : List VT} (h : raw u < raw v) (hl : A.length=B.length) :
    pack ((u::A).map raw) < pack ((v::B).map raw) := by
  simp only [List.map_cons,pack,List.length_map,← hl]
  apply lt_of_lt_of_le _ (le_self_add : big^A.length*raw v ≤ _)
  calc big^A.length*raw u+pack (A.map raw) < big^A.length*raw u+big^A.length :=
         (add_lt_add_iff_left _).2 (by simpa only [List.length_map] using pack_bound (l := A.map raw) small)
    _ = big^A.length*(raw u+1) := by rw [mul_add,mul_one]
    _ ≤ big^A.length*raw v := mul_le_mul_right (succ_le_iff.2 h) _

private theorem pad_normal {q A g x} (p : ℕ) (hn : Normal (.phi q A g))
    (h : x ∈ (List.replicate p VT.zero ++ A) ++ [g]) :
    Normal x ∧ sizeOf x < sizeOf (.phi q A g : VT) ∧ (x = .zero ∨ x ∈ A++[g]) := by
  rw [Normal] at hn
  rcases List.mem_append.1 h with hx | hx
  · rcases mem_pad hx with rfl | h
    · exact ⟨by rw [Normal]; trivial,size_zero_lt ..,Or.inl rfl⟩
    · exact ⟨hn.1 x h,size_arg_lt h,Or.inr (List.mem_append_left _ h)⟩
  · obtain rfl := List.mem_singleton.1 hx
    exact ⟨hn.2,size_last_lt ..,Or.inr (by simp)⟩

private theorem smaller_arg {q m A B g d} (h : arg m B d < arg q A g)
    (hall : ∀ y ∈ B++[d], raw y < raw (.phi q A g)) :
    raw (.phi m B d) < raw (.phi q A g) := by
  have hc := raw_candidate q A g
  rw [raw_phi,raw_phi]
  apply (collapse_lt_iff h (below q small).le).2
  rw [← raw_phi]
  rcases lt_or_ge (arg q A g) big with hlo | hhi
  · have hb := h.trans hlo
    apply (affordable_small hb).2
    have hz : dig big 0 (pack ((B++[d]).map raw)) = raw d := by
      clear hb h hall
      induction B with
      | nil =>
        simp only [List.nil_append,List.map_cons,List.map_nil,pack,List.length_nil,pow_zero,one_mul,add_zero,
          dig_zero,mod_eq_of_lt ((raw_below _).trans top_lt_big)]
      | cons b B ih =>
        simp only [List.cons_append,List.map_cons,pack]
        rw [dig_mul_add (by simp)]
        exact ih
    have hd : dig big 0 (arg m B d) = raw d := by rw [arg,dig_W_mul_add,hz]
    rw [dig_zero,mod_eq_of_lt hb] at hd
    rw [hd]; exact hall _ (by simp)
  · apply affordable_poly _ _ (high_candidate_epsilon hhi hc) hc.1.le
    intro v hv; obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hv; exact hall x hx

theorem positive {t : VT} (ht : Normal t) (h : t ≠ .zero) : 0 < raw t ∧ 0 < val t := by
  induction t using VT.ind with
  | hz => contradiction
  | hp q A g _ _ => exact ⟨(raw_candidate q A g).2.2.1.1,eps_pos (val_eps ..)⟩
  | ha p r _ ihr =>
    rw [Normal] at ht
    have hr := ihr ht.2.2.1 ht.2.2.2.1
    rw [raw,val_add]
    exact ⟨hr.1.trans_le le_add_self,hr.2.trans_le le_add_self⟩

theorem leading {t : VT} (ht : Normal t) (hne : t ≠ .zero) {z : Ordinal.{0}}
    (h : raw t.lead < ω^z) : raw t < ω^z := by
  induction t using VT.ind with
  | hz => contradiction
  | hp => simpa only [VT.lead] using h
  | ha p r _ ihr =>
    rw [Normal] at ht
    simp only [VT.lead] at h
    rw [raw]
    exact isPrincipal_add_omega0_opow _ h
      (ihr ht.2.2.1 ht.2.2.2.1 (ht.2.2.2.2.trans_lt h))

private theorem raw_power {t : VT} (ht : t.isPhi = true) : ∃ z : Ordinal.{0}, raw t = ω^z := by
  cases t with
  | phi q A g => exact (raw_candidate q A g).2.1
  | _ => cases ht

private theorem sum_below {p r t : VT} (hs : Normal (.add p r)) (ht : t.isPhi = true)
    (h : raw p < raw t) : raw (.add p r) < raw t := by
  obtain ⟨z,hz⟩ := raw_power ht
  rw [hz]
  exact leading hs (by simp) (by simpa only [VT.lead,← hz] using h)


/-- A Veblen interpretation of hereditary collapse names. A fixed suffix of
arguments can guard the bottom level so its principal values are epsilon numbers. -/
structure RankModel where
  value : VT → Ordinal.{0}
  index : ℕ → ℕ
  suffix : List Ordinal.{0}
  increasing : StrictMono index
  zero : value .zero = 0
  add : ∀ p r, value (.add p r) = value p + value r
  phi : ∀ q A g, value (.phi q A g) = Phi (levelBase (index q)) (A.map value ++ suffix)
    ((A.map value).sum + value g + 1)
  epsilon : ∀ q A g, ω^(value (.phi q A g)) = value (.phi q A g)
  suffix_lt : ∀ q A g z, z ∈ suffix → z < value (.phi q A g)

namespace RankModel
variable (M : RankModel)
private theorem child {q A g x} (hx : x ∈ A++[g]) : M.value x < M.value (.phi q A g) := by
  rw [M.phi]
  apply lt_of_lt_of_le _ (le_Phi (nf_levelBase _) _ _)
  apply lt_of_le_of_lt _ (lt_add_one _)
  rcases List.mem_append.1 hx with h|h
  · exact (sum_mem_le (List.mem_map_of_mem (f := M.value) h)).trans le_self_add
  · exact List.mem_singleton.1 h ▸ le_add_self

private theorem val_pad (p q : ℕ) (A : List VT) (g : VT) :
    M.value (.phi q (List.replicate p VT.zero++A) g) = M.value (.phi q A g) := by
  induction p with
  | zero => simp
  | succ p ih =>
    simpa only [List.replicate_succ,List.cons_append,M.phi,List.map_cons,M.zero,List.sum_cons,List.cons_append,
      zero_add,Phi_zero_cons] using ih

private def Agree (x y : VT) := (raw x < raw y → M.value x < M.value y) ∧ (raw x = raw y → M.value x = M.value y)

private theorem key_order (A B : List VT) (g d : VT) (hl : A.length=B.length)
    (ih : ∀ x ∈ A++[g], ∀ y ∈ B++[d], Agree M x y)
    (h : pack ((A++[g]).map raw) ≤ pack ((B++[d]).map raw)) :
    (∃ P v w V W, A.map M.value=P++v::V ∧ B.map M.value=P++w::W ∧ v<w ∧ V.length=W.length ∧
      pack ((A++[g]).map raw) < pack ((B++[d]).map raw)) ∨
    (A.map M.value=B.map M.value ∧
      (pack ((A++[g]).map raw) < pack ((B++[d]).map raw) → M.value g < M.value d) ∧
      (pack ((A++[g]).map raw) = pack ((B++[d]).map raw) → M.value g = M.value d)) := by
  induction A generalizing B with
  | nil =>
    obtain rfl : B=[] := List.length_eq_zero_iff.1 hl.symm
    have hh := ih g (by simp) d (by simp)
    right
    simpa only [List.nil_append,List.map_cons,List.map_nil,pack,List.length_nil,pow_zero,one_mul,
      add_zero,true_and,Agree] using hh
  | cons a A inner =>
    cases B with
    | nil => simp at hl
    | cons b B =>
      have hlen : A.length=B.length := Nat.succ.inj hl
      have htail : (A++[g]).length=(B++[d]).length := by simp [hlen]
      have hab := ih a (by simp) b (by simp)
      rcases lt_trichotomy (raw a) (raw b) with h' | h' | h'
      · left; exact ⟨[],_,_,_,_,rfl,rfl,hab.1 h',by simp [hlen],pack_head_lt h' htail⟩
      · have hval := hab.2 h'
        simp only [List.cons_append,List.map_cons,pack,List.length_map,htail,h',add_le_add_iff_left,
          add_lt_add_iff_left,add_right_inj] at h ⊢
        rcases inner B hlen (fun x hx y hy => ih x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) h
          with ⟨P,v,w,V,W,h1,h2,h3,h4,h5⟩ | ⟨he,hlt,heq⟩
        · left; exact ⟨M.value a :: P,v,w,V,W,by simp [h1],by simp [h2,hval],h3,h4,h5⟩
        · right; exact ⟨by rw [hval,he],hlt,heq⟩
      · exact (h.not_gt (pack_head_lt h' htail.symm)).elim

private def IHfor (s t : VT) := ∀ x y : VT, sizeOf x+sizeOf y < sizeOf s+sizeOf t →
  Normal x → Normal y → Agree M x y

private theorem same_level {q A B g d}
    (hs : Normal (.phi q A g)) (ht : Normal (.phi q B d))
    (ih : IHfor M (.phi q A g) (.phi q B d))
    (ha : arg q A g ≤ arg q B d)
    (hcoeff : ∀ x ∈ A++[g], M.value x < M.value (.phi q B d)) :
    (arg q A g < arg q B d → M.value (.phi q A g) < M.value (.phi q B d)) ∧
    (arg q A g = arg q B d → M.value (.phi q A g) = M.value (.phi q B d)) := by
  let k := max A.length B.length
  let i := k-A.length
  let j := k-B.length
  let X := List.replicate i VT.zero ++ A
  let Y := List.replicate j VT.zero ++ B
  have hl : X.length=Y.length := by simp [X,Y,i,j,k]
  have hx := rawkey_pad i A g
  have hy := rawkey_pad j B d
  have hr := key_order M X Y g d hl (fun x hx y hy => by
    obtain ⟨hxn,hxs,_⟩ := pad_normal i hs hx
    obtain ⟨hyn,hys,_⟩ := pad_normal j ht hy
    exact ih x y (by omega) hxn hyn) (by
      rw [show pack ((X++[g]).map raw)=_ from hx,show pack ((Y++[d]).map raw)=_ from hy]
      exact (add_le_add_iff_left _).1 ha)
  have hxp := val_pad M i q A g
  have hyp := val_pad M j q B d
  let R := M.value (.phi q B d)
  have he := M.epsilon q B d
  have hlow (v) (hv : v ∈ X.map M.value) : v < R := by
    obtain ⟨x,h,rfl⟩ := List.mem_map.1 hv
    rcases mem_pad h with rfl | h
    · rw [M.zero]; exact eps_pos he
    · exact hcoeff _ (List.mem_append_left _ h)
  have hlast := add_one_lt_of_limit (eps_limit he)
    (eps_principal he (sum_lt he hlow) (hcoeff g (by simp)))
  rcases hr with ⟨P,v,w,V,W,hX,hY,hvw,hVW,hstrict⟩ | ⟨hXY,hlt,heq⟩
  · constructor
    · intro _
      have eqR : R = Phi (levelBase (M.index q)) (P ++ w :: (W ++ M.suffix)) ((P ++ w :: W).sum+M.value d+1) := by
        calc R = M.value (.phi q Y d) := hyp.symm
             _ = _ := by rw [M.phi,hY]; simp only [List.append_assoc,List.cons_append]
      rw [← hxp,← hyp,M.phi,M.phi]
      change Phi _ (X.map M.value ++ M.suffix) _ < Phi _ (Y.map M.value ++ M.suffix) _
      rw [hX,hY]
      simp only [List.append_assoc,List.cons_append]
      apply Phi_lt_Phi_of_lt_prefix _ (nf_levelBase _) hvw (by simp [hVW])
      · intro z hz
        rcases List.mem_append.1 hz with hz|hz
        · have hm := hlow z (by rw [hX]; simp [hz])
          exact hm.trans_eq eqR
        · have hm := M.suffix_lt q B d z hz
          exact hm.trans_eq eqR
      · simpa only [hX] using hlast.trans_eq eqR
    · intro e
      have h := add_left_cancel (show weight*q+pack ((A++[g]).map raw) = weight*q+pack ((B++[d]).map raw) from e)
      exact (hstrict.ne (hx.trans (h.trans hy.symm))).elim
  · constructor
    · intro h
      have hd := hlt (hx.trans_lt (((add_lt_add_iff_left _).1 h).trans_eq hy.symm))
      rw [← hxp,← hyp,M.phi,M.phi]
      change Phi _ (X.map M.value ++ M.suffix) ((X.map M.value).sum+M.value g+1) < Phi _ (Y.map M.value ++ M.suffix) ((Y.map M.value).sum+M.value d+1)
      rw [hXY]
      exact Phi_lt_Phi_last (nf_levelBase _) _ (succ_lt_succ ((add_lt_add_iff_left _).2 hd))
    · intro h
      have hd := heq (hx.trans ((add_left_cancel h).trans hy.symm))
      rw [← hxp,← hyp,M.phi,M.phi]
      change Phi _ (X.map M.value ++ M.suffix) _ = Phi _ (Y.map M.value ++ M.suffix) _
      rw [hXY,hd]

private theorem principal {q m A B g d} (hs : Normal (.phi q A g)) (ht : Normal (.phi m B d))
    (ih : IHfor M (.phi q A g) (.phi m B d)) : Agree M (.phi q A g) (.phi m B d) := by
  have subL (x) (h : x ∈ A++[g]) := pad_normal 0 hs (by simpa using h : x ∈ (List.replicate 0 VT.zero++A)++[g])
  have subR (x) (h : x ∈ B++[d]) := pad_normal 0 ht (by simpa using h : x ∈ (List.replicate 0 VT.zero++B)++[d])
  have coeff (h : raw (.phi q A g) ≤ raw (.phi m B d)) (x) (hx : x ∈ A++[g]) :
      M.value x < M.value (.phi m B d) := by
    obtain ⟨hn,hz,_⟩ := subL x hx
    exact (ih x _ (by omega) hn ht).1 ((coefficient_lt hx).trans_le h)
  have increasing {i j : ℕ} (hl : i < j) (X Y : List VT) (s t : VT) : arg i X s < arg j Y t :=
    (W_mul_add_lt ((pack_bound small).trans (pow_lt_W goodOmega_omegaOne _)) hl).trans_le le_self_add
  constructor
  · intro h
    by_cases hr : ∀ x ∈ B++[d], raw x < raw (.phi q A g)
    · rcases lt_trichotomy (arg q A g) (arg m B d) with harg | harg | harg
      · rcases lt_trichotomy q m with hl | rfl | hl
        · have aux := coeff h.le
          have hb (v) (hv : v ∈ A.map M.value) : v < M.value (.phi m B d) := by
            obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hv; exact aux x (List.mem_append_left _ hx)
          have he := M.epsilon m B d
          rw [M.phi]
          apply Phi_lt_of_fp _ (nf_levelBase _) _ (fun z hz => (List.mem_append.1 hz).elim (hb z) (M.suffix_lt m B d z)) (add_one_lt_of_limit (eps_limit he)
            (eps_principal he (sum_lt he hb) (aux g (by simp))))
          rw [M.phi]; exact lift_fix_Phi (M.increasing hl) _ _ _
        · exact (same_level M hs ht ih harg.le (coeff h.le)).1 harg
        · exact ((increasing hl B A d g).not_gt harg).elim
      · rw [raw_phi,raw_phi,harg] at h; exact (lt_irrefl _ h).elim
      · exact (h.not_gt (smaller_arg harg hr)).elim
    · push Not at hr
      obtain ⟨x,hx,hxv⟩ := hr
      obtain ⟨hn,hz,_⟩ := subR x hx
      have hcomp := ih _ x (by omega) hs hn
      rcases hxv.lt_or_eq with h' | h'
      · exact (hcomp.1 h').trans (child M hx)
      · exact (hcomp.2 h').trans_lt (child M hx)
  · intro h
    have he : arg q A g = arg m B d := collapse_injective_on (x₁ := arg q A g) (x₂ := arg m B d)
      (below q small).le (below m small).le ((raw_phi ..).symm.trans (h.trans (raw_phi ..)))
    rcases lt_trichotomy q m with hl | rfl | hl
    · exact ((increasing hl A B g d).ne he).elim
    · exact (same_level M hs ht ih he.le (coeff h.le)).2 he
    · exact ((increasing hl B A d g).ne he.symm).elim

theorem positive {t : VT} (ht : Normal t) (h : t ≠ .zero) : 0 < raw t ∧ 0 < M.value t := by
  induction t using VT.ind with
  | hz => contradiction
  | hp q A g _ _ => exact ⟨(raw_candidate q A g).2.2.1.1,eps_pos (M.epsilon ..)⟩
  | ha p r _ ihr =>
    rw [Normal] at ht
    have hr := ihr ht.2.2.1 ht.2.2.2.1
    rw [raw,M.add]
    exact ⟨hr.1.trans_le le_add_self,hr.2.trans_le le_add_self⟩

private theorem impossible {s t : VT} (h : raw t < raw s) : Agree M s t :=
  ⟨fun e => (h.not_gt e).elim,fun e => (h.ne e.symm).elim⟩

private theorem order_normal {s t : VT} (hs : Normal s) (ht : Normal t) : Agree M s t := by
  have ih : IHfor M s t := fun x y hsize hx hy => order_normal hx hy
  cases t with
  | zero =>
    by_cases h : s = .zero
    · subst s; exact ⟨fun h => (lt_irrefl _ h).elim,fun _ => rfl⟩
    · apply impossible M
      rw [raw]; exact (positive M hs h).1
  | phi m B d =>
    cases s with
    | zero =>
      have hp := positive M ht (by simp)
      exact ⟨fun _ => M.zero ▸ hp.2,fun h => (hp.1.ne' (by simpa only [raw] using h.symm)).elim⟩
    | phi => exact principal M hs ht ih
    | add p r =>
      have hs' := hs
      rw [Normal] at hs'
      have hup : raw p < raw (.add p r) := by rw [raw]; exact lt_add_of_pos_right _ (positive M hs'.2.2.1 hs'.2.2.2.1).1
      rcases lt_or_ge (raw p) (raw (.phi m B d)) with h | h
      · have hsum := sum_below hs (t := .phi m B d) rfl h
        have hr : raw r < raw (.phi m B d) := (show raw r ≤ raw (.add p r) by rw [raw]; exact le_add_self).trans_lt hsum
        have hp := (ih p _ (by simp only [VT.add.sizeOf_spec]; omega) hs'.2.1 ht).1 h
        have hh := (ih r _ (by simp only [VT.add.sizeOf_spec]; omega) hs'.2.2.1 ht).1 hr
        exact ⟨fun _ => (M.add p r) ▸ eps_principal (M.epsilon ..) hp hh,fun e => (hsum.ne e).elim⟩
      · exact impossible M (h.trans_lt hup)
  | add p r =>
    have ht' := ht
    rw [Normal] at ht'
    have hr := positive M ht'.2.2.1 ht'.2.2.2.1
    have hraw : raw p < raw (.add p r) := by rw [raw]; exact lt_add_of_pos_right _ hr.1
    have hval : M.value p < M.value (.add p r) := by rw [M.add]; exact lt_add_of_pos_right _ hr.2
    have ihp := ih s p (by simp only [VT.add.sizeOf_spec]; omega) hs ht'.2.1
    rcases lt_trichotomy (raw s) (raw p) with h | h | h
    · exact ⟨fun _ => (ihp.1 h).trans hval,fun e => ((h.trans hraw).ne e).elim⟩
    · exact ⟨fun _ => (ihp.2 h).trans_lt hval,fun e => (hraw.ne (h.symm.trans e)).elim⟩
    · cases s with
      | zero => rw [raw] at h; exact (not_lt_of_ge zero_le h).elim
      | phi => exact impossible M (sum_below ht rfl h)
      | add q u =>
        have hs' := hs
        rw [Normal] at hs'
        rcases lt_trichotomy (raw q) (raw p) with hqp | hqp | hpq
        · exact (h.not_gt (sum_below hs ht'.1 hqp)).elim
        · have hq := (ih q p (by simp only [VT.add.sizeOf_spec]; omega) hs'.2.1 ht'.2.1).2 hqp
          have htail := ih u r (by simp only [VT.add.sizeOf_spec]; omega) hs'.2.2.1 ht'.2.2.1
          constructor
          · intro e
            rw [raw,raw,hqp,add_lt_add_iff_left] at e
            rw [M.add,M.add,hq,add_lt_add_iff_left]
            exact htail.1 e
          · intro e
            rw [raw,raw,hqp,add_right_inj] at e
            rw [M.add,M.add,hq,htail.2 e]
        · apply impossible M
          apply (sum_below ht hs'.1 hpq).trans_le
          rw [raw]; exact le_self_add
termination_by sizeOf s + sizeOf t

/-- Strict order of *any* two canonical public values is reflected by the
Veblen translation, even when the order of their raw collapse arguments is reversed. -/
theorem encode_strict {s t : VT} (hs : Normal s) (ht : Normal t) (h : raw s < raw t) :
    M.value s < M.value t := (order_normal M hs ht).1 h


end RankModel

private def originalModel : RankModel where
  value := val
  index q := q+1
  suffix := []
  increasing := fun _ _ h => Nat.succ_lt_succ h
  zero := val_zero
  add := val_add
  phi q A g := by simpa only [List.append_nil] using val_phi q A g
  epsilon := val_eps
  suffix_lt := by simp

theorem encode_strict {s t : VT} (hs : Normal s) (ht : Normal t) (h : raw s < raw t) :
    val s < val t := originalModel.encode_strict hs ht h

theorem no_embed_of_descent {n : ℕ} {s t : VT} (hs : Normal s) (ht : Normal t)
    (hcap : raw s ≤ collapse (weight*n)) (h : raw t < raw s) : ¬ T.Emb (tree n s) (tree n t) :=
  fun e => (encode_strict ht hs h).not_ge (tree_reflect hcap (h.le.trans hcap) e)

end
end TreeLean.FDW.Codes
