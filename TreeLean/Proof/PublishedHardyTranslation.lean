import TreeLean.Ordinal.PublishedCollapse
import TreeLean.Ordinal.HardyRegular
import TreeLean.Proof.HardyStepComparison
import TreeLean.Proof.PublishedHardyBounds

/-! # Semantics of the translation into the FDW term language

The interpretation uses the Section 3 minimum, not the internal Veblen value.
A principal term is shifted up one level and becomes an epsilon number. -/

namespace TreeLean.FDW
open Ordinal Order Theta PublishedHardy OrdinaryDiagonal
noncomputable section

def denote : Term → Ordinal.{0}
  | .zero => 0
  | .add a b => denote a + denote b
  | .theta a => collapse (denote a)
  | .digit e c t => big ^ denote e * denote c + denote t

@[simp] theorem denote_numeral (n : ℕ) : denote (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral, denote, ih, collapse_zero, Nat.cast_succ]

def pack : List Ordinal.{0} → Ordinal.{0}
  | [] => 0
  | a :: l => big ^ l.length * a + pack l

theorem denote_poly (l : List Term) : denote (poly l) = pack (l.map denote) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> try contradiction
    all_goals simp only [poly, List.map_cons, pack, List.length_map, denote, denote_numeral,
      opow_natCast, mul_zero, zero_add, ih]

def imageOf (t : VT) := denote (translate t)

def argument (q : ℕ) (l : List Ordinal.{0}) := weight * (q+1 : ℕ) + pack l

theorem image_zero : imageOf VT.zero = 0 := by simp [imageOf, translate, denote]
theorem image_add (p r : VT) : imageOf (.add p r) = imageOf p + imageOf r := by
  simp [imageOf, translate, denote]
theorem image_phi (q : ℕ) (A : List VT) (g : VT) :
    imageOf (.phi q A g) = collapse (argument q ((A ++ [g]).map imageOf)) := by
  have h1 : collapse 1 = ω := by simpa only [Nat.cast_one, opow_one] using collapse_nat 1
  simp only [imageOf, translate, denote, collapse_zero, h1, denote_numeral, denote_poly, argument,
    List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def, weight]
  rfl

theorem pack_bound {l : List Ordinal.{0}} (h : ∀ v ∈ l, v < big) : pack l < big^l.length := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    exact lt_pow_succ_of (h a (by simp)) (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

theorem pack_dd {b : Ordinal.{0}} {l : List Ordinal.{0}} (h : ∀ v ∈ l, v < b) :
    DD big b (pack l) := by
  induction l with
  | nil => exact .zero
  | cons a l ih =>
    exact .add (DD.pow_mul goodOmega_omegaOne _ (h a (by simp)))
      (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

theorem mem_digit {l : List Ordinal.{0}} (h : ∀ v ∈ l, v < big) {v} (hv : v ∈ l) :
    ∃ j, j < l.length ∧ dig big j (pack l) = v := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    have ha := h a (by simp)
    have hh : ∀ v ∈ l, v < big := fun v hv => h v (List.mem_cons_of_mem _ hv)
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨l.length, Nat.lt_succ_self _, dig_top goodOmega_omegaOne ha (pack_bound hh)⟩
    · obtain ⟨j,hj,he⟩ := ih hh hv
      exact ⟨j, Nat.lt_succ_of_lt hj, (dig_mul_add hj _ _).trans he⟩

private theorem argument_lt_endpoint (q : ℕ) {l : List Ordinal.{0}} (h : ∀ v ∈ l, v < big) :
    argument q l < endpoint :=
  W_mul_add_lt_omega ((pack_bound h).trans (pow_lt_W goodOmega_omegaOne _))

theorem argument_ge_big (q : ℕ) (l : List Ordinal.{0}) : big ≤ argument q l := by
  exact ((by simpa only [pow_one] using (pow_lt_W goodOmega_omegaOne 1).le : big ≤ weight).trans
    (le_mul_left _ (by positivity : 0 < ((q+1 : ℕ) : Ordinal.{0})))).trans le_self_add

theorem top_epsilon : ω ^ limitOrdinal = limitOrdinal := by
  rw [← collapse_endpoint]
  exact high_candidate_epsilon (by
    have h := argument_ge_big 0 []
    exact (show big ≤ weight by simpa [argument, pack] using h).trans (le_mul_left _ omega0_pos))
    (collapse_isLeast le_rfl).1

theorem top_lt_big : limitOrdinal < big := collapse_endpoint ▸ (collapse_isLeast le_rfl).1.1

private theorem argument_affordable {b : Ordinal.{0}} (he : ω^b = b) (hb : b ≤ big) (q : ℕ)
    {l : List Ordinal.{0}} (h : ∀ v ∈ l, v < b) : affordable (argument q l) b :=
  (affordable_epsilon (argument_lt_endpoint q (fun v hv => (h v hv).trans_le hb)).le he).2
    (dig_lt_of_DD goodOmega_omegaOne he hb (.add (DD.W_mul goodOmega_omegaOne _) (pack_dd h)))

theorem image_below (t : VT) : imageOf t < limitOrdinal := by
  induction t using VT.ind with
  | hz => rw [image_zero]; exact eps_pos top_epsilon
  | ha p r hp hr => rw [image_add]; exact eps_principal top_epsilon hp hr
  | hp q A g ih hg =>
    rw [image_phi, ← collapse_endpoint]
    have ha : ∀ v ∈ (A ++ [g]).map imageOf, v < limitOrdinal := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hv
      rcases List.mem_append.1 hx with h | h
      · exact ih x h
      · simpa only [List.mem_singleton.1 h] using hg
    apply (collapse_lt_iff (argument_lt_endpoint q (fun v hv => (ha v hv).trans top_lt_big)) le_rfl).2
    rw [collapse_endpoint]
    exact argument_affordable top_epsilon top_lt_big.le q ha

private theorem phi_mem (q : ℕ) (A : List VT) (g : VT) :
    imageOf (.phi q A g) ∈ candidates collapse (argument q ((A++[g]).map imageOf)) := by
  rw [image_phi]
  exact (collapse_isLeast (argument_lt_endpoint _ (fun v hv => by
    obtain ⟨x,_,rfl⟩ := List.mem_map.1 hv
    exact (image_below x).trans top_lt_big)).le).1

theorem image_phi_epsilon (q : ℕ) (A : List VT) (g : VT) :
    ω ^ imageOf (.phi q A g) = imageOf (.phi q A g) :=
  high_candidate_epsilon (argument_ge_big _ _) (phi_mem q A g)

theorem image_child {q A g x} (hx : x ∈ A ++ [g]) :
    imageOf x < imageOf (.phi q A g) := by
  have h := (phi_mem q A g).2.2.1
  have hh : ∀ v ∈ (A ++ [g]).map imageOf, v < big := by
    intro v hv; obtain ⟨y,_,rfl⟩ := List.mem_map.1 hv; exact (image_below y).trans top_lt_big
  obtain ⟨j,_,hj⟩ := mem_digit hh (List.mem_map_of_mem (f := imageOf) hx)
  have hcost := (h.2.2.2 j).1
  simpa only [argument, dig_W_mul_add, hj] using hcost

theorem pack_prefix (P V W : List Ordinal.{0}) (v w : Ordinal.{0})
    (hw : v < w) (hl : V.length = W.length) (hb : ∀ a ∈ V, a < big) :
    pack (P ++ v :: V) < pack (P ++ w :: W) := by
  induction P with
  | nil =>
    simp only [List.nil_append, pack, ← hl]
    have hp : 0 < big^V.length := pow_pos (Omega_pos goodOmega_omegaOne) _
    apply lt_of_lt_of_le _ (le_self_add : big ^ V.length * w ≤ _)
    calc big^V.length*v + pack V < big^V.length*v + big^V.length :=
          (add_lt_add_iff_left _).2 (pack_bound hb)
      _ = big^V.length*(v+1) := by rw [mul_add,mul_one]
      _ ≤ big^V.length*w := mul_le_mul_right ((succ_le_iff).2 hw) _
  | cons a P ih =>
    simpa only [List.cons_append, pack, List.length_append, List.length_cons, hl,
      add_lt_add_iff_left] using ih

/-- Structural conditions for translating internal normal forms into an ordered
collapse notation. The key compares the level first and its polynomial second. -/
structure DescentModel (E : VT → Ordinal.{0}) : Prop where
  zero : E .zero = 0
  add : ∀ p r, E (.add p r) = E p + E r
  below : ∀ t, E t < limitOrdinal
  epsilon : ∀ q A g, ω^(E (.phi q A g)) = E (.phi q A g)
  child : ∀ {q A g x}, x ∈ A++[g] → E x < E (.phi q A g)
  compare : ∀ q m A B g d,
    (q < m ∨ (q = m ∧ pack ((A++[g]).map E) < pack ((B++[d]).map E))) →
    (∀ x ∈ A++[g], E x < E (.phi m B d)) → E (.phi q A g) < E (.phi m B d)

namespace DescentModel
variable {E : VT → Ordinal.{0}} (M : DescentModel E)
private def key (E : VT → Ordinal.{0}) (A : List VT) (g : VT) := pack ((A++[g]).map E)

include M in
private theorem key_pad (k : ℕ) (A : List VT) (g : VT) :
    key E (List.replicate k VT.zero ++ A) g = key E A g := by
  induction k with
  | zero => simp
  | succ k ih => simpa only [List.replicate_succ, List.cons_append, key, List.map_cons, pack,
      M.zero, mul_zero, zero_add] using ih

include M in
private theorem key_prefix (P V W : List VT) (v w g d : VT)
    (h : E v < E w) (hl : V.length = W.length) :
    key E (P++v::V) g < key E (P++w::W) d := by
  simp only [key, List.append_assoc, List.cons_append, List.map_append, List.map_cons]
  apply pack_prefix _ _ _ _ _ h (by simp [hl])
  intro a ha
  simp only [List.mem_append, List.mem_map, List.map_nil, List.mem_singleton] at ha
  rcases ha with ⟨x,_,rfl⟩ | rfl <;> exact (M.below _).trans top_lt_big

private theorem child_facts {q A g x} (ht : NF (.phi q A g)) (hx : x ∈ A ++ [g]) :
    NF x ∧ x.repr < (VT.phi q A g).repr ∧ sizeOf x < sizeOf (VT.phi q A g) := by
  obtain ⟨ha,hg,hg',_⟩ := (NF_phi_iff ..).1 ht
  rcases List.mem_append.1 hx with h | h
  · exact ⟨(ha x h).1,(ha x h).2,size_arg_lt h⟩
  · obtain rfl := List.mem_singleton.1 h
    exact ⟨hg,hg',size_last_lt ..⟩

private def Smaller (E : VT → Ordinal.{0}) (s t : VT) := ∀ x y : VT, sizeOf x + sizeOf y < sizeOf s + sizeOf t →
  NF x → NF y → x.repr < y.repr → E x < E y

include M in
private theorem same_key {q A B g d} (hs : NF (.phi q A g)) (ht : NF (.phi q B d))
    (IH : Smaller E (.phi q A g) (.phi q B d))
    (hlt : (VT.phi q A g).repr < (VT.phi q B d).repr)
    (hb : ∀ x ∈ B ++ [d], x.repr < (VT.phi q A g).repr) : key E A g < key E B d := by
  let K := max A.length B.length
  let a := K - A.length
  let b := K - B.length
  have hl : (List.replicate a VT.zero ++ A).length = (List.replicate b VT.zero ++ B).length := by
    simp [a,b,K]
  rcases first_diff _ _ hl with he | ⟨P,v,w,V,W,hA,hB,hne,hVW⟩
  · obtain rfl := strip_zeros _ _ A B ((NF_phi_iff ..).1 hs).2.2.2 ((NF_phi_iff ..).1 ht).2.2.2 he
    rw [repr_phi, repr_phi] at hlt
    have hd := (nf_Phi (A.map VT.repr) (nf_levelBase q)).1.strictMono.lt_iff_lt.1 hlt
    have h := IH g d (by have := size_last_lt q A g; have := size_last_lt q A d; omega)
      ((NF_phi_iff ..).1 hs).2.1 ((NF_phi_iff ..).1 ht).2.1 hd
    simpa only [key, List.map_append, List.map_singleton] using
      pack_prefix (A.map E) [] [] _ _ h rfl (by simp)
  · have hv := pad_facts hs (show v ∈ List.replicate a VT.zero ++ A by rw [hA]; simp)
    have hw := pad_facts ht (show w ∈ List.replicate b VT.zero ++ B by rw [hB]; simp)
    rcases lt_trichotomy v.repr w.repr with h | h | h
    · rw [← key_pad M a A, ← key_pad M b B, hA, hB]
      exact key_prefix M _ _ _ _ _ _ _ (IH v w (by have := hv.2.2; have := hw.2.2; omega) hv.1 hw.1 h) hVW
    · exact (hne (NF_unique hv.1 hw.1 h)).elim
    · have eA : (VT.phi q (P++v::V) g).repr = (VT.phi q A g).repr := hA ▸ repr_pad a q A g
      have eB : (VT.phi q (P++w::W) d).repr = (VT.phi q B d).repr := hB ▸ repr_pad b q B d
      exfalso
      apply hlt.not_gt
      rw [← eA, ← eB]
      apply repr_lt_prefix _ _ _ _ _ _ _ _ hVW.symm h
      · intro x hx
        rw [eA]
        rcases mem_pad (show x ∈ List.replicate b VT.zero ++ B by rw [hB]; simp [hx]) with rfl | h'
        · rw [repr_zero]; exact repr_phi_pos ..
        · exact hb _ (List.mem_append_left _ h')
      · rw [eA]; exact hb _ (by simp)

include M in
private theorem principal_compare {q m A B g d} (hs : NF (.phi q A g)) (ht : NF (.phi m B d))
    (IH : Smaller E (.phi q A g) (.phi m B d))
    (hlt : (VT.phi q A g).repr < (VT.phi m B d).repr) :
    E (.phi q A g) < E (.phi m B d) := by
  by_cases hb : ∀ x ∈ B ++ [d], x.repr < (VT.phi q A g).repr
  · apply M.compare q m A B g d
    · rcases lt_trichotomy q m with h | rfl | h
      · exact Or.inl h
      · exact Or.inr ⟨rfl,same_key M hs ht IH hlt hb⟩
      · exact (hlt.not_gt (repr_lt_cross h _ _ _ _ (fun x hx => hb x (List.mem_append_left _ hx))
          (hb _ (by simp)))).elim
    · intro x hx
      obtain ⟨hn,hr,hsize⟩ := child_facts hs hx
      exact IH x _ (by omega) hn ht (hr.trans hlt)
  · push Not at hb
    obtain ⟨x,hx,hle⟩ := hb
    obtain ⟨hn,_,hsize⟩ := child_facts ht hx
    rcases hle.lt_or_eq with h | h
    · exact (IH _ x (by omega) hs hn h).trans (M.child hx)
    · exact (NF_unique hs hn h) ▸ M.child hx

include M in
private theorem image_limit {t : VT} (ht : NF t) (h : t ≠ .zero) : IsSuccLimit (E t) := by
  induction t using VT.ind with
  | hz => contradiction
  | hp => exact eps_limit (M.epsilon ..)
  | ha p r _ ih =>
    obtain ⟨_,_,hr,hr0,_⟩ := (NF_add_iff ..).1 ht
    rw [M.add]
    exact isSuccLimit_add _ (ih hr hr0)

private theorem add_right_lt_principal {p r : VT} (hn : NF (.add p r)) {v : Ordinal.{0}}
    (he : ∃ z : Ordinal.{0}, v = ω^z) (hp : p.repr < v) : (VT.add p r).repr < v := by
  obtain ⟨z,rfl⟩ := he
  exact repr_lt_of_lead hn (by simp) (by simpa only [VT.lead] using hp)

include M in
/-- The translated denotations strictly descend for every pair of ordered normal forms. -/
theorem image_strict {s t : VT} (hs : NF s) (ht : NF t) (h : s.repr < t.repr) :
    E s < E t := by
  have IH : Smaller E s t := fun x y hsize hx hy hxy => image_strict hx hy hxy
  cases t with
  | zero => rw [repr_zero] at h; exact (not_lt_of_ge zero_le h).elim
  | phi m B d =>
    cases s with
    | zero => rw [M.zero]; exact eps_pos (M.epsilon ..)
    | phi => exact principal_compare M hs ht IH h
    | add p r =>
      obtain ⟨_,hp,hr,_,_⟩ := (NF_add_iff ..).1 hs
      rw [M.add]
      apply eps_principal (M.epsilon ..)
      · exact IH p _ (by simp only [VT.add.sizeOf_spec]; omega) hp ht ((repr_lt_add hs).trans h)
      · exact IH r _ (by simp only [VT.add.sizeOf_spec]; omega) hr ht
          ((show r.repr ≤ (VT.add p r).repr by rw [repr_add]; exact le_add_self).trans_lt h)
  | add p r =>
    obtain ⟨hpp,hp,hr,hr0,_⟩ := (NF_add_iff ..).1 ht
    have hright : E p < E (.add p r) := by
      rw [M.add]; exact lt_add_of_pos_right _ (image_limit M hr hr0).pos
    rcases lt_trichotomy s.repr p.repr with hsp | hsp | hps
    · exact (IH s p (by simp only [VT.add.sizeOf_spec]; omega) hs hp hsp).trans hright
    · exact NF_unique hs hp hsp ▸ hright
    · cases s with
      | zero => rw [repr_zero] at hps; exact (not_lt_of_ge zero_le hps).elim
      | phi q A g => exact (h.not_gt (add_right_lt_principal ht (repr_phi_opow ..) hps)).elim
      | add q u =>
        obtain ⟨hqq,hq,hu,_,_⟩ := (NF_add_iff ..).1 hs
        rcases lt_trichotomy q.repr p.repr with hqp | hqp | hpq
        · exact (hps.not_gt (add_right_lt_principal hs (principal_opow hpp).1 hqp)).elim
        · obtain rfl := NF_unique hq hp hqp
          rw [repr_add, repr_add, add_lt_add_iff_left] at h
          rw [M.add, M.add, add_lt_add_iff_left]
          exact IH u r (by simp only [VT.add.sizeOf_spec]; omega) hu hr h
        · exact (h.not_gt ((add_right_lt_principal ht (principal_opow hqq).1 hpq).trans
            (repr_lt_add hs))).elim
termination_by sizeOf s + sizeOf t

private theorem add_nat_lt_limit {a b : Ordinal.{0}} (hb : IsSuccLimit b) (h : a < b) (k : ℕ) :
    a + k < b := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa only [Nat.cast_succ, ← add_assoc] using add_one_lt_of_limit hb ih

include M in
theorem image_gap {s t : VT} (hs : NF s) (ht : NF t) (h : s.repr < t.repr) (k : ℕ) :
    E s + k < E t :=
  add_nat_lt_limit (image_limit M ht (by rintro rfl; rw [repr_zero] at h; exact not_lt_of_ge zero_le h)) (image_strict M hs ht h) k

end DescentModel

private theorem image_model : DescentModel imageOf := by
  refine ⟨image_zero,image_add,image_below,image_phi_epsilon,fun h => image_child h,?_⟩
  intro q m A B g d key coeff
  have sm {l : List VT} : ∀ v ∈ l.map imageOf, v < big := by
    intro v hv; obtain ⟨x,_,rfl⟩ := List.mem_map.1 hv; exact (image_below x).trans top_lt_big
  have harg : argument q ((A++[g]).map imageOf) < argument m ((B++[d]).map imageOf) := by
    rcases key with h | ⟨rfl,h⟩
    · exact (W_mul_add_lt ((pack_bound sm).trans (pow_lt_W goodOmega_omegaOne _))
        (Nat.succ_lt_succ h)).trans_le le_self_add
    · exact (add_lt_add_iff_left _).2 h
  rw [image_phi,image_phi]
  apply (collapse_lt_iff harg (argument_lt_endpoint m sm).le).2
  rw [← image_phi]
  apply argument_affordable (image_phi_epsilon ..) ((image_below _).trans top_lt_big).le
  intro v hv; obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hv; exact coeff x hx

theorem image_strict {s t : VT} (hs : NF s) (ht : NF t) (h : s.repr < t.repr) :
    imageOf s < imageOf t := image_model.image_strict hs ht h

theorem image_gap {s t : VT} (hs : NF s) (ht : NF t) (h : s.repr < t.repr) (k : ℕ) :
    imageOf s + k < imageOf t := image_model.image_gap hs ht h k

/-- A term is interpreted locally if every collapse argument belongs to the interval
on which Section 3 has been formalized. The other operators are unrestricted. -/
def localTerm : Term → Prop
  | .zero => True
  | .add a b => localTerm a ∧ localTerm b
  | .theta a => localTerm a ∧ denote a ≤ endpoint
  | .digit e c t => localTerm e ∧ localTerm c ∧ localTerm t

theorem local_numeral (n : ℕ) : localTerm (numeral n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,True.intro,zero_le⟩

theorem local_poly {l : List Term} (h : ∀ a ∈ l, localTerm a) : localTerm (poly l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hh := h a (by simp)
    cases a
    case row => contradiction
    case marker => contradiction
    · exact ht
    all_goals exact ⟨local_numeral _,hh,ht⟩

theorem local_translate (t : VT) : localTerm (translate t) := by
  induction t using VT.ind with
  | hz => simp [translate,localTerm]
  | ha p r hp hr => simpa only [translate,localTerm] using And.intro hp hr
  | hp q A g ih hg =>
    simp only [translate,localTerm]
    refine ⟨⟨⟨⟨True.intro,zero_le⟩,?_⟩,local_numeral _,local_poly ?_⟩,?_⟩
    · change collapse 0 ≤ endpoint
      rw [collapse_zero]; exact (one_lt_Omega goodOmega_omegaOne).le.trans
        ((argument_ge_big 0 []).trans (argument_lt_endpoint 0 (l := []) (by simp)).le)
    · intro a ha
      rcases List.mem_append.1 ha with h | h
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.1 h; exact ih x hx
      · exact List.mem_singleton.1 h ▸ hg
    · have h1 : collapse 1 = ω := by simpa only [Nat.cast_one,opow_one] using collapse_nat 1
      simp only [denote,collapse_zero,h1,denote_numeral,denote_poly,List.map_append,List.map_map,
        List.map_singleton]
      change argument q (A.map imageOf ++ [imageOf g]) ≤ endpoint
      simpa only [List.map_append, List.map_singleton] using
        (argument_lt_endpoint q (l := (A++[g]).map imageOf) (fun v hv => by
        obtain ⟨x,_,rfl⟩ := List.mem_map.1 hv; exact (image_below _).trans top_lt_big)).le

theorem image_cost (N : Ordinal.{0} → ℕ)
    (hw : ∀ t, localTerm t → N (denote t) ≤ cost t) (t : VT) (ht : NF t) :
    N (imageOf t + 32) ≤ 32*ts t + 100 := by
  have hn := hw (.add (translate t) (numeral 32)) ⟨local_translate t,local_numeral 32⟩
  simp only [denote,denote_numeral,cost,cost_numeral] at hn
  change N (imageOf t+32) ≤ 1+cost (translate t)+(3*32+1) at hn
  rcases cost_translate t ht with hc | rfl
  · omega
  · simp [translate,cost,ts] at hn ⊢; omega

/-- From the two published norm facts (Definition 9.4 and Theorem 10.2(2)),
the concrete translation gives the TREE upper bound throughout the descent. -/
theorem tree_le_hardy_of_norm_comparison (s : LimitSteps) (N : Ordinal.{0} → ℕ)
    (hw : ∀ t, localTerm t → N (denote t) ≤ cost t)
    (hc : ∀ a b n, a < b → b ≤ limitOrdinal → N a ≤ n → hardy s a n ≤ hardy s b n) :
    ∀ᶠ n in Filter.atTop, treeNumber n ≤ hardy s limitOrdinal (96*n+100) :=
  tree_le_hardy_of_translation (hardy s) N imageOf limitOrdinal
    (fun a _ n => le_hardy s a n) hc (fun a n _ => hardy_add_nat s a 32 n) (image_cost N hw)
    (fun _ _ hs ht h => image_gap hs ht h 32)
    (fun t _ _ => DescentModel.add_nat_lt_limit (eps_limit top_epsilon) (image_below t) 32)

/-- Local regularity at limits and the Bachmann property suffice for the upper
bound. No comparison of Hardy functions is assumed. -/
theorem tree_le_hardy_of_regular (s : LimitSteps) (N : Ordinal.{0} → ℕ)
    (B : BachmannBelow s limitOrdinal) (hw : ∀ t, localTerm t → N (denote t) ≤ cost t)
    (reg : ∀ b ≤ limitOrdinal, IsSuccLimit b → ∀ a < b, ∀ n, N a ≤ n → a ≤ s.bracket b n) :
    ∀ᶠ n in Filter.atTop, treeNumber n ≤ hardy s limitOrdinal (96*n+100) := by
  apply tree_le_hardy_of_norm_comparison s (fun a => max 1 (N a))
  · intro t ht
    exact max_le (by cases t <;> simp [cost] <;> omega) (hw t ht)
  · intro a b n hab hb hn
    exact hardy_compare_of_regular s N B reg a b n hab hb (le_max_right _ _ |>.trans hn)
      (le_max_left _ _ |>.trans hn)

/-- Both simulations at exactly the same index. The local size budget for the
actual FDW bracket is an additional hypothesis on the lower side. -/
theorem hardy_TREE_sandwich_of_local_bounds (s : LimitSteps) (N : Ordinal.{0} → ℕ)
    (B : BachmannBelow s limitOrdinal) (hw : ∀ t, localTerm t → N (denote t) ≤ cost t)
    (reg : ∀ b ≤ limitOrdinal, IsSuccLimit b → ∀ a < b, ∀ n, N a ≤ n → a ≤ s.bracket b n)
    (budget : BracketBudget s) (top : ∀ n, s.bracket limitOrdinal n = collapse (weight*n)) :
    ∀ᶠ n in Filter.atTop, treeNumber n ≤ hardy s limitOrdinal (96*n+100) ∧
      hardy s limitOrdinal n < treeNumber (n+2) := by
  filter_upwards [tree_le_hardy_of_regular s N B hw reg, Filter.eventually_ge_atTop 2] with n hu hn
  refine ⟨hu, hardy_top_lt_TREE_of_budget s (fun a ha => ?_) budget (fun k => ?_) hn⟩
  · exact (hardy_mono_positive s B ha.le).mono (Set.Ici_subset_Ici.2 (by decide))
  · rw [hardy_limit s (eps_limit top_epsilon),top,collapse_level]

end
end TreeLean.FDW
