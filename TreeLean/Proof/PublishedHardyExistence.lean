import TreeLean.Proof.PublishedHardyIdentification
import TreeLean.Proof.PublishedHardyEquations
import TreeLean.Proof.PublishedHardyInterval
import TreeLean.Proof.PublishedHardyCantorNorm

/-! Proposition 2.7, existence. The constructed sequences satisfy the clauses of
`BracketsOn` with the interval collapse, and the Hardy run along them satisfies
`HardyOn`. A valid Ω-multiple with a countable constant is determined by its value,
so every principal clause is the equation already proved on normal names. An
uncorrected substitution ends either in the constant, in the least positive power,
or at Ω^ω; the first two are principal clauses and the last is the endpoint. -/

namespace TreeLean.FDW.Published
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section
open Classical

/-! ### Arithmetic of Ω-multiples -/

private theorem bigOne : (1 : Ordinal.{0}) < big := one_lt_Omega goodOmega_omegaOne

private theorem split_mod {B a m : Ordinal.{0}} (h : B ∣ a) (hm : m < B) : (a+m) % B = m := by
  obtain ⟨k,rfl⟩ := h
  rw [mul_add_mod_self,mod_eq_of_lt hm]

private theorem split_div {B a m : Ordinal.{0}} (h : B ∣ a) (hm : m < B) : B*((a+m)/B) = a := by
  obtain ⟨k,rfl⟩ := h
  rw [mul_add_div k (zero_le.trans_lt hm).ne',div_eq_zero_of_lt hm,add_zero]

private theorem pow_dvd_weight (k : ℕ) : big^k ∣ weight := by
  rw [← opow_natCast]; exact opow_dvd_opow _ (natCast_lt_omega0 k).le

private theorem digit_lt (d : ℕ) {c : Ordinal.{0}} (hc : c < big) : big^(d+1)*c < big^(d+2) := by
  show big^(d+1)*c < big^(d+1+1)
  rw [pow_succ big (d+1)]
  exact (mul_lt_mul_iff_right₀ (pow_pos' goodOmega_omegaOne (d+1))).2 hc

private theorem digit_not_dvd {V c : Ordinal.{0}} {d : ℕ} (hu : (Multiple.digit V d c).valid) :
    ¬ big^(d+2) ∣ V+big^(d+1)*c := by
  intro h
  have m := split_mod hu.1 (digit_lt d hu.2.2)
  rw [mod_eq_zero_of_dvd h] at m
  exact (mul_pos (pow_pos' goodOmega_omegaOne (d+1)) hu.2.1).ne' m.symm

private theorem digit_dvd {V c : Ordinal.{0}} {d : ℕ} (hu : (Multiple.digit V d c).valid) {k : ℕ}
    (hk : k ≤ d+1) : big^k ∣ V+big^(d+1)*c :=
  dvd_add ((pow_dvd_pow big (by omega : k ≤ d+2)).trans hu.1)
    (dvd_mul_of_dvd_left (pow_dvd_pow big hk) _)

private theorem big_dvd {U : Multiple} (hu : U.valid) : big ∣ U.value := by
  cases U with
  | level q => exact dvd_mul_of_dvd_left (by simpa using pow_dvd_weight 1) _
  | digit V d c => simpa [Multiple.value] using digit_dvd hu (k := 1) (by omega)

private theorem value_inj {U U' : Multiple} (hu : U.valid) (hu' : U'.valid) (h : U.value = U'.value) :
    U = U' := by
  cases U with
  | level q =>
    cases U' with
    | level q' =>
      simp only [Multiple.value] at h
      rw [Nat.cast_inj.1 (mul_left_cancel₀ (opow_pos ω (Omega_pos goodOmega_omegaOne)).ne' h)]
    | digit V d c =>
      simp only [Multiple.value] at h
      exact (digit_not_dvd hu' (h ▸ dvd_mul_of_dvd_left (pow_dvd_weight _) _)).elim
  | digit V d c =>
    cases U' with
    | level q' =>
      simp only [Multiple.value] at h
      exact (digit_not_dvd hu (h.symm ▸ dvd_mul_of_dvd_left (pow_dvd_weight _) _)).elim
    | digit V' d' c' =>
      simp only [Multiple.value] at h
      rcases lt_trichotomy d d' with lt | rfl | lt
      · exact (digit_not_dvd hu (h ▸ digit_dvd hu' (k := d+2) (by omega))).elim
      · have hm := (split_mod hu.1 (digit_lt d hu.2.2)).symm.trans
          ((congrArg (· % big^(d+2)) h).trans (split_mod hu'.1 (digit_lt d hu'.2.2)))
        obtain rfl := mul_left_cancel₀ (pow_pos' goodOmega_omegaOne (d+1)).ne' hm
        have hV := (split_div hu.1 (digit_lt d hu.2.2)).symm.trans
          ((congrArg (fun v => big^(d+2)*(v/big^(d+2))) h).trans (split_div hu'.1 (digit_lt d hu'.2.2)))
        rw [hV]
      · exact (digit_not_dvd hu' (h.symm ▸ digit_dvd hu (k := d'+2) (by omega))).elim

/-- A valid Ω-multiple and a countable constant are determined by their sum. -/
private theorem multiple_unique {U U' : Multiple} (hu : U.valid) (hu' : U'.valid) {g g' : Ordinal.{0}}
    (hg : g < big) (hg' : g' < big) (h : U.value+g = U'.value+g') : U = U' ∧ g = g' := by
  have m := split_mod (big_dvd hu) hg
  have d := split_div (big_dvd hu) hg
  rw [h] at m d
  exact ⟨value_inj hu hu' (d.symm.trans (split_div (big_dvd hu') hg')),
    m.symm.trans (split_mod (big_dvd hu') hg')⟩

/-! ### Names -/

private theorem tail_valid {q A g} (hn : Normal (.phi q A g)) (t : PolynomialTail A) :
    (Multiple.ofTail q t).valid := by
  cases t with
  | empty => trivial
  | digit P c d nz =>
    rw [Normal] at hn
    exact ⟨prefix_multiple ..,(positive (hn.1 c (by simp)) nz).1,(raw_below _).trans top_lt_big⟩

private theorem tail_value (q : ℕ) {A : List VT} (t : PolynomialTail A) (v : Ordinal.{0}) :
    polyValue q (A.map raw) v = (Multiple.ofTail q t).value+v := by
  cases t with
  | empty d =>
    have hz (k : ℕ) : pack (List.replicate k 0 ++ [v])=v := by
      induction k with
      | zero => simp [pack]
      | succ k ih => simp only [List.replicate_succ,List.cons_append,pack,mul_zero,zero_add,ih]
    simp only [polyValue,List.map_replicate,show raw .zero=0 by rw [raw],hz,Multiple.ofTail,Multiple.value]
  | digit P c d nz =>
    simp only [List.map_append,List.map_cons,List.map_replicate,show raw .zero=0 by rw [raw],
      prefix_value,Multiple.ofTail,Multiple.value]

private theorem lead_power {u : VT} (hu : Normal u) (hz : u ≠ .zero) :
    ∃ f : Ordinal.{0}, raw u.lead = ω^f := by
  cases u with
  | zero => exact (hz rfl).elim
  | phi q A g => exact (raw_candidate ..).2.1
  | add a b =>
    rw [Normal] at hu
    cases a with
    | phi q A g => exact (raw_candidate ..).2.1
    | _ => cases hu.1

/-- A normal name of a power of ω is a collapse. -/
private theorem phi_of_power {t : VT} (ht : Normal t) {e : Ordinal.{0}} (he : raw t = ω^e) :
    ∃ q A g, t = .phi q A g := by
  cases t with
  | zero => rw [raw] at he; exact ((opow_pos e omega0_pos).ne he).elim
  | phi q A g => exact ⟨q,A,g,rfl⟩
  | add p r =>
    have hs := ht
    rw [Normal] at hs
    obtain ⟨z,hz⟩ := lead_power ht (by simp)
    simp only [VT.lead] at hz
    have lt : raw (.add p r) < ω^(z+1) := leading ht (by simp) (by
      simp only [VT.lead,hz]; exact (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one _))
    have gt : ω^z < raw (.add p r) := by
      rw [raw,hz]; exact lt_add_of_pos_right _ (positive hs.2.2.1 hs.2.2.2.1).1
    rw [he,opow_lt_opow_iff_right one_lt_omega0] at lt gt
    exact ((add_one_le_of_lt gt).not_gt lt).elim

/-! ### The clauses -/

private theorem sum_field (e r : Ordinal.{0}) (hl : IsSuccLimit r) (hp : ω^e+r < ω^e*ω)
    (hb : ω^e+r < collapse endpoint) (n : ℕ) :
    buchholzSteps.bracket (ω^e+r) n = ω^e+buchholzSteps.bracket r n := by
  rw [collapse_endpoint] at hb
  obtain ⟨p,hpn,rp⟩ := exists_normal_name (le_self_add.trans_lt hb)
  obtain ⟨u,hu,ru⟩ := exists_normal_name (le_add_self.trans_lt hb)
  obtain ⟨q,A,g,rfl⟩ := phi_of_power hpn rp
  have hz : u ≠ .zero := by rintro rfl; exact hl.ne_bot (by rw [← ru]; simp [raw])
  have lead : raw u.lead ≤ raw (.phi q A g) := by
    obtain ⟨f,hf⟩ := lead_power hu hz
    have le : raw u.lead ≤ raw u := by
      cases u with
      | zero => exact (hz rfl).elim
      | phi => exact le_rfl
      | add a b => rw [VT.lead,raw]; exact le_self_add
    have lt : ω^f < ω^(e+1) := by
      rw [← hf,opow_add_one]; exact le.trans_lt (ru ▸ le_add_self.trans_lt hp)
    rw [hf,rp]
    exact (opow_le_opow_iff_right one_lt_omega0).2
      (lt_add_one_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 lt))
  have norm : Normal (.add (.phi q A g) u) := by rw [Normal]; exact ⟨rfl,hpn,hu,hz,lead⟩
  have h := buchholz_sum _ _ norm (ru ▸ hl) n
  rwa [rp,ru] at h

private theorem principal_field (U : Multiple) (hu : U.valid) (g : Ordinal.{0}) (hg : g < big)
    (room : U.value+g < endpoint) (hlt : collapse (U.value+g) < collapse endpoint)
    (hl : IsSuccLimit (collapse (U.value+g))) (n : ℕ) :
    buchholzSteps.bracket (collapse (U.value+g)) n =
      principalStep buchholzSteps (Set.Iic endpoint) collapse collapse U g n := by
  rw [collapse_endpoint] at hlt
  obtain ⟨t,ht,rt⟩ := exists_normal_name hlt
  obtain ⟨e,he⟩ := (collapse_isLeast room.le).1.2.1
  obtain ⟨q,A,g',rfl⟩ := phi_of_power ht (rt.trans he)
  have argEq : arg q A g' = (Multiple.ofTail q (polynomialTail A)).value+raw g' :=
    (poly_arg ..).trans (tail_value ..)
  have inside : arg q A g' < endpoint := below q (small (l := A++[g']))
  have same : arg q A g' = U.value+g :=
    collapse_injective_on inside.le room.le ((raw_phi ..).symm.trans rt)
  obtain ⟨rfl,rfl⟩ := multiple_unique (tail_valid ht _) hu ((raw_below g').trans top_lt_big) hg
    (argEq.symm.trans same)
  rw [← rt,buchholz_principal q A g' ht (rt ▸ hl) n]
  exact principal_eq interval_collapse buchholzSteps ht n

private theorem omega_step (n : ℕ) : buchholzSteps.bracket ω n = n := by
  have h : ω^(0 : Ordinal.{0})*ω < limitOrdinal := by
    simpa only [opow_zero,one_mul,opow_one] using eps_opow_lt top_epsilon (eps_one_lt top_epsilon)
  simpa only [opow_zero,one_mul] using buchholz_succ_power 0 h n

private theorem collapse_limit {a : Ordinal.{0}} (ha : a ≤ endpoint) (h0 : a ≠ 0) :
    IsSuccLimit (collapse a) := by
  obtain ⟨e,he⟩ := (collapse_isLeast ha).1.2.1
  rw [he]
  refine isSuccLimit_opow_left isSuccLimit_omega0 (fun e0 => h0 ?_)
  rw [e0,opow_zero,← collapse_zero] at he
  exact collapse_injective_on ha (zero_le : (0 : Ordinal.{0}) ≤ endpoint) he

/-! ### Uncorrected substitutions -/

private theorem not_limit_one : ¬ IsSuccLimit (1 : Ordinal.{0}) := fun h =>
  not_isSuccLimit_succ (0 : Ordinal.{0}) (by simpa using h)

private theorem limit_ne {g : Ordinal.{0}} (hg : IsSuccLimit g) : g ≠ 0 := fun h =>
  hg.ne_bot (by simp [h])

private theorem limit_not_succ {g : Ordinal.{0}} (hg : IsSuccLimit g) : ¬ ∃ v, g = v+1 :=
  fun ⟨v,h⟩ => not_isSuccLimit_succ v (by rw [succ_eq_add_one,← h]; exact hg)

private theorem digit_big {e r : OmegaForm} {c : Ordinal.{0}} (h : (OmegaForm.digit e c r).Valid) :
    big ≤ (OmegaForm.digit e c r).value := by
  obtain ⟨_,_,pe,pc,_,_⟩ := h
  simp only [OmegaForm.value]
  exact ((left_le_opow big pe).trans (le_mul_left _ pc)).trans le_self_add

/-- The last nonzero position of a valid form with a countable limit terminal: the
constant, a limit coefficient, or a successor coefficient of a limit power. -/
private theorem shape (t : OmegaForm) (hv : t.Valid) (hb : big ≤ t.value)
    (hl : IsSuccLimit t.terminal) (hs : t.terminal < big) :
    ∃ V x c : Ordinal.{0}, big^(x+1) ∣ V ∧ 0 < x ∧ 0 < c ∧ c < big ∧ V+big^x*c ≤ t.value ∧
      ((∃ g, IsSuccLimit g ∧ g < big ∧ t.value = V+big^x*c+g ∧ t.terminal = g ∧
          ∀ u, t.angle u = V+big^x*c+u) ∨
       (IsSuccLimit c ∧ t.value = V+big^x*c ∧ t.terminal = c ∧ ∀ u, t.angle u = V+big^x*u) ∨
       (∃ (p : Ordinal.{0}) (e : OmegaForm), c = p+1 ∧ e.Valid ∧ e.value = x ∧
          t.value = V+big^x*c ∧ t.terminal = e.terminal ∧
          ∀ u, t.angle u = V+big^x*p+big^(e.angle u))) := by
  induction t with
  | atom c => exact absurd hb (not_le.2 hv)
  | digit e c r _ ihr =>
    obtain ⟨ve,vr,pe,pc,cb,rb⟩ := hv
    by_cases hr : r.value = 0
    · have val : (OmegaForm.digit e c r).value = big^e.value*c := by simp [OmegaForm.value,hr]
      have le : 0+big^e.value*c ≤ (OmegaForm.digit e c r).value := by rw [zero_add,val]
      by_cases cs : ∃ p, c = p+1
      · by_cases es : ∃ b, e.value = b+1
        · have term : (OmegaForm.digit e c r).terminal = big := by simp [OmegaForm.terminal,hr,cs,es]
          exact absurd hs (by rw [term]; exact lt_irrefl _)
        · have term : (OmegaForm.digit e c r).terminal = e.terminal := by
            simp [OmegaForm.terminal,hr,cs,es]
          refine ⟨0,e.value,c,dvd_zero _,pe,pc,cb,le,Or.inr (Or.inr ⟨cs.choose,e,cs.choose_spec,ve,rfl,
            by rw [zero_add,val],term,fun u => ?_⟩)⟩
          simp [OmegaForm.angle,hr,cs,es]
      · have term : (OmegaForm.digit e c r).terminal = c := by simp [OmegaForm.terminal,hr,cs]
        refine ⟨0,e.value,c,dvd_zero _,pe,pc,cb,le,Or.inr (Or.inl ⟨term ▸ hl,by rw [zero_add,val],term,
          fun u => ?_⟩)⟩
        simp [OmegaForm.angle,hr,cs]
    · have term : (OmegaForm.digit e c r).terminal = r.terminal := by simp [OmegaForm.terminal,hr]
      have ang (u) : (OmegaForm.digit e c r).angle u = big^e.value*c+r.angle u := by
        simp [OmegaForm.angle,hr]
      have val : (OmegaForm.digit e c r).value = big^e.value*c+r.value := rfl
      rw [term] at hl hs
      cases r with
      | atom g =>
        have gs : ¬ ∃ p, g = p+1 := fun gs => not_limit_one (by simpa [OmegaForm.terminal,gs] using hl)
        have tg : (OmegaForm.atom g).terminal = g := by simp [OmegaForm.terminal,gs]
        refine ⟨0,e.value,c,dvd_zero _,pe,pc,cb,by rw [zero_add,val]; exact le_self_add,
          Or.inl ⟨g,tg ▸ hl,vr,by rw [zero_add]; rfl,term.trans tg,fun u => ?_⟩⟩
        rw [ang,zero_add]
        simp [OmegaForm.angle,show g ≠ 0 from hr,gs]
      | digit e' c' r' =>
        obtain ⟨V,x,c₀,dv,px,pc₀,cb₀,le,cases⟩ := ihr vr (digit_big vr) hl hs
        have xe : x+1 ≤ e.value := add_one_le_of_lt ((opow_lt_opow_iff_right bigOne).1
          ((((le_mul_left _ pc₀).trans le_add_self).trans le).trans_lt rb))
        refine ⟨big^e.value*c+V,x,c₀,dvd_add (dvd_mul_of_dvd_left (opow_dvd_opow _ xe) _) dv,px,pc₀,cb₀,
          by rw [val,add_assoc]; exact (add_le_add_iff_left _).2 le,?_⟩
        rcases cases with ⟨g,hg,gb,hval,ht,ha⟩ | ⟨hc,hval,ht,ha⟩ | ⟨p,e₀,hp,he₀,hx,hval,ht,ha⟩
        · exact Or.inl ⟨g,hg,gb,by rw [val,hval]; simp only [add_assoc],term.trans ht,
            fun u => by rw [ang,ha]; simp only [add_assoc]⟩
        · exact Or.inr (Or.inl ⟨hc,by rw [val,hval,add_assoc],term.trans ht,
            fun u => by rw [ang,ha,add_assoc]⟩)
        · exact Or.inr (Or.inr ⟨p,e₀,hp,he₀,hx,by rw [val,hval,add_assoc],term.trans ht,
            fun u => by rw [ang,ha]; simp only [add_assoc]⟩)

private theorem endpoint_lt : endpoint < big^(ω+1) := by
  rw [opow_add_one]
  exact (mul_lt_mul_iff_right₀ (opow_pos ω (Omega_pos goodOmega_omegaOne))).2 omega0_lt_omegaOne

/-- The principal clause at an argument below the endpoint. -/
private theorem at_value {a : Ordinal.{0}} (U : Multiple) (hu : U.valid) (g : Ordinal.{0}) (hg : g < big)
    (hval : a = U.value+g) (he : a < endpoint) (hb : big ≤ a) (hf : collapse a ≤ collapse endpoint)
    (n : ℕ) : buchholzSteps.bracket (collapse a) n =
      principalStep buchholzSteps (Set.Iic endpoint) collapse collapse U g n := by
  subst hval
  exact principal_field U hu g hg he (hf.lt_of_ne (fun h => he.ne (collapse_injective_on he.le (Set.mem_Iic.2 le_rfl) h)))
    (collapse_limit he.le ((Omega_pos goodOmega_omegaOne).trans_le hb).ne') n

private theorem cast_pow (d : ℕ) : big^((d+1 : ℕ) : Ordinal.{0}) = big^(d+1) := opow_natCast _ _

private theorem cast_pow_succ (d : ℕ) : big^(((d+1 : ℕ) : Ordinal.{0})+1) = big^(d+2) := by
  rw [← opow_natCast]; exact congrArg _ (Nat.cast_succ (d+1)).symm

private theorem uncorrected_field (t : OmegaForm) (hv : t.Valid) (hb : big ≤ t.value)
    (he : t.value ≤ endpoint) (hf : collapse t.value ≤ collapse endpoint)
    (hnf : ¬ OmegaForm.Fix (Set.Iic endpoint) collapse t) (hl : IsSuccLimit t.terminal)
    (hs : t.terminal < big) (n : ℕ) :
    buchholzSteps.bracket (collapse t.value) n =
      collapse (t.angle (buchholzSteps.bracket t.terminal n)) := by
  obtain ⟨V,x,c,dv,px,pc,cb,head,cases⟩ := shape t hv hb hl hs
  have xle : x ≤ ω := lt_add_one_iff.1 ((opow_lt_opow_iff_right bigOne).1
    (((((le_mul_left _ pc).trans le_add_self).trans head).trans he).trans_lt endpoint_lt))
  have top (hx : x = ω) : V = 0 := by
    by_contra hV
    exact ((le_of_dvd hV (hx ▸ dv)).trans (le_self_add.trans (head.trans he))).not_gt endpoint_lt
  have bigDvd : big ∣ endpoint := dvd_mul_of_dvd_left (by simpa using pow_dvd_weight 1) _
  have wpos : 0 < weight := opow_pos ω (Omega_pos goodOmega_omegaOne)
  -- The terminal is the countable constant.
  have constant (U : Multiple) (hu : U.valid) (g : Ordinal.{0}) (hg : IsSuccLimit g) (gb : g < big)
      (hval : t.value = U.value+g) (ht : t.terminal = g) (ha : ∀ u, t.angle u = U.value+u) :
      buchholzSteps.bracket (collapse t.value) n =
        collapse (t.angle (buchholzSteps.bracket t.terminal n)) := by
    have ne : t.value ≠ endpoint := by
      intro h
      have m := split_mod (big_dvd hu) gb
      rw [← hval,h,mod_eq_zero_of_dvd bigDvd] at m
      exact limit_ne hg m.symm
    rw [at_value U hu g gb hval (he.lt_of_ne ne) hb hf,ht,ha]
    have fx : ¬ Fixed (Set.Iic endpoint) collapse (U.value+g) (U.value+1) g := by
      intro h; apply hnf
      unfold OmegaForm.Fix; rw [ha,hval,ht]; exact h
    simp only [principalStep,dite_eq_right (limit_not_succ hg),ite_eq_right (limit_ne hg),ite_eq_right fx]
  rcases cases with ⟨g,hg,gb,hval,ht,ha⟩ | ⟨hc,hval,ht,ha⟩ | ⟨p,e,hp,ve,hx,hval,ht,ha⟩
  · rcases xle.lt_or_eq with xl | rfl
    · obtain ⟨k,rfl⟩ := lt_omega0.1 xl
      obtain ⟨d,rfl⟩ : ∃ d, k = d+1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at px)
      rw [cast_pow_succ] at dv
      rw [cast_pow] at hval ha
      exact constant (.digit V d c) ⟨dv,pc,cb⟩ g hg gb hval ht ha
    · obtain rfl := top rfl
      have cw : c < ω := by
        by_contra! hc
        have : endpoint < t.value := by
          rw [hval,zero_add]
          exact (mul_le_mul_right hc _).trans_lt (lt_add_of_pos_right _ (pos_iff_ne_zero.2 (limit_ne hg)))
        exact this.not_ge he
      obtain ⟨k,rfl⟩ := lt_omega0.1 cw
      exact constant (.level k) trivial g hg gb (by rw [hval,zero_add]; rfl) ht
        (fun u => by rw [ha,zero_add]; rfl)
  · rcases xle.lt_or_eq with xl | rfl
    · obtain ⟨k,rfl⟩ := lt_omega0.1 xl
      obtain ⟨d,rfl⟩ : ∃ d, k = d+1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at px)
      rw [cast_pow_succ] at dv
      rw [cast_pow] at hval ha
      have hu : (Multiple.digit V d c).valid := ⟨dv,pc,cb⟩
      have ne : t.value ≠ endpoint := by
        intro h
        apply digit_not_dvd hu
        rw [← hval,h]
        exact dvd_mul_of_dvd_left (pow_dvd_weight _) _
      rw [at_value (.digit V d c) hu 0 (Omega_pos goodOmega_omegaOne) (by rw [hval,add_zero]; rfl)
        (he.lt_of_ne ne) hb hf,ht,ha]
      have fx : ¬ Fixed (Set.Iic endpoint) collapse (V+big^(d+1)*c) (V+big^(d+1)) c := by
        intro h; apply hnf
        unfold OmegaForm.Fix; rw [ha,hval,ht,mul_one]; exact h
      have ns : ¬ ∃ v : Ordinal.{0}, (0 : Ordinal.{0}) = v+1 :=
        fun ⟨v,h⟩ => (zero_le.trans_lt (lt_add_one v)).ne h
      simp only [principalStep,dite_eq_right ns,Multiple.step,dite_eq_right (limit_not_succ hc),true_and,
        add_zero,↓reduceIte,ite_eq_right fx]
    · obtain rfl := top rfl
      have cw : c = ω := by
        refine le_antisymm (not_lt.1 fun hc' => ?_) (omega0_le_of_isSuccLimit hc)
        have : endpoint < t.value := by
          rw [hval,zero_add]; exact (mul_lt_mul_iff_right₀ wpos).2 hc'
        exact this.not_ge he
      subst cw
      rw [ht,ha,hval,omega_step,zero_add,zero_add]
      show buchholzSteps.bracket (collapse endpoint) n = collapse (weight*n)
      rw [collapse_endpoint,buchholz_top]
  · cases e with
    | digit e' c' r' =>
      exact absurd (hx ▸ digit_big ve) (not_le.2 (xle.trans_lt omega0_lt_omegaOne))
    | atom x' =>
      simp only [OmegaForm.value] at hx
      subst hx
      have xs : ¬ ∃ b, x' = b+1 := fun h => not_limit_one (by rw [ht] at hl; simpa [OmegaForm.terminal,h] using hl)
      have tx : (OmegaForm.atom x').terminal = x' := by simp [OmegaForm.terminal,xs]
      have xw : x' = ω := le_antisymm xle (omega0_le_of_isSuccLimit (ht.trans tx ▸ hl))
      subst xw
      obtain rfl := top rfl
      have pw : p < ω := by
        refine not_le.1 fun hp' => ?_
        have : endpoint < t.value := by
          rw [hval,zero_add,hp]
          exact (mul_lt_mul_iff_right₀ wpos).2 (lt_add_one_iff.2 hp')
        exact this.not_ge he
      obtain ⟨m,rfl⟩ := lt_omega0.1 pw
      have val : t.value = (Multiple.level (m+1)).value+0 := by
        rw [hval,hp,zero_add,add_zero]; simp only [Multiple.value,Nat.cast_succ]
      have ne : t.value ≠ endpoint := by
        rw [val,add_zero]
        exact ((mul_lt_mul_iff_right₀ wpos).2 (natCast_lt_omega0 _)).ne
      rw [at_value (.level (m+1)) trivial 0 (Omega_pos goodOmega_omegaOne) val (he.lt_of_ne ne) hb hf,
        ht,tx,ha,omega_step]
      have ns : ¬ ∃ v : Ordinal.{0}, (0 : Ordinal.{0}) = v+1 :=
        fun ⟨v,h⟩ => (zero_le.trans_lt (lt_add_one v)).ne h
      simp only [principalStep,dite_eq_right ns,↓reduceIte,Multiple.step,OmegaForm.angle,ite_eq_right omega0_ne_zero,
        dite_eq_right xs,opow_natCast,zero_add,add_zero]

/-! ### Proposition 2.7, existence -/

/-- The constructed sequences satisfy every clause of `BracketsOn` with the interval collapse. -/
theorem buchholz_brackets : BracketsOn buchholzSteps (Set.Iic endpoint) collapse :=
  ⟨buchholz_zero,fun _ h n => buchholz_succ h n,sum_field,
   fun t hv hb he hf _ hnf hl hs n => uncorrected_field t hv hb he hf hnf hl hs n,principal_field⟩

/-- The Hardy run along the constructed sequences satisfies Definition 10.1. -/
theorem buchholz_hardyOn : HardyOn (hardy buchholzSteps) buchholzSteps :=
  ⟨hardy_zero _,fun a _ n => hardy_succ _ a n,fun _ _ hl n => hardy_limit _ hl n⟩

end
end TreeLean.FDW.Published
