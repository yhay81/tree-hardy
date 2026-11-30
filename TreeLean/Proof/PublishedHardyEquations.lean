import TreeLean.Proof.PublishedHardyDigits

/-! The one-step formulas depend only on the ordinal. -/

namespace TreeLean.FDW.Codes
open Ordinal Order Theta OrdinaryDiagonal
noncomputable section
open Classical

private theorem zero_congr {u v : VT} (hu : Normal u) (hv : Normal v) (e : raw u=raw v) :
    u=.zero ↔ v=.zero := by
  have aux {t : VT} (hn : Normal t) : t=.zero ↔ raw t=0 :=
    ⟨fun h => by simp [h,raw],fun h => by by_contra nz; exact (positive hn nz).1.ne' h⟩
  rw [aux hu,aux hv,e]

private theorem fix_congr {a b c d : Ordinal.{0}} {t u : VT} (ht : Normal t) (hu : Normal u)
    (hab : a=b) (hcd : c=d) (htu : raw t=raw u) : fixTest a c t ↔ fixTest b d u := by
  rw [fixTest_iff _ ht,fixTest_iff _ hu,hab,hcd,htu]

private theorem iter_congr {P Q : List VT} (h : Padded (P.map raw) (Q.map raw)) (q d) (c) :
    iterValue q d P c = iterValue q d Q c := by
  funext u
  simp only [iterValue,h.poly]

private theorem upper_congr (s : LimitSteps) (q x : ℕ) {A B g f z w} (ta : PolynomialTail A) (tb : PolynomialTail B)
    (hn : Normal (.phi q A g)) (hm : Normal (.phi q B f)) (ca : Correction q A g z) (cb : Correction q B f w)
    (ez : z=w) (he : arg q A g = arg q B f) (hh : Padded (A.map raw) (B.map raw)) (ef : raw g=raw f) :
    (upperPart s q x A g hn z ca ta).1 = (upperPart s q x B f hm w cb tb).1 := by
  subst w
  rw [Normal] at hn hm
  have gz := zero_congr hn.2 hm.2 ef
  cases ta with
  | empty d =>
    cases tb with
    | empty e => by_cases hq : 0<q <;> simp [upperPart,hq]
    | digit Q b e hne =>
      simp only [List.map_replicate,List.map_append,List.map_cons,raw] at hh
      exact ((positive (hm.1 b (by simp)) hne).1.ne' hh.empty_digit).elim
  | digit P a d hne =>
    have ha := hn.1 a (by simp)
    have na := (positive ha hne).1.ne'
    cases tb with
    | empty e =>
      obtain ⟨i,j,h⟩ := hh
      have rev : Padded ((List.replicate e VT.zero).map raw) ((P++a::List.replicate d VT.zero).map raw) := ⟨j,i,h.symm⟩
      simp only [List.map_replicate,List.map_append,List.map_cons,raw] at rev
      exact (na rev.empty_digit).elim
    | digit Q b e hnz =>
      have hb := hm.1 b (by simp)
      simp only [List.map_replicate,List.map_append,List.map_cons,raw] at hh
      obtain ⟨rfl,ec,pad⟩ := hh.digit_unique na (positive hb hnz).1.ne'
      by_cases pa : ∃ v, raw a=v+1
      · have pb : ∃ v, raw b=v+1 := ec ▸ pa
        have ee : pa.choose=pb.choose := succ_injective (pa.choose_spec.symm.trans (ec.trans pb.choose_spec))
        simp only [upperPart,dite_eq_left pa,dite_eq_left pb,ee,iter_congr pad]
      · have pb : ¬ ∃ v, raw b=v+1 := ec ▸ pa
        have fx := fix_congr ha hb he (pad.poly q (1::List.replicate d 0) 0) ec
        simp only [upperPart,dite_eq_right pa,dite_eq_right pb]
        by_cases F : g=.zero ∧ fixTest (arg q (P++a::List.replicate d .zero) g)
              (polyValue q (P.map raw++1::List.replicate d 0) 0) a
        · have G := (and_congr gz fx).1 F
          simp only [dite_eq_left F,dite_eq_left G]
          simp only [ec,pad.poly]
        · have G := mt (and_congr gz fx).2 F
          simp only [dite_eq_right F,dite_eq_right G]
          simp only [ec,pad.poly]

theorem upperPart_tail_eq (s : LimitSteps) (q x : ℕ) {A g z} (hn : Normal (.phi q A g))
    (hc : Correction q A g z) (t : PolynomialTail A) :
    (upperPart s q x A g hn z hc (polynomialTail A)).1 = (upperPart s q x A g hn z hc t).1 :=
  upper_congr s q x _ _ hn hn hc hc rfl rfl ⟨0,0,rfl⟩ rfl

theorem principalOutput_congr (s : LimitSteps) {q k A B g f} (hn : Normal (.phi q A g)) (hm : Normal (.phi k B f))
    (he : raw (.phi q A g)=raw (.phi k B f)) (x : ℕ) :
    (principalOutput s q A g hn x).1 = (principalOutput s k B f hm x).1 := by
  rw [raw_phi,raw_phi] at he
  have harg := collapse_injective_on (below q (small (l := A++[g]))).le (below k (small (l := B++[f]))).le he
  change arg q A g = arg k B f at harg
  obtain ⟨rfl,pad,ef⟩ := arg_unique harg
  have poly (v : Ordinal.{0}) : polyValue q (A.map raw) v = polyValue q (B.map raw) v := by simpa using pad.poly q [] v
  have hg : Normal g := (show (∀ a ∈ A, Normal a) ∧ Normal g by simpa only [Normal] using hn).2
  have hf : Normal f := (show (∀ b ∈ B, Normal b) ∧ Normal f by simpa only [Normal] using hm).2
  have gz := zero_congr hg hf ef
  unfold principalOutput
  by_cases pa : ∃ v, raw g=v+1
  · have pb : ∃ v, raw f=v+1 := ef ▸ pa
    have ee : pa.choose=pb.choose := succ_injective (pa.choose_spec.symm.trans (ef.trans pb.choose_spec))
    simp only [dite_eq_left pa,dite_eq_left pb]
    apply upper_congr _ _ _ _ _ _ _ _ _ _ harg pad ef
    rw [ee,poly]
  · have pb : ¬ ∃ v, raw f=v+1 := ef ▸ pa
    simp only [dite_eq_right pa,dite_eq_right pb]
    by_cases za : g=.zero
    · simp only [dite_eq_left za,dite_eq_left (gz.1 za)]
      exact upper_congr _ _ _ _ _ _ _ _ _ rfl harg pad ef
    · simp only [dite_eq_right za,dite_eq_right (mt gz.2 za)]
      have fx := fix_congr hg hf harg (poly 1) ef
      by_cases fa : fixTest (arg q A g) (polyValue q (A.map raw) 1) g
      · simp only [dite_eq_left fa,dite_eq_left (fx.1 fa)]
        exact upper_congr _ _ _ _ _ _ _ _ _ ef harg pad ef
      · simp only [dite_eq_right fa,dite_eq_right (mt fx.2 fa)]
        rw [ef,poly]

private theorem head_lt {p r : VT} (h : Normal (.add p r)) : raw p < raw (.add p r) := by
  rw [Normal] at h
  rw [raw]
  exact lt_add_of_pos_right _ (positive h.2.2.1 h.2.2.2.1).1

private theorem sum_lt_head {p r t : VT} (h : Normal (.add p r)) (ht : t.isPhi=true) (e : raw p < raw t) :
    raw (.add p r) < raw t := by
  cases t with
  | phi q A g =>
    obtain ⟨z,hz⟩ := (raw_candidate q A g).2.1
    rw [hz]; exact leading h (by simp) (by simpa only [VT.lead,← hz] using e)
  | _ => cases ht

private theorem sum_ne_principal {p r : VT} (q A g) (h : Normal (.add p r)) :
    raw (.add p r) ≠ raw (.phi q A g) := by
  intro e
  exact (sum_lt_head h (t := .phi q A g) rfl ((head_lt h).trans_eq e)).ne e

theorem nameOutput_congr (s : LimitSteps) (x : ℕ) {t u : VT} (ht : Normal t) (hu : Normal u)
    (e : raw t=raw u) : nameOutput s x t ht = nameOutput s x u hu := by
  have zz := zero_congr ht hu e
  cases t with
  | zero => obtain rfl := zz.1 rfl; rfl
  | phi q A g =>
    cases u with
    | zero => cases zz.2 rfl
    | add p r => exact (sum_ne_principal q A g hu e.symm).elim
    | phi k B f => exact principalOutput_congr s ht hu e x
  | add p r =>
    cases u with
    | zero => cases zz.2 rfl
    | phi k B f => exact (sum_ne_principal k B f ht e).elim
    | add v w =>
      have hp := ht
      have hv := hu
      rw [Normal] at hp hv
      obtain hh : raw p=raw v := by
        rcases lt_trichotomy (raw p) (raw v) with h|h|h
        · exact (((sum_lt_head ht hv.1 h).trans (head_lt hu)).ne e).elim
        · exact h
        · exact (((sum_lt_head hu hp.1 h).trans (head_lt ht)).ne e.symm).elim
      simp only [raw,hh,add_right_inj] at e
      simp only [nameOutput,hh,e]

theorem buchholz_rule {t : VT} (hn : Normal t) (hl : IsSuccLimit (raw t)) (x : ℕ) :
    buchholzSteps.bracket (raw t) x = nameOutput buchholzSteps x t hn :=
  (buchholz_named _ (raw_below t) hl x).trans
    (nameOutput_congr _ _ (nameAt_spec _ (raw_below t)).1 hn (nameAt_spec _ (raw_below t)).2)

theorem buchholz_principal : PrincipalEquation buchholzSteps :=
  fun _ _ _ hn hl x => buchholz_rule hn hl x

theorem buchholz_sum : CantorSumLaw buchholzSteps := by
  intro p r hn hl x
  simpa only [raw,nameOutput] using buchholz_rule hn (by rw [raw,isSuccLimit_add_iff]; exact Or.inl hl) x

/-- Ordinary TREE eventually dominates the endpoint Hardy function after a six-label shift. -/
theorem buchholz_hardy_le_TREE :
    ∀ᶠ n in Filter.atTop, hardy buchholzSteps limitOrdinal n ≤ treeNumber (n+6) :=
  hardy_endpoint_le_TREE _ buchholz_top clauseBudget clauseBudget_primrec clauseBudget_mono
    (name_bound_of_clauses _ buchholz_sum (cover_of_equation buchholz_principal))

end
end TreeLean.FDW.Codes
