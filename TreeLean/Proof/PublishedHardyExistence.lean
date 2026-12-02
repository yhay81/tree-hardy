import TreeLean.Proof.PublishedHardyIdentification
import TreeLean.Proof.PublishedHardyEquations
import TreeLean.Proof.PublishedHardyInterval
import TreeLean.Proof.PublishedHardyCantorNorm

/-! Proposition 2.7, existence. The constructed sequences satisfy the clauses of
`BracketsOn` with the interval collapse, and the Hardy run along them satisfies
`HardyOn`. A valid Ω-multiple with a countable constant is determined by its value,
so every principal clause is the equation already proved on normal names. -/

namespace TreeLean.FDW.Published
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section
open Classical

/-! ### Arithmetic of Ω-multiples -/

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
theorem multiple_unique {U U' : Multiple} (hu : U.valid) (hu' : U'.valid) {g g' : Ordinal.{0}}
    (hg : g < big) (hg' : g' < big) (h : U.value+g = U'.value+g') : U = U' ∧ g = g' := by
  have m := split_mod (big_dvd hu) hg
  have d := split_div (big_dvd hu) hg
  rw [h] at m d
  exact ⟨value_inj hu hu' (d.symm.trans (split_div (big_dvd hu') hg')),
    m.symm.trans (split_mod (big_dvd hu') hg')⟩

/-! ### Names -/

theorem tail_valid {q A g} (hn : Normal (.phi q A g)) (t : PolynomialTail A) :
    (Multiple.ofTail q t).valid := by
  cases t with
  | empty => trivial
  | digit P c d nz =>
    rw [Normal] at hn
    exact ⟨prefix_multiple ..,(positive (hn.1 c (by simp)) nz).1,(raw_below _).trans top_lt_big⟩

theorem tail_value (q : ℕ) {A : List VT} (t : PolynomialTail A) (v : Ordinal.{0}) :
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

theorem lead_power {u : VT} (hu : Normal u) (hz : u ≠ .zero) :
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
theorem phi_of_power {t : VT} (ht : Normal t) {e : Ordinal.{0}} (he : raw t = ω^e) :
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

/-! ### Proposition 2.7, existence -/

/-- The constructed sequences satisfy every clause of `BracketsOn` with the interval collapse. -/
theorem buchholz_brackets : BracketsOn buchholzSteps (Set.Iic endpoint) collapse :=
  ⟨buchholz_zero, fun _ h n => buchholz_succ (collapse_endpoint ▸ h) n, sum_field,
   fun n => by rw [collapse_endpoint]; exact buchholz_top n, principal_field⟩

/-- The Hardy run along the constructed sequences satisfies equation (2.1) on `[0, Λ]`. -/
theorem buchholz_hardyOn : HardyOn (hardy buchholzSteps) buchholzSteps (collapse endpoint) :=
  ⟨hardy_zero _, fun a _ n => hardy_succ _ a n, fun _ _ hl n => hardy_limit _ hl n⟩

end
end TreeLean.FDW.Published
