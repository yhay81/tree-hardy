import TreeLean.Proof.PublishedHardyDecrease
import TreeLean.Proof.PublishedHardyNames

/-! Well-founded ordinal recursion for the published limit rules on [0,L].
Below L every countable ordinal is given a normal hereditary polynomial name.
At L the raw endpoint rule is Ω^ω·ω[n] = Ω^ω·n. -/

namespace TreeLean.FDW.Codes
open Ordinal Order Theta OrdinaryDiagonal
noncomputable section
open Classical

theorem right_lt {p r : VT} (hn : Normal (.add p r)) : raw r < raw (.add p r) := by
  let a := raw (.add p r)
  have hn' := hn
  rw [Normal] at hn'
  have he : ∃ z : Ordinal.{0}, raw p=ω^z := by
    cases p with
    | phi q A g => exact (raw_candidate ..).2.1
    | _ => cases hn'.1
  obtain ⟨z,hz⟩ := he
  have hpos : 0<a := (positive hn (by simp)).1
  have hlo : ω^z ≤ a := by simp [a,raw,hz]
  have hhi : a < ω^(z+1) := leading hn (by simp) (by
    change raw p < ω^(z+1); rw [hz]; exact (isNormal_opow one_lt_omega0).strictMono (lt_add_one _))
  have heq : log ω a = z := le_antisymm (lt_succ_iff.1 ((lt_opow_iff_log_lt one_lt_omega0 hpos.ne').1 hhi))
    (le_log_of_opow_le one_lt_omega0 hlo)
  have h := sub_omega0_opow_log_lt hpos.ne'
  rw [heq,← hz,show a=raw p+raw r by simp [a,raw],Ordinal.add_sub_cancel] at h
  simpa [a,raw] using h

/-- The value of the selector only reads the step table on strict children. -/
theorem upperPart_coefficients {s u : LimitSteps} (q x : ℕ) (A : List VT) (g : VT)
    (hn : Normal (.phi q A g)) (z) (hc : Correction q A g z) (tail : PolynomialTail A)
    (agree : ∀ t ∈ A++[g], s.bracket (raw t) x = u.bracket (raw t) x) :
    (upperPart s q x A g hn z hc tail).1 = (upperPart u q x A g hn z hc tail).1 := by
  cases tail with
  | empty d => by_cases h : 0<q <;> simp [upperPart,h]
  | digit P c d hne =>
    by_cases hp : ∃ v, raw c=v+1
    · simp [upperPart,hp]
    · have hh := agree c (by simp)
      simp only [upperPart,dite_eq_right hp,hh]
      split <;> rfl

theorem principalOutput_coefficients {s u : LimitSteps} (q : ℕ) (A : List VT) (g : VT)
    (hn : Normal (.phi q A g)) (x : ℕ)
    (agree : ∀ t ∈ A++[g], s.bracket (raw t) x = u.bracket (raw t) x) :
    (principalOutput s q A g hn x).1 = (principalOutput u q A g hn x).1 := by
  unfold principalOutput
  split
  · apply upperPart_coefficients; exact agree
  split
  · apply upperPart_coefficients; exact agree
  split
  · apply upperPart_coefficients; exact agree
  · simp only [agree g (by simp)]

theorem upperPart_local {s u : LimitSteps} (q x : ℕ) (A : List VT) (g : VT)
    (hn : Normal (.phi q A g)) (z) (hc : Correction q A g z) (tail : PolynomialTail A)
    (agree : ∀ v < raw (.phi q A g), s.bracket v x = u.bracket v x) :
    (upperPart s q x A g hn z hc tail).1 = (upperPart u q x A g hn z hc tail).1 :=
  upperPart_coefficients q x A g hn z hc tail fun _ h => agree _ (coefficient_lt h)

theorem principalOutput_local {s u : LimitSteps} (q : ℕ) (A : List VT) (g : VT)
    (hn : Normal (.phi q A g)) (x : ℕ)
    (agree : ∀ v < raw (.phi q A g), s.bracket v x = u.bracket v x) :
    (principalOutput s q A g hn x).1 = (principalOutput u q A g hn x).1 :=
  principalOutput_coefficients q A g hn x fun _ h => agree _ (coefficient_lt h)

def nameAt (a : Ordinal.{0}) (h : a < limitOrdinal) : VT := (exists_normal_name h).choose

theorem nameAt_spec (a : Ordinal.{0}) (h : a < limitOrdinal) : Normal (nameAt a h) ∧ raw (nameAt a h)=a :=
  (exists_normal_name h).choose_spec

def nameOutput (s : LimitSteps) (x : ℕ) : (t : VT) → Normal t → Ordinal.{0}
  | .zero, _ => 0
  | .add p r, _ => raw p+s.bracket (raw r) x
  | .phi q A g, hn => (principalOutput s q A g hn x).1

theorem nameOutput_lt (s : LimitSteps) (x : ℕ) {t : VT} (hn : Normal t) (hl : IsSuccLimit (raw t)) :
    nameOutput s x t hn < raw t := by
  cases t with
  | zero => exact (hl.ne_bot (by simp [raw])).elim
  | phi q A g => exact principalOutput_lt s q A g hn x
  | add p r =>
    change raw p + s.bracket (raw r) x < _
    rw [raw]
    rw [Normal] at hn
    rw [raw,isSuccLimit_add_iff] at hl
    exact (add_lt_add_iff_left _).2 (s.lt _ (hl.resolve_right
      (fun h => (positive hn.2.2.1 hn.2.2.2.1).1.ne' h.1)) x)

theorem nameOutput_local {s u : LimitSteps} (x : ℕ) (t : VT) (hn : Normal t)
    (agree : ∀ v < raw t, s.bracket v x=u.bracket v x) :
    nameOutput s x t hn = nameOutput u x t hn := by
  cases t with
  | zero => rfl
  | add p r => exact congrArg (raw p+·) (agree _ (right_lt hn))
  | phi q A g => exact principalOutput_local q A g hn x agree

private abbrev Descending (a : Ordinal.{0}) := {v : Ordinal.{0} // IsSuccLimit a → v < a}

private def restricted (a : Ordinal.{0}) (ih : ∀ b < a, ℕ → Descending b) : LimitSteps where
  bracket b x := if h : b<a then (ih b h x).1 else 0
  lt b hb x := by
    by_cases h : b<a
    · simpa only [dite_eq_left h] using (ih b h x).2 hb
    · simpa [h] using hb.bot_lt

private def assemble (s : LimitSteps) (a : Ordinal.{0}) (x : ℕ) : Descending a := by
  by_cases h : a < limitOrdinal
  · by_cases hl : IsSuccLimit a
    · have hn := nameAt_spec a h
      exact ⟨nameOutput s x _ hn.1,fun _ => (nameOutput_lt s x hn.1 (by rw [hn.2]; exact hl)).trans_eq hn.2⟩
    · by_cases hs : ∃ b, a=b+1
      · exact ⟨hs.choose,fun h => (hl h).elim⟩
      · exact ⟨0,fun h => (hl h).elim⟩
  · by_cases e : a=limitOrdinal
    · have hh := raw_below (.phi x [] .zero)
      have hb : collapse (weight*x) < limitOrdinal := by simpa [raw_phi,arg,pack,raw] using hh
      exact ⟨collapse (weight*x),fun _ => hb.trans_eq e.symm⟩
    · exact ⟨0,fun ha => ha.bot_lt⟩

private def atOrdinal (a : Ordinal.{0}) : ℕ → Descending a :=
  assemble (restricted a (fun b _ => atOrdinal b)) a
termination_by a

def buchholzSteps : LimitSteps where
  bracket a x := (atOrdinal a x).1
  lt a h x := (atOrdinal a x).2 h

private theorem unfold_step (a : Ordinal.{0}) (x : ℕ) :
    buchholzSteps.bracket a x = (assemble buchholzSteps a x).1 := by
  change (atOrdinal a x).1 = _
  rw [atOrdinal]
  unfold assemble
  by_cases ha : a < limitOrdinal
  · by_cases hl : IsSuccLimit a
    · simp only [dite_eq_left ha,dite_eq_left hl]
      apply nameOutput_local
      intro b hb
      rw [(nameAt_spec a ha).2] at hb
      simp [restricted,hb,buchholzSteps]
    · simp only [dite_eq_left ha,dite_eq_right hl]
  · simp only [dite_eq_right ha]

theorem buchholz_top (x : ℕ) : buchholzSteps.bracket limitOrdinal x = collapse (weight*x) := by
  rw [unfold_step]; simp [assemble]

theorem buchholz_named (a : Ordinal.{0}) (h : a < limitOrdinal) (hl : IsSuccLimit a) (x : ℕ) :
    buchholzSteps.bracket a x = nameOutput buchholzSteps x (nameAt a h) (nameAt_spec a h).1 := by
  rw [unfold_step]; simp [assemble,h,hl]

theorem buchholz_zero (n : ℕ) : buchholzSteps.bracket 0 n=0 := by
  rw [unfold_step]
  have h : (0 : Ordinal.{0}) < limitOrdinal := eps_pos top_epsilon
  have notSucc : ¬ ∃ b : Ordinal.{0}, 0=b+1 := fun ⟨b,e⟩ => (zero_le.trans_lt (lt_add_one b)).ne e
  simp [assemble,h,notSucc]

theorem buchholz_succ {a : Ordinal.{0}} (ha : a+1 < limitOrdinal) (n : ℕ) :
    buchholzSteps.bracket (a+1) n=a := by
  rw [unfold_step]
  have neg : ¬ IsSuccLimit (a+1) := fun h => h.isSuccPrelimit a (covBy_succ a)
  have hs : ∃ b : Ordinal.{0}, a+1=b+1 := ⟨a,rfl⟩
  simp only [assemble,dite_eq_left ha,dite_eq_right neg,dite_eq_left hs]
  exact succ_injective hs.choose_spec.symm

end
end TreeLean.FDW.Codes
