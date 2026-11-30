import TreeLean.Proof.PublishedHardyWrittenDigits

/-! Definition 9.4 regularity at the endpoint for unrestricted written terms. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy
noncomputable section

/-- A countable result of the ternary constructor is a sum, unless its
coefficient vanishes. -/
theorem digit_below_big {e c t : Ordinal.{0}} (h : big^e*c+t < big) : e=0 ∨ c=0 := by
  by_contra! hn
  have he : big ≤ big^e := by simpa only [opow_one] using
    (isNormal_opow (one_lt_Omega goodOmega_omegaOne)).monotone (one_le_iff_pos.2 (pos_iff_ne_zero.2 hn.1))
  exact h.not_ge ((he.trans (le_mul_left _ (pos_iff_ne_zero.2 hn.2))).trans le_self_add)

theorem finite_written_bound {rel : Bool} {f : Ordinal.{0} → Ordinal.{0}} (hf : ∀ a, f a < ω → f a ≤ 1)
    (t : Term rel) (h : termValue f t < ω) : termValue f t ≤ (cost t : Ordinal.{0}) := by
  have sum {a b : Ordinal.{0}} {i k : ℕ} (ha : a ≤ i) (hb : b ≤ k) :
      a+b ≤ ((i+k : ℕ) : Ordinal.{0}) := by rw [Nat.cast_add]; exact add_le_add ha hb
  induction t with
  | row en q d flag c _ => rw [row_zero_of_countable _ en q d flag c (h.trans omega0_lt_omegaOne)]; exact zero_le
  | zero => simp [termValue,cost]
  | marker en q flag => exact (hf _ h).trans (by exact_mod_cast (show 1 ≤ cost (.marker en q flag) by change 1 ≤ 2; decide))
  | theta t _ => exact (hf _ h).trans (by exact_mod_cast (show 1 ≤ cost (.theta t) from cost_pos _))
  | add p r ip ir =>
    rw [termValue] at h ⊢
    exact (sum (ip (le_self_add.trans_lt h)) (ir (le_add_self.trans_lt h))).trans
      (by exact_mod_cast (show cost p+cost r ≤ cost (.add p r) by simp [cost]))
  | digit e c t ie ic it =>
    rw [termValue] at h ⊢
    rcases digit_below_big (h.trans omega0_lt_omegaOne) with he|hc
    · rw [he,opow_zero,one_mul] at h ⊢
      exact (sum (ic (le_self_add.trans_lt h)) (it (le_add_self.trans_lt h))).trans
        (by exact_mod_cast (show cost c+cost t ≤ cost (.digit e c t) by simp only [cost]; omega))
    · rw [hc,mul_zero,zero_add] at h ⊢
      exact (it h).trans (by exact_mod_cast (show cost t ≤ cost (.digit e c t) by simp [cost]))

private theorem level_add {a b : Ordinal.{0}} {i k m : ℕ} (ha : a ≤ weight*i) (hb : b < weight*k)
    (hs : i+k ≤ m) : a+b < weight*m := by
  apply ((add_le_add_left ha b).trans_lt ((add_lt_add_iff_left _).2 hb)).trans_le
  rw [← mul_add,← Nat.cast_add]; exact mul_le_mul_right (by exact_mod_cast hs) _

/-- The finite coefficient at Ω^ω is bounded by the length of the expression. -/
theorem written_level_bound {f : Ordinal.{0} → Ordinal.{0}} (small : ∀ a, f a < big)
    (hf : ∀ a, f a < ω → f a ≤ 1) (t : Term) (h : termValue f t < endpoint) :
    termValue f t < weight*(cost t+1 : ℕ) := by
  have hw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
  induction t with
  | marker _ _ _ => contradiction
  | row h _ _ _ _ _ => contradiction
  | zero => exact mul_pos (opow_pos _ (Omega_pos goodOmega_omegaOne)) (by positivity)
  | theta t _ =>
    exact ((small _).trans hw).trans_le (le_mul_left _ (by positivity))
  | add a b ia ib =>
    rw [termValue] at h ⊢
    exact level_add (ia (le_self_add.trans_lt h)).le (ib (le_add_self.trans_lt h)) (by simp only [cost]; omega)
  | digit e c t ie ic it =>
    rw [termValue] at h ⊢
    have ht := it (le_add_self.trans_lt h)
    by_cases hc : termValue f c=0
    · rw [hc,mul_zero,zero_add]
      apply ht.trans_le (mul_le_mul_right _ _)
      exact_mod_cast (show cost t+1 ≤ cost (.digit e c t)+1 by simp only [cost]; omega)
    have hcpos := pos_iff_ne_zero.2 hc
    have hp := le_self_add.trans_lt h
    have he : termValue f e ≤ ω := by
      by_contra! hh
      have hz := (isNormal_opow (one_lt_Omega goodOmega_omegaOne)).monotone (succ_le_iff.2 hh)
      rw [succ_eq_add_one,opow_add_one] at hz
      exact hp.not_ge (((mul_le_mul_right omega0_lt_omegaOne.le weight).trans hz).trans (le_mul_left _ hcpos))
    rcases he.lt_or_eq with he|he
    · obtain ⟨k,hk⟩ := lt_omega0.1 he
      have hc' : termValue f c < endpoint := (le_mul_right _ (opow_pos _ (Omega_pos goodOmega_omegaOne))).trans_lt hp
      have hz := mul_lt_mul_of_pos_left (ic hc') (pow_pos' goodOmega_omegaOne k)
      rw [← mul_assoc,pow_mul_W] at hz
      rw [hk,opow_natCast]
      exact level_add hz.le ht (by simp only [cost]; omega)
    · rw [he] at hp ⊢
      have hc' : termValue f c < ω := (mul_lt_mul_iff_right₀ (opow_pos _ (Omega_pos goodOmega_omegaOne))).1 hp
      exact level_add (mul_le_mul_right (finite_written_bound hf c hc') _) ht (by simp only [cost]; omega)

/-- The norm is attained whenever it is bounded by a natural number. -/
theorem writtenNorm_le_iff {f : Ordinal.{0} → Ordinal.{0}} {b : Ordinal.{0}} {n : ℕ} :
    writtenNorm f b ≤ (n : WithTop ℕ) ↔ ∃ t : Term, termValue f t=b ∧ cost t ≤ n := by
  constructor
  · intro h
    let S : Set (WithTop ℕ) := {k | ∃ t : Term, termValue f t=b ∧ k=(cost t : WithTop ℕ)}
    change sInf S ≤ _ at h
    have hn : S.Nonempty := by
      by_contra! hh
      simp [hh] at h
    obtain ⟨u,hu,he⟩ := (csInf_mem hn : sInf S ∈ S)
    exact ⟨u,hu,by exact_mod_cast he ▸ h⟩
  · rintro ⟨t,rfl,h⟩
    exact (writtenNorm_le f t).trans (by exact_mod_cast h)

private theorem cost_epsilon (t : Term) : ω ^ levelBase (cost t) 0 = levelBase (cost t) 0 := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (cost_pos t).ne'
  rw [hn]; exact levelBase_eps _ _

/-- Short written terms below L are already below the corresponding finite
level. The induction is on cost, since normalization exposes digits which
need not occur as subterms of the original expression. -/
theorem written_below_level {f : Ordinal.{0} → Ordinal.{0}} (small : ∀ a, f a < big)
    (finite : ∀ a, f a < ω → f a ≤ 1)
    (preimage : ∀ a, f a < limitOrdinal → f a ≠ 0 → a < endpoint ∧ f a=collapse a)
    (t : Term) (h : termValue f t < limitOrdinal) : termValue f t < levelBase (cost t) 0 := by
  have ih (u : Term) (hs : cost u < cost t) (hu : termValue f u < limitOrdinal) :
      termValue f u < levelBase (cost t) 0 :=
    (written_below_level small finite preimage u hu).trans_le (levelBase_zero_mono hs.le)
  have addcase {a b : Term} (ha : cost a < cost t) (hb : cost b < cost t)
      (hv : termValue f a+termValue f b < limitOrdinal) :
      termValue f a+termValue f b < levelBase (cost t) 0 :=
    eps_principal (cost_epsilon t) (ih a ha (le_self_add.trans_lt hv)) (ih b hb (le_add_self.trans_lt hv))
  cases t with
  | marker _ _ _ => contradiction
  | row h _ _ _ _ => contradiction
  | zero => exact eps_pos (cost_epsilon _)
  | add a b => exact addcase (by simp [cost]; omega) (by simp [cost]) h
  | digit e c r =>
    rw [termValue] at h ⊢
    rcases digit_below_big (h.trans top_lt_big) with he|hc
    · rw [he,opow_zero,one_mul] at h ⊢
      exact addcase (by simp only [cost]; omega) (by simp only [cost]; omega) h
    · rw [hc,mul_zero,zero_add] at h ⊢
      exact ih _ (by simp only [cost]; omega) h
  | theta p =>
    rw [termValue] at h ⊢
    by_cases hz : f (termValue f p)=0
    · rw [hz]; exact eps_pos (cost_epsilon _)
    obtain ⟨ha,hf⟩ := preimage _ h hz
    have hk : termValue f p < weight*(cost (.theta p) : Ordinal.{0}) := by
      simpa only [cost,Nat.add_comm 1] using written_level_bound small finite p ha
    have he : weight*(cost (.theta p) : Ordinal.{0}) ≤ endpoint := mul_le_mul_right (natCast_lt_omega0 _).le _
    rw [hf,← collapse_level]
    apply (collapse_lt_iff hk he).2
    rw [collapse_level,affordable_epsilon ha.le (cost_epsilon _)]
    intro j
    obtain ⟨u,hu,hs⟩ := written_digit small p j
    have hd := ((collapse_isLeast ha.le).1.2.2.1.2.2.2 j).1
    rw [← hf] at hd
    rw [← hu]
    exact ih u (by simp only [cost]; omega) (hu.trans_lt (hd.trans h))
termination_by cost t

/-- Theorem 9.6 for the endpoint. It quantifies over all closed expressions
in Definition 9.4 and all natural input indices. -/
theorem buchholz_endpoint_regular {b : Ordinal.{0}} (hb : b < limitOrdinal) {n : ℕ}
    (hs : writtenNorm collapse b ≤ (n : WithTop ℕ)) : b ≤ Codes.buchholzSteps.bracket limitOrdinal n := by
  obtain ⟨t,rfl,ht⟩ := writtenNorm_le_iff.1 hs
  rw [Codes.buchholz_top,collapse_level]
  exact (written_below_level collapse_countable (fun _ => collapse_finite)
    (fun _ h hz => ⟨collapse_arg_below h hz,rfl⟩) t hb).le.trans (levelBase_zero_mono ht)

end
end TreeLean.FDW
