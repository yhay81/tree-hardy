import TreeLean.Proof.PublishedHardyTranslation

/-! Simulate an entire controlled descent as checkpoints of the actual Hardy
evaluation. The clock at a checkpoint is allowed to be larger than the nominal
clock. Thus the upper bound needs only FDW Theorem 9.6; neither the Bachmann
property nor monotonicity of any Hardy function is assumed. -/

namespace TreeLean.FDW
open Ordinal Order OrdinaryDiagonal PublishedHardy
noncomputable section

inductive Hits (s : LimitSteps) : Ordinal.{0} → ℕ → Ordinal.{0} → ℕ → Prop
  | refl (a n) : Hits s a n a n
  | succ {a b n m} : Hits s a (n+1) b m → Hits s (a+1) n b m
  | limit {a b n m} (ha : IsSuccLimit a) : Hits s (s.bracket a n) n b m → Hits s a n b m

theorem Hits.trans {s : LimitSteps} {a b c n m k}
    (h : Hits s a n b m) (h' : Hits s b m c k) : Hits s a n c k := by
  induction h with
  | refl => exact h'
  | succ _ ih => exact .succ (ih h')
  | limit ha _ ih => exact .limit ha (ih h')

theorem Hits.same_output {s : LimitSteps} {a b n m} (h : Hits s a n b m) :
    hardy s a n = hardy s b m := by
  induction h with
  | refl => rfl
  | succ _ ih => rw [hardy_succ,ih]
  | limit ha _ ih => rw [hardy_limit s ha,ih]

theorem hit_tail (s : LimitSteps) (a : Ordinal.{0}) (n k : ℕ) :
    Hits s (a+k) n a (n+k) := by
  induction k generalizing n with
  | zero => simp; exact .refl ..
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact .succ (by simpa only [Nat.add_assoc,Nat.add_comm 1 k] using ih (n+1))

/-- The syntax-witness form of regularity. It is enough to test written terms
whose collapses lie on the formalized interval. -/
def LocalRegular (s : LimitSteps) : Prop :=
  ∀ t, localTerm t → ∀ a ≤ limitOrdinal, IsSuccLimit a → denote t < a →
    ∀ n ≥ cost t, denote t ≤ s.bracket a n

theorem hits_term (s : LimitSteps) (reg : LocalRegular s) {t a n} (ht : localTerm t)
    (ha : a ≤ limitOrdinal) (hle : denote t ≤ a) (hn : cost t ≤ n) :
    ∃ m ≥ n, Hits s a n (denote t) m := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero =>
    rw [le_zero_iff.1 hle]; exact ⟨_,le_rfl,.refl ..⟩
  | add_one a ih =>
    rcases hle.lt_or_eq with h | he
    · obtain ⟨m,hm,hh⟩ := ih ((lt_add_one a).le.trans ha) (lt_succ_iff.1 h) (hn.trans (Nat.le_succ _))
      exact ⟨m,(Nat.le_succ _).trans hm,.succ hh⟩
    · rw [he]; exact ⟨_,le_rfl,.refl ..⟩
  | limit a hl ih =>
    rcases hle.lt_or_eq with h | he
    · obtain ⟨m,hm,hh⟩ := ih _ (s.lt a hl n) ((s.lt a hl n).le.trans ha) (reg t ht a ha hl h n hn) hn
      exact ⟨m,hm,.limit hl hh⟩
    · rw [he]; exact ⟨_,le_rfl,.refl ..⟩

/-- A single trajectory visits all named checkpoints in their prescribed order. -/
inductive Visits (s : LimitSteps) : Ordinal.{0} → ℕ → List VT → ℕ → Prop
  | nil (a n) : Visits s a n [] n
  | cons {a n t l m z} : Hits s a n (imageOf t) m → n+32 ≤ m →
      Visits s (imageOf t) m l z → Visits s a n (t::l) z

theorem Visits.output_bound {s : LimitSteps} {a n l z} (h : Visits s a n l z) :
    n+32*l.length ≤ z ∧ z ≤ hardy s a n := by
  induction h with
  | nil => simp [le_hardy]
  | cons h h32 _ ih =>
    rw [h.same_output]
    refine ⟨?_,ih.2⟩
    simp only [List.length_cons,Nat.mul_succ]
    omega

theorem visits_controlled (s : LimitSteps) (reg : LocalRegular s) {x i : ℕ} {l : List VT}
    (h : CtrlFrom 7 x i l) (a : Ordinal.{0}) (hc : a ≤ limitOrdinal)
    (hb : ∀ t ∈ l, imageOf t+32 < a) (n : ℕ) (hn : 32*x+100+32*i ≤ n) :
    ∃ z, Visits s a n l z := by
  induction l generalizing i a n with
  | nil => exact ⟨_,.nil ..⟩
  | cons t l ih =>
    obtain ⟨ht,hs⟩ := h.1 0 (by simp)
    simp only [List.getElem_cons_zero,Nat.add_zero] at ht hs
    let w := Term.add (translate t) (numeral 32)
    have hw : localTerm w := ⟨local_translate t,local_numeral 32⟩
    have he : denote w = imageOf t+32 := by simp [w,denote,imageOf]
    have hcost : cost w ≤ n := by
      simp only [w,cost,cost_numeral]
      have hd := Nat.div_le_self i 7
      rcases cost_translate t ht with ha | rfl
      · omega
      · simp [translate,cost]; omega
    have htop := hb t (by simp)
    obtain ⟨m,hm,hh⟩ := hits_term s reg hw hc (he ▸ htop.le) hcost
    rw [he] at hh
    obtain ⟨htail,hlt⟩ := ctrlFrom_tail h
    obtain ⟨z,hz⟩ := ih htail (imageOf t) (image_below _).le (fun u hu => by
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hu
      exact image_gap (htail.1 j hj).1 ht (hlt _ hu) 32) (m+32) (by omega)
    exact ⟨z,.cons (hh.trans (hit_tail s _ m 32)) (by omega) hz⟩

theorem tree_le_hardy_of_local_regular (s : LimitSteps) (reg : LocalRegular s) :
    ∀ᶠ n in Filter.atTop, treeNumber n ≤ hardy s limitOrdinal (96*n+100) := by
  filter_upwards [extra_sublinear 1, Filter.eventually_ge_atTop 2] with n hex hn
  have h := (treeNumber_le_limitLength hn).trans (limitLength_mono (show 2*n+extra n ≤ 3*n by omega))
  obtain ⟨l,hl,_,he⟩ := Gc_witness 7 (3*n) 0 limitOrdinal
  change treeNumber n ≤ Gc 7 (3*n) 0 limitOrdinal at h
  rw [← he] at h
  obtain ⟨z,v⟩ := visits_controlled s reg hl limitOrdinal le_rfl (fun t _ => by
    have hd (k : ℕ) : imageOf t+(k : Ordinal.{0}) < limitOrdinal := by
      induction k with
      | zero => simpa using image_below t
      | succ k ih => rw [Nat.cast_succ,← add_assoc]; exact Theta.add_one_lt_of_limit (Theta.eps_limit top_epsilon) ih
    exact hd 32) (96*n+100) (by omega)
  have := v.output_bound; omega

end
end TreeLean.FDW
