import TreeLean.Proof.PublishedHardyOrder

/-! Endpoint comparison using the explicit reverse translation. Successors
preserve a size budget; the only remaining size premise concerns limit
brackets on hereditary Ω-polynomials. No bound on the total runtime occurs. -/

namespace TreeLean.FDW.Codes
open Ordinal Order Theta OrdinaryDiagonal
noncomputable section

private def names (t : VT) (a : Ordinal.{0}) := Normal t ∧ raw t = a

private def boundedName (a : Ordinal.{0}) (k : ℕ) := ∃ t : VT, names t a ∧ sizeOf t ≤ k

open Classical in
private def chosen (a : Ordinal.{0}) : VT :=
  if h : ∃ k, boundedName a k then (Nat.find_spec h).choose else .zero

private theorem chosen_spec {a : Ordinal.{0}} {k : ℕ} (h : boundedName a k) :
    names (chosen a) a ∧ sizeOf (chosen a) ≤ k := by
  classical
  have he : ∃ k, boundedName a k := ⟨_,h⟩
  simpa only [chosen,dite_eq_left he] using
    And.intro (Nat.find_spec he).choose_spec.1 ((Nat.find_spec he).choose_spec.2.trans (Nat.find_min' he h))

/-- Removing a successor from a normal public name does not increase its size
or its leading principal. This includes the case where its entire last summand disappears. -/
theorem pred_name (t : VT) (ht : Normal t) {a : Ordinal.{0}} (he : raw t = a+1) :
    ∃ v, Normal v ∧ raw v = a ∧ sizeOf v ≤ sizeOf t ∧ raw v.lead ≤ raw t.lead := by
  induction t using VT.ind generalizing a with
  | hz =>
    rw [raw] at he; exact ((lt_add_of_pos_right a zero_lt_one).not_ge (he ▸ zero_le)).elim
  | hp q A g _ _ =>
    obtain ⟨z,hz⟩ := (raw_candidate q A g).2.1
    have hzero : z = 0 := by
      by_contra hn
      have h := isSuccLimit_opow_left isSuccLimit_omega0 hn
      rw [← hz,he,← succ_eq_add_one] at h
      exact not_isSuccLimit_succ a h
    rw [hzero,opow_zero] at hz
    have ha : a=0 := succ_injective (by simpa only [succ_eq_add_one,zero_add] using he.symm.trans hz : succ a=succ 0)
    subst a
    exact ⟨.zero,by rw [Normal]; trivial,by rw [raw],(size_zero_lt ..).le,by simp [VT.lead,raw]⟩
  | ha p r _ ihr =>
    rw [Normal] at ht
    have hrp := (positive ht.2.2.1 ht.2.2.2.1).1
    rw [raw] at he
    rcases zero_or_succ_or_isSuccLimit (raw r) with h | ⟨b,h⟩ | h
    · exact (hrp.ne' h).elim
    · have hb : raw r = b+1 := h.symm
      have ha : raw p+b=a := succ_injective (by simpa only [succ_eq_add_one,add_assoc,← hb] using he)
      obtain ⟨u,hu,hv,hs,hhead⟩ := ihr ht.2.2.1 hb
      by_cases hz : u = .zero
      · subst u; rw [raw] at hv
        have hp : p.lead = p := by cases p <;> simp_all [VT.isPhi,VT.lead]
        exact ⟨p,ht.2.1,by simpa only [← hv,add_zero] using ha,
          by simp only [VT.add.sizeOf_spec]; omega,by rw [VT.lead,hp]⟩
      · refine ⟨.add p u,?_,by rw [raw,hv,ha],by simp only [VT.add.sizeOf_spec]; omega,le_rfl⟩
        rw [Normal]
        exact ⟨ht.1,ht.2.1,hu,hz,hhead.trans ht.2.2.2.2⟩
    · have hl := isSuccLimit_add (raw p) h
      rw [he,← succ_eq_add_one] at hl; exact (not_isSuccLimit_succ a hl).elim

/-- A local statement only about one limit step, independent of elapsed time. -/
def LimitNameBound (s : LimitSteps) (step : ℕ → ℕ → ℕ) : Prop :=
  ∀ t : VT, Normal t → IsSuccLimit (raw t) → ∀ x, ∃ u : VT, Normal u ∧
    raw u = s.bracket (raw t) x ∧ sizeOf u ≤ step (sizeOf t) x

private theorem trace_names (s : LimitSteps) (U : ℕ → ℕ) (mu : Monotone U)
    (step : ℕ → ℕ → ℕ) (mt : ∀ {i j x y}, i ≤ j → x ≤ y → step i x ≤ step j y)
    (hnorm : LimitNameBound s step) (hstep : ∀ k, step (U k) k ≤ U (k+1))
    (a : Ordinal.{0}) (x k : ℕ) (hx : x ≤ k) (ha : boundedName a (U k)) :
    ∀ j (hj : j < (states s a x).length), boundedName (states s a x)[j] (U (k+j)) := by
  induction a using Ordinal.limitRecOn generalizing x k with
  | zero => simp [states]
  | add_one a ih =>
    obtain ⟨t,⟨ht,he⟩,hs⟩ := ha
    obtain ⟨u,hu,hur,hus,_⟩ := pred_name t ht he
    simp only [states,limitRecOn_add_one] at *
    rintro (_ | j) hj
    · exact ⟨t,⟨ht,he⟩,hs⟩
    · simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using
        ih (x+1) (k+1) (by omega) ⟨u,⟨hu,hur⟩,hus.trans (hs.trans (mu (Nat.le_succ _)))⟩ j
          (Nat.lt_of_succ_lt_succ hj)
  | limit a hl ih =>
    obtain ⟨t,⟨ht,he⟩,hs⟩ := ha
    obtain ⟨u,hu,hur,hus⟩ := hnorm t ht (he ▸ hl) x
    rw [he] at hur
    simp only [states,limitRecOn_limit _ _ _ _ hl] at *
    rintro (_ | j) hj
    · exact ⟨t,⟨ht,he⟩,hs⟩
    · simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using
        ih _ (s.lt _ hl x) x (k+1) (by omega) ⟨u,⟨hu,hur⟩,hus.trans ((mt hs hx).trans (hstep k))⟩ j
          (Nat.lt_of_succ_lt_succ hj)

private def levelName (n : ℕ) := VT.phi n [] .zero

private theorem level_named (n : ℕ) : names (levelName n) (collapse (weight*n)) := by
  refine ⟨by simp [levelName,Normal],?_⟩
  simp [levelName,raw_phi,arg,pack,raw]

/-- Explicit size bound used at position k of a finite-level run. -/
def levelBudget (step : ℕ → ℕ → ℕ) := runBudget (fun n => n+5) step

theorem level_names_at_budget (s : LimitSteps) (step : ℕ → ℕ → ℕ)
    (mt : ∀ {i j x y}, i ≤ j → x ≤ y → step i x ≤ step j y) (hnorm : LimitNameBound s step) :
    ∃ name : Ordinal.{0} → VT, ∀ n : ℕ, let xs := states s (collapse (weight*n)) n
      ∀ j (hj : j < xs.length), Normal (name xs[j]) ∧ raw (name xs[j]) = xs[j] ∧
        sizeOf (name xs[j]) ≤ levelBudget step (n+j) := by
  let seed (n : ℕ) := n+5
  let U := runBudget seed step
  have hu : Monotone U := runBudget_mono seed step
  refine ⟨chosen,fun n => ?_⟩
  let b := collapse (weight*n)
  have hseed : seed n ≤ U n := by cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left ..
  have hinit : boundedName b (U n) := ⟨levelName n,level_named n,le_trans (by simp [seed,levelName]; omega) hseed⟩
  have hall := trace_names s U hu step mt hnorm (fun _ => (le_max_right ..).trans (le_max_right ..))
    b n n le_rfl hinit
  dsimp only
  intro j hj
  obtain ⟨⟨hn,he⟩,hs⟩ := chosen_spec (hall j hj)
  exact ⟨hn,he,hs⟩

/-- The same normal-name size tracking starting from any ordinal with a bounded normal name. -/
theorem names_from_budget (s : LimitSteps) (step : ℕ → ℕ → ℕ)
    (mt : ∀ {i j x y}, i ≤ j → x ≤ y → step i x ≤ step j y) (hnorm : LimitNameBound s step) :
    ∃ name : Ordinal.{0} → VT, ∀ (a : Ordinal.{0}) (t : VT) (x k : ℕ),
      Normal t → raw t = a → x ≤ k → sizeOf t ≤ k + 5 →
      let xs := states s a x
      ∀ j (hj : j < xs.length), Normal (name xs[j]) ∧ raw (name xs[j]) = xs[j] ∧
        sizeOf (name xs[j]) ≤ levelBudget step (k + j) := by
  let seed (n : ℕ) := n + 5
  let U := runBudget seed step
  have hu : Monotone U := runBudget_mono seed step
  refine ⟨chosen, fun a t x k ht he hx hs => ?_⟩
  have hseed : seed k ≤ U k := by cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left ..
  have hinit : boundedName a (U k) := ⟨t, ⟨ht, he⟩, hs.trans hseed⟩
  have hall := trace_names s U hu step mt hnorm (fun _ => (le_max_right ..).trans (le_max_right ..))
    a x k hx hinit
  dsimp only
  intro j hj
  obtain ⟨⟨hn, hr⟩, hsz⟩ := chosen_spec (hall j hj)
  exact ⟨hn, hr, hsz⟩

end
end TreeLean.FDW.Codes
