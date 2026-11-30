import TreeLean.C.LayerResidual

namespace TreeLean.GapOne.Layers
open C Ordinal OrdinaryDiagonal

theorem target_nf : NF target := by
  have h := (canFS_spec (C.FiniteLabel.cap_pos 1 0) 7).1
  rw [small_shift_five_targets.1] at h
  exact ((NF_add_iff ..).1 h).2.1

theorem reserve_le_one (W : ℕ) (hW : W ≤ 10) (q : VT) (hn : NF q) (hω : ω ≤ q.repr) :
    OneLabel.reserve (OneLabel.clock W 1) ≤ fghS canFS q 6 := by
  let B := OneLabel.clock W 0
  let two := VT.add VT.one VT.one
  have hn₂ : NF two := (NF_add_iff ..).2 ⟨rfl,NF_one1,NF_one1,by simp [VT.one],le_rfl⟩
  have he₂ : two.repr = 2 := by simp [two,repr_add,repr_one1,one_add_one_eq_two]
  let f := fghS canFS two
  let u := fun i : ℕ => f^[i] 6
  have inc : Monotone u := canonical_iter_mono (canonical_infl two hn₂) (by decide : 2 ≤ 6)
  have base (i : ℕ) : 6 ≤ u i := inc (Nat.zero_le i)
  have grow (i : ℕ) : 2^(u i) * u i ≤ u (i+1) := by
    rw [show u (i+1) = f (u i) from Function.iterate_succ_apply' f i 6]
    exact canonical_ge_two_of two hn₂ he₂.ge (u i) (by have := base i; omega)
  have step (i : ℕ) : 2^(u i) ≤ u (i+1) :=
    (Nat.le_mul_of_pos_right _ (by have := base i; omega)).trans (grow i)
  have large (i : ℕ) (hi : 1 ≤ i) : 128 ≤ u i :=
    (by decide : 128 ≤ 2^6*6).trans ((grow 0).trans (inc hi))
  have hseed : B ≤ u 2 := calc
    2^(32*(W+2)) ≤ 2^(u 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ((by omega : 32*(W+2) ≤ 2^6*6).trans (grow 0))
    _ ≤ _ := step 1
  have hcost : OneLabel.growthExponent B ≤ OneLabel.reserve (u 2) :=
    Nat.mul_le_mul (by decide : 16 ≤ 2^30) (Nat.pow_le_pow_left (Nat.add_le_add_right hseed 16) 2)
  have h3 := hcost.trans ((reserve_le_exp (large 2 (by decide))).trans (step 2))
  have h4 := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h3).trans (step 3)
  have h5 : OneLabel.clock W 1 ≤ u 5 :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h4).trans (step 4)
  have hres : OneLabel.reserve (OneLabel.clock W 1) ≤ OneLabel.reserve (u 5) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h5 16) 2)
  exact hres.trans ((reserve_le_exp (large 5 (by decide))).trans ((step 5).trans (finite_two_six_le q hn hω)))

/-- Start a controlled descent at the receiving name, using any measure
certified for the residual constructions and the notation budget. -/
theorem tail_trace (v : Nm → Ordinal.{0}) (rules : ResidualRules (fun X Y => v X < v Y))
    (form : ∀ b Y, OneLabel.nameSize Y ≤ b → HasForm (v Y) (formBudget b))
    {ys : List Tree} {k : ℕ} (hk : k ≤ 12) (hb : BadWL k ys)
    (B : Nm) (e : Tree → C.U) (hw : OneLabel.nameSize B ≤ stepBudget 256 12)
    (hs : ∀ t, (e t).size ≤ 128*t.size) (hm : ∀ t ∈ ys, mem B (e t))
    (hr : ∀ s ∈ ys, ∀ t ∈ ys, le B (e s) (e t) → T.Emb s t) :
    ∃ l, l.length = ys.length ∧ CtrlF (OneLabel.weakControl 10) 1 l ∧ ∀ u ∈ l, u.repr < v B := by
  let R := fun i j : Fin ys.length => T.Emb (ys.get i) (ys.get j)
  let sz := fun i : Fin ys.length => (ys.get i).size
  have floor : stepBudget 256 12 ≤ (OneLabel.weakBudget 10 1).constructors := by
    let K := 2^(26*11-20)
    have hK : stepBudget 256 12 ≤ K*K := by decide
    change _ ≤ stepBudget K (191+1)
    rw [stepBudget]
    exact hK.trans (Nat.mul_le_mul (by nlinarith [Nat.le_self_pow (by omega : 3 ≠ 0) (K+191+4)]) (by omega))
  let S : ResidualState R sz [] (OneLabel.weakBudget 10 1) := {
    name := B
    embed := fun i => e (ys.get i)
    weight := hw.trans floor
    image := fun i => hs _
    member := fun i _ => hm _ (List.get_mem _ i)
    reflect := fun i j _ _ => hr _ (List.get_mem _ i) _ (List.get_mem _ j) }
  obtain ⟨l,hl,hctrl,hlt⟩ := controlled_tail_with v
    (fun S u hu m hm => by obtain ⟨S',_,h⟩ := S.advance_with _ rules u hu m hm; exact ⟨S',h⟩) form (OneLabel.firstBudget 11)
    (fun i => 10+i+2) (List.finRange ys.length) 1 S (by
      intro i j hij hj
      simpa [R] using hb.no_emb i j (by simpa using hj) hij) (by simp [Avoids]) (by
      intro i hi
      have hi' : i < ys.length := by simpa using hi
      have hd := hb.size_le i hi'
      simp [sz]; omega)
  exact ⟨l,by simpa using hl,hctrl,hlt⟩

/-- Two iterations at any epsilon index bounding the residual pay for its controlled length. -/
theorem short_tail_two (q : VT) (hn : NF q) (hfix : ω^q.repr = q.repr) {ys : List Tree} {k : ℕ} (hk : k ≤ 5) (hb : BadWL k ys)
    (B : Nm) (e : Tree → C.U) (hw : OneLabel.nameSize B ≤ stepBudget 256 5)
    (ho : o B < q.repr) (hs : ∀ t, (e t).size ≤ 128*t.size)
    (hm : ∀ t ∈ ys, mem B (e t)) (hr : ∀ s ∈ ys, ∀ t ∈ ys, le B (e s) (e t) → T.Emb s t) :
    ys.length + 5 < (fghS canFS q)^[2] 6 := by
  let R := fun i j : Fin ys.length => T.Emb (ys.get i) (ys.get j)
  let sz := fun i : Fin ys.length => (ys.get i).size
  have budgetFloor (W : ℕ) : 2^(26*(W+1)-20) ≤ (OneLabel.weakBudget W 1).constructors := by
    change _ ≤ stepBudget (2^(26*(W+1)-20)) (16*(W+0+2))
    exact base_le_stepBudget _ _ (by omega)
  let S : ResidualState R sz [] (OneLabel.weakBudget 8 1) := {
    name := B
    embed := fun i => e (ys.get i)
    weight := hw.trans ((by decide : stepBudget 256 5 ≤ 2^(26*(8+1)-20)).trans (budgetFloor 8))
    image := fun i => hs _
    member := fun i _ => hm _ (List.get_mem _ i)
    reflect := fun i j _ _ => hr _ (List.get_mem _ i) _ (List.get_mem _ j) }
  obtain ⟨l,hl,hctrl,hlt⟩ := controlled_tail (OneLabel.firstBudget 9)
    (fun i => 8+i+2) (List.finRange ys.length) 1 S (by
      intro i j hij hj
      simpa [R] using hb.no_emb i j (by simpa using hj) hij) (by simp [Avoids]) (by
      intro i hi
      have hi' : i < ys.length := by simpa using hi
      have hd := hb.size_le i hi'
      simp [sz]; omega)
  have hlen := (Gf_eq_max (OneLabel.weakControl 8) 1 (o B)).2 l hctrl hlt
  simp only [List.length_finRange] at hl
  obtain ⟨u,hu,hval,hsize⟩ := S.normalForm
  have sim := OneLabel.simulate_control _ (OneLabel.clock 8) (OneLabel.weakControl_le_clock 8)
    (fun _ => le_rfl) 1 u hu (hsize.trans (OneLabel.weakControl_le_clock 8 0))
  change u.repr = o B at hval
  have hβ := TreeLean.Mt_two_le (hval.trans_lt ho)
  have hω : ω ≤ q.repr := (left_le_opow _ ((opow_pos _ omega0_pos).trans_eq hfix)).trans_eq hfix
  rw [repr_Mt (t := q),three_add_inf hω.not_gt,hfix] at hβ
  let y := fghS canFS q 6
  have hy : 6 ≤ y := Nat.le_of_lt (canonical_infl q hn 6 (by decide))
  have lower := (Gc_mono_right 7 _ 0 hβ).trans (Gc_mono_x 7 0 (reserve_le_one 8 (by decide) q hn hω) q.repr)
  rw [← hval] at hlen
  have ht : ys.length + 5 < y + Gc 7 y 0 q.repr := by
    have h : l.length ≤ Gc 7 y 0 q.repr := hlen.trans (sim.trans lower)
    omega
  rw [Function.iterate_succ_apply']
  exact ht.trans_le (canonical_Gc_le _ hn y (by omega))

theorem short_tail_iterates (q : VT) (hn : NF q) (hfix : ω^q.repr = q.repr) {ys : List Tree} {k : ℕ} (hk : k ≤ 4) (hb : BadWL k ys)
    (B : Nm) (e : Tree → C.U) (hw : OneLabel.nameSize B ≤ stepBudget 256 4)
    (ho : o B < q.repr) (hs : ∀ t, (e t).size ≤ 32*t.size)
    (hm : ∀ t ∈ ys, mem B (e t)) (hr : ∀ s ∈ ys, ∀ t ∈ ys, le B (e s) (e t) → T.Emb s t) :
    ys.length + 5 < (fghS canFS q)^[6] 6 :=
  (short_tail_two q hn hfix (by omega) hb B e (hw.trans (by decide)) ho
    (fun t => (hs t).trans (Nat.mul_le_mul_right _ (by decide : 32 ≤ 128))) hm hr).trans_le
    (canonical_iter_mono (canonical_infl q hn) (by decide : 2 ≤ 6) (by decide : 2 ≤ 6))

/-- The earlier bound when the residual is only known to lie below the outer index. -/
theorem short_tail_at_six {ys : List Tree} {k : ℕ} (hk : k ≤ 4) (hb : BadWL k ys)
    (B : Nm) (e : Tree → C.U) (hw : OneLabel.nameSize B ≤ stepBudget 256 4)
    (ho : o B < ceiling) (hs : ∀ t, (e t).size ≤ 32*t.size)
    (hm : ∀ t ∈ ys, mem B (e t)) (hr : ∀ s ∈ ys, ∀ t ∈ ys, le B (e s) (e t) → T.Emb s t) :
    ys.length + 5 < fghS canFS (levelIndex 2) 6 := by
  rw [two_input_six_value]
  exact short_tail_iterates target target_nf (by rw [repr_ph]; exact levelBase_eps 0 _) hk hb B e hw
    (ho.trans_eq ceiling_eq) hs hm hr

/-- The corresponding bound at input seven. -/
theorem short_tail {ys : List Tree} {k : ℕ} (hk : k ≤ 4) (hb : BadWL k ys)
    (B : Nm) (e : Tree → C.U) (hw : OneLabel.nameSize B ≤ stepBudget 256 4)
    (ho : o B < ceiling) (hs : ∀ t, (e t).size ≤ 32*t.size)
    (hm : ∀ t ∈ ys, mem B (e t)) (hr : ∀ s ∈ ys, ∀ t ∈ ys, le B (e s) (e t) → T.Emb s t) :
    ys.length + 5 < fghS canFS (levelIndex 2) 7 :=
  (short_tail_at_six hk hb B e hw ho hs hm hr).trans_le
    (canonical_input_mono _ (levelIndex_nf 2) (by decide : 2 ≤ 6) (by decide : 6 ≤ 7))

end TreeLean.GapOne.Layers
