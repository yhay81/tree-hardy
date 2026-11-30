import TreeLean.C.LayerResidual

namespace TreeLean.GapOne.Layers
open C Ordinal OrdinaryDiagonal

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

end TreeLean.GapOne.Layers
