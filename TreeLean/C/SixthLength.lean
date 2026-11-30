import TreeLean.C.FourLeafLength

namespace TreeLean.GapOne.Layers
open C C.OneLabel Ordinal OrdinaryDiagonal

private abbrev phaseBudget (x i : ℕ) := budgets ⟨x,x⟩ (fun j => x+j+2) i
private abbrev phaseControl (x i : ℕ) := formBudget (phaseBudget x (i+1)).constructors

private theorem phase_clock (x i : ℕ) : phaseControl x i ≤ clock x (i+1) := by
  have hpow : x + 3 ≤ 2^(x+3) := Nat.lt_two_pow_self.le
  have hprod : x*(x+0+3) ≤ 2^(32*(x+2)) := calc
    _ ≤ 2^(x+3) * 2^(x+3) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2^((x+3)+(x+3)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have inv := budget_invariant_from x ⟨x,x⟩ ⟨(Nat.le_mul_of_pos_right _ (by omega : 0 < x+0+3)).trans hprod,hprod⟩ i
  exact (one_update inv.1 ((Nat.mul_le_mul_left _ (show x+i+2 ≤ x+i+3 by omega)).trans inv.2)).2

private theorem variable_trace (x : ℕ) {ys : List Tree} {k : ℕ} (hk : k ≤ x) (hb : BadWL k ys)
    (B : Nm) (e : Tree → C.U) (hw : nameSize B ≤ x)
    (hs : ∀ t, (e t).size ≤ x*t.size) (hm : ∀ t ∈ ys, mem B (e t))
    (hr : ∀ s ∈ ys, ∀ t ∈ ys, le B (e s) (e t) → T.Emb s t) :
    ∃ l, l.length = ys.length ∧ CtrlF (phaseControl x) 1 l ∧ ∀ u ∈ l, u.repr < FiniteLeaf.rank B := by
  let R := fun i j : Fin ys.length => T.Emb (ys.get i) (ys.get j)
  let sz := fun i : Fin ys.length => (ys.get i).size
  let S : ResidualState R sz [] (phaseBudget x 1) := {
    name := B
    embed := fun i => e (ys.get i)
    weight := by
      change _ ≤ stepBudget x (x*(x+0+2))
      by_cases hx : x = 0
      · subst x; simpa [stepBudget] using hw.trans (by decide : 0 ≤ 1)
      · exact hw.trans (base_le_stepBudget _ _ (Nat.mul_pos (by omega) (by omega)))
    image := fun i => (hs _).trans (Nat.mul_le_mul_right _ (show x ≤ 8*x by omega))
    member := fun i _ => hm _ (List.get_mem _ i)
    reflect := fun i j _ _ => hr _ (List.get_mem _ i) _ (List.get_mem _ j) }
  obtain ⟨l,hl,hctrl,hlt⟩ := controlled_tail_with FiniteLeaf.rank
    (fun S u hu m hm => by obtain ⟨S',_,h⟩ := S.advance_with _ FiniteLeaf.rules u hu m hm; exact ⟨S',h⟩)
    FiniteLeaf.hasForm ⟨x,x⟩ (fun i => x+i+2) (List.finRange ys.length) 1 S (by
      intro i j hij hj; simpa [R] using hb.no_emb i j (by simpa using hj) hij) (by simp [Avoids]) (by
      intro i hi
      have hi' : i < ys.length := by simpa using hi
      have hd := hb.size_le i hi'
      simp [sz]; omega)
  exact ⟨l,by simpa using hl,hctrl,hlt⟩

private theorem variable_reserve {x : ℕ} (hx : 128 ≤ x) :
    reserve (clock x 2) ≤ fghS canFS (leafIndex 3) x := by
  let two := VT.add VT.one VT.one
  have hn : NF two := (NF_add_iff ..).2 ⟨rfl,NF_one1,NF_one1,by simp [VT.one],le_rfl⟩
  have hv : two.repr = 2 := by simp [two,repr_add,repr_one1,one_add_one_eq_two]
  let u := fun i : ℕ => (fghS canFS two)^[i] x
  have inc : Monotone u := canonical_iter_mono (canonical_infl two hn) (by omega : 2 ≤ x)
  have step (i) : 2^(u i) ≤ u (i+1) := by
    have hi : x ≤ u i := inc (Nat.zero_le i)
    have g := canonical_ge_two_of two hn hv.ge (u i) (by omega)
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < u i)).trans (g.trans_eq (Function.iterate_succ_apply' _ _ _).symm)
  have bump (i j) (h : reserve (clock x i) ≤ u j) : reserve (clock x (i+1)) ≤ u (j+3) := by
    have h1 : growthExponent (clock x i) ≤ u j := (Nat.mul_le_mul_right _ (by decide : 16 ≤ 2^30)).trans h
    have h2 := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h1).trans (step j)
    have h3 : nextBound (clock x i) ≤ u (j+2) := (Nat.pow_le_pow_right (by decide) h2).trans (step (j+1))
    have large : 128 ≤ u (j+2) := hx.trans (inc (Nat.zero_le _))
    exact (Nat.mul_le_mul_left (2^30) (Nat.pow_le_pow_left (Nat.add_le_add_right h3 16) 2)).trans
      ((reserve_le_exp large).trans (step (j+2)))
  have h0 : 32*(x+2) ≤ reserve x := by unfold reserve; nlinarith [Nat.zero_le (x*x)]
  have h1 : 32*(x+2) ≤ u 1 := h0.trans ((reserve_le_exp hx).trans (step 0))
  have h2 : clock x 0 ≤ u 2 := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h1).trans (step 1)
  have h3 : reserve (clock x 0) ≤ u 3 :=
    (Nat.mul_le_mul_left (2^30) (Nat.pow_le_pow_left (Nat.add_le_add_right h2 16) 2)).trans
      ((reserve_le_exp (hx.trans (inc (by decide : 0 ≤ 2)))).trans (step 2))
  have bound := bump 1 6 (bump 0 3 h3)
  let three := VT.add VT.one two
  have ht : NF three := (NF_add_iff ..).2 ⟨rfl,NF_one1,hn,by simp [two],le_rfl⟩
  have htval : three.repr = 3 := by simp [three,repr_add,hv,repr_one1]; norm_num
  have htlen : ts three = 6 := by simp [three,two,ts_add,ts_one]
  have lim : (3 : Ordinal.{0}) ≤ (leafIndex 3).repr :=
    (natCast_lt_omega0 3).le.trans (by rw [leafIndex_repr]; exact omega_le_of_eps (levelBase_eps 0 _))
  have reach := canonical_access three ht x (by omega) (fun _ _ _ => by omega)
    (leafIndex 3) (leafIndex_nf 3) (htval ▸ lim)
  rw [fghS_succ canFS rfl rfl] at reach
  exact bound.trans ((inc (by omega : 9 ≤ x)).trans reach)

/-- A name at or below the three-label rank still has a uniform bound when
the offset and initial name size have grown during a preceding run. -/
theorem moving_tail {ys : List Tree} {k x : ℕ} (hx : 128 ≤ x) (hk : k ≤ x) (hb : BadWL k ys)
    (B : Nm) (e : Tree → C.U) (hw : nameSize B ≤ x) (ho : FiniteLeaf.rank B ≤ levelBase 1 3)
    (hs : ∀ t, (e t).size ≤ x*t.size) (hm : ∀ t ∈ ys, mem B (e t))
    (hr : ∀ s ∈ ys, ∀ t ∈ ys, le B (e s) (e t) → T.Emb s t) :
    ys.length+k < (fghS canFS (leafIndex 3))^[2] x := by
  obtain ⟨l,hlen,hc,hb'⟩ := variable_trace x hk hb B e hw hs hm hr
  let y := fghS canFS (leafIndex 3) x
  have grow := canonical_ge_two_of _ (leafIndex_nf 3)
    ((natCast_lt_omega0 2).le.trans (by rw [leafIndex_repr]; exact omega_le_of_eps (levelBase_eps 0 _))) x (by omega)
  have hy : x+2 ≤ y := by
    have h2 : 2 ≤ 2^x := (by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h := (Nat.mul_le_mul_right x h2).trans grow
    change _ ≤ fghS canFS (leafIndex 3) x
    omega
  change _ < fghS canFS (leafIndex 3) y
  cases l with
  | nil => simp at hlen; have := canonical_infl _ (leafIndex_nf 3) y (by omega); change _ < fghS canFS (leafIndex 3) y; omega
  | cons u us =>
    have head := hc.1 0 (by simp)
    have sim := simulate_control _ (clock x) (phase_clock x) (fun _ => le_rfl) 2 u head.1
      (head.2.trans (phase_clock x 1))
    have hl : us.length ≤ Gf (phaseControl x) 2 u.repr := by
      apply ctrlF_le_Gf
      · constructor
        · intro i hi
          have hh := hc.1 (i+1) (by simp; omega)
          change NF us[i] ∧ ts us[i] ≤ phaseControl x (1+(i+1)) at hh
          exact ⟨hh.1, by rw [show 2+i = 1+(i+1) by omega]; exact hh.2⟩
        · intro i j hij hj; exact hc.2 (i+1) (j+1) (by omega) (by simp; omega)
      · intro v hv; obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hv
        exact hc.2 0 (i+1) (by omega) (by simp; omega)
    have hlt : u.repr < (leafIndex 3).repr := (hb' _ (by simp)).trans_le (leafIndex_repr 3 ▸ ho)
    have hβ := TreeLean.Mt_two_le hlt
    have hf : ω^(leafIndex 3).repr = (leafIndex 3).repr := by rw [leafIndex_repr]; exact levelBase_eps 0 _
    rw [repr_Mt (t := (leafIndex 3)),three_add_inf (omega_le_of_eps hf).not_gt,hf] at hβ
    have bound := hl.trans (sim.trans ((Gc_mono_right 7 _ 0 hβ).trans (Gc_mono_x 7 0 (variable_reserve hx) _)))
    have hlen' : ys.length+k < y + Gc 7 y 0 (leafIndex 3).repr := by
      change us.length ≤ Gc 7 y 0 (leafIndex 3).repr at bound
      simp only [List.length_cons] at hlen; omega
    exact hlen'.trans_le (canonical_Gc_le _ (leafIndex_nf 3) y (by omega))

end TreeLean.GapOne.Layers
