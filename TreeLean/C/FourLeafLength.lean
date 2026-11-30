import TreeLean.C.FiniteLeafRank
import TreeLean.C.ForestCeiling

namespace TreeLean.GapOne.Layers
open C C.OneLabel Ordinal OrdinaryDiagonal

private theorem reserve_clock_succ {k i : ℕ} (u : ℕ → ℕ)
    (h1 : reserve (clock k i) ≤ u 1) (hlarge : 128 ≤ u 3)
    (step : ∀ n, 2^(u n) ≤ u (n+1)) (inc : Monotone u) :
    reserve (clock k (i+1)) ≤ u 5 := by
  let b := clock k i
  have he : growthExponent b ≤ u 1 :=
    (Nat.mul_le_mul_right _ (by decide : 16 ≤ 2^30)).trans h1
  have h2 := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) he).trans (step 1)
  have h3 : nextBound b ≤ u 3 :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2).trans (step 2)
  have hres : reserve (nextBound b) ≤ reserve (u 3) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h3 16) 2)
  exact hres.trans ((reserve_le_exp hlarge).trans ((step 3).trans (inc (by decide : 4 ≤ 5))))

private theorem reserve_at_two (d : ℕ) (hd : 0 < d) :
    reserve (clock 10 2) ≤ fghS canFS (leafIndex d) 6 := by
  have hn : NF omegaIndex := NF_ph.2 ⟨NF_one1, (by rw [repr_one1]; simpa only [levelBase,opow_one] using one_lt_omega0)⟩
  let u := fun n : ℕ => (fghS canFS omegaIndex)^[n] 6
  have hω := repr_omegaIndex.ge
  have inc : Monotone u := canonical_iter_mono (canonical_infl omegaIndex hn) (by decide : 2 ≤ 6)
  have grow (n : ℕ) : 2^(u n) * u n ≤ u (n+1) := by
    rw [show u (n+1) = fghS canFS omegaIndex (u n) from Function.iterate_succ_apply' _ _ _]
    exact canonical_ge_two_of _ hn ((natCast_lt_omega0 2).le.trans hω) _ (by have := inc (Nat.zero_le n); change 6 ≤ u n at this; omega)
  have step (n : ℕ) : 2^(u n) ≤ u (n+1) :=
    (Nat.le_mul_of_pos_right _ (by have := inc (Nat.zero_le n); change 6 ≤ u n at this; omega)).trans (grow n)
  have hres := reserve_clock_succ (k := 10) (i := 1) u (reserve_le_one 10 (by decide) omegaIndex hn hω)
    ((by decide : 128 ≤ 2^6*6).trans ((grow 0).trans (inc (by decide : 1 ≤ 3)))) step inc

  have hsucc : NF omegaIndex.succ := (NF_add_iff ..).2 ⟨rfl,hn,NF_one1,by simp [VT.one],by
    simpa only [show VT.one.lead = VT.one from rfl,repr_one1,repr_omegaIndex] using (one_lt_omega0 : (1 : Ordinal.{0}) < ω).le⟩
  have hidx : omegaIndex.succ.repr ≤ (leafIndex d).repr := by
    rw [VT.succ,repr_add,repr_one1,repr_omegaIndex,leafIndex_repr]
    apply Order.add_one_le_of_lt
    exact (omega_le_of_eps (levelBase_eps 0 0)).trans_lt (lb_lt (by exact_mod_cast hd))
  have hreach := canonical_access omegaIndex.succ hsucc 6 (by decide) (fun t ht h => by
    have hpos := two_le_ts ht (by rintro rfl; simp [repr_zero] at h)
    have hcost : ts omegaIndex.succ = 8 := by norm_num [omegaIndex,ph,ts_phi,ts_succ_eq,ts_one]
    omega) (leafIndex d) (leafIndex_nf d) hidx
  rw [fghS_succ canFS rfl rfl] at hreach
  change (fghS canFS (VT.add omegaIndex VT.one).predT)^[6] 6 ≤ _ at hreach
  rw [predT_add] at hreach
  exact hres.trans ((inc (by decide : 5 ≤ 6)).trans hreach)

/-- Equality of the initial rank with φ₁(d) is allowed. Removing the first
term gives a strict ordinal bound before the controlled length comparison. -/
theorem short_tail_leaf_index (d : ℕ) (hd : 0 < d) {ys : List Tree} {k : ℕ} (hk : k ≤ 12) (hb : BadWL k ys)
    (B : Nm) (e : Tree → C.U) (hw : nameSize B ≤ stepBudget 256 12)
    (ho : FiniteLeaf.rank B ≤ levelBase 1 d) (hs : ∀ t, (e t).size ≤ 128*t.size)
    (hm : ∀ t ∈ ys, mem B (e t)) (hr : ∀ s ∈ ys, ∀ t ∈ ys, le B (e s) (e t) → T.Emb s t) :
    ys.length+12 < (fghS canFS (leafIndex d))^[2] 6 := by
  obtain ⟨l,hlen,hc,hb'⟩ := tail_trace _ FiniteLeaf.rules FiniteLeaf.hasForm hk hb B e hw hs hm hr
  let y := fghS canFS (leafIndex d) 6
  have hy : 14 ≤ y := (by decide : 14 ≤ 2^6*6).trans (canonical_ge_two_of _ (leafIndex_nf d)
    ((natCast_lt_omega0 2).le.trans (by rw [leafIndex_repr]; exact omega_le_of_eps (levelBase_eps 0 _))) 6 (by decide))
  change _ < fghS canFS (leafIndex d) y
  cases l with
  | nil => simp at hlen; have := canonical_infl _ (leafIndex_nf d) y (by omega); change _ < fghS canFS (leafIndex d) y; omega
  | cons u us =>
    have head := hc.1 0 (by simp)
    have sim := simulate_control _ (clock 10) (weakControl_le_clock 10) (fun _ => le_rfl) 2 u head.1
      (head.2.trans (weakControl_le_clock 10 1))
    have hl : us.length ≤ Gf (weakControl 10) 2 u.repr := by
      apply ctrlF_le_Gf
      · constructor
        · intro i hi
          have hh := hc.1 (i+1) (by simp; omega)
          change NF us[i] ∧ ts us[i] ≤ weakControl 10 (1+(i+1)) at hh
          exact ⟨hh.1, by rw [show 2+i = 1+(i+1) by omega]; exact hh.2⟩
        · intro i j hij hj; exact hc.2 (i+1) (j+1) (by omega) (by simp; omega)
      · intro v hv; obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hv
        exact hc.2 0 (i+1) (by omega) (by simp; omega)
    have hlt : u.repr < (leafIndex d).repr := (hb' _ (by simp)).trans_le (leafIndex_repr d ▸ ho)
    have hβ := TreeLean.Mt_two_le hlt
    have hf : ω^(leafIndex d).repr = (leafIndex d).repr := by rw [leafIndex_repr]; exact levelBase_eps 0 _
    rw [repr_Mt (t := (leafIndex d)),three_add_inf (omega_le_of_eps hf).not_gt,hf] at hβ
    have bound := hl.trans (sim.trans ((Gc_mono_right 7 _ 0 hβ).trans (Gc_mono_x 7 0 (reserve_at_two d hd) _)))
    have hlen' : ys.length+12 < y + Gc 7 y 0 (leafIndex d).repr := by
      change us.length ≤ Gc 7 y 0 (leafIndex d).repr at bound
      simp only [List.length_cons] at hlen; omega
    exact hlen'.trans_le (canonical_Gc_le _ (leafIndex_nf d) y (by omega))

theorem short_tail_four {ys : List Tree} {k : ℕ} (hk : k ≤ 5) (hb : BadWL k ys)
    (B : Nm) (e : Tree → C.U) (hw : nameSize B ≤ stepBudget 256 5)
    (ho : FiniteLeaf.rank B ≤ levelBase 1 4) (hs : ∀ t, (e t).size ≤ 128*t.size)
    (hm : ∀ t ∈ ys, mem B (e t)) (hr : ∀ s ∈ ys, ∀ t ∈ ys, le B (e s) (e t) → T.Emb s t) :
    ys.length+5 < fghS canFS innerStepIndex 6 := by
  have h := short_tail_leaf_index 4 (by decide) (by omega) hb B e
    (hw.trans (by decide : stepBudget 256 5 ≤ stepBudget 256 12)) ho hs hm hr
  rw [omega_six_value]
  exact lt_of_le_of_lt (by omega : ys.length+5 ≤ ys.length+12) (h.trans_le
    (canonical_iter_mono (canonical_infl _ four_nf) (by decide : 2 ≤ 6) (by decide : 2 ≤ 6)))

end TreeLean.GapOne.Layers
