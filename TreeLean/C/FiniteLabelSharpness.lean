import TreeLean.C.FiniteLabelComparison
import TreeLean.C.ConstantOffset

/-!
# The slope of the residual upper bound is exact at every label count

Fix `k+1` labels. The first cap `cap k (N+2)` has norm `(k+3)(N+5)`. Below
`levelBase (k+1) 0`, every normal form of smaller norm lies strictly below
that cap, so a slope-one-seventh descent that starts with such an input stays
below the cap. The residual control dominates its norms. Hence the residual
upper bound strictly exceeds the Hardy function at every input below the
norm of the cap. With the upper estimate in `FiniteLabelComparison`, the
leading coefficient `k+3` of the Hardy input for the residual bound, that is,
`q+2` for `q` labels, is exact.

For the maximum length itself only the lower comparison at `⌊N/7⌋` is known.
Two more units of norm always buy one more step, so every input sufficient for
the maximum is at least `⌊N/7⌋-1`.
-/

namespace TreeLean.C.FiniteLabel
open Ordinal

noncomputable section

/-- Below the next level, reaching the level-`k` cap of arity `d+1` needs at
least the norm `(k+3)(d+3)` of the cap itself. -/
theorem below_cap_of_norm_lt (k d : ℕ) (t : VT) (ht : NF t)
    (hS : t.repr < levelBase (k+1) 0) (h : ts t < (k+3)*(d+3)) :
    t.repr < (cap k d).repr := by
  induction t using VT.ind with
  | hz => rw [repr_zero]; exact cap_pos _ _
  | ha p r ihp ihr =>
    obtain ⟨_,hp,hr,_,_⟩ := (NF_add_iff ..).1 ht
    rw [ts_add] at h
    rw [repr_add] at hS ⊢
    have hp' := ihp hp ((le_add_right le_rfl).trans_lt hS) (by omega)
    have hr' := ihr hr ((le_add_left le_rfl).trans_lt hS) (by omega)
    rw [← cap_fix k d] at hp' hr' ⊢
    exact isPrincipal_add_omega0_opow _ hp' hr'
  | hp l A g ihA ihg =>
    have hl := ((levOK_phi_iff k l A g).1 (levOK_of_repr_lt k _ ht hS)).1
    obtain ⟨ha,hg,hgv,hhead⟩ := (NF_phi_iff ..).1 ht
    rw [ts_phi] at h
    have hA : ∀ v ∈ A.map VT.repr, v < (cap k d).repr := by
      intro v hv
      obtain ⟨a,hm,rfl⟩ := List.mem_map.1 hv
      have := le_sum_of_mem (List.mem_map_of_mem (f := ts) hm)
      exact ihA a hm (ha a hm).1 ((ha a hm).2.trans hS) (by nlinarith)
    have hG : g.repr < (cap k d).repr := ihg hg (hgv.trans hS) (by nlinarith)
    rw [repr_phi]
    rcases hl.lt_or_eq with hlt | rfl
    · exact Phi_lt_of_fp _ (nf_levelBase l) (by rw [cap_repr]; exact lift_fix_Phi hlt _ _ _) hA hG
    · apply phi_lt_cap _ _ hA hG
      rw [List.length_map]
      cases A with
      | nil => simp
      | cons a as =>
        have hn : a ≠ VT.zero := by simpa using hhead
        have h2 := two_le_ts a (NF_ne_zero_isZ (ha a (by simp)).1 hn)
        simp only [List.length_cons,List.map_cons,List.sum_cons] at h ⊢
        by_contra! hc
        have := Nat.mul_le_mul (show d+3 ≤ as.length+1+2 by omega)
          (show l+3 ≤ 1+l+(ts a+(as.map ts).sum)+ts g by omega)
        rw [Nat.mul_comm (d+3)] at this
        omega

/-- The residual upper bound strictly exceeds the Hardy function at every
input below the norm `(k+3)(N+5)` of its first cap. -/
theorem hardy_lt_residualUpper (k N x : ℕ) (hx : x < (k+3)*(N+5)) :
    hardy k x < residualUpper k N := by
  obtain ⟨l,hc,hs,he⟩ := Gc_witness 7 x 0 (levelBase (k+1) 0)
  have hlow : ∀ u ∈ l, u.repr < (cap k (N+2)).repr := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hu
    have h0 : 0 < l.length := by omega
    have hfirst : l[0].repr < (cap k (N+2)).repr := by
      have h1 := hc.1 0 h0
      apply below_cap_of_norm_lt k (N+2) _ h1.1 (hs _ (List.getElem_mem h0))
      have := h1.2
      simp only [Nat.zero_div, Nat.add_zero] at this
      rw [show N+2+3 = N+5 by omega]
      omega
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hfirst
    · exact (hc.2 0 j hjpos hj).trans hfirst
  have hctrl : CtrlF (OneLabel.weakControl (clockInput k N)) 0 l := by
    refine ⟨fun j hj => ⟨(hc.1 j hj).1, ?_⟩, hc.2⟩
    have h1 := (hc.1 j hj).2
    have h2 := OneLabel.weakControl_floor (clockInput k N) (0+j)
    have h3 : (k+3)*(N+5) ≤ 8*clockInput k N := by unfold clockInput; nlinarith
    have h4 : (0+j)/7 ≤ 0+j := Nat.div_le_self _ _
    omega
  have := ctrlF_le_Gf l _ 0 _ hctrl hlow
  unfold hardy residualUpper
  omega

/-- Every Hardy input sufficient for the residual upper bound is at least the
norm of its first cap, pointwise in `N`. -/
theorem residual_input_lower {k N y : ℕ} (h : residualUpper k N ≤ hardy k y) :
    (k+3)*(N+5) ≤ y := by
  by_contra! hy
  have := hardy_lt_residualUpper k N y hy
  omega

/-- No slope `p/s < k+3`, even with a sublinear correction `g`, suffices for
the residual upper bound. Sublinearity is stated as `m·g(N) ≤ N` eventually,
for every `m`. -/
theorem residual_slope_exact {k p s : ℕ} (hs : 0 < s) (hps : p < (k+3)*s) {g : ℕ → ℕ}
    (hg : ∀ m, ∃ M, ∀ N ≥ M, m * g N ≤ N) :
    ∃ M, ∀ N ≥ M, hardy k (p*N/s + g N) < residualUpper k N := by
  obtain ⟨M,hM⟩ := hg (2*s)
  refine ⟨M,fun N hN => hardy_lt_residualUpper k N _ ?_⟩
  have hgN := hM N hN
  have hdiv : s*(p*N/s) ≤ p*N := Nat.mul_div_le (p*N) s
  have hp : (p+1)*N ≤ (k+3)*s*N := Nat.mul_le_mul_right N hps
  -- multiply the target inequality by `2s`
  have key : 2*s*(p*N/s + g N) < 2*s*((k+3)*(N+5)) := by
    have e1 : 2*s*(p*N/s + g N) = 2*(s*(p*N/s)) + 2*s*g N := by ring
    have e2 : 2*s*((k+3)*(N+5)) = 2*((k+3)*s*N) + 10*(k+3)*s := by ring
    rw [e1,e2]
    have : 0 < 10*(k+3)*s := by positivity
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left key

/-- Two more norm units buy one more step: put the successor of the first
term in front of a maximal descent. -/
theorem hardy_add_two (k x : ℕ) : hardy k x < hardy k (x+2) := by
  obtain ⟨l,hc,hs,he⟩ := Gc_witness 7 x 0 (levelBase (k+1) 0)
  have hS : levelBase (k+1) 0 ≠ 0 := (nf_levelBase (k+1)).2.ne'
  cases l with
  | nil =>
    -- the zero term alone is a descent of length one
    have hpos : 1 ≤ hardy k (x+2) := by
      have := Gc_ge_of_ctrlFrom (c := 7) (x := x+2) (i := 0) (β := levelBase (k+1) 0)
        (l := [VT.zero]) ⟨fun j hj => by
          simp only [List.length_singleton, Nat.lt_one_iff] at hj
          subst hj
          exact ⟨NF_zero, by simp [ts]⟩,
          fun j m hjm hm => by simp at hm; omega⟩
          (by simpa [repr_zero] using (nf_levelBase (k+1)).2)
      unfold hardy; simpa using this
    unfold hardy at *
    simp at he
    omega
  | cons u l =>
    obtain ⟨hu,hun⟩ := hc.1 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.zero_div, Nat.add_zero] at hun
    obtain ⟨v,hv,hve,hvn⟩ := HasForm.succ (show HasForm u.repr x from ⟨u,hu,rfl,hun⟩)
    have huS : u.repr < levelBase (k+1) 0 := hs u (by simp)
    have hvS : v.repr < levelBase (k+1) 0 := by
      rw [hve]; exact succ_lt_fix (levelBase_eps k 0) huS
    have hl : CtrlFrom 7 (x+2) 0 (v :: u :: l) := by
      refine ⟨fun j hj => ?_, fun i j hij hj => ?_⟩
      · cases j with
        | zero => exact ⟨hv, by simpa using hvn⟩
        | succ j =>
          have := hc.1 j (by simpa using hj)
          simp only [List.getElem_cons_succ]
          refine ⟨this.1, this.2.trans ?_⟩
          have : (0+j)/7 ≤ (0+(j+1))/7 := Nat.div_le_div_right (by omega)
          omega
      · cases j with
        | zero => omega
        | succ j =>
          simp only [List.getElem_cons_succ]
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, hve]
            rcases Nat.eq_zero_or_pos j with rfl | hj0
            · simp
            · have := hc.2 0 j hj0 (by simpa using hj)
              simp only [List.getElem_cons_zero] at this
              exact this.trans (lt_add_one _)
          | succ i =>
            simp only [List.getElem_cons_succ]
            exact hc.2 i j (by omega) (by simpa using hj)
    have hb : ∀ w ∈ v :: u :: l, w.repr < levelBase (k+1) 0 := by
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hvS
      · exact hs w hw
    have := Gc_ge_of_ctrlFrom hl hb
    unfold hardy
    simp only [List.length_cons] at this he
    omega

theorem hardy_mono {k x y : ℕ} (h : x ≤ y) : hardy k x ≤ hardy k y :=
  Gc_mono_x 7 0 h _

/-- Every Hardy input sufficient for the actual maximum is at least
`⌊N/7⌋-1`, pointwise in `N`. -/
theorem maximum_input_lower {k N m y : ℕ} (hm : IsMaximum k N m) (h : m ≤ hardy k y) :
    N/7 ≤ y+1 := by
  obtain ⟨m',hm',hlo,_⟩ := maximum_le_residualUpper k N
  have heq : m = m' := hm.unique hm'
  by_contra! hy
  have h1 := hardy_add_two k y
  have h2 := hardy_mono (k := k) (show y+2 ≤ N/7 by omega)
  omega

end
end TreeLean.C.FiniteLabel
