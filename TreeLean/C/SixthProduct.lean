import TreeLean.C.SixthSplit

namespace TreeLean.GapOne.Layers
open C C.OneLabel Ordinal OrdinaryDiagonal

/-- A disjoint sum of one small order and a product. The two product
coordinates jointly reflect embedding. -/
structure PairCover (xs : List Tree) (x : ℕ) where
  H : Nm
  L : Nm
  S : Nm
  pair : Tree → Prop
  hi : Tree → C.U
  lo : Tree → C.U
  single : Tree → C.U
  widths : nameSize H ≤ x ∧ nameSize L ≤ x ∧ nameSize S ≤ x
  cost : ∀ t, (hi t).size ≤ x*t.size ∧ (lo t).size ≤ x*t.size ∧ (single t).size ≤ x*t.size
  pair_mem : ∀ t ∈ xs, pair t → mem H (hi t) ∧ mem L (lo t)
  single_mem : ∀ t ∈ xs, ¬ pair t → mem S (single t)
  pair_reflect : ∀ s ∈ xs, ∀ t ∈ xs, pair s → pair t → le H (hi s) (hi t) → le L (lo s) (lo t) → T.Emb s t
  single_reflect : ∀ s ∈ xs, ∀ t ∈ xs, ¬ pair s → ¬ pair t → le S (single s) (single t) → T.Emb s t

private noncomputable abbrev α := (leafIndex 3).repr
private noncomputable abbrev δ := (leafIndex 1).repr

private theorem delta_lt : δ < α := by
  unfold δ α; rw [leafIndex_repr,leafIndex_repr]; exact lb_lt (by exact_mod_cast (by decide : 1 < 3))
private theorem fixed_alpha : ω^α = α := by unfold α; rw [leafIndex_repr]; exact levelBase_eps 0 _

private theorem small_product {D L : Nm} (hd : FiniteLeaf.rank D < α) (hl : FiniteLeaf.rank L < α) :
    FiniteLeaf.rank (.prodL [D,L]) < α := by
  rw [FiniteLeaf.rank_prod]
  apply opow_lt_fix fixed_alpha
  apply naddL_lt_fix fixed_alpha
  simpa [FiniteLeaf.ranks] using And.intro (opow_lt_fix fixed_alpha hd) (opow_lt_fix fixed_alpha hl)

private theorem product_update {xs : List Tree} {x k : ℕ} (P : PairCover xs x)
    {v : Tree} {vs : List Tree} (hv : v ∈ xs) (pv : P.pair v) (sub : ∀ t ∈ vs, t ∈ xs)
    (avoid : ∀ t ∈ vs, ¬ T.Emb v t) (hx : 128 ≤ x) (hvsize : (P.hi v).size ≤ k ∧ (P.lo v).size ≤ k)
    (hk : x ≤ k) (rh : FiniteLeaf.rank P.H ≤ α) (rs : FiniteLeaf.rank P.S < α) (rl : FiniteLeaf.rank P.L < δ)
    {r : Ordinal.{0}} (reduce : ∀ u, mem P.L u → u.size ≤ k →
      ∃ E g, (C.Good P.L u E g ∧ FiniteLeaf.rank E < r) ∧ SmallImage g ∧ nameSize E ≤ stepBudget x k)
    {y : ℕ} (room : 4*(stepBudget x k + k + 10) ≤ y) :
    ∃ Q : PairCover vs y, FiniteLeaf.rank Q.H ≤ α ∧ FiniteLeaf.rank Q.S < α ∧
      FiniteLeaf.rank Q.L < r ∧ nameSize Q.L ≤ stepBudget x k := by
  classical
  obtain ⟨hm,lm⟩ := P.pair_mem v hv pv
  obtain ⟨D,f,⟨dg,rd⟩,df,dw⟩ := quantitative_step_with _ FiniteLeaf.rules _ _ _ _ P.widths.1 hvsize.1 hm
  obtain ⟨E,g,⟨eg,re⟩,ef,ew⟩ := reduce _ lm hvsize.2
  let keep := fun t => P.pair t ∧ ¬ le P.L (P.lo v) (P.lo t)
  let S := Nm.sumL [P.S,.prodL [D,P.L]]
  let single := fun t => if P.pair t then T.node 1 [T.node 0 [f (P.hi t),P.lo t]] else T.node 0 [P.single t]
  have hvavoid (t) (ht : t ∈ vs) (pt : P.pair t) (nk : ¬ keep t) : ¬ le P.H (P.hi v) (P.hi t) := by
    intro hh
    apply avoid t ht (P.pair_reflect v hv t (sub t ht) pv pt hh ?_)
    exact Classical.byContradiction (fun h => nk ⟨pt,h⟩)
  have highcost := base_le_stepBudget x k (by omega)
  have larger : 16*x ≤ y := by
    have h : 4*x ≤ stepBudget x k := by
      cases k with
      | zero => omega
      | succ n =>
        rw [stepBudget]
        have hpow : 4 ≤ (x+n+4)^3 := (by decide : 4 ≤ 2^3).trans (Nat.pow_le_pow_left (by omega) _)
        exact Nat.mul_le_mul hpow (by omega)
    omega
  let Q : PairCover vs y := {
    H := P.H, L := E, S := S, pair := keep, hi := P.hi, lo := g ∘ P.lo, single := single
    widths := by
      obtain ⟨w1,w2,w3⟩ := P.widths
      simp only [S,nameSize,namesSize]
      exact ⟨by omega,by omega,by omega⟩
    cost := by
      intro t
      obtain ⟨c1,c2,c3⟩ := P.cost t
      have e1 := df (P.hi t); have e2 := ef (P.lo t)
      have big := Nat.mul_le_mul_right t.size larger
      have pos := T.size_pos t
      simp only [Function.comp_apply,single]
      split <;> simp only [T.size,T.sizeL] <;> rw [Nat.mul_assoc] at big <;> omega
    pair_mem := by
      intro t ht pk
      obtain ⟨h,l⟩ := P.pair_mem t (sub _ ht) pk.1
      exact ⟨h,eg.mem _ l pk.2⟩
    single_mem := by
      intro t ht nk
      by_cases pt : P.pair t
      · obtain ⟨h,l⟩ := P.pair_mem t (sub _ ht) pt
        rw [show single t = _ from if_pos pt,mem_sumL]
        exact ⟨rfl,dg.mem _ h (hvavoid _ ht pt nk),l,trivial⟩
      · simpa [single,pt,S,mem_sumL,memL] using P.single_mem t (sub _ ht) pt
    pair_reflect := by
      intro s hs t ht ps pt h l
      exact P.pair_reflect _ (sub _ hs) _ (sub _ ht) ps.1 pt.1 h
        (eg.refl _ _ (P.pair_mem _ (sub _ hs) ps.1).2 ps.2 (P.pair_mem _ (sub _ ht) pt.1).2 pt.2 l)
    single_reflect := by
      intro s hs t ht ns nt he
      by_cases ps : P.pair s <;> by_cases pt : P.pair t <;>
        simp [single,ps,pt,S,le_sumL,leL] at he
      · change le D (f (P.hi s)) (f (P.hi t)) ∧ le P.L (P.lo s) (P.lo t) ∧ True at he
        exact P.pair_reflect _ (sub _ hs) _ (sub _ ht) ps pt
          (dg.refl _ _ (P.pair_mem _ (sub _ hs) ps).1 (hvavoid _ hs ps ns)
            (P.pair_mem _ (sub _ ht) pt).1 (hvavoid _ ht pt nt) he.1) he.2.1
      · exact P.single_reflect _ (sub _ hs) _ (sub _ ht) ps pt he }
  refine ⟨Q,rh,?_,re,ew⟩
  change naddL [FiniteLeaf.rank P.S,FiniteLeaf.rank (.prodL [D,P.L])] < α
  apply naddL_lt_fix fixed_alpha
  simpa using And.intro rs (small_product (rd.trans_le rh) (rl.trans delta_lt))

/-- Descend on the rank of the small product coordinate. Between two strict
drops of that rank the separate small class costs at most two evaluations
at the three-label index. -/
theorem product_length_from_residual {xs : List Tree} {k x : ℕ} (hx : 128 ≤ x) (hk : k ≤ x) (hb : BadWL k xs)
    (P : PairCover xs x) (rh : FiniteLeaf.rank P.H ≤ α) (rs : FiniteLeaf.rank P.S < α)
    (rl : FiniteLeaf.rank P.L < δ)
    (l : VT) (nl : NF l) (lr : l.repr < δ)
    (reduce : ∀ k, x ≤ k → ∀ u, mem P.L u → u.size ≤ k →
      ∃ E g, (C.Good P.L u E g ∧ FiniteLeaf.rank E < l.repr) ∧ SmallImage g ∧ nameSize E ≤ stepBudget x k)
    (s : VT) (ns : NF s) (zs : s.isZ = false) (ss : s.lastS.isOne = true) (ps : s.predT = pre (leafIndex 3) l) :
    xs.length+k < fghS canFS s x ∧
      xs.length+k < fghS canFS (pre (leafIndex 3) l) ((fghS canFS (leafIndex 3))^[7] x) := by
  let p := pre (leafIndex 3) l
  have np : NF p := NF_pre (leafIndex_nf _) rfl nl ((lead_le _).trans (lr.trans delta_lt).le)
  have ap : α ≤ p.repr := by rw [show p.repr = α + l.repr from repr_pre ..]; exact le_add_right le_rfl
  let u := fun i : ℕ => (fghS canFS (leafIndex 3))^[i] x
  have inc : Monotone u := canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by omega : 2 ≤ x)
  have base (i : ℕ) : x ≤ u i := inc (Nat.zero_le i)
  have grow (i : ℕ) : 2^(u i)*(u i) ≤ u (i+1) := by
    rw [show u (i+1) = fghS canFS (leafIndex 3) (u i) from Function.iterate_succ_apply' _ _ _]
    exact canonical_ge_two_of _ (leafIndex_nf 3) ((natCast_lt_omega0 2).le.trans (omega_le_of_eps fixed_alpha))
      _ (by have := base i; omega)
  have access (n) (hn : x ≤ n) : fghS canFS (leafIndex 3) n ≤ fghS canFS p n :=
    canonical_access _ (leafIndex_nf _) n (by omega) (fun _ _ _ => by rw [leafIndex_norm]; omega) _ np ap
  suffices sharp : xs.length+k < fghS canFS p (u 7) by
    refine ⟨sharp.trans_le ?_,sharp⟩
    rw [fghS_succ canFS zs ss,ps]
    have mono (i : ℕ) : u i ≤ (fghS canFS p)^[i] x := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        rw [show u (i+1) = fghS canFS (leafIndex 3) (u i) from Function.iterate_succ_apply' _ _ _, Function.iterate_succ_apply']
        exact (access _ (base i)).trans (canonical_input_mono _ np (by have := base i; omega) ih)
    have bound := canonical_input_mono _ np (by have := base 7; omega) (mono 7)
    exact bound.trans (canonical_iter_mono (canonical_infl _ np) (by omega : 2 ≤ x) (by omega : 8 ≤ x))
  obtain ⟨preList,r,eq,all,first⟩ := split_list (fun t => ¬ P.pair t) xs
  have both := split_bad (eq ▸ hb)
  have subset (t) (ht : t ∈ preList) : t ∈ xs := by simp [eq,ht]
  have preBound := moving_tail hx hk both.1 P.S P.single P.widths.2.2
    (rs.le.trans_eq (leafIndex_repr 3)) (fun t => (P.cost t).2.2)
    (fun t ht => P.single_mem _ (subset t ht) (all _ ht))
    (fun s hs t ht => P.single_reflect _ (subset _ hs) _ (subset _ ht) (all _ hs) (all _ ht))
  have short : preList.length+k < u 2 := preBound
  cases r with
  | nil =>
    simp only [List.append_nil] at eq
    exact eq ▸ (short.trans_le ((inc (by decide : 2 ≤ 8)).trans (access _ (base 7))))
  | cons v vs =>
    have hv : v ∈ xs := by simp [eq]
    have sub (t) (ht : t ∈ vs) : t ∈ xs := by simp [eq,ht]
    have pv : P.pair v := Classical.not_not.1 (first _ _ rfl)
    obtain ⟨tail,avoid⟩ := peel both.2
    have vsize : v.size ≤ u 2 := by
      have h := both.2.size_le 0 (by simp)
      simp only [List.getElem_cons_zero] at h; omega
    have hbase := base 2
    have exp : u 2 ≤ 2^(u 2) := Nat.lt_two_pow_self.le
    have prod := (Nat.mul_le_mul (hbase.trans exp) vsize).trans (grow 2)
    change x*v.size ≤ u 3 at prod
    have cg := P.cost v
    have bc3 := base 3
    have big4 : growthExponent (u 3) ≤ u 4 := calc
      _ ≤ reserve (u 3) := Nat.mul_le_mul_right _ (by decide : 16 ≤ 2^30)
      _ ≤ 2^(u 3) := reserve_le_exp (by omega)
      _ ≤ _ := (Nat.le_mul_of_pos_right _ (by omega : 0 < u 3)).trans (grow 3)
    have eg (i) : 2^(u i) ≤ u (i+1) := (Nat.le_mul_of_pos_right _ (by have := base i; omega : 0 < u i)).trans (grow i)
    have b6 : nextBound (u 3) ≤ u 6 :=
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ((Nat.pow_le_pow_right (by decide) big4).trans (eg 4))).trans (eg 5)
    have ⟨ws,wf⟩ := one_update (b := u 3) bc3 (le_refl (u 3))
    have size6 := ws.trans b6
    have g6 := grow 6; have b6' := base 6
    have e6 : 128 ≤ 2^(u 6) := (by decide : 128 ≤ 2^7).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have sp : 128*u 6 ≤ u 7 := (Nat.mul_le_mul_right (u 6) e6).trans g6
    have room : 4*(stepBudget x (u 3)+u 3+10) ≤ u 7 := by have := inc (by decide : 3 ≤ 6); omega
    obtain ⟨Q,qh,qs,ql,qw⟩ := product_update P hv pv sub avoid hx ⟨cg.1.trans prod,cg.2.1.trans prod⟩
      bc3 rh rs rl (reduce _ bc3) room
    obtain ⟨m,nm,vm,tm⟩ := FiniteLeaf.hasForm _ _ qw
    let p' := pre (leafIndex 3) m
    have np' : NF p' := NF_pre (leafIndex_nf _) rfl nm ((lead_le _).trans (vm ▸ (ql.trans (lr.trans delta_lt)).le))
    obtain ⟨s',ns',vs',ts',zs',ss',ps',_⟩ := nf_succ_exists p' np'
    have b7 := base 7
    have prev := product_length_from_residual (by omega : 128 ≤ u 7) (by have := inc (by decide : 2 ≤ 7); omega)
      tail Q qh qs (ql.trans lr) m nm (vm ▸ ql.trans lr) (fun k _ u hu hw => by
        rw [vm]; exact quantitative_step_with _ FiniteLeaf.rules _ _ _ _ Q.widths.2.1 hw hu) s' ns' zs' ss' ps'
    have tsbound : ts s' ≤ u 7 := by
      rw [ts',show ts p' = ts (leafIndex 3)+ts m from ts_pre ..,leafIndex_norm]
      have := wf.trans b6; omega
    have below : s'.repr ≤ p.repr := by
      rw [vs',show p'.repr = α+m.repr from repr_pre ..,show p.repr = α+l.repr from repr_pre ..,vm]
      exact Order.add_one_le_of_lt ((add_lt_add_iff_left α).mpr ql)
    have last := canonical_access _ ns' (u 7) (by omega) (fun _ _ _ => by omega) _ np below
    have hfinal := prev.1.trans_le last
    simp only [eq,List.length_append,List.length_cons]; omega
termination_by l.repr
decreasing_by rw [vm]; exact ql

theorem product_length_bounds {xs : List Tree} {k x : ℕ} (hx : 128 ≤ x) (hk : k ≤ x) (hb : BadWL k xs)
    (P : PairCover xs x) (rh : FiniteLeaf.rank P.H ≤ α) (rs : FiniteLeaf.rank P.S < α)
    (rl : FiniteLeaf.rank P.L < δ)
    (l : VT) (nl : NF l) (vl : l.repr = FiniteLeaf.rank P.L)
    (s : VT) (ns : NF s) (zs : s.isZ = false) (ss : s.lastS.isOne = true) (ps : s.predT = pre (leafIndex 3) l) :
    xs.length+k < fghS canFS s x ∧
      xs.length+k < fghS canFS (pre (leafIndex 3) l) ((fghS canFS (leafIndex 3))^[7] x) := by
  apply product_length_from_residual hx hk hb P rh rs rl l nl (vl ▸ rl) _ s ns zs ss ps
  intro k _ u hu hw
  rw [vl]
  exact quantitative_step_with _ FiniteLeaf.rules _ _ _ _ P.widths.2.1 hw hu

theorem product_length {xs : List Tree} {k x : ℕ} (hx : 128 ≤ x) (hk : k ≤ x) (hb : BadWL k xs)
    (P : PairCover xs x) (rh : FiniteLeaf.rank P.H ≤ α) (rs : FiniteLeaf.rank P.S < α)
    (rl : FiniteLeaf.rank P.L < δ)
    (l : VT) (nl : NF l) (vl : l.repr = FiniteLeaf.rank P.L)
    (s : VT) (ns : NF s) (zs : s.isZ = false) (ss : s.lastS.isOne = true) (ps : s.predT = pre (leafIndex 3) l) :
    xs.length+k < fghS canFS s x :=
  (product_length_bounds hx hk hb P rh rs rl l nl vl s ns zs ss ps).1

end TreeLean.GapOne.Layers
