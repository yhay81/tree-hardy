import TreeLean.C.CanonicalShiftSmall

/-! # The four-colour input

At shift five the second canonical step is the successor of the double top
chain. Its at most nine iterations fit in disjoint blocks. A fork carrying
a path of ones distinguishes the blocks without introducing a second top
label on any branch.
-/
open Ordinal
namespace TreeLean.GapOne
open OrdinaryDiagonal C.FiniteLabel

private abbrev Tree4 := T (Fin 4)
private abbrev q := w0 3
private noncomputable abbrev f : ℕ → ℕ := fghS canFS q
private abbrev Low (u : Tree4) := v2 3 u < wv q
private abbrev startTree : Tree4 := T.node 3 [T.leaf 3]

private def ones (j : ℕ) : Tree4 := PathOrder.path 1 (List.replicate j 1)
private def mark (j : ℕ) : Tree4 := fork 3 1 (ones j)
private def tagged (j : ℕ) (t : Tree4) : Tree4 := T.node 0 [mark j,t]

private theorem ones_count (a : Fin 4) (j : ℕ) :
    cnt a (ones j) = if a = 1 then j+1 else 0 := by
  induction j with
  | zero => by_cases h : a = 1 <;> simp [ones,PathOrder.path,T.leaf,cnt,cntL,h,eq_comm]
  | succ j ih =>
    change cnt a (T.node 1 [ones j]) = _
    rw [cnt,cntL,cntL,ih]
    by_cases h : a = 1
    · subst a; simp; omega
    · simp [h, Ne.symm h]

private theorem mark_count (a : Fin 4) (j : ℕ) :
    cnt a (mark j) = (if a = 3 then 1 else 0) + (if a = 1 then j+2 else 0) := by
  simp [mark,fork,T.leaf,cnt,cntL,ones_count,eq_comm]
  split_ifs <;> omega

private theorem mark_high (j : ℕ) : wv q ≤ v2 3 (mark j) := by
  apply (chain_below_fork (K := 3) (by decide)).le.trans
  apply fork_high (K := 3) (a := 3) (b := 1) rfl (by decide) (by decide)
  cases j with
  | zero => exact high_leaf_val 3 (a := 1) (by decide)
  | succ j =>
    change 1 ≤ v2 3 (T.node 1 [ones j])
    exact (high_leaf_val 3 (a := 1) (by decide)).trans (v2_mono 3 (T.emb_leaf_root _ _))

private theorem tagged_reflect {i j : ℕ} {u v : Tree4} (hv : Low v)
    (he : T.Emb (tagged i u) (tagged j v)) : i ≤ j ∧ T.Emb u v := by
  have forbid : ¬ T.Emb (mark i) v := not_emb_of_v2_lt 3 (hv.trans_le (mark_high i))
  cases he with
  | sub hm h =>
    rcases List.mem_cons.mp hm with rfl | hm
    · have := cnt_mono 0 h
      simp [tagged,cnt,cntL,mark_count] at this
    · obtain rfl := List.mem_singleton.mp hm
      have hval := v2_mono 3 h
      have hh := v2_child_le 3 0 (show mark i ∈ [mark i,u] by simp)
      exact False.elim ((hv.trans_le (mark_high i)).not_ge (hh.trans hval))
  | root _ _ _ g hg hh =>
    have h0 := hh 0
    have h1 := hh 1
    have hz : g 0 = 0 := by
      generalize hx : g 0 = k at h0 ⊢
      fin_cases k
      · rfl
      · exact False.elim (forbid h0)
    have ho : g 1 = 1 := by
      have hn : g 1 ≠ 0 := fun e => (by decide : (1 : Fin 2) ≠ 0) (hg (e.trans hz.symm))
      generalize hk : g 1 = k at hn ⊢
      fin_cases k <;> simp_all
    rw [hz] at h0
    have hc := cnt_mono 1 (show T.Emb (mark i) (mark j) from h0)
    simp only [mark_count] at hc
    norm_num at hc
    exact ⟨by omega, by simpa [ho] using h1⟩

private theorem initial_avoids {P : List Tree4} (hp : ∀ t ∈ P,
    (cap 3 0).repr ≤ v2 3 t ∧ ∃ u, t = fork (lab1 3 3) (lab1 3 2) u)
    {s : Tree4} (hs : s ∈ startTree :: P) (j : ℕ) {v : Tree4} (hv : Low v) :
    ¬ T.Emb s (tagged j v) := by
  have inChildren {cs : List Tree4} (he : T.Emb (T.node 3 cs) (tagged j v)) :
      T.Emb (T.node 3 cs) (mark j) ∨ T.Emb (T.node 3 cs) v := by
    cases he with
    | sub hm h =>
      rcases List.mem_cons.mp hm with rfl | hm
      · exact .inl h
      · obtain rfl := List.mem_singleton.mp hm; exact .inr h
  rcases List.mem_cons.mp hs with rfl | hs
  · intro he
    rcases inChildren he with h | h
    · have := cnt_mono 3 h
      simp [cnt,cntL,mark_count] at this
    · exact not_emb_of_v2_lt 3 (by
        change v2 3 v < v2 3 (cc 3 (w0 3)); rw [v2_cc_w0 3 (by decide)]; exact hv) h
  · obtain ⟨hh,u,rfl⟩ := hp _ hs
    intro he
    rcases inChildren he with h | h
    · have hc := cnt_mono 2 h
      change cnt 2 (fork 3 2 u) ≤ cnt 2 (mark j) at hc
      simp [fork,T.leaf,cnt,cntL,mark_count] at hc
    · exact not_emb_of_v2_lt 3 ((hv.trans (chain_below_fork (by decide))).trans_le hh) h

private def InBlock (lo hi : ℕ) (t : Tree4) : Prop :=
  ∃ j u, lo ≤ j ∧ j < hi ∧ Low u ∧ t = tagged j u

private theorem join {a b c offset : ℕ} {xs ys : List Tree4}
    (hx : BadWL offset xs) (hy : BadWL (offset+xs.length) ys)
    (hxb : ∀ t ∈ xs, InBlock b c t) (hyb : ∀ t ∈ ys, InBlock a b t) (hab : a ≤ b) (hbc : b ≤ c) :
    BadWL offset (xs++ys) ∧ ∀ t ∈ xs++ys, InBlock a c t := by
  constructor
  · apply append_badWL hx hy
    intro s hs t ht he
    obtain ⟨i,u,hi,_,_,rfl⟩ := hxb s hs
    obtain ⟨j,v,_,hj,hv,rfl⟩ := hyb t ht
    have := (tagged_reflect hv he).1
    omega
  · intro t ht
    rcases List.mem_append.1 ht with h | h
    · obtain ⟨i,u,hi,hj,hu,rfl⟩ := hxb t h
      exact ⟨_,_,hab.trans hi,hj,hu,rfl⟩
    · obtain ⟨i,u,hi,hj,hu,rfl⟩ := hyb t h
      exact ⟨_,_,hi,hj.trans_le hbc,hu,rfl⟩

private theorem block {z j offset : ℕ} (hb : 1400000+4*z ≤ offset) (hj : j < 36) :
    ∃ xs : List Tree4, BadWL offset xs ∧ (∀ t ∈ xs, InBlock j (j+1) t) ∧ f z ≤ xs.length := by
  have hpos : 0 < q.repr := by rw [repr_ph]; exact lb_pos _ _
  obtain ⟨hs,hw,hlt,_⟩ := canFS_spec hpos z
  let s := canFS q z
  have he : f z = fghS canFS s z := fghS_lim canFS rfl rfl z hlt
  let X := ρ7 (ts s) + z/8
  have hw' : ts s ≤ 24+z := by simpa only [show ts q = 24 by norm_num [w0,th,ph,ts_phi,ts]] using hw
  have hx : X+j+8 ≤ offset := by have := log_lin (ts s); dsimp [X,ρ7]; omega
  have h := hardy7 canFS admissible_canFS s hs z X le_rfl
  obtain ⟨⟨l,hl,hbelow,hlen⟩,_⟩ := Gc_eq_max 7 X ((Mt s).repr*2)
  have hMt := Mt_two_le 2 3 (t := s) hlt
  have hlevel : q.repr < levelBase 4 0 := by rw [repr_ph,repr_th]; exact lb_cross (by decide) (lb_cross (by decide) (lb_pos _ _))
  have lowBody (u) (hu : u ∈ l) : Low (E2 3 u) := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hu
    have hnu := (hl.1 i hi).1
    have hb := (hbelow _ hu).trans_le hMt
    unfold Low
    rw [v2_E2 3 _ hnu (levOK_of_repr_lt 3 _ hnu (hb.trans hlevel))]
    exact wv_strictMono_NF hnu (NF_w0 3) hb
  refine ⟨l.map (fun u => tagged j (E2 3 u)),⟨?_,?_⟩,?_,?_⟩
  · intro i hi
    have hi' : i < l.length := by simpa using hi
    have h1 := size_E2_le 3 l[i]
    have h2 := (hl.1 i hi').2
    have := Nat.div_le_self i 7
    simp only [List.getElem_map,tagged,mark,fork,ones,T.leaf,T.size,T.sizeL,PathOrder.size_path,List.length_replicate]
    omega
  · intro i k hk hik hemb
    have hk' : k < l.length := by simpa using hk
    have hi' := hik.trans hk'
    simp only [List.getElem_map] at hemb
    have hr := (tagged_reflect (lowBody _ (List.getElem_mem hk')) hemb).2
    have val := v2_mono 3 hr
    have lvl (u) (hu : u ∈ l) := ((hbelow u hu).trans_le hMt).trans hlevel
    rw [v2_E2 3 _ (hl.1 i hi').1 (levOK_of_repr_lt _ _ (hl.1 i hi').1 (lvl _ (List.getElem_mem hi'))),
        v2_E2 3 _ (hl.1 k hk').1 (levOK_of_repr_lt _ _ (hl.1 k hk').1 (lvl _ (List.getElem_mem hk')))] at val
    exact (wv_strictMono_NF (hl.1 k hk').1 (hl.1 i hi').1 (hl.2 i k hik hk')).not_ge val
  · intro t ht; obtain ⟨u,hu,rfl⟩ := List.mem_map.1 ht
    exact ⟨j,E2 3 u,le_rfl,Nat.lt_succ_self _,lowBody _ hu,rfl⟩
  · simpa [he] using h.trans_eq hlen.symm

private theorem copies (k lo z offset : ℕ) (hk : lo+k ≤ 36) (hb : 1400000+4*z ≤ offset) :
    ∃ xs : List Tree4, BadWL offset xs ∧ (∀ t ∈ xs, InBlock lo (lo+k) t) ∧ k*f z ≤ xs.length := by
  induction k generalizing offset with
  | zero => exact ⟨[],⟨by simp,by simp⟩,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨xs,hx,hxb,hxl⟩ := block (j := lo+k) hb (by omega)
    obtain ⟨ys,hy,hyb,hyl⟩ := ih (offset+xs.length) (by omega) (by omega)
    obtain ⟨h,hb'⟩ := join hx hy hxb hyb (by omega) (by omega)
    exact ⟨_,h,hb',by rw [Nat.succ_mul,List.length_append]; omega⟩

private theorem iterate_blocks (m z offset : ℕ) (hm : m ≤ 9) (hb : 1400000+4*z ≤ offset) :
    ∃ xs : List Tree4, BadWL offset xs ∧ (∀ t ∈ xs, InBlock 0 (4*m) t) ∧
      (0 < m → f^[m] z ≤ xs.length) := by
  induction m generalizing z offset with
  | zero => exact ⟨[],⟨by simp,by simp⟩,by simp,by omega⟩
  | succ m ih =>
    obtain ⟨xs,hx,hxb,hxl⟩ := copies 4 (4*m) z offset (by omega) hb
    obtain ⟨ys,hy,hyb,hyl⟩ := ih (f z) (offset+xs.length) (by omega) (by omega)
    obtain ⟨h,hb'⟩ := join hx hy hxb hyb (by omega) (by omega)
    refine ⟨_,h,by simpa only [Nat.mul_succ] using hb',?_⟩
    intro _
    rw [Function.iterate_succ_apply,List.length_append]
    by_cases hz : m = 0
    · subst m; change f z ≤ _; omega
    · have := hyl (by omega); omega

private theorem nine_blocks {x : ℕ} (hx : 4 ≤ x) (h9 : x ≤ 9) :
    ∃ tail, BadWL 1 (startTree :: tail) ∧ f^[x] x ≤ tail.length := by
  obtain ⟨P,hP,hstart,hp⟩ := fork_prefix (K := 3) (by decide)
  obtain ⟨ys,hy,hyb,hlen⟩ := iterate_blocks x x (1+(startTree :: P).length) h9 (by simp; omega)
  refine ⟨P++ys,append_badWL hstart hy ?_,by have := hlen (by omega); simp; omega⟩
  intro s hs t ht
  obtain ⟨j,v,_,_,hv,rfl⟩ := hyb _ ht
  exact initial_avoids hp hs j hv

/-- For the four-colour input all six lower comparisons fit behind the monochromatic chain. -/
theorem same_chain_four {d : ℕ} (hd : d ≤ 5) :
    SecondBranch 5 (fghS canFS (levelIndex 4) (4+d)) SameChain := by
  let x := 4+d
  obtain ⟨s,hs,hc,hn,he⟩ := reduce_below_first_cap (K := 3) (x := x) (by dsimp [x]; omega)
  have hmax := (canFS_spec (cap_pos 3 0) 9).2.2.2 s hs (by rw [cap_norm]; omega) hc
  rw [small_shift_five_targets.2.2] at hmax
  have result : ∃ tail, BadWL 1 (startTree :: tail) ∧ fghS canFS s x ≤ tail.length := by
    by_cases hlt : s.repr < q.repr
    · let X := ρ7 (ts s) + x/8
      have hX : X ≤ 2000000 := by have := log_lin (ts s); dsimp [X,ρ7,x]; omega
      have h := hardy7 canFS admissible_canFS s hs x X le_rfl
      obtain ⟨⟨l,hl,hb,hlen⟩,_⟩ := Gc_eq_max 7 X ((Mt s).repr*2)
      obtain ⟨tail,hbad,hsize⟩ := fork_descent (K := 3) (by decide) hX hl
        (fun u hu => (hb _ hu).trans_le (Mt_two_le 2 3 hlt))
      exact ⟨tail,hbad,h.trans (hlen ▸ hsize)⟩
    obtain ⟨tail,hbad,hsize⟩ := nine_blocks (x := x) (by dsimp [x]; omega) (by dsimp [x]; omega)
    refine ⟨tail,hbad,le_trans ?_ hsize⟩
    rcases hmax.lt_or_eq with h | h
    · rw [VT.succ,repr_add,repr_one1] at h
      have heq := NF_unique hs (NF_w0 3) (le_antisymm (Order.lt_add_one_iff.1 h) (le_of_not_gt hlt))
      rw [heq]
      exact canonical_iter_mono (canonical_infl _ (NF_w0 3)) (by dsimp [x]; omega : 2 ≤ x)
        (by dsimp [x]; omega : 1 ≤ x)
    · have hq : NF q.succ := (NF_add_iff ..).2 ⟨rfl,NF_w0 3,NF_one1,by simp [VT.one],by
        rw [show VT.one.lead = VT.one from rfl,repr_one1,repr_ph]
        exact Order.one_le_iff_pos.2 (lb_pos _ _)⟩
      rw [NF_unique hs hq h, fghS_succ canFS (by rfl : q.succ.isZ = false)
        (by rfl : q.succ.lastS.isOne = true)]
      change (fghS canFS ((VT.add q VT.one).predT))^[x] x ≤ _
      rw [predT_add]; rfl
  obtain ⟨tail,hb,hlen⟩ := result
  let a : Fin 5 := 0
  let b : Fin 4 := 3
  refine ⟨a,T.node (a.succAbove b) [T.leaf (a.succAbove b)], tail.map (T.map a.succAbove),
    ⟨_,rfl⟩,?_,?_⟩
  · simpa only [startTree,b,T.leaf,List.map_cons,List.map_nil,T.map_node] using (C.bad_leaf_lift_iff a _).2 hb
  · rw [List.length_map]; exact he.le.trans hlen

theorem same_chain_of_four_le {n d : ℕ} (hn : 4 ≤ n) (hd : d ≤ 5) :
    SecondBranch (n+1) (fghS canFS (levelIndex n) (n+d)) SameChain := by
  rcases hn.eq_or_lt with rfl | h
  · exact same_chain_four hd
  · exact same_chain_of_five_le h hd

theorem coveringShift_eq_six_of_four_le {n : ℕ} (hn : 4 ≤ n) : coveringShift n (by omega) = 6 := by
  rcases hn.eq_or_lt with rfl | h
  · refine le_antisymm (coveringShift_le_six (by decide)) ?_
    by_contra! h
    have ha := coveringShift_spec (n := 4) (by decide)
    rw [show 4+1 = 5 by decide] at ha
    have := (treeNumber_second_branches _ _).2 (.inr (.inl (same_chain_four (Nat.le_of_lt_succ h))))
    omega
  · exact coveringShift_eq_six_of_five_le h

/-- From input two on, shift five is the only test needed to decide whether six is necessary. -/
theorem coveringShift_eq_six_iff {n : ℕ} (hn : 2 ≤ n) :
    coveringShift n (by omega) = 6 ↔ fghS canFS (levelIndex n) (n+5) < treeNumber (n+1) := by
  constructor
  · intro he
    by_contra! hc
    have small : coveringShift n (by omega) ≤ 5 := Nat.find_min' _ hc
    omega
  · intro hc
    have hupper := coveringShift_le_six (n := n) (by omega)
    by_contra! he
    have hle := coveringShift_spec (n := n) (by omega)
    exact hc.not_ge (hle.trans (canonical_input_mono _ (levelIndex_nf n) (by omega) (by omega)))

end TreeLean.GapOne
