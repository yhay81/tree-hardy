import TreeLean.Proof.PublishedHardyTREE

/-! The state and the clock occupy disjoint subtrees. A data-coloured root
suffices to keep them apart. The same clock colour also wraps the opening. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section

private abbrev clockMap {L : Type} : Unit → Option L := fun _ => none

def timed {L : Type} (root : L) (t : T L) (c : T Unit) : T (Option L) :=
  .node (some root) [T.map some t, T.map clockMap c]

private theorem data_clock {L : Type} (t : T L) (c : T Unit) :
    ¬ T.Emb (T.map some t) (T.map clockMap c) := by
  classical
  obtain ⟨a,cs⟩ := t
  intro he
  have count := cnt_mono (some a) he
  rw [cnt_map_avoid clockMap (some a) (by simp [clockMap]) c, T.map_node] at count
  simp [cnt] at count

private theorem clock_data {L : Type} (c : T Unit) (t : T L) :
    ¬ T.Emb (T.map clockMap c) (T.map some t) := by
  classical
  obtain ⟨a,cs⟩ := c
  intro he
  have count := cnt_mono none he
  rw [cnt_map_avoid some none (by simp) t, T.map_node] at count
  simp [clockMap,cnt] at count

theorem timed_reflect {L : Type} (a : L) {t u : T L} {c d : T Unit}
    (he : T.Emb (timed a t c) (timed a u d)) : T.Emb t u ∧ T.Emb c d := by
  cases he with
  | sub hm hh =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · exact (clock_data c u (child_emb hh _ _ rfl _ (by simp))).elim
    · exact (data_clock t d (child_emb hh _ _ rfl _ (by simp))).elim
  | root _ _ _ f inj hh =>
    have hz := hh 0
    have ho := hh 1
    have perm : f 0 = 0 ∧ f 1 = 1 := by
      have zero : f 0 = 0 := by
        by_contra h
        have one : f 0 = 1 := by
          apply Fin.ext
          have nb := (f 0).isLt
          have ne : (f 0).val ≠ 0 := fun q => h (Fin.ext q)
          change (f 0).val < 2 at nb
          change (f 0).val = 1
          omega
        rw [one] at hz
        exact data_clock t d hz
      refine ⟨zero,?_⟩
      have ne : (f 1).val ≠ 0 := fun h => (by decide : (1 : Fin 2) ≠ 0)
        (inj ((Fin.ext h).trans zero.symm))
      apply Fin.ext
      have nb := (f 1).isLt
      change (f 1).val < 2 at nb
      change (f 1).val = 1
      omega
    rw [perm.1] at hz
    rw [perm.2] at ho
    exact ⟨of_not_not (fun h => not_emb_map some (fun z => z.getD a) (by simp) h hz),
      of_not_not (fun h => not_emb_map clockMap (fun _ => ()) (by simp) h ho)⟩

private def openingTree {L : Type} (t : T L) := wrap none (T.map some t)

private theorem opening_avoids_timed {L : Type} (a : L) (s t : T L) (c : T Unit) :
    ¬ T.Emb (openingTree s) (timed a t c) := by
  classical
  intro he
  cases he with
  | sub hm hh =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · have count := cnt_mono none hh
      rw [cnt_map_avoid some none (by simp) t] at count
      simp [openingTree,wrap,cnt] at count
    · exact data_clock s c (child_emb hh _ _ rfl _ (by simp))

theorem prepend_disjoint_opening {r b : ℕ} {ys pre : List (T (Option (Fin r)))}
    (hp : BadWL 1 pre) (legal : BadWL b ys) (room : b ≤ pre.length+1)
    (avoid : ∀ s ∈ pre, ∀ t ∈ ys, ¬ T.Emb s t) :
    pre.length + ys.length < treeNumber (r+2) := by
  have ht : BadWL (1+pre.length) ys :=
    ⟨fun i hi => (legal.size_le i hi).trans (by omega),legal.no_emb⟩
  have ok := append_badWL hp ht avoid
  let e : Option (Fin r) ≃ Fin (r+1) := Fintype.equivFinOfCardEq (by simp)
  have body := mapped_bad e e.symm e.symm_apply_apply ok
  obtain ⟨zs,hzs,hz⟩ := (C.treege_succ_iff (r+1) _).2 ⟨_,body,rfl⟩
  have bound := (treeNumber_spec (r+2)).2 zs hzs
  simp only [List.length_map,List.length_append] at hz
  omega

theorem prepend_data_opening {r b p : ℕ} [NeZero r] {ys : List (T (Option (Fin r)))}
    (legal : BadWL b ys) (shape : ∀ y ∈ ys, ∃ t c, y = timed 0 t c)
    (preseq : TREEge r p) (long : b ≤ p+1) : p + ys.length < treeNumber (r+2) := by
  obtain ⟨xs,hxs,len⟩ := preseq
  let pre := xs.map openingTree
  have pre_len : pre.length = p := by simpa [pre] using len
  have hp : BadWL 1 pre := by
    constructor
    · intro i hi
      have h := hxs.size_le i (by simpa [pre] using hi)
      simpa [pre,openingTree,wrap,T.size,T.sizeL,size_map,Nat.add_comm,Nat.add_assoc] using
        Nat.succ_le_succ h
    · intro i j hj hij he
      simp only [pre,List.getElem_map,openingTree] at he
      exact not_emb_map some (fun z => z.getD 0) (by simp)
        (hxs.no_emb i j (by simpa [pre] using hj) hij) (wrap_reflect _ he)
  rw [← pre_len]
  apply prepend_disjoint_opening hp legal (by omega)
  intro s hs t ht he
  obtain ⟨u,_,rfl⟩ := List.mem_map.1 hs
  obtain ⟨v,c,rfl⟩ := shape t ht
  exact opening_avoids_timed _ u v c he

private theorem prepend_clock_opening {r : ℕ} (n b : ℕ) (hr : n < r) [NeZero r] {ys : List (T (Option (Fin r)))}
    (legal : BadWL b ys) (shape : ∀ y ∈ ys, ∃ t c, y = timed 0 t c)
    {cs : List (T Unit)} (clock : BadWL n cs) (long : b ≤ cs.length) :
    n + cs.length + ys.length < treeNumber (r+2) := by
  exact prepend_data_opening legal shape (clock_prefix_with_labels n hr clock) (by omega)

/-- The clock and opening need only one colour beyond the state alphabet
and the mandatory first singleton, whenever the alphabet has at least n labels. -/
theorem clock_bound_at_label_count (g : ℕ → ℕ) (hg : Primrec g) (mg : Monotone g) :
    ∃ N, ∀ n ≥ N, ∀ (r : ℕ) [NeZero r], n ≤ r → ∀ a : Ordinal.{0},
      ∀ code : Ordinal.{0} → T (Fin r), let ts := states buchholzSteps a n
        (∀ j (hj : j < ts.length), (code ts[j]).size ≤ g (n+j)) →
        (∀ u ∈ ts, ∀ v ∈ ts, v < u → ¬ T.Emb (code u) (code v)) →
        hardy buchholzSteps a n < treeNumber (r+2) := by
  let A (k : ℕ) := 4*(g k+k+10)
  have hA : Primrec A := Primrec.nat_mul.comp (.const 4)
    (Primrec.nat_add.comp (Primrec.nat_add.comp hg .id) (.const 10))
  obtain ⟨N, clocks⟩ := one_colour_clock (hA.comp Primrec.succ)
  refine ⟨N+1,fun n hn r _ hr a code size reflect => ?_⟩
  let states' := states buchholzSteps a n
  let xs := states'.map code
  have spec := states_spec buchholzSteps a n
  have ma : Monotone A := fun i j h => Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.add_le_add (mg h) h) _)
  obtain ⟨ys,legal,length,shape⟩ := clock_blocks_of_pair (timed (0 : Fin r))
    (fun t c => by simp [timed,T.size,T.sizeL,size_map,Nat.add_assoc]) (timed_reflect _)
    g A ma (fun _ => le_rfl) n (fun m hm => clocks m (by omega)) xs n (A n) le_rfl le_rfl
    (fun j hj => by simpa only [xs,List.getElem_map] using size j (by simpa [xs] using hj))
    (fun i j hj hij => by
      simp only [xs,List.getElem_map]
      exact reflect _ (List.getElem_mem _) _ (List.getElem_mem _) (List.pairwise_iff_getElem.1 spec.2.1
        i j (by simpa [xs,states'] using hij.trans hj) (by simpa [xs,states'] using hj) hij))
  obtain ⟨cs,hcs,hcl⟩ := clocks (n-1) (by omega)
  have finish := prepend_clock_opening (n-1) (A n) (by omega : n-1 < r) legal (fun y hy => by
    obtain ⟨t,_,c,h⟩ := shape y hy; exact ⟨t,c,h⟩) hcs (by simpa only [show (n-1).succ=n by omega] using hcl)
  have hstates : hardy buchholzSteps a n ≤ n+xs.length := by
    simpa only [xs,states',List.length_map] using spec.1
  have room : 1 ≤ cs.length := by dsimp [A] at hcl; omega
  omega

theorem clock_bound_from_codes (g : ℕ → ℕ) (hg : Primrec g) (mg : Monotone g) :
    ∃ N, ∀ n ≥ N, ∀ (r : ℕ) [NeZero r], n < r → ∀ a : Ordinal.{0},
      ∀ code : Ordinal.{0} → T (Fin r), let ts := states buchholzSteps a n
        (∀ j (hj : j < ts.length), (code ts[j]).size ≤ g (n+j)) →
        (∀ u ∈ ts, ∀ v ∈ ts, v < u → ¬ T.Emb (code u) (code v)) →
        hardy buchholzSteps a n < treeNumber (r+2) := by
  obtain ⟨N,h⟩ := clock_bound_at_label_count g hg mg
  exact ⟨N,fun n hn r _ hr => h n hn r hr.le⟩

/-- After the endpoint step the trace uses n+2 data colours, one clock
colour and the compulsory first singleton. -/
theorem buchholz_lt_TREE_four :
    ∀ᶠ n in Filter.atTop, hardy buchholzSteps limitOrdinal n < treeNumber (n+4) := by
  obtain ⟨g,hg,mg,trace⟩ := buchholz_state_codes
  obtain ⟨N,clock⟩ := clock_bound_from_codes g hg mg
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  obtain ⟨code,size,reflect⟩ := trace n
  rw [hardy_limit _ (eps_limit top_epsilon),buchholz_top]
  exact clock n hn (n+2) (by omega) _ code size reflect

end
end TreeLean.FDW
