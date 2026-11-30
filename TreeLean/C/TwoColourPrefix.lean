import TreeLean.C.CanonicalShiftThreshold

/-! A two-colour prefix at offset one. Its first seventeen trees buy enough
space to carry an entire one-colour sequence at offset twelve beside a marker. -/
namespace TreeLean.GapOne.Two
open OrdinaryDiagonal

abbrev Tree := T (Fin 2)
abbrev Model := T (Option (Fin 2))
abbrev z : Tree := T.leaf 0
def path (n : ℕ) : Tree := path2 1 n z
def top (t : Tree) : Tree := .node 1 [t]
def marker := top (path 2)
def token₀ := top z
def token₁ := top (path 1)
private def exactTree (t : Tree) : Model := T.map some t

/-- A hole stands for any tree containing only colour zero. -/
private def realize (body : Tree) : Model → Tree
  | .node none _ => body
  | .node (some d) cs => .node d (cs.attach.map fun c => realize body c.val)
termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem c.property; simp_wf; omega

private theorem realize_node (b : Tree) (a : Fin 2) (cs : List Model) :
    realize b (.node (some a) cs) = .node a (cs.map (realize b)) := by simp [realize]

private theorem realize_exact (b : Tree) : ∀ t, realize b (exactTree t) = t
  | .node a cs => by
    simp only [exactTree,T.map_node,realize_node,List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id cs]
    exact List.map_congr_left fun t ht => realize_exact b t
termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem ht; simp_wf; omega

/-- Necessary embedding conditions. Exhausting the depth allowance accepts
the comparison, so a negative answer is sound at every depth. -/
private def probe : ℕ → Tree → Model → Bool
  | 0, _, _ => true
  | _+1, s, .node none _ => cnt 1 s == 0
  | n+1, .node a ss, .node (some b) ds =>
    ds.any (probe n (.node a ss)) ||
    (a == b && decide (ss.length ≤ ds.length) && ss.all fun c => ds.any (probe n c))

private theorem probe_sound {b : Tree} (hb : cnt 1 b = 0) :
    ∀ n s v, T.Emb s (realize b v) → probe n s v = true
  | 0, _, _, _ => rfl
  | n+1, s, .node none cs, he => by
    rw [realize] at he
    have := cnt_mono 1 he
    simp only [probe,beq_iff_eq]; omega
  | n+1, .node a ss, .node (some d) ds, he => by
    rw [realize_node] at he
    simp only [probe,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true,List.all_eq_true]
    cases he with
    | sub hm he =>
      obtain ⟨c,hc,rfl⟩ := List.mem_map.1 hm
      exact .inl ⟨_,hc,probe_sound hb n _ c he⟩
    | root _ _ _ f hf he =>
      have hlen := Fintype.card_le_of_injective f hf
      refine .inr ⟨⟨rfl,by simpa using hlen⟩,?_⟩
      intro x hx
      obtain ⟨i,rfl⟩ := List.get_of_mem hx
      let j : Fin ds.length := Fin.cast (by simp) (f i)
      exact ⟨ds.get j,List.get_mem _ _,probe_sound hb n _ _ (by simpa [j] using he i)⟩

/-- At a colour-one vertex, a code below the index used here is a unary token or the bare colour-one leaf. -/
inductive Low : Tree → Prop
  | node (a : Fin 2) (cs : List Tree)
      (tokens : a = 1 → T.node a cs = token₀ ∨ T.node a cs = token₁ ∨ T.node a cs = T.leaf 1)
      (kids : ∀ c ∈ cs, Low c) : Low (.node a cs)

def fits : ℕ → Tree → Bool
  | 0, _ => true
  | n+1, .node a cs => (a != 1 || probe 8 (.node a cs) (exactTree token₀) ||
    probe 8 (.node a cs) (exactTree token₁) || probe 8 (.node a cs) (exactTree (T.leaf 1))) && cs.all (fits n)

private theorem exact_probe {s t : Tree} (he : T.Emb s t) : probe 8 s (exactTree t) = true :=
  probe_sound (b := z) (by decide) 8 s _ (by rwa [realize_exact])

theorem fits_sound {s t : Tree} (ht : Low t) (he : T.Emb s t) : ∀ n, fits n s = true := by
  induction he with
  | sub hm _ ih =>
    cases ht with | node _ _ _ hc => exact ih (hc _ hm)
  | root a ss ds f hf he ih =>
    cases ht with | node _ _ ht hc =>
      intro n
      cases n with
      | zero => rfl
      | succ n =>
        rw [fits,Bool.and_eq_true,List.all_eq_true]
        constructor
        · by_cases ha : a = 1
          · obtain hh | hh | hh := ht ha
            all_goals
              have hr := T.Emb.root a ss ds f hf he
              rw [hh] at hr
              have hp := exact_probe hr
              simp [hp]
          · simp [ha]
        · intro x hx
          obtain ⟨i,rfl⟩ := List.get_of_mem hx
          exact ih i (hc _ (List.get_mem _ _)) n

private def surround (n : ℕ) (s : Tree) : Tree := .node 0 (s :: List.replicate n z)
private def pair (i j : ℕ) := surround j (surround i marker)
/-- After the first six moves, the marker has two ancestors of colour zero.
The pair counts the extra leaves at its parent and grandparent. Decreasing
these counts in lexicographic order lets the second count restart at six.
In the next block the marker has just one ancestor. -/
private def headList : List Tree := [
  top (T.leaf 1), .node 1 [z,z], top (.node 0 [z,z]), top (path 3),
  .node 0 [marker,T.leaf 1], surround 0 (pair 0 0),
  pair 2 0, pair 1 2, pair 1 1, pair 1 0,
  pair 0 6, pair 0 5, pair 0 4, pair 0 3, pair 0 2, pair 0 1, pair 0 0]

private def mono (u : U) : Tree := T.map (fun _ => 0) u
private def fill (u : U) : Tree := .node 0 [marker,mono u]
private def frame : Model := .node (some 0) [exactTree marker,.leaf none]
private theorem no_one (u : U) : cnt 1 (mono u) = 0 :=
  cnt_map_ne _ 0 1 (fun _ => rfl) (by decide) u

private theorem fill_eq (u : U) : realize (mono u) frame = fill u := by
  simp [frame,realize_node,realize_exact,realize,fill]

set_option maxRecDepth 4096 in
private theorem head_bad : BadWL 1 headList := by
  have sz : ∀ i : Fin headList.length, (headList.get i).size ≤ i.val+2 := by decide
  have bad : ∀ i j : Fin headList.length, i < j →
      probe 8 (headList.get i) (exactTree (headList.get j)) = false ∨ cnt 1 (headList.get j) < cnt 1 (headList.get i) := by decide
  refine ⟨fun i h => sz ⟨i,h⟩,?_⟩
  intro i j hj hij he
  have h := exact_probe he
  rcases bad ⟨i,hij.trans hj⟩ ⟨j,hj⟩ hij with hbad | hcnt
  · exact Bool.noConfusion (hbad.symm.trans h)
  · exact hcnt.not_ge (cnt_mono 1 he)

private theorem fill_reflect {u v : U} (h : T.Emb (fill u) (fill v)) : T.Emb u v := by
  have absent {x : U} : ¬ T.Emb marker (mono x) := by
    intro he; have hh := cnt_mono 1 he
    rw [no_one] at hh; exact (by decide : ¬ cnt 1 marker ≤ 0) hh
  have hc : cnt 0 (fill u) > cnt 0 marker := by simp [fill,cnt,cntL]; omega
  cases h with
  | sub hm he =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (hc.not_ge (cnt_mono 0 he)).elim
    · obtain rfl := List.mem_singleton.mp hm
      exact (absent (child_emb he _ _ rfl marker (by simp))).elim
  | root _ _ _ f hf he =>
    have h0 : f 0 = 0 := by
      have hh := he 0
      generalize hv : f 0 = j at hh ⊢
      fin_cases j
      · rfl
      · exact (absent hh).elim
    have h1 : f 1 = 1 := by
      have hn : f 1 ≠ 0 := fun e => (by decide : (1 : Fin 2) ≠ 0) (hf (e.trans h0.symm))
      generalize hv : f 1 = j at hn ⊢
      fin_cases j <;> simp_all
    have hh := he 1
    rw [h1] at hh
    exact not_imp_not.mp (not_emb_map (fun _ : Unit => (0 : Fin 2)) (fun _ => ()) (by simp)) hh

theorem long_prefix : ∃ P : List Tree, 2000000 ≤ P.length ∧ BadWL 1 P ∧
    ∀ p ∈ P, ∀ t, Low t → ¬ T.Emb p t := by
  obtain ⟨us,hu,hlen⟩ := weakTree12_gt_graham
  have hlo : 2000000 ≤ TreeLean.a 2 3 := by norm_num [TreeLean.a,arrow]
  have hh := a_level_mono (k := 2) (k' := grahamSeq 63) (w := 3)
    ((by decide : 2 ≤ 4).trans (four_le_grahamSeq 63)) (by decide)
  change _ ≤ graham at hh
  have hfill : BadWL (1+headList.length) (us.map fill) := by
    constructor
    · intro i hi
      have hi' : i < us.length := by simpa using hi
      have hs := hu.size_le i hi'
      simp only [List.getElem_map,fill,T.size,T.sizeL,mono,size_map]
      change 1+(4+(us[i].size+0)) ≤ i+1+18
      omega
    · intro i j hj hij he
      exact hu.no_emb i j (by simpa using hj) hij (fill_reflect (by simpa only [List.getElem_map] using he))
  have noFrame : ∀ i : Fin headList.length, probe 8 (headList.get i) frame = false ∨ 1 < cnt 1 (headList.get i) := by decide
  have noCode : ∀ i : Fin headList.length, fits 8 (headList.get i) = false := by decide
  refine ⟨headList++us.map fill,by simp; omega,append_badWL head_bad hfill ?_,?_⟩
  · intro s hs t ht he
    obtain ⟨i,rfl⟩ := List.get_of_mem hs
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
    have h := probe_sound (no_one v) 8 _ frame ((fill_eq v).symm ▸ he)
    rcases noFrame i with hh | hh
    · rw [hh] at h; contradiction
    · have hc := cnt_mono 1 he
      have hcnt : cnt 1 (fill v) = 1 := by simp [fill,cnt,cntL,no_one]; decide
      exact hh.not_ge (hc.trans_eq hcnt)
  · intro s hs t ht he
    have h := fits_sound ht he 8
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨i,rfl⟩ := List.get_of_mem hs; rw [noCode] at h; contradiction
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hs
      have hm : fits 7 marker = false := by decide
      change (_ && (fits 7 marker && _)) = true at h
      simp [hm] at h

end TreeLean.GapOne.Two
