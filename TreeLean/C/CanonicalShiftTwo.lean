import TreeLean.C.CanonicalShiftSmall
import TreeLean.Proof.TextbookHardy

/-! # The last threshold comparison at two labels

After two distinct singleton trees, all remaining vertices have one colour.
The one-colour length bound already fits within three of the seven iterations.
Only a two-vertex second tree can witness the remaining strict inequality.
-/
open Ordinal
namespace TreeLean.GapOne
open OrdinaryDiagonal C C.FiniteLabel

private theorem restore_mono (a b c : Fin 3) (hc : ∀ d, d ≠ a → d ≠ b → d = c) :
    ∀ t : T (Fin 3), ¬ T.Emb (T.leaf a) t → ¬ T.Emb (T.leaf b) t →
      T.map (fun _ : Fin 1 => c) (T.map (fun _ => (0 : Fin 1)) t) = t
  | .node d cs, ha, hb => by
    simp only [T.map_node,List.map_map]
    congr 1
    · exact (hc d (T.ne_root ha) (T.ne_root hb)).symm
    · conv_rhs => rw [← List.map_id cs]
      exact List.map_congr_left (fun v hv => restore_mono a b c hc v (T.ne_child ha hv) (T.ne_child hb hv))
termination_by t _ _ => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hv; simp_wf; omega

private theorem mono_tail {a b : Fin 3} (hab : a ≠ b) {xs : List (T (Fin 3))}
    (hs : Bad (T.leaf a :: T.leaf b :: xs)) :
    ∃ ys : List (T (Fin 1)), BadWL 2 ys ∧ ys.length = xs.length := by
  let erase := fun _ : Fin 3 => (0 : Fin 1)
  obtain ⟨c,hc⟩ : ∃ c : Fin 3, ∀ d : Fin 3, d ≠ a → d ≠ b → d = c := by
    have H : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, ∀ d : Fin 3, d ≠ a → d ≠ b → d = c := by decide
    exact H a b hab
  have bad : BadR T.Emb (T.leaf a :: T.leaf b :: xs) := fun i j hij hj => hs.no_emb i j hj hij
  obtain ⟨ha,rest⟩ := badR_cons.mp bad
  obtain ⟨hb,_⟩ := badR_cons.mp rest
  refine ⟨xs.map (T.map erase),⟨?_,?_⟩,by simp⟩
  · intro i hi
    have hi' : i < xs.length := by simpa using hi
    have hs' := hs.size_le (i+2) (by simp; omega)
    simpa only [List.getElem_cons_succ,List.getElem_map,size_map] using hs'
  · intro i j hj hij he
    have hj' : j < xs.length := by simpa using hj
    have hm := emb_map (fun _ => c) he
    simp only [List.getElem_map] at hm
    have hrest {v} (hv : v ∈ xs) := restore_mono a b c hc v (ha _ (List.mem_cons_of_mem _ hv)) (hb _ hv)
    rw [hrest (List.getElem_mem (hij.trans hj')),hrest (List.getElem_mem hj')] at hm
    exact (badR_cons.mp rest).2 i j hij hj' hm

/-- At input six, every infinite index already dominates six finite-level doublings. -/
theorem finite_two_six_le (q : VT) (hn : NF q) (hω : ω ≤ q.repr) :
    (fghS canFS (VT.add VT.one VT.one))^[6] 6 ≤ fghS canFS q 6 := by
  let two := VT.add VT.one VT.one
  let three := VT.add VT.one two
  have hn₂ : NF two := (NF_add_iff ..).2 ⟨rfl,NF_one1,NF_one1,by simp [VT.one],le_rfl⟩
  have hn₃ : NF three := (NF_add_iff ..).2 ⟨rfl,NF_one1,hn₂,by simp [two],le_rfl⟩
  have hrepr : two.repr = 2 := by simp [two,repr_add,repr_one1,one_add_one_eq_two]
  have hh := canonical_access three hn₃ 6 (by decide) (fun t _ _ => (by simp [three,two,ts_add,ts_one] : ts three ≤ 6).trans (by omega))
    q hn (by apply le_trans _ hω; norm_num [three,hrepr,repr_add,repr_one1]; exact (natCast_lt_omega0 3).le)
  rw [fghS_succ canFS (by rfl : three.isZ = false) (by rfl : three.lastS.isOne = true)] at hh
  change (fghS canFS two)^[6] 6 ≤ fghS canFS q 6 at hh
  exact hh

/-- Two initial singletons leave just one colour at offset two. Their complete
length fits within two iterations at the smaller index. -/
theorem two_singletons_lt_two (u : VT) (hn : NF u) (hbase : (levelIndex 1).repr ≤ u.repr)
    {m : ℕ} (hh : SecondBranch 3 m Singleton) : m+2 < (fghS canFS u)^[2] 6 := by
  obtain ⟨a,_,xs,⟨b,rfl⟩,hs,hlen⟩ := hh
  obtain ⟨ys,hy,hylen⟩ := mono_tail (a := a) (b := b) (by
    rintro rfl
    exact (hs.no_emb 0 1 (by simp) (by decide)) (T.emb_leaf_root _ [])) hs
  obtain ⟨M,hM,_,hu⟩ := weak_tree_sandwich 0 2
  have hlen' := hM.2 (show ∃ ws : List (T (Fin 1)), BadWL 2 ws ∧ ws.length = ys.length from ⟨_,hy,rfl⟩)
  let f := fghS canFS u
  let Y := f 6
  let two := VT.add VT.one VT.one
  have hn₂ : NF two := (NF_add_iff ..).2 ⟨rfl,NF_one1,NF_one1,by simp [VT.one],le_rfl⟩
  have he₂ : two.repr = 2 := by simp [two,repr_add,repr_one1,one_add_one_eq_two]
  have hY : 12*(6+3)+518001 ≤ Y :=
    (canonical_twice_of two hn₂ he₂.ge 6 (by decide)).trans
      ((canonical_iter_mono (canonical_infl two hn₂) (by decide : 2 ≤ 6) (by decide : 2 ≤ 6)).trans
        (finite_two_six_le u hn ((levelIndex_omega_le 0).trans hbase)))
  have hgc := Gc_mono_x 7 0 (show 2*(0+4)*2+(10*(0+4)+518000) ≤ Y by omega) (levelBase 1 0)
  have hfg := canonical_Gc_le (levelIndex 1) (levelIndex_nf _) Y (by omega)
  rw [levelIndex_repr] at hfg
  have hreach := canonical_access (levelIndex 1) (levelIndex_nf _) Y (by omega)
    (fun t _ _ => by rw [levelIndex_norm]; omega) u hn hbase
  have hbound : m+2 < f Y := by
    change M ≤ Gc 7 (2*(0+4)*2+(10*(0+4)+518000)) 0 (levelBase 1 0) at hu
    change _ ≤ f Y at hreach
    have := hu.trans hgc
    change 12*(6+3)+518001 ≤ Y at hY
    omega
  exact hbound

end TreeLean.GapOne
