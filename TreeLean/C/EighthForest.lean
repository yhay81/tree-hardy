import TreeLean.C.ThinForest

namespace TreeLean.GapOne.Layers
open C OrdinaryDiagonal

theorem hig_single {s u : Tree} {fs : List Tree} (hm : u ∈ fs) (h : T.Emb s u) : HigI T.Emb [s] fs := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hm; exact (HigI.keep h (HigI.nil r)).prefix_right l

private theorem root_other {a b : Fin 2} {cs ds : List Tree} (hab : b ≠ a)
    (all : ∀ u ∈ ds, ¬ T.Emb (.node a cs) u) : ¬ T.Emb (.node a cs) (.node b ds) := by
  intro h; cases h with
  | sub hm he => exact all _ hm he
  | root => contradiction

theorem plain_probe {a b z} {ss : List Tree} (hab : b ≠ a) (parts : ∀ u ∈ ss, Plain a z u) :
    Plain a z (.node b ss) := by
  refine ⟨⟨⟨root_other hab (fun u hu => (parts u hu).1.1.1),
    root_other hab (fun u hu => (parts u hu).1.1.2)⟩,root_other hab (fun u hu => (parts u hu).1.2)⟩,?_⟩
  intro j hj
  cases hj with
  | here => contradiction
  | child _ hu h => exact (parts _ hu).2 _ h

private theorem colour_of_missing {a d : Fin 2} {t : Tree} (hn : ¬ T.Emb (T.leaf d) t)
    (large : 2 ≤ t.size) (avoid : ¬ T.Emb (edge a a) t) : d = a := by
  by_contra ne
  obtain ⟨c,cs⟩ := t
  have ce : c = a := fin2_eq d c a (T.ne_root hn) (Ne.symm ne)
  subst c
  rcases cs with _ | ⟨⟨q,qs⟩,rs⟩
  · simp [T.size,T.sizeL] at large
  have hm : T.node q qs ∈ T.node q qs :: rs := by simp
  have qe : q = a := fin2_eq d q a (T.ne_root (T.ne_child hn hm)) (Ne.symm ne)
  subst q
  exact avoid (edge_root.2 ⟨_,hm,T.emb_leaf_root _ _⟩)

private theorem other_present {a : Fin 2} {y : Tree} (hy : ¬ T.Emb (T.leaf a) y) : T.Emb (T.leaf a.rev) y := by
  obtain ⟨c,cs⟩ := y
  obtain rfl : c = a.rev := (show ∀ a c : Fin 2, c ≠ a → c = a.rev by decide) a c (T.ne_root hy)
  exact T.emb_leaf_root _ _

private theorem small_into_other {a : Fin 2} {s y : Tree} (hs : ¬ T.Emb (T.leaf a) s)
    (hy : ¬ T.Emb (T.leaf a) y) (ws : s.size ≤ 2) (wy : 2 ≤ y.size) : T.Emb s y := by
  have mono {d : Fin 2} {cs} (h : ¬ T.Emb (T.leaf a) (.node d cs)) : d = a.rev :=
    (show ∀ a d : Fin 2, d ≠ a → d = a.rev by decide) a d (T.ne_root h)
  obtain ⟨q,qs⟩ := y
  have eq := mono hy; subst q
  rcases qs with _ | ⟨v,vs⟩
  · simp [T.size,T.sizeL] at wy
  obtain ⟨p,ps⟩ := s
  have eq := mono hs; subst p
  rcases ps with _ | ⟨x,xs⟩
  · exact T.emb_leaf_root _ _
  have h1 := T.size_pos x; have h2 := (forest_size xs).1
  simp only [T.size,T.sizeL] at ws
  obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by omega)
  rw [other_leaf (by omega : x.size ≤ 1) (T.ne_child hs (by simp : x ∈ [x]))]
  exact unary (by simp : v ∈ v::vs) (other_present (T.ne_child hy (by simp)))

/-- Match the only possible exceptional sibling into the large child. The remaining
siblings of the eighth move have total size at most two. -/
private theorem match_eighth {a b : Fin 2} {m n u : Tree} {ss ls cs ds : List Tree}
    (src : cs.Perm (m::ss)) (dst : ds.Perm (n::u::ls)) (mn : T.Emb m n)
    (absorb : ∀ s ∈ ss, T.Emb s u) (bound : T.sizeL ss ≤ 3)
    (unique : ∀ w rs, ss.Perm (w::rs) → T.Emb (T.leaf a) w → ∀ v ∈ rs, ¬ T.Emb (T.leaf a) v)
    (missing : ∀ v ∈ ls, ¬ T.Emb (T.leaf a) v) (many : 3 ≤ ss.length → 2 ≤ ls.length)
    (large : ss.length ≤ 2 → ∃ y ∈ ls, 2 ≤ y.size) : T.Emb (.node b cs) (.node b ds) := by
  classical
  cases ss with
  | nil => exact root_perm_hig src dst (.keep mn (.nil _))
  | cons s ss =>
    obtain ⟨w,rs,perm,small⟩ : ∃ w rs, (s::ss).Perm (w::rs) ∧ ∀ t ∈ rs, ¬ T.Emb (T.leaf a) t := by
      by_cases ex : ∃ v ∈ s::ss, T.Emb (T.leaf a) v
      · obtain ⟨v,hv,mark⟩ := ex
        obtain ⟨rs,perm⟩ := split_child hv
        exact ⟨_,_,perm,unique _ _ perm mark⟩
      · exact ⟨s,ss,.refl _,fun t ht h => ex ⟨t,by simp [ht],h⟩⟩
    apply root_perm_hig (src.trans (perm.cons m)) dst
    apply HigI.keep mn
    apply HigI.keep (absorb w (perm.mem_iff.mpr (by simp)))
    have hp := sizeL_perm perm
    have hw := T.size_pos w
    rcases rs with _ | ⟨t,rs⟩
    · exact .nil _
    have ht := T.size_pos t
    rcases rs with _ | ⟨v,rs⟩
    · have len := perm.length_eq
      obtain ⟨y,hy,heavy⟩ := large (by simp_all)
      apply hig_single hy (small_into_other (small _ (by simp)) (missing _ hy) _ heavy)
      simp only [T.sizeL] at hp bound; omega
    have hv := T.size_pos v
    have hr := (forest_size rs).1
    simp only [T.sizeL] at hp bound
    obtain rfl : rs = [] := List.length_eq_zero_iff.mp (by omega)
    rw [other_leaf (by omega : t.size ≤ 1) (small _ (by simp)),other_leaf (by omega : v.size ≤ 1) (small _ (by simp))]
    have len := perm.length_eq
    have enough := many (by simp_all)
    rcases ls with _ | ⟨l,_ | ⟨r,ls⟩⟩ <;> simp_all only [List.length_nil,List.length_cons] <;> try omega
    exact .keep (other_present (missing _ (by simp))) (.keep (other_present (missing _ (by simp))) (.nil _))

theorem uniform_after_eighth {a b d e : Fin 2} {m7 m8 n u : Tree} {c7 c8 cs ss ls : List Tree}
    (p7 : c7.Perm [m7,T.leaf d,T.leaf e]) (p8 : c8.Perm (m8::ss)) (order : cs.Perm (n::u::ls))
    (t78 : T.Emb m7 m8) (t7n : T.Emb m7 n) (t8n : T.Emb m8 n)
    (h78 : ¬ T.Emb (.node b c7) (.node b c8)) (h7 : ¬ T.Emb (.node b c7) (.node b cs))
    (h8 : ¬ T.Emb (.node b c8) (.node b cs)) (bound : T.sizeL ss ≤ 3)
    (mixed : ¬ Monochrome u) (absorb : ∀ s ∈ ss, T.Emb s u)
    (good : ∀ y ∈ ls, ¬ T.Emb (edge a a) y) :
    UniformForest (decide (d = a ∧ e = a ∧ 3 ≤ ss.length)) e ls := by
  classical
  have both (q) : T.Emb (T.leaf q) u := Classical.byContradiction fun h => mixed ⟨q,h⟩
  have miss {d e : Fin 2} (p : c7.Perm [m7,T.leaf d,T.leaf e]) (y) (hy : y ∈ ls) :
      ¬ T.Emb (T.leaf e) y := fun h => h7 (root_perm_hig p order (.keep t7n (.keep (both d) (hig_single hy h))))
  refine ⟨miss p7,?_⟩
  have unique (w rs) (perm : ss.Perm (w::rs)) (mark : T.Emb (T.leaf a) w)
      (v) (hv : v ∈ rs) (da : d = a) (ea : e = a) : ¬ T.Emb (T.leaf a) v := by
    subst d; subst e; intro mark'
    exact h78 (root_perm_hig p7 (p8.trans (perm.cons m8)) (.keep t78 (.keep mark (hig_single hv mark'))))
  by_cases mode : d = a ∧ e = a ∧ 3 ≤ ss.length
  · simp [mode.1,mode.2.1,mode.2.2]
    by_contra! many
    apply h8 (match_eighth p8 order t8n absorb bound (fun w rs p h v hv => unique w rs p h v hv mode.1 mode.2.1)
      (mode.2.1 ▸ miss p7) (fun _ => by omega) (fun h => by have := mode.2.2; omega))
  · simp only [decide_eq_true_eq,ite_eq_right mode]
    intro y hy
    by_contra hn
    have heavy : 2 ≤ y.size := by have := T.size_pos y; omega
    have ea : e = a := colour_of_missing (miss p7 y hy) heavy (good _ hy)
    have da : d = a := colour_of_missing (miss (p7.trans ((List.Perm.swap _ _ []).cons m7)) y hy) heavy (good _ hy)
    apply h8 (match_eighth p8 order t8n absorb bound (fun w rs p h v hv => unique w rs p h v hv da ea)
      (ea ▸ miss p7) (fun h => False.elim (mode ⟨da,ea,h⟩)) (fun _ => ⟨y,hy,heavy⟩))

theorem thin_after_eighth {a b d e : Fin 2} {m7 m8 n u : Tree} {c7 c8 cs ss ls : List Tree}
    (p7 : c7.Perm [m7,T.leaf d,T.leaf e]) (p8 : c8.Perm (m8::ss)) (order : cs.Perm (n::u::ls))
    (t78 : T.Emb m7 m8) (t7n : T.Emb m7 n) (t8n : T.Emb m8 n)
    (h78 : ¬ T.Emb (.node b c7) (.node b c8)) (h7 : ¬ T.Emb (.node b c7) (.node b cs))
    (h8 : ¬ T.Emb (.node b c8) (.node b cs)) (bound : T.sizeL ss ≤ 3)
    (mixed : ¬ Monochrome u) (absorb : ∀ s ∈ ss, T.Emb s u)
    (good : ∀ y ∈ ls, ¬ T.Emb (edge a a) y) : Thin e ls := by
  have h := uniform_after_eighth p7 p8 order t78 t7n t8n h78 h7 h8 bound mixed absorb good
  refine ⟨h.1,?_⟩
  cases mode : decide (d = a ∧ e = a ∧ 3 ≤ ss.length) with
  | true => exact .inl (by simpa only [mode,ite_true] using h.2)
  | false => exact .inr (by simpa only [mode,Bool.false_eq_true,ite_false] using h.2)

end TreeLean.GapOne.Layers
