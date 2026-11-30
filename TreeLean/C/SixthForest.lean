import TreeLean.C.SixthSibling

namespace TreeLean.GapOne.Layers
open C C.OneLabel OrdinaryDiagonal Ordinal

private theorem perm_indices {X : Type} {s t : List X} (h : s.Perm t) :
    ∃ f : Fin s.length → Fin t.length, Function.Injective f ∧ ∀ i, t.get (f i) = s.get i := by
  induction h with
  | nil => exact ⟨id,Function.injective_id,by simp⟩
  | cons a _ ih =>
    obtain ⟨f,inj,he⟩ := ih
    refine ⟨Fin.cons 0 (fun i => (f i).succ),?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all [Fin.cons,Ne.symm (Fin.succ_ne_zero _)] <;> first | exact fun h => inj h | exact fun h => False.elim ((Fin.succ_ne_zero _) h.symm)
    · intro i; cases i using Fin.cases with
      | zero => rfl
      | succ i => exact he i
  | swap a b rest =>
    let f : Fin (rest.length+2) → Fin (rest.length+2) := Fin.cons 1 (Fin.cons 0 (fun i => i.succ.succ))
    refine ⟨f,?_,?_⟩
    · have inv : ∀ i, f (f i) = i := by
        intro i; cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases <;> rfl
      exact Function.LeftInverse.injective inv
    · intro i; cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
  | trans _ _ i1 i2 =>
    obtain ⟨f,fi,fh⟩ := i1; obtain ⟨g,gi,gh⟩ := i2
    exact ⟨g ∘ f,gi.comp fi,fun i => (gh _).trans (fh i)⟩

theorem root_perm_hig {b : Fin 2} {cs ds ss ts : List Tree} (hc : cs.Perm ss) (hd : ds.Perm ts)
    (h : HigI T.Emb ss ts) : T.Emb (.node b cs) (.node b ds) := by
  obtain ⟨f,fi,fh⟩ := perm_indices hc
  obtain ⟨g,gi,gh⟩ := h.toHig
  obtain ⟨k,ki,kh⟩ := perm_indices hd.symm
  exact .root _ _ _ (k ∘ g ∘ f) (ki.comp (gi.injective.comp fi))
    fun i => (fh i) ▸ ((kh (g (f i))).symm ▸ gh (f i))

theorem split_child {t : Tree} {cs : List Tree} (h : t ∈ cs) : ∃ rest, cs.Perm (t::rest) := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem h
  exact ⟨l++r,List.perm_middle⟩

theorem sizeL_perm {cs ds : List Tree} (h : cs.Perm ds) : T.sizeL cs = T.sizeL ds := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [T.sizeL,ih]
  | swap => simp only [T.sizeL]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Forest codes use the list order only to prove reflection into the
unordered children of the original tree. -/
theorem forest_reflect {N : Nm} {c : Tree → C.U} {xs ys : List Tree}
    (h : le (wordN N) (chain (xs.map c)) (chain (ys.map c)))
    (hr : ∀ u ∈ xs, ∀ v ∈ ys, le N (c u) (c v) → T.Emb u v) : HigI T.Emb xs ys :=
  HigI.of_map (higI_of_le_chain N _ _ h _ _ rfl rfl) hr

theorem forest_size_bound {c : Tree → C.U} {n : ℕ} (h : ∀ t, (c t).size ≤ n*t.size) (xs : List Tree) :
    (chain (xs.map c)).size ≤ 2+(n+1)*T.sizeL xs := by
  rw [NatRes.size_chain,List.map_map]
  induction xs with
  | nil => simp [T.sizeL]
  | cons u us ih =>
    simp only [List.map_cons,List.sum_cons,T.sizeL,Nat.mul_add,Function.comp_apply]
    have hu := h u; have hp := T.size_pos u
    rw [Nat.add_mul,one_mul]; omega

end TreeLean.GapOne.Layers
