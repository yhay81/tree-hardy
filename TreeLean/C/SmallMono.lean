import TreeLean.C.ChainLayers

namespace TreeLean.GapOne.Layers

private abbrev ML := T.leaf (0 : Fin 1)
private abbrev MF := T.node (0 : Fin 1) [ML, ML]

private theorem ml_le (t : Mono) : T.Emb ML t := by
  obtain ⟨d,ds⟩ := t; obtain rfl := Fin.eq_zero d; exact T.emb_leaf_root _ _

private theorem ml_eq {t : Mono} (ht : t.size ≤ 1) : t = ML := by
  obtain ⟨d,ds⟩ := t
  rw [T.eq_nil_of_size_le_one ht,Fin.eq_zero d]

private theorem unary_into {L : Type} {a : L} {u v : T L} {ds : List (T L)} (hv : v ∈ ds)
    (he : T.Emb u v) : T.Emb (.node a [u]) (.node a ds) := by
  obtain ⟨i,rfl⟩ := List.get_of_mem hv
  exact .root _ _ _ (fun _ => i) (fun x y _ => (Fin.eq_zero x).trans (Fin.eq_zero y).symm)
    (fun j => by obtain rfl := Fin.eq_zero j; exact he)

private theorem fork_arity_mono {ds : List Mono} (hn : ¬ T.Emb MF (.node 0 ds)) : ds.length ≤ 1 := by
  rcases ds with _ | ⟨u,ds⟩
  · simp
  rcases ds with _ | ⟨v,ds⟩
  · simp
  apply False.elim (hn ?_)
  refine .root _ _ _ (fun i => ⟨i.val,by have := i.isLt; simp at *; omega⟩)
    (fun i j he => Fin.ext (congrArg (fun q : Fin (u::v::ds).length => q.val) he)) ?_
  intro i; fin_cases i <;> exact ml_le _

private theorem paths_compare (n : ℕ) (s t : Mono) (hn : s.size ≤ n)
    (hs : ¬ T.Emb MF s) (ht : ¬ T.Emb MF t) (h : s.size ≤ t.size) : T.Emb s t := by
  induction n generalizing s t with
  | zero => have := T.size_pos s; omega
  | succ n ih =>
    obtain ⟨a,cs⟩ := s; obtain ⟨b,ds⟩ := t
    obtain rfl := Fin.eq_zero a; obtain rfl := Fin.eq_zero b
    have hc := fork_arity_mono hs
    have hd := fork_arity_mono ht
    rcases cs with _ | ⟨x,cs⟩
    · exact T.emb_leaf_root _ _
    obtain rfl : cs = [] := by simpa using hc
    rcases ds with _ | ⟨y,ds⟩
    · have := T.size_pos x; simp [T.size,T.sizeL] at h; omega
    obtain rfl : ds = [] := by simpa using hd
    apply unary_into (by simp : y ∈ [y])
    apply ih x y (by simp [T.size,T.sizeL] at hn; omega) (fun he => hs (.sub (by simp) he)) (fun he => ht (.sub (by simp) he))
    simp [T.size,T.sizeL] at h; omega

private theorem stars_compare {s t : Mono}
    (hs : ∀ a cs, s = T.node a cs → ∀ u ∈ cs, u = ML)
    (ht : ∀ a cs, t = T.node a cs → ∀ u ∈ cs, u = ML) (h : s.size ≤ t.size) : T.Emb s t := by
  obtain ⟨a,cs⟩ := s; obtain ⟨b,ds⟩ := t
  obtain rfl := Fin.eq_zero a; obtain rfl := Fin.eq_zero b
  have size_star (xs : List Mono) (hx : ∀ u ∈ xs, u = ML) : T.sizeL xs = xs.length := by
    induction xs with
    | nil => rfl
    | cons u xs ih =>
      have h1 := hx u (by simp)
      have h2 := ih (fun v hv => hx v (by simp [hv]))
      simp [T.sizeL,h1,h2,ML,T.leaf,T.size,Nat.add_comm]
  have hcs := hs 0 cs rfl; have hds := ht 0 ds rfl
  simp only [T.size,size_star cs hcs,size_star ds hds] at h
  exact .root _ _ _ (Fin.castLE (by omega)) (Fin.castLE_injective _) (fun i => by
    rw [hcs _ (List.get_mem ..)]; exact ml_le _)

/-- Avoiding any one-colour tree of at most three vertices makes vertex count
order-reflecting. The binary fork leaves paths; unary prohibitions leave stars. -/
theorem small_mono_compare (z : Mono) (hz : z.size ≤ 3) {s t : Mono}
    (hs : ¬ T.Emb z s) (ht : ¬ T.Emb z t) (h : s.size ≤ t.size) : T.Emb s t := by
  obtain ⟨d,cs⟩ := z; obtain rfl := Fin.eq_zero d
  rcases cs with _ | ⟨c,cs⟩
  · exact (hs (ml_le s)).elim
  rcases cs with _ | ⟨v,cs⟩
  · have hc : c.size ≤ 2 := by simp [T.size,T.sizeL] at hz; omega
    have star {w : Mono} (hw : ¬ T.Emb (T.node 0 [c]) w) (a cs) (heq : w = .node a cs)
        (u) (hu : u ∈ cs) : u = ML := by
      subst w; obtain rfl := Fin.eq_zero a
      obtain ⟨b,ds⟩ := u; obtain rfl := Fin.eq_zero b
      cases ds with
      | nil => rfl
      | cons v vs =>
        apply False.elim (hw (unary_into hu ?_))
        rcases OrdinaryDiagonal.second_shapes hc with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,j,h,_⟩
        · obtain rfl := Fin.eq_zero k; exact ml_le _
        · obtain rfl := Fin.eq_zero k; exact unary_into (List.mem_cons_self ..) (ml_le v)
        · exact (h (Subsingleton.elim ..)).elim
    exact stars_compare (star hs) (star ht) h
  · have h1 := T.size_pos c; have h2 := T.size_pos v
    simp only [T.size,T.sizeL] at hz
    have hr : cs = [] := List.length_eq_zero_iff.mp (by have := (forest_size cs).1; omega)
    obtain rfl := ml_eq (by omega : c.size ≤ 1)
    obtain rfl := ml_eq (by omega : v.size ≤ 1)
    subst cs; exact paths_compare s.size s t le_rfl hs ht h

end TreeLean.GapOne.Layers
