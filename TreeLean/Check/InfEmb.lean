import TreeLean.Spec.Defs

/-!
# Check: the recursive embedding is Friedman's inf-preserving embedding

Vertices of a tree are addressed by paths (lists of child indices). The ancestor order is
the prefix order, so the infimum of two vertices is the longest common prefix of their paths.
An *inf-preserving embedding* is an injective, label-preserving map on vertices that commutes
with infima. We prove `Emb s t ↔ InfEmb s t`.
-/

namespace TreeLean
namespace T
variable {L : Type}

/-- Root label. -/
def label : T L → L
  | node a _ => a

/-- Subtree at a path, if the path is a vertex of the tree. -/
def at? : T L → List Nat → Option (T L)
  | t, [] => some t
  | node _ ts, i :: p => (ts[i]?).bind (fun t' => at? t' p)

/-- Longest common prefix: the infimum of two vertices. -/
def lcp : List Nat → List Nat → List Nat
  | a :: x, b :: y => if a = b then a :: lcp x y else []
  | _, _ => []

/-- `h` is an injective, label-preserving, inf-preserving map from the vertices of `s`
to the vertices of `t`. -/
structure IsInfEmb (s t : T L) (h : List Nat → List Nat) : Prop where
  map : ∀ p u, s.at? p = some u → ∃ v, t.at? (h p) = some v ∧ v.label = u.label
  inj : ∀ p q u v, s.at? p = some u → s.at? q = some v → h p = h q → p = q
  inf : ∀ p q u v, s.at? p = some u → s.at? q = some v → h (lcp p q) = lcp (h p) (h q)

/-- Friedman's inf-preserving embeddability. -/
def InfEmb (s t : T L) : Prop := ∃ h, IsInfEmb s t h

/-! ## Basic lemmas -/

@[simp] theorem at?_nil (t : T L) : t.at? [] = some t := by
  cases t; rfl

theorem at?_cons (a : L) (ts : List (T L)) (i : Nat) (p : List Nat) :
    (node a ts).at? (i :: p) = (ts[i]?).bind (fun t' => at? t' p) := rfl

theorem at?_cons_eq_some {a : L} {ts : List (T L)} {i : Nat} {p : List Nat} {u : T L} :
    (node a ts).at? (i :: p) = some u ↔ ∃ t', ts[i]? = some t' ∧ t'.at? p = some u := by
  rw [at?_cons]; simp [Option.bind_eq_some_iff]

theorem at?_append {s s' : T L} {π : List Nat} (p : List Nat) (h : s.at? π = some s') :
    s.at? (π ++ p) = s'.at? p := by
  induction π generalizing s with
  | nil => simp at h; subst h; rfl
  | cons i π ih =>
    cases s with | node a ss =>
    obtain ⟨t', h1, h2⟩ := at?_cons_eq_some.mp h
    show (node a ss).at? (i :: (π ++ p)) = _
    rw [at?_cons, h1]; exact ih h2

@[simp] theorem lcp_nil_left (q : List Nat) : lcp [] q = [] := by
  simp [lcp]

@[simp] theorem lcp_cons_self (a : Nat) (x y : List Nat) :
    lcp (a :: x) (a :: y) = a :: lcp x y := by
  simp [lcp]

theorem lcp_cons_ne {a b : Nat} (x y : List Nat) (h : a ≠ b) : lcp (a :: x) (b :: y) = [] := by
  simp [lcp, h]

theorem lcp_append (π p q : List Nat) : lcp (π ++ p) (π ++ q) = π ++ lcp p q := by
  induction π with
  | nil => rfl
  | cons i π ih => simp [ih]

theorem lcp_cons_left {c : Nat} {x y z : List Nat} (h : lcp (c :: x) y = c :: z) :
    ∃ y', y = c :: y' := by
  cases y with
  | nil => simp [lcp] at h
  | cons d y' =>
    by_cases hcd : c = d
    · subst hcd; exact ⟨y', rfl⟩
    · rw [lcp_cons_ne _ _ hcd] at h; cases h

theorem size_le_sizeL {ts : List (T L)} {c : Nat} {t' : T L} (h : ts[c]? = some t') :
    t'.size ≤ sizeL ts := by
  induction ts generalizing c with
  | nil => simp at h
  | cons t ts ih =>
    cases c with
    | zero => simp at h; subst h; simp [sizeL]
    | succ c =>
      simp at h
      have := ih h
      simp [sizeL]; omega

/-! ## `Emb → InfEmb` -/

theorem IsInfEmb.sub {s t : T L} {h : List Nat → List Nat} (hh : IsInfEmb s t h)
    (b : L) {ts : List (T L)} {k : Nat} (hk : ts[k]? = some t) :
    IsInfEmb s (node b ts) (fun p => k :: h p) where
  map := by
    intro p u hp
    obtain ⟨v, hv, hl⟩ := hh.map p u hp
    exact ⟨v, at?_cons_eq_some.mpr ⟨t, hk, hv⟩, hl⟩
  inj := by
    intro p q u v hp hq e
    exact hh.inj p q u v hp hq (List.cons.inj e).2
  inf := by
    intro p q u v hp hq
    show k :: h (lcp p q) = lcp (k :: h p) (k :: h q)
    rw [lcp_cons_self, hh.inf p q u v hp hq]

/-- Map paths through the root by matching children and then applying their vertex maps. -/
def rootMap {m n : Nat} (f : Fin m → Fin n) (H : Fin m → List Nat → List Nat) :
    List Nat → List Nat
  | [] => []
  | i :: p => if hi : i < m then (f ⟨i, hi⟩).val :: H ⟨i, hi⟩ p else []

theorem rootMap_cons {m n : Nat} (f : Fin m → Fin n) (H : Fin m → List Nat → List Nat)
    (i : Nat) (hi : i < m) (p : List Nat) :
    rootMap f H (i :: p) = (f ⟨i, hi⟩).val :: H ⟨i, hi⟩ p := by simp [rootMap, hi]

theorem at?_child_vertex {a : L} {ss : List (T L)} {i : Nat} {p : List Nat} {u : T L}
    (hp : (node a ss).at? (i :: p) = some u) :
    ∃ hi : i < ss.length, (ss.get ⟨i, hi⟩).at? p = some u := by
  obtain ⟨s', h1, h2⟩ := at?_cons_eq_some.mp hp
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h1
  exact ⟨hi, h2⟩

theorem IsInfEmb.root {a : L} {ss ts : List (T L)} {f : Fin ss.length → Fin ts.length}
    (hf : Function.Injective f) {H : Fin ss.length → List Nat → List Nat}
    (hH : ∀ i, IsInfEmb (ss.get i) (ts.get (f i)) (H i)) :
    IsInfEmb (node a ss) (node a ts) (rootMap f H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p u hp
    cases p with
    | nil =>
      simp at hp; subst hp
      exact ⟨node a ts, by simp [rootMap], rfl⟩
    | cons i p =>
      obtain ⟨hi, hp'⟩ := at?_child_vertex hp
      obtain ⟨v, hv, hl⟩ := (hH ⟨i, hi⟩).map p u hp'
      refine ⟨v, ?_, hl⟩
      rw [rootMap_cons f H i hi]
      exact at?_cons_eq_some.mpr ⟨_, by simp, hv⟩
  · intro p q u v hp hq e
    cases p with
    | nil =>
      cases q with
      | nil => rfl
      | cons j q =>
        obtain ⟨hj, _⟩ := at?_child_vertex hq
        rw [rootMap_cons f H j hj] at e; simp [rootMap] at e
    | cons i p =>
      obtain ⟨hi, hp'⟩ := at?_child_vertex hp
      cases q with
      | nil => rw [rootMap_cons f H i hi] at e; simp [rootMap] at e
      | cons j q =>
        obtain ⟨hj, hq'⟩ := at?_child_vertex hq
        rw [rootMap_cons f H i hi, rootMap_cons f H j hj] at e
        obtain ⟨e1, e2⟩ := List.cons.inj e
        have hij : (⟨i, hi⟩ : Fin ss.length) = ⟨j, hj⟩ := hf (Fin.ext e1)
        have hij' : i = j := congrArg Fin.val hij
        subst hij'
        rw [(hH ⟨i, hi⟩).inj p q u v hp' hq' e2]
  · intro p q u v hp hq
    cases p with
    | nil => simp [rootMap]
    | cons i p =>
      obtain ⟨hi, hp'⟩ := at?_child_vertex hp
      cases q with
      | nil => rw [rootMap_cons f H i hi]; simp [lcp, rootMap]
      | cons j q =>
        obtain ⟨hj, hq'⟩ := at?_child_vertex hq
        by_cases hij : i = j
        · subst hij
          rw [lcp_cons_self, rootMap_cons f H i hi, rootMap_cons f H i hi,
            rootMap_cons f H i hi, lcp_cons_self,
            (hH ⟨i, hi⟩).inf p q u v hp' hq']
        · rw [lcp_cons_ne _ _ hij, rootMap_cons f H i hi, rootMap_cons f H j hj,
            lcp_cons_ne _ _ (fun e => hij (congrArg Fin.val (hf (Fin.ext e))))]
          rfl

theorem Emb.toInfEmb {s t : T L} (e : Emb s t) : InfEmb s t := by
  induction e with
  | sub hm _ ih =>
    obtain ⟨h, hh⟩ := ih
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
    exact ⟨_, hh.sub _ hk⟩
  | root a ss ts f hf _ ih =>
    -- choose an embedding for each child
    let H : Fin ss.length → List Nat → List Nat := fun i => Classical.choose (ih i)
    have hH : ∀ i, IsInfEmb (ss.get i) (ts.get (f i)) (H i) := fun i => Classical.choose_spec (ih i)
    exact ⟨_, IsInfEmb.root (f := f) hf hH⟩

/-! ## `InfEmb → Emb` -/

/-- If every image of a vertex below `π` starts with `c`, the map restricts to an
inf-preserving embedding of the subtree at `π` into the `c`-th child. -/
theorem IsInfEmb.descend {s s' t' : T L} {b : L} {ts : List (T L)} {h : List Nat → List Nat}
    (hh : IsInfEmb s (node b ts) h) {π : List Nat} (hπ : s.at? π = some s') {c : Nat}
    (hc : ∀ p u, s'.at? p = some u → ∃ y, h (π ++ p) = c :: y)
    (ht : ts[c]? = some t') :
    IsInfEmb s' t' (fun p => (h (π ++ p)).tail) where
  map := by
    intro p u hp
    obtain ⟨y, hy⟩ := hc p u hp
    obtain ⟨v, hv, hl⟩ := hh.map (π ++ p) u (by rw [at?_append p hπ]; exact hp)
    rw [hy] at hv
    obtain ⟨t'', h1, h2⟩ := at?_cons_eq_some.mp hv
    rw [ht] at h1; cases h1
    exact ⟨v, by simpa [hy] using h2, hl⟩
  inj := by
    intro p q u v hp hq e
    obtain ⟨y1, hy1⟩ := hc p u hp
    obtain ⟨y2, hy2⟩ := hc q v hq
    simp only [hy1, hy2, List.tail_cons] at e
    have := hh.inj (π ++ p) (π ++ q) u v (by rw [at?_append p hπ]; exact hp)
      (by rw [at?_append q hπ]; exact hq) (by rw [hy1, hy2, e])
    exact List.append_cancel_left this
  inf := by
    intro p q u v hp hq
    obtain ⟨y1, hy1⟩ := hc p u hp
    obtain ⟨y2, hy2⟩ := hc q v hq
    have := hh.inf (π ++ p) (π ++ q) u v (by rw [at?_append p hπ]; exact hp)
      (by rw [at?_append q hπ]; exact hq)
    rw [lcp_append, hy1, hy2, lcp_cons_self] at this
    simp only [hy1, hy2, List.tail_cons, this]

theorem at?_child (a : L) (ss : List (T L)) (i : Fin ss.length) :
    (node a ss).at? [i.val] = some (ss.get i) := by rw [at?_cons]; simp

/-- A root-preserving infimum embedding sends distinct children into distinct branches. -/
theorem IsInfEmb.matchChildren {a b : L} {ss ts : List (T L)} {h : List Nat → List Nat}
    (hh : IsInfEmb (node a ss) (node b ts) h) (hr : h [] = []) :
    ∃ f : Fin ss.length → Fin ts.length, Function.Injective f ∧
      ∀ i, ∃ z, h [i.val] = (f i).val :: z := by
  -- each child root goes to a vertex inside some child of `t`
  have hex : ∀ i : Fin ss.length, ∃ c : Fin ts.length, ∃ z, h [i.val] = c.val :: z := by
    intro i
    cases hi : h [i.val] with
    | nil =>
      have := hh.inj [i.val] [] _ _ (at?_child a ss i) (at?_nil _) (hi.trans hr.symm)
      cases this
    | cons c z =>
      obtain ⟨v, hv, _⟩ := hh.map [i.val] _ (at?_child a ss i)
      rw [hi] at hv
      obtain ⟨t', h1, _⟩ := at?_cons_eq_some.mp hv
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp h1
      exact ⟨⟨c, hlt⟩, z, rfl⟩
  let f : Fin ss.length → Fin ts.length := fun i => Classical.choose (hex i)
  have hf : ∀ i, ∃ z, h [i.val] = (f i).val :: z := fun i => Classical.choose_spec (hex i)
  refine ⟨f, ?_, hf⟩
  intro i j e
  apply Fin.ext
  apply Classical.byContradiction
  intro hne
  obtain ⟨z1, hz1⟩ := hf i
  obtain ⟨z2, hz2⟩ := hf j
  have := hh.inf [i.val] [j.val] _ _ (at?_child a ss i) (at?_child a ss j)
  rw [lcp_cons_ne _ _ hne, hr, hz1, hz2, e, lcp_cons_self] at this
  cases this

/-- Every vertex below a child maps into the branch containing the child's image. -/
theorem IsInfEmb.child_branch {a b : L} {ss ts : List (T L)} {h : List Nat → List Nat}
    (hh : IsInfEmb (node a ss) (node b ts) h) (i : Fin ss.length) {k : Nat} {z : List Nat}
    (hz : h [i.val] = k :: z) (p : List Nat) (u : T L) (hp : (ss.get i).at? p = some u) :
    ∃ y, h ([i.val] ++ p) = k :: y := by
  have hi := at?_child a ss i
  have hp' : (node a ss).at? ([i.val] ++ p) = some u := by rw [at?_append p hi]; exact hp
  have he := hh.inf [i.val] ([i.val] ++ p) _ u hi hp'
  have hl : lcp [i.val] ([i.val] ++ p) = [i.val] := by
    change lcp (i.val :: []) (i.val :: p) = _
    rw [lcp_cons_self, lcp_nil_left]
  rw [hl, hz] at he
  exact lcp_cons_left he.symm

theorem InfEmb.toEmb_aux : ∀ (n : Nat) (t : T L), t.size ≤ n →
    ∀ (s : T L) (h : List Nat → List Nat), IsInfEmb s t h → Emb s t := by
  intro n
  induction n with
  | zero => intro t ht; cases t; simp [size] at ht
  | succ n ih =>
    intro t ht s h hh
    cases t with | node b ts =>
    have hts : sizeL ts ≤ n := by simp [size] at ht; omega
    cases hr : h [] with
    | cons k r' =>
      -- the root of `s` goes strictly below the root of `t`: everything lands in child `k`
      have hc : ∀ p u, s.at? p = some u → ∃ y, h ([] ++ p) = k :: y := by
        intro p u hp
        have := hh.inf [] p s u (at?_nil s) hp
        rw [lcp_nil_left, hr] at this
        exact lcp_cons_left this.symm
      obtain ⟨v, hv, _⟩ := hh.map [] s (at?_nil s)
      rw [hr] at hv
      obtain ⟨t', h1, _⟩ := at?_cons_eq_some.mp hv
      have hd := hh.descend (at?_nil s) hc h1
      exact Emb.sub (List.mem_of_getElem? h1)
        (ih t' (Nat.le_trans (size_le_sizeL h1) hts) s _ hd)
    | nil =>
      cases s with | node a ss =>
      -- labels agree
      obtain ⟨v, hv, hl⟩ := hh.map [] _ (at?_nil _)
      rw [hr] at hv; simp at hv; subst hv
      have hab : b = a := hl
      subst hab
      obtain ⟨f, hf, hpath⟩ := hh.matchChildren hr
      refine Emb.root b ss ts f hf ?_
      intro i
      obtain ⟨z, hz⟩ := hpath i
      have ht' : ts[(f i).val]? = some (ts.get (f i)) := by simp
      have hd := hh.descend (at?_child b ss i) (hh.child_branch i hz) ht'
      exact ih _ (Nat.le_trans (size_le_sizeL ht') hts) _ _ hd

theorem InfEmb.toEmb {s t : T L} (e : InfEmb s t) : Emb s t := by
  obtain ⟨h, hh⟩ := e
  exact InfEmb.toEmb_aux t.size t (Nat.le_refl _) s h hh

/-- The recursive embedding relation coincides with Friedman's inf-preserving embeddability. -/
theorem emb_iff_infEmb {s t : T L} : Emb s t ↔ InfEmb s t :=
  ⟨Emb.toInfEmb, InfEmb.toEmb⟩

end T
end TreeLean
