import TreeLean.C.OneLabelSlopeExact
import TreeLean.C.CapWindow
import TreeLean.Check.Small

/-! # One-colour bad sequences with a prescribed star as first tree -/

namespace TreeLean.C.OneLabel

/-- A root with exactly `n` leaf children. -/
def star (n : ℕ) : T Unit := .node () (List.replicate n (T.leaf ()))

theorem size_star (n : ℕ) : (star n).size = n+1 := by
  have hs : T.sizeL (List.replicate n (T.leaf ())) = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, T.sizeL, T.leaf, T.size, ih, Nat.add_comm]
  simp [star, T.size, hs, Nat.add_comm]

private theorem star_at_root (n : ℕ) (cs : List (T Unit)) (h : n ≤ cs.length) :
    T.Emb (star n) (.node () cs) := by
  unfold star
  let f : Fin (List.replicate n (T.leaf ())).length → Fin cs.length :=
    fun i => ⟨i.val, lt_of_lt_of_le (by simpa using i.isLt) h⟩
  apply T.Emb.root _ _ _ f
  · intro i j hij
    exact Fin.ext (congrArg (fun x : Fin cs.length => x.val) hij)
  · intro i
    have eqleaf : (List.replicate n (T.leaf ())).get i = T.leaf () :=
      List.eq_of_mem_replicate (List.get_mem _ _)
    rw [eqleaf]
    cases cs.get (f i) with
    | node a ds => exact T.emb_leaf_root a ds

/-- The entire residual of the star with `d+1` leaves, with the original size norm. -/
theorem avoids_star_iff (d : ℕ) : ∀ t : T Unit, (¬ T.Emb (star (d+1)) t) ↔ ArityLE d t
  | .node a cs => by
    constructor
    · intro h
      apply ArityLE.node
      · by_contra! hlt
        exact h (star_at_root (d+1) cs (by omega))
      · intro c hc
        exact (avoids_star_iff d c).mp (fun he => h (.sub hc he))
    · intro ha he
      cases ha with
      | node _ _ hd hcs =>
        cases he with
        | sub hc hsub => exact (avoids_star_iff d _).mpr (hcs _ hc) hsub
        | root _ _ _ f hf _ =>
          have hint := Fintype.card_le_of_injective f hf
          simp at hint
          omega
termination_by t => sizeOf t
decreasing_by all_goals have := List.sizeOf_lt_of_mem hc; simp_wf; omega

theorem badW_cons_iff (N : ℕ) (z : T Unit) (xs : List (T Unit)) :
    BadW N (z :: xs) ↔ z.size ≤ N+1 ∧ BadW (N+1) xs ∧ ∀ t ∈ xs, ¬ T.Emb z t := by
  constructor
  · intro h
    refine ⟨by simpa [Nat.add_comm] using h.size_le 0 (by simp), ⟨?_, ?_⟩, ?_⟩
    · intro i hi
      have hs := h.size_le (i+1) (by simpa using hi)
      change xs[i].size ≤ i+1+1+N at hs
      omega
    · intro i j hj hij
      exact h.no_emb (i+1) (j+1) (by simpa using hj) (by omega)
    · intro t ht
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
      exact h.no_emb 0 (i.val+1) (by simp) (by omega)
  · rintro ⟨hz, ht, ha⟩
    constructor
    · intro i hi
      cases i with
      | zero => simpa [Nat.add_comm] using hz
      | succ i => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                    ht.size_le i (by simpa using hi)
    · intro i j hj hij
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero => exact ha _ (List.getElem_mem (by simpa using hj : j < xs.length))
        | succ i => exact ht.no_emb i j (by simpa using hj) (by omega)

/-- The maximum length with every tree of branching degree at most `d`. -/
noncomputable def boundedLength (d N : ℕ) : ℕ :=
  sSup {m | ∃ xs : List (T Unit), BadW N xs ∧ (∀ t ∈ xs, ArityLE d t) ∧ xs.length = m}

theorem boundedLength_greatest (d N : ℕ) :
    IsGreatest {m | ∃ xs : List (T Unit), BadW N xs ∧ (∀ t ∈ xs, ArityLE d t) ∧ xs.length = m}
      (boundedLength d N) := by
  let A : Set ℕ := {m | ∃ xs : List (T Unit), BadW N xs ∧ (∀ t ∈ xs, ArityLE d t) ∧ xs.length = m}
  have hne : A.Nonempty := ⟨0, [], ⟨by simp, by simp⟩, by simp, rfl⟩
  obtain ⟨m, hm, -⟩ := weak_tree_sandwich N
  have hb : BddAbove A := ⟨m, fun _ ⟨xs, hx, _, he⟩ => he ▸ hm.2 _ hx⟩
  exact ⟨Nat.sSup_mem hne hb, fun _ h => le_csSup hb h⟩

/-- Exact longest length (including the initial star) for every legal positive degree. -/
theorem star_first_max {d N : ℕ} (h : d+1 ≤ N) :
    IsGreatest {m | ∃ xs, BadW N (star (d+1) :: xs) ∧ xs.length+1 = m}
      (boundedLength d (N+1) + 1) := by
  obtain ⟨⟨xs, hb, ha, he⟩, hm⟩ := boundedLength_greatest d (N+1)
  constructor
  · refine ⟨xs, (badW_cons_iff ..).2 ⟨by rw [size_star]; omega, hb, ?_⟩, by omega⟩
    exact fun t ht => (avoids_star_iff d t).2 (ha t ht)
  · rintro _ ⟨ys, hy, rfl⟩
    obtain ⟨_, hb, ha⟩ := (badW_cons_iff ..).1 hy
    exact Nat.succ_le_succ (hm ⟨ys, hb, fun t ht => (avoids_star_iff d t).1 (ha t ht), rfl⟩)

end TreeLean.C.OneLabel

namespace TreeLean.C.OneLabel

open VT

private theorem pl_units (n : ℕ) :
    pl 0 [none] (List.replicate n []) = List.replicate n [none] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, pl, ih]

/-- A high-arity cap codes literally as a star, before any size estimate. -/
theorem map_E4_cap {k : ℕ} (hk : 2 ≤ k) :
    T.map (fun _ => ()) (E4 0 (cap k)) = star (k+2) := by
  have hcl : cl4 0 VT.one = [none] := by rw [VT.one, cl4_phi]; rfl
  have hmap : (List.replicate k VT.zero).map (cl4 0) = List.replicate k [] := by
    simp [cl4_zero]
  have hflat : (List.replicate k ([] : List (Option (T (Fin 1))))).flatten = [] := by
    exact List.flatten_eq_nil_iff.mpr (fun _ h => List.eq_of_mem_replicate h)
  unfold E4 cap
  rw [cl4_phi]
  simp only [List.all_cons, show VT.one.isZ = false from rfl, Bool.false_and, Bool.false_eq_true,
    and_false, ↓reduceIte, List.length_cons, List.length_replicate,
    show ¬ (k+1 < 3) by omega, List.map_cons, hcl, hmap,
    List.flatten_cons, hflat, cl4_zero, List.append_nil]
  rw [pl]
  simp only [List.nil_append, pl_units, List.cons_append]
  rw [← List.replicate_succ', ← List.replicate_succ]
  simp only [List.filterMap_replicate_of_some (show rho 0 [none] = some (leaf1 0) from rfl)]
  simp only [SW2, nNone, path2, List.filterMap_cons, id_eq, List.filterMap_nil, comb2]
  simp only [T.map_node, List.map_replicate, star]
  rfl

/-- The implementation's initial norm budget depends on `N`, but the ordinal
ceiling after playing `z` only uses the largest branching degree in `z`. -/
theorem first_degree_capLength {N d : ℕ} {z : T Unit} {xs : List (T Unit)}
    (hb : BadW N (z :: xs)) (hd : ArityLE d z) (hdN : d ≤ N+1) :
    (z :: xs).length ≤ capLength (max 1 (d-1)+1) (128*(N+2)) := by
  let k := max 1 (d-1)
  have hz := ((badW_cons_iff ..).1 hb).1
  have ht := tail_length z (N+1) hz xs (fun j => N+j+2) (fun i j hij hj => hb.no_emb i j hj hij)
    (fun j hj => by
      have h := hb.size_le (j+1) (by simpa using hj)
      change xs[j].size ≤ j+1+1+N at h
      omega) (cap k).repr (residual_lt_cap hd).le
  change xs.length ≤ Gf (weakControl N) 0 (cap k).repr at ht
  have hn : ts (cap k) ≤ clock N 0 := by
    rw [cap_norm]
    exact (show 3*k+9 ≤ 32*(N+2) by dsimp [k]; omega).trans (Nat.lt_two_pow_self).le
  have hfirst : 1 + Gf (weakControl N) 0 (cap k).repr ≤ capLength (k+1) (128*(N+2)) := by
    simpa only [capLength, Mt_cap, cap_norm] using controlled_le_padded N _ (weakControl_le_clock N)
      (cap_nf k) (cap_nf (k+1)) hn (cap_lt_next k)
  exact (show (z :: xs).length ≤ 1 + Gf (weakControl N) 0 (cap k).repr by simp; omega).trans hfirst

/-- A logarithmically iterated offset suffices for a first tree of degree at most `d`. -/
theorem first_degree_length {N d : ℕ} {z : T Unit} {xs : List (T Unit)}
    (hb : BadW N (z :: xs)) (hd : ArityLE d z) (hdN : d ≤ N+1) :
    (z :: xs).length ≤ svoLength (3*(max 1 (d-1) + 1 + (logStar N+1)/2) + 235659) := by
  let k := max 1 (d-1)
  let r := (logStar N+1)/2
  have hiter := capLength_iterate r (k+1) N 1 ((logStar_le_iff N (2*r)).1 (by dsimp [r]; omega))
  have htop := Mt_two_lt_levelBase 0 (cap_lt_svo (k+1+r))
  have hpad : padT (128*(1+2)) = 235650 := by decide
  apply ((first_degree_capLength hb hd hdN).trans hiter).trans
  unfold capLength svoLength
  rw [hpad]
  apply (Gc_mono_right 7 _ 0 htop).trans
  apply Gc_mono_x
  dsimp [r, k]
  omega

/-- A counterexample to this fixed additive upper bound must have almost all
of the first tree's vertex budget in the children of one vertex. -/
theorem constant_bound_of_degree_slack {N d : ℕ} {z : T Unit} {xs : List (T Unit)}
    (hb : BadW N (z :: xs)) (hd : ArityLE d z) (h : max 1 (d-1) + 1 + (logStar N+1)/2 ≤ N) :
    (z :: xs).length ≤ svoLength (3*N + 235659) :=
  (first_degree_length hb hd (by omega)).trans (Gc_mono_x 7 0 (by omega) _)

/-- Applied after one move, the degree test rules out low-degree second moves
even when the first move spends the whole budget on a star. -/
theorem constant_bound_of_second_degree_slack {N d : ℕ} {first z : T Unit} {xs : List (T Unit)}
    (hb : BadW N (first :: z :: xs)) (hd : ArityLE d z)
    (h : max 1 (d-1) + 1 + (logStar (N+1)+1)/2 ≤ N+1) :
    (first :: z :: xs).length ≤ svoLength (3*N + 235664) := by
  have ht := constant_bound_of_degree_slack ((badW_cons_iff ..).1 hb).2.1 hd h
  have hg : svoLength (3*(N+1)+235659) < svoLength (3*(N+1)+235659+2) :=
    FiniteLabel.hardy_add_two 0 _
  rw [show 3*(N+1)+235659+2 = 3*N+235664 by omega] at hg
  exact Nat.succ_le_of_lt (ht.trans_lt hg)

end TreeLean.C.OneLabel
