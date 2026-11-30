import TreeLean.C.OneLabelResidual
import TreeLean.Proof.Padding

/-!
# A small Veblen normal form above the first residual

If the forbidden tree has degree at most `d`, take `k = max 1 (d-1)`. Its
residual has ordinal strictly below the level-zero Veblen term with arguments
`1, 0, …, 0` (`k` zeros) and final argument zero. Its norm is `3*k+9`.
The proof uses closure under Veblen functions of bounded arity.
-/

open Ordinal
namespace TreeLean.C.OneLabel

/-- A level-zero term, with a leading one and `k` zero arguments. -/
def cap (k : ℕ) := VT.phi 0 (VT.one :: List.replicate k VT.zero) VT.zero

theorem cap_repr (k : ℕ) :
    (cap k).repr = Phi (levelBase 0) (1 :: List.replicate k 0) 0 := by
  simp [cap, repr_phi, repr_one1, repr_zero]

theorem cap_fix (k : ℕ) : ω ^ (cap k).repr = (cap k).repr := by
  rw [cap_repr]
  exact Phi_fix_of_ne (nf_levelBase 0) 0 _ ⟨1, by simp, one_ne_zero⟩

theorem cap_pos (k : ℕ) : 0 < (cap k).repr := repr_phi_pos _ _ _

private theorem omega0_le_cap (k : ℕ) : ω ≤ (cap k).repr :=
  (left_le_opow _ (cap_pos k)).trans_eq (cap_fix k)

private theorem one_lt_cap (k : ℕ) : 1 < (cap k).repr := by
  simpa using succ_lt_fix (cap_fix k) (cap_pos k)

theorem cap_nf (k : ℕ) : NF (cap k) := by
  apply (NF_phi_iff ..).2
  refine ⟨fun a ha => ?_, NF_zero, ?_, by simp [VT.one]⟩
  · rcases List.mem_cons.1 ha with rfl | h
    · exact ⟨NF_one1, by rw [repr_one1]; exact one_lt_cap k⟩
    · obtain rfl := List.eq_of_mem_replicate h
      exact ⟨NF_zero, by rw [repr_zero]; exact cap_pos k⟩
  · rw [repr_zero]; exact cap_pos k

theorem cap_norm (k : ℕ) : ts (cap k) = 3 * k + 9 := by
  simp [cap, ts_phi, ts_one, show ts VT.zero = 0 by rw [ts]]
  omega

theorem cap_lt_svo (k : ℕ) : (cap k).repr < levelBase 1 0 := by
  rw [cap_repr]
  have hε := levelBase_eps 0 0
  have h0 := (nf_levelBase 1).2
  have h1 : 1 < levelBase 1 0 := by simpa using succ_lt_fix hε h0
  apply Phi_lt_of_fp _ (nf_levelBase 0) (lift_fix_of_lt (by decide : 0 < 1) 0 _)
  · intro a ha
    rcases List.mem_cons.1 ha with rfl | h
    · exact h1
    · obtain rfl := List.eq_of_mem_replicate h; exact h0
  · exact h0

/-- Insert leading zeros so that the first differing argument is 0 versus 1. -/
theorem phi_lt_cap {k : ℕ} (as : List Ordinal.{0}) {γ : Ordinal.{0}}
    (hl : as.length ≤ k) (ha : ∀ a ∈ as, a < (cap k).repr) (hg : γ < (cap k).repr) :
    Phi (levelBase 0) as γ < (cap k).repr := by
  let padded := List.replicate (k - as.length) (0 : Ordinal.{0}) ++ as
  have h : Phi (levelBase 0) (0 :: padded) γ < (cap k).repr := by
    rw [cap_repr]
    apply Phi_lt_Phi_of_lt (nf_levelBase 0) (zero_lt_one : (0 : Ordinal.{0}) < 1)
    · simp [padded]; omega
    · intro x hx
      rw [← cap_repr]
      rcases List.mem_append.1 hx with hx | hx
      · obtain rfl := List.eq_of_mem_replicate hx; exact cap_pos k
      · exact ha _ hx
    · rwa [← cap_repr]
  simpa only [Phi_zero_cons, padded, Phi_replicate_zero] using h

/-- The next arity gives a strictly larger fixed point at a cost of three norm units. -/
theorem cap_lt_next (k : ℕ) : (cap k).repr < (cap (k+1)).repr := by
  rw [cap_repr k]
  apply phi_lt_cap
  · simp
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact one_lt_cap _
    · obtain rfl := List.eq_of_mem_replicate hx; exact cap_pos _
  · exact cap_pos _

theorem Mt_cap (k : ℕ) : Mt (cap k) = cap k := by
  simp [Mt, not_lt.2 (omega0_le_cap k), cap_fix k]

private theorem tree_lt_cap {k : ℕ} (as : List Ordinal.{0}) (hl : as.length ≤ k+1)
    (ha : ∀ a ∈ as, a < (cap k).repr) : oT 0 as < (cap k).repr := by
  apply phi_lt_cap
  · simp; omega
  · exact fun _ hx => ha _ (List.mem_of_mem_drop (List.mem_reverse.1 hx))
  · exact succ_lt_fix (cap_fix k) (naddL_lt_fix (cap_fix k) ha)

theorem names_below {R : Ordinal.{0}} {xs : List Nm} (hx : ∀ x ∈ xs, o x < R) :
    ∀ a ∈ oL xs, a < R := by
  simpa [oL_eq] using hx

theorem prefix_below {R : Ordinal.{0}} (hR : ω ^ R = R) (ws rest : List Nm)
    (hw : ∀ w ∈ ws, o w < R) (hr : ∀ w ∈ rest, o w < R) :
    ∀ x ∈ prefixLabels ws rest, o x < R := by
  induction rest generalizing ws with
  | nil => simp [prefixLabels]
  | cons w rest ih =>
    have hws : ∀ v ∈ ws ++ [w], o v < R := by
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hw v hv
      · obtain rfl := List.mem_singleton.1 hv; exact hr _ (by simp)
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h
    · apply naddL_lt_fix hR
      apply names_below
      intro v hv
      rcases List.mem_cons.1 hv with rfl | h
      · exact zero_le.trans_lt (one_lt_of_fix hR)
      · obtain rfl := List.mem_singleton.1 h
        apply opow_lt_fix hR
        apply naddL_lt_fix hR
        simpa using fun a ha => opow_lt_fix hR (names_below hws a ha)
    · exact ih _ hws (fun v hv => hr v (List.mem_cons_of_mem _ hv)) _ h

/-- Every vertex, at any depth, has at most `d` children. -/
inductive ArityLE {L : Type} (d : ℕ) : T L → Prop where
  | node (a : L) (cs : List (T L)) (arity : cs.length ≤ d)
      (children : ∀ c ∈ cs, ArityLE d c) : ArityLE d (.node a cs)

/-- Width controls the normal-form majorant, independently of the tree's height. -/
private theorem residual_lt_cap_aux {L : Type} {d k : ℕ} {t : T L} (h : ArityLE d t)
    (hk : 1 ≤ k) (hd : d ≤ k+1) : o (residual t) < (cap k).repr := by
  induction h with
  | node a cs hc _ ih =>
    rw [residual_eq, o_tree, Finset.card_empty]
    apply tree_lt_cap
    · simp [oL_eq, prefixLabels_length]; omega
    · apply names_below
      apply prefix_below (cap_fix k) _ _ (by simp)
      intro w hw
      obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hw
      rw [o_wordN]
      apply tree_lt_cap
      · simp; omega
      · simpa using And.intro (one_lt_cap k) (ih c hc')

/-- Only the degree of the forbidden tree enters this ordinal bound. -/
theorem residual_lt_cap {L : Type} {d : ℕ} {t : T L} (h : ArityLE d t) :
    o (residual t) < (cap (max 1 (d-1))).repr :=
  residual_lt_cap_aux h (by omega) (by omega)

/-- For a binary forbidden tree, even the residual in the unrestricted ambient order lies below Γ₀. -/
theorem binary_residual_lt_gamma {L : Type} {t : T L} (h : ArityLE 2 t) :
    o (residual t) < Γ₀ := by
  have hh := residual_lt_cap_aux (k := 1) h (by decide) (by decide)
  rw [cap_repr] at hh
  change o (residual t) < Phi (fun x => ω ^ x) [1, 0] 0 at hh
  rwa [Phi_one_zero] at hh

private theorem forest_sizes {L : Type} (cs : List (T L)) :
    cs.length ≤ T.sizeL cs ∧ ∀ c ∈ cs, c.size ≤ T.sizeL cs := by
  induction cs with
  | nil => simp [T.sizeL]
  | cons c cs ih =>
    have hp : 0 < c.size := by cases c; simp [T.size]
    simp only [List.length_cons, T.sizeL, List.mem_cons, forall_eq_or_imp]
    refine ⟨by omega, by omega, fun x hx => ?_⟩
    have := ih.2 x hx
    omega

theorem arity_of_size {L : Type} : ∀ (t : T L) (n : ℕ), t.size ≤ n → ArityLE n t
  | .node a cs, n, h => by
    simp only [T.size] at h
    apply ArityLE.node
    · have := (forest_sizes cs).1; omega
    · intro c hc
      exact arity_of_size c n (by have := (forest_sizes cs).2 c hc; omega)
termination_by t _ _ => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hc; simp_wf; omega

theorem residual_lt_size_bound {L : Type} (t : T L) (n : ℕ) (hn : t.size ≤ n) :
    o (residual t) < (cap n).repr := by
  have hs : 0 < t.size := by cases t; simp [T.size]
  exact residual_lt_cap_aux (arity_of_size t n hn) (hs.trans_le hn) (by omega)

theorem residual_lt_size_cap {L : Type} (t : T L) : o (residual t) < (cap t.size).repr :=
  residual_lt_size_bound t _ le_rfl

/-- A rank majorant in the project's actual notation, with a linear normal-form norm. -/
theorem residual_normal_bound {L : Type} (t : T L) :
    ∃ b : VT, NF b ∧ ts b ≤ 3 * t.size + 9 ∧ o (residual t) < b.repr ∧ b.repr < levelBase 1 0 :=
  ⟨cap t.size, cap_nf _, (cap_norm _).le, residual_lt_size_cap _, cap_lt_svo _⟩

theorem residual_lt_svo {L : Type} (t : T L) : o (residual t) < levelBase 1 0 :=
  let ⟨_, _, _, h, h'⟩ := residual_normal_bound t
  h.trans h'

/-- The first step of a decreasing rank has the explicit normal form `cap z.size`. -/
theorem tree_rank :
    ∃ ρ : List (T (Fin 1)) → Ordinal.{0}, ρ [] = levelBase 1 0 ∧
      (∀ z, ρ [z] = (cap z.size).repr) ∧
      ∀ s x, BadR T.Emb (s ++ [x]) → ρ (s ++ [x]) < ρ s := by
  classical
  choose e hm he using firstResidual
  choose β h0 hβ using fun z : T (Fin 1) => rank_bad (residual z)
  let ρ : List (T (Fin 1)) → Ordinal.{0}
    | [] => levelBase 1 0
    | [z] => (cap z.size).repr
    | z :: y :: s => β z ((y :: s).map (e z))
  refine ⟨ρ, rfl, fun _ => rfl, fun s x hb => ?_⟩
  cases s with
  | nil => exact cap_lt_svo _
  | cons z ys =>
    obtain ⟨ha, ht⟩ := badR_cons.1 hb
    have hmem : ∀ u ∈ (ys ++ [x]).map (e z), mem (residual z) u := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
      exact hm z t (ha t ht)
    have hbad : BadR (le (residual z)) ((ys ++ [x]).map (e z)) := by
      intro i j hij hj hij'
      have hj' : j < (ys ++ [x]).length := by simpa using hj
      rw [List.getElem_map, List.getElem_map] at hij'
      exact ht i j hij hj' (he z _ _ (ha _ (List.getElem_mem (hij.trans hj')))
        (ha _ (List.getElem_mem hj')) hij')
    have hdrop := hβ z (ys.map (e z)) (e z x) (by simpa using hmem) (by simpa using hbad)
    cases ys with
    | nil =>
      exact hdrop.trans_le ((h0 z).trans (residual_lt_size_cap z).le)
    | cons y ys => simpa [ρ] using hdrop

/-- The same rank for the one-label type used by Friedman's weak tree function. -/
theorem weak_tree_rank :
    ∃ ρ : List (T Unit) → Ordinal.{0}, ρ [] = levelBase 1 0 ∧
      (∀ z, ρ [z] = (cap z.size).repr) ∧
      ∀ s x, BadR T.Emb (s ++ [x]) → ρ (s ++ [x]) < ρ s := by
  obtain ⟨ρ, h0, h1, hρ⟩ := tree_rank
  let f := T.map fun _ : Unit => (0 : Fin 1)
  refine ⟨fun s => ρ (s.map f), h0, fun z => ?_, fun s x hb => ?_⟩
  · simpa [f, size_map] using h1 (f z)
  · have h : BadR T.Emb ((s ++ [x]).map f) := by
      intro i j hij hj
      rw [List.getElem_map, List.getElem_map]
      exact not_emb_map _ (fun _ => ()) (fun _ => rfl) (hb i j hij (by simpa using hj))
    simpa using hρ (s.map f) (f x) (by simpa using h)

end TreeLean.C.OneLabel
