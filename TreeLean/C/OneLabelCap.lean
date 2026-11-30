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

end TreeLean.C.OneLabel
