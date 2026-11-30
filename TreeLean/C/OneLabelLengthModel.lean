import TreeLean.C.BadLengthComparison
import TreeLean.C.ResidualBudgetGrowth

/-! # The local comparison data for one-label trees of arbitrary arity -/

namespace TreeLean.C.OneLabel

/-- The original vertex bound of `BadW` at zero-based index `i`. -/
def vertexLimit (N i : ℕ) := i + 1 + N

/-- The initial residual name and subsequent normal forms use the same
budgets as the explicit one-label residual upper bound. -/
noncomputable def residualPresentation (N : ℕ) :
    ResidualPresentation (X := T Unit) T.Emb T.size (vertexLimit N) (weakControl N)
      (cap (N+1)).repr := by
  apply ResidualPresentation.ofNames o nameSize formBudget
    (fun i => (weakBudget N (i+1)).constructors) name_hasForm
    (fun s i => ResidualState T.Emb T.size s (weakBudget N i)) (fun S => S.name)
  · intro z hz
    have hn : z.size ≤ N+1 := by simpa [vertexLimit, Nat.add_comm] using hz
    obtain ⟨S, hs⟩ := initial z (N+1) hn
    exact ⟨S, hs ▸ (residual_lt_size_bound z (N+1) hn).le⟩
  · intro s i S x hx hsize
    have hn : x.size ≤ N+i+2 := by unfold vertexLimit at hsize; omega
    obtain ⟨S', hlt⟩ := S.advance x hx (N+i+2) hn
    exact ⟨S', hlt, S'.weight⟩

/-- Below the small Veblen ordinal, the code uses at most `7 * ts t + 1`
vertices. Relabelling its unique label as `Unit` preserves order reflection. -/
def ordinalCoding : OrdinalCoding (X := T Unit) T.Emb T.size (levelBase 1 0) (fun n => 7*n+1) where
  encode t := T.map (fun _ => ()) (E1 0 t)
  size_le t _ _ := by simpa only [size_map] using size_E1_le 0 t
  reflect := by
    intro a b ha hb hα hβ he
    apply le_of_not_gt
    intro hlt
    apply not_emb_map (fun _ : Fin 1 => ()) (fun _ => (0 : Fin 1))
      (fun x => (Fin.fin_one_eq_zero x).symm) _ he
    apply not_emb_of_v1_lt 0
    rw [v1_E1 0 b hb (levOK_of_repr_lt 0 _ hb hβ),
        v1_E1 0 a ha (levOK_of_repr_lt 0 _ ha hα)]
    exact wv_strictMono_NF hb ha hlt

theorem controlledBad_iff {N : ℕ} {xs : List (T Unit)} :
    ControlledBad T.Emb T.size (vertexLimit N) xs ↔ BadW N xs :=
  ⟨fun h => ⟨h.bounded, fun i j hj hij => h.bad i j hij hj⟩,
    fun h => ⟨fun i j hij hj => h.no_emb i j hj hij, h.size_le⟩⟩

end TreeLean.C.OneLabel
