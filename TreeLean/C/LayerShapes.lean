import TreeLean.C.LayerResidual
import TreeLean.C.CutWord

namespace TreeLean.GapOne.Layers
open C C.OneLabel Ordinal OrdinaryDiagonal

def fork (a : Fin 2) : Tree := .node a [T.leaf a.rev,T.leaf a.rev]

theorem other_leaf {a : Fin 2} {t : Tree} (h : t.size ≤ 1) (hne : ¬ T.Emb (T.leaf a) t) :
    t = T.leaf a.rev := by
  obtain ⟨d,ds⟩ := t
  obtain rfl := T.eq_nil_of_size_le_one h
  obtain rfl : d = a.rev := (show ∀ a d : Fin 2, d ≠ a → d = a.rev by decide) a d (T.ne_root hne)
  rfl

def ForkFree (a : Fin 2) (t : Tree) := ¬ T.Emb (edge a a) t ∧ ¬ T.Emb (fork a) t

theorem fork_arity {a : Fin 2} {cs : List Tree} (h : ForkFree a (.node a cs)) : cs.length ≤ 1 := by
  rcases cs with _ | ⟨x,cs⟩
  · decide
  rcases cs with _ | ⟨y,cs⟩
  · simp
  exfalso
  apply h.2
  have leafAt {t} (ht : t ∈ x :: y :: cs) : T.Emb (T.leaf a.rev) t := by
    obtain ⟨d,ds⟩ := t
    obtain rfl : d = a.rev := (show ∀ a d : Fin 2, d ≠ a → d = a.rev by decide) a d
      (T.ne_root (fun he => h.1 (edge_root.2 ⟨_,ht,he⟩)))
    exact T.emb_leaf_root _ _
  refine .root _ _ _ (fun i => ⟨i.val,by have := i.isLt; simp at *; omega⟩)
    (fun i j he => Fin.ext (congrArg (fun k : Fin (x :: y :: cs).length => k.val) he)) ?_
  intro i
  fin_cases i <;> apply leafAt <;> simp

/-- Once the binary fork has occurred, every cut has zero or one child. A unary
wrapper in the erased tree reflects the comparison of its unique children. -/
theorem fork_reflect (a : Fin 2) {s t : Tree} (hs : ForkFree a s) (ht : ForkFree a t)
    (h : le (outer (labelName a a.rev)) (code a a.rev s) (code a a.rev t)) : T.Emb s t := by
  apply code_reflect_of a a.rev (ForkFree a) (fun ht hc =>
    ⟨fun he => ht.1 (.sub hc he),fun he => ht.2 (.sub hc he)⟩) _ h s t hs ht rfl rfl
  intro cs ds hx hy hle
  have hab := (show ∀ a : Fin 2, a ≠ a.rev by decide) a
  simp only [labelName,label,if_neg hab] at hle
  have he := emb_of_leT_enc hle _ _ rfl rfl
  have lx := fork_arity hx
  have ly := fork_arity hy
  rcases cs with _ | ⟨x,cs⟩
  · exact T.emb_leaf_root _ _
  obtain rfl : cs = [] := by simpa using lx
  rcases ds with _ | ⟨y,ds⟩
  · simp [erase,T.map_node] at he
    cases he with
    | sub hm _ => simp at hm
    | root _ _ _ f _ _ => exact (f 0).elim0
  obtain rfl : ds = [] := by simpa using ly
  have hc := wrap_reflect (0 : Fin 1) (s := erase x) (t := erase y) (by simpa [wrap,erase,T.map_node] using he)
  have hh := emb_map (fun _ : Fin 1 => a.rev) hc
  rw [restore a x (fun he => hx.1 (edge_root.2 ⟨_,by simp,he⟩)),
      restore a y (fun he => hy.1 (edge_root.2 ⟨_,by simp,he⟩))] at hh
  exact .root _ _ _ id Function.injective_id fun i => by obtain rfl : i = 0 := Fin.eq_zero i; exact hh

end TreeLean.GapOne.Layers
