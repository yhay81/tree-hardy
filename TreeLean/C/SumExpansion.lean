import TreeLean.C.FourIteration

open Ordinal
namespace TreeLean.GapOne
open OrdinaryDiagonal C C.FiniteLabel

namespace SumExpansion

abbrev θ := leafIndex 0
abbrev α := leafIndex 3

theorem θfix : ω^θ.repr = θ.repr := by rw [leafIndex_repr]; exact levelBase_eps 0 _
theorem leaf_lt {i j : ℕ} (h : i < j) : (leafIndex i).repr < (leafIndex j).repr := by
  rw [leafIndex_repr,leafIndex_repr]; exact lb_lt (by exact_mod_cast h)

theorem nf_succ_phi {p : VT} (hp : NF p) (h : p.isPhi = true) (pos : 0 < p.repr) :
    NF p.succ := (NF_add_iff ..).2 ⟨h,hp,NF_one1,(by intro h; cases h),
      (show VT.one.lead.repr ≤ p.repr by change VT.one.repr ≤ _; rw [repr_one1]; exact Order.one_le_iff_pos.2 pos)⟩

end SumExpansion
end TreeLean.GapOne
