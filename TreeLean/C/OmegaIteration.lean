import TreeLean.C.InnerIteration

open Ordinal
namespace TreeLean.GapOne
open OrdinaryDiagonal C C.FiniteLabel

abbrev fourIndex := ph 1 (cpy VT.one 4)

theorem repr_fourIndex : fourIndex.repr = levelBase 1 4 := by
  rw [repr_ph, repr_cpy, repr_one1]; norm_num

theorem four_nf : NF fourIndex := by
  refine NF_ph.2 ⟨NF_cpy NF_one1 rfl _, ?_⟩
  rw [repr_cpy,repr_one1,one_mul]
  exact (natCast_lt_omega0 4).trans_le (omega_le_of_eps (levelBase_eps 0 _))

end TreeLean.GapOne
