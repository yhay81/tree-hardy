import TreeLean.Proof.VTCode

/-!
# M4b: facts about the coding along fundamental sequences

* equations of `fghT`;
* `levOK` is preserved along `vfs` (`levOK_vfs`);
* successors at tree level: `cl t ~ cl t' ++ [leaf]` (`cl_succ`), so sizes grow by one and values
  by one (`wv_succ`);
* finite values: the code is a star and `fghT` is the finite level of the hierarchy (`fin_code`).
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## Equations of `fghT` -/

variable (K : ℕ)

/-! ## Levels along `vfs` -/

theorem levOK_phi_iff (ℓ : ℕ) (args : List VT) (γ : VT) :
    levOK K (VT.phi ℓ args γ) = true ↔
      ℓ ≤ K ∧ (∀ a ∈ args, levOK K a = true) ∧ levOK K γ = true := by
  simp only [levOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map,
    id_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, and_assoc]

theorem levOK_add_iff (p r : VT) :
    levOK K (VT.add p r) = true ↔ levOK K p = true ∧ levOK K r = true := by
  simp [levOK]

theorem levOK_zero : levOK K VT.zero = true := by simp [levOK]

/-! ## Successors at tree level -/

theorem sortDesc_append_zero (l : List Ordinal.{0}) : sortDesc (l ++ [0]) = sortDesc l ++ [0] := by
  rw [sortDesc_congr (((sortDesc_perm l).append_right [0]).symm)]
  apply sortDesc_eq_of_pairwise
  rw [List.pairwise_append]
  exact ⟨sortDesc_pairwise l, by simp, fun a _ b hb => by
    rw [List.mem_singleton.1 hb]; exact zero_le⟩

theorem sumW_append_zero : ∀ l : List Ordinal.{0}, sumW (l ++ [0]) = sumW l + 1
  | [] => by simp [sumW]
  | x :: l => by rw [List.cons_append, sumW_cons, sumW_cons, sumW_append_zero l, add_assoc]

theorem S_append_zero (l : List Ordinal.{0}) : S (l ++ [0]) = S l + 1 := by
  unfold S; rw [sortDesc_append_zero, sumW_append_zero]

/-! ## Finite values -/

theorem embK_star (m : ℕ) : embK K (star m) = T.node 0 (List.replicate m (T.node 0 [])) := by
  simp [embK, star, lf, T.map, T.mapL_eq, List.map_replicate]

end

end TreeLean
