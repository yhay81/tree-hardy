import TreeLean.Proof.PublishedHardyFourColours

/-! The first finite-level state is a limit and costs no input. Its proper
descendants have strictly smaller hereditary levels, saving one data colour. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section

/-- Any uniformly bounded code for the strict finite-level trace yields an
ordinary TREE bound with exactly its alphabet, the clock and the first leaf. -/
theorem bound_at_strict_level_code (c : ℕ) (code : ∀ k : ℕ, VT → T (Fin (k+1+c)))
    (size : ∀ k t, (code k t).size ≤ sizeBound (sizeOf t)+1)
    (reflect : ∀ k {u v : VT}, Normal u → Normal v → raw u < collapse (weight*(k+1 : ℕ)) →
      raw v < raw u → ¬ T.Emb (code k u) (code k v)) :
    ∀ k, let n := k+1
      (∀ a : Ordinal.{0}, ∀ enc : Ordinal.{0} → T (Fin (n+c)), let xs := states buchholzSteps a n
        (∀ j (hj : j < xs.length), (enc xs[j]).size ≤ sizeBound (levelBudget clauseBudget (n+j+1))+1) →
        (∀ u ∈ xs, ∀ v ∈ xs, v < u → ¬ T.Emb (enc u) (enc v)) →
        hardy buchholzSteps a n < treeNumber (n+c+2)) →
      hardy buchholzSteps limitOrdinal n < treeNumber (n+c+2) := by
  intro k
  dsimp only
  intro clock
  obtain ⟨name,names⟩ := level_names_at_budget buchholzSteps clauseBudget
    clauseBudget_mono (name_bound_of_clauses _ buchholz_sum (cover_of_equation buchholz_principal))
  let b := collapse (weight*(k+1 : ℕ))
  have lim : IsSuccLimit b := eps_limit (collapse_level_eps k)
  let a := buchholzSteps.bracket b (k+1)
  let xs := states buchholzSteps a (k+1)
  have split : states buchholzSteps b (k+1) = b::xs := by simp only [states,limitRecOn_limit _ _ _ _ lim]; rfl
  have spec (j : ℕ) (hj : j<xs.length) : Normal (name xs[j]) ∧ raw (name xs[j])=xs[j] ∧
      sizeOf (name xs[j]) ≤ levelBudget clauseBudget (k+1+j+1) := by
    have h := names (k+1)
    change ∀ j (hj : j < (states buchholzSteps b (k+1)).length), _ at h
    rw [split] at h
    have step := h (j+1) (by simpa using hj)
    exact step
  have mem (u) (h : u ∈ xs) : Normal (name u) ∧ raw (name u)=u := by
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem h
    exact ⟨(spec j hj).1,(spec j hj).2.1⟩
  rw [hardy_limit _ (eps_limit top_epsilon),buchholz_top,hardy_limit _ lim]
  apply clock a (fun u => code k (name u))
  · intro j hj
    exact (size k _).trans (Nat.succ_le_succ (sizeBound_mono (spec j hj).2.2))
  · intro u hu v hv hlt
    have uh := mem u hu
    have vh := mem v hv
    exact reflect k uh.1 vh.1 (uh.2.trans_lt
      (((states_spec buchholzSteps a (k+1)).2.2 u hu).trans_lt (buchholzSteps.lt _ lim _)))
      (vh.2.trans_lt (hlt.trans_eq uh.2.symm))

end
end TreeLean.FDW
