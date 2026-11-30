import TreeLean.Proof.PublishedHardyThreeColours

/-! A fixed final Veblen digit one keeps every principal code an epsilon
number. The degree of the polynomial and the number of colours can therefore
be tracked separately, including at level zero. -/
namespace TreeLean.FDW.Codes.Guarded
open Ordinal Order Theta OrdinaryDiagonal
noncomputable section

def term : VT → VT
  | .zero => .zero
  | .add p r => .add (term p) (term r)
  | .phi q A g =>
    let digits := A.map term
    .phi q (digits ++ [VT.one]) ((digits.foldr VT.add (term g)).succ)
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

abbrev value (t : VT) := (term t).repr

private theorem fold (A : List VT) (g : VT) :
    ((A.map term).foldr VT.add (term g)).repr = (A.map value).sum+value g := by
  induction A with
  | nil => simp
  | cons a A ih => simp only [List.map_cons,List.foldr_cons,repr_add,ih,List.sum_cons,add_assoc,value]

theorem phi (q A g) : value (.phi q A g) =
    Phi (levelBase q) (A.map value ++ [1]) ((A.map value).sum+value g+1) := by
  simp only [value,term,repr_phi,List.map_append,List.map_singleton,repr_one1,
    VT.succ,repr_add,List.map_map,fold]
  rfl

private theorem fixed (A : List Ordinal.{0}) {h : Ordinal.{0} → Ordinal.{0}} (nh : Nf h) (x) :
    h (Phi h (A++[1]) x) = Phi h (A++[1]) x := by
  induction A generalizing h with
  | nil =>
    simpa only [List.nil_append,Phi,List.length_nil,vF_zero] using
      vF_fp' (goodOp_lift 0) nh (zero_lt_one : (0 : Ordinal.{0}) < 1) x
  | cons a A ih =>
    simp only [List.cons_append,Phi]
    rcases eq_or_ne a 0 with rfl|ne
    · rw [vF_zero]; exact ih nh
    · obtain ⟨y,hy⟩ := Phi_mem_range (A++[1]) (nf_vF (goodOp_lift _) nh a) x
      rw [← hy]
      simpa only [vF_zero] using vF_fp' (goodOp_lift _) nh (pos_iff_ne_zero.2 ne) y

private theorem eps (q A g) : ω^(value (.phi q A g)) = value (.phi q A g) := by
  rw [phi]
  cases q with
  | zero => exact fixed _ nf_opow _
  | succ q =>
    obtain ⟨y,hy⟩ := Phi_mem_range _ (nf_levelBase (q+1)) ((A.map value).sum+value g+1)
    rw [← hy,levelBase_eps]

def model : RankModel where
  value := value
  index := id
  suffix := [1]
  increasing := strictMono_id
  zero := by simp [value,term,repr_zero]
  add p r := by simp [value,term,repr_add]
  phi := phi
  epsilon := eps
  suffix_lt q A g z hz := List.mem_singleton.1 hz ▸ eps_one_lt (eps q A g)

theorem below_level {k : ℕ} (t : VT) (h : Levels k t) : value t < levelBase (k+1) 0 := by
  have e := levelBase_eps k 0
  induction t using VT.ind with
  | hz => simpa only [value,term,repr_zero] using eps_pos e
  | ha p r ip ir =>
    rw [Levels,levOK] at h
    obtain ⟨hp,hr⟩ := Bool.and_eq_true_iff.1 h
    exact (model.add p r).trans_lt (eps_principal e (ip hp) (ir hr))
  | hp q A g ia ig =>
    simp only [Levels,levOK,Bool.and_eq_true,decide_eq_true_eq,List.all_map,List.all_eq_true,Function.comp_def,id] at h
    have hc : ∀ x ∈ A.map value, x < levelBase (k+1) 0 := by
      intro x hx; obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hx; exact ia v hv (h.1.2 v hv)
    rw [phi]
    apply Phi_lt_of_fp _ (nf_levelBase q) _ _ _
    · exact levelBase_range_fp _ _ _ (by omega) _
    · intro x hx
      rcases List.mem_append.1 hx with h|h
      · exact hc x h
      · exact List.mem_singleton.1 h ▸ eps_one_lt e
    · apply add_one_lt_of_limit (eps_limit e)
      apply eps_principal e _ (ig h.2)
      have aux {l : List Ordinal.{0}} (hs : ∀ x ∈ l, x < levelBase (k+1) 0) : l.sum < levelBase (k+1) 0 := by
        induction l with
        | nil => exact eps_pos e
        | cons x l ih => exact eps_principal e (hs x (by simp)) (ih (fun z hz => hs z (by simp [hz])))
      exact aux hc

theorem term_size (k : ℕ) : ∀ t : VT, sizeOf t ≤ k → ts (term t) ≤ sizeBound k := by
  induction k with
  | zero => intro t h; cases t <;> simp at h
  | succ k ih =>
    intro t h
    cases t with
    | zero => simp [term,ts]
    | add p r =>
      simp only [VT.add.sizeOf_spec] at h
      have hp := ih p (by omega)
      have hr := ih r (by omega)
      rw [term,ts_add]
      change _ ≤ grow k (sizeBound k)
      unfold grow
      have two : 2 ≤ (k+4)*(k+4)*(k+4) := by nlinarith
      exact (Nat.add_le_add hp hr).trans (by
        rw [← two_mul]; exact Nat.mul_le_mul two (Nat.le_add_right _ _))
    | phi q A g =>
      simp only [VT.phi.sizeOf_spec] at h
      have hlen := len_le A
      have hq : q ≤ sizeOf q := by simp
      have hg := ih g (by omega)
      have hA : (A.map (fun x => ts (term x))).sum ≤ A.length*sizeBound k := by
        have hh := List.sum_le_sum (l := A) (f := fun x => ts (term x))
          (g := Function.const VT (sizeBound k)) (fun x hx => ih x (by have := List.sizeOf_lt_of_mem hx; omega))
        simpa only [List.map_const,List.sum_replicate,smul_eq_mul] using hh
      rw [term,ts_phi,VT.succ,ts_add,fold_size,ts_one]
      simp only [List.length_append,List.length_singleton,List.length_map,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,ts_one,List.map_map,Function.comp_def]
      change _ ≤ grow k (sizeBound k)
      apply le_trans (Nat.mul_le_mul (show A.length+1+2 ≤ k+4 by omega)
        (show 1+q+((A.map (fun x => ts (term x))).sum+2)+
          ((A.map (fun x => ts (term x))).sum+ts (term g)+2) ≤
          (k+4)*(k+4)*(sizeBound k+2) by
            have hz := Nat.mul_le_mul_right (sizeBound k) (show A.length ≤ k by omega)
            nlinarith [Nat.zero_le (k*k*sizeBound k)]))
      unfold grow; exact le_of_eq (by ring)

def code (k : ℕ) (t : VT) := E2 k (exists_NF (term t)).choose

theorem code_size (k : ℕ) (t : VT) : (code k t).size ≤ sizeBound (sizeOf t)+1 :=
  (size_E2_le k _).trans (Nat.succ_le_succ
    ((exists_NF (term t)).choose_spec.2.2.trans (term_size _ _ le_rfl)))

theorem code_reflect (k : ℕ) {u v : VT} (hu : Normal u) (hv : Normal v)
    (cap : raw u < collapse (weight*(k+1 : ℕ))) (hlt : raw v < raw u) :
    ¬ T.Emb (code k u) (code k v) := by
  intro emb
  obtain ⟨nu,eu,_⟩ := (exists_NF (term u)).choose_spec
  obtain ⟨nv,ev,_⟩ := (exists_NF (term v)).choose_spec
  have le := E2_reflect k nu nv (eu.trans_lt (below_level u (strict_levels u cap)))
    (ev.trans_lt (below_level v (strict_levels v (hlt.trans cap)))) emb
  rw [eu,ev] at le
  exact (model.encode_strict hv hu hlt).not_ge le

theorem buchholz_lt_TREE_two :
    ∀ᶠ n in Filter.atTop, hardy buchholzSteps limitOrdinal n < treeNumber (n+2) :=
  bound_of_strict_level_code 0 code code_size code_reflect

end
end TreeLean.FDW.Codes.Guarded
