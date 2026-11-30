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

theorem fghT_of_none {t : VT} (h : vfs t = .inl none) : fghT t = Nat.succ := by
  rw [fghT]; split <;> simp_all

theorem fghT_of_some {t t' : VT} (h : vfs t = .inl (some t')) (n : ℕ) :
    fghT t n = (fghT t')^[n] n := by
  have : fghT t = fun n => (fghT t')^[n] n := by rw [fghT]; split <;> simp_all
  rw [this]

theorem fghT_of_inr {t : VT} {f : ℕ → VT} (h : vfs t = .inr f) (n : ℕ) :
    fghT t n = fghT (f n) n := by
  have : fghT t = fun n => fghT (f n) n := by rw [fghT]; split <;> simp_all
  rw [this]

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

theorem levOK_one : levOK K VT.one = true := by
  rw [VT.one, levOK_phi_iff]; exact ⟨by omega, by simp, levOK_zero K⟩

theorem levOK_succ {x : VT} (h : levOK K x = true) : levOK K (VT.succ x) = true :=
  (levOK_add_iff K _ _).2 ⟨h, levOK_one K⟩

theorem levOK_rep {p : VT} (h : levOK K p = true) : ∀ k, levOK K (VT.rep p k) = true
  | 0 => levOK_zero K
  | k + 1 => (levOK_add_iff K _ _).2 ⟨h, levOK_rep h k⟩

theorem levOK_replicate_zero (m : ℕ) : ∀ a ∈ List.replicate m VT.zero, levOK K a = true := by
  intro a ha; rw [List.eq_of_mem_replicate ha]; exact levOK_zero K

theorem levOK_stepT {ℓ : ℕ} (hℓ : ℓ ≤ K) {s : List VT} (hs : ∀ a ∈ s, levOK K a = true)
    {β' : VT} (hβ : levOK K β' = true) (m : ℕ) {X : VT} (hX : levOK K X = true) :
    levOK K (stepT ℓ s β' m X) = true := by
  rcases m with _ | m
  · rw [stepT, levOK_phi_iff]
    refine ⟨hℓ, fun a ha => ?_, hX⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact hs a ha
    · rw [List.mem_singleton.1 ha]; exact hβ
  · rw [stepT, levOK_phi_iff]
    refine ⟨hℓ, fun a ha => ?_, levOK_zero K⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact hs a ha
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact hβ
      · rcases List.mem_cons.1 ha with rfl | ha
        · exact hX
        · exact levOK_replicate_zero K m a ha

theorem levOK_vfs : ∀ t : VT, levOK K t = true →
    (∀ t', vfs t = .inl (some t') → levOK K t' = true) ∧
    (∀ f, vfs t = .inr f → ∀ n, levOK K (f n) = true) := by
  intro t
  induction t using VT.ind with
  | hz => intro _; refine ⟨fun t' h => ?_, fun f h => ?_⟩ <;> rw [vfs_zero] at h <;> simp at h
  | ha p r ihp ihr =>
    intro h
    obtain ⟨hp, hr⟩ := (levOK_add_iff K p r).1 h
    obtain ⟨hp1, hp2⟩ := ihp hp
    obtain ⟨hr1, hr2⟩ := ihr hr
    refine ⟨fun t' h' => ?_, fun f h' n => ?_⟩ <;> rw [vfs_add] at h' <;>
      rcases hR : vfs r with (_ | r') | g <;> rw [hR] at h' <;> simp only [vfsAdd] at h'
    · exact hp1 t' h'
    · simp only [Sum.inl.injEq, Option.some.injEq] at h'
      subst h'; exact (levOK_add_iff K _ _).2 ⟨hp, hr1 r' hR⟩
    · simp at h'
    · exact hp2 f h' n
    · simp at h'
    · simp only [Sum.inr.injEq] at h'
      subst h'; exact (levOK_add_iff K _ _).2 ⟨hp, hr2 g hR n⟩
  | hp ℓ args γ iha ihγ =>
    intro h
    obtain ⟨hℓ, hargs, hγ⟩ := (levOK_phi_iff K ℓ args γ).1 h
    obtain ⟨hγ1, hγ2⟩ := ihγ hγ
    refine ⟨fun t' h' => ?_, fun f h' n => ?_⟩ <;> rw [vfs_phi] at h' <;>
      rcases hs : splitLast args with _ | ⟨s, β, m⟩ <;> rw [hs] at h' <;>
      simp only [Option.map] at h'
    · rcases ℓ with _ | ℓ <;> rcases hFγ : vfs γ with (_ | γ') | g <;> simp [vfsPhi, hFγ] at h'
      subst h'; exact levOK_zero K
    · obtain ⟨z, rfl, -, -, -⟩ := splitLast_some hs
      rcases hFγ : vfs γ with (_ | γ') | g <;> rcases hFβ : vfs β with (_ | β') | f' <;>
        simp [vfsPhi, hFγ, hFβ] at h'
    · rcases ℓ with _ | ℓ <;> rcases hFγ : vfs γ with (_ | γ') | g <;> simp [vfsPhi, hFγ] at h' <;>
        subst h'
      · exact levOK_rep K ((levOK_phi_iff K _ _ _).2 ⟨hℓ, by simp, hγ1 γ' hFγ⟩) _
      · exact (levOK_phi_iff K _ _ _).2 ⟨hℓ, by simp, hγ2 g hFγ n⟩
      · refine (levOK_phi_iff K _ _ _).2 ⟨by omega, fun a ha => ?_, levOK_zero K⟩
        rcases List.mem_cons.1 ha with rfl | ha
        · exact levOK_one K
        · exact levOK_replicate_zero K n a ha
      · refine (levOK_phi_iff K _ _ _).2 ⟨by omega, fun a ha => ?_, levOK_zero K⟩
        rcases List.mem_cons.1 ha with rfl | ha
        · exact levOK_succ K ((levOK_phi_iff K _ _ _).2 ⟨hℓ, by simp, hγ1 γ' hFγ⟩)
        · exact levOK_replicate_zero K n a ha
      · exact (levOK_phi_iff K _ _ _).2 ⟨hℓ, by simp, hγ2 g hFγ n⟩
    · obtain ⟨z, rfl, hzm, -, -⟩ := splitLast_some hs
      subst hzm
      have hmem : β ∈ s ++ β :: z := by simp
      have hβ := hargs β hmem
      have hsok : ∀ a ∈ s, levOK K a = true := fun a ha => hargs a (by simp [ha])
      obtain ⟨hβ1, hβ2⟩ := iha β hmem hβ
      have hself : ∀ γ'', levOK K γ'' = true → levOK K (VT.phi ℓ (s ++ β :: z) γ'') = true :=
        fun γ'' h'' => (levOK_phi_iff K _ _ _).2 ⟨hℓ, hargs, h''⟩
      rcases hFγ : vfs γ with (_ | γ') | g <;> rcases hFβ : vfs β with (_ | β') | f' <;>
        simp [vfsPhi, hFγ, hFβ] at h' <;> subst h'
      · induction n with
        | zero => exact levOK_zero K
        | succ k ih =>
          beta_reduce at ih ⊢
          rw [Function.iterate_succ_apply']
          exact levOK_stepT K hℓ hsok (hβ1 β' hFβ) _ ih
      · refine (levOK_phi_iff K _ _ _).2 ⟨hℓ, fun a ha => ?_, levOK_zero K⟩
        rcases List.mem_append.1 ha with ha | ha
        · exact hsok a ha
        · rcases List.mem_cons.1 ha with rfl | ha
          · exact hβ2 f' hFβ n
          · exact levOK_replicate_zero K _ a ha
      · induction n with
        | zero => exact levOK_succ K (hself γ' (hγ1 γ' hFγ))
        | succ k ih =>
          beta_reduce at ih ⊢
          rw [Function.iterate_succ_apply']
          exact levOK_stepT K hℓ hsok (hβ1 β' hFβ) _ ih
      · exact levOK_stepT K hℓ hsok (hβ2 f' hFβ n) _ (levOK_succ K (hself γ' (hγ1 γ' hFγ)))
      · exact hself _ (hγ2 g hFγ n)
      · exact hself _ (hγ2 g hFγ n)
      · exact hself _ (hγ2 g hFγ n)

/-! ## Successors at tree level -/

theorem cl_succ : ∀ t t' : VT, vfs t = .inl (some t') →
    (cl K t).Perm (cl K t' ++ [T.node 0 []]) := by
  intro t
  induction t using VT.ind with
  | hz => intro t' h; rw [vfs_zero] at h; simp at h
  | ha p r ihp ihr =>
    intro t' h
    rw [vfs_add] at h
    rcases hr : vfs r with (_ | r') | f <;> rw [hr] at h <;> simp only [vfsAdd] at h
    · rw [cl_add, cl_of_isZ K r (vfs_none r hr), List.append_nil]; exact ihp t' h
    · simp only [Sum.inl.injEq, Option.some.injEq] at h
      subst h
      rw [cl_add, cl_add, List.append_assoc]
      exact (ihr r' hr).append_left _
    · simp at h
  | hp ℓ args γ iha ihγ =>
    intro t' h
    rw [vfs_phi] at h
    rcases hs : splitLast args with _ | ⟨s, β, m⟩ <;> rw [hs] at h <;> simp only [Option.map] at h
    · rcases ℓ with _ | ℓ <;> rcases hFγ : vfs γ with (_ | γ') | g <;> simp [vfsPhi, hFγ] at h
      subst h
      have hall := splitLast_none hs
      rw [cl_phi, if_pos ⟨rfl, List.all_eq_true.2 hall⟩, cl_of_isZ K γ (vfs_none γ hFγ),
        cl_zero]
      rfl
    · rcases hFγ : vfs γ with (_ | γ') | g <;> rcases hFβ : vfs β with (_ | β') | f <;>
        simp [vfsPhi, hFγ, hFβ] at h

theorem sizeL_eq_sum {L : Type} : ∀ l : List (T L), T.sizeL l = (l.map T.size).sum
  | [] => rfl
  | t :: l => by rw [T.sizeL, sizeL_eq_sum l, List.map_cons, List.sum_cons]

theorem sizeL_perm {L : Type} {l l' : List (T L)} (h : l.Perm l') : T.sizeL l = T.sizeL l' := by
  rw [sizeL_eq_sum, sizeL_eq_sum]; exact (h.map _).sum_eq

theorem size_E_succ {t t' : VT} (h : vfs t = .inl (some t')) :
    (E K t).size = (E K t').size + 1 := by
  simp only [E, T.size]
  rw [sizeL_perm (cl_succ K t t' h), sizeL_append]
  simp [T.sizeL, T.size]; omega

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

theorem wv_succ {t t' : VT} (h : vfs t = .inl (some t')) : wv t = wv t' + 1 := by
  unfold wv; rw [S_congr (ex_succ t t' h), S_append_zero]

/-! ## Finite values -/

theorem embK_star (m : ℕ) : embK K (star m) = T.node 0 (List.replicate m (T.node 0 [])) := by
  simp [embK, star, lf, T.map, T.mapL_eq, List.map_replicate]

theorem fin_code : ∀ k : ℕ, ∀ t : VT, levOK K t = true → wv t = k →
    E K t = embK K (star k) ∧ fghT t = fgh k := by
  intro k
  induction k with
  | zero =>
    intro t _ h
    have hex : ex t = [] := by
      by_contra hne
      exact (S_pos hne).ne' (by simpa [wv] using h)
    have hz := (ex_eq_nil_iff t).1 hex
    refine ⟨?_, ?_⟩
    · rw [E, cl_of_isZ K t hz, embK_star]; rfl
    · rw [fghT_of_none ((vfs_none_iff t).2 hz), Nat.cast_zero, fgh_zero]
  | succ k ih =>
    intro t hok h
    rcases hF : vfs t with (_ | t') | f
    · have hz := vfs_none t hF
      rw [wv, ex_of_isZ hz, S_nil] at h
      exact absurd h (by exact_mod_cast (Nat.succ_ne_zero k).symm)
    · have h1 := wv_succ hF
      have hk : wv t' = k := by
        rw [h, Nat.cast_succ] at h1
        exact (Order.succ_injective (by simpa [Order.succ_eq_add_one] using h1)).symm
      obtain ⟨hE', hF'⟩ := ih t' ((levOK_vfs K t hok).1 t' hF) hk
      refine ⟨?_, ?_⟩
      · have hp := cl_succ K t t' hF
        have hcl' : cl K t' = List.replicate k (T.node 0 []) := by
          have := congrArg (fun x : T (Fin (K + 2)) => match x with | .node _ C => C) hE'
          simpa [E, embK_star] using this
        rw [hcl', ← List.replicate_succ'] at hp
        rw [E, List.perm_replicate.1 hp, embK_star]
      · funext n
        rw [fghT_of_some hF n, hF', Nat.cast_succ, fgh_nat_succ]
    · have := omega_le_wv t f hF
      rw [h] at this
      exact absurd this (not_le.2 (natCast_lt_omega0 _))

end

end TreeLean
