import TreeLean.Spec.FinVeblenFS
import TreeLean.Proof.VTree
import TreeLean.Proof.Exponents

/-!
# M4b: the natural value of a term, and its decrease along fundamental sequences

`ex t` is the list of Cantor exponents of the *natural* value `wv t = S (ex t)`: sums are
natural (commutative) sums, and the arguments of a Veblen term are replaced by their partial
natural sums `a_k, a_k ♯ a_{k-1}, …, a_k ♯ ⋯ ♯ a_1 ♯ γ` (`psum`). This is exactly the value the
tree coding will carry, and it decreases strictly along `vfs` for **every** term:

* `vfs t = .inl none → t.isZ` (`vfs_none`), and conversely;
* `vfs t = .inl (some t') → ex t ~ ex t' ++ [0]` (`ex_succ`), so `wv t' < wv t`;
* `vfs t = .inr f → wv (f n) < wv t` (`wv_lt_of_inr`) and `ω ≤ wv t` (`omega_le_wv`).
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## Induction on terms -/

@[elab_as_elim]
theorem VT.ind {P : VT → Prop} (hz : P VT.zero) (ha : ∀ p r, P p → P r → P (VT.add p r))
    (hp : ∀ ℓ args γ, (∀ a ∈ args, P a) → P γ → P (VT.phi ℓ args γ)) : ∀ t, P t
  | VT.zero => hz
  | VT.add p r => ha p r (VT.ind hz ha hp p) (VT.ind hz ha hp r)
  | VT.phi ℓ args γ => hp ℓ args γ (fun a _ => VT.ind hz ha hp a) (VT.ind hz ha hp γ)
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹a ∈ args›; omega)

/-! ## Exponents and values -/

/-- Partial natural sums: `psum acc [E₁, …, E_k] = [S(acc++E₁), S(acc++E₁++E₂), …]`. -/
def psum : List Ordinal.{0} → List (List Ordinal.{0}) → List Ordinal.{0}
  | _, [] => []
  | acc, E :: rest => S (acc ++ E) :: psum (acc ++ E) rest

/-- Cantor exponents of the natural value of a term. -/
def ex : VT → List Ordinal.{0}
  | VT.zero => []
  | VT.add p r => ex p ++ ex r
  | VT.phi ℓ args γ =>
    if ℓ = 0 ∧ args.all VT.isZ = true then [S (ex γ)]
    else [Phi (levelBase ℓ) (psum [] (args.map ex)) (S ((args.map ex).flatten ++ ex γ))]

/-- The natural value of a term. -/
def wv (t : VT) : Ordinal.{0} := S (ex t)

theorem ex_zero : ex VT.zero = [] := by rw [ex]

theorem ex_add (p r : VT) : ex (VT.add p r) = ex p ++ ex r := by rw [ex]

theorem ex_phi (ℓ : ℕ) (args : List VT) (γ : VT) : ex (VT.phi ℓ args γ) =
    if ℓ = 0 ∧ args.all VT.isZ = true then [S (ex γ)]
    else [Phi (levelBase ℓ) (psum [] (args.map ex)) (S ((args.map ex).flatten ++ ex γ))] := by
  rw [ex]

theorem ex_eq_nil_iff : ∀ t : VT, ex t = [] ↔ t.isZ = true
  | VT.zero => by simp [ex, isZ]
  | VT.add p r => by simp [ex_add, isZ, ex_eq_nil_iff p, ex_eq_nil_iff r]
  | VT.phi ℓ args γ => by simp only [ex, isZ]; split <;> simp

theorem ex_of_isZ {t : VT} (h : t.isZ = true) : ex t = [] := (ex_eq_nil_iff t).2 h

theorem ex_phi_single (ℓ : ℕ) (args : List VT) (γ : VT) : ∃ x, ex (VT.phi ℓ args γ) = [x] := by
  rw [ex]; split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem wv_phi_opow (ℓ : ℕ) (args : List VT) (γ : VT) :
    ∃ x : Ordinal.{0}, wv (VT.phi ℓ args γ) = ω ^ x := by
  obtain ⟨x, hx⟩ := ex_phi_single ℓ args γ
  exact ⟨x, by rw [wv, hx, S_singleton]⟩

theorem S_pos {l : List Ordinal.{0}} (h : l ≠ []) : 0 < S l := by
  obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil h
  exact zero_le.trans_lt (S_lt_cons x l)

theorem ex_one : ex VT.one = [0] := by simp [VT.one, ex, S_nil]

/-! ## Partial sums -/

theorem psum_append : ∀ (acc : List Ordinal.{0}) (L₁ L₂ : List (List Ordinal.{0})),
    psum acc (L₁ ++ L₂) = psum acc L₁ ++ psum (acc ++ L₁.flatten) L₂
  | acc, [], L₂ => by simp [psum]
  | acc, E :: L₁, L₂ => by
    simp only [List.cons_append, psum, psum_append (acc ++ E) L₁ L₂, List.flatten_cons,
      List.append_assoc]

theorem psum_nil_rep (acc : List Ordinal.{0}) : ∀ m : ℕ,
    psum acc (List.replicate m []) = List.replicate m (S acc)
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, psum, List.append_nil, psum_nil_rep acc m, List.replicate_succ]

theorem flatten_rep_nil (m : ℕ) : (List.replicate m ([] : List Ordinal.{0})).flatten = [] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.flatten_cons, ih]; rfl

theorem psum_ne_zero : ∀ (acc : List Ordinal.{0}) (L : List (List Ordinal.{0})),
    (∃ E ∈ L, E ≠ []) → ∃ v ∈ psum acc L, v ≠ 0
  | _, [], ⟨E, hE, _⟩ => absurd hE List.not_mem_nil
  | acc, E :: L, ⟨E', hE', hne⟩ => by
    by_cases hE : E = []
    · subst hE
      have : E' ∈ L := by
        rcases List.mem_cons.1 hE' with rfl | h
        · exact absurd rfl hne
        · exact h
      obtain ⟨v, hv, hv0⟩ := psum_ne_zero (acc ++ []) L ⟨E', this, hne⟩
      exact ⟨v, List.mem_cons_of_mem _ hv, hv0⟩
    · refine ⟨S (acc ++ E), List.mem_cons_self, (S_pos ?_).ne'⟩
      simp [hE]

/-! ## Fixed-point facts -/

theorem Phi_fp_of_ne {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) :
    ∀ (V : List Ordinal.{0}) (x : Ordinal.{0}), (∃ v ∈ V, v ≠ 0) → g (Phi g V x) = Phi g V x
  | [], _, ⟨v, hv, _⟩ => absurd hv List.not_mem_nil
  | a :: L, x, ⟨v, hv, hv0⟩ => by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [Phi_zero_cons]
      refine Phi_fp_of_ne hg L x ⟨v, ?_, hv0⟩
      rcases List.mem_cons.1 hv with rfl | h
      · exact absurd rfl hv0
      · exact h
    · show g (Phi (vF (lift L.length) g a) L x) = Phi (vF (lift L.length) g a) L x
      obtain ⟨y, hy⟩ := Phi_mem_range L (nf_vF (goodOp_lift _) hg a) x
      rw [← hy]
      have := vF_fp' (goodOp_lift L.length) hg (pos_iff_ne_zero.2 ha) y
      rwa [vF_zero] at this

theorem levelBase_eps : ∀ (ℓ : ℕ) (y : Ordinal.{0}),
    ω ^ levelBase (ℓ + 1) y = levelBase (ℓ + 1) y := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro y
    set z := levelBase 1 y
    have hz : lift 1 (levelBase 0) z = z := levelBase_fp 0 0 y
    have h1 := (goodOp_lift 1).infl (levelBase 0) (nf_levelBase 0) z
    have h2 : z ≤ levelBase 0 z := (nf_levelBase 0).1.strictMono.le_apply
    exact le_antisymm (h1.trans hz.le) h2
  | succ ℓ IH =>
    intro y
    set z := levelBase (ℓ + 2) y
    have hz : lift 1 (levelBase (ℓ + 1)) z = z := levelBase_fp (ℓ + 1) 0 y
    have h1 := (goodOp_lift 1).infl (levelBase (ℓ + 1)) (nf_levelBase (ℓ + 1)) z
    have h2 : z ≤ levelBase (ℓ + 1) z := (nf_levelBase (ℓ + 1)).1.strictMono.le_apply
    have hfix : levelBase (ℓ + 1) z = z := le_antisymm (h1.trans hz.le) h2
    rw [← hfix, IH, hfix]

theorem omega_le_of_eps {P : Ordinal.{0}} (h : ω ^ P = P) : ω ≤ P := by
  have hP : P ≠ 0 := by rintro rfl; simp at h
  rw [← h]
  calc ω = ω ^ (1 : Ordinal.{0}) := (opow_one _).symm
    _ ≤ ω ^ P := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hP))

/-! ## The value formula -/

/-- Unless the term is `ω^γ` (level 0, all arguments zero), its value is an ε-number. -/
theorem phiP_eps {ℓ : ℕ} {args : List VT} (h : ¬(ℓ = 0 ∧ args.all VT.isZ = true)) (γ : VT) :
    ω ^ Phi (levelBase ℓ) (psum [] (args.map ex)) (S ((args.map ex).flatten ++ ex γ)) =
      Phi (levelBase ℓ) (psum [] (args.map ex)) (S ((args.map ex).flatten ++ ex γ)) := by
  rcases ℓ with _ | ℓ
  · -- level 0 with a nonzero argument
    have : ∃ a ∈ args, a.isZ = false := by
      by_contra hc
      refine h ⟨rfl, List.all_eq_true.2 fun a ha => ?_⟩
      cases hza : a.isZ
      · exact absurd ⟨a, ha, hza⟩ hc
      · rfl
    obtain ⟨a, ha, ha0⟩ := this
    have hne : ∃ E ∈ args.map ex, E ≠ [] :=
      ⟨ex a, List.mem_map_of_mem ha, fun h => by rw [(ex_eq_nil_iff a).1 h] at ha0; simp at ha0⟩
    exact Phi_fp_of_ne (nf_levelBase 0) _ _ (psum_ne_zero [] _ hne)
  · obtain ⟨y, hy⟩ := Phi_mem_range (psum [] (args.map ex)) (nf_levelBase (ℓ + 1))
      (S ((args.map ex).flatten ++ ex γ))
    rw [← hy, levelBase_eps]

theorem wv_phi (ℓ : ℕ) (args : List VT) (γ : VT) :
    wv (VT.phi ℓ args γ) =
      Phi (levelBase ℓ) (psum [] (args.map ex)) (S ((args.map ex).flatten ++ ex γ)) := by
  unfold wv
  rw [ex]
  split_ifs with h
  · obtain ⟨rfl, hall⟩ := h
    rw [List.all_eq_true] at hall
    have hE : args.map ex = List.replicate args.length [] := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun E hE => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hE
      exact ex_of_isZ (hall a ha)
    rw [hE, psum_nil_rep, flatten_rep_nil, List.nil_append, S_singleton,
      show List.replicate args.length (S []) = List.replicate args.length 0 ++ [] by simp,
      Phi_replicate_zero]
    rfl
  · rw [S_singleton]; exact phiP_eps h γ

theorem wv_phi_eps {ℓ : ℕ} {args : List VT} (h : ¬(ℓ = 0 ∧ args.all VT.isZ = true)) (γ : VT) :
    ω ^ wv (VT.phi ℓ args γ) = wv (VT.phi ℓ args γ) := by
  rw [wv_phi]; exact phiP_eps h γ

theorem wv_phi_zeros (ℓ : ℕ) {args : List VT} (h : ∀ a ∈ args, a.isZ = true) (γ : VT) :
    wv (VT.phi ℓ args γ) = levelBase ℓ (wv γ) := by
  have hE : args.map ex = List.replicate args.length [] := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun E hE => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hE
    exact ex_of_isZ (h a ha)
  rw [wv_phi, hE, psum_nil_rep, flatten_rep_nil, List.nil_append,
    show List.replicate args.length (S []) = List.replicate args.length 0 ++ [] by simp,
    Phi_replicate_zero]
  rfl

/-- The value with a split argument list. -/
theorem wv_phi_app (ℓ : ℕ) (s L : List VT) (γ : VT) :
    wv (VT.phi ℓ (s ++ L) γ) =
      Phi (levelBase ℓ) (psum [] (s.map ex) ++ psum (s.map ex).flatten (L.map ex))
        (S ((s.map ex).flatten ++ (L.map ex).flatten ++ ex γ)) := by
  rw [wv_phi, List.map_append, psum_append, List.flatten_append, List.nil_append]

theorem wv_zero : wv VT.zero = 0 := by simp [wv, ex, S_nil]

/-- Concatenation stays below a power of `ω`. -/
theorem S_append_lt_opow {L₁ L₂ : List Ordinal.{0}} {x : Ordinal.{0}} (h₁ : S L₁ < ω ^ x)
    (h₂ : S L₂ < ω ^ x) : S (L₁ ++ L₂) < ω ^ x := by
  apply S_lt
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact (opow_lt_opow_iff_right one_lt_omega0).1 ((le_S hy).trans_lt h₁)
  · exact (opow_lt_opow_iff_right one_lt_omega0).1 ((le_S hy).trans_lt h₂)

theorem S_append_comm (L₁ L₂ : List Ordinal.{0}) : S (L₁ ++ L₂) = S (L₂ ++ L₁) :=
  S_congr List.perm_append_comm

end

end TreeLean
