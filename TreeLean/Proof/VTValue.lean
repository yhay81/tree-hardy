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
  | VT.phi ℓ args γ => hp ℓ args γ (fun a hm => VT.ind hz ha hp a) (VT.ind hz ha hp γ)
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hm; omega)

/-! ## Zero blocks -/

theorem dropZeros_spec : ∀ l : List VT, ∃ z, l = z ++ (dropZeros l).2 ∧
    z.length = (dropZeros l).1 ∧ (∀ x ∈ z, x.isZ = true) ∧
    ∀ β rest, (dropZeros l).2 = β :: rest → β.isZ = false
  | [] => ⟨[], by simp [dropZeros]⟩
  | t :: l => by
    rcases ht : t.isZ with _ | _
    · refine ⟨[], ?_, ?_, ?_, ?_⟩
      · simp [dropZeros, ht]
      · simp [dropZeros, ht]
      · simp
      · intro β rest h
        simp only [dropZeros, ht, Bool.false_eq_true, if_false, List.cons.injEq] at h
        rw [← h.1]; exact ht
    · obtain ⟨z, h1, h2, h3, h4⟩ := dropZeros_spec l
      have e : dropZeros (t :: l) = ((dropZeros l).1 + 1, (dropZeros l).2) := by
        simp [dropZeros, ht]
      refine ⟨t :: z, ?_, ?_, ?_, ?_⟩
      · rw [e, List.cons_append, ← h1]
      · rw [e, List.length_cons, h2]
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ht
        · exact h3 x hx
      · rw [e]; exact h4

theorem splitLast_some {l s : List VT} {β : VT} {m : ℕ} (h : splitLast l = some (s, β, m)) :
    ∃ z, l = s ++ β :: z ∧ z.length = m ∧ (∀ x ∈ z, x.isZ = true) ∧ β.isZ = false := by
  unfold splitLast at h
  obtain ⟨z, h1, h2, h3, h4⟩ := dropZeros_spec l.reverse
  split at h
  · simp at h
  · rename_i m' β' rest hd
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [hd] at h1 h2 h4
    refine ⟨z.reverse, ?_, by simpa using h2, fun x hx => h3 x (List.mem_reverse.1 hx),
      h4 _ _ rfl⟩
    have := congrArg List.reverse h1
    rw [List.reverse_reverse] at this
    rw [this]; simp

theorem splitLast_none {l : List VT} (h : splitLast l = none) : ∀ x ∈ l, x.isZ = true := by
  unfold splitLast at h
  obtain ⟨z, h1, -, h3, -⟩ := dropZeros_spec l.reverse
  split at h
  · rename_i m' hd
    rw [hd, List.append_nil] at h1
    intro x hx
    exact h3 x (h1 ▸ List.mem_reverse.2 hx)
  · simp at h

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

theorem ex_succ_eq (x : VT) : ex (VT.succ x) = ex x ++ [0] := by
  rw [VT.succ, ex_add, ex_one]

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

theorem wv_pos_phi (ℓ : ℕ) (args : List VT) (γ : VT) : 0 < wv (VT.phi ℓ args γ) := by
  obtain ⟨x, hx⟩ := wv_phi_opow ℓ args γ
  rw [hx]; exact opow_pos _ omega0_pos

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

/-! ## Zero terms -/

theorem isZ_vfs : ∀ t : VT, t.isZ = true → vfs t = .inl none
  | VT.zero, _ => vfs_zero
  | VT.add p r, h => by
    simp only [isZ, Bool.and_eq_true] at h
    rw [vfs_add, isZ_vfs r h.2, isZ_vfs p h.1]; rfl
  | VT.phi _ _ _, h => by simp [isZ] at h

theorem vfs_none : ∀ t : VT, vfs t = .inl none → t.isZ = true := by
  intro t
  induction t using VT.ind with
  | hz => intro; rfl
  | ha p r ihp ihr =>
    intro h
    rw [vfs_add] at h
    rcases hr : vfs r with (_ | r') | f <;> rw [hr] at h <;> simp only [vfsAdd] at h
    · simp [isZ, ihp h, ihr hr]
    · simp at h
    · simp at h
  | hp ℓ args γ iha ihγ =>
    intro h
    exfalso
    rw [vfs_phi] at h
    rcases hs : splitLast args with _ | ⟨s, β, m⟩ <;> rw [hs] at h <;> simp only [Option.map] at h
    · rcases ℓ with _ | ℓ <;> rcases hFγ : vfs γ with (_ | γ') | g <;> simp [vfsPhi, hFγ] at h
    · obtain ⟨z, -, -, -, hβ⟩ := splitLast_some hs
      have hmem := mem_of_splitLast hs
      rcases hFγ : vfs γ with (_ | γ') | g <;> rcases hFβ : vfs β with (_ | β') | f <;>
        simp [vfsPhi, hFγ, hFβ] at h
      all_goals rw [iha β hmem hFβ] at hβ; simp at hβ

theorem vfs_none_iff (t : VT) : vfs t = .inl none ↔ t.isZ = true := ⟨vfs_none t, isZ_vfs t⟩

/-! ## Successors -/

theorem ex_succ : ∀ t t' : VT, vfs t = .inl (some t') → (ex t).Perm (ex t' ++ [0]) := by
  intro t
  induction t using VT.ind with
  | hz => intro t' h; rw [vfs_zero] at h; simp at h
  | ha p r ihp ihr =>
    intro t' h
    rw [vfs_add] at h
    rcases hr : vfs r with (_ | r') | f <;> rw [hr] at h <;> simp only [vfsAdd] at h
    · rw [ex_add, ex_of_isZ (vfs_none r hr), List.append_nil]; exact ihp t' h
    · simp only [Sum.inl.injEq, Option.some.injEq] at h
      subst h
      rw [ex_add, ex_add, List.append_assoc]
      exact (ihr r' hr).append_left _
    · simp at h
  | hp ℓ args γ iha ihγ =>
    intro t' h
    rw [vfs_phi] at h
    rcases hs : splitLast args with _ | ⟨s, β, m⟩ <;> rw [hs] at h <;> simp only [Option.map] at h
    · rcases ℓ with _ | ℓ <;> rcases hFγ : vfs γ with (_ | γ') | g <;> simp [vfsPhi, hFγ] at h
      subst h
      have hall := splitLast_none hs
      rw [ex_phi, if_pos ⟨rfl, List.all_eq_true.2 hall⟩, ex_of_isZ (vfs_none γ hFγ), S_nil, ex_zero]
      rfl
    · rcases hFγ : vfs γ with (_ | γ') | g <;> rcases hFβ : vfs β with (_ | β') | f <;>
        simp [vfsPhi, hFγ, hFβ] at h

theorem wv_lt_of_some {t t' : VT} (h : vfs t = .inl (some t')) : wv t' < wv t := by
  unfold wv
  rw [S_congr (ex_succ t t' h), S_congr (List.perm_append_singleton 0 (ex t'))]
  exact S_lt_cons _ _

/-! ## Limits -/

/-- One step of the iteration `X ↦ φ(s, β', X, z)` stays below `φ(s, β, z, γ)`. -/
theorem stepT_lt (ℓ : ℕ) (s : List VT) {β β' : VT} {z : List VT} (hz : ∀ x ∈ z, x.isZ = true)
    (γ : VT) (hB : wv β' < wv β) {X : VT} (hX : wv X < wv (VT.phi ℓ (s ++ β :: z) γ)) :
    wv (stepT ℓ s β' z.length X) < wv (VT.phi ℓ (s ++ β :: z) γ) := by
  obtain ⟨x, hx⟩ := wv_phi_opow ℓ (s ++ β :: z) γ
  have hzE : z.map ex = List.replicate z.length [] := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun E hE => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hE
    exact ex_of_isZ (hz a ha)
  have hR := wv_phi_app ℓ s (β :: z) γ
  simp only [List.map_cons, hzE, psum, psum_nil_rep, List.flatten_cons, flatten_rep_nil,
    List.append_nil, List.append_assoc] at hR
  rw [hx] at hR hX
  rw [hx]
  have hAB : S ((s.map ex).flatten ++ ex β) ≤ ω ^ x := by
    rw [hR]
    refine le_trans ?_ (le_Phi (nf_levelBase ℓ) _ _)
    rw [← List.append_assoc]; exact S_le_append _ _
  have hAB' : S ((s.map ex).flatten ++ ex β') < S ((s.map ex).flatten ++ ex β) :=
    S_append_lt hB _
  have hQ : S ((s.map ex).flatten ++ (ex β' ++ ex X)) < ω ^ x := by
    rw [← List.append_assoc]; exact S_append_lt_opow (hAB'.trans_le hAB) hX
  rw [hR] at hQ hAB
  rcases hm : z.length with _ | m
  · rw [hm] at hR hQ hAB
    show wv (VT.phi ℓ (s ++ [β']) X) < _
    rw [wv_phi_app, hR]
    simp only [List.map_cons, List.map_nil, psum, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.replicate_zero, List.append_assoc]
    exact Phi_lt_Phi_of_lt_prefix _ (nf_levelBase ℓ) hAB' rfl (by simp) hQ
  · rw [hm] at hR hQ hAB
    show wv (VT.phi ℓ (s ++ β' :: X :: List.replicate m VT.zero) VT.zero) < _
    have hzm : (List.replicate m VT.zero).map ex = List.replicate m [] := by
      simp [ex_zero]
    rw [wv_phi_app, hR]
    simp only [List.map_cons, hzm, psum, psum_nil_rep, List.flatten_cons, flatten_rep_nil,
      List.append_nil, List.append_assoc, ex_zero]
    refine Phi_lt_Phi_of_lt_prefix _ (nf_levelBase ℓ) hAB' (by simp) ?_ hQ
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hQ
    · rw [List.eq_of_mem_replicate hv]; exact hQ

/-- `φ(…, γ') + 1 < φ(…, γ)` when `γ' < γ`. -/
theorem wv_succ_phi_lt (ℓ : ℕ) (args : List VT) {γ γ' : VT} (h : wv γ' < wv γ) :
    wv (VT.succ (VT.phi ℓ args γ')) < wv (VT.phi ℓ args γ) := by
  have h1 : wv (VT.phi ℓ args γ') < wv (VT.phi ℓ args γ) := by
    rw [wv_phi, wv_phi]
    exact Phi_lt_Phi_last (nf_levelBase ℓ) _ (S_append_lt h _)
  have h0 : (1 : Ordinal.{0}) < wv (VT.phi ℓ args γ) :=
    (Order.one_le_iff_pos.2 (wv_pos_phi ℓ args γ')).trans_lt h1
  obtain ⟨x, hx⟩ := wv_phi_opow ℓ args γ
  rw [hx] at h1 h0 ⊢
  show S (ex (VT.succ (VT.phi ℓ args γ'))) < ω ^ x
  rw [ex_succ_eq]
  exact S_append_lt_opow h1 (by rw [S_singleton, opow_zero]; exact h0)

theorem ex_phi_zeros0 {args : List VT} (h : ∀ a ∈ args, a.isZ = true) (γ : VT) :
    ex (VT.phi 0 args γ) = [wv γ] := by
  rw [ex_phi, if_pos ⟨rfl, List.all_eq_true.2 h⟩]; rfl

theorem ex_phi_succ_nil (ℓ : ℕ) (γ : VT) :
    ex (VT.phi (ℓ + 1) [] γ) = [levelBase (ℓ + 1) (wv γ)] := by
  rw [ex_phi, if_neg (fun h => by omega)]
  rfl

theorem wv_lt_of_inr : ∀ (t : VT) (f : ℕ → VT), vfs t = .inr f → ∀ n, wv (f n) < wv t := by
  intro t
  induction t using VT.ind with
  | hz => intro f h; rw [vfs_zero] at h; simp at h
  | ha p r ihp ihr =>
    intro f h n
    rw [vfs_add] at h
    rcases hr : vfs r with (_ | r') | g <;> rw [hr] at h <;> simp only [vfsAdd] at h
    · have := ihp f h n
      unfold wv at this ⊢
      rw [ex_add, ex_of_isZ (vfs_none r hr), List.append_nil]; exact this
    · simp at h
    · simp only [Sum.inr.injEq] at h
      subst h
      have := ihr g hr n
      unfold wv at this ⊢
      rw [ex_add, ex_add]; exact S_append_lt this _
  | hp ℓ args γ iha ihγ =>
    intro f h n
    rw [vfs_phi] at h
    rcases hs : splitLast args with _ | ⟨s, β, m⟩ <;> rw [hs] at h <;> simp only [Option.map] at h
    · ------------------------------------------------ all arguments zero
      have hall := splitLast_none hs
      rw [wv_phi_zeros ℓ hall]
      rcases ℓ with _ | ℓ <;> rcases hFγ : vfs γ with (_ | γ') | g <;>
        simp [vfsPhi, hFγ] at h <;> subst h
      · -- `ω^{γ'+1}[n] = ω^{γ'}·(n+1)`
        have hlt := wv_lt_of_some hFγ
        have key : ∀ k, ex (VT.rep (VT.phi 0 [] γ') k) = List.replicate k (wv γ') := by
          intro k
          induction k with
          | zero => rw [VT.rep, ex_zero]; rfl
          | succ k ih =>
            rw [VT.rep, ex_add, ih, List.replicate_succ, ex_phi_zeros0 (by simp)]
            rfl
        show S (ex (VT.rep (VT.phi 0 [] γ') (n + 1))) < ω ^ wv γ
        rw [key]
        exact S_lt fun y hy => (List.eq_of_mem_replicate hy) ▸ hlt
      · -- `ω^λ[n] = ω^{λ[n]}`
        rw [wv_phi_zeros 0 (by simp)]
        exact (opow_lt_opow_iff_right one_lt_omega0).2 (ihγ g hFγ n)
      · -- `f(0)[n] = φ^{(ℓ)}(1, 0^{n+1})`
        have hR := levelBase_fp ℓ n (wv γ)
        have hε := levelBase_eps ℓ (wv γ)
        have h1 : (1 : Ordinal.{0}) < levelBase (ℓ + 1) (wv γ) :=
          one_lt_omega0.trans_le (omega_le_of_eps hε)
        rw [wv_phi]
        simp only [List.map_cons, List.map_replicate, ex_one, ex, psum, List.nil_append,
          psum_nil_rep, List.flatten_cons, flatten_rep_nil, List.append_nil]
        have hS : S [0] = 1 := by rw [S_singleton, opow_zero]
        rw [hS]
        refine Phi_lt_of_fp _ (nf_levelBase ℓ) (by simpa using hR) ?_ h1
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact h1
        · rw [List.eq_of_mem_replicate hv]; exact h1
      · -- `f(γ'+1)[n] = φ^{(ℓ)}(f(γ')+1, 0^{n+1})`
        have hR := levelBase_fp ℓ n (wv γ)
        have hε := levelBase_eps ℓ (wv γ)
        set F := levelBase (ℓ + 1) (wv γ)
        have hlt : levelBase (ℓ + 1) (wv γ') < F :=
          (nf_levelBase (ℓ + 1)).1.strictMono (wv_lt_of_some hFγ)
        have hE : ex (VT.succ (VT.phi (ℓ + 1) [] γ')) = [levelBase (ℓ + 1) (wv γ'), 0] := by
          rw [ex_succ_eq, ex_phi_succ_nil]; rfl
        have hX : S [levelBase (ℓ + 1) (wv γ'), 0] < F := by
          rw [← hε]
          apply S_lt
          intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact hlt
          · exact zero_le.trans_lt hlt
        rw [wv_phi]
        simp only [List.map_cons, List.map_replicate, hE, ex, psum, List.nil_append,
          psum_nil_rep, List.flatten_cons, flatten_rep_nil, List.append_nil]
        refine Phi_lt_of_fp _ (nf_levelBase ℓ) (by simpa using hR) ?_ hX
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hX
        · rw [List.eq_of_mem_replicate hv]; exact hX
      · -- `f(λ)[n] = f(λ[n])`
        rw [wv_phi_zeros (ℓ + 1) (by simp)]
        exact (nf_levelBase (ℓ + 1)).1.strictMono (ihγ g hFγ n)
    · ------------------------------------------------ a last nonzero argument `β`
      obtain ⟨z, rfl, hzm, hz, hβ⟩ := splitLast_some hs
      subst hzm
      have hmem : β ∈ s ++ β :: z := by simp
      have ihβ := iha β hmem
      rcases hFγ : vfs γ with (_ | γ') | g <;> rcases hFβ : vfs β with (_ | β') | f' <;>
        simp [vfsPhi, hFγ, hFβ] at h <;> subst h
      · -- `γ = 0`, `β = β' + 1`
        have hB := wv_lt_of_some hFβ
        induction n with
        | zero => exact wv_zero ▸ wv_pos_phi _ _ _
        | succ k ih =>
          beta_reduce at ih ⊢
          rw [Function.iterate_succ_apply']
          exact stepT_lt ℓ s hz γ hB ih
      · -- `γ = 0`, `β` limit
        have hB := ihβ f' hFβ n
        have := stepT_lt ℓ s (β' := f' n) hz γ hB (X := VT.zero) (wv_zero ▸ wv_pos_phi _ _ _)
        rcases z with _ | ⟨z0, z⟩
        · -- no trailing zeros: `φ(s, β[n], 0)`
          simpa [stepT] using this
        · -- `φ(s, β[n], z, 0)` coincides with the step from `0`
          simpa [stepT, List.replicate_succ] using this
      · -- `γ = γ' + 1`, `β = β' + 1`
        have hB := wv_lt_of_some hFβ
        have h0 := wv_succ_phi_lt ℓ (s ++ β :: z) (wv_lt_of_some hFγ)
        induction n with
        | zero => exact h0
        | succ k ih =>
          beta_reduce at ih ⊢
          rw [Function.iterate_succ_apply']
          exact stepT_lt ℓ s hz γ hB ih
      · -- `γ = γ' + 1`, `β` limit
        exact stepT_lt ℓ s hz γ (ihβ f' hFβ n) (wv_succ_phi_lt ℓ _ (wv_lt_of_some hFγ))
      · -- `γ` limit
        rw [wv_phi, wv_phi]
        exact Phi_lt_Phi_last (nf_levelBase ℓ) _ (S_append_lt (ihγ g hFγ n) _)
      · rw [wv_phi, wv_phi]
        exact Phi_lt_Phi_last (nf_levelBase ℓ) _ (S_append_lt (ihγ g hFγ n) _)
      · rw [wv_phi, wv_phi]
        exact Phi_lt_Phi_last (nf_levelBase ℓ) _ (S_append_lt (ihγ g hFγ n) _)

/-- Limits have value at least `ω`. -/
theorem omega_le_wv : ∀ (t : VT) (f : ℕ → VT), vfs t = .inr f → ω ≤ wv t := by
  intro t
  induction t using VT.ind with
  | hz => intro f h; rw [vfs_zero] at h; simp at h
  | ha p r ihp ihr =>
    intro f h
    rw [vfs_add] at h
    rcases hr : vfs r with (_ | r') | g <;> rw [hr] at h <;> simp only [vfsAdd] at h
    · have := ihp f h
      unfold wv at this ⊢
      rwa [ex_add, ex_of_isZ (vfs_none r hr), List.append_nil]
    · simp at h
    · have := ihr g hr
      unfold wv at this ⊢
      rw [ex_add, S_append_comm]
      exact this.trans (S_le_append _ _)
  | hp ℓ args γ iha ihγ =>
    intro f h
    rw [vfs_phi] at h
    rcases hs : splitLast args with _ | ⟨s, β, m⟩ <;> rw [hs] at h <;> simp only [Option.map] at h
    · have hall := splitLast_none hs
      rw [wv_phi_zeros ℓ hall]
      rcases ℓ with _ | ℓ
      · have h1 : 1 ≤ wv γ := by
          rcases hFγ : vfs γ with (_ | γ') | g <;> simp [vfsPhi, hFγ] at h
          · exact Order.one_le_iff_pos.2 ((zero_le).trans_lt (wv_lt_of_some hFγ))
          · exact (one_lt_omega0.le).trans (ihγ g hFγ)
        calc ω = ω ^ (1 : Ordinal.{0}) := (opow_one _).symm
          _ ≤ ω ^ wv γ := opow_le_opow_right omega0_pos h1
      · exact omega_le_of_eps (levelBase_eps ℓ (wv γ))
    · obtain ⟨z, rfl, -, -, hβ⟩ := splitLast_some hs
      have hne : ¬(ℓ = 0 ∧ (s ++ β :: z).all VT.isZ = true) := by
        rintro ⟨-, hall⟩
        rw [List.all_eq_true] at hall
        rw [hall β (by simp)] at hβ; simp at hβ
      exact omega_le_of_eps (wv_phi_eps hne γ)

end

end TreeLean
