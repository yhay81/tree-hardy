import TreeLean.Spec.FinVeblenNF
import TreeLean.Proof.VTSize

/-!
# M5: the natural value is strictly monotone on normal forms

Main result (`nf_main`): for normal forms `s t`,
`repr s < repr t → wv s < wv t` and `repr s = repr t → s = t`.
So along *any* fundamental sequence of normal forms the code value drops — the choice of
fundamental sequences no longer matters.

Part 1 (this section): unfolding, levels, padding, and two invariants proved by structural
induction:
* (I1) the arguments of a normal-form principal term are below it in `wv`;
* (I3) `wv γ < f_ℓ(wv γ)` unless `γ` is a level-`≥ ℓ` fixed point (`FixP ℓ γ`).
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## Unfolding -/

theorem NF_zero : NF VT.zero := by rw [NF]; trivial

theorem NF_add_iff (p r : VT) : NF (VT.add p r) ↔
    p.isPhi = true ∧ NF p ∧ NF r ∧ r ≠ VT.zero ∧ r.lead.repr ≤ p.repr := by rw [NF]

theorem NF_phi_iff (ℓ : ℕ) (args : List VT) (γ : VT) : NF (VT.phi ℓ args γ) ↔
    (∀ a ∈ args, NF a ∧ a.repr < (VT.phi ℓ args γ).repr) ∧ NF γ ∧
      γ.repr < (VT.phi ℓ args γ).repr ∧ args.head? ≠ some VT.zero := by rw [NF]

theorem repr_zero : VT.zero.repr = 0 := by rw [VT.repr]

theorem repr_add (p r : VT) : (VT.add p r).repr = p.repr + r.repr := by rw [VT.repr]

theorem repr_phi (ℓ : ℕ) (args : List VT) (γ : VT) :
    (VT.phi ℓ args γ).repr = Phi (levelBase ℓ) (args.map VT.repr) γ.repr := by rw [VT.repr]

theorem wv_add (p r : VT) : wv (VT.add p r) = S (ex p ++ ex r) := by unfold wv; rw [ex_add]

/-! ## Powers of `ω` -/

theorem levelBase_opow (ℓ : ℕ) (y : Ordinal.{0}) : ∃ z : Ordinal.{0}, levelBase ℓ y = ω ^ z := by
  rcases ℓ with _ | ℓ
  · exact ⟨y, rfl⟩
  · exact ⟨_, (levelBase_eps ℓ y).symm⟩

theorem repr_phi_opow (ℓ : ℕ) (args : List VT) (γ : VT) :
    ∃ z : Ordinal.{0}, (VT.phi ℓ args γ).repr = ω ^ z := by
  rw [repr_phi]
  obtain ⟨y, hy⟩ := Phi_mem_range (args.map VT.repr) (nf_levelBase ℓ) γ.repr
  rw [← hy]; exact levelBase_opow ℓ y

theorem repr_phi_pos (ℓ : ℕ) (args : List VT) (γ : VT) : 0 < (VT.phi ℓ args γ).repr := by
  obtain ⟨z, hz⟩ := repr_phi_opow ℓ args γ
  rw [hz]; exact opow_pos _ omega0_pos

theorem NF_isZ {t : VT} (h : NF t) (hz : t.isZ = true) : t = VT.zero := by
  cases t with
  | zero => rfl
  | add p r =>
    obtain ⟨hp, -⟩ := (NF_add_iff p r).1 h
    cases p <;> simp_all [isZ, isPhi]
  | phi => simp [isZ] at hz

theorem NF_ne_zero_isZ {t : VT} (h : NF t) (hne : t ≠ VT.zero) : t.isZ = false := by
  cases hz : t.isZ
  · rfl
  · exact absurd (NF_isZ h hz) hne

theorem NF_repr_pos {t : VT} (h : NF t) (hne : t ≠ VT.zero) : 0 < t.repr := by
  cases t with
  | zero => exact absurd rfl hne
  | add p r =>
    obtain ⟨hp, -⟩ := (NF_add_iff p r).1 h
    cases p with
    | phi ℓ a g => rw [repr_add]; exact (repr_phi_pos ℓ a g).trans_le (le_add_right le_rfl)
    | _ => simp [isPhi] at hp
  | phi ℓ a g => exact repr_phi_pos ℓ a g

theorem NF_eq_zero {t : VT} (h : NF t) (h0 : t.repr = 0) : t = VT.zero := by
  by_contra hne
  exact (NF_repr_pos h hne).ne' h0

theorem ex_ne_nil {t : VT} (h : NF t) (hne : t ≠ VT.zero) : ex t ≠ [] := by
  intro he
  rw [ex_eq_nil_iff] at he
  rw [NF_ne_zero_isZ h hne] at he
  exact Bool.false_ne_true he

theorem wv_pos_NF {t : VT} (h : NF t) (hne : t ≠ VT.zero) : 0 < wv t := S_pos (ex_ne_nil h hne)

/-! ## Sums -/

/-- A normal-form sum is below a power of `ω` as soon as its first summand is. -/
theorem repr_lt_of_lead : ∀ {t : VT}, NF t → t ≠ VT.zero → ∀ {z : Ordinal.{0}},
    t.lead.repr < ω ^ z → t.repr < ω ^ z
  | VT.zero, _, h, _, _ => absurd rfl h
  | VT.phi _ _ _, _, _, _, h => by simpa [lead] using h
  | VT.add p r, h, _, z, hl => by
    obtain ⟨-, -, hrn, hr0, hle⟩ := (NF_add_iff p r).1 h
    rw [repr_add]
    have hp' : p.repr < ω ^ z := by simpa [lead] using hl
    exact isPrincipal_add_omega0_opow z hp' (repr_lt_of_lead hrn hr0 (hle.trans_lt hp'))

theorem lead_le (t : VT) : t.lead.repr ≤ t.repr := by
  cases t with
  | add p r => rw [repr_add]; exact le_add_right le_rfl
  | _ => exact le_rfl

theorem repr_lt_add {p r : VT} (h : NF (VT.add p r)) : p.repr < (VT.add p r).repr := by
  obtain ⟨-, -, hrn, hr0, -⟩ := (NF_add_iff p r).1 h
  rw [repr_add]
  exact lt_add_of_pos_right _ (NF_repr_pos hrn hr0)

theorem S_lt_append_ne (l : List Ordinal.{0}) {r : List Ordinal.{0}} (hr : r ≠ []) :
    S l < S (l ++ r) := by
  obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  rw [S_congr (List.perm_middle)]
  exact (S_le_append l r).trans_lt (S_lt_cons x _)

theorem wv_lt_add {p r : VT} (h : NF (VT.add p r)) : wv p < wv (VT.add p r) := by
  obtain ⟨-, -, hrn, hr0, -⟩ := (NF_add_iff p r).1 h
  rw [wv_add]; exact S_lt_append_ne _ (ex_ne_nil hrn hr0)

/-! ## Levels -/

theorem fix_of_lift1 {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) {R : Ordinal.{0}}
    (h : lift 1 g R = R) : g R = R :=
  le_antisymm (((goodOp_lift 1).infl g hg R).trans h.le) hg.1.strictMono.le_apply

theorem levelBase_fix_succ (ℓ : ℕ) (y : Ordinal.{0}) :
    levelBase ℓ (levelBase (ℓ + 1) y) = levelBase (ℓ + 1) y :=
  fix_of_lift1 (nf_levelBase ℓ) (levelBase_fp ℓ 0 y)

theorem levelBase_range_of_lt {ℓ : ℕ} : ∀ {m : ℕ}, ℓ < m → ∀ y, ∃ y', levelBase m y = levelBase (ℓ + 1) y'
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, h, y => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · obtain ⟨y', hy'⟩ := levelBase_range_of_lt h (levelBase (m + 1) y)
      exact ⟨y', by rw [← levelBase_fix_succ m y, hy']⟩
    · exact ⟨y, rfl⟩

theorem lift_fix_of_lt {ℓ m : ℕ} (h : ℓ < m) (y : Ordinal.{0}) :
    ∀ k, lift k (levelBase ℓ) (levelBase m y) = levelBase m y := by
  obtain ⟨y', hy'⟩ := levelBase_range_of_lt h y
  intro k
  rcases k with _ | k
  · show levelBase ℓ (levelBase m y) = _
    rw [hy']; exact fix_of_lift1 (nf_levelBase ℓ) (levelBase_fp ℓ 0 y')
  · rw [hy']; exact levelBase_fp ℓ k y'

theorem levelBase_le_succ (ℓ : ℕ) (x : Ordinal.{0}) : levelBase ℓ x ≤ levelBase (ℓ + 1) x := by
  calc levelBase ℓ x ≤ levelBase ℓ (levelBase (ℓ + 1) x) :=
        (nf_levelBase ℓ).1.strictMono.monotone (nf_levelBase (ℓ + 1)).1.strictMono.le_apply
    _ = levelBase (ℓ + 1) x := levelBase_fix_succ ℓ x

theorem opow_le_levelBase : ∀ (ℓ : ℕ) (x : Ordinal.{0}), ω ^ x ≤ levelBase ℓ x
  | 0, _ => le_rfl
  | ℓ + 1, x => (opow_le_levelBase ℓ x).trans (levelBase_le_succ ℓ x)

/-- Higher principal values are fixed points of every lift of a lower base. -/
theorem lift_fix_Phi {ℓ m : ℕ} (h : ℓ < m) (V : List Ordinal.{0}) (x : Ordinal.{0}) (k : ℕ) :
    lift k (levelBase ℓ) (Phi (levelBase m) V x) = Phi (levelBase m) V x := by
  obtain ⟨y, hy⟩ := Phi_mem_range V (nf_levelBase m) x
  rw [← hy]; exact lift_fix_of_lt h y k

/-! ## Padding with leading zeros -/

theorem repr_pad (k ℓ : ℕ) (A : List VT) (γ : VT) :
    (VT.phi ℓ (List.replicate k VT.zero ++ A) γ).repr = (VT.phi ℓ A γ).repr := by
  rw [repr_phi, repr_phi, List.map_append, List.map_replicate, repr_zero, Phi_replicate_zero]

theorem wv_pad (k ℓ : ℕ) (A : List VT) (γ : VT) :
    wv (VT.phi ℓ (List.replicate k VT.zero ++ A) γ) = wv (VT.phi ℓ A γ) := by
  rw [wv_phi, wv_phi, List.map_append, List.map_replicate, ex_zero, psum_append, psum_nil_rep,
    List.flatten_append, flatten_rep_nil, List.nil_append, List.nil_append, S_nil,
    Phi_replicate_zero]

/-! ## Arithmetic of `S` -/

theorem S_flatten_lt {z : Ordinal.{0}} : ∀ {Es : List (List Ordinal.{0})},
    (∀ E ∈ Es, S E < ω ^ z) → S Es.flatten < ω ^ z
  | [], _ => by rw [List.flatten_nil, S_nil]; exact opow_pos _ omega0_pos
  | E :: Es, h => by
    rw [List.flatten_cons]
    exact S_append_lt_opow (h E (by simp)) (S_flatten_lt (fun E' hE' => h E' (by simp [hE'])))

theorem psum_lt {z : Ordinal.{0}} : ∀ (acc : List Ordinal.{0}) (Es : List (List Ordinal.{0})),
    S acc < ω ^ z → (∀ E ∈ Es, S E < ω ^ z) → ∀ v ∈ psum acc Es, v < ω ^ z
  | _, [], _, _, v, hv => by simp [psum] at hv
  | acc, E :: Es, hacc, h, v, hv => by
    have h1 : S (acc ++ E) < ω ^ z := S_append_lt_opow hacc (h E (by simp))
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h1
    · exact psum_lt (acc ++ E) Es h1 (fun E' hE' => h E' (by simp [hE'])) v hv

theorem psum_last : ∀ (acc : List Ordinal.{0}) (Es : List (List Ordinal.{0})), Es ≠ [] →
    ∃ V', psum acc Es = V' ++ [S (acc ++ Es.flatten)]
  | _, [], h => absurd rfl h
  | acc, [E], _ => ⟨[], by simp [psum]⟩
  | acc, E :: E' :: Es, _ => by
    obtain ⟨V', hV'⟩ := psum_last (acc ++ E) (E' :: Es) (by simp)
    refine ⟨S (acc ++ E) :: V', ?_⟩
    rw [psum, hV', List.flatten_cons, List.append_assoc]; rfl

theorem S_le_flatten {E : List Ordinal.{0}} {Es : List (List Ordinal.{0})} (h : E ∈ Es) :
    S E ≤ S Es.flatten := by
  obtain ⟨Es₁, Es₂, rfl⟩ := List.append_of_mem h
  rw [List.flatten_append, List.flatten_cons, ← List.append_assoc,
    S_congr ((List.perm_append_comm).append_right _), List.append_assoc]
  exact S_le_append _ _

/-- A list of at least two exponents does not sum to a power of `ω`. -/
theorem S_not_opow {l : List Ordinal.{0}} (hl : 2 ≤ l.length) (z : Ordinal.{0}) : S l ≠ ω ^ z := by
  intro hz
  have hne : l ≠ [] := by rintro rfl; simp at hl
  obtain ⟨m, hm, hmax⟩ := exists_max hne
  have he : l.erase m ≠ [] := by
    intro h
    have := List.length_erase_of_mem hm
    rw [h] at this; simp at this; omega
  have h1 : ω ^ m < S l := by
    rw [S_eq_of_max hm hmax]; exact lt_add_of_pos_right _ (S_pos he)
  have h2 : S l < ω ^ (m + 1) := S_lt (fun x hx => Order.lt_add_one_iff.2 (hmax x hx))
  rw [hz] at h1 h2
  have h3 := (opow_lt_opow_iff_right one_lt_omega0).1 h1
  have h4 := (opow_lt_opow_iff_right one_lt_omega0).1 h2
  exact absurd (Order.lt_add_one_iff.1 h4) (not_le.2 h3)

/-- `φ_g(…, c, c) > c`. -/
theorem Phi_last_gt {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) {c : Ordinal.{0}} (hc : 0 < c)
    (P : List Ordinal.{0}) : c < Phi g (P ++ [c]) c := by
  have h1 : Phi g (List.replicate P.length 0 ++ [c]) c ≤ Phi g (P ++ [c]) c := by
    apply Phi_mono hg _ le_rfl
    refine List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem]
    by_cases hi : i < P.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi]
      simp
    · have : i = P.length := by simp at h1; omega
      subst this; simp
  rw [Phi_replicate_zero] at h1
  refine lt_of_lt_of_le ?_ h1
  show c < vF (lift 0) g c c
  have h2 : c ≤ vF (lift 0) g c 0 := (vF_zero_strictMono (goodOp_lift 0) hg).id_le c
  exact h2.trans_lt ((nf_vF (goodOp_lift 0) hg c).1.strictMono hc)

/-! ## Fixed points -/

/-- `γ` is a fixed point of `f_ℓ` for structural reasons. -/
def FixP (ℓ : ℕ) : VT → Prop
  | VT.phi m B _ => ℓ < m ∨ (m = ℓ ∧ B ≠ [])
  | _ => False

theorem repr_fix_of_FixP {ℓ : ℕ} {t : VT} (ht : NF t) (h : FixP ℓ t) :
    levelBase ℓ t.repr = t.repr := by
  cases t with
  | phi m B δ =>
    simp only [FixP] at h
    rw [repr_phi]
    rcases h with h | ⟨rfl, hB⟩
    · obtain ⟨y, hy⟩ := Phi_mem_range (B.map VT.repr) (nf_levelBase m) δ.repr
      rw [← hy]
      exact fix_of_lift1 (nf_levelBase ℓ) (lift_fix_of_lt h y 1)
    · obtain ⟨hargs, -, -, hhead⟩ := (NF_phi_iff m B δ).1 ht
      obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil hB
      have hb0 : b ≠ VT.zero := fun h => hhead (by simp [h])
      have hb := NF_repr_pos (hargs b (by simp)).1 hb0
      exact Phi_fp_of_ne (nf_levelBase m) _ _ ⟨b.repr, by simp, hb.ne'⟩
  | _ => simp [FixP] at h

/-- The invariants (I1) and (I3). -/
theorem nf_inv : ∀ t : VT, NF t →
    (∀ ℓ, ¬ FixP ℓ t → wv t < levelBase ℓ (wv t)) ∧
    (∀ m B δ, t = VT.phi m B δ → (∀ x ∈ B, wv x < wv t) ∧ wv δ < wv t) := by
  intro t
  induction t using VT.ind with
  | hz =>
    intro _
    refine ⟨fun ℓ _ => ?_, fun m B δ h => by cases h⟩
    rw [wv_zero]; exact (nf_levelBase ℓ).2
  | ha p r ihp ihr =>
    intro h
    obtain ⟨hp, hpn, hrn, hr0, -⟩ := (NF_add_iff p r).1 h
    refine ⟨fun ℓ _ => ?_, fun m B δ h => by cases h⟩
    have hlen : 2 ≤ (ex p ++ ex r).length := by
      cases p with
      | phi a b c =>
        obtain ⟨x, hx⟩ := ex_phi_single a b c
        have := ex_ne_nil hrn hr0
        rw [hx, List.singleton_append, List.length_cons]
        have : 0 < (ex r).length := List.length_pos_of_ne_nil this
        omega
      | _ => simp [isPhi] at hp
    rw [wv_add]
    set y := S (ex p ++ ex r)
    have h1 : y ≤ ω ^ y := right_le_opow _ one_lt_omega0
    have h2 := opow_le_levelBase ℓ y
    rcases (h1.trans h2).lt_or_eq with h3 | h3
    · exact h3
    · exfalso
      have : ω ^ y = y := le_antisymm (h2.trans h3.symm.le) h1
      exact S_not_opow hlen y this.symm
  | hp m B δ iha ihδ =>
    intro ht
    obtain ⟨hargs, hδn, hδlt, hhead⟩ := (NF_phi_iff m B δ).1 ht
    have IB := fun x hx => iha x hx (hargs x hx).1
    have Iδ := ihδ hδn
    -- (I1) first
    have I1 : (∀ x ∈ B, wv x < wv (VT.phi m B δ)) ∧ wv δ < wv (VT.phi m B δ) := by
      rcases B with _ | ⟨b, B'⟩
      · refine ⟨by simp, ?_⟩
        rw [wv_phi_zeros m (by simp)]
        apply Iδ.1 m
        intro hfix
        have := repr_fix_of_FixP hδn hfix
        rw [repr_phi] at hδlt
        simp only [List.map_nil] at hδlt
        exact absurd this (ne_of_gt hδlt)
      · have hb0 : b ≠ VT.zero := fun h => hhead (by simp [h])
        have hbn := (hargs b (by simp)).1
        set E := (b :: B').map ex
        have hflat : E.flatten ≠ [] := by
          simp only [E, List.map_cons, List.flatten_cons]
          exact fun h => ex_ne_nil hbn hb0 (List.append_eq_nil_iff.1 h).1
        obtain ⟨V', hV'⟩ := psum_last [] E (by simp [E])
        rw [List.nil_append] at hV'
        have hval : wv (VT.phi m (b :: B') δ) = Phi (levelBase m) (V' ++ [S E.flatten])
            (S (E.flatten ++ ex δ)) := by rw [wv_phi, hV']
        have hflat_lt : S E.flatten < wv (VT.phi m (b :: B') δ) := by
          rw [hval]
          by_cases hδ0 : δ = VT.zero
          · subst hδ0
            rw [ex_zero, List.append_nil]
            exact Phi_last_gt (nf_levelBase m) (S_pos hflat) V'
          · exact (S_lt_append_ne _ (ex_ne_nil hδn hδ0)).trans_le (le_Phi (nf_levelBase m) _ _)
        refine ⟨fun x hx => ?_, ?_⟩
        · have : S (ex x) ≤ S E.flatten := S_le_flatten (List.mem_map_of_mem hx)
          exact this.trans_lt hflat_lt
        · show S (ex δ) < _
          rw [hval]
          refine lt_of_lt_of_le ?_ (le_Phi (nf_levelBase m) _ _)
          rw [S_congr List.perm_append_comm]
          exact S_lt_append_ne _ hflat
    refine ⟨fun ℓ hnf => ?_, fun m' B' δ' h => by cases h; exact I1⟩
    simp only [FixP, not_or, not_and] at hnf
    obtain ⟨hlt, heq⟩ := hnf
    rcases (not_lt.1 hlt).lt_or_eq with hml | rfl
    · -- lower level: `wv t` is not a fixed point of `f_ℓ`
      set R := wv (VT.phi m B δ)
      by_contra hcon
      have hR : levelBase ℓ R = R :=
        le_antisymm (not_lt.1 hcon) (nf_levelBase ℓ).1.strictMono.le_apply
      have hε : ω ^ R = R := by
        obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
        rw [← hR, levelBase_eps, hR]
      have hlift : ∀ k, lift k (levelBase m) R = R := fun k => by
        rw [← hR]; exact lift_fix_of_lt hml R k
      have hE : ∀ E ∈ B.map ex, S E < ω ^ R := by
        intro E hE
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hE
        rw [hε]; exact I1.1 x hx
      have hδR : S (ex δ) < ω ^ R := by rw [hε]; exact I1.2
      have key : Phi (levelBase m) (psum [] (B.map ex)) (S ((B.map ex).flatten ++ ex δ)) < R := by
        refine Phi_lt_of_fp _ (nf_levelBase m) (hlift _) (fun v hv => ?_) ?_
        · rw [← hε]
          exact psum_lt [] _ (by rw [S_nil]; exact opow_pos _ omega0_pos) hE v hv
        · rw [← hε]; exact S_append_lt_opow (S_flatten_lt hE) hδR
      rw [← wv_phi] at key
      exact lt_irrefl _ key
    · -- same level: no arguments, `t = f_ℓ(δ)`
      have hB : B = [] := by
        by_contra hB
        exact heq rfl hB
      subst hB
      have h1 := I1.2
      rw [wv_phi_zeros m (by simp)] at h1 ⊢
      exact (nf_levelBase m).1.strictMono h1


/-! ## Part 2: comparison of normal forms -/

/-- The comparison property for a pair of terms. -/
def Cmp (s t : VT) : Prop := (s.repr < t.repr → wv s < wv t) ∧ (s.repr = t.repr → s = t)

/-- The induction hypothesis: `Cmp` for all pairs of normal forms of total size `< K`. -/
def IHB (K : ℕ) : Prop := ∀ s t : VT, sizeOf s + sizeOf t < K → NF s → NF t → Cmp s t

theorem psum_length : ∀ (acc : List Ordinal.{0}) (L : List (List Ordinal.{0})),
    (psum acc L).length = L.length
  | _, [] => rfl
  | acc, E :: L => by rw [psum, List.length_cons, psum_length, List.length_cons]

theorem size_arg_lt {ℓ : ℕ} {A : List VT} {γ x : VT} (h : x ∈ A) :
    sizeOf x < sizeOf (VT.phi ℓ A γ) := by
  have := List.sizeOf_lt_of_mem h
  simp only [VT.phi.sizeOf_spec]; omega

theorem size_last_lt (ℓ : ℕ) (A : List VT) (γ : VT) : sizeOf γ < sizeOf (VT.phi ℓ A γ) := by
  simp only [VT.phi.sizeOf_spec]; omega

theorem size_zero_lt (ℓ : ℕ) (A : List VT) (γ : VT) :
    sizeOf VT.zero < sizeOf (VT.phi ℓ A γ) := by
  have : 0 < sizeOf γ := by cases γ <;> simp
  simp only [VT.phi.sizeOf_spec, VT.zero.sizeOf_spec]; omega

theorem mem_pad {k : ℕ} {A : List VT} {x : VT} (h : x ∈ List.replicate k VT.zero ++ A) :
    x = VT.zero ∨ x ∈ A := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl (List.eq_of_mem_replicate h)
  · exact Or.inr h

/-- Facts about the entries of a padded argument list of a normal form. -/
theorem pad_facts {ℓ : ℕ} {A : List VT} {γ : VT} (hs : NF (VT.phi ℓ A γ)) {k : ℕ} {x : VT}
    (h : x ∈ List.replicate k VT.zero ++ A) :
    NF x ∧ x.repr < (VT.phi ℓ A γ).repr ∧ sizeOf x < sizeOf (VT.phi ℓ A γ) := by
  obtain ⟨hargs, -⟩ := (NF_phi_iff ℓ A γ).1 hs
  rcases mem_pad h with rfl | hx
  · exact ⟨NF_zero, by rw [repr_zero]; exact repr_phi_pos _ _ _, size_zero_lt _ _ _⟩
  · exact ⟨(hargs x hx).1, (hargs x hx).2, size_arg_lt hx⟩

theorem first_diff {α : Type} : ∀ (L₁ L₂ : List α), L₁.length = L₂.length → L₁ = L₂ ∨
    ∃ P v w V W, L₁ = P ++ v :: V ∧ L₂ = P ++ w :: W ∧ v ≠ w ∧ V.length = W.length
  | [], [], _ => Or.inl rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: L₁, b :: L₂, h => by
    rcases Classical.em (a = b) with hab | hab
    · subst hab
      rcases first_diff L₁ L₂ (by simpa using h) with h' | ⟨P, v, w, V, W, h1, h2, h3, h4⟩
      · exact Or.inl (by rw [h'])
      · exact Or.inr ⟨a :: P, v, w, V, W, by rw [h1]; rfl, by rw [h2]; rfl, h3, h4⟩
    · exact Or.inr ⟨[], a, b, L₁, L₂, rfl, rfl, hab, by simpa using h⟩

theorem strip_zeros : ∀ (a b : ℕ) (A B : List VT), A.head? ≠ some VT.zero →
    B.head? ≠ some VT.zero → List.replicate a VT.zero ++ A = List.replicate b VT.zero ++ B → A = B
  | 0, 0, A, B, _, _, h => by simpa using h
  | a + 1, 0, A, B, _, hB, h => by
    simp only [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append] at h
    rw [← h] at hB; simp at hB
  | 0, b + 1, A, B, hA, _, h => by
    simp only [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append] at h
    rw [h] at hA; simp at hA
  | a + 1, b + 1, A, B, hA, hB, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    exact strip_zeros a b A B hA hB h

/-! ### Comparison lemmas for principal terms -/

theorem repr_lt_cross {ℓ m : ℕ} (h : ℓ < m) (A : List VT) (γ : VT) (B : List VT) (δ : VT)
    (hA : ∀ x ∈ A, x.repr < (VT.phi m B δ).repr) (hγ : γ.repr < (VT.phi m B δ).repr) :
    (VT.phi ℓ A γ).repr < (VT.phi m B δ).repr := by
  have hfix : ∀ k, lift k (levelBase ℓ) (VT.phi m B δ).repr = (VT.phi m B δ).repr := fun k => by
    rw [repr_phi m B δ]; exact lift_fix_Phi h _ _ k
  rw [repr_phi ℓ A γ]
  refine Phi_lt_of_fp _ (nf_levelBase ℓ) (hfix _) (fun v hv => ?_) hγ
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
  exact hA x hx

theorem wv_lt_cross {ℓ m : ℕ} (h : ℓ < m) (A : List VT) (γ : VT) (B : List VT) (δ : VT)
    (hA : ∀ x ∈ A, wv x < wv (VT.phi m B δ)) (hγ : wv γ < wv (VT.phi m B δ)) :
    wv (VT.phi ℓ A γ) < wv (VT.phi m B δ) := by
  have hε : ω ^ wv (VT.phi m B δ) = wv (VT.phi m B δ) :=
    wv_phi_eps (fun h' => absurd h'.1 (by omega)) δ
  have hfix : ∀ k, lift k (levelBase ℓ) (wv (VT.phi m B δ)) = wv (VT.phi m B δ) := fun k => by
    rw [wv_phi m B δ]; exact lift_fix_Phi h _ _ k
  have hE : ∀ E ∈ A.map ex, S E < ω ^ wv (VT.phi m B δ) := by
    intro E hE
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hE
    rw [hε]; exact hA x hx
  have hγ' : S (ex γ) < ω ^ wv (VT.phi m B δ) := by rw [hε]; exact hγ
  rw [wv_phi ℓ A γ]
  refine Phi_lt_of_fp _ (nf_levelBase ℓ) (hfix _) (fun v hv => ?_) ?_
  · have := psum_lt [] _ (by rw [S_nil]; exact opow_pos _ omega0_pos) hE v hv
    rwa [hε] at this
  · have := S_append_lt_opow (S_flatten_lt hE) hγ'
    rwa [hε] at this

theorem repr_lt_prefix (ℓ : ℕ) (P V W : List VT) (v w γ δ : VT) (hl : V.length = W.length)
    (hvw : v.repr < w.repr) (hV : ∀ x ∈ V, x.repr < (VT.phi ℓ (P ++ w :: W) δ).repr)
    (hγ : γ.repr < (VT.phi ℓ (P ++ w :: W) δ).repr) :
    (VT.phi ℓ (P ++ v :: V) γ).repr < (VT.phi ℓ (P ++ w :: W) δ).repr := by
  rw [repr_phi ℓ (P ++ w :: W) δ] at hV hγ ⊢
  rw [repr_phi ℓ (P ++ v :: V) γ]
  simp only [List.map_append, List.map_cons] at hV hγ ⊢
  exact Phi_lt_Phi_of_lt_prefix _ (nf_levelBase ℓ) hvw (by simp [hl])
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hV y hy) hγ

theorem wv_lt_prefix (ℓ : ℕ) (P V W : List VT) (v w γ δ : VT) (hl : V.length = W.length)
    (hvw : wv v < wv w) (hV : ∀ x ∈ V, wv x < wv (VT.phi ℓ (P ++ w :: W) δ))
    (hγ : wv γ < wv (VT.phi ℓ (P ++ w :: W) δ)) :
    wv (VT.phi ℓ (P ++ v :: V) γ) < wv (VT.phi ℓ (P ++ w :: W) δ) := by
  obtain ⟨z, hz⟩ := wv_phi_opow ℓ (P ++ w :: W) δ
  have hR := wv_phi_app ℓ P (w :: W) δ
  simp only [List.map_cons, psum, List.flatten_cons] at hR
  have hwR : S ((P.map ex).flatten ++ ex w) ≤ wv (VT.phi ℓ (P ++ w :: W) δ) := by
    rw [hR]
    refine le_trans ?_ (le_Phi (nf_levelBase ℓ) _ _)
    have e : (P.map ex).flatten ++ (ex w ++ (W.map ex).flatten) ++ ex δ =
        ((P.map ex).flatten ++ ex w) ++ ((W.map ex).flatten ++ ex δ) := by
      simp [List.append_assoc]
    rw [e]; exact S_le_append _ _
  have hu : S ((P.map ex).flatten ++ ex v) < S ((P.map ex).flatten ++ ex w) :=
    S_append_lt hvw _
  have hE : ∀ E ∈ V.map ex, S E < ω ^ z := by
    intro E hE
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hE
    rw [← hz]; exact hV x hx
  have hγ' : S (ex γ) < ω ^ z := by rw [← hz]; exact hγ
  have hAv : S ((P.map ex).flatten ++ ex v) < ω ^ z := by rw [← hz]; exact hu.trans_le hwR
  rw [wv_phi_app ℓ P (v :: V) γ]
  simp only [List.map_cons, psum, List.flatten_cons]
  rw [hR]
  refine Phi_lt_Phi_of_lt_prefix _ (nf_levelBase ℓ) hu (by simp [psum_length, hl])
    (fun e he => ?_) ?_
  · rw [← hR, hz]; exact psum_lt _ _ hAv hE e he
  · rw [← hR, hz]
    have e : (P.map ex).flatten ++ (ex v ++ (V.map ex).flatten) ++ ex γ =
        (((P.map ex).flatten ++ ex v) ++ (V.map ex).flatten) ++ ex γ := by
      simp [List.append_assoc]
    rw [e]
    exact S_append_lt_opow (S_append_lt_opow hAv (S_flatten_lt hE)) hγ'

/-! ### The cases -/

theorem principal_opow {t : VT} (h : t.isPhi = true) :
    (∃ z : Ordinal.{0}, t.repr = ω ^ z) ∧ ∃ x : Ordinal.{0}, wv t = ω ^ x := by
  cases t with
  | phi ℓ A γ => exact ⟨repr_phi_opow ℓ A γ, wv_phi_opow ℓ A γ⟩
  | _ => simp [isPhi] at h

theorem cmp_zero_left {t : VT} (ht : NF t) : Cmp VT.zero t := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hne : t ≠ VT.zero := by rintro rfl; exact lt_irrefl _ h
    rw [wv_zero]; exact wv_pos_NF ht hne
  · rw [repr_zero] at h; exact (NF_eq_zero ht h.symm).symm

theorem cmp_zero_right {s : VT} (hs : NF s) : Cmp s VT.zero := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [repr_zero] at h; exact absurd h (not_lt.2 zero_le)
  · rw [repr_zero] at h; exact NF_eq_zero hs h

/-- If `s` is below some argument `y` of `t` (or equal to it), then `Cmp s t`. -/
theorem cmp_via {s t y : VT} (IH : IHB (sizeOf s + sizeOf t)) (hs : NF s) (hy : NF y)
    (hsz : sizeOf y < sizeOf t) (hle : s.repr ≤ y.repr) (hyt : y.repr < t.repr)
    (hwy : wv y < wv t) : Cmp s t := by
  have IHsy := IH s y (by omega) hs hy
  refine ⟨fun _ => ?_, fun he => absurd (he ▸ hle) (not_le.2 hyt)⟩
  rcases hle.lt_or_eq with hlt | heq
  · exact (IHsy.1 hlt).trans hwy
  · rw [IHsy.2 heq]; exact hwy

/-- If `t < s`, then `Cmp s t` holds vacuously. -/
theorem cmp_of_gt {s t : VT} (h : t.repr < s.repr) : Cmp s t :=
  ⟨fun h' => absurd h' (not_lt.2 h.le), fun h' => absurd h' h.ne'⟩

theorem cmp_sum_sum {q u p r : VT} (IH : IHB (sizeOf (VT.add q u) + sizeOf (VT.add p r)))
    (hs : NF (VT.add q u)) (ht : NF (VT.add p r)) : Cmp (VT.add q u) (VT.add p r) := by
  obtain ⟨hqφ, hqn, hun, hu0, hule⟩ := (NF_add_iff q u).1 hs
  obtain ⟨hpφ, hpn, hrn, hr0, hrle⟩ := (NF_add_iff p r).1 ht
  simp only [VT.add.sizeOf_spec] at IH
  have IHqp := IH q p (by omega) hqn hpn
  obtain ⟨⟨zp, hzp⟩, ⟨xp, hxp⟩⟩ := principal_opow hpφ
  obtain ⟨⟨zq, hzq⟩, -⟩ := principal_opow hqφ
  rcases lt_trichotomy q.repr p.repr with h | h | h
  · have hup : u.repr < p.repr := by
      rw [hzp]; exact repr_lt_of_lead hun hu0 (hzp ▸ hule.trans_lt h)
    have hsp : (VT.add q u).repr < p.repr := by
      rw [hzp]; exact repr_lt_of_lead hs (by simp) (by simpa [lead] using hzp ▸ h)
    have hst := hsp.trans (repr_lt_add ht)
    refine ⟨fun _ => ?_, fun he => absurd he hst.ne⟩
    have h1 := IHqp.1 h
    have h2 := (IH u p (by omega) hun hpn).1 hup
    rw [hxp] at h1 h2
    calc wv (VT.add q u) = S (ex q ++ ex u) := wv_add q u
      _ < ω ^ xp := S_append_lt_opow h1 h2
      _ = wv p := hxp.symm
      _ < wv (VT.add p r) := wv_lt_add ht
  · have hqp := IHqp.2 h
    subst hqp
    have IHur := IH u r (by omega) hun hrn
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rw [repr_add, repr_add] at h'
      rw [wv_add, wv_add]
      exact S_append_lt (IHur.1 ((add_lt_add_iff_left _).1 h')) _
    · rw [repr_add, repr_add] at h'
      rw [IHur.2 (add_left_cancel h')]
  · have hrq : r.repr < q.repr := by
      rw [hzq]; exact repr_lt_of_lead hrn hr0 (hzq ▸ hrle.trans_lt h)
    have htq : (VT.add p r).repr < q.repr := by
      rw [hzq]; exact repr_lt_of_lead ht (by simp) (by simpa [lead] using hzq ▸ h)
    exact cmp_of_gt (htq.trans (repr_lt_add hs))

theorem cmp_phi_sum {ℓ : ℕ} {A : List VT} {γ p r : VT}
    (IH : IHB (sizeOf (VT.phi ℓ A γ) + sizeOf (VT.add p r)))
    (hs : NF (VT.phi ℓ A γ)) (ht : NF (VT.add p r)) : Cmp (VT.phi ℓ A γ) (VT.add p r) := by
  obtain ⟨hpφ, hpn, -, -, -⟩ := (NF_add_iff p r).1 ht
  have IHsp := IH (VT.phi ℓ A γ) p (by simp only [VT.add.sizeOf_spec]; omega) hs hpn
  obtain ⟨zs, hzs⟩ := repr_phi_opow ℓ A γ
  rcases lt_trichotomy (VT.phi ℓ A γ).repr p.repr with h | h | h
  · exact ⟨fun _ => (IHsp.1 h).trans (wv_lt_add ht),
      fun he => absurd he (h.trans (repr_lt_add ht)).ne⟩
  · have hsp := IHsp.2 h
    subst hsp
    exact ⟨fun _ => wv_lt_add ht, fun he => absurd he (repr_lt_add ht).ne⟩
  · apply cmp_of_gt
    rw [hzs]; exact repr_lt_of_lead ht (by simp) (by simpa [lead] using hzs ▸ h)

theorem cmp_sum_phi {q u : VT} {m : ℕ} {B : List VT} {δ : VT}
    (IH : IHB (sizeOf (VT.add q u) + sizeOf (VT.phi m B δ)))
    (hs : NF (VT.add q u)) (ht : NF (VT.phi m B δ)) : Cmp (VT.add q u) (VT.phi m B δ) := by
  obtain ⟨-, hqn, hun, hu0, hule⟩ := (NF_add_iff q u).1 hs
  simp only [VT.add.sizeOf_spec] at IH
  have IHqt := IH q _ (by omega) hqn ht
  obtain ⟨zt, hzt⟩ := repr_phi_opow m B δ
  obtain ⟨xt, hxt⟩ := wv_phi_opow m B δ
  rcases lt_trichotomy q.repr (VT.phi m B δ).repr with h | h | h
  · have hst : (VT.add q u).repr < (VT.phi m B δ).repr := by
      rw [hzt]; exact repr_lt_of_lead hs (by simp) (by simpa [lead] using hzt ▸ h)
    have hut : u.repr < (VT.phi m B δ).repr := by
      rw [hzt]; exact repr_lt_of_lead hun hu0 (hzt ▸ hule.trans_lt h)
    refine ⟨fun _ => ?_, fun he => absurd he hst.ne⟩
    have h1 := IHqt.1 h
    have h2 := (IH u _ (by omega) hun ht).1 hut
    rw [hxt] at h1 h2 ⊢
    rw [wv_add]; exact S_append_lt_opow h1 h2
  · exact cmp_of_gt (h ▸ repr_lt_add hs)
  · exact cmp_of_gt (h.trans (repr_lt_add hs))

theorem cmp_phi_lt {ℓ m : ℕ} (hlm : ℓ < m) {A B : List VT} {γ δ : VT}
    (IH : IHB (sizeOf (VT.phi ℓ A γ) + sizeOf (VT.phi m B δ)))
    (hs : NF (VT.phi ℓ A γ)) (ht : NF (VT.phi m B δ)) : Cmp (VT.phi ℓ A γ) (VT.phi m B δ) := by
  obtain ⟨hargs, hγn, hγlt, -⟩ := (NF_phi_iff ℓ A γ).1 hs
  by_cases h1 : ∀ x ∈ A, x.repr < (VT.phi m B δ).repr
  · by_cases h2 : γ.repr < (VT.phi m B δ).repr
    · have hlt := repr_lt_cross hlm A γ B δ h1 h2
      refine ⟨fun _ => ?_, fun he => absurd he hlt.ne⟩
      apply wv_lt_cross hlm A γ B δ
      · intro x hx
        have := size_arg_lt (ℓ := ℓ) (γ := γ) hx
        exact (IH x _ (by omega) (hargs x hx).1 ht).1 (h1 x hx)
      · have := size_last_lt ℓ A γ
        exact (IH γ _ (by omega) hγn ht).1 h2
    · exact cmp_of_gt ((not_lt.1 h2).trans_lt hγlt)
  · obtain ⟨x, hx, hle⟩ : ∃ x ∈ A, (VT.phi m B δ).repr ≤ x.repr := by
      by_contra hc
      exact h1 (fun x hx => not_le.1 (fun hle => hc ⟨x, hx, hle⟩))
    exact cmp_of_gt (hle.trans_lt (hargs x hx).2)

theorem cmp_phi_gt {ℓ m : ℕ} (hml : m < ℓ) {A B : List VT} {γ δ : VT}
    (IH : IHB (sizeOf (VT.phi ℓ A γ) + sizeOf (VT.phi m B δ)))
    (hs : NF (VT.phi ℓ A γ)) (ht : NF (VT.phi m B δ)) : Cmp (VT.phi ℓ A γ) (VT.phi m B δ) := by
  obtain ⟨hargs, hδn, hδlt, -⟩ := (NF_phi_iff m B δ).1 ht
  obtain ⟨I1B, I1δ⟩ := (nf_inv _ ht).2 m B δ rfl
  by_cases h1 : ∃ y ∈ B, (VT.phi ℓ A γ).repr ≤ y.repr
  · obtain ⟨y, hy, hle⟩ := h1
    exact cmp_via IH hs (hargs y hy).1 (size_arg_lt hy) hle (hargs y hy).2 (I1B y hy)
  · by_cases h2 : (VT.phi ℓ A γ).repr ≤ δ.repr
    · exact cmp_via IH hs hδn (size_last_lt m B δ) h2 hδlt I1δ
    · apply cmp_of_gt
      refine repr_lt_cross hml B δ A γ (fun y hy => ?_) (not_le.1 h2)
      exact not_le.1 (fun hle => h1 ⟨y, hy, hle⟩)

theorem cmp_phi_same {ℓ : ℕ} {A B : List VT} {γ δ : VT}
    (IH : IHB (sizeOf (VT.phi ℓ A γ) + sizeOf (VT.phi ℓ B δ)))
    (hs : NF (VT.phi ℓ A γ)) (ht : NF (VT.phi ℓ B δ)) : Cmp (VT.phi ℓ A γ) (VT.phi ℓ B δ) := by
  obtain ⟨hargsA, hγn, hγlt, hheadA⟩ := (NF_phi_iff ℓ A γ).1 hs
  obtain ⟨hargsB, hδn, hδlt, hheadB⟩ := (NF_phi_iff ℓ B δ).1 ht
  obtain ⟨I1B, I1δ⟩ := (nf_inv _ ht).2 ℓ B δ rfl
  set L := max A.length B.length
  have hlen : (List.replicate (L - A.length) VT.zero ++ A).length =
      (List.replicate (L - B.length) VT.zero ++ B).length := by simp; omega
  rcases first_diff _ _ hlen with heq | ⟨P, v, w, V, W, hA', hB', hvw, hVW⟩
  · -- the same arguments: compare the last arguments
    have hAB : A = B := strip_zeros _ _ A B hheadA hheadB heq
    subst hAB
    have IHγδ := IH γ δ (by have := size_last_lt ℓ A γ; have := size_last_lt ℓ A δ; omega)
      hγn hδn
    have hmono := (nf_Phi (A.map VT.repr) (nf_levelBase ℓ)).1.strictMono
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [repr_phi, repr_phi] at h
      rw [wv_phi, wv_phi]
      exact Phi_lt_Phi_last (nf_levelBase ℓ) _ (S_append_lt (IHγδ.1 (hmono.lt_iff_lt.1 h)) _)
    · rw [repr_phi, repr_phi] at h
      rw [IHγδ.2 (hmono.injective h)]
  · -- a first difference `v ≠ w`
    have hrs : (VT.phi ℓ (P ++ v :: V) γ).repr = (VT.phi ℓ A γ).repr := by
      rw [← hA']; exact repr_pad _ _ _ _
    have hrt : (VT.phi ℓ (P ++ w :: W) δ).repr = (VT.phi ℓ B δ).repr := by
      rw [← hB']; exact repr_pad _ _ _ _
    have hws : wv (VT.phi ℓ (P ++ v :: V) γ) = wv (VT.phi ℓ A γ) := by
      rw [← hA']; exact wv_pad _ _ _ _
    have hwt : wv (VT.phi ℓ (P ++ w :: W) δ) = wv (VT.phi ℓ B δ) := by
      rw [← hB']; exact wv_pad _ _ _ _
    have hvA : v ∈ List.replicate (L - A.length) VT.zero ++ A := by rw [hA']; simp
    have hwB : w ∈ List.replicate (L - B.length) VT.zero ++ B := by rw [hB']; simp
    have hVA : ∀ x ∈ V, x ∈ List.replicate (L - A.length) VT.zero ++ A := fun x hx => by
      rw [hA']; simp [hx]
    have hWB : ∀ y ∈ W, y ∈ List.replicate (L - B.length) VT.zero ++ B := fun y hy => by
      rw [hB']; simp [hy]
    obtain ⟨hvn, -, hvsz⟩ := pad_facts hs hvA
    obtain ⟨hwn, -, hwsz⟩ := pad_facts ht hwB
    have IHvw := IH v w (by omega) hvn hwn
    have hne : v.repr ≠ w.repr := fun h => hvw (IHvw.2 h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · by_cases hall : (∀ x ∈ V, x.repr < (VT.phi ℓ B δ).repr) ∧ γ.repr < (VT.phi ℓ B δ).repr
      · have hlt' : (VT.phi ℓ A γ).repr < (VT.phi ℓ B δ).repr := by
          rw [← hrs, ← hrt]
          exact repr_lt_prefix ℓ P V W v w γ δ hVW hlt (fun x hx => hrt ▸ hall.1 x hx)
            (hrt ▸ hall.2)
        refine ⟨fun _ => ?_, fun he => absurd he hlt'.ne⟩
        rw [← hws, ← hwt]
        refine wv_lt_prefix ℓ P V W v w γ δ hVW (IHvw.1 hlt) (fun x hx => ?_) ?_
        · obtain ⟨hxn, -, hxsz⟩ := pad_facts hs (hVA x hx)
          rw [hwt]; exact (IH x _ (by omega) hxn ht).1 (hall.1 x hx)
        · have := size_last_lt ℓ A γ
          rw [hwt]; exact (IH γ _ (by omega) hγn ht).1 hall.2
      · apply cmp_of_gt
        by_cases h1 : ∀ x ∈ V, x.repr < (VT.phi ℓ B δ).repr
        · exact (not_lt.1 (fun h2 => hall ⟨h1, h2⟩)).trans_lt hγlt
        · obtain ⟨x, hx, hle⟩ : ∃ x ∈ V, (VT.phi ℓ B δ).repr ≤ x.repr := by
            by_contra hc
            exact h1 (fun x hx => not_le.1 (fun hle => hc ⟨x, hx, hle⟩))
          exact hle.trans_lt (pad_facts hs (hVA x hx)).2.1
    · by_cases hall : (∀ y ∈ W, y.repr < (VT.phi ℓ A γ).repr) ∧ δ.repr < (VT.phi ℓ A γ).repr
      · apply cmp_of_gt
        rw [← hrs, ← hrt]
        exact repr_lt_prefix ℓ P W V w v δ γ hVW.symm hgt (fun y hy => hrs ▸ hall.1 y hy)
          (hrs ▸ hall.2)
      · by_cases h1 : ∀ y ∈ W, y.repr < (VT.phi ℓ A γ).repr
        · have h2 : (VT.phi ℓ A γ).repr ≤ δ.repr := not_lt.1 (fun h2 => hall ⟨h1, h2⟩)
          exact cmp_via IH hs hδn (size_last_lt ℓ B δ) h2 hδlt I1δ
        · obtain ⟨y, hy, hle⟩ : ∃ y ∈ W, (VT.phi ℓ A γ).repr ≤ y.repr := by
            by_contra hc
            exact h1 (fun y hy => not_le.1 (fun hle => hc ⟨y, hy, hle⟩))
          rcases mem_pad (hWB y hy) with rfl | hyB
          · rw [repr_zero] at hle
            exact absurd (repr_phi_pos ℓ A γ) (not_lt.2 hle)
          · exact cmp_via IH hs (hargsB y hyB).1 (size_arg_lt hyB) hle (hargsB y hyB).2
              (I1B y hyB)

/-- **Order preservation and uniqueness on normal forms.** -/
theorem nf_main : ∀ N : ℕ, ∀ s t : VT, sizeOf s + sizeOf t < N → NF s → NF t → Cmp s t := by
  intro N
  induction N with
  | zero => intro s t h; omega
  | succ N IHN =>
    intro s t hN hs ht
    have IH : IHB (sizeOf s + sizeOf t) := fun s' t' h => IHN s' t' (by omega)
    cases s with
    | zero => exact cmp_zero_left ht
    | add q u =>
      cases t with
      | zero => exact cmp_zero_right hs
      | add p r => exact cmp_sum_sum IH hs ht
      | phi m B δ => exact cmp_sum_phi IH hs ht
    | phi ℓ A γ =>
      cases t with
      | zero => exact cmp_zero_right hs
      | add p r => exact cmp_phi_sum IH hs ht
      | phi m B δ =>
        rcases lt_trichotomy ℓ m with h | rfl | h
        · exact cmp_phi_lt h IH hs ht
        · exact cmp_phi_same IH hs ht
        · exact cmp_phi_gt h IH hs ht

/-- **The natural value is strictly monotone on normal forms.** -/
theorem wv_strictMono_NF {s t : VT} (hs : NF s) (ht : NF t) (h : s.repr < t.repr) :
    wv s < wv t :=
  (nf_main _ s t (Nat.lt_succ_self _) hs ht).1 h

/-- **Normal forms are unique.** -/
theorem NF_unique {s t : VT} (hs : NF s) (ht : NF t) (h : s.repr = t.repr) : s = t :=
  (nf_main _ s t (Nat.lt_succ_self _) hs ht).2 h

end

end TreeLean
