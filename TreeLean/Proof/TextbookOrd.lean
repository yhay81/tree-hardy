import TreeLean.Proof.VTNF

/-!
# Ordinal facts for the Bachmann property of the textbook sequences

Prefixes of argument lists, closure of fixed points in the last and in a middle position, and the
case split comparing a principal value with `φ_g(L, γ)`: lower level, equal arguments, first
difference in favour of `L`, or a *dominant* value, which is a fixed point of
`ξ ↦ φ_h(ξ, 0^{|W|})` for a tail `W` of `L`.
-/

open Ordinal

namespace TreeLean

noncomputable section

/-- The base function after a prefix `V`, followed by `k` more arguments. -/
def pfx (g : Ordinal.{0} → Ordinal.{0}) : List Ordinal.{0} → ℕ → Ordinal.{0} → Ordinal.{0}
  | [], _ => g
  | a :: V, k => pfx (vF (lift (V.length + k)) g a) V k

theorem Phi_append : ∀ (g : Ordinal.{0} → Ordinal.{0}) (V L : List Ordinal.{0}),
    Phi g (V ++ L) = Phi (pfx g V L.length) L
  | _, [], _ => rfl
  | g, a :: V, L => by
    rw [List.cons_append, Phi, pfx, List.length_append, Phi_append]

theorem nf_pfx : ∀ {g : Ordinal.{0} → Ordinal.{0}} (V : List Ordinal.{0}) (k : ℕ), Nf g →
    Nf (pfx g V k)
  | _, [], _, hg => hg
  | g, a :: V, k, hg => nf_pfx (g := vF (lift (V.length + k)) g a) V k (nf_vF (goodOp_lift _) hg a)

theorem Phi_rep_zero (g : Ordinal.{0} → Ordinal.{0}) (m : ℕ) :
    Phi g (List.replicate m 0) = g := by
  have := Phi_replicate_zero g [] m
  rw [List.append_nil] at this
  exact this

/-- Every argument is at most the value. -/
theorem le_Phi_of_mem : ∀ (L : List Ordinal.{0}) {g : Ordinal.{0} → Ordinal.{0}}, Nf g →
    ∀ {c : Ordinal.{0}}, c ∈ L → ∀ x, c ≤ Phi g L x
  | [], _, _, _, h, _ => absurd h List.not_mem_nil
  | a :: L, g, hg, c, h, x => by
    rw [Phi]
    rcases List.mem_cons.1 h with rfl | h
    · obtain ⟨y, hy⟩ := Phi_mem_range L (nf_vF (goodOp_lift L.length) hg c) x
      rw [← hy]
      calc c ≤ vF (lift L.length) g c 0 :=
            (isNormal_vF_zero (goodOp_lift _) hg).strictMono.le_apply
        _ ≤ vF (lift L.length) g c y := (nf_vF (goodOp_lift _) hg c).1.monotone zero_le
    · exact le_Phi_of_mem L (nf_vF (goodOp_lift _) hg a) h x

theorem base_le_Phi {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) (L : List Ordinal.{0})
    (x : Ordinal.{0}) : g 0 ≤ Phi g L x := by
  obtain ⟨y, hy⟩ := Phi_mem_range L hg x
  rw [← hy]; exact hg.1.monotone zero_le

theorem lift_fix_down {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) {R : Ordinal.{0}} (k : ℕ)
    (h : lift (k + 1) g R = R) : lift k g R = R := by
  have hR : vF (lift k) g R 0 = R := h
  have hR0 : R ≠ 0 := by
    rintro rfl
    have h0 : vF (lift k) g 0 0 = 0 := hR
    rw [vF_zero (lift k) g] at h0
    exact hg.2.ne' h0
  have := vF_fp (goodOp_lift k) hg (pos_iff_ne_zero.2 hR0) 0
  rw [vF_zero (lift k) g, hR] at this
  exact this

theorem lift_fix_le {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) {R : Ordinal.{0}} {k j : ℕ}
    (hkj : k ≤ j) (h : lift j g R = R) : lift k g R = R := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  induction d with
  | zero => exact h
  | succ d IH => exact IH (Nat.le_add_right _ _) (lift_fix_down hg _ h)

/-- **Closure in the last position.** -/
theorem Phi_le_of_fp (V : List Ordinal.{0}) {h : Ordinal.{0} → Ordinal.{0}} (hh : Nf h)
    {R : Ordinal.{0}} (hR : lift V.length h R = R) (hlim : Order.IsSuccLimit R)
    (hV : ∀ v ∈ V, v < R) : Phi h V R ≤ R :=
  ((nf_Phi V hh).1.le_iff_forall_le hlim).2 fun _ hx => (Phi_lt_of_fp V hh hR hV hx).le

theorem Phi_mid (g : Ordinal.{0} → Ordinal.{0}) (V : List Ordinal.{0}) (m : ℕ)
    (ξ : Ordinal.{0}) :
    Phi g (V ++ ξ :: List.replicate m 0) 0 = vF (lift m) (pfx g V (m + 1)) ξ 0 := by
  rw [Phi_append, List.length_cons, List.length_replicate, Phi, List.length_replicate,
    Phi_rep_zero]

theorem Phi_mid_strictMono {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) (V : List Ordinal.{0})
    (m : ℕ) : StrictMono fun ξ => Phi g (V ++ ξ :: List.replicate m 0) 0 := by
  intro x y hxy
  simp only [Phi_mid]
  exact vF_zero_strictMono (goodOp_lift m) (nf_pfx V _ hg) hxy

/-- **Closure in a middle position** (followed by zeros and a last argument `0`). -/
theorem Phi_mid_le_of_fp {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) (V : List Ordinal.{0})
    (m : ℕ) {R : Ordinal.{0}} (hR : lift (V.length + 1 + m) g R = R)
    (hlim : Order.IsSuccLimit R) (hV : ∀ v ∈ V, v < R) :
    Phi g (V ++ R :: List.replicate m 0) 0 ≤ R := by
  rw [Phi_mid]
  refine ((isNormal_vF_zero (goodOp_lift m) (nf_pfx V (m + 1) hg)).le_iff_forall_le hlim).2
    fun x hx => ?_
  show vF (lift m) (pfx g V (m + 1)) x 0 ≤ R
  rw [← Phi_mid]
  have hl : (V ++ x :: List.replicate m 0).length = V.length + 1 + m := by simp; omega
  refine (Phi_lt_of_fp _ hg (by rw [hl]; exact hR) (fun v hv => ?_)
    (pos_iff_ne_zero.2 hlim.ne_bot)).le
  rcases List.mem_append.1 hv with hv | hv
  · exact hV v hv
  · rcases List.mem_cons.1 hv with rfl | hv
    · exact hx
    · rw [List.eq_of_mem_replicate hv]; exact pos_iff_ne_zero.2 hlim.ne_bot

theorem exists_first {α : Type*} (p : α → Prop) : ∀ (W : List α), (∃ w ∈ W, p w) →
    ∃ V c U, W = V ++ c :: U ∧ (∀ v ∈ V, ¬ p v) ∧ p c
  | [], ⟨_, hw, _⟩ => absurd hw List.not_mem_nil
  | a :: W, h => by
    by_cases ha : p a
    · exact ⟨[], a, W, rfl, by simp, ha⟩
    · obtain ⟨w, hw, hpw⟩ := h
      have hw' : w ∈ W := by
        rcases List.mem_cons.1 hw with rfl | hw
        · exact absurd hpw ha
        · exact hw
      obtain ⟨V, c, U, rfl, hV, hc⟩ := exists_first p W ⟨w, hw', hpw⟩
      refine ⟨a :: V, c, U, rfl, fun v hv => ?_, hc⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ha
      · exact hV v hv

theorem first_diff' {α : Type*} : ∀ (L₁ L₂ : List α), L₁.length = L₂.length → L₁ = L₂ ∨
    ∃ P v w V W, L₁ = P ++ v :: V ∧ L₂ = P ++ w :: W ∧ v ≠ w ∧ V.length = W.length
  | [], [], _ => Or.inl rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: L₁, b :: L₂, h => by
    rcases Classical.em (a = b) with hab | hab
    · subst hab
      rcases first_diff' L₁ L₂ (by simpa using h) with h' | ⟨P, v, w, V, W, h1, h2, h3, h4⟩
      · exact Or.inl (by rw [h'])
      · exact Or.inr ⟨a :: P, v, w, V, W, by rw [h1]; rfl, by rw [h2]; rfl, h3, h4⟩
    · exact Or.inr ⟨[], a, b, L₁, L₂, rfl, rfl, hab, by simpa using h⟩

/-- **Dominant values.** A fixed point `R` of `ξ ↦ φ_h(ξ, 0^{|W|})` below `φ_h(W, γ)` is below
`γ`, or at most some entry of `W` (all earlier entries being below `R`). -/
theorem dom_cases {h : Ordinal.{0} → Ordinal.{0}} (hh : Nf h) (W : List Ordinal.{0})
    {R γ : Ordinal.{0}} (hR : lift W.length h R = R) (hlim : Order.IsSuccLimit R)
    (hlt : R < Phi h W γ) :
    R < γ ∨ ∃ V c U, W = V ++ c :: U ∧ (∀ v ∈ V, v < R) ∧ R ≤ c := by
  by_cases hall : ∃ w ∈ W, R ≤ w
  · obtain ⟨V, c, U, hW, hV, hc⟩ := exists_first (fun w => R ≤ w) W hall
    exact Or.inr ⟨V, c, U, hW, fun v hv => not_le.1 (hV v hv), hc⟩
  · push Not at hall
    left
    by_contra hγ
    push Not at hγ
    exact absurd (hlt.trans_le (((nf_Phi W hh).1.monotone hγ).trans
      (Phi_le_of_fp W hh hR hlim hall))) (lt_irrefl R)

/-- **The case split** for a principal value below `φ^{(ℓ)}(L, γ)`, with argument lists padded
to the same length (`L` starting with a zero). -/
theorem classify {ℓ ℓ' : ℕ} {A L : List Ordinal.{0}} (hlen : A.length = L.length)
    (hL0 : ∃ L', L = 0 :: L') {δ γ : Ordinal.{0}}
    (hlt : Phi (levelBase ℓ') A δ < Phi (levelBase ℓ) L γ) :
    ℓ' < ℓ ∨
    (ℓ' = ℓ ∧ A = L ∧ δ < γ) ∨
    (ℓ' = ℓ ∧ ∃ P v w V W, A = P ++ v :: V ∧ L = P ++ w :: W ∧ v < w ∧
      V.length = W.length) ∨
    ((ℓ < ℓ' ∨ ∃ v ∈ A, v ≠ 0) ∧ ∃ P w W h, L = P ++ w :: W ∧ Nf h ∧
      (∀ x, Phi (levelBase ℓ) L x = Phi h W x) ∧
      lift W.length h (Phi (levelBase ℓ') A δ) = Phi (levelBase ℓ') A δ) := by
  rcases lt_trichotomy ℓ' ℓ with hl | rfl | hl
  · exact Or.inl hl
  · rcases first_diff' A L hlen with rfl | ⟨P, v, w, V, W, hA, hL, hvw, hVW⟩
    · refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
      by_contra hγ
      push Not at hγ
      exact absurd (hlt.trans_le ((nf_Phi A (nf_levelBase ℓ')).1.monotone hγ)) (lt_irrefl _)
    · rcases lt_or_gt_of_ne hvw with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, P, v, w, V, W, hA, hL, h, hVW⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨v, by rw [hA]; simp, (pos_of_gt h).ne'⟩,
          P, w, W, vF (lift W.length) (pfx (levelBase ℓ') P (W.length + 1)) w, hL,
          nf_vF (goodOp_lift _) (nf_pfx P _ (nf_levelBase ℓ')) w, fun x => ?_, ?_⟩))
        · rw [hL, Phi_append, List.length_cons, Phi]
        · have hg' := nf_pfx P (W.length + 1) (nf_levelBase ℓ')
          rw [hA, Phi_append, List.length_cons, Phi, hVW]
          obtain ⟨y, hy⟩ := Phi_mem_range V (nf_vF (goodOp_lift W.length) hg' v) δ
          rw [← hy]
          exact vF_fp (goodOp_lift W.length) hg' h y
  · obtain ⟨L', rfl⟩ := hL0
    refine Or.inr (Or.inr (Or.inr ⟨Or.inl hl, [], 0, L', levelBase ℓ, rfl, nf_levelBase ℓ,
      fun x => by rw [Phi_zero_cons], lift_fix_Phi hl A δ _⟩))

theorem split3 {α : Type*} {P W X Z : List α} {w y : α} (h : P ++ w :: W = X ++ y :: Z) :
    (∃ Q, X = P ++ w :: Q ∧ W = Q ++ y :: Z) ∨ (P = X ∧ w = y ∧ W = Z) ∨
    (∃ Q, Z = Q ++ w :: W ∧ P = X ++ y :: Q) := by
  rcases List.append_eq_append_iff.1 h with ⟨a', hX, hw⟩ | ⟨c', hP, hy⟩
  · rcases a' with _ | ⟨a0, Q⟩
    · simp only [List.nil_append, List.cons.injEq] at hw
      exact Or.inr (Or.inl ⟨by simpa using hX.symm, hw.1, hw.2⟩)
    · simp only [List.cons_append, List.cons.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact Or.inl ⟨Q, hX, rfl⟩
  · rcases c' with _ | ⟨c0, Q⟩
    · simp only [List.nil_append, List.cons.injEq] at hy
      exact Or.inr (Or.inl ⟨by simpa using hP, hy.1.symm, hy.2.symm⟩)
    · simp only [List.cons_append, List.cons.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      exact Or.inr (Or.inr ⟨Q, rfl, hP⟩)

end

end TreeLean
