import TreeLean.C.NatOps

/-!
# M8-C3: the ordinal of a name

`o (sumL Bs) = ⨁ o(Bᵢ)`, `o (prodL Bs) = ω^{⨁ ω^{o(Bᵢ)}}` (Weiermann's lossy product, which makes
the residual of a product a sum of smaller products), and
`o (tree V Ys) = φ^{(|V|)}(o Y_{n-1}, …, o Y_1, (⨁ᵢ o Yᵢ) + 1)` — the level-`|V|` finitary Veblen
function of `Ordinal/FinVeblen.lean` (level `0` is `ϑ(Ω^{n-1}·o Y_{n-1} + ⋯)`, level `ℓ+1` sits at
`ϑ(Ω^ω·(ℓ+1) + ⋯)`). The last argument also collects all labels, so every label ordinal lies below
the value (`lt_oT`).
-/

open Ordinal

namespace TreeLean.C

open TreeLean

noncomputable section

/-! ## Natural sums of lists -/

def naddL : List Ordinal.{0} → Ordinal.{0}
  | [] => 0
  | a :: l => nadd a (naddL l)

theorem le_naddL : ∀ {l : List Ordinal.{0}} {a : Ordinal.{0}}, a ∈ l → a ≤ naddL l
  | b :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_nadd_left _ _
    · exact (le_naddL h).trans (by rw [naddL, nadd_comm]; exact le_nadd_left _ _)

theorem nadd_lt_opow {x y E : Ordinal.{0}} (hx : x < ω ^ E) (hy : y < ω ^ E) :
    nadd x y < ω ^ E := by
  unfold nadd
  refine S_lt fun c hc => ?_
  rcases List.mem_append.1 hc with hc | hc
  · exact (opow_lt_opow_iff_right one_lt_omega0).1 ((le_S hc).trans_lt (by rw [S_CE]; exact hx))
  · exact (opow_lt_opow_iff_right one_lt_omega0).1 ((le_S hc).trans_lt (by rw [S_CE]; exact hy))

theorem naddL_lt_opow {E : Ordinal.{0}} : ∀ {l : List Ordinal.{0}}, (∀ a ∈ l, a < ω ^ E) →
    naddL l < ω ^ E
  | [], _ => by rw [naddL]; exact opow_pos _ omega0_pos
  | a :: l, h => nadd_lt_opow (h a (by simp)) (naddL_lt_opow fun b hb => h b (by simp [hb]))

theorem naddL_set_lt : ∀ (l : List Ordinal.{0}) (i : ℕ) (hi : i < l.length) {a : Ordinal.{0}},
    a < l[i] → naddL (l.set i a) < naddL l
  | b :: l, 0, _, a, h => by simp only [List.set_cons_zero, naddL]; exact nadd_lt_left h
  | b :: l, i + 1, hi, a, h => by
    simp only [List.set_cons_succ, naddL]
    exact nadd_lt_right (naddL_set_lt l i (by simpa using hi) h)

theorem naddL_append (A B : List Ordinal.{0}) : naddL (A ++ B) = nadd (naddL A) (naddL B) := by
  induction A with
  | nil => rw [List.nil_append, naddL, nadd_comm, nadd_zero]
  | cons a A IH =>
    simp only [List.cons_append, naddL, IH]
    -- associativity of `nadd`
    obtain ⟨X, rfl⟩ := exists_S_eq a
    obtain ⟨Y, hY⟩ := exists_S_eq (naddL A)
    obtain ⟨Z, hZ⟩ := exists_S_eq (naddL B)
    rw [← hY, ← hZ, nadd_S, nadd_S, nadd_S, nadd_S, List.append_assoc]

/-! ## Principal and fixed points -/

/-- A fixed point of `ω^·` is closed under natural sums, `ω^·` and successor. -/
theorem nadd_lt_fix {R x y : Ordinal.{0}} (hR : ω ^ R = R) (hx : x < R) (hy : y < R) :
    nadd x y < R := by rw [← hR] at hx hy ⊢; exact nadd_lt_opow hx hy

theorem naddL_lt_fix {R : Ordinal.{0}} (hR : ω ^ R = R) {l : List Ordinal.{0}}
    (h : ∀ a ∈ l, a < R) : naddL l < R := by
  rw [← hR] at h ⊢; exact naddL_lt_opow h

theorem opow_lt_fix {R x : Ordinal.{0}} (hR : ω ^ R = R) (hx : x < R) : ω ^ x < R := by
  rw [← hR]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hx

theorem succ_lt_fix {R x : Ordinal.{0}} (hR : ω ^ R = R) (hx : x < R) : x + 1 < R := by
  have h1 : (1 : Ordinal.{0}) < R := by
    rcases lt_or_ge 1 R with h | h
    · exact h
    · exfalso
      rcases Order.le_one_iff.1 h with h0 | h0 <;> rw [h0] at hR <;> simp at hR
      exact absurd hR one_lt_omega0.ne'
  rw [← hR] at hx h1 ⊢
  exact isPrincipal_add_omega0_opow R hx h1

/-! ## The tree ordinal -/

/-- `oT m [a₀, a₁, …, a_{n-1}] = φ^{(m)}(a_{n-1}, …, a₁, (a₀ ♯ ⋯ ♯ a_{n-1}) + 1)`. -/
def oT (m : ℕ) (as : List Ordinal.{0}) : Ordinal.{0} :=
  Phi (levelBase m) (as.drop 1).reverse (naddL as + 1)

theorem lt_oT {m : ℕ} {as : List Ordinal.{0}} {a : Ordinal.{0}} (h : a ∈ as) : a < oT m as :=
  (le_naddL h).trans_lt ((Order.lt_add_one_iff.2 le_rfl).trans_le
    (le_Phi (nf_levelBase m) _ _))

theorem Phi_fix_of_ne {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) (x : Ordinal.{0}) :
    ∀ L : List Ordinal.{0}, (∃ a ∈ L, a ≠ 0) → g (Phi g L x) = Phi g L x
  | [], ⟨_, h, _⟩ => absurd h (by simp)
  | a :: L, ⟨b, hb, hb0⟩ => by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [Phi_zero_cons]
      rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd rfl hb0
      · exact Phi_fix_of_ne hg x L ⟨b, hb, hb0⟩
    · rw [Phi]
      obtain ⟨y, hy⟩ := Phi_mem_range L (nf_vF (goodOp_lift L.length) hg a) x
      rw [← hy]
      have := vF_fp' (goodOp_lift L.length) hg (pos_iff_ne_zero.2 ha) y
      rwa [vF_zero] at this

theorem oT_fix {m : ℕ} {as : List Ordinal.{0}} (h : 0 < m ∨ ∃ a ∈ as.drop 1, a ≠ 0) :
    ω ^ oT m as = oT m as := by
  rcases h with h | ⟨a, ha, ha0⟩
  · exact lift_fix_Phi h _ _ 0
  · obtain rfl | ⟨m, rfl⟩ : m = 0 ∨ ∃ k, m = k + 1 := by rcases m with _ | k <;> simp
    · exact Phi_fix_of_ne (nf_levelBase 0) _ _ ⟨a, List.mem_reverse.2 ha, ha0⟩
    · exact lift_fix_Phi (Nat.succ_pos _) _ _ 0

/-- **Cross-level comparison.** -/
theorem oT_lt_cross {m' m : ℕ} (hm : m' < m) {as' as : List Ordinal.{0}}
    (h : ∀ a ∈ as', a < oT m as) : oT m' as' < oT m as := by
  have hR := oT_fix (m := m) (as := as) (Or.inl (by omega))
  refine Phi_lt_of_fp _ (nf_levelBase m') (lift_fix_Phi hm _ _ _) (fun v hv => ?_) ?_
  · exact h v (List.mem_of_mem_drop (List.mem_reverse.1 hv))
  · exact succ_lt_fix hR (naddL_lt_fix hR h)

/-- **Decrease in the last argument.** -/
theorem oT_lt_head (m : ℕ) {a' a : Ordinal.{0}} (B : List Ordinal.{0}) (h : a' < a) :
    oT m (a' :: B) < oT m (a :: B) := by
  unfold oT
  refine Phi_lt_Phi_last (nf_levelBase m) _ ?_
  exact Order.lt_add_one_iff.2 (Order.add_one_le_of_lt (nadd_lt_left h))

/-- **Decrease at a middle position**, the lower positions being arbitrary below the value. -/
theorem oT_lt_mid (m : ℕ) {A A' B : List Ordinal.{0}} {a' a : Ordinal.{0}}
    (hl : A'.length = A.length) (hA : A ≠ []) (h : a' < a)
    (hb : ∀ x ∈ A' ++ a' :: B, x < oT m (A ++ a :: B)) :
    oT m (A' ++ a' :: B) < oT m (A ++ a :: B) := by
  have hA' : A' ≠ [] := fun h0 => hA (List.eq_nil_of_length_eq_zero (by rw [← hl, h0]; rfl))
  have hR : ω ^ oT m (A ++ a :: B) = oT m (A ++ a :: B) := by
    refine oT_fix (Or.inr ⟨a, ?_, (zero_le.trans_lt h).ne'⟩)
    obtain ⟨c, C, rfl⟩ := List.exists_cons_of_ne_nil hA
    simp
  have e : ∀ (X : List Ordinal.{0}) (x : Ordinal.{0}), X ≠ [] →
      ((X ++ x :: B).drop 1).reverse = B.reverse ++ x :: (X.drop 1).reverse := by
    intro X x hX
    obtain ⟨c, C, rfl⟩ := List.exists_cons_of_ne_nil hX
    simp
  have hγ := succ_lt_fix hR (naddL_lt_fix hR hb)
  unfold oT at hb hγ ⊢
  rw [e A a hA] at hb hγ ⊢
  rw [e A' a' hA']
  refine Phi_lt_Phi_of_lt_prefix _ (nf_levelBase m) h (by simp [hl]) (fun v hv => ?_) hγ
  exact hb v (by
    have := List.mem_of_mem_drop (List.mem_reverse.1 hv)
    simp [this])

/-! ## The assignment -/

mutual
  /-- **The ordinal of a name.** -/
  def o : Nm → Ordinal.{0}
    | .sumL Bs => naddL (oL Bs)
    | .prodL Bs => ω ^ naddL ((oL Bs).map fun a => ω ^ a)
    | .tree V Ys => oT V.card (oL Ys)
  def oL : List Nm → List Ordinal.{0}
    | [] => []
    | Y :: Ys => o Y :: oL Ys
end

theorem oL_eq : ∀ Ys : List Nm, oL Ys = Ys.map o
  | [] => by rw [oL]; rfl
  | Y :: Ys => by rw [oL, oL_eq Ys]; rfl

end

end TreeLean.C
