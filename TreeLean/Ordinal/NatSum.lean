import TreeLean.Proof.Ordinal

/-!
# Hessenberg natural sum of ordinals

Built directly from the descending `ω`-power sum `S` of `Proof/Ordinal.lean`:
* `S_perm_of_eq` — Cantor normal form uniqueness up to permutation;
* `nadd x y = S (CE x ++ CE y)` — Hessenberg natural sum, commutative, associative,
  strictly monotone in both arguments;
* `naddL` — natural sum of a list, monotone under injective domination;
* `nadd_eq_add_of_eps` — on descending lists of epsilon numbers, natural sum coincides with
  ordinary ordinal addition.
-/

open Ordinal

namespace TreeLean

noncomputable section

/-! ## Basic properties of `S` -/

theorem S_pos {X : List Ordinal.{0}} (hX : X ≠ []) : 0 < S X := by
  cases X with
  | nil => contradiction
  | cons a X => exact (opow_pos a omega0_pos).trans_le (le_S (List.mem_cons_self ..))

theorem S_append_comm (A B : List Ordinal.{0}) : S (A ++ B) = S (B ++ A) :=
  S_congr List.perm_append_comm

theorem S_eq_add_of_le_head {a : Ordinal.{0}} {X : List Ordinal.{0}} (h : ∀ x ∈ X, x ≤ a) :
    S (a :: X) = ω ^ a + S X := by
  have := S_eq_of_max (a := a) (l := a :: X) (List.mem_cons_self ..) (fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_rfl
    · exact h x hx)
  simpa using this

theorem le_head_sortDesc {a : Ordinal.{0}} {X : List Ordinal.{0}} (ha : a ∈ X) :
    ∀ x y, sortDesc X = x :: y → a ≤ x := by
  intro x y hxy
  have hm : a ∈ sortDesc X := (sortDesc_perm X).symm.subset ha
  rw [hxy, List.mem_cons] at hm
  rcases hm with rfl | hm
  · exact le_rfl
  · have hpw := sortDesc_pairwise X
    rw [hxy, List.pairwise_cons] at hpw
    exact hpw.1 a hm

theorem S_cons_lt_cons (x : Ordinal.{0}) :
    ∀ (n : ℕ) {U V : List Ordinal.{0}}, U.length + V.length ≤ n → S U < S V →
      S (x :: U) < S (x :: V)
  | 0, U, V, hn, huv => by
    have hU : U = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hV : V = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hU; subst hV; exact absurd huv (lt_irrefl _)
  | n + 1, U, V, hn, huv => by
    have hVne : V ≠ [] := by
      intro h0; subst h0; rw [S_nil] at huv; exact absurd huv (not_lt_of_ge zero_le)
    obtain ⟨mV, hmV, hmaxV⟩ := exists_max hVne
    by_cases hU : U = []
    · subst hU
      have h1 : S (x :: V) = S ([x] ++ V) := rfl
      have h2 : S [x] = S ([x] ++ []) := by simp
      rw [h1, h2]
      exact S_lt_of_dm [] V hVne (by simp) [x]
    · obtain ⟨mU, hmU, hmaxU⟩ := exists_max hU
      have hmle : mU ≤ mV := by
        by_contra! hgt
        exact huv.not_ge ((S_lt fun v hv => (hmaxV v hv).trans_lt hgt).le.trans (le_S hmU))
      rcases lt_or_ge x mV with hxmV | hmVx
      · have eV : S (x :: V) = ω ^ mV + S ((x :: V).erase mV) := by
          apply S_eq_of_max (List.mem_cons_of_mem x hmV)
          intro z hz; rcases List.mem_cons.1 hz with rfl | hz
          · exact hxmV.le
          · exact hmaxV z hz
        have herV : (x :: V).erase mV = x :: V.erase mV := by simp [hxmV.ne]
        rcases hmle.lt_or_eq with hlt | heq
        · have hlt' : S (x :: U) < ω ^ mV := S_lt fun z hz => by
            rcases List.mem_cons.1 hz with rfl | hz
            · exact hxmV
            · exact (hmaxU z hz).trans_lt hlt
          exact hlt'.trans_le (le_S (List.mem_cons_of_mem x hmV))
        · subst heq
          have eU : S (x :: U) = ω ^ mU + S ((x :: U).erase mU) := by
            apply S_eq_of_max (List.mem_cons_of_mem x hmU)
            intro z hz; rcases List.mem_cons.1 hz with rfl | hz
            · exact hxmV.le
            · exact hmaxU z hz
          have herU : (x :: U).erase mU = x :: U.erase mU := by simp [hxmV.ne]
          rw [eU, eV, herU, herV, add_lt_add_iff_left]
          have huv' : S (U.erase mU) < S (V.erase mU) := by
            rw [S_eq_of_max hmU hmaxU, S_eq_of_max hmV hmaxV, add_lt_add_iff_left] at huv
            exact huv
          have hlU : (U.erase mU).length = U.length - 1 := List.length_erase_of_mem hmU
          have hlV : (V.erase mU).length = V.length - 1 := List.length_erase_of_mem hmV
          have hposU : 0 < U.length := List.length_pos_iff.2 hU
          have hposV : 0 < V.length := List.length_pos_iff.2 hVne
          exact S_cons_lt_cons x n (by omega) huv'
      · rw [S_eq_add_of_le_head (fun z hz => (hmaxU z hz).trans (hmle.trans hmVx)),
            S_eq_add_of_le_head (fun z hz => (hmaxV z hz).trans hmVx), add_lt_add_iff_left]
        exact huv

theorem S_append_lt {X Y : List Ordinal.{0}} (h : S X < S Y) (A : List Ordinal.{0}) :
    S (A ++ X) < S (A ++ Y) := by
  induction A with
  | nil => simpa using h
  | cons a A ih => exact S_cons_lt_cons a _ le_rfl ih

theorem S_perm_of_eq : ∀ (n : ℕ) (X Y : List Ordinal.{0}), X.length + Y.length ≤ n →
    S X = S Y → X.Perm Y := by
  intro n
  induction n with
  | zero =>
    intro X Y hn _
    have hX : X = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hY : Y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hX; subst hY; exact List.Perm.refl _
  | succ n ih =>
    intro X Y hn hS
    by_cases hX : X = []
    · subst hX
      by_cases hY : Y = []
      · subst hY; exact List.Perm.refl _
      · exact absurd hS (by rw [S_nil]; exact (S_pos hY).ne)
    by_cases hY : Y = []
    · subst hY; exact absurd hS (by rw [S_nil]; exact (S_pos hX).ne')
    obtain ⟨a, A, hA⟩ : ∃ a A, sortDesc X = a :: A := by
      rcases h : sortDesc X with _ | ⟨a, A⟩
      · exact absurd ((sortDesc_perm X).symm.length_eq.trans (by rw [h]))
          (by simpa using hX)
      · exact ⟨a, A, rfl⟩
    obtain ⟨b, B, hB⟩ : ∃ b B, sortDesc Y = b :: B := by
      rcases h : sortDesc Y with _ | ⟨b, B⟩
      · exact absurd ((sortDesc_perm Y).symm.length_eq.trans (by rw [h]))
          (by simpa using hY)
      · exact ⟨b, B, rfl⟩
    have hamax : ∀ x ∈ X, x ≤ a := fun x hx => le_head_sortDesc hx a A hA
    have hbmax : ∀ y ∈ Y, y ≤ b := fun y hy => le_head_sortDesc hy b B hB
    have hamem : a ∈ X := (sortDesc_perm X).subset (by rw [hA]; exact List.mem_cons_self ..)
    have hbmem : b ∈ Y := (sortDesc_perm Y).subset (by rw [hB]; exact List.mem_cons_self ..)
    have hab : a = b := by
      rcases lt_trichotomy a b with h | h | h
      · exact absurd hS (ne_of_lt ((S_lt fun x hx => (hamax x hx).trans_lt h).trans_le
          (le_S hbmem)))
      · exact h
      · exact absurd hS (ne_of_gt ((S_lt fun y hy => (hbmax y hy).trans_lt h).trans_le
          (le_S hamem)))
    subst hab
    have hSA : S X = ω ^ a + sumW A := by rw [S, hA, sumW_cons]
    have hSB : S Y = ω ^ a + sumW B := by rw [S, hB, sumW_cons]
    have hAp : A.Pairwise (· ≥ ·) := by
      have := sortDesc_pairwise X; rw [hA] at this; exact (List.pairwise_cons.1 this).2
    have hBp : B.Pairwise (· ≥ ·) := by
      have := sortDesc_pairwise Y; rw [hB] at this; exact (List.pairwise_cons.1 this).2
    have hAB : S A = S B := by
      rw [S, S, sortDesc_eq_of_pairwise hAp, sortDesc_eq_of_pairwise hBp]
      exact add_left_cancel (hSA.symm.trans (hS.trans hSB))
    have hlA : X.length = A.length + 1 := by
      rw [← (sortDesc_perm X).length_eq, hA]; rfl
    have hlB : Y.length = B.length + 1 := by
      rw [← (sortDesc_perm Y).length_eq, hB]; rfl
    have hP := ih A B (by omega) hAB
    refine (sortDesc_perm X).symm.trans ?_
    rw [hA]
    exact (List.Perm.cons a hP).trans (by rw [← hB]; exact sortDesc_perm Y)

/-! ## Cantor exponents and Hessenberg natural sum -/

theorem exists_S_eq (x : Ordinal.{0}) : ∃ L : List Ordinal.{0}, S L = x := by
  induction x using WellFoundedLT.induction with
  | _ x IH =>
  by_cases hx : x = 0
  · exact ⟨[], by simp [hx]⟩
  set e := Ordinal.log ω x
  have h1 : ω ^ e ≤ x := opow_log_le_self ω hx
  have h2 : x < ω ^ (Order.succ e) := lt_opow_succ_log_self one_lt_omega0 x
  set r := x - ω ^ e
  have hxr : ω ^ e + r = x := Ordinal.add_sub_cancel_of_le h1
  have hr : r < x := by
    rcases (show r ≤ x from by rw [← hxr]; exact le_add_left le_rfl).lt_or_eq with h | h
    · exact h
    · exfalso
      have : ω ^ e + x = x := by rw [h] at hxr; exact hxr
      have h3 := add_eq_right_iff_mul_omega0_le.1 this
      rw [Order.succ_eq_add_one, opow_add, opow_one] at h2
      exact absurd (h3.trans_lt h2) (lt_irrefl _)
  obtain ⟨L, hL⟩ := IH r hr
  refine ⟨e :: L, ?_⟩
  have hmax : ∀ y ∈ e :: L, y ≤ e := fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact le_rfl
    · have h4 : ω ^ y < ω ^ (Order.succ e) :=
        (le_S hy).trans_lt (by rw [hL]; exact hr.trans h2)
      exact Order.lt_succ_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 h4)
  rw [S_eq_of_max (List.mem_cons_self ..) hmax, List.erase_cons_head, hL, hxr]

def CE (x : Ordinal.{0}) : List Ordinal.{0} := Classical.choose (exists_S_eq x)

theorem S_CE (x : Ordinal.{0}) : S (CE x) = x := Classical.choose_spec (exists_S_eq x)

theorem CE_S_perm (L : List Ordinal.{0}) : (CE (S L)).Perm L :=
  S_perm_of_eq _ _ _ le_rfl (S_CE _)

def nadd (x y : Ordinal.{0}) : Ordinal.{0} := S (CE x ++ CE y)

theorem nadd_S (A B : List Ordinal.{0}) : nadd (S A) (S B) = S (A ++ B) :=
  S_congr ((CE_S_perm A).append (CE_S_perm B))

theorem nadd_comm (x y : Ordinal.{0}) : nadd x y = nadd y x := S_append_comm _ _

theorem nadd_assoc (x y z : Ordinal.{0}) : nadd (nadd x y) z = nadd x (nadd y z) := by
  have h1 : nadd (S (CE x ++ CE y)) (S (CE z)) = S ((CE x ++ CE y) ++ CE z) := nadd_S _ _
  have h2 : nadd (S (CE x)) (S (CE y ++ CE z)) = S (CE x ++ (CE y ++ CE z)) := nadd_S _ _
  rw [S_CE] at h1 h2
  change nadd (S (CE x ++ CE y)) z = nadd x (S (CE y ++ CE z))
  rw [h1, h2, List.append_assoc]

theorem nadd_lt_right {x y y' : Ordinal.{0}} (h : y' < y) : nadd x y' < nadd x y := by
  unfold nadd
  exact S_append_lt (by rw [S_CE, S_CE]; exact h) _

theorem nadd_lt_left {x x' y : Ordinal.{0}} (h : x' < x) : nadd x' y < nadd x y := by
  rw [nadd_comm, nadd_comm x]; exact nadd_lt_right h

theorem nadd_le_nadd {x x' y y' : Ordinal.{0}} (hx : x ≤ x') (hy : y ≤ y') :
    nadd x y ≤ nadd x' y' := by
  have h1 : nadd x y ≤ nadd x' y := by
    rcases hx.lt_or_eq with h | rfl
    · exact (nadd_lt_left h).le
    · exact le_rfl
  have h2 : nadd x' y ≤ nadd x' y' := by
    rcases hy.lt_or_eq with h | rfl
    · exact (nadd_lt_right h).le
    · exact le_rfl
  exact h1.trans h2

@[simp] theorem nadd_zero (x : Ordinal.{0}) : nadd x 0 = x := by
  have : CE 0 = [] := by
    have h := S_CE 0
    by_contra hne
    exact absurd h (S_pos hne).ne'
  rw [nadd, this, List.append_nil, S_CE]

@[simp] theorem zero_nadd (x : Ordinal.{0}) : nadd 0 x = x := by
  rw [nadd_comm, nadd_zero]

theorem le_nadd_left (x y : Ordinal.{0}) : x ≤ nadd x y := by
  rw [nadd, ← S_CE x]; conv_rhs => rw [S_CE x]
  exact S_le_append _ _

theorem le_nadd_right (x y : Ordinal.{0}) : y ≤ nadd x y := by
  rw [nadd_comm]; exact le_nadd_left y x

theorem lt_nadd_left {x y : Ordinal.{0}} (hy : 0 < y) : x < nadd x y := by
  simpa using nadd_lt_right (x := x) hy

theorem lt_nadd_right {x y : Ordinal.{0}} (hx : 0 < x) : y < nadd x y := by
  rw [nadd_comm]; exact lt_nadd_left hx

theorem nadd_lt_opow {x y E : Ordinal.{0}} (hx : x < ω ^ E) (hy : y < ω ^ E) :
    nadd x y < ω ^ E := by
  unfold nadd
  refine S_lt fun c hc => ?_
  rcases List.mem_append.1 hc with hc | hc
  · exact (opow_lt_opow_iff_right one_lt_omega0).1 ((le_S hc).trans_lt (by rw [S_CE]; exact hx))
  · exact (opow_lt_opow_iff_right one_lt_omega0).1 ((le_S hc).trans_lt (by rw [S_CE]; exact hy))

theorem CE_opow_perm (e : Ordinal.{0}) : (CE (ω ^ e)).Perm [e] := by
  have hS : S [e] = ω ^ e := by simp [S, sortDesc, sumW]
  exact hS ▸ CE_S_perm [e]

/-- Natural sum of a list of ordinals. -/
def naddL : List Ordinal.{0} → Ordinal.{0}
  | [] => 0
  | a :: l => nadd a (naddL l)

theorem naddL_append (A B : List Ordinal.{0}) : naddL (A ++ B) = nadd (naddL A) (naddL B) := by
  induction A with
  | nil => simp [naddL]
  | cons a A ih => simp only [List.cons_append, naddL, ih, nadd_assoc]

theorem naddL_perm {A B : List Ordinal.{0}} (h : A.Perm B) : naddL A = naddL B := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [naddL, ih]
  | swap x y l => simp only [naddL, ← nadd_assoc]; rw [nadd_comm x y]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem le_naddL : ∀ {l : List Ordinal.{0}} {a : Ordinal.{0}}, a ∈ l → a ≤ naddL l
  | b :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_nadd_left _ _
    · exact (le_naddL h).trans (le_nadd_right _ _)

theorem naddL_lt_opow {E : Ordinal.{0}} : ∀ {l : List Ordinal.{0}}, (∀ a ∈ l, a < ω ^ E) →
    naddL l < ω ^ E
  | [], _ => by rw [naddL]; exact opow_pos _ omega0_pos
  | a :: l, h => nadd_lt_opow (h a (by simp)) (naddL_lt_opow fun b hb => h b (by simp [hb]))

theorem naddL_lt_fix {R : Ordinal.{0}} (hR : ω ^ R = R) {l : List Ordinal.{0}}
    (h : ∀ a ∈ l, a < R) : naddL l < R := by
  rw [← hR] at h ⊢; exact naddL_lt_opow h

theorem naddL_set_lt : ∀ (l : List Ordinal.{0}) (i : ℕ) (hi : i < l.length) {a : Ordinal.{0}},
    a < l[i] → naddL (l.set i a) < naddL l
  | b :: l, 0, _, a, h => by simp only [List.set_cons_zero, naddL]; exact nadd_lt_left h
  | b :: l, i + 1, hi, a, h => by
    simp only [List.set_cons_succ, naddL]
    exact nadd_lt_right (naddL_set_lt l i (by simpa using hi) h)

theorem naddL_le_of_forall₂ : ∀ {A B : List Ordinal.{0}}, List.Forall₂ (· ≤ ·) A B →
    naddL A ≤ naddL B
  | _, _, .nil => le_rfl
  | _, _, .cons h hr => nadd_le_nadd h (naddL_le_of_forall₂ hr)

/-- Universe-polymorphic `exists_perm_ofFn`. -/
theorem exists_perm_ofFn' {α : Type*} {m : Nat} (l : List α) (f : Fin m → Fin l.length)
    (hf : Function.Injective f) : ∃ R, List.Perm l (List.ofFn (fun i => l.get (f i)) ++ R) := by
  have hsub : List.Subperm (List.ofFn f) (List.finRange l.length) :=
    (List.nodup_ofFn.2 hf).subperm (fun x _ => List.mem_finRange x)
  obtain ⟨l1, hl1, hsl⟩ := hsub
  obtain ⟨R0, hR0⟩ := hsl.exists_perm_append
  have hR : List.Perm (List.finRange l.length) (List.ofFn f ++ R0) :=
    hR0.trans (hl1.append_right R0)
  refine ⟨R0.map l.get, ?_⟩
  have e1 : (List.finRange l.length).map l.get = l := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have := hR.map l.get
  rw [e1, List.map_append, List.map_ofFn] at this
  exact this

/-- Injective domination of lists dominates their natural sum. -/
theorem naddL_le_of_inj {A B : List Ordinal.{0}} (f : Fin A.length → Fin B.length)
    (hf : Function.Injective f) (h : ∀ i, A.get i ≤ B.get (f i)) :
    naddL A ≤ naddL B := by
  obtain ⟨R, hR⟩ := exists_perm_ofFn' B f hf
  rw [naddL_perm hR, naddL_append]
  refine le_trans ?_ (le_nadd_left _ _)
  apply naddL_le_of_forall₂
  exact List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => by simpa using h ⟨i, h1⟩⟩

/-- Natural sum of a descending list of `ω`-powers equals their ordinary sum. -/
theorem naddL_eq_sum_of_eps : ∀ {l : List Ordinal.{0}},
    (∀ x ∈ l, ω ^ x = x) → l.Pairwise (· ≥ ·) → naddL l = l.sum
  | [], _, _ => rfl
  | [a], _, _ => by simp [naddL]
  | a :: b :: l, he, hpw => by
    have hpw' := (List.pairwise_cons.1 hpw).2
    have hea : ω ^ a = a := he a (by simp)
    have hrest : ∀ x ∈ b :: l, ω ^ x = x := fun x hx => he x (List.mem_cons_of_mem _ hx)
    have hle : ∀ x ∈ b :: l, x ≤ a := (List.pairwise_cons.1 hpw).1
    have hCE_rest : ∀ L : List Ordinal.{0}, (∀ x ∈ L, ω ^ x = x) → (CE (naddL L)).Perm L := by
      intro L hL
      induction L with
      | nil =>
        have h0 : S (CE 0) = S [] := by rw [S_CE, S_nil]
        exact S_perm_of_eq _ _ _ le_rfl h0
      | cons x L ihL =>
        have hx : ω ^ x = x := hL x (by simp)
        have h1 : S (CE (nadd x (naddL L))) = S (x :: L) := by
          rw [S_CE, nadd]
          exact S_congr ((hx ▸ CE_opow_perm x).append (ihL (fun y hy => hL y (List.mem_cons_of_mem _ hy))))
        exact S_perm_of_eq _ _ _ le_rfl h1
    have ih := naddL_eq_sum_of_eps hrest hpw'
    rw [naddL, List.sum_cons, ← ih, nadd]
    have hp : (CE a ++ CE (naddL (b :: l))).Perm (a :: (b :: l)) :=
      (hea ▸ CE_opow_perm a).append (hCE_rest (b :: l) hrest)
    rw [S_congr hp, S_eq_add_of_le_head hle, hea]
    have hS : S (b :: l) = naddL (b :: l) := by
      rw [← S_CE (naddL (b :: l))]
      exact S_congr (hCE_rest (b :: l) hrest).symm
    rw [hS]

/-- Natural sum of two ordinals whose Cantor exponents of `y` are all `≤` an epsilon `x` equals `x + y`. -/
theorem nadd_eq_add_of_eps_ge {x y : Ordinal.{0}} (hx : ω ^ x = x) (hxy : ∀ e ∈ CE y, e ≤ x) :
    nadd x y = x + y := by
  rw [nadd, S_congr ((hx ▸ CE_opow_perm x).append_right (CE y)), List.singleton_append,
    S_eq_add_of_le_head hxy, hx, S_CE]

end
end TreeLean
