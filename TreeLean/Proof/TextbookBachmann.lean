import TreeLean.Proof.TextbookAccessSize
import TreeLean.Proof.TextbookOrd

/-!
# The Bachmann property of the textbook sequences

For every term `t` (normal form or not) with `vfs t = inr f` and every `n ≥ 1`, each normal form
`a < t` with `tn a ≤ n` lies below `t[n] = f n`. The norm `tn` ignores levels.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-- The Bachmann property of a sequence `f` for a limit value `T`. -/
def Bach (T : Ordinal.{0}) (f : ℕ → VT) : Prop :=
  ∀ n, 1 ≤ n → ∀ a, NF a → tn a ≤ n → a.repr < T → a.repr < (f n).repr

/-- The stronger bound also reaches the first positive-level cap at input two. -/
def AccessBach (T : Ordinal.{0}) (f : ℕ → VT) : Prop :=
  ∀ n, 1 ≤ n → ∀ a, NF a → accessSize a ≤ n → a.repr < T → a.repr < (f n).repr

theorem Bach.pos {T : Ordinal.{0}} {f : ℕ → VT} (h : Bach T f) (hT : 0 < T) {n : ℕ}
    (hn : 1 ≤ n) : 0 < (f n).repr := by
  have := h n hn VT.zero NF_zero (by rw [tn_zero]; omega) (by rwa [repr_zero])
  rwa [repr_zero] at this

theorem AccessBach.pos {T : Ordinal.{0}} {f : ℕ → VT} (h : AccessBach T f) (hT : 0 < T)
    {n : ℕ} (hn : 1 ≤ n) : 0 < (f n).repr := by
  simpa only [repr_zero] using h n hn VT.zero NF_zero (by rw [accessSize_zero]; omega)
    (by rwa [repr_zero])

/-! ## Padded argument lists -/

/-- The arguments of `a`, padded to length `|A| + |args| + 1`. -/
def padA (A args : List VT) : List Ordinal.{0} := List.replicate (args.length + 1) 0 ++ A.map VT.repr

/-- The arguments of `t`, padded to the same length. -/
def padL (A args : List VT) : List Ordinal.{0} := List.replicate (A.length + 1) 0 ++ args.map VT.repr

theorem padA_length (A args : List VT) : (padA A args).length = (padL A args).length := by
  simp [padA, padL]; omega

theorem padL_head (A args : List VT) : ∃ L', padL A args = 0 :: L' :=
  ⟨List.replicate A.length 0 ++ args.map VT.repr, by simp [padL, List.replicate_succ]⟩

theorem repr_phi_pad (ℓ k : ℕ) (B : List VT) (x : VT) :
    (VT.phi ℓ B x).repr = Phi (levelBase ℓ) (List.replicate k 0 ++ B.map VT.repr) x.repr := by
  rw [repr_phi, Phi_replicate_zero]

theorem mem_padA {A args : List VT} {u : Ordinal.{0}} (h : u ∈ padA A args) :
    u = 0 ∨ ∃ x ∈ A, u = x.repr := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl (List.eq_of_mem_replicate h)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact Or.inr ⟨x, hx, rfl⟩

theorem padA_lt {A args : List VT} {b : Ordinal.{0}} (hb : 0 < b) (hA : ∀ x ∈ A, x.repr < b) :
    ∀ u ∈ padA A args, u < b := by
  intro u hu
  rcases mem_padA hu with rfl | ⟨x, hx, rfl⟩
  · exact hb
  · exact hA x hx

/-- Padded arguments of `t = φ(s, β, z, γ)`. -/
theorem padL_split (A s : List VT) (β : VT) {z : List VT} (hz : ∀ x ∈ z, x.isZ = true) :
    padL A (s ++ β :: z) =
      (List.replicate (A.length + 1) 0 ++ s.map VT.repr) ++ β.repr :: List.replicate z.length 0 := by
  simp [padL, map_repr_of_isZ hz]

/-! ## Comparisons with principal values -/

theorem lt_cross_sem {ℓ' ℓ : ℕ} (h : ℓ' < ℓ) (A : List VT) (δ : VT) {b : Ordinal.{0}}
    (hb : ∃ B x, b = Phi (levelBase ℓ) B x) (hA : ∀ x ∈ A, x.repr < b) (hδ : δ.repr < b) :
    (VT.phi ℓ' A δ).repr < b := by
  obtain ⟨B, x, rfl⟩ := hb
  rw [repr_phi]
  refine Phi_lt_of_fp _ (nf_levelBase ℓ') (lift_fix_Phi h _ _ _) (fun v hv => ?_) hδ
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
  exact hA y hy

/-- Below a principal value it suffices to treat principal terms whose components lie below. -/
theorem principal_wrap {T b : Ordinal.{0}} {n : ℕ} (hb : ∃ z : Ordinal.{0}, b = ω ^ z) (hb0 : 0 < b)
    (hprin : ∀ ℓ' A δ, NF (VT.phi ℓ' A δ) → accessSize (VT.phi ℓ' A δ) ≤ n →
      (VT.phi ℓ' A δ).repr < T → (∀ x ∈ A, x.repr < b) → δ.repr < b →
      (VT.phi ℓ' A δ).repr < b) :
    ∀ a, NF a → accessSize a ≤ n → a.repr < T → a.repr < b := by
  intro a
  induction a using VT.ind with
  | hz => intro _ _ _; rwa [repr_zero]
  | ha q u ihq ihu =>
    intro ha htn hlt
    obtain ⟨-, hq, hu, -, -⟩ := (NF_add_iff q u).1 ha
    rw [accessSize_add] at htn
    rw [repr_add] at hlt ⊢
    obtain ⟨z, rfl⟩ := hb
    have hqT : q.repr < T := (le_add_right le_rfl).trans_lt hlt
    have huT : u.repr < T := (le_add_left le_rfl).trans_lt hlt
    have hP : IsPrincipal (· + ·) (ω ^ z : Ordinal.{0}) := isPrincipal_add_omega0_opow z
    exact hP (ihq hq (by omega) hqT) (ihu hu (by omega) huT)
  | hp ℓ' A δ ihA ihδ =>
    intro ha htn hlt
    obtain ⟨hAx, hδn, hδlt, -⟩ := (NF_phi_iff ℓ' A δ).1 ha
    refine hprin ℓ' A δ ha htn hlt (fun x hx => ?_) ?_
    · exact ihA x hx (hAx x hx).1 ((accessSize_arg_le hx).trans htn) ((hAx x hx).2.trans hlt)
    · exact ihδ hδn ((accessSize_last_lt ℓ' A δ).le.trans htn) (hδlt.trans hlt)

/-- The VT-level case split for a principal normal form below a principal term. -/
theorem classifyVT {ℓ ℓ' : ℕ} {A args : List VT} {δ γ : VT}
    (hlt : (VT.phi ℓ' A δ).repr < (VT.phi ℓ args γ).repr) :
    ℓ' < ℓ ∨
    (ℓ' = ℓ ∧ padA A args = padL A args ∧ δ.repr < γ.repr) ∨
    (ℓ' = ℓ ∧ ∃ P v w V W, padA A args = P ++ v :: V ∧ padL A args = P ++ w :: W ∧ v < w ∧
      V.length = W.length) ∨
    (Order.IsSuccLimit (VT.phi ℓ' A δ).repr ∧ ∃ P w W h, padL A args = P ++ w :: W ∧ Nf h ∧
      (∀ x, Phi (levelBase ℓ) (padL A args) x = Phi h W x) ∧
      lift W.length h (VT.phi ℓ' A δ).repr = (VT.phi ℓ' A δ).repr) := by
  rw [repr_phi_pad ℓ' (args.length + 1), repr_phi_pad ℓ (A.length + 1)] at hlt
  have hr : (VT.phi ℓ' A δ).repr = Phi (levelBase ℓ') (padA A args) δ.repr :=
    repr_phi_pad ℓ' (args.length + 1) A δ
  rcases classify (padA_length A args) (padL_head A args) hlt with h | h | h | ⟨hd, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ⟨?_, by rw [hr]; exact h⟩))
    refine isSuccLimit_of_omega_le rfl (omega_le_phi ℓ' A δ ?_)
    rcases hd with hd | ⟨v, hv, hv0⟩
    · exact Or.inl (by omega)
    · rcases mem_padA hv with rfl | ⟨x, hx, rfl⟩
      · exact absurd rfl hv0
      · exact Or.inr (Or.inl ⟨x, hx, hv0⟩)

/-! ## The step `φ(s, β', X, z)` -/

/-- The tail after `β'` in `stepT`: `X :: 0^{m-1}` with last argument `0`, or (for `m = 0`)
nothing, with last argument `X`. -/
def Etl : ℕ → Ordinal.{0} → List Ordinal.{0}
  | 0, _ => []
  | m + 1, y => y :: List.replicate m 0

def etl : ℕ → Ordinal.{0} → Ordinal.{0}
  | 0, y => y
  | _ + 1, _ => 0

theorem Etl_length (m : ℕ) (y : Ordinal.{0}) : (Etl m y).length = m := by
  cases m <;> simp [Etl]

theorem stepT_repr (ℓ k : ℕ) (s : List VT) (β' : VT) (m : ℕ) (Y : VT) :
    (stepT ℓ s β' m Y).repr = Phi (levelBase ℓ)
      ((List.replicate k 0 ++ s.map VT.repr) ++ β'.repr :: Etl m Y.repr) (etl m Y.repr) := by
  cases m with
  | zero => simp [stepT, Etl, etl, repr_phi_pad ℓ k]
  | succ m => simp [stepT, Etl, etl, repr_phi_pad ℓ k, repr_zero]

theorem step_strictMono {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) (X : List Ordinal.{0})
    (b' : Ordinal.{0}) (m : ℕ) : StrictMono fun y => Phi g (X ++ b' :: Etl m y) (etl m y) := by
  cases m with
  | zero => exact fun x y h => Phi_lt_Phi_last hg _ h
  | succ m =>
    intro x y h
    have := Phi_mid_strictMono hg (X ++ [b']) m h
    simpa [Etl, etl] using this

theorem step_infl {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) (X : List Ordinal.{0})
    (b' : Ordinal.{0}) (m : ℕ) (y : Ordinal.{0}) : y ≤ Phi g (X ++ b' :: Etl m y) (etl m y) := by
  cases m with
  | zero => exact le_Phi hg _ _
  | succ m => exact le_Phi_of_mem _ hg (by simp [Etl]) _

theorem step_lt {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) (X : List Ordinal.{0})
    (b' : Ordinal.{0}) {m : ℕ} {V : List Ordinal.{0}} (hV : V.length = m) {y δ : Ordinal.{0}}
    (hVy : ∀ u ∈ V, u < y) (hδ : δ < y) :
    Phi g (X ++ b' :: V) δ < Phi g (X ++ b' :: Etl m y) (etl m y) := by
  subst hV
  rcases V with _ | ⟨u, V⟩
  · exact Phi_lt_Phi_last hg _ hδ
  · have hy := step_infl hg X b' (u :: V).length y
    simp only [List.length_cons, Etl, etl] at hy ⊢
    have := Phi_lt_Phi_of_lt_prefix (X ++ [b']) hg (hVy u (by simp)) (V := V)
      (W := List.replicate V.length 0) (by simp) (γ := δ) (γ' := 0)
      (fun v hv => ?_) ?_
    · simpa using this
    · have : (X ++ [b']) ++ y :: List.replicate V.length 0 = X ++ b' :: y :: List.replicate V.length 0 := by simp
      rw [this]; exact (hVy v (by simp [hv])).trans_le hy
    · have : (X ++ [b']) ++ y :: List.replicate V.length 0 = X ++ b' :: y :: List.replicate V.length 0 := by simp
      rw [this]; exact hδ.trans_le hy

theorem ne_succ_of_limit {a : Ordinal.{0}} (h : Order.IsSuccLimit a) (b : Ordinal.{0}) :
    a ≠ b + 1 := by
  rintro rfl
  exact Order.not_isSuccLimit_succ b (by rwa [Order.succ_eq_add_one])

theorem levelBase_mono_level {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') (x : Ordinal.{0}) :
    levelBase ℓ x ≤ levelBase ℓ' x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d IH => exact (IH (Nat.le_add_right _ _)).trans (levelBase_le_succ _ x)

theorem repr_one' : VT.one.repr = 1 := by
  simp [VT.one, repr_phi, Phi, levelBase, repr_zero]

theorem repr_phi_nil (ℓ : ℕ) (γ : VT) : (VT.phi ℓ [] γ).repr = levelBase ℓ γ.repr := by
  rw [repr_phi]; rfl

/-! ## Subtraction, counting, repetition -/

/-- **Subtraction**: removing an initial part of a normal form does not raise the norm. -/
theorem sub_NF : ∀ (a : VT), NF a → ∀ {π : Ordinal.{0}}, π ≤ a.repr →
    ∃ a', NF a' ∧ accessSize a' ≤ accessSize a ∧ π + a'.repr = a.repr := by
  intro a
  induction a using VT.ind with
  | hz =>
    intro _ π hπ
    rw [repr_zero] at hπ
    obtain rfl := nonpos_iff_eq_zero.1 hπ
    exact ⟨VT.zero, NF_zero, le_rfl, by simp [repr_zero]⟩
  | ha q u _ ihu =>
    intro ha π hπ
    obtain ⟨hqφ, -, hu, -, -⟩ := (NF_add_iff q u).1 ha
    obtain ⟨⟨z, hz⟩, -⟩ := principal_opow hqφ
    rw [repr_add] at hπ ⊢
    by_cases hlt : π < q.repr
    · refine ⟨VT.add q u, ha, le_rfl, ?_⟩
      rw [repr_add, ← add_assoc, hz, add_omega0_opow (by rwa [hz] at hlt)]
    · push Not at hlt
      have hπ' : q.repr + (π - q.repr) = π := Ordinal.add_sub_cancel_of_le hlt
      have hle : π - q.repr ≤ u.repr := by
        rw [← hπ'] at hπ; exact (add_le_add_iff_left _).1 hπ
      obtain ⟨u', hu', htu, he⟩ := ihu hu hle
      refine ⟨u', hu', by rw [accessSize_add]; omega, ?_⟩
      rw [← hπ', add_assoc, he]
  | hp ℓ A δ _ _ =>
    intro ha π hπ
    obtain ⟨z, hz⟩ := (principal_opow (t := VT.phi ℓ A δ) rfl).1
    rcases hπ.lt_or_eq with h | h
    · exact ⟨VT.phi ℓ A δ, ha, le_rfl, by rw [hz] at h ⊢; exact add_omega0_opow h⟩
    · exact ⟨VT.zero, NF_zero, by rw [accessSize_zero]; omega, by rw [repr_zero, add_zero, h]⟩

theorem principal_le_of_lt {t : VT} (ht : t.isPhi = true) {e : Ordinal.{0}}
    (h : t.repr < ω ^ (e + 1)) : t.repr ≤ ω ^ e := by
  obtain ⟨⟨z, hz⟩, -⟩ := principal_opow ht
  rw [hz] at h ⊢
  exact opow_le_opow_right omega0_pos
    (Order.le_of_lt_succ (by rwa [Order.succ_eq_add_one, ← opow_lt_opow_iff_right one_lt_omega0]))

/-- **Counting summands**: below `ω^(e+1)` a normal form is at most `ω^e · k` with `2k ≤ accessSize`. -/
theorem NF_count : ∀ (a : VT), NF a → ∀ {e : Ordinal.{0}}, a.repr < ω ^ (e + 1) →
    ∃ k : ℕ, 2 * k ≤ accessSize a ∧ a.repr ≤ ω ^ e * k := by
  intro a
  induction a using VT.ind with
  | hz => intro _ e _; exact ⟨0, by simp [accessSize_zero], by simp [repr_zero]⟩
  | ha q u _ ihu =>
    intro ha e hlt
    obtain ⟨hqφ, hq, hu, -, -⟩ := (NF_add_iff q u).1 ha
    rw [repr_add] at hlt
    have hqle : q.repr ≤ ω ^ e := principal_le_of_lt hqφ ((le_add_right le_rfl).trans_lt hlt)
    obtain ⟨k, hk, hle⟩ := ihu hu ((le_add_left le_rfl).trans_lt hlt)
    refine ⟨k + 1, ?_, ?_⟩
    · rw [accessSize_add]
      have : 2 ≤ accessSize q := by
        cases q with
        | phi k A g => exact accessSize_phi_ge ..
        | _ => simp [isPhi] at hqφ
      omega
    · rw [repr_add]
      calc q.repr + u.repr ≤ ω ^ e + ω ^ e * k := add_le_add hqle hle
        _ = ω ^ e * ((k + 1 : ℕ) : Ordinal.{0}) := by
          rw [show ((k + 1 : ℕ) : Ordinal.{0}) = 1 + k by norm_cast; omega, mul_add, mul_one]
  | hp ℓ A δ _ _ =>
    intro _ e hlt
    exact ⟨1, accessSize_phi_ge ℓ A δ, by simpa using principal_le_of_lt rfl hlt⟩

theorem repr_rep (p : VT) : ∀ k : ℕ, (VT.rep p k).repr = p.repr * k
  | 0 => by simp [VT.rep, repr_zero]
  | k + 1 => by
    rw [VT.rep, repr_add, repr_rep p k,
      show ((k + 1 : ℕ) : Ordinal.{0}) = 1 + k by norm_cast; omega, mul_add, mul_one]

/-! ## Sums and the cases without nonzero arguments -/

theorem bach_add (p r : VT) {g : ℕ → VT} (ih : AccessBach r.repr g) :
    AccessBach (p.repr + r.repr) (fun n => VT.add p (g n)) := by
  intro n hn a ha htn hlt
  dsimp only
  rw [repr_add]
  by_cases hp : a.repr < p.repr
  · exact hp.trans_le (le_add_right le_rfl)
  · push Not at hp
    obtain ⟨a', ha', htn', he⟩ := sub_NF a ha hp
    rw [← he] at hlt ⊢
    exact (add_lt_add_iff_left _).2 (ih n hn a' ha' (htn'.trans htn) ((add_lt_add_iff_left _).1 hlt))

theorem bach_lvl0_succ (γ' : VT) :
    AccessBach (ω ^ (γ'.repr + 1)) (fun n => VT.rep (VT.phi 0 [] γ') (n + 1)) := by
  intro n hn a ha htn hlt
  dsimp only
  obtain ⟨k, hk, hle⟩ := NF_count a ha hlt
  rw [repr_rep, repr_phi_nil]
  refine hle.trans_lt ((mul_lt_mul_iff_of_pos_left (opow_pos _ omega0_pos)).2 ?_)
  exact_mod_cast (by omega : k < n + 1)

theorem bach_lvl0_lim (γ : VT) {g : ℕ → VT} (ih : AccessBach γ.repr g) :
    AccessBach (ω ^ γ.repr) (fun n => VT.phi 0 [] (g n)) := by
  intro n hn
  dsimp only
  have hb : (VT.phi 0 [] (g n)).repr = ω ^ (g n).repr := repr_phi_nil 0 (g n)
  refine principal_wrap ⟨_, hb⟩ (repr_phi_pos _ _ _) ?_
  intro ℓ' A δ ha htn hlt _ _
  rw [hb]
  by_cases hfix : FixP 0 (VT.phi ℓ' A δ)
  · have he : ω ^ (VT.phi ℓ' A δ).repr = (VT.phi ℓ' A δ).repr := repr_fix_of_FixP ha hfix
    rw [← he] at hlt
    have := ih n hn _ ha htn ((opow_lt_opow_iff_right one_lt_omega0).1 hlt)
    exact this.trans_le (right_le_opow _ one_lt_omega0)
  · simp only [FixP, not_or, not_and, not_not] at hfix
    obtain ⟨h0, hA⟩ := hfix
    obtain rfl : ℓ' = 0 := by omega
    obtain rfl := hA rfl
    rw [repr_phi_nil] at hlt ⊢
    have hδ := (opow_lt_opow_iff_right one_lt_omega0).1 hlt
    exact (opow_lt_opow_iff_right one_lt_omega0).2
      (ih n hn δ ((NF_phi_iff _ _ _).1 ha).2.1 ((accessSize_last_lt _ _ _).le.trans htn) hδ)

/-- Below `φ^{(ℓ)}(c, 0^n, 0)` with `c > 0`: same-level terms of norm `≤ n`. -/
theorem lt_lead_same {ℓ n : ℕ} {A : List VT} {δ : VT} (htn : accessSize (VT.phi ℓ A δ) ≤ n)
    {c : Ordinal.{0}} (hc : 0 < c)
    (hA : ∀ x ∈ A, x.repr < Phi (levelBase ℓ) (c :: List.replicate n 0) 0)
    (hδ : δ.repr < Phi (levelBase ℓ) (c :: List.replicate n 0) 0) :
    (VT.phi ℓ A δ).repr < Phi (levelBase ℓ) (c :: List.replicate n 0) 0 := by
  have hlen := accessSize_length_le ℓ A δ
  rw [repr_phi_pad ℓ (n - A.length + 1)]
  rw [List.replicate_succ, List.cons_append]
  have := Phi_lt_Phi_of_lt_prefix [] (nf_levelBase ℓ) hc
    (V := List.replicate (n - A.length) 0 ++ A.map VT.repr) (W := List.replicate n 0)
    (by simp; omega) (γ := δ.repr) (γ' := 0) (fun u hu => ?_) hδ
  · simpa using this
  · rcases List.mem_append.1 hu with hu | hu
    · rw [List.eq_of_mem_replicate hu]; exact repr_phi_pos ℓ [] VT.zero |>.trans_le
        (by rw [repr_phi_nil, repr_zero]; exact (base_le_Phi (nf_levelBase ℓ) _ _))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      simpa using hA x hx

theorem bach_lvlS_zero (ℓ : ℕ) :
    AccessBach (levelBase (ℓ + 1) 0)
      (fun n => VT.phi ℓ (VT.one :: List.replicate n VT.zero) VT.zero) := by
  intro n hn
  dsimp only
  have hb : (VT.phi ℓ (VT.one :: List.replicate n VT.zero) VT.zero).repr =
      Phi (levelBase ℓ) (1 :: List.replicate n 0) 0 := by
    simp [repr_phi, repr_one', repr_zero]
  refine principal_wrap (repr_phi_opow _ _ _) (repr_phi_pos _ _ _) ?_
  intro ℓ' A δ ha htn hlt hA hδ
  rcases lt_trichotomy ℓ' ℓ with hl | rfl | hl
  · exact lt_cross_sem hl A δ ⟨_, _, hb⟩ hA hδ
  · rw [hb] at hA hδ ⊢
    exact lt_lead_same htn one_pos hA hδ
  · exfalso
    have h1 := base_le_Phi (nf_levelBase ℓ') (A.map VT.repr) δ.repr
    rw [← repr_phi] at h1
    exact absurd ((levelBase_mono_level hl 0).trans h1) (not_le.2 hlt)

theorem bach_lvlS_succ (ℓ : ℕ) (γ' : VT) :
    AccessBach (levelBase (ℓ + 1) (γ'.repr + 1))
      (fun n => VT.phi ℓ (VT.succ (VT.phi (ℓ + 1) [] γ') :: List.replicate n VT.zero) VT.zero) := by
  intro n hn
  dsimp only
  set F := levelBase (ℓ + 1) γ'.repr
  have hb : (VT.phi ℓ (VT.succ (VT.phi (ℓ + 1) [] γ') :: List.replicate n VT.zero) VT.zero).repr =
      Phi (levelBase ℓ) ((F + 1) :: List.replicate n 0) 0 := by
    simp [repr_phi, VT.succ, repr_add, repr_one', repr_zero, F]; rfl
  have hFb : F < Phi (levelBase ℓ) ((F + 1) :: List.replicate n 0) 0 :=
    (Order.lt_add_one_iff.2 le_rfl).trans_le (le_Phi_of_mem _ (nf_levelBase ℓ) (by simp) _)
  refine principal_wrap (repr_phi_opow _ _ _) (repr_phi_pos _ _ _) ?_
  intro ℓ' A δ ha htn hlt hA hδ
  rw [hb] at hA hδ ⊢
  rcases lt_trichotomy ℓ' ℓ with hl | rfl | hl
  · exact lt_cross_sem hl A δ ⟨_, _, rfl⟩ hA hδ
  · exact lt_lead_same htn (Order.lt_add_one_iff.2 zero_le) hA hδ
  · have hN := (nf_levelBase (ℓ + 1)).1
    by_cases hfix : FixP (ℓ + 1) (VT.phi ℓ' A δ)
    · have he := repr_fix_of_FixP ha hfix
      rw [← he] at hlt
      have h1 : (VT.phi ℓ' A δ).repr ≤ γ'.repr :=
        Order.le_of_lt_succ (by rw [Order.succ_eq_add_one]; exact hN.strictMono.lt_iff_lt.1 hlt)
      exact (h1.trans hN.strictMono.le_apply).trans_lt hFb
    · simp only [FixP, not_or, not_and, not_not] at hfix
      obtain ⟨h0, hA'⟩ := hfix
      obtain rfl : ℓ' = ℓ + 1 := by omega
      obtain rfl := hA' rfl
      rw [repr_phi_nil] at hlt ⊢
      have h1 : δ.repr ≤ γ'.repr :=
        Order.le_of_lt_succ (by rw [Order.succ_eq_add_one]; exact hN.strictMono.lt_iff_lt.1 hlt)
      exact (hN.monotone h1).trans_lt hFb

theorem bach_lvlS_lim (ℓ : ℕ) (γ : VT) {g : ℕ → VT} (ih : AccessBach γ.repr g) :
    AccessBach (levelBase (ℓ + 1) γ.repr) (fun n => VT.phi (ℓ + 1) [] (g n)) := by
  intro n hn
  dsimp only
  have hb : (VT.phi (ℓ + 1) [] (g n)).repr = levelBase (ℓ + 1) (g n).repr := repr_phi_nil _ _
  have hN := (nf_levelBase (ℓ + 1)).1
  refine principal_wrap (repr_phi_opow _ _ _) (repr_phi_pos _ _ _) ?_
  intro ℓ' A δ ha htn hlt hA hδ
  by_cases hl : ℓ' < ℓ + 1
  · exact lt_cross_sem hl A δ ⟨[], _, repr_phi _ _ _⟩ hA hδ
  · rw [hb]
    by_cases hfix : FixP (ℓ + 1) (VT.phi ℓ' A δ)
    · have he := repr_fix_of_FixP ha hfix
      rw [← he] at hlt
      exact (ih n hn _ ha htn (hN.strictMono.lt_iff_lt.1 hlt)).trans_le hN.strictMono.le_apply
    · simp only [FixP, not_or, not_and, not_not] at hfix
      obtain ⟨h0, hA'⟩ := hfix
      obtain rfl : ℓ' = ℓ + 1 := by omega
      obtain rfl := hA' rfl
      rw [repr_phi_nil] at hlt ⊢
      exact hN.strictMono (ih n hn δ ((NF_phi_iff _ _ _).1 ha).2.1
        ((accessSize_last_lt _ _ _).le.trans htn) (hN.strictMono.lt_iff_lt.1 hlt))

/-! ## Terms with a nonzero argument -/

theorem nf_comp {ℓ' : ℕ} {A : List VT} {δ : VT} (ha : NF (VT.phi ℓ' A δ)) {n : ℕ}
    (htn : accessSize (VT.phi ℓ' A δ) ≤ n) :
    (∀ x ∈ A, NF x ∧ accessSize x ≤ n ∧ x.repr < (VT.phi ℓ' A δ).repr) ∧
      NF δ ∧ accessSize δ < n ∧ δ.repr < (VT.phi ℓ' A δ).repr := by
  obtain ⟨hA, hδ, hδlt, -⟩ := (NF_phi_iff _ _ _).1 ha
  exact ⟨fun x hx => ⟨(hA x hx).1, (accessSize_arg_le hx).trans htn, (hA x hx).2⟩, hδ,
    (accessSize_last_lt _ _ _).trans_le htn, hδlt⟩

/-- Entries of the padded list of `a` below a bound reached by its components. -/
theorem padA_lt_of {A args : List VT} {y : Ordinal.{0}} (hy : 0 < y)
    (h : ∀ x ∈ A, x.repr < y) : ∀ u ∈ padA A args, u < y := padA_lt hy h

/-- Case G1: `γ` a limit. -/
theorem bach_G1 (ℓ : ℕ) (args : List VT) (γ : VT) {g : ℕ → VT} (ih : AccessBach γ.repr g)
    (hγ : 0 < γ.repr) : AccessBach (VT.phi ℓ args γ).repr (fun n => VT.phi ℓ args (g n)) := by
  intro n hn
  dsimp only
  have hgpos := ih.pos hγ hn
  refine principal_wrap (repr_phi_opow _ _ _) (repr_phi_pos _ _ _) ?_
  intro ℓ' A δ ha htn hlt hA hδ
  have hb := repr_phi_pad ℓ (A.length + 1) args (g n)
  have hT := repr_phi_pad ℓ (A.length + 1) args γ
  have ha' := repr_phi_pad ℓ' (args.length + 1) A δ
  change _ = Phi _ (padL A args) _ at hb hT
  change _ = Phi _ (padA A args) _ at ha'
  obtain ⟨-, hδn, hδt, -⟩ := nf_comp ha htn
  have hbpos := repr_phi_pos ℓ args (g n)
  rcases classifyVT hlt with hl | ⟨rfl, hAL, hδγ⟩ | ⟨rfl, P, v, w, V, W, hA', hL', hvw, hVW⟩ |
      ⟨hlim, P, w, W, h, hLW, hh, hPhi, hfix⟩
  · exact lt_cross_sem hl A δ ⟨_, _, hb⟩ hA hδ
  · rw [ha', hAL, hb]
    exact Phi_lt_Phi_last (nf_levelBase _) _ (ih n hn δ hδn hδt.le hδγ)
  · have hpad := padA_lt (args := args) hbpos hA
    rw [ha', hA']
    rw [hb, hL'] at hδ hpad ⊢
    refine Phi_lt_Phi_of_lt_prefix P (nf_levelBase _) hvw hVW (fun u hu => ?_) hδ
    exact hpad u (by rw [hA']; simp [hu])
  · rw [hT, hPhi] at hlt
    rcases dom_cases hh W hfix hlim hlt with h1 | ⟨V', c, U, hW, -, hc⟩
    · exact (ih n hn _ ha htn h1).trans_le (by rw [hb]; exact le_Phi (nf_levelBase _) _ _)
    · have hcmem : c ∈ padL A args := by rw [hLW, hW]; simp
      calc _ ≤ c := hc
        _ ≤ Phi (levelBase ℓ) (padL A args) 0 := le_Phi_of_mem _ (nf_levelBase _) hcmem 0
        _ < _ := by rw [hb]; exact Phi_lt_Phi_last (nf_levelBase _) _ hgpos

/-- Case G3: `β` a limit, `γ = 0`. -/
theorem bach_G3 (ℓ : ℕ) (s : List VT) (β : VT) {z : List VT} (hz : ∀ x ∈ z, x.isZ = true)
    (γ : VT) (hγ : γ.repr = 0) {fβ : ℕ → VT} (ih : AccessBach β.repr fβ) (hβ : 0 < β.repr) :
    AccessBach (VT.phi ℓ (s ++ β :: z) γ).repr
      (fun n => VT.phi ℓ (s ++ fβ n :: List.replicate z.length VT.zero) VT.zero) := by
  intro n hn
  dsimp only
  have hfpos := ih.pos hβ hn
  refine principal_wrap (repr_phi_opow _ _ _) (repr_phi_pos _ _ _) ?_
  intro ℓ' A δ ha htn hlt hA hδ
  obtain ⟨X, hXd⟩ : ∃ X, List.replicate (A.length + 1) 0 ++ s.map VT.repr = X := ⟨_, rfl⟩
  have hL := padL_split A s β hz
  rw [hXd] at hL
  have hb : (VT.phi ℓ (s ++ fβ n :: List.replicate z.length VT.zero) VT.zero).repr =
      Phi (levelBase ℓ) (X ++ (fβ n).repr :: List.replicate z.length 0) 0 := by
    rw [repr_phi_pad ℓ (A.length + 1), ← hXd]; simp [repr_zero]
  have hT := repr_phi_pad ℓ (A.length + 1) (s ++ β :: z) γ
  have ha' := repr_phi_pad ℓ' ((s ++ β :: z).length + 1) A δ
  change _ = Phi _ (padL A (s ++ β :: z)) _ at hT
  change _ = Phi _ (padA A (s ++ β :: z)) _ at ha'
  obtain ⟨hAc, -, -, -⟩ := nf_comp ha htn
  have hbpos := repr_phi_pos ℓ (s ++ fβ n :: List.replicate z.length VT.zero) VT.zero
  have hpad := padA_lt (args := s ++ β :: z) hbpos hA
  rw [hb] at hA hδ hpad hbpos ⊢
  have hg := nf_levelBase ℓ
  rcases classifyVT hlt with hl | ⟨rfl, hAL, hδγ⟩ | ⟨rfl, P, v, w, V, W, hA', hL', hvw, hVW⟩ |
      ⟨hlim, P, w, W, h, hLW, hh, hPhi, hfix⟩
  · exact lt_cross_sem hl A δ ⟨_, _, rfl⟩ hA hδ
  · rw [hγ] at hδγ; exact absurd hδγ (not_lt.2 zero_le)
  · rw [ha', hA']
    rw [hA'] at hpad
    have hs := hL'.symm.trans hL
    rcases split3 hs with ⟨Q, hX, hW⟩ | ⟨hPX, hwβ, hW⟩ | ⟨Q, hZ, -⟩
    · rw [hX] at hpad hδ ⊢
      simp only [List.append_assoc, List.cons_append] at hpad hδ ⊢
      refine Phi_lt_Phi_of_lt_prefix P hg hvw (by simp [hVW, hW]) (fun u hu => ?_) hδ
      exact hpad u (by simp [hu])
    · subst hPX hwβ hW
      have hv : v < (fβ n).repr := by
        rcases mem_padA (args := s ++ β :: z) (show v ∈ padA A (s ++ β :: z) by rw [hA']; simp)
          with rfl | ⟨x, hx, rfl⟩
        · exact hfpos
        · exact ih n hn x (hAc x hx).1 (hAc x hx).2.1 hvw
      exact Phi_lt_Phi_of_lt_prefix P hg hv (by simp [hVW]) (fun u hu => hpad u (by simp [hu])) hδ
    · have : w = 0 := List.eq_of_mem_replicate (show w ∈ List.replicate z.length 0 by rw [hZ]; simp)
      subst this; exact absurd hvw (not_lt.2 zero_le)
  · rw [hT, hPhi, hγ] at hlt
    have hapos := repr_phi_pos ℓ' A δ
    rcases dom_cases hh W hfix hlim hlt with h1 | ⟨V', c, U, hW, hV', hc⟩
    · exact absurd h1 (not_lt.2 zero_le)
    · have hs : (P ++ w :: V') ++ c :: U = X ++ β.repr :: List.replicate z.length 0 := by
        rw [← hL, hLW, hW]; simp
      rcases split3 hs with ⟨Q, hX, -⟩ | ⟨hPX, hcβ, hU⟩ | ⟨Q, hZ, -⟩
      · have hcX : c ∈ X := by rw [hX]; simp
        calc _ ≤ c := hc
          _ ≤ Phi (levelBase ℓ) (X ++ 0 :: List.replicate z.length 0) 0 :=
            le_Phi_of_mem _ hg (by simp [hcX]) 0
          _ < _ := Phi_mid_strictMono hg X z.length hfpos
      · subst hcβ hU
        rcases hc.lt_or_eq with hc | hc
        · exact (ih n hn _ ha htn hc).trans_le (le_Phi_of_mem _ hg (by simp) 0)
        · exfalso
          rw [hW, ← hc] at hlt
          have hlen : V'.length + 1 + z.length = W.length := by rw [hW]; simp; omega
          rw [← hlen] at hfix
          exact absurd (hlt.trans_le (Phi_mid_le_of_fp hh V' z.length hfix hlim hV'))
            (lt_irrefl _)
      · have : c = 0 := List.eq_of_mem_replicate (show c ∈ List.replicate z.length 0 by rw [hZ]; simp)
        subst this; exact absurd hapos (not_lt.2 hc)

theorem stepT_isPhi (ℓ : ℕ) (s : List VT) (β' : VT) (m : ℕ) (X : VT) :
    ∃ B x, stepT ℓ s β' m X = VT.phi ℓ B x := by
  cases m <;> exact ⟨_, _, rfl⟩

theorem stepT_infl (ℓ : ℕ) (s : List VT) (β' : VT) (m : ℕ) (Y : VT) :
    Y.repr ≤ (stepT ℓ s β' m Y).repr := by
  rw [stepT_repr ℓ 0]; exact step_infl (nf_levelBase ℓ) _ _ _ _

theorem stepT_iter_mono (ℓ : ℕ) (s : List VT) (β' : VT) (m : ℕ) (Y : VT) :
    Monotone fun k => ((stepT ℓ s β' m)^[k] Y).repr :=
  monotone_nat_of_le_succ fun k => by
    simp only [Function.iterate_succ_apply']; exact stepT_infl _ _ _ _ _

theorem stepT_iter_phi (ℓ : ℕ) (s : List VT) (β' : VT) (m : ℕ) (Y : VT) (k : ℕ) :
    ∃ B x, (stepT ℓ s β' m)^[k + 1] Y = VT.phi ℓ B x := by
  rw [Function.iterate_succ_apply']; exact stepT_isPhi _ _ _ _ _

/-- The value `Y + 1` of `φ(args, γ') + 1` bounds everything in `t = φ(args, γ'+1)`. -/
theorem succ_bounds {ℓ : ℕ} {L : List Ordinal.{0}} {γ' : Ordinal.{0}} :
    (∀ c ∈ L, c < Phi (levelBase ℓ) L γ' + 1) ∧ γ' < Phi (levelBase ℓ) L γ' + 1 ∧
      ∀ x ≤ γ', Phi (levelBase ℓ) L x < Phi (levelBase ℓ) L γ' + 1 :=
  ⟨fun c hc => Order.lt_add_one_iff.2 (le_Phi_of_mem _ (nf_levelBase ℓ) hc _),
    Order.lt_add_one_iff.2 (le_Phi (nf_levelBase ℓ) _ _),
    fun x hx => Order.lt_add_one_iff.2 ((nf_Phi L (nf_levelBase ℓ)).1.monotone hx)⟩

/-- Case G5: `β` a limit, `γ = γ' + 1`. -/
theorem bach_G5 (ℓ : ℕ) (s : List VT) (β : VT) {z : List VT} (hz : ∀ x ∈ z, x.isZ = true)
    (γ γ' : VT) (hγ : γ.repr = γ'.repr + 1) {fβ : ℕ → VT} (ih : AccessBach β.repr fβ)
    (hβ : 0 < β.repr) :
    AccessBach (VT.phi ℓ (s ++ β :: z) γ).repr
      (fun n => stepT ℓ s (fβ n) z.length (VT.succ (VT.phi ℓ (s ++ β :: z) γ'))) := by
  intro n hn
  dsimp only
  have hfpos := ih.pos hβ hn
  obtain ⟨B0, x0, hB0⟩ := stepT_isPhi ℓ s (fβ n) z.length (VT.succ (VT.phi ℓ (s ++ β :: z) γ'))
  have hbφ : ∃ o : Ordinal.{0}, (stepT ℓ s (fβ n) z.length
      (VT.succ (VT.phi ℓ (s ++ β :: z) γ'))).repr = ω ^ o := by rw [hB0]; exact repr_phi_opow _ _ _
  have hbpos : 0 < (stepT ℓ s (fβ n) z.length (VT.succ (VT.phi ℓ (s ++ β :: z) γ'))).repr := by
    rw [hB0]; exact repr_phi_pos _ _ _
  refine principal_wrap hbφ hbpos ?_
  intro ℓ' A δ ha htn hlt hA hδ
  obtain ⟨X, hXd⟩ : ∃ X, List.replicate (A.length + 1) 0 ++ s.map VT.repr = X := ⟨_, rfl⟩
  have hL := padL_split A s β hz
  rw [hXd] at hL
  have hT := repr_phi_pad ℓ (A.length + 1) (s ++ β :: z) γ
  have hT' := repr_phi_pad ℓ (A.length + 1) (s ++ β :: z) γ'
  have ha' := repr_phi_pad ℓ' ((s ++ β :: z).length + 1) A δ
  change _ = Phi _ (padL A (s ++ β :: z)) _ at hT hT'
  change _ = Phi _ (padA A (s ++ β :: z)) _ at ha'
  set Yv := Phi (levelBase ℓ) (padL A (s ++ β :: z)) γ'.repr + 1
  have hY : (VT.succ (VT.phi ℓ (s ++ β :: z) γ')).repr = Yv := by
    rw [VT.succ, repr_add, hT', repr_one']
  have hb := stepT_repr ℓ (A.length + 1) s (fβ n) z.length (VT.succ (VT.phi ℓ (s ++ β :: z) γ'))
  rw [hXd, hY] at hb
  have hYb : Yv ≤ (stepT ℓ s (fβ n) z.length (VT.succ (VT.phi ℓ (s ++ β :: z) γ'))).repr := by
    rw [hb]; exact step_infl (nf_levelBase ℓ) _ _ _ _
  obtain ⟨hcY, hγY, hxY⟩ := succ_bounds (ℓ := ℓ) (L := padL A (s ++ β :: z)) (γ' := γ'.repr)
  obtain ⟨hAc, -, -, -⟩ := nf_comp ha htn
  have hpad := padA_lt (args := s ++ β :: z) hbpos hA
  rw [hb] at hA hδ hpad hbpos hYb ⊢
  have hg := nf_levelBase ℓ
  rcases classifyVT hlt with hl | ⟨rfl, hAL, hδγ⟩ | ⟨rfl, P, v, w, V, W, hA', hL', hvw, hVW⟩ |
      ⟨hlim, P, w, W, h, hLW, hh, hPhi, hfix⟩
  · exact lt_cross_sem hl A δ ⟨_, _, rfl⟩ hA hδ
  · rw [hγ] at hδγ
    rw [ha', hAL]
    exact (hxY _ (Order.le_of_lt_succ (by rwa [Order.succ_eq_add_one]))).trans_le hYb
  · rw [ha', hA']
    rw [hA'] at hpad
    have hs := hL'.symm.trans hL
    rcases split3 hs with ⟨Q, hX, hW⟩ | ⟨hPX, hwβ, hW⟩ | ⟨Q, hZ, -⟩
    · rw [hX] at hpad hδ ⊢
      simp only [List.append_assoc, List.cons_append] at hpad hδ ⊢
      refine Phi_lt_Phi_of_lt_prefix P hg hvw (by simp [hVW, hW, Etl_length]) (fun u hu => ?_) hδ
      exact hpad u (by simp [hu])
    · subst hPX hwβ hW
      have hv : v < (fβ n).repr := by
        rcases mem_padA (args := s ++ β :: z) (show v ∈ padA A (s ++ β :: z) by rw [hA']; simp)
          with rfl | ⟨x, hx, rfl⟩
        · exact hfpos
        · exact ih n hn x (hAc x hx).1 (hAc x hx).2.1 hvw
      exact Phi_lt_Phi_of_lt_prefix P hg hv (by simp [hVW, Etl_length])
        (fun u hu => hpad u (by simp [hu])) hδ
    · have : w = 0 := List.eq_of_mem_replicate (show w ∈ List.replicate z.length 0 by rw [hZ]; simp)
      subst this; exact absurd hvw (not_lt.2 zero_le)
  · rw [hT, hPhi, hγ] at hlt
    rcases dom_cases hh W hfix hlim hlt with h1 | ⟨V', c, U, hW, -, hc⟩
    · exact (Order.le_of_lt_succ (by rwa [Order.succ_eq_add_one])).trans_lt hγY |>.trans_le hYb
    · have hcmem : c ∈ padL A (s ++ β :: z) := by rw [hLW, hW]; simp
      exact (hc.trans_lt (hcY c hcmem)).trans_le hYb

/-- Cases G2 and G4: `β = β' + 1`, the iterated step from `Y`. -/
theorem bach_chain (ℓ : ℕ) (s : List VT) (β : VT) {z : List VT} (hz : ∀ x ∈ z, x.isZ = true)
    (γ : VT) (β' : VT) (hβ : β.repr = β'.repr + 1) (Y : VT)
    (hY : (γ.repr = 0 ∧ Y.repr = 0) ∨
      ∃ γ' : VT, γ.repr = γ'.repr + 1 ∧ Y = VT.succ (VT.phi ℓ (s ++ β :: z) γ')) :
    AccessBach (VT.phi ℓ (s ++ β :: z) γ).repr (fun n => (stepT ℓ s β' z.length)^[n] Y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IHn =>
  intro hn
  dsimp only
  have hg := nf_levelBase ℓ
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨B0, x0, hB0⟩ := stepT_iter_phi ℓ s β' z.length Y n'
  have hbpos : 0 < ((stepT ℓ s β' z.length)^[n' + 1] Y).repr := by
    rw [hB0]; exact repr_phi_pos _ _ _
  refine principal_wrap (by rw [hB0]; exact repr_phi_opow _ _ _) hbpos ?_
  intro ℓ' A δ ha htn hlt hA hδ
  have hn2 : 2 ≤ n' + 1 := (accessSize_phi_ge ℓ' A δ).trans htn
  obtain ⟨X, hXd⟩ : ∃ X, List.replicate (A.length + 1) 0 ++ s.map VT.repr = X := ⟨_, rfl⟩
  have hL := padL_split A s β hz
  rw [hXd] at hL
  have hT := repr_phi_pad ℓ (A.length + 1) (s ++ β :: z) γ
  have ha' := repr_phi_pad ℓ' ((s ++ β :: z).length + 1) A δ
  change _ = Phi _ (padL A (s ++ β :: z)) _ at hT
  change _ = Phi _ (padA A (s ++ β :: z)) _ at ha'
  set y := ((stepT ℓ s β' z.length)^[n'] Y).repr
  have hb := stepT_repr ℓ (A.length + 1) s β' z.length ((stepT ℓ s β' z.length)^[n'] Y)
  rw [hXd, ← Function.iterate_succ_apply' (stepT ℓ s β' z.length)] at hb
  have hmono := stepT_iter_mono ℓ s β' z.length Y
  -- the first step, and the start
  have hb1 := stepT_repr ℓ (A.length + 1) s β' z.length Y
  rw [hXd, ← Function.iterate_one (stepT ℓ s β' z.length)] at hb1
  have h1n : ((stepT ℓ s β' z.length)^[1] Y).repr ≤ ((stepT ℓ s β' z.length)^[n' + 1] Y).repr :=
    hmono (by omega)
  have hYn : Y.repr ≤ ((stepT ℓ s β' z.length)^[n' + 1] Y).repr := hmono (Nat.zero_le _)
  obtain ⟨hAc, hδn, hδt, hδa⟩ := nf_comp ha htn
  have hpad := padA_lt (args := s ++ β :: z) hbpos hA
  -- the induction hypothesis at `n'` (needed when `n' ≥ 1`)
  have hn' : 1 ≤ n' := by omega
  have IH' := IHn n' (by omega) hn'
  dsimp only at IH'
  obtain ⟨B, v, hB⟩ := stepT_iter_phi ℓ s β' z.length Y (n' - 1)
  rw [show n' - 1 + 1 = n' by omega] at hB
  have hcomp (hsame : ℓ' = ℓ) : ∀ u ∈ padA A (s ++ β :: z), u < y := by
    intro u hu
    rcases mem_padA hu with rfl | ⟨x, hx, rfl⟩
    · dsimp only [y]; rw [hB]; exact repr_phi_pos ..
    · rcases accessSize_arg (k := ℓ') (g := δ) hx with hsmall | ⟨hlevel, rfl, _⟩
      · exact IH' x (hAc x hx).1 (by omega) ((hAc x hx).2.2.trans hlt)
      · -- At a positive level the preceding principal iterate already exceeds one.
        dsimp only [y]; rw [hB]
        exact lt_cross_sem (by omega : 0 < ℓ) [] VT.zero ⟨_, _, repr_phi ..⟩
          (by simp) (by rw [repr_zero]; exact repr_phi_pos ..)
  have hδy : δ.repr < y := IH' δ hδn (by omega) (hδa.trans hlt)
  rw [hb] at hA hδ hpad hbpos ⊢
  rw [hb] at h1n hYn
  rcases classifyVT hlt with hl | ⟨rfl, hAL, hδγ⟩ | ⟨rfl, P, v, w, V, W, hA', hL', hvw, hVW⟩ |
      ⟨hlim, P, w, W, h, hLW, hh, hPhi, hfix⟩
  · exact lt_cross_sem hl A δ ⟨_, _, rfl⟩ hA hδ
  · rcases hY with ⟨hγ0, -⟩ | ⟨γ', hγ', rfl⟩
    · rw [hγ0] at hδγ; exact absurd hδγ (not_lt.2 zero_le)
    · have hT' := repr_phi_pad ℓ' (A.length + 1) (s ++ β :: z) γ'
      change _ = Phi _ (padL A (s ++ β :: z)) _ at hT'
      have hYv : (VT.succ (VT.phi ℓ' (s ++ β :: z) γ')).repr =
          Phi (levelBase ℓ') (padL A (s ++ β :: z)) γ'.repr + 1 := by
        rw [VT.succ, repr_add, hT', repr_one']
      rw [hYv] at hYn
      rw [hγ'] at hδγ
      rw [ha', hAL]
      exact ((succ_bounds (ℓ := ℓ')).2.2 _
        (Order.le_of_lt_succ (by rwa [Order.succ_eq_add_one]))).trans_le hYn
  · rw [ha', hA']
    have hcomp' := hcomp rfl
    rw [hA'] at hpad hcomp'
    have hs := hL'.symm.trans hL
    rcases split3 hs with ⟨Q, hX, hW⟩ | ⟨hPX, hwβ, hW⟩ | ⟨Q, hZ, -⟩
    · rw [hX] at hpad hδ ⊢
      simp only [List.append_assoc, List.cons_append] at hpad hδ ⊢
      refine Phi_lt_Phi_of_lt_prefix P hg hvw (by simp [hVW, hW, Etl_length]) (fun u hu => ?_) hδ
      exact hpad u (by simp [hu])
    · subst hPX hwβ hW
      rw [hβ] at hvw
      rcases (Order.le_of_lt_succ (by rwa [Order.succ_eq_add_one] : v < Order.succ β'.repr)).lt_or_eq
        with hv | rfl
      · exact Phi_lt_Phi_of_lt_prefix P hg hv (by simp [hVW, Etl_length])
          (fun u hu => hpad u (by simp [hu])) hδ
      · refine step_lt hg P _ (by simp [hVW]) (fun u hu => ?_) hδy
        exact hcomp' u (by simp [hu])
    · have : w = 0 := List.eq_of_mem_replicate (show w ∈ List.replicate z.length 0 by rw [hZ]; simp)
      subst this; exact absurd hvw (not_lt.2 zero_le)
  · rw [hT, hPhi] at hlt
    have hapos := repr_phi_pos ℓ' A δ
    rcases hY with ⟨hγ0, hY0⟩ | ⟨γ', hγ', rfl⟩
    · -- G2: `γ = 0`
      rw [hγ0] at hlt
      have h12 : ((stepT ℓ s β' z.length)^[1] Y).repr <
          ((stepT ℓ s β' z.length)^[n' + 1] Y).repr := by
        have h2 : ((stepT ℓ s β' z.length)^[2] Y).repr ≤
            ((stepT ℓ s β' z.length)^[n' + 1] Y).repr := hmono hn2
        refine lt_of_lt_of_le ?_ h2
        have e2 := stepT_repr ℓ (A.length + 1) s β' z.length ((stepT ℓ s β' z.length)^[1] Y)
        rw [hXd, ← Function.iterate_succ_apply' (stepT ℓ s β' z.length)] at e2
        rw [e2, hb1]
        refine step_strictMono hg X _ _ ?_
        rw [← hb1, hY0]
        obtain ⟨B1, x1, hB1⟩ := stepT_iter_phi ℓ s β' z.length Y 0
        rw [hB1]; exact repr_phi_pos _ _ _
      rw [hb] at h12
      rcases dom_cases hh W hfix hlim hlt with h1 | ⟨V', c, U, hW, -, hc⟩
      · exact absurd h1 (not_lt.2 zero_le)
      · have hs : (P ++ w :: V') ++ c :: U = X ++ β.repr :: List.replicate z.length 0 := by
          rw [← hL, hLW, hW]; simp
        rcases split3 hs with ⟨Q, hX, -⟩ | ⟨-, hcβ, -⟩ | ⟨Q, hZ, -⟩
        · have hcX : c ∈ X := by rw [hX]; simp
          refine (hc.trans ?_).trans_lt h12
          rw [hb1]; exact le_Phi_of_mem _ hg (by simp [hcX]) _
        · subst hcβ
          rw [hβ] at hc
          have hc' : (VT.phi ℓ' A δ).repr ≤ β'.repr :=
            Order.le_of_lt_succ (by
              rw [Order.succ_eq_add_one]
              exact hc.lt_of_ne (ne_succ_of_limit hlim _))
          refine (hc'.trans ?_).trans_lt h12
          rw [hb1]; exact le_Phi_of_mem _ hg (by simp) _
        · have : c = 0 :=
            List.eq_of_mem_replicate (show c ∈ List.replicate z.length 0 by rw [hZ]; simp)
          subst this; exact absurd hapos (not_lt.2 hc)
    · -- G4: `γ = γ' + 1`
      have hT' := repr_phi_pad ℓ (A.length + 1) (s ++ β :: z) γ'
      change _ = Phi _ (padL A (s ++ β :: z)) _ at hT'
      have hYv : (VT.succ (VT.phi ℓ (s ++ β :: z) γ')).repr =
          Phi (levelBase ℓ) (padL A (s ++ β :: z)) γ'.repr + 1 := by
        rw [VT.succ, repr_add, hT', repr_one']
      rw [hYv] at hYn
      obtain ⟨hcY, hγY, -⟩ := succ_bounds (ℓ := ℓ) (L := padL A (s ++ β :: z)) (γ' := γ'.repr)
      rw [hγ'] at hlt
      rcases dom_cases hh W hfix hlim hlt with h1 | ⟨V', c, U, hW, -, hc⟩
      · exact (Order.le_of_lt_succ (by rwa [Order.succ_eq_add_one])).trans_lt hγY |>.trans_le hYn
      · have hcmem : c ∈ padL A (s ++ β :: z) := by rw [hLW, hW]; simp
        exact (hc.trans_lt (hcY c hcmem)).trans_le hYn

/-! ## The Bachmann property for every term -/

/-- **Bachmann property of the textbook sequences**: for every term `t` with `vfs t = inr f`
and every `n ≥ 1`, each normal form `a < t` with `accessSize a ≤ n` lies below `t[n]`. -/
theorem vfs_access_bach : ∀ (t : VT) (f : ℕ → VT), vfs t = .inr f → AccessBach t.repr f := by
  intro t
  induction t using VT.ind with
  | hz => intro f h; simp [vfs_zero] at h
  | ha p r ihp ihr =>
    intro f h
    rw [vfs_add] at h
    unfold vfsAdd at h
    split at h
    · rename_i hr
      rw [repr_add, repr_of_isZ r (vfs_none r hr), add_zero]
      exact ihp f h
    · simp at h
    · rename_i g hr
      simp only [Sum.inr.injEq] at h
      subst h
      rw [repr_add]
      exact bach_add p r (ihr g hr)
  | hp ℓ args γ ih ihγ =>
    intro f h
    rw [vfs_phi] at h
    cases hs : splitLast args with
    | none =>
      rw [hs] at h
      simp only [Option.map_none] at h
      rw [repr_phi_zeros ℓ (splitLast_none hs) γ]
      rcases hγ : vfs γ with (_ | γ') | g <;> cases ℓ <;> simp [vfsPhi, hγ] at h <;> subst h
      all_goals first
        | (rw [repr_of_isZ γ (vfs_none γ hγ)]; exact bach_lvlS_zero _)
        | (rw [vfs_some_repr γ γ' hγ]; exact bach_lvl0_succ γ')
        | (rw [vfs_some_repr γ γ' hγ]; exact bach_lvlS_succ _ γ')
        | exact bach_lvl0_lim γ (ihγ g hγ)
        | exact bach_lvlS_lim _ γ (ihγ g hγ)
    | some x =>
      obtain ⟨s, β, m⟩ := x
      obtain ⟨z, hargs, hm, hz, -⟩ := splitLast_some hs
      rw [hs] at h
      simp only [Option.map_some] at h
      have hβmem : β ∈ args := by rw [hargs]; simp
      subst hargs hm
      rcases hγ : vfs γ with (_ | γ') | g <;> rcases hβv : vfs β with (_ | β') | fβ <;>
        simp [vfsPhi, hγ, hβv] at h <;> subst h
      all_goals first
        | exact bach_G1 ℓ _ γ (ihγ g hγ) (vfs_inr_pos hγ)
        | exact bach_chain ℓ s β hz γ β' (vfs_some_repr β β' hβv) VT.zero
            (Or.inl ⟨repr_of_isZ γ (vfs_none γ hγ), repr_zero⟩)
        | exact bach_chain ℓ s β hz γ β' (vfs_some_repr β β' hβv) _
            (Or.inr ⟨γ', vfs_some_repr γ γ' hγ, rfl⟩)
        | exact bach_G3 ℓ s β hz γ (repr_of_isZ γ (vfs_none γ hγ)) (ih β hβmem fβ hβv)
            (vfs_inr_pos hβv)
        | exact bach_G5 ℓ s β hz γ γ' (vfs_some_repr γ γ' hγ) (ih β hβmem fβ hβv)
            (vfs_inr_pos hβv)

/-- The original level-free norm suffices for every normal form. -/
theorem vfs_bach (t : VT) (f : ℕ → VT) (hf : vfs t = .inr f) : Bach t.repr f :=
  fun n hn a ha hsize => vfs_access_bach t f hf n hn a ha ((accessSize_le_tn a).trans hsize)

end

end TreeLean
