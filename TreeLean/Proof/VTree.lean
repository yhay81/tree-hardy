import TreeLean.Proof.Label
import TreeLean.Proof.ONoteTree
import TreeLean.Spec.Veblen

/-!
# M2: coding the ordinals below `Γ₀` as two-labelled trees

Labels `Fin 2`: `0` is an ordinary (sum) vertex, `1` is the Veblen label of `vo`.
For `0 < α < Γ₀` with leading term `α = ω^e·k + r` and `ω^e = φ(a, b)`, `b < φ(a, b)`:

* `toTreeO α = node 0 (kidsO α)` where `kidsO α` is `k` copies of `expT e` followed by
  `kidsO r`;
* `expT e = node 0 (kidsO b)` if `a = 0` (then `e = b`), and otherwise
  `expT e = node 1 [node 0 (kidsO a), node 0 (kidsO a ++ kidsO b)]`.

So a Veblen vertex has the two children `a` and `a ♯ b`; its value is `φ(gv a, gv a ♯ gv b)`
where `gv α = vo(toTreeO α)`. The map `gv` is not the identity, but it strictly decreases along
every fundamental sequence (`fs_tree`), which is all the descent needs.
-/

open Ordinal

namespace TreeLean

noncomputable section

/-! ## Natural sums are strictly monotone in each summand -/

theorem S_cons_lt_cons : ∀ (N : ℕ) (X Y : List Ordinal.{0}), X.length + Y.length ≤ N →
    S X < S Y → ∀ a, S (a :: X) < S (a :: Y)
  | N, X, Y, hN, h, a => by
    rcases eq_or_ne Y [] with rfl | hY
    · simp at h
    rcases eq_or_ne X [] with rfl | hX
    · have := S_lt_of_dm [] Y hY (by simp) [a]
      simpa using this
    obtain ⟨mX, hmX, hmaxX⟩ := exists_max hX
    obtain ⟨mY, hmY, hmaxY⟩ := exists_max hY
    have hXY : mX ≤ mY := by
      by_contra hlt
      have h1 : S Y < ω ^ mX := S_lt fun y hy => (hmaxY y hy).trans_lt (lt_of_not_ge hlt)
      exact absurd (h1.trans_le (le_S hmX)) (not_lt.2 h.le)
    by_cases ha : mY ≤ a
    · -- `a` is a largest exponent on both sides
      have e1 : S (a :: X) = ω ^ a + S ((a :: X).erase a) :=
        S_eq_of_max (by simp) (fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact le_rfl
          · exact (hmaxX x hx).trans (hXY.trans ha))
      have e2 : S (a :: Y) = ω ^ a + S ((a :: Y).erase a) :=
        S_eq_of_max (by simp) (fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact le_rfl
          · exact (hmaxY x hx).trans ha)
      rw [e1, e2, List.erase_cons_head, List.erase_cons_head]
      exact (add_lt_add_iff_left _).2 h
    · have ha' : a < mY := lt_of_not_ge ha
      rcases hXY.lt_or_eq with hXY | rfl
      · refine (S_lt (a := mY) fun x hx => ?_).trans_le (le_S (List.mem_cons_of_mem _ hmY))
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ha'
        · exact (hmaxX x hx).trans_lt hXY
      · -- equal maxima `m`: peel them off and recurse
        have hne : a ≠ mX := ha'.ne
        have eX : S X = ω ^ mX + S (X.erase mX) := S_eq_of_max hmX hmaxX
        have eY : S Y = ω ^ mX + S (Y.erase mX) := S_eq_of_max hmY hmaxY
        have h' : S (X.erase mX) < S (Y.erase mX) := by
          rw [eX, eY] at h; exact (add_lt_add_iff_left _).1 h
        have hlen : (X.erase mX).length + (Y.erase mX).length ≤ N - 1 := by
          rw [List.length_erase_of_mem hmX, List.length_erase_of_mem hmY]
          have := List.length_pos_of_ne_nil hX; have := List.length_pos_of_ne_nil hY
          omega
        have IH := S_cons_lt_cons (N - 1) _ _ hlen h' a
        have e1 : S (a :: X) = ω ^ mX + S ((a :: X).erase mX) :=
          S_eq_of_max (List.mem_cons_of_mem _ hmX) (fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ha'.le
            · exact hmaxX x hx)
        have e2 : S (a :: Y) = ω ^ mX + S ((a :: Y).erase mX) :=
          S_eq_of_max (List.mem_cons_of_mem _ hmY) (fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ha'.le
            · exact hmaxY x hx)
        rw [e1, e2, List.erase_cons_tail (by simpa using hne),
          List.erase_cons_tail (by simpa using hne)]
        exact (add_lt_add_iff_left _).2 IH
  termination_by N => N
  decreasing_by
    have := List.length_pos_of_ne_nil hX
    omega

theorem S_append_lt {X Y : List Ordinal.{0}} (h : S X < S Y) :
    ∀ A : List Ordinal.{0}, S (A ++ X) < S (A ++ Y)
  | [] => h
  | a :: A => S_cons_lt_cons _ _ _ le_rfl (S_append_lt h A) a

theorem S_le_append_left (A X : List Ordinal.{0}) : S X ≤ S (A ++ X) := by
  rw [S_congr List.perm_append_comm]; exact S_le_append X A

theorem S_replicate (x : Ordinal.{0}) (k : ℕ) : S (List.replicate k x) = ω ^ x * k := by
  simpa using S_rep_append x [] (by simp) k

/-- Everything below an `ε`-number stays below it under natural `ω`-sums. -/
theorem S_lt_eps {P : Ordinal.{0}} (hP : ω ^ P = P) {l : List Ordinal.{0}}
    (h : ∀ x ∈ l, x < P) : S l < P := hP ▸ S_lt h

theorem lt_of_S_lt {P x : Ordinal.{0}} {l : List Ordinal.{0}} (hx : x ∈ l) (h : S l < P) :
    x < P := ((right_le_opow _ one_lt_omega0).trans (le_S hx)).trans_lt h

theorem opow_veblen_of_ne {c : Ordinal.{0}} (hc : c ≠ 0) (d : Ordinal.{0}) :
    ω ^ veblen c d = veblen c d := by
  rw [← veblen_zero_apply, veblen_veblen_of_lt (pos_iff_ne_zero.2 hc)]

/-! ## The coding -/

abbrev V2 := T (Fin 2)

/-- The valuation of two-labelled trees with Veblen label `1`. -/
abbrev vv : V2 → Ordinal.{0} := vo 1

def leaf0 : V2 := .node 0 []

/-- A natural number from an ordinal below `ω`. -/
def natOf (k : Ordinal.{0}) : ℕ := Classical.epsilon fun m : ℕ => (m : Ordinal.{0}) = k

theorem natOf_cast (m : ℕ) : natOf m = m := by
  have := Classical.epsilon_spec (p := fun j : ℕ => (j : Ordinal.{0}) = m) ⟨m, rfl⟩
  unfold natOf; exact_mod_cast this

theorem cast_natOf {k : Ordinal.{0}} (h : k < ω) : (natOf k : Ordinal.{0}) = k := by
  obtain ⟨m, rfl⟩ := lt_omega0.1 h; rw [natOf_cast]

/-- The children of the root of the tree of `α`. -/
def kidsO (α : Ordinal.{0}) : List V2 :=
  if h : α = 0 ∨ Γ₀ ≤ α then [] else
  have hα : α ≠ 0 := fun e => h (Or.inl e)
  have hΓ : α < Γ₀ := lt_of_not_ge fun e => h (Or.inr e)
  have hp : ω ^ cnfE α ≤ α := opow_log_le_self ω hα
  have : cnfR α < α := cnfR_lt hα
  have : invVeblen₂ (cnfE α) < α := (invVeblen₂_lt _).trans_le hp
  have : invVeblen₁ (cnfE α) < α := (invVeblen₁_lt_opow (hp.trans_lt hΓ)).trans_le hp
  List.replicate (natOf (cnfK α))
      (if invVeblen₁ (cnfE α) = 0 then .node 0 (kidsO (invVeblen₂ (cnfE α)))
      else .node 1 [.node 0 (kidsO (invVeblen₁ (cnfE α))),
        .node 0 (kidsO (invVeblen₁ (cnfE α)) ++ kidsO (invVeblen₂ (cnfE α)))])
    ++ kidsO (cnfR α)
termination_by α

/-- The tree of `φ(a, y)`'s exponent. -/
def phiT (a y : Ordinal.{0}) : V2 :=
  if a = 0 then .node 0 (kidsO y)
  else .node 1 [.node 0 (kidsO a), .node 0 (kidsO a ++ kidsO y)]

/-- The exponent tree of the term `ω^e`. -/
def expT (e : Ordinal.{0}) : V2 := phiT (invVeblen₁ e) (invVeblen₂ e)

/-- The tree of `α`. -/
def toTreeO (α : Ordinal.{0}) : V2 := .node 0 (kidsO α)

/-- The value `gv α = vo (toTreeO α)`. -/
def gv (α : Ordinal.{0}) : Ordinal.{0} := S ((kidsO α).map vv)

/-- `gv a ♯ gv y`, the value of the second child of a Veblen vertex. -/
def gvs (a y : Ordinal.{0}) : Ordinal.{0} := S ((kidsO a ++ kidsO y).map vv)

/-- Number of vertices of the tree of `α`. -/
def szO (α : Ordinal.{0}) : ℕ := (toTreeO α).size

theorem kidsO_def (α : Ordinal.{0}) : kidsO α = if α = 0 ∨ Γ₀ ≤ α then [] else
    List.replicate (natOf (cnfK α)) (expT (cnfE α)) ++ kidsO (cnfR α) := by
  rw [kidsO]
  by_cases h : α = 0 ∨ Γ₀ ≤ α
  · simp [h]
  · simp only [h, dite_false, ite_false, expT, phiT]

@[simp] theorem kidsO_zero : kidsO 0 = [] := by rw [kidsO_def]; simp

theorem vv_toTreeO (α : Ordinal.{0}) : vv (toTreeO α) = gv α := vo_sum 1 (by decide) _

theorem gv_zero : gv 0 = 0 := by simp [gv]

/-! ## Reading off the leading term -/

theorem cnf_parts (e : Ordinal.{0}) (k : ℕ) (hk : 1 ≤ k) {r : Ordinal.{0}} (hr : r < ω ^ e) :
    cnfE (ω ^ e * k + r) = e ∧ cnfK (ω ^ e * k + r) = k ∧ cnfR (ω ^ e * k + r) = r := by
  have hk0 : (k : Ordinal.{0}) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hE : cnfE (ω ^ e * k + r) = e := by
    rw [cnfE, log_opow_mul_add one_lt_omega0 hk0 hr, log_eq_zero (natCast_lt_omega0 k), add_zero]
  refine ⟨hE, ?_, ?_⟩
  · rw [cnfK, hE, mul_add_div _ (opow_pos _ omega0_pos).ne' _, div_eq_zero_of_lt hr, add_zero]
  · rw [cnfR, hE, mul_add_mod_self, mod_eq_of_lt hr]

theorem opow_mul_add_ne_zero (e : Ordinal.{0}) {k : ℕ} (hk : 1 ≤ k) (r : Ordinal.{0}) :
    ω ^ e * k + r ≠ 0 := by
  have : (0 : Ordinal.{0}) < ω ^ e * k :=
    mul_pos (opow_pos _ omega0_pos) (by exact_mod_cast (show 0 < k by omega))
  exact (this.trans_le (le_add_right le_rfl)).ne'

theorem kidsO_eq (e : Ordinal.{0}) (k : ℕ) (hk : 1 ≤ k) {r : Ordinal.{0}} (hr : r < ω ^ e)
    (hΓ : ω ^ e * k + r < Γ₀) :
    kidsO (ω ^ e * k + r) = List.replicate k (expT e) ++ kidsO r := by
  obtain ⟨hE, hK, hR⟩ := cnf_parts e k hk hr
  rw [kidsO_def, if_neg (by simp [opow_mul_add_ne_zero e hk r, not_le.2 hΓ]), hE, hK, hR,
    natOf_cast]

theorem kidsO_opow (e : Ordinal.{0}) (hΓ : ω ^ e < Γ₀) : kidsO (ω ^ e) = [expT e] := by
  have := kidsO_eq e 1 le_rfl (opow_pos e omega0_pos) (by simpa using hΓ)
  simpa using this

/-- Any `0 < α < Γ₀` is `ω^e·k + r` with `1 ≤ k` and `r < ω^e`. -/
theorem cnf_exists {α : Ordinal.{0}} (hα : α ≠ 0) :
    ω ^ cnfE α * (natOf (cnfK α) : Ordinal.{0}) + cnfR α = α ∧ 1 ≤ natOf (cnfK α) ∧
      cnfR α < ω ^ cnfE α := by
  have hk : cnfK α < ω := div_opow_log_lt α one_lt_omega0
  refine ⟨by rw [cast_natOf hk]; exact cnf_eq α, ?_, mod_lt _ (opow_pos _ omega0_pos).ne'⟩
  have : (0 : Ordinal.{0}) < natOf (cnfK α) := by rw [cast_natOf hk]; exact div_opow_log_pos ω hα
  exact_mod_cast this

/-- The exponent tree of a Veblen term `φ(a, y)` with `y < φ(a, y)`. -/
theorem expT_of_veblen {a y e : Ordinal.{0}} (hy : y < veblen a y) (he : veblen a y = ω ^ e) :
    expT e = phiT a y := by
  obtain ⟨h1, h2⟩ := (veblen_eq_opow_iff hy).1 he
  rw [expT, h1, h2]

theorem kidsO_veblen {a y : Ordinal.{0}} (hy : y < veblen a y) (hΓ : veblen a y < Γ₀) :
    kidsO (veblen a y) = [phiT a y] := by
  obtain ⟨x, hx⟩ := veblen_mem_range_opow a y
  rw [← hx] at hΓ ⊢
  rw [kidsO_opow x hΓ, expT_of_veblen hy hx.symm]

theorem add_one_lt_opow {r e : Ordinal.{0}} (he : e ≠ 0) (hr : r < ω ^ e) : r + 1 < ω ^ e := by
  have h1 : (1 : Ordinal.{0}) ≤ e := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 he)
  have h2 : ω ≤ ω ^ e := by simpa using opow_le_opow_right omega0_pos h1
  exact isPrincipal_add_omega0_opow e hr (one_lt_omega0.trans_le h2)

theorem kidsO_succ : ∀ β : Ordinal.{0}, β + 1 < Γ₀ → kidsO (β + 1) = kidsO β ++ [leaf0]
  | β, hΓ => by
    rcases eq_or_ne β 0 with rfl | hβ
    · have := kidsO_opow 0 (by simpa using hΓ)
      simp only [opow_zero, zero_add] at this ⊢
      rw [this, expT, invVeblen₁_zero, invVeblen₂_zero, phiT, if_pos rfl, kidsO_zero]; rfl
    obtain ⟨hcnf, hk, hr⟩ := cnf_exists hβ
    set e := cnfE β; set k := natOf (cnfK β); set r := cnfR β
    have hβΓ : β < Γ₀ := (Order.lt_add_one_iff.2 le_rfl).trans hΓ
    rcases eq_or_ne e 0 with he | he
    · -- `β = k` is finite
      have hr0 : r = 0 := by
        rw [he, opow_zero] at hr; exact Order.lt_one_iff.1 hr
      have hb : β = ω ^ e * k + r := hcnf.symm
      have hb1 : β + 1 = ω ^ e * ((k + 1 : ℕ) : Ordinal.{0}) + 0 := by
        rw [hb, hr0, he, opow_zero, one_mul, one_mul, add_zero, add_zero]; push_cast; rfl
      rw [hb1, kidsO_eq e (k + 1) (by omega) (opow_pos _ omega0_pos) (hb1 ▸ hΓ), hb,
        kidsO_eq e k hk (hr0 ▸ opow_pos _ omega0_pos) (hb ▸ hβΓ), hr0, kidsO_zero,
        List.append_nil, List.append_nil, List.replicate_succ']
      congr 1
      rw [expT, he, invVeblen₁_zero, invVeblen₂_zero, phiT, if_pos rfl, kidsO_zero]; rfl
    · have hr1 := add_one_lt_opow he hr
      have hb : β = ω ^ e * k + r := hcnf.symm
      have hb1 : β + 1 = ω ^ e * k + (r + 1) := by rw [hb, add_assoc]
      have hrβ : r < β := cnfR_lt hβ
      have IH := kidsO_succ r (((Order.add_one_le_of_lt hrβ).trans_lt (Order.lt_add_one_iff.2 le_rfl)).trans hΓ)
      rw [hb1, kidsO_eq e k hk hr1 (hb1 ▸ hΓ), IH, hb, kidsO_eq e k hk hr (hb ▸ hβΓ),
        List.append_assoc]
  termination_by β => β
  decreasing_by exact cnfR_lt hβ

theorem kidsO_nat : ∀ m : ℕ, kidsO m = List.replicate m leaf0
  | 0 => by simp
  | m + 1 => by
    have h : ((m : Ordinal.{0}) + 1) < Γ₀ := by
      exact_mod_cast natCast_lt_gamma (m + 1)
    push_cast
    rw [kidsO_succ _ h, kidsO_nat m, List.replicate_succ']

/-! ## Values -/

theorem opow_inj {x y : Ordinal.{0}} (h : ω ^ x = ω ^ y) : x = y :=
  le_antisymm ((opow_le_opow_iff_right one_lt_omega0).1 h.le)
    ((opow_le_opow_iff_right one_lt_omega0).1 h.ge)

theorem vv_node0 (l : List V2) : vv (.node 0 l) = S (l.map vv) := vo_sum 1 (by decide) _

theorem gv_le_gs (a y : Ordinal.{0}) : gv a ≤ gvs a y := by
  unfold gv gvs; rw [List.map_append]; exact S_le_append _ _

theorem gv_le_gs' (a y : Ordinal.{0}) : gv y ≤ gvs a y := by
  unfold gv gvs; rw [List.map_append]; exact S_le_append_left _ _

theorem gvs_lt_gs {a y y' : Ordinal.{0}} (h : gv y < gv y') : gvs a y < gvs a y' := by
  unfold gv gvs at *; rw [List.map_append, List.map_append]; exact S_append_lt h _

theorem gvs_lt_eps {a y P : Ordinal.{0}} (hP : ω ^ P = P) (ha : gv a < P) (hy : gv y < P) :
    gvs a y < P := by
  unfold gv gvs at *
  refine S_lt_eps hP fun x hx => ?_
  rw [List.map_append] at hx
  rcases List.mem_append.1 hx with hx | hx
  · exact lt_of_S_lt hx ha
  · exact lt_of_S_lt hx hy

theorem vv_phiT_zero (y : Ordinal.{0}) : vv (phiT 0 y) = gv y := by
  rw [phiT, if_pos rfl, vv_node0]; rfl

theorem vv_phiT {a : Ordinal.{0}} (ha : a ≠ 0) (y : Ordinal.{0}) :
    vv (phiT a y) = veblen (gv a) (gvs a y) := by
  rw [phiT, if_neg ha]
  change vo 1 (T.node 1 _) = _
  rw [vo_phi]
  simp only [List.map_cons, List.map_nil]
  have h1 : vo 1 (T.node 0 (kidsO a)) = gv a := vv_node0 _
  have h2 : vo 1 (T.node 0 (kidsO a ++ kidsO y)) = gvs a y := vv_node0 _
  rw [h1, h2, m2_pair (gv_le_gs a y), m1_pair (gv_le_gs a y)]

theorem gv_pos {α : Ordinal.{0}} (hα : α ≠ 0) (hΓ : α < Γ₀) : 0 < gv α := by
  obtain ⟨hcnf, hk, hr⟩ := cnf_exists hα
  set e := cnfE α; set k := natOf (cnfK α); set r := cnfR α
  have hb : α = ω ^ e * k + r := hcnf.symm
  rw [hb, gv, kidsO_eq e k hk hr (hb ▸ hΓ)]
  have hmem : vv (expT e) ∈ (List.replicate k (expT e) ++ kidsO r).map vv :=
    List.mem_map_of_mem (List.mem_append_left _ (List.mem_replicate.2 ⟨by omega, rfl⟩))
  exact (opow_pos _ omega0_pos).trans_le (le_S hmem)

theorem veblen_lt_gamma_left {a y : Ordinal.{0}} (hΓ : veblen a y < Γ₀) : a < Γ₀ :=
  (left_le_veblen a y).trans_lt hΓ

theorem gv_veblen {a y : Ordinal.{0}} (hy : y < veblen a y) (hΓ : veblen a y < Γ₀) :
    gv (veblen a y) = ω ^ vv (phiT a y) := by
  rw [gv, kidsO_veblen hy hΓ]; simp [S_singleton]

theorem gv_veblen_ne {a y : Ordinal.{0}} (ha : a ≠ 0) (hy : y < veblen a y)
    (hΓ : veblen a y < Γ₀) : gv (veblen a y) = veblen (gv a) (gvs a y) := by
  rw [gv_veblen hy hΓ, vv_phiT ha,
    opow_veblen_of_ne (gv_pos ha (veblen_lt_gamma_left hΓ)).ne']

theorem gv_veblen_zero {y : Ordinal.{0}} (hy : y < veblen 0 y) (hΓ : veblen 0 y < Γ₀) :
    gv (veblen 0 y) = ω ^ gv y := by
  rw [gv_veblen hy hΓ, vv_phiT_zero]

/-- The exponent tree of `ω^e` has value `gv e`. -/
theorem vv_expT (e : Ordinal.{0}) (hΓ : ω ^ e < Γ₀) : vv (expT e) = gv e := by
  have hv : veblen (invVeblen₁ e) (invVeblen₂ e) = ω ^ e := veblen_invVeblen₁_invVeblen₂ e
  rcases eq_or_ne (invVeblen₁ e) 0 with ha | ha
  · have hb : invVeblen₂ e = e := by
      rw [ha, veblen_zero_apply] at hv; exact opow_inj hv
    rw [expT, ha, vv_phiT_zero, hb]
  · have hP : ω ^ e = e := by
      have h1 := opow_veblen_of_ne ha (invVeblen₂ e)
      rw [hv] at h1; exact opow_inj h1
    have hk : kidsO e = [expT e] := by
      have := kidsO_opow e hΓ; rwa [hP] at this
    have haΓ : invVeblen₁ e < Γ₀ := (invVeblen₁_lt_opow hΓ).trans hΓ
    rw [gv, hk]
    simp only [List.map_cons, List.map_nil, S_singleton]
    rw [expT, vv_phiT ha, opow_veblen_of_ne (gv_pos ha haΓ).ne']

theorem gv_opow (e : Ordinal.{0}) (hΓ : ω ^ e < Γ₀) : gv (ω ^ e) = ω ^ gv e := by
  rw [gv, kidsO_opow e hΓ]; simp [S_singleton, vv_expT e hΓ]

theorem gv_succ (β : Ordinal.{0}) (hΓ : β + 1 < Γ₀) : gv β < gv (β + 1) := by
  rw [gv, gv, kidsO_succ β hΓ, List.map_append]
  have := S_append_lt (X := []) (Y := [vv leaf0]) (by simp [S_singleton]; exact opow_pos _ omega0_pos)
    ((kidsO β).map vv)
  simpa using this

theorem gv_nat (m : ℕ) : gv m = m := by
  rw [gv, kidsO_nat, List.map_replicate]
  have : vv leaf0 = 0 := by rw [leaf0, vv_node0]; simp
  rw [this, S_replicate, opow_zero, one_mul]

theorem toTreeO_nat (m : ℕ) : toTreeO m = (star m).map (fun _ => (0 : Fin 2)) := by
  simp [toTreeO, kidsO_nat, star, T.map, T.mapL_eq, lf, leaf0, List.map_replicate]

/-- Infinite ordinals have infinite value. -/
theorem omega_le_gv {α : Ordinal.{0}} (hω : ω ≤ α) (hΓ : α < Γ₀) : ω ≤ gv α := by
  have hα : α ≠ 0 := (omega0_pos.trans_le hω).ne'
  obtain ⟨hcnf, hk, hr⟩ := cnf_exists hα
  set e := cnfE α; set k := natOf (cnfK α); set r := cnfR α
  have he : e ≠ 0 := by
    intro he
    have : α < ω := by
      rw [← hcnf, he, opow_zero, one_mul]
      have hr0 : r = 0 := by rw [he, opow_zero] at hr; exact Order.lt_one_iff.1 hr
      rw [hr0, add_zero]; exact natCast_lt_omega0 _
    exact absurd hω (not_le.2 this)
  have hb : α = ω ^ e * k + r := hcnf.symm
  have heΓ : ω ^ e < Γ₀ := (opow_log_le_self ω hα).trans_lt hΓ
  rw [hb, gv, kidsO_eq e k hk hr (hb ▸ hΓ)]
  have hmem : vv (expT e) ∈ (List.replicate k (expT e) ++ kidsO r).map vv :=
    List.mem_map_of_mem (List.mem_append_left _ (List.mem_replicate.2 ⟨by omega, rfl⟩))
  refine le_trans ?_ (le_S hmem)
  rw [vv_expT e heΓ]
  have hge : 1 ≤ gv e := Order.one_le_iff_pos.2 (gv_pos he ((right_le_opow _ one_lt_omega0).trans_lt heΓ))
  simpa using opow_le_opow_right omega0_pos hge

/-! ## Sizes -/

theorem szO_eq (α : Ordinal.{0}) : szO α = 1 + T.sizeL (kidsO α) := by
  simp [szO, toTreeO, T.size]

theorem szO_zero : szO 0 = 1 := by simp [szO_eq, T.sizeL]

theorem szO_pos (α : Ordinal.{0}) : 1 ≤ szO α := by rw [szO_eq]; omega

theorem szO_succ (β : Ordinal.{0}) (hΓ : β + 1 < Γ₀) : szO (β + 1) = szO β + 1 := by
  rw [szO_eq, szO_eq, kidsO_succ β hΓ, sizeL_append]; simp [leaf0, T.sizeL, T.size]; omega

theorem szO_cnf (e : Ordinal.{0}) (k : ℕ) (hk : 1 ≤ k) {r : Ordinal.{0}} (hr : r < ω ^ e)
    (hΓ : ω ^ e * k + r < Γ₀) : szO (ω ^ e * k + r) = k * (expT e).size + szO r := by
  rw [szO_eq, szO_eq, kidsO_eq e k hk hr hΓ, sizeL_append, sizeL_replicate]; omega

theorem size_phiT_zero (y : Ordinal.{0}) : (phiT 0 y).size = szO y := by
  rw [phiT, if_pos rfl]; rfl

theorem size_phiT {a : Ordinal.{0}} (ha : a ≠ 0) (y : Ordinal.{0}) :
    (phiT a y).size = 2 * szO a + szO y := by
  rw [phiT, if_neg ha, szO_eq, szO_eq]
  simp [T.size, T.sizeL, sizeL_append]; omega

theorem szO_veblen {a y : Ordinal.{0}} (hy : y < veblen a y) (hΓ : veblen a y < Γ₀) :
    szO (veblen a y) = 1 + (phiT a y).size := by
  rw [szO_eq, kidsO_veblen hy hΓ]; simp [T.sizeL]

theorem szO_opow (e : Ordinal.{0}) (hΓ : ω ^ e < Γ₀) : szO (ω ^ e) = 1 + (expT e).size := by
  rw [szO_eq, kidsO_opow e hΓ]; simp [T.sizeL]

theorem size_expT_le (e : Ordinal.{0}) (hΓ : ω ^ e < Γ₀) : (expT e).size ≤ szO e := by
  have hv : veblen (invVeblen₁ e) (invVeblen₂ e) = ω ^ e := veblen_invVeblen₁_invVeblen₂ e
  rcases eq_or_ne (invVeblen₁ e) 0 with ha | ha
  · have hb : invVeblen₂ e = e := by
      rw [ha, veblen_zero_apply] at hv; exact opow_inj hv
    rw [expT, ha, size_phiT_zero, hb]
  · have hP : ω ^ e = e := by
      have h1 := opow_veblen_of_ne ha (invVeblen₂ e)
      rw [hv] at h1; exact opow_inj h1
    have := szO_opow e hΓ
    rw [hP] at this; omega

/-! ## Veblen terms without the fixed-point side condition -/

theorem gv_veblen_le {a y : Ordinal.{0}} (ha : a ≠ 0) (hΓ : veblen a y < Γ₀) :
    gv (veblen a y) ≤ veblen (gv a) (gvs a y) := by
  rcases (right_le_veblen a y).lt_or_eq with hy | hy
  · exact (gv_veblen_ne ha hy hΓ).le
  · rw [← hy]; exact (gv_le_gs' a y).trans (right_le_veblen _ _)

theorem gv_veblen_zero_le {y : Ordinal.{0}} (hΓ : veblen 0 y < Γ₀) : gv (veblen 0 y) ≤ ω ^ gv y := by
  rcases (right_le_veblen 0 y).lt_or_eq with hy | hy
  · exact (gv_veblen_zero hy hΓ).le
  · rw [← hy]; exact right_le_opow _ one_lt_omega0

theorem szO_veblen_le {a y : Ordinal.{0}} (hΓ : veblen a y < Γ₀) :
    szO (veblen a y) ≤ 1 + 2 * szO a + szO y := by
  rcases (right_le_veblen a y).lt_or_eq with hy | hy
  · rw [szO_veblen hy hΓ]
    rcases eq_or_ne a 0 with rfl | ha
    · rw [size_phiT_zero]; omega
    · rw [size_phiT ha]; omega
  · rw [← hy]; omega

/-- A Veblen term `φ(y', Y)` lies below `gv α = φ(c, w)` once `gv y' < c` and its parts do. -/
theorem gv_veblen_lt {y' Y c w : Ordinal.{0}} (hc : c ≠ 0) (hΓ : veblen y' Y < Γ₀)
    (hy' : gv y' < c) (hY : gv Y < veblen c w) : gv (veblen y' Y) < veblen c w := by
  have heps : ω ^ veblen c w = veblen c w := opow_veblen_of_ne hc w
  rcases eq_or_ne y' 0 with rfl | hy0
  · exact (gv_veblen_zero_le hΓ).trans_lt (heps ▸ (opow_lt_opow_iff_right one_lt_omega0).2 hY)
  · refine (gv_veblen_le hy0 hΓ).trans_lt (veblen_lt_veblen_iff.2 (Or.inr (Or.inl ⟨hy', ?_⟩)))
    exact gvs_lt_eps heps (hy'.trans_le (left_le_veblen _ _)) hY

theorem gv_succ_lt_eps {β P : Ordinal.{0}} (heps : ω ^ P = P) (hP : 0 < P) (h : gv β < P)
    (hΓ : β + 1 < Γ₀) : gv (β + 1) < P := by
  rw [gv, kidsO_succ β hΓ, List.map_append]
  refine S_lt_eps heps fun x hx => ?_
  rcases List.mem_append.1 hx with hx | hx
  · exact lt_of_S_lt hx h
  · have : vv leaf0 = 0 := by rw [leaf0, vv_node0]; simp
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
    rw [hx, this]; exact hP

theorem succ_lt_veblen (c x : Ordinal.{0}) : x + 1 < veblen c (x + 1) := by
  have h1 : x < ω ^ (x + 1) := by
    rw [opow_add_one]
    exact (right_le_opow x one_lt_omega0).trans_lt
      (lt_mul_of_one_lt_right (opow_pos _ omega0_pos) one_lt_omega0)
  have hx1 : (1 : Ordinal.{0}) ≤ x + 1 := by simp
  have h2 : x + 1 < ω ^ (x + 1) :=
    isPrincipal_add_omega0_opow _ h1 (one_lt_omega0.trans_le (by
      simpa using opow_le_opow_right omega0_pos hx1))
  exact h2.trans_le ((veblen_zero_apply (x + 1)).symm.trans_le (veblen_left_monotone _ zero_le))

/-- Iterating `φ(a', ·)` below `α = φ(c, w)`-valued trees. -/
theorem iter_tree {α c w a' X0 : Ordinal.{0}} (hΓ : α < Γ₀) (hgα : gv α = veblen c w)
    (hc : c ≠ 0) (hca : gv a' < c) (hsmall : ∀ x < α, veblen a' x < α) (hX0 : X0 < α)
    (hgX0 : gv X0 < gv α) : ∀ n, (fun x => veblen a' x)^[n] X0 < α ∧
      gv ((fun x => veblen a' x)^[n] X0) < gv α ∧
      szO ((fun x => veblen a' x)^[n] X0) ≤ szO X0 + n * (2 * szO a' + 1)
  | 0 => ⟨hX0, hgX0, by simp⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := iter_tree hΓ hgα hc hca hsmall hX0 hgX0 n
    rw [Function.iterate_succ_apply']
    set X := (fun x => veblen a' x)^[n] X0
    have hxα : veblen a' X < α := hsmall X h1
    refine ⟨hxα, ?_, ?_⟩
    · rw [hgα] at h2 ⊢; exact gv_veblen_lt hc (hxα.trans hΓ) hca h2
    · have := szO_veblen_le (hxα.trans hΓ); rw [add_mul]; omega

/-! ## Fundamental sequences lower the value -/

theorem quad2 (k s F n : ℕ) (hk : 2 ≤ k) (hF : F ≤ (n + 1) * (1 + s) * (1 + s)) :
    (k - 1) * s + F ≤ (n + 1) * (k * s + 1) * (k * s + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + j - 1 = j + 1 by omega]
  have e1 : (n + 1) * ((2 + j) * s + 1) * ((2 + j) * s + 1) =
      (n + 1) * (1 + s) * (1 + s) + (n + 1) * ((j + 1) * s * ((3 + j) * s + 2)) := by ring
  have e2 : (j + 1) * s ≤ (n + 1) * ((j + 1) * s * ((3 + j) * s + 2)) :=
    calc (j + 1) * s = (j + 1) * s * 1 := by ring
      _ ≤ (j + 1) * s * ((3 + j) * s + 2) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  rw [e1]; linarith

theorem quad1 (A B n : ℕ) (hB : 1 ≤ B) (h : B' ≤ (n + 1) * B * B) :
    A + B' ≤ (n + 1) * (A + B) * (A + B) := by
  have h1 : A ≤ (n + 1) * (2 * A * B) :=
    calc A = A * 1 := by ring
      _ ≤ A * B := Nat.mul_le_mul_left _ hB
      _ ≤ 2 * A * B := by nlinarith
      _ ≤ (n + 1) * (2 * A * B) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : (n + 1) * (A + B) * (A + B) = (n + 1) * B * B + (n + 1) * (2 * A * B) +
      (n + 1) * (A * A) := by ring
  rw [h2]; linarith [Nat.zero_le ((n + 1) * (A * A))]

/-- Along the canonical fundamental sequences below `Γ₀` the tree value `gv` strictly decreases,
and the sizes grow at most like `(n+1)·|α|²`. Also: `fs` classifies zero and successors. -/
theorem fs_tree_aux (α : Ordinal.{0}) (hΓ : α < Γ₀) :
    (fs α = .inl none → α = 0) ∧
    (∀ β, fs α = .inl (some β) → α = β + 1) ∧
    (∀ f, fs α = .inr f → (∀ n, f n < α) → ω ≤ gv α ∧
      ∀ n, gv (f n) < gv α ∧ szO (f n) ≤ (n + 1) * szO α * szO α) := by
  induction α using WellFoundedLT.induction with
  | ind α IH =>
  rw [fs]
  split_ifs with h hr hk ha
  · exact ⟨fun _ => h.resolve_right (not_le.2 hΓ), by simp, by simp⟩
  · ------------------------------------------------------------ `α = ω^e·k + r`, `r ≠ 0`
    have hα : α ≠ 0 := fun e => h (Or.inl e)
    obtain ⟨hcnf, hk1, hrlt⟩ := cnf_exists hα
    have hrα : cnfR α < α := cnfR_lt hα
    obtain ⟨IR1, IR2, IR3⟩ := IH _ hrα (hrα.trans hΓ)
    have hK : (natOf (cnfK α) : Ordinal.{0}) = cnfK α :=
      cast_natOf (div_opow_log_lt α one_lt_omega0)
    set e := cnfE α; set K := cnfK α; set r := cnfR α; set k := natOf K
    have hkids : kidsO α = List.replicate k (expT e) ++ kidsO r := by
      conv_lhs => rw [← hcnf]
      exact kidsO_eq e k hk1 hrlt (hcnf.symm ▸ hΓ)
    have hgα : gv α = S ((List.replicate k (expT e) ++ kidsO r).map vv) := by rw [gv, hkids]
    split
    · rename_i heq; exact absurd (IR1 heq) hr
    · rename_i r' heq
      refine ⟨fun h => by simp at h, fun β hβ => ?_, fun f hf _ => by simp at hf⟩
      simp only [Sum.inl.injEq, Option.some.injEq] at hβ; subst hβ
      rw [add_assoc, ← (IR2 r' heq : cnfR α = r' + 1)]; exact (cnf_eq α).symm
    · rename_i f' heq
      refine ⟨fun h => by simp at h, fun β hβ => by simp at hβ, fun f hf hlt => ?_⟩
      simp only [Sum.inr.injEq] at hf; subst hf
      obtain ⟨hωr, hfr⟩ := IR3 f' heq (fs_lt_inr heq)
      refine ⟨?_, fun n => ?_⟩
      · rw [hgα, List.map_append]; exact hωr.trans (S_le_append_left _ _)
      · have hlt := hlt n
        beta_reduce at hlt ⊢
        have hxr : f' n < r := fs_lt_inr heq n
        have hx : ω ^ e * k + f' n < Γ₀ := by rw [hK]; exact hlt.trans hΓ
        have hk' : kidsO (ω ^ e * k + f' n) = List.replicate k (expT e) ++ kidsO (f' n) :=
          kidsO_eq e k hk1 (hxr.trans hrlt) hx
        rw [← hK]
        refine ⟨?_, ?_⟩
        · rw [gv, hk', hgα, List.map_append, List.map_append]
          exact S_append_lt (hfr n).1 _
        · rw [szO_cnf e k hk1 (hxr.trans hrlt) hx]
          have hszα : szO α = k * (expT e).size + szO r := by
            conv_lhs => rw [← hcnf]
            exact szO_cnf e k hk1 hrlt (hcnf.symm ▸ hΓ)
          rw [hszα]
          exact quad1 _ _ n (szO_pos r) (hfr n).2
  · ------------------------------------------------------------ `α = ω^e·k`, `k ≥ 2`
    have hα : α ≠ 0 := fun e => h (Or.inl e)
    have hr0 : cnfR α = 0 := not_not.1 hr
    obtain ⟨hcnf, hk1, hrlt⟩ := cnf_exists hα
    have hK : (natOf (cnfK α) : Ordinal.{0}) = cnfK α :=
      cast_natOf (div_opow_log_lt α one_lt_omega0)
    have hPα : ω ^ cnfE α < α := opow_cnfE_lt hr0 hk
    obtain ⟨IP1, IP2, IP3⟩ := IH _ hPα (hPα.trans hΓ)
    set e := cnfE α; set K := cnfK α; set k := natOf K
    have hk2 : 2 ≤ k := by
      have : (1 : Ordinal.{0}) < k := by rw [hK]; exact hk
      exact_mod_cast this
    have hK1 : K - 1 = ((k - 1 : ℕ) : Ordinal.{0}) := by
      rw [← hK, natCast_sub, Nat.cast_one]
    have hPΓ : ω ^ e < Γ₀ := hPα.trans hΓ
    have hαk : α = ω ^ e * k + 0 := by rw [← hcnf, hr0]
    have hkids : kidsO α = List.replicate (k - 1) (expT e) ++ kidsO (ω ^ e) := by
      rw [hαk, kidsO_eq e k hk1 (opow_pos _ omega0_pos) (hαk ▸ hΓ), kidsO_zero, List.append_nil,
        kidsO_opow e hPΓ, ← List.replicate_succ', Nat.sub_add_cancel hk1]
    have hsplit : α = ω ^ e * (k - 1 : ℕ) + ω ^ e := by
      conv_lhs => rw [hαk, add_zero, ← Nat.sub_add_cancel hk1]
      push_cast; rw [mul_add_one]
    split
    · rename_i heq; exact absurd (IP1 heq) (opow_pos _ omega0_pos).ne'
    · rename_i p heq
      refine ⟨fun h => by simp at h, fun β hβ => ?_, fun f hf _ => by simp at hf⟩
      simp only [Sum.inl.injEq, Option.some.injEq] at hβ; subst hβ
      rw [add_assoc, ← (IP2 p heq : ω ^ cnfE α = p + 1), hK1]; exact hsplit
    · rename_i f' heq
      refine ⟨fun h => by simp at h, fun β hβ => by simp at hβ, fun f hf hlt => ?_⟩
      simp only [Sum.inr.injEq] at hf; subst hf
      obtain ⟨hωP, hfP⟩ := IP3 f' heq (fs_lt_inr heq)
      have hgα : gv α = S ((List.replicate (k - 1) (expT e) ++ kidsO (ω ^ e)).map vv) := by
        rw [gv, hkids]
      refine ⟨?_, fun n => ?_⟩
      · rw [hgα, List.map_append]; exact hωP.trans (S_le_append_left _ _)
      · have hlt := hlt n
        beta_reduce at hlt ⊢
        have hxP : f' n < ω ^ e := fs_lt_inr heq n
        rw [hK1]
        have hx : ω ^ e * ((k - 1 : ℕ) : Ordinal.{0}) + f' n < Γ₀ := by
          rw [← hK1]; exact hlt.trans hΓ
        have hk' := kidsO_eq e (k - 1) (by omega) hxP hx
        refine ⟨?_, ?_⟩
        · rw [gv, hk', hgα, List.map_append, List.map_append]
          exact S_append_lt (hfP n).1 _
        · rw [szO_cnf e (k - 1) (by omega) hxP hx]
          have hszα : szO α = k * (expT e).size + 1 := by
            rw [hαk, szO_cnf e k hk1 (opow_pos _ omega0_pos) (hαk ▸ hΓ), szO_zero]
          have hszP : szO (ω ^ e) = 1 + (expT e).size := szO_opow e hPΓ
          have h2 := (hfP n).2
          rw [hszP] at h2
          rw [hszα]
          exact quad2 _ _ _ n hk2 h2
  · ------------------------------------------------------------ `α = ω^b`
    have hα : α ≠ 0 := fun e => h (Or.inl e)
    have he := opow_cnfE_eq hα (not_not.1 hr) hk
    have hbα := invVeblen₂_lt_of_eq he
    obtain ⟨IB1, IB2, IB3⟩ := IH _ hbα (hbα.trans hΓ)
    set e := cnfE α
    have hv : veblen (invVeblen₁ e) (invVeblen₂ e) = ω ^ e := veblen_invVeblen₁_invVeblen₂ e
    have hbe : invVeblen₂ e = e := by rw [ha, veblen_zero_apply] at hv; exact opow_inj hv
    set b := invVeblen₂ e
    have hPΓ : ω ^ e < Γ₀ := he ▸ hΓ
    have hgα : gv α = ω ^ gv b := by rw [← he, gv_opow e hPΓ, hbe]
    have hszα : szO α = 1 + szO b := by
      rw [← he, szO_opow e hPΓ, expT, ha, size_phiT_zero]
    split
    · rename_i heq
      refine ⟨fun h => by simp at h, fun β hβ => ?_, fun f hf _ => by simp at hf⟩
      simp only [Sum.inl.injEq, Option.some.injEq] at hβ; subst hβ
      rw [← he, ← hbe, IB1 heq]; simp
    · rename_i b' heq
      refine ⟨fun h => by simp at h, fun β hβ => by simp at hβ, fun f hf hlt => ?_⟩
      simp only [Sum.inr.injEq] at hf; subst hf
      have hbb : b = b' + 1 := IB2 b' heq
      have hb'Γ : b' + 1 < Γ₀ := hbb ▸ hbα.trans hΓ
      have hgb : gv b' < gv b := hbb ▸ gv_succ b' hb'Γ
      refine ⟨?_, fun n => ?_⟩
      · rw [hgα]
        have : 1 ≤ gv b := Order.one_le_iff_pos.2 ((zero_le).trans_lt hgb)
        simpa using opow_le_opow_right omega0_pos this
      · have hlt := hlt n
        beta_reduce at hlt ⊢
        have hcast : ω ^ b' * ((n : Ordinal.{0}) + 1) = ω ^ b' * ((n + 1 : ℕ) : Ordinal.{0}) + 0 := by
          push_cast; rw [add_zero]
        have hx : ω ^ b' * ((n + 1 : ℕ) : Ordinal.{0}) + 0 < Γ₀ := hcast ▸ hlt.trans hΓ
        have hb'P : ω ^ b' < Γ₀ := by
          refine lt_of_le_of_lt ?_ hx
          rw [add_zero]
          exact Ordinal.le_mul_left _ (by exact_mod_cast Nat.succ_pos n)
        have hk' := kidsO_eq b' (n + 1) (by omega) (opow_pos _ omega0_pos) hx
        rw [hcast]
        refine ⟨?_, ?_⟩
        · rw [gv, hk', kidsO_zero, List.append_nil, List.map_replicate, S_replicate,
            vv_expT b' hb'P, hgα]
          calc ω ^ gv b' * ((n + 1 : ℕ) : Ordinal.{0}) < ω ^ gv b' * ω :=
                (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 _)
            _ = ω ^ (gv b' + 1) := (opow_add_one _ _).symm
            _ ≤ ω ^ gv b := opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hgb)
        · rw [szO_cnf b' (n + 1) (by omega) (opow_pos _ omega0_pos) hx, szO_zero, hszα, hbb,
            szO_succ b' hb'Γ]
          have h1 : (n + 1) * T.size (expT b') ≤ (n + 1) * szO b' :=
            Nat.mul_le_mul_left _ (size_expT_le b' hb'P)
          have h2 : (n + 1) * szO b' + 1 ≤ (n + 1) * (szO b' + 2) := by nlinarith
          have h3 : (n + 1) * (szO b' + 2) ≤ (n + 1) * (szO b' + 2) * (szO b' + 2) :=
            Nat.le_mul_of_pos_right _ (by omega)
          rw [show 1 + (szO b' + 1) = szO b' + 2 by ring]
          omega
    · rename_i g' heq
      refine ⟨fun h => by simp at h, fun β hβ => by simp at hβ, fun f hf hlt => ?_⟩
      simp only [Sum.inr.injEq] at hf; subst hf
      obtain ⟨hωb, hgb⟩ := IB3 g' heq (fs_lt_inr heq)
      refine ⟨?_, fun n => ?_⟩
      · rw [hgα]; exact hωb.trans (right_le_opow _ one_lt_omega0)
      · have hlt := hlt n
        beta_reduce at hlt ⊢
        have hx : ω ^ g' n < Γ₀ := hlt.trans hΓ
        refine ⟨?_, ?_⟩
        · rw [gv_opow _ hx, hgα]; exact (opow_lt_opow_iff_right one_lt_omega0).2 (hgb n).1
        · rw [szO_opow _ hx, hszα]
          have h1 := size_expT_le _ hx
          have h2 := (hgb n).2
          nlinarith [szO_pos b]
  · ------------------------------------------------------------ `α = φ(a, b)`, `a ≠ 0`
    have hα : α ≠ 0 := fun e => h (Or.inl e)
    have he := opow_cnfE_eq hα (not_not.1 hr) hk
    have hbα := invVeblen₂_lt_of_eq he
    have haα := invVeblen₁_lt_of_eq hΓ he
    obtain ⟨IA1, IA2, IA3⟩ := IH _ haα (haα.trans hΓ)
    obtain ⟨IB1, IB2, IB3⟩ := IH _ hbα (hbα.trans hΓ)
    set e := cnfE α
    have hv : veblen (invVeblen₁ e) (invVeblen₂ e) = α := by rw [veblen_invVeblen₁_invVeblen₂, he]
    set a := invVeblen₁ e
    set b := invVeblen₂ e
    have hby : b < veblen a b := hv ▸ hbα
    have hgα : gv α = veblen (gv a) (gvs a b) := by rw [← hv]; exact gv_veblen_ne ha hby (hv ▸ hΓ)
    have hszα : szO α = 1 + (2 * szO a + szO b) := by
      rw [← hv, szO_veblen hby (hv ▸ hΓ), size_phiT ha]
    have hga : gv a ≠ 0 := (gv_pos ha (haα.trans hΓ)).ne'
    have heps : ω ^ gv α = gv α := by rw [hgα]; exact opow_veblen_of_ne hga _
    have hωα : ω ≤ gv α := hgα ▸ omega0_le_veblen_of_left_ne_zero _ hga
    have hgαpos : 0 < gv α := omega0_pos.trans_le hωα
    split
    · -- `b` limit: `φ(a, b[n])`
      rename_i g' heq
      refine ⟨fun h => by simp at h, fun β hβ => by simp at hβ, fun f hf hlt => ?_⟩
      simp only [Sum.inr.injEq] at hf; subst hf
      obtain ⟨-, hgb⟩ := IB3 g' heq (fs_lt_inr heq)
      refine ⟨hωα, fun n => ?_⟩
      beta_reduce
      have hx : veblen a (g' n) < Γ₀ := (hlt n).trans hΓ
      refine ⟨?_, ?_⟩
      · rw [hgα]
        exact (gv_veblen_le ha hx).trans_lt
          (veblen_lt_veblen_iff_right.2 (gvs_lt_gs (hgb n).1))
      · have h1 := szO_veblen_le hx
        have h2 := (hgb n).2
        have h3 := quad1 (1 + 2 * szO a) (szO b) n (szO_pos b) h2
        rw [hszα, show 1 + (2 * szO a + szO b) = 1 + 2 * szO a + szO b by ring]
        exact h1.trans h3
    · -- `a = a' + 1`, `b = 0`
      rename_i a' heqa heqb
      refine ⟨fun h => by simp at h, fun β hβ => by simp at hβ, fun f hf hlt => ?_⟩
      simp only [Sum.inr.injEq] at hf; subst hf
      have haa : a = a' + 1 := IA2 a' heqa
      have hb0 : b = 0 := IB1 heqb
      have ha'Γ : a' + 1 < Γ₀ := haa ▸ haα.trans hΓ
      have hga' : gv a' < gv a := haa ▸ gv_succ a' ha'Γ
      have hsmall : ∀ x < α, veblen a' x < α := fun x hx => by
        rw [← hv] at hx ⊢
        exact veblen_lt_veblen_iff.2 (Or.inr (Or.inl ⟨haa ▸ Order.lt_add_one_iff.2 le_rfl, hx⟩))
      have hit := iter_tree hΓ hgα hga hga' hsmall (pos_iff_ne_zero.2 hα) (by rw [gv_zero]; exact hgαpos)
      refine ⟨hωα, fun n => ⟨(hit n).2.1, ?_⟩⟩
      have h3 := (hit n).2.2
      rw [szO_zero] at h3
      rw [hszα, hb0, szO_zero, haa, szO_succ a' ha'Γ]
      nlinarith
    · -- `a = a' + 1`, `b = b' + 1`
      rename_i a' b' heqa heqb
      refine ⟨fun h => by simp at h, fun β hβ => by simp at hβ, fun f hf hlt => ?_⟩
      simp only [Sum.inr.injEq] at hf; subst hf
      have haa : a = a' + 1 := IA2 a' heqa
      have hbb : b = b' + 1 := IB2 b' heqb
      have ha'Γ : a' + 1 < Γ₀ := haa ▸ haα.trans hΓ
      have hb'Γ : b' + 1 < Γ₀ := hbb ▸ hbα.trans hΓ
      have hga' : gv a' < gv a := haa ▸ gv_succ a' ha'Γ
      have hgb' : gv b' < gv b := hbb ▸ gv_succ b' hb'Γ
      have hsmall : ∀ x < α, veblen a' x < α := fun x hx => by
        rw [← hv] at hx ⊢
        exact veblen_lt_veblen_iff.2 (Or.inr (Or.inl ⟨haa ▸ Order.lt_add_one_iff.2 le_rfl, hx⟩))
      have hY0 : veblen a b' < α := by
        rw [← hv]; exact veblen_lt_veblen_iff_right.2 (hbb ▸ Order.lt_add_one_iff.2 le_rfl)
      have hX0 : veblen a b' + 1 < α := by
        rw [← hv] at hY0 ⊢; exact add_one_lt_veblen ha hY0
      have hgY0 : gv (veblen a b') < gv α :=
        (gv_veblen_le ha (hY0.trans hΓ)).trans_lt (by
          rw [hgα]; exact veblen_lt_veblen_iff_right.2 (gvs_lt_gs hgb'))
      have hgX0 : gv (veblen a b' + 1) < gv α :=
        gv_succ_lt_eps heps hgαpos hgY0 (hX0.trans hΓ)
      have hit := iter_tree hΓ hgα hga hga' hsmall hX0 hgX0
      refine ⟨hωα, fun n => ⟨(hit n).2.1, ?_⟩⟩
      have h3 := (hit n).2.2
      have h4 : szO (veblen a b' + 1) ≤ szO α := by
        rw [szO_succ _ (hX0.trans hΓ), hszα, hbb, szO_succ b' hb'Γ]
        have := szO_veblen_le (hY0.trans hΓ); omega
      have h5 : 2 * szO a' + 1 ≤ szO α := by
        rw [hszα, haa, szO_succ a' ha'Γ]; omega
      have h6 : szO ((fun x => veblen a' x)^[n] (veblen a b' + 1)) ≤ (n + 1) * szO α := by
        nlinarith
      nlinarith [szO_pos α]
    · -- `a` limit, `b = 0`: `φ(a[n], 0)`
      rename_i f' heqa heqb
      refine ⟨fun h => by simp at h, fun β hβ => by simp at hβ, fun f hf hlt => ?_⟩
      simp only [Sum.inr.injEq] at hf; subst hf
      have hb0 : b = 0 := IB1 heqb
      obtain ⟨-, hfa⟩ := IA3 f' heqa (fs_lt_inr heqa)
      refine ⟨hωα, fun n => ?_⟩
      beta_reduce
      have hx : veblen (f' n) 0 < Γ₀ := (hlt n).trans hΓ
      refine ⟨?_, ?_⟩
      · rw [hgα] at hgαpos ⊢
        exact gv_veblen_lt hga hx (hfa n).1 (by rw [gv_zero]; exact hgαpos)
      · have h1 := szO_veblen_le hx
        have h2 := (hfa n).2
        rw [szO_zero] at h1
        rw [hszα, hb0, szO_zero]
        nlinarith [szO_pos a]
    · -- `a` limit, `b = b' + 1`: `φ(a[n], φ(a, b') + 1)`
      rename_i f' b' heqa heqb
      refine ⟨fun h => by simp at h, fun β hβ => by simp at hβ, fun f hf hlt => ?_⟩
      simp only [Sum.inr.injEq] at hf; subst hf
      have hbb : b = b' + 1 := IB2 b' heqb
      have hb'Γ : b' + 1 < Γ₀ := hbb ▸ hbα.trans hΓ
      have hgb' : gv b' < gv b := hbb ▸ gv_succ b' hb'Γ
      obtain ⟨-, hfa⟩ := IA3 f' heqa (fs_lt_inr heqa)
      have hY0 : veblen a b' < α := by
        rw [← hv]; exact veblen_lt_veblen_iff_right.2 (hbb ▸ Order.lt_add_one_iff.2 le_rfl)
      have hX0 : veblen a b' + 1 < α := by
        rw [← hv] at hY0 ⊢; exact add_one_lt_veblen ha hY0
      have hgY0 : gv (veblen a b') < gv α :=
        (gv_veblen_le ha (hY0.trans hΓ)).trans_lt (by
          rw [hgα]; exact veblen_lt_veblen_iff_right.2 (gvs_lt_gs hgb'))
      have hgX0 : gv (veblen a b' + 1) < gv α :=
        gv_succ_lt_eps heps hgαpos hgY0 (hX0.trans hΓ)
      have hszX0 : szO (veblen a b' + 1) ≤ szO α := by
        rw [szO_succ _ (hX0.trans hΓ), hszα, hbb, szO_succ b' hb'Γ]
        have := szO_veblen_le (hY0.trans hΓ); omega
      refine ⟨hωα, fun n => ?_⟩
      beta_reduce
      have hx : veblen (f' n) (veblen a b' + 1) < Γ₀ := (hlt n).trans hΓ
      refine ⟨?_, ?_⟩
      · rw [hgα] at hgX0 ⊢
        exact gv_veblen_lt hga hx (hfa n).1 hgX0
      · have h1 := szO_veblen_le hx
        have h2 := (hfa n).2
        have h3 : 2 * szO a + 2 ≤ szO α := by rw [hszα, hbb, szO_succ b' hb'Γ]; omega
        have h6 : 4 * szO a * szO a + 2 * szO α ≤ szO α * szO α := by nlinarith [h3]
        have h7 := Nat.mul_le_mul_left (n + 1) h6
        change szO (veblen (f' n) (veblen a b' + 1)) ≤ _
        nlinarith [h7, h1, h2, hszX0, szO_pos α]
    · rename_i heqa _
      exact absurd (IA1 heqa) ha

theorem fs_tree (α : Ordinal.{0}) (hΓ : α < Γ₀) :
    (fs α = .inl none → α = 0) ∧
    (∀ β, fs α = .inl (some β) → α = β + 1) ∧
    (∀ f, fs α = .inr f → ω ≤ gv α ∧
      ∀ n, gv (f n) < gv α ∧ szO (f n) ≤ (n + 1) * szO α * szO α) := by
  obtain ⟨h1, h2, h3⟩ := fs_tree_aux α hΓ
  exact ⟨h1, h2, fun f hf => h3 f hf (fs_lt_inr hf)⟩

end

end TreeLean
