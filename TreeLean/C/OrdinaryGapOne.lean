import TreeLean.C.OrdinaryResolution
import TreeLean.Proof.GreedyC

/-!
# The canonical diagonal sits one label below TREE

`TREE(n+1) = 1 + W_n(1)`. A weak `n`-label sequence of budget `1` cannot start with the code of
`Θ_n[n]`, because that code is large. The marker method pays for the budget with an extra
label. This file pays for it with cheap trees instead.

A unary chain of labels `c₁, …, c_r` has `r` vertices and value `φ_{c₁}(φ_{c₂}(⋯ φ_{c_r}(0)))`.
Its cost does not depend on the levels `c_i`, while the norm `ts` charges `ℓ` for each level-`ℓ`
symbol. Chains `K, a, b` with `m ≤ a < K` and `1 ≤ b ≤ m` all have values above every term of
norm `≤ 3K+5` below `Θ_{K+1}` once `4m ≥ K+7`. There are `(K−m)·m` of them, enough to pay
for the whole budget of the descent simulating `f_{Θ_n}(n)`. The descent itself is coded by `E2` of `Proof/Code2.lean`, at
one vertex per norm unit, and the chains are read by the same valuation `v2`. With `m = ⌊K/2⌋`
there are about `K²/4` chains, so for every `n ≥ 2151`, `f_{Θ_n}(n) < TREE(n+1)` along the
canonical fundamental sequences.
-/

open Ordinal

namespace TreeLean.GapOne

open VT OrdinaryDiagonal

noncomputable section

/-! ## Unary chains and their values -/

/-- The compressed code of a unary chain of Veblen terms. -/
def cc (K : ℕ) : VT → T (Fin (K + 1))
  | VT.phi c [] VT.zero => T.node (lab1 K c) []
  | VT.phi c [] γ => T.node (lab1 K c) [cc K γ]
  | _ => T.node 0 []

/-- `φ_c(γ)` with no further arguments. -/
abbrev ph (c : ℕ) (γ : VT) : VT := VT.phi c [] γ

theorem repr_ph (c : ℕ) (γ : VT) : (ph c γ).repr = levelBase c γ.repr := by
  rw [repr_phi]; rfl

theorem ex_ph {c : ℕ} (hc : c ≠ 0) (γ : VT) :
    ex (ph c γ) = [Phi (levelBase c) [] (S (ex γ))] := by
  rw [ex_phi, if_neg (fun h => hc h.1)]
  simp [psum]

theorem phiVal_single (g : Ordinal.{0} → Ordinal.{0}) (x : Ordinal.{0}) :
    phiVal g [x] = Phi g [] x := by
  simp [phiVal, sortDesc]

theorem phiVal_nil (g : Ordinal.{0} → Ordinal.{0}) : phiVal g [] = Phi g [] 0 := by
  simp [phiVal, sortDesc]

/-! ## The terms -/

theorem lb_pos (ℓ : ℕ) (x : Ordinal.{0}) : 0 < levelBase ℓ x :=
  (nf_levelBase ℓ).2.trans_le ((nf_levelBase ℓ).1.strictMono.monotone zero_le)

theorem lb_lt {ℓ : ℕ} {x y : Ordinal.{0}} (h : x < y) : levelBase ℓ x < levelBase ℓ y :=
  (nf_levelBase ℓ).1.strictMono h

theorem lb_le {ℓ : ℕ} {x y : Ordinal.{0}} (h : x ≤ y) : levelBase ℓ x ≤ levelBase ℓ y :=
  (nf_levelBase ℓ).1.strictMono.monotone h

/-- A lower level cannot reach a value of a higher level. -/
theorem lb_cross {ℓ c : ℕ} (h : ℓ < c) {x y : Ordinal.{0}} (hx : x < levelBase c y) :
    levelBase ℓ x < levelBase c y := by
  have hfix : levelBase ℓ (levelBase c y) = levelBase c y := lift_fix_of_lt h y 0
  calc levelBase ℓ x < levelBase ℓ (levelBase c y) := lb_lt hx
    _ = _ := hfix

theorem lb_self {b a : ℕ} (h : b ≤ a) : levelBase b 0 < levelBase a (levelBase b 0) :=
  (levelBase_mono_level h 0).trans_lt (lb_lt (lb_pos b 0))

theorem NF_ph {c : ℕ} {γ : VT} : NF (ph c γ) ↔ NF γ ∧ γ.repr < levelBase c γ.repr := by
  rw [NF_phi_iff, repr_ph]; simp

/-- `Θ_b = φ_b(0)`. -/
abbrev th (b : ℕ) : VT := ph b VT.zero

theorem repr_th (b : ℕ) : (th b).repr = levelBase b 0 := by rw [repr_ph, repr_zero]

theorem NF_th (b : ℕ) : NF (th b) := NF_ph.2 ⟨NF_zero, by rw [repr_zero]; exact lb_pos _ _⟩

theorem NF_ph_th {b a : ℕ} (h : b ≤ a) : NF (ph a (th b)) :=
  NF_ph.2 ⟨NF_th b, by rw [repr_th]; exact lb_self h⟩

theorem inner_lt {a b K : ℕ} (ha : a < K) (hb : b < K) :
    levelBase a (levelBase b 0) < levelBase K 0 :=
  lb_cross ha (lb_cross hb (lb_pos K 0))

/-- The filler `φ_K(φ_a(Θ_b))`. -/
abbrev wf (K a b : ℕ) : VT := ph K (ph a (th b))

theorem repr_wf (K a b : ℕ) : (wf K a b).repr = levelBase K (levelBase a (levelBase b 0)) := by
  rw [repr_ph, repr_ph, repr_th]

theorem NF_wf {K a b : ℕ} (hba : b ≤ a) (ha : a < K) : NF (wf K a b) := by
  refine NF_ph.2 ⟨NF_ph_th hba, ?_⟩
  rw [repr_ph, repr_th]
  exact (inner_lt ha (hba.trans_lt ha)).trans_le (lb_le zero_le)

/-- The opening tree's term `φ_K(Θ_K)`. -/
abbrev w0 (K : ℕ) : VT := ph K (th K)

theorem NF_w0 (K : ℕ) : NF (w0 K) := NF_ph_th le_rfl

theorem wf_lt_w0 {K a b : ℕ} (hba : b ≤ a) (ha : a < K) : (wf K a b).repr < (w0 K).repr := by
  rw [repr_wf, repr_ph, repr_th]
  exact lb_lt (inner_lt ha (hba.trans_lt ha))

theorem floor_le_wf {K m a b : ℕ} (hma : m ≤ a) :
    levelBase K (levelBase m 0) ≤ (wf K a b).repr := by
  rw [repr_wf]
  exact lb_le ((levelBase_mono_level hma 0).trans (lb_le zero_le))

/-! ## Terms of small norm below `Θ_{K+1}` -/

theorem two_le_ts {t : VT} (ht : NF t) (h0 : t ≠ VT.zero) : 2 ≤ ts t := by
  cases t with
  | zero => exact absurd rfl h0
  | add p r =>
    obtain ⟨hp, -⟩ := (NF_add_iff p r).1 ht
    rw [ts_add]
    cases p with
    | phi ℓ A γ =>
      rw [ts_phi]
      have : 2 * 1 ≤ (A.length + 2) * (1 + ℓ + (A.map ts).sum + ts γ) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    | _ => simp [VT.isPhi] at hp
  | phi ℓ A γ =>
    rw [ts_phi]
    have : 2 * 1 ≤ (A.length + 2) * (1 + ℓ + (A.map ts).sum + ts γ) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

theorem two_maxLev_le : ∀ t : VT, 2 * maxLev t ≤ ts t := by
  intro t
  induction t using VT.ind with
  | hz => simp [maxLev, ts]
  | ha p r ihp ihr => rw [maxLev, ts_add]; omega
  | hp ℓ args γ iha ihγ =>
    have hsum : ∀ L : List VT, (∀ a ∈ L, 2 * maxLev a ≤ ts a) →
        2 * (L.map maxLev).sum ≤ (L.map ts).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons a L ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := hL a (by simp)
        have h2 := ih (fun b hb => hL b (by simp [hb]))
        omega
    have := hsum args iha
    rw [maxLev, ts_phi]
    have : 2 * (1 + ℓ + (args.map ts).sum + ts γ) ≤
        (args.length + 2) * (1 + ℓ + (args.map ts).sum + ts γ) := Nat.mul_le_mul_right _ (by omega)
    omega

/-- **Small norm, small value.** A normal form below `Θ_{K+1}` of norm at most `3K+5` lies below
`φ_K(Θ_m)` once `K+7 ≤ 4m`. -/
theorem small_lt (K m : ℕ) (hK : 1 ≤ K) (hm : K + 7 ≤ 4 * m) :
    ∀ t : VT, NF t → levOK K t = true → ts t ≤ 3 * K + 5 → t.repr < (ph K (th m)).repr := by
  obtain ⟨J, rfl⟩ : ∃ J, K = J + 1 := ⟨K - 1, by omega⟩
  have hE : ω ^ (ph (J+1) (th m)).repr = (ph (J+1) (th m)).repr := by
    rw [repr_ph]; exact levelBase_eps J _
  intro t
  induction t using VT.ind with
  | hz => intro _ _ _; rw [repr_zero, repr_ph]; exact lb_pos _ _
  | ha p r ihp ihr =>
    intro ht hok hts
    obtain ⟨-, hp, hr, -, -⟩ := (NF_add_iff p r).1 ht
    obtain ⟨hokp, hokr⟩ := (levOK_add_iff (K := J+1) p r).1 hok
    rw [ts_add] at hts
    have h1 := ihp hp hokp (by omega)
    have h2 := ihr hr hokr (by omega)
    rw [repr_add, ← hE]
    rw [← hE] at h1 h2
    exact isPrincipal_add_omega0_opow _ h1 h2
  | hp ℓ args γ iha ihγ =>
    intro ht hok hts
    obtain ⟨hargs, hγ, -, hhead⟩ := (NF_phi_iff ℓ args γ).1 ht
    obtain ⟨hℓ, hoka, hokγ⟩ := (levOK_phi_iff (K := J+1) ℓ args γ).1 hok
    rw [ts_phi] at hts
    have hbig : 1 + ℓ + (args.map ts).sum + ts γ ≤
        (args.length + 2) * (1 + ℓ + (args.map ts).sum + ts γ) := Nat.le_mul_of_pos_left _ (by omega)
    have hsa : ∀ a ∈ args, ts a ≤ (args.map ts).sum := fun a ha =>
      List.le_sum_of_mem (List.mem_map_of_mem ha)
    rcases Nat.lt_or_ge ℓ (J+1) with hlt | hge
    · exact repr_lt_cross hlt args γ [] (th m)
        (fun x hx => iha x hx (hargs x hx).1 (hoka x hx) (by have := hsa x hx; omega))
        (ihγ hγ hokγ (by omega))
    · obtain rfl : ℓ = J + 1 := le_antisymm hℓ hge
      cases args with
      | cons a A =>
        exfalso
        have ha0 : a ≠ VT.zero := fun h => hhead (by simp [h])
        have h2 := two_le_ts (hargs a (by simp)).1 ha0
        have h3 := hsa a (by simp)
        have : 3 * (1 + (J+1) + ((a :: A).map ts).sum + ts γ) ≤
            ((a :: A).length + 2) * (1 + (J+1) + ((a :: A).map ts).sum + ts γ) :=
          Nat.mul_le_mul_right _ (by simp)
        omega
      | nil =>
        simp only [List.length_nil, List.map_nil, List.sum_nil] at hts
        have hml := two_maxLev_le γ
        have hlev : γ.repr < levelBase m 0 :=
          (repr_lt_of_levOK (maxLev γ) γ hγ (levOK_maxLev γ)).trans_le
            (levelBase_mono_level (by omega) 0)
        show (ph (J+1) γ).repr < _
        rw [repr_ph, repr_ph, repr_th]
        exact lb_lt hlev


theorem Mt_two_le (J m : ℕ) {t : VT} (ht : t.repr < (ph (J+1) (th m)).repr) :
    (Mt t).repr * 2 ≤ (ph (J+1) (th m)).repr := by
  set L := (ph (J+1) (th m)).repr with hLdef
  have hL : ω ^ L = L := by rw [hLdef, repr_ph]; exact levelBase_eps J _
  have hpos : 0 < L := by rw [← hL]; exact opow_pos _ omega0_pos
  have hωL : ω ≤ L := by rw [← hL]; exact left_le_opow _ hpos
  have h3 : (3 : Ordinal.{0}) < L := (natCast_lt_omega0 3).trans_le hωL
  have hprin : ∀ a b, a < L → b < L → a + b < L := fun a b ha hb => by
    rw [← hL] at ha hb ⊢; exact isPrincipal_add_omega0_opow L ha hb
  have h1 : (Mt t).repr < L := by
    rw [repr_Mt, ← hL]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 (hprin _ _ h3 ht)
  rw [← le_two_mul]
  exact (hprin _ _ h1 h1).le

/-! ## Sizes and values of the chain codes -/

theorem size_cc_w0 (K : ℕ) : (cc K (w0 K)).size = 2 := by
  simp [w0, th, ph, cc, T.size, T.sizeL]

theorem size_cc_wf (K a b : ℕ) : (cc K (wf K a b)).size = 3 := by
  simp [wf, th, ph, cc, T.size, T.sizeL]

/-! ## Assembling the weak sequence -/

/-! ## Chain values under the valuation `v2` -/

theorem X2_cc_leaf (K : ℕ) {c : ℕ} (hc : c ≠ 0) (hcK : c ≤ K) :
    X2 K (cc K (ph c VT.zero)) = ex (ph c VT.zero) := by
  rw [cc, X2_node, ex_ph hc, lab1_val K hcK]
  simp [step2, hc, phiVal_nil, ex_zero]

theorem X2_cc_cons (K : ℕ) {c : ℕ} (hc : c ≠ 0) (hcK : c ≤ K) {γ : VT} (hγ : γ ≠ VT.zero)
    (ih : X2 K (cc K γ) = ex γ) : X2 K (cc K (ph c γ)) = ex (ph c γ) := by
  have : cc K (ph c γ) = T.node (lab1 K c) [cc K γ] := by
    cases γ with
    | zero => exact absurd rfl hγ
    | add p r => rfl
    | phi d A δ => rfl
  rw [this, X2_node, ex_ph hc, lab1_val K hcK]
  simp [step2, hc, phiVal_single, ih]

theorem v2_cc_w0 (K : ℕ) (hK : 1 ≤ K) : v2 K (cc K (w0 K)) = wv (w0 K) := by
  rw [v2, X2_cc_cons K (by omega) le_rfl (by simp [th, ph]) (X2_cc_leaf K (by omega) le_rfl), wv]

theorem v2_cc_wf (K a b : ℕ) (hK : 1 ≤ K) (ha : 1 ≤ a) (haK : a ≤ K) (hb : 1 ≤ b) (hbK : b ≤ K) :
    v2 K (cc K (wf K a b)) = wv (wf K a b) := by
  rw [v2, X2_cc_cons K (by omega) le_rfl (by simp [th, ph])
    (X2_cc_cons K (by omega) haK (by simp [th, ph]) (X2_cc_leaf K (by omega) hbK)), wv]

theorem badWL_of_values2 (K : ℕ) (trees : List (T (Fin (K + 1)))) (terms : List VT)
    (hrel : List.Forall₂ (fun s u => v2 K s = wv u) trees terms)
    (hnf : ∀ u ∈ terms, NF u) (hdec : terms.Pairwise (fun x y => y.repr < x.repr))
    (hsize : ∀ i (h : i < trees.length), (trees[i]).size ≤ i + 1 + 1) : BadWL 1 trees := by
  have hlen := hrel.length_eq
  have hget : ∀ i (h₁ : i < trees.length) (h₂ : i < terms.length),
      v2 K trees[i] = wv terms[i] := fun i h₁ h₂ => hrel.get h₁ h₂
  refine ⟨hsize, fun i j hj hij => ?_⟩
  apply not_emb_of_v2_lt K
  have hj' : j < terms.length := hlen ▸ hj
  have hi' : i < terms.length := hlen ▸ (hij.trans hj)
  rw [hget j hj hj', hget i (hij.trans hj) hi']
  exact wv_strictMono_NF (hnf _ (List.getElem_mem _)) (hnf _ (List.getElem_mem _))
    (List.pairwise_iff_getElem.1 hdec i j hi' hj' hij)

/-- The budget of the descent fits into `(K - ⌊K/2⌋)·⌊K/2⌋ + 2` fillers from `K = 2150` on. -/
theorem budget_count2 {K : ℕ} (hK : 2150 ≤ K) :
    ρ7 (3 * K + 5) + (K + 1) / 8 ≤ (K - K / 2) * (K / 2) + 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = K / 2 := ⟨_, rfl⟩
  rw [← hm]
  have hK2 : K = 2 * m + K % 2 := by omega
  have hr : K % 2 < 2 := Nat.mod_lt _ (by omega)
  have hprod : m * m ≤ (K - m) * m := Nat.mul_le_mul_right _ (by omega)
  have hm0 : 1075 ≤ m := by omega
  have hsq : 1075 * m ≤ m * m := Nat.mul_le_mul_right _ hm0
  unfold ρ7
  rw [show 3 * K + 5 + 3 = 3 * K + 8 by omega]
  by_cases hsmall : K ≤ 2727
  · have hlog : Nat.log 2 (3 * K + 8) < 13 :=
      Nat.log_lt_of_lt_pow (by omega) (by norm_num; omega)
    omega
  · have hlog := log_lin (3 * K + 5)
    rw [show 3 * K + 5 + 3 = 3 * K + 8 by omega] at hlog
    have hm1 : 1363 ≤ m := by omega
    have hsq' : 1363 * m ≤ m * m := Nat.mul_le_mul_right _ hm1
    omega

theorem wf_inj {K a b a' b' : ℕ} (h : wf K a b = wf K a' b') : a = a' ∧ b = b' := by
  simpa [wf, ph, th] using h

/-- A controlled descent below the unary-chain values fits behind a monochromatic
two-vertex chain at offset one. The returned tail is at least as long as the descent. -/
theorem monochrome_chain_of_descent {K m X : ℕ} (hm : 1 ≤ m) (hmK : m < K)
    {l : List VT} (hl : CtrlDescC 7 X l)
    (hbelow : ∀ u ∈ l, u.repr < (ph K (th m)).repr) (hcount : X ≤ (K-m)*m+2) :
    ∃ tail : List (T (Fin (K+1))),
      BadWL 1 (T.node (lab1 K K) [T.leaf (lab1 K K)] :: tail) ∧ l.length ≤ tail.length := by
  have hE : (ph K (th m)).repr < levelBase (K+1) 0 := by
    rw [repr_ph, repr_th]; exact lb_cross (by omega) (lb_cross (by omega) (lb_pos _ _))
  -- the fillers
  let Ps : List (ℕ × ℕ) := (List.range' m (K - m)) ×ˢ (List.range' 1 m)
  let le : ℕ × ℕ → ℕ × ℕ → Bool := fun p q => decide ((wf K q.1 q.2).repr ≤ (wf K p.1 p.2).repr)
  let Qs := Ps.mergeSort le
  have hQperm : Qs.Perm Ps := List.mergeSort_perm _ _
  have hmemQ : ∀ p ∈ Qs, m ≤ p.1 ∧ p.1 < K ∧ 1 ≤ p.2 ∧ p.2 ≤ m := by
    intro p hp
    obtain ⟨h1, h2⟩ := List.mem_product.1 (hQperm.subset hp)
    have h1 := List.mem_range'_1.1 h1
    have h2 := List.mem_range'_1.1 h2
    omega
  have hQlen : Qs.length = (K - m) * m := by
    rw [hQperm.length_eq]; simp [Ps, List.length_product]
  have hsorted : Qs.Pairwise (fun p q => le p q = true) :=
    List.pairwise_mergeSort (fun a b c hab hbc => by
        simp only [le, decide_eq_true_eq] at *; exact hbc.trans hab)
      (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) Ps
  have hnodup : Qs.Nodup := hQperm.nodup_iff.2 ((List.nodup_range' ..).product (List.nodup_range' ..))
  have hNFQ : ∀ p ∈ Qs, NF (wf K p.1 p.2) := fun p hp => by
    have := hmemQ p hp; exact NF_wf (by omega) (by omega)
  have hdecQ : Qs.Pairwise (fun p q => (wf K q.1 q.2).repr < (wf K p.1 p.2).repr) := by
    refine (hsorted.and hnodup).imp_of_mem ?_
    intro p q hp hq ⟨hle, hne⟩
    simp only [le, decide_eq_true_eq] at hle
    refine hle.lt_of_ne fun heq => hne ?_
    obtain ⟨h1, h2⟩ := wf_inj (NF_unique (hNFQ q hq) (hNFQ p hp) heq)
    exact (Prod.ext h1 h2).symm
  -- the sequence
  let A : List VT := w0 K :: Qs.map (fun p => wf K p.1 p.2)
  let trees := A.map (cc K) ++ l.map (E2 K)
  let terms := A ++ l
  have hlmem : ∀ u ∈ l, NF u ∧ u.repr < (ph K (th m)).repr := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ⟨(hl.1 i hi).1, hbelow _ hu⟩
  have hrel : List.Forall₂ (fun s u => v2 K s = wv u) trees terms := by
    refine List.rel_append ?_ ?_
    · refine List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun x hx => ?_)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact v2_cc_w0 K (by omega)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        have := hmemQ p hp
        exact v2_cc_wf K p.1 p.2 (by omega) (by omega) (by omega) (by omega) (by omega)
    · refine List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun u hu => ?_)
      obtain ⟨hu1, hu2⟩ := hlmem u hu
      exact v2_E2 K u hu1 (levOK_of_repr_lt K u hu1 (hu2.trans hE))
  have hnf : ∀ u ∈ terms, NF u := by
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact NF_w0 K
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
        exact hNFQ p hp
    · exact (hlmem u hu).1
  have hEw0 : (ph K (th m)).repr ≤ (w0 K).repr := by
    rw [repr_ph, repr_th, repr_ph, repr_th]; exact lb_le (levelBase_mono_level (by omega) 0)
  have hdec : terms.Pairwise (fun x y => y.repr < x.repr) := by
    refine List.pairwise_append.2 ⟨List.pairwise_cons.2 ⟨?_, List.pairwise_map.2 hdecQ⟩, ?_, ?_⟩
    · intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      have := hmemQ p hp
      exact wf_lt_w0 (by omega) this.2.1
    · exact List.pairwise_iff_getElem.2 fun i j hi hj hij => hl.2 i j hij hj
    · intro x hx y hy
      have hy' := (hlmem y hy).2
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hy'.trans_le hEw0
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        have := hmemQ p hp
        refine hy'.trans_le ?_
        rw [repr_ph, repr_th]
        exact floor_le_wf this.1
  have hAlen : (A.map (cc K)).length = 1 + (K - m) * m := by
    simp [A, hQlen]; omega
  have hsize : ∀ i (h : i < trees.length), (trees[i]).size ≤ i + 1 + 1 := by
    intro i hi
    by_cases hiA : i < (A.map (cc K)).length
    · rw [List.getElem_append_left hiA, List.getElem_map]
      cases i with
      | zero => simp [A, size_cc_w0]
      | succ i =>
        simp only [A, List.getElem_cons_succ, List.getElem_map, size_cc_wf]
        omega
    · rw [List.getElem_append_right (by omega), List.getElem_map]
      have hj : i - (A.map (cc K)).length < l.length := by
        simp only [trees, List.length_append, List.length_map] at hi hiA ⊢; omega
      have h1 := size_E2_le K l[i - (A.map (cc K)).length]
      have h2 := (hl.1 _ hj).2
      have h3 : 7 * ((i - (A.map (cc K)).length) / 7) ≤ i - (A.map (cc K)).length :=
        Nat.mul_div_le _ _
      omega
  have hbad := badWL_of_values2 K trees terms hrel hnf hdec hsize
  let tail := Qs.map (fun p => cc K (wf K p.1 p.2)) ++ l.map (E2 K)
  refine ⟨tail, ?_, ?_⟩
  · simpa [trees, A, tail, w0, th, ph, cc, List.map_map, Function.comp_def] using hbad
  · simp [tail]

/-- **Gap one for the canonical diagonal.** With `K+1` labels, `f_{Θ_{K+1}}(K+1) < TREE(K+2)`
along the canonical sequences, for every `K ≥ 2150`. -/
theorem canonical_lt_treeNumber_succ {K : ℕ} (hK : 2150 ≤ K) :
    fghS canFS (levelIndex (K+1)) (K+1) < treeNumber (K+2) := by
  obtain ⟨J, rfl⟩ : ∃ J, K = J + 1 := ⟨K - 1, by omega⟩
  have hpos : 0 < (levelIndex (J+1+1)).repr := by rw [levelIndex_repr]; exact (nf_levelBase _).2
  obtain ⟨htNF, hnorm, hlt, -⟩ := canFS_spec hpos (J+1+1)
  rw [fghS_lim canFS (by rfl : (levelIndex (J+1+1)).isZ = false)
    (by rfl : (levelIndex (J+1+1)).lastS.isOne = false) (J+1+1) hlt]
  obtain ⟨t, htdef⟩ : ∃ t, t = canFS (levelIndex (J+1+1)) (J+1+1) := ⟨_, rfl⟩
  rw [← htdef] at htNF hnorm hlt ⊢
  have hts : ts t ≤ 3 * (J+1) + 5 := by rw [levelIndex_norm] at hnorm; omega
  have htΘ : t.repr < levelBase (J+1+1) 0 := by rwa [levelIndex_repr] at hlt
  have hok := levOK_of_repr_lt (J+1) t htNF htΘ
  obtain ⟨m, hmdef⟩ : ∃ m, m = (J+1)/2 := ⟨_, rfl⟩
  have hsmall := small_lt (J+1) m (by omega) (by omega) t htNF hok hts
  have hβ := Mt_two_le J m hsmall
  obtain ⟨X, hXdef⟩ : ∃ X, X = ρ7 (ts t) + (J+1+1)/8 := ⟨_, rfl⟩
  have hf := hardy7 canFS admissible_canFS t htNF (J+1+1) X (by omega)
  obtain ⟨⟨l, hl, hlb, hllen⟩, -⟩ := Gc_eq_max 7 X ((Mt t).repr * 2)
  have hcount : X ≤ ((J+1) - m) * m + 2 := by
    have h1 := ρ7_mono hts
    have h2 := budget_count2 (K := J+1) (by omega)
    rw [← hmdef] at h2
    omega
  obtain ⟨tail, hbad, hlen⟩ := monochrome_chain_of_descent (K := J+1) (by omega : 1 ≤ m)
    (by omega) hl (fun u hu => (hlb u hu).trans_le hβ) hcount
  obtain ⟨zs, hz, hzs⟩ := (C.treege_succ_iff (J+1+1) _).2 ⟨_, hbad, rfl⟩
  have hmax := (treeNumber_spec (J+1+1+1)).2 zs hz
  simp only [List.length_cons] at hzs
  change _ < treeNumber (J+1+1+1)
  omega

end

/-- **The canonical diagonal sits strictly below `TREE(n+1)`** for every `n ≥ 2151`. -/
theorem canonicalDiagonal_lt_treeNumber_succ {n : ℕ} (hn : 2151 ≤ n) :
    canonicalDiagonal n < treeNumber (n+1) := by
  obtain ⟨K, rfl⟩ : ∃ K, n = K + 1 := ⟨n - 1, by omega⟩
  exact canonical_lt_treeNumber_succ (by omega)

/-- So `f_{Θ_n}(n) ≥ TREE(n+1)` fails from `n = 2151` on, for the canonical sequences. -/
theorem not_treeNumber_succ_le_canonical {n : ℕ} (hn : 2151 ≤ n) :
    ¬ treeNumber (n+1) ≤ canonicalDiagonal n :=
  (canonicalDiagonal_lt_treeNumber_succ hn).not_ge

end TreeLean.GapOne
