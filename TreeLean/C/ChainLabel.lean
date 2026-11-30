import TreeLean.Spec.Chain
import TreeLean.C.FiniteLabelComparison

/-!
# B1: `k` labels ordered as a chain

The labels `0 < 1 < ⋯ < k-1` may now increase along an embedding (`T.EmbR chainLe`). An
embedding for Friedman's antichain labels is one for the chain, so the chain admits no longer
bad sequences (`badWL_of_chain`). For the lower bound the coding `E1` of `Proof/Code1.lean`
is kept unchanged and only the valuation is modified: a vertex of label `a ≥ 1` takes the
maximum of the Veblen value of its children and their natural sum, as label-`0` Veblen
vertices already do. The valuation is then monotone when a label increases (`v1c_mono`), and
on codes the guard is inactive, so it agrees with the old one (`v1c_E1`).

Result (`chain_sandwich`): for every `k ≥ 1` the maximal length for the chain lies between
`H_{Θ_k}(⌊N/7⌋)` and the maximal length for the antichain, hence below the same Hardy bound.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

theorem levelBase_le_of_level_le {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') (x : Ordinal.{0}) :
    levelBase ℓ x ≤ levelBase ℓ' x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d IH => exact (IH (Nat.le_add_right _ _)).trans (levelBase_le_succ _ x)

/-! ## The guarded valuation -/

/-- One step of the guarded valuation: as `step1`, but a label `a ≥ 1` is guarded by the
natural sum of its children. -/
def step1c (a : ℕ) (Ls : List (List Ordinal.{0})) : List Ordinal.{0} :=
  if a = 0 then step1 0 Ls
  else if S Ls.flatten ≤ phiVal (levelBase a) (Ls.map S) then [phiVal (levelBase a) (Ls.map S)]
  else Ls.flatten

theorem step1c_zero (Ls : List (List Ordinal.{0})) : step1c 0 Ls = step1 0 Ls := by
  unfold step1c; rw [if_pos rfl]

theorem S_phiVal_single {a : ℕ} (ha : a ≠ 0) (Ls : List (List Ordinal.{0})) :
    S [phiVal (levelBase a) (Ls.map S)] = phiVal (levelBase a) (Ls.map S) := by
  have h := S_step1_pos ha Ls
  unfold step1 at h
  rwa [if_neg ha] at h

theorem S_step1c_pos {a : ℕ} (ha : a ≠ 0) (Ls : List (List Ordinal.{0})) :
    S (step1c a Ls) = max (S Ls.flatten) (phiVal (levelBase a) (Ls.map S)) := by
  unfold step1c
  rw [if_neg ha]
  split_ifs with hg
  · rw [S_phiVal_single ha, max_eq_right hg]
  · rw [max_eq_left (not_le.1 hg).le]

theorem step1c_eq_step1 {a : ℕ} (ha : a ≠ 0) {Ls : List (List Ordinal.{0})}
    (hg : S Ls.flatten ≤ phiVal (levelBase a) (Ls.map S)) : step1c a Ls = step1 a Ls := by
  unfold step1c step1; rw [if_neg ha, if_neg ha, if_pos hg]

theorem S_step1c_le (a : ℕ) (Ls : List (List Ordinal.{0})) :
    S (step1c a Ls) ≤ max (S Ls.flatten) (phiVal (levelBase a) (Ls.map S)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [step1c_zero, S_step1_zero]
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  · rw [S_step1c_pos ha.ne']

theorem flat_le_S_step1c (a : ℕ) (Ls : List (List Ordinal.{0})) :
    S Ls.flatten ≤ S (step1c a Ls) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [step1c_zero, S_step1_zero]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · rw [S_step1c_pos ha.ne']; exact le_max_left _ _

variable (K : ℕ)

mutual
  /-- The guarded exponent list of a tree. -/
  def X1c : T (Fin (K + 1)) → List Ordinal.{0}
    | .node a ts => step1c a.val (X1cL ts)
  def X1cL : List (T (Fin (K + 1))) → List (List Ordinal.{0})
    | [] => []
    | t :: ts => X1c t :: X1cL ts
end

theorem X1cL_eq_map (ts : List (T (Fin (K + 1)))) : X1cL K ts = ts.map (X1c K) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [X1cL, ih]

theorem X1c_node (a : Fin (K + 1)) (ts : List (T (Fin (K + 1)))) :
    X1c K (T.node a ts) = step1c a.val (ts.map (X1c K)) := by
  rw [X1c, X1cL_eq_map]

/-- **The guarded valuation.** -/
def v1c (t : T (Fin (K + 1))) : Ordinal.{0} := S (X1c K t)

theorem v1c_node (a : Fin (K + 1)) (ts : List (T (Fin (K + 1)))) :
    v1c K (T.node a ts) = S (step1c a.val (ts.map (X1c K))) := by
  rw [v1c, X1c_node]

theorem map_S_X1c (ts : List (T (Fin (K + 1)))) : (ts.map (X1c K)).map S = ts.map (v1c K) := by
  rw [List.map_map]; rfl

theorem v1c_child_le (b : Fin (K + 1)) {c : T (Fin (K + 1))} {ts : List (T (Fin (K + 1)))}
    (hc : c ∈ ts) : v1c K c ≤ v1c K (T.node b ts) := by
  rw [v1c_node]
  exact (S_le_flatten (List.mem_map_of_mem hc)).trans (flat_le_S_step1c _ _)

/-- **Monotonicity for the chain.** Embeddable trees have non-decreasing values, even when a
label increases. -/
theorem v1c_mono {s t : T (Fin (K + 1))} (e : T.EmbR chainLe s t) : v1c K s ≤ v1c K t := by
  induction e with
  | @sub s b ts t hm _ ih => exact ih.trans (v1c_child_le K b hm)
  | root a b ss ts f hab hf _ ih =>
    have hab' : a.val ≤ b.val := hab
    rw [v1c_node, v1c_node]
    have hflat : S (ss.map (X1c K)).flatten ≤ S (ts.map (X1c K)).flatten :=
      S_flatten_inj (X1c K) (X1c K) ss ts f hf ih
    have hphi : ∀ g, Nf g →
        phiVal g ((ss.map (X1c K)).map S) ≤ phiVal g ((ts.map (X1c K)).map S) :=
      fun g hg => by
        rw [map_S_X1c, map_S_X1c]
        exact phiVal_mono_inj hg _ _ ss ts f hf ih
    have hlen : ss.length ≤ ts.length := by
      simpa using Fintype.card_le_of_injective f hf
    rcases Nat.eq_zero_or_pos b.val with hb | hb
    · have ha : a.val = 0 := by omega
      rw [ha, hb, step1c_zero, step1c_zero, S_step1_zero, S_step1_zero]
      simp only [List.length_map]
      by_cases h3 : 3 ≤ ss.length
      · rw [if_pos h3, if_pos (h3.trans hlen)]
        exact max_le_max hflat (hphi _ (nf_levelBase 0))
      · rw [if_neg h3]
        split_ifs
        · exact hflat.trans (le_max_left _ _)
        · exact hflat
    · rw [S_step1c_pos hb.ne']
      refine (S_step1c_le a.val _).trans (max_le_max hflat ?_)
      refine (hphi _ (nf_levelBase _)).trans ?_
      unfold phiVal
      exact Phi_mono_base _ (nf_levelBase _) (nf_levelBase _) (levelBase_le_of_level_le hab') _

theorem not_embR_of_v1c_lt {s t : T (Fin (K + 1))} (h : v1c K t < v1c K s) :
    ¬ T.EmbR chainLe s t :=
  fun e => absurd (v1c_mono K e) (not_le.2 h)

/-! ## On codes the guard is inactive -/

/-- The two valuations agree at a tree. -/
def Agree (u : T (Fin (K + 1))) : Prop := X1c K u = X1 K u

theorem agree_zero {ts : List (T (Fin (K + 1)))} (h : ∀ c ∈ ts, Agree K c) :
    Agree K (T.node 0 ts) := by
  unfold Agree
  rw [X1c_node, X1_node, List.map_congr_left h, Fin.val_zero, step1c_zero]

theorem agree_leaf : Agree K (leaf1 K) := agree_zero K (by simp)

theorem agree_W1 {c : T (Fin (K + 1))} (h : Agree K c) : Agree K (W1 K c) := by
  apply agree_zero K
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl
  · exact agree_leaf K
  · exact agree_leaf K
  · exact h

theorem agree_sumC : ∀ ws : List (T (Fin (K + 1))), (∀ w ∈ ws, Agree K w) → Agree K (sumC K ws)
  | [], _ => by rw [sumC]; exact agree_leaf K
  | w :: ws, h => by
    rw [sumC]
    apply agree_zero K
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact h u (List.mem_cons_self ..)
    · exact agree_sumC ws (fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem agree_SW {L : List (T (Fin (K + 1)))} (h : ∀ c ∈ L, Agree K c) : Agree K (SW K L) := by
  apply agree_sumC K
  intro w hw
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
  exact agree_W1 K (h c hc)

theorem agree_pn1 : ∀ (acc : List (T (Fin (K + 1)))) (Ls : List (List (T (Fin (K + 1))))),
    (∀ c ∈ acc, Agree K c) → (∀ C ∈ Ls, ∀ c ∈ C, Agree K c) → ∀ u ∈ pn1 K acc Ls, Agree K u
  | _, [], _, _, u, hu => by simp [pn1] at hu
  | acc, C :: rest, hacc, hLs, u, hu => by
    have hC : ∀ c ∈ acc ++ C, Agree K c := by
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact hacc c hc
      · exact hLs C (List.mem_cons_self ..) c hc
    rw [pn1, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact agree_SW K hC
    · exact agree_pn1 (acc ++ C) rest hC (fun C' hC' => hLs C' (List.mem_cons_of_mem _ hC')) u hu

theorem cl1_agree : ∀ t : VT, NF t → levOK K t = true → ∀ u ∈ cl1 K t, Agree K u := by
  intro t
  induction t using VT.ind with
  | hz => intro _ _ u hu; rw [cl1_zero] at hu; simp at hu
  | ha p r ihp ihr =>
    intro hnf h u hu
    obtain ⟨-, hp, hr, -⟩ := (NF_add_iff p r).1 hnf
    simp only [levOK, Bool.and_eq_true] at h
    rw [cl1_add] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ihp hp h.1 u hu
    · exact ihr hr h.2 u hu
  | hp ℓ args γ iha ihγ =>
    intro hnf h u hu
    have hval := cl1_val K (VT.phi ℓ args γ) hnf h
    have hnf' := (NF_phi_iff ℓ args γ).1 hnf
    simp only [levOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map,
      id_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
    obtain ⟨⟨hℓ, hargs⟩, hγ⟩ := h
    have hagγ : ∀ c ∈ cl1 K γ, Agree K c := ihγ hnf'.2.1 hγ
    have hagA : ∀ C ∈ args.map (cl1 K), ∀ c ∈ C, Agree K c := by
      intro C hC c hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hC
      exact iha a ha (hnf'.1 a ha).1 (hargs a ha) c hc
    have hagF : ∀ c ∈ (args.map (cl1 K)).flatten ++ cl1 K γ, Agree K c := by
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨C, hC, hcC⟩ := List.mem_flatten.1 hc
        exact hagA C hC c hcC
      · exact hagγ c hc
    rw [cl1_phi] at hu hval
    rw [ex_phi] at hval
    split_ifs at hu hval with hc
    · rw [List.mem_singleton] at hu
      subst hu
      exact agree_SW K hagγ
    · rw [List.mem_singleton] at hu
      subst hu
      set ch := pad1 K ℓ ++ pn1 K [] (args.map (cl1 K)) ++
        [SW K ((args.map (cl1 K)).flatten ++ cl1 K γ)] with hch
      have hagch : ∀ c ∈ ch, Agree K c := by
        intro c hc'
        rcases List.mem_append.1 hc' with hc' | hc'
        · rcases List.mem_append.1 hc' with hc' | hc'
          · unfold pad1 at hc'
            split_ifs at hc'
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
              rcases hc' with rfl | rfl <;> exact agree_leaf K
            · simp at hc'
          · exact agree_pn1 K [] _ (by simp) hagA c hc'
        · rw [List.mem_singleton] at hc'
          subst hc'
          exact agree_SW K hagF
      unfold Agree
      rw [X1c_node, X1_node, List.map_congr_left hagch]
      have hlab : (lab1 K ℓ).val = ℓ := lab1_val K hℓ
      rw [hlab]
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
      · exact step1c_zero _
      · apply step1c_eq_step1 hℓpos.ne'
        -- the value of the vertex
        set P := Phi (levelBase ℓ) (psum [] (args.map ex)) (S ((args.map ex).flatten ++ ex γ))
          with hP
        have hv : v1 K (T.node (lab1 K ℓ) ch) = P := by
          simpa using hval
        have hphi : phiVal (levelBase ℓ) ((ch.map (X1 K)).map S) = P := by
          rw [← hv, v1_node, hlab, S_step1_pos hℓpos.ne']
        rw [hphi]
        have hV : ω ^ P = P := phiP_eps hc γ
        have hwv : wv (VT.phi ℓ args γ) = P := wv_phi ℓ args γ
        have hinv := (nf_inv _ hnf).2 ℓ args γ rfl
        have hexp : ∀ y ∈ (args.map ex).flatten ++ ex γ, y < P := by
          intro y hy
          rw [← hwv]
          have hlt : ω ^ y < ω ^ wv (VT.phi ℓ args γ) := by
            rw [wv_phi_eps hc γ]
            rcases List.mem_append.1 hy with hy | hy
            · obtain ⟨E, hE', hyE⟩ := List.mem_flatten.1 hy
              obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hE'
              exact (le_S hyE).trans_lt (hinv.1 a ha)
            · exact (le_S hy).trans_lt hinv.2
          exact (opow_lt_opow_iff_right one_lt_omega0).1 hlt
        have hE : (args.map (cl1 K)).map (List.map (v1 K)) = args.map ex := by
          rw [List.map_map]
          exact List.map_congr_left (fun a ha => cl1_val K a (hnf'.1 a ha).1 (hargs a ha))
        have hF : ((args.map (cl1 K)).flatten ++ cl1 K γ).map (v1 K) =
            (args.map ex).flatten ++ ex γ := by
          rw [List.map_append, List.map_flatten, hE, cl1_val K γ hnf'.2.1 hγ]
        have hX : ∀ y ∈ (ch.map (X1 K)).flatten, y ∈ (args.map ex).flatten ++ ex γ := by
          intro y hy
          obtain ⟨E, hE', hyE⟩ := List.mem_flatten.1 hy
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hE'
          rcases List.mem_append.1 hu with hu | hu
          · rcases List.mem_append.1 hu with hu | hu
            · simp [pad1, hℓpos.ne'] at hu
            · have := pn1_X1 K [] _ u hu y hyE
              rw [List.nil_append, List.map_flatten, hE] at this
              exact List.mem_append_left _ this
          · rw [List.mem_singleton] at hu
            rw [hu, X1_SW, hF] at hyE
            exact hyE
        rw [← hV]
        exact (S_lt fun y hy => hexp y (hX y hy)).le

/-- **The code carries the natural value** for the guarded valuation as well. -/
theorem v1c_E1 (t : VT) (hnf : NF t) (h : levOK K t = true) : v1c K (E1 K t) = wv t := by
  have hag : Agree K (E1 K t) := agree_SW K (cl1_agree K t hnf h)
  rw [v1c, hag]
  exact v1_E1 K t hnf h

end

/-! ## Comparison with Friedman's antichain labels -/

namespace C

theorem embR_of_emb {L : Type} {r : L → L → Prop} (hr : ∀ a, r a a) {s t : T L}
    (e : T.Emb s t) : T.EmbR r s t := by
  induction e with
  | sub hm _ ih => exact T.EmbR.sub hm ih
  | root a ss ts f hf _ ih => exact T.EmbR.root a a ss ts f (hr a) hf ih

theorem emb_of_embR_eq {L : Type} {s t : T L} (e : T.EmbR Eq s t) : T.Emb s t := by
  induction e with
  | sub hm _ ih => exact T.Emb.sub hm ih
  | root a b ss ts f hab hf _ ih => subst hab; exact T.Emb.root a ss ts f hf ih

/-- With equality on labels the new embedding is Friedman's. -/
theorem embR_eq_iff {L : Type} {s t : T L} : T.EmbR Eq s t ↔ T.Emb s t :=
  ⟨emb_of_embR_eq, embR_of_emb (fun _ => rfl)⟩

/-- A bad sequence for the chain is bad for the antichain. -/
theorem badWL_of_chain {k N : ℕ} {xs : List (T (Fin k))} (h : BadWLR chainLe N xs) :
    BadWL N xs :=
  ⟨h.size_le, fun i j hj hij e => h.no_emb i j hj hij (embR_of_emb (fun a => le_refl a.val) e)⟩

namespace FiniteLabel

/-- The maximum bad length when the `k` labels form a chain. -/
noncomputable def chainMaxLength (k N : ℕ) : ℕ :=
  sSup {n | ∃ xs : List (T (Fin k)), BadWLR chainLe N xs ∧ xs.length = n}

/-- The coding of `Proof/Code1.lean` reflects the order also for the chain. -/
def chainCoding (r : ℕ) :
    OrdinalCoding (X := T (Fin (r+1))) (T.EmbR chainLe) T.size (levelBase (r+1) 0)
      (fun n => 7*n+1) where
  encode := E1 r
  size_le t _ _ := size_E1_le r t
  reflect := by
    intro a b ha hb hα hβ he
    apply le_of_not_gt
    intro hlt
    apply not_embR_of_v1c_lt r _ he
    rw [v1c_E1 r b hb (levOK_of_repr_lt r _ hb hβ), v1c_E1 r a ha (levOK_of_repr_lt r _ ha hα)]
    exact wv_strictMono_NF hb ha hlt

theorem chain_lower (r N : ℕ) :
    ∃ xs : List (T (Fin (r+1))), BadWLR chainLe N xs ∧ xs.length = hardy r (N/7) := by
  obtain ⟨xs, hxs, hlen⟩ := (chainCoding r).realize (limit := OneLabel.vertexLimit N)
    (fun j => N/7+j/7) (by
      intro i n hn
      have := Nat.mul_div_le i 7
      have := Nat.mul_div_le N 7
      unfold OneLabel.vertexLimit
      omega)
  refine ⟨xs, ⟨fun i hi => hxs.bounded i hi, fun i j hj hij => hxs.bad i j hij hj⟩, ?_⟩
  rw [hlen, Gf_slope_eq_Gc]
  rfl

/-- **Chain sandwich.** With `k ≥ 1` labels ordered as a chain, the maximum is attained, it is
at least the Hardy function of `Θ_k` at `⌊N/7⌋`, and at most the maximum for Friedman's
antichain labels, hence below the same Hardy bound as in `main_finite_label_tree_sandwich`. -/
theorem chain_sandwich (k N : ℕ) (hk : 0 < k) :
    IsGreatest {n | ∃ xs : List (T (Fin k)), BadWLR chainLe N xs ∧ xs.length = n}
      (chainMaxLength k N) ∧
    HPc 7 (N/7) 0 (levelBase k 0) ≤ chainMaxLength k N ∧
    chainMaxLength k N ≤ maxLength k N ∧
    chainMaxLength k N ≤ HPc 7
      ((k+2)*(N+6) + 11760*(Nat.log 2 (N+5) + Nat.log 2 (k+3)) + 270930) 0 (levelBase k 0) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r+1 := ⟨k-1, by omega⟩
  obtain ⟨m, hmax, -, hhi⟩ := weak_tree_sandwich_log r N
  have hm : maxLength (r+1) N = m := hmax.csSup_eq
  set A := {n | ∃ xs : List (T (Fin (r+1))), BadWLR chainLe N xs ∧ xs.length = n}
  have hbdd : ∀ n ∈ A, n ≤ m := by
    rintro n ⟨xs, hxs, rfl⟩
    exact hmax.2 ⟨xs, badWL_of_chain hxs, rfl⟩
  obtain ⟨xs, hxs, hlen⟩ := chain_lower r N
  have hne : A.Nonempty := ⟨_, xs, hxs, hlen⟩
  have hB : BddAbove A := ⟨m, hbdd⟩
  have hmem : chainMaxLength (r+1) N ∈ A := Nat.sSup_mem hne hB
  have hgr : IsGreatest A (chainMaxLength (r+1) N) := ⟨hmem, fun n hn => le_csSup hB hn⟩
  have hle : chainMaxLength (r+1) N ≤ m := hbdd _ hmem
  refine ⟨hgr, ?_, by rw [hm]; exact hle, ?_⟩
  · rw [HPc_eq, zero_add]
    have h := hgr.2 ⟨xs, hxs, rfl⟩
    rw [hlen] at h
    exact h
  · rw [HPc_eq, zero_add]
    exact hle.trans (by simpa only [hardy, upperInput] using hhi)

end FiniteLabel

end C

end TreeLean
