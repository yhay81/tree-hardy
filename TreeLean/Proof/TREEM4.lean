import TreeLean.Proof.HardyG
import TreeLean.Proof.VTSize
import TreeLean.Proof.TREEV

/-!
# M4b: `TREE` versus the fast-growing hierarchy below `ϑ(Ω^ω ω)`

The notation of `Spec/FinVeblenFS.lean`, coded as in `Proof/VTCode.lean`, is an `HSys`
(`vtSys K`), so the generic Hardy induction applies. A descent of `K + 2`-labelled trees at
offset `N` becomes a bad sequence for `TREE(N + K + 2)` (`TREE_of_descK`), with the fresh labels
`K + 2, …, N + K + 1` on the prefix. With the booster start of M2 the shift stays linear:

* `TREE_fghT`: for `N ≥ 2(ts t + 1) + n + 200`, some bad sequence for `TREE(N + K + 2)` has
  length `≥ fghT t n` (`K` bounds the levels of `t`);
* `TREE_dominates_vt`: hence `TREE(n + c_t) ≥ fghT t n` for all `n`.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## The M4 notation as an abstract system -/

theorem size_E_le (K : ℕ) (t : VT) : (E K t).size ≤ ts t + 1 := by
  have := sizeL_cl_le K t
  simp only [E, T.size]; omega

theorem good_embK (K : ℕ) {e : U} {M n : ℕ} (h : Good e M n) :
    GoodV (voK K) 0 (embK K e) M n :=
  GoodV.map (val := ov) (r := ()) (fun _ => (0 : Fin (K + 2))) (voK_embK K) h

/-- The M4 notation with levels `≤ K`, coded by `K + 2`-labelled trees. -/
def vtSys (K : ℕ) : HSys (Fin (K + 2)) VT where
  val := voK K
  r := 0
  emb := embK K
  good_emb := good_embK K
  size_emb := fun e => size_map _ e
  val_emb := voK_embK K
  ok := fun t => levOK K t = true
  fs := vfs
  F := fghT
  E := E K
  σ := fun t => ts t + 1
  rk := wv
  size_le := fun t _ => size_E_le K t
  none_E := fun t _ h => by
    rw [E, cl_of_isZ K t (vfs_none t h)]; rfl
  none_F := fun t _ h => fghT_of_none h
  some_ok := fun t t' hok h => (levOK_vfs K t hok).1 t' h
  some_rk := fun t t' _ h => wv_lt_of_some h
  some_F := fun t t' _ h n => fghT_of_some h n
  some_size := fun t t' _ h => size_E_succ K h
  some_σ := fun t t' _ h => by have := ts_succ t t' h; omega
  some_val := fun t t' hok h => by
    rw [voK_E K t hok, voK_E K t' ((levOK_vfs K t hok).1 t' h), wv_succ h]
  fin := fun t hok h => by
    rw [voK_E K t hok] at h ⊢
    obtain ⟨k, hk⟩ := lt_omega0.1 h
    obtain ⟨hE, hF⟩ := fin_code K k t hok hk
    exact ⟨k, hk, hE, hF⟩
  inr_ok := fun t f hok h n => (levOK_vfs K t hok).2 f h n
  inr_rk := fun t f _ h n => wv_lt_of_inr t f h n
  inr_F := fun t f _ h n => fghT_of_inr h n
  inr_val := fun t f hok h n => by
    rw [voK_E K t hok, voK_E K (f n) ((levOK_vfs K t hok).2 f h n)]
    exact wv_lt_of_inr t f h n
  inr_omega := fun t f hok h => by rw [voK_E K t hok]; exact omega_le_wv t f h
  inr_σ := fun t f _ h n => by
    have h1 := ts_inr t f h n
    have h2 : 2 * Gs (ts t) n ≤ 2 ^ ((n + 2) * (ts t + 1 + 1)) := by
      unfold Gs
      rw [show (n + 2) * (ts t + 1 + 1) = (n + 2) * (ts t + 1) + (n + 2) by ring, pow_add,
        mul_comm]
      exact Nat.mul_le_mul_left _ (by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega))
    have h3 := one_le_Gs (ts t) n
    show ts (f n) + 1 ≤ _
    omega

/-- **Hardy lower bound below `ϑ(Ω^ω ω)`.** -/
theorem hardy_vt (K : ℕ) (t : VT) (hok : levOK K t = true) (n : ℕ) :
    GoodV (voK K) 0 (E K t) (ΨM (ts t + 1) n) (fghT t n - ΨM (ts t + 1) n) :=
  (vtSys K).hardy t hok n

/-! ## From descents to bad sequences -/

/-- The relabelling `Fin (K + 2) → Fin (N + K + 2)`. -/
def liftK (K N : ℕ) : Fin (K + 2) → Fin (N + K + 2) := Fin.castLE (by omega)

theorem voK_liftK (K N : ℕ) : ∀ t : T (Fin (K + 2)), voK (N + K) (t.map (liftK K N)) = voK K t
  | .node a ts => by
    rw [T.map, T.mapL_eq, voK, voN_node, voK, voN_node, List.map_map]
    have e : ts.map (voK (N + K) ∘ T.map (liftK K N)) = ts.map (voK K) :=
      List.map_congr_left (fun x hx => voK_liftK K N x)
    rw [e]
    simp [liftK]

/-- A descent at offset `N` from a sum root gives a bad sequence for `TREE(N + K + 2)` of length
`N + m + 1`. -/
theorem TREE_of_descK {K N m : ℕ} {x y : T (Fin (K + 2))} (h : DescV (voK K) N x y m)
    (hx : ∃ C, x = .node 0 C) :
    ∃ seq : List (T (Fin (N + K + 2))), Bad seq ∧ seq.length = N + m + 1 := by
  obtain ⟨F, _, hs, hlt⟩ := h.pairwise (r := 0) (fun C => voK_sum K C) hx
  let pre : List (T (Fin (N + K + 2))) := List.ofFn fun i : Fin N => .node ⟨i + K + 2, by omega⟩ []
  let tail : List (T (Fin (N + K + 2))) := List.ofFn fun j : Fin (m + 1) => (F j).map (liftK K N)
  have hpre : pre.length = N := by simp [pre]
  have htail : tail.length = m + 1 := by simp [tail]
  have gpre : ∀ i (hi : i < pre.length), pre[i] = .node ⟨i + K + 2, by omega⟩ [] := by
    intro i hi; simp only [pre, List.getElem_ofFn]
  have gtail : ∀ j (hj : j < tail.length), tail[j] = (F j).map (liftK K N) := by
    intro j hj; simp only [tail, List.getElem_ofFn]
  refine ⟨pre ++ tail, ⟨fun i hi => ?_, fun i j hj hij => ?_⟩, by simp [hpre, htail]; omega⟩
  · rcases lt_or_ge i N with hiN | hiN
    · rw [List.getElem_append_left (by omega), gpre]; simp [T.size, T.sizeL]
    · rw [List.getElem_append_right (by omega), gtail, size_map]
      simp only [List.length_append, hpre, htail] at hi
      have := hs (i - pre.length) (by omega)
      rw [hpre] at this ⊢; omega
  · simp only [List.length_append, hpre, htail] at hj
    rcases lt_or_ge j N with hjN | hjN
    · -- two prefix vertices with different labels
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), gpre, gpre]
      intro e
      have := cnt_mono (⟨i + K + 2, by omega⟩ : Fin (N + K + 2)) e
      simp only [cnt, cntL, Fin.mk.injEq, add_zero] at this
      split_ifs at this with h1 h2 <;> omega
    · rcases lt_or_ge i N with hiN | hiN
      · -- a fresh label never reappears
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega), gpre,
          gtail]
        intro e
        have h1 := cnt_mono (⟨i + K + 2, by omega⟩ : Fin (N + K + 2)) e
        rw [cnt_map_avoid (liftK K N) _ (fun x hx => by
          have := x.2
          rw [Fin.ext_iff] at hx
          simp [liftK] at hx
          omega)] at h1
        simp [cnt, cntL] at h1
      · -- inside the descent the value strictly decreases
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega), gtail,
          gtail]
        apply not_emb_of_voN_lt (hbaseK (N + K))
        change voK (N + K) ((F (j - pre.length)).map (liftK K N)) <
          voK (N + K) ((F (i - pre.length)).map (liftK K N))
        rw [voK_liftK, voK_liftK]
        exact hlt _ _ (by rw [hpre]; omega) (by rw [hpre]; omega)

/-! ## The corollaries -/

/-- **TREE versus `fghT t`.** -/
theorem TREE_fghT (t : VT) (K : ℕ) (hok : levOK K t = true) (n N : ℕ)
    (hN : 2 * (ts t + 1) + n + 200 ≤ N) :
    ∃ seq : List (T (Fin (N + K + 2))), Bad seq ∧ fghT t n ≤ seq.length := by
  set s := ts t + 1
  have hsz : (E K t).size ≤ s := size_E_le K t
  set z := (E K t).size
  -- first the booster `ω^3`, placed next to the code of `t`
  obtain ⟨O, hOdef⟩ : ∃ O, O = N - z := ⟨_, rfl⟩
  obtain ⟨m1, hm1, d1⟩ := good_embK K (good_star3 O (by omega))
  have d1' := d1.ctx [E K t]
  have hO : O + T.sizeL [E K t] = N := by simp [T.sizeL]; omega
  rw [hO] at d1'
  have e1 : ctx [E K t] (T.node 0 [embK K (star 3)]) = T.node 0 [E K t, embK K (star 3)] := by
    simp [ctx]
  have e2 : ctx [E K t] (T.node 0 []) = T.node 0 [E K t] := by simp [ctx]
  rw [e1, e2] at d1'
  -- then the code of `t` itself, now with enough budget
  have hbig := booster_ΨM s n O (by omega) (by omega) (by omega)
  have hbud : ΨM s n ≤ N + m1 := by omega
  obtain ⟨m2, hm2, d2⟩ := (hardy_vt K t hok n).mono hbud
  obtain ⟨seq, hbad, hlen⟩ := TREE_of_descK (d1'.trans d2) ⟨_, rfl⟩
  have hk : ΨM (ts t + 1) n = ΨM s n := rfl
  exact ⟨seq, hbad, by omega⟩

/-- A bound on the levels of a term. -/
def maxLev : VT → ℕ
  | VT.zero => 0
  | VT.add p r => maxLev p + maxLev r
  | VT.phi ℓ args γ => ℓ + (args.map maxLev).sum + maxLev γ

theorem levOK_mono {K K' : ℕ} (hK : K ≤ K') : ∀ t : VT, levOK K t = true → levOK K' t = true := by
  intro t
  induction t using VT.ind with
  | hz => intro _; exact levOK_zero K'
  | ha p r ihp ihr =>
    intro h
    obtain ⟨hp, hr⟩ := (levOK_add_iff K p r).1 h
    exact (levOK_add_iff K' p r).2 ⟨ihp hp, ihr hr⟩
  | hp ℓ args γ iha ihγ =>
    intro h
    obtain ⟨hℓ, hargs, hγ⟩ := (levOK_phi_iff K ℓ args γ).1 h
    exact (levOK_phi_iff K' ℓ args γ).2 ⟨hℓ.trans hK, fun a ha => iha a ha (hargs a ha), ihγ hγ⟩

theorem le_sum_of_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem levOK_maxLev : ∀ t : VT, levOK (maxLev t) t = true := by
  intro t
  induction t using VT.ind with
  | hz => exact levOK_zero _
  | ha p r ihp ihr =>
    rw [maxLev]
    exact (levOK_add_iff _ p r).2 ⟨levOK_mono (by omega) p ihp, levOK_mono (by omega) r ihr⟩
  | hp ℓ args γ iha ihγ =>
    rw [maxLev]
    refine (levOK_phi_iff _ ℓ args γ).2 ⟨by omega, fun a ha => ?_, levOK_mono (by omega) γ ihγ⟩
    have := le_sum_of_mem (List.mem_map_of_mem (f := maxLev) ha)
    exact levOK_mono (by omega) a (iha a ha)

/-- **`TREE` eventually dominates `fghT t` for every term `t`**, up to a shift of the argument:
`TREE(n + c) ≥ fghT t n` with `c = 2·ts t + maxLev t + 204`. -/
theorem TREE_dominates_vt (t : VT) :
    ∃ c, ∀ n, ∃ seq : List (T (Fin (n + c))), Bad seq ∧ fghT t n ≤ seq.length := by
  refine ⟨2 * (ts t + 1) + 200 + maxLev t + 2, fun n => ?_⟩
  have := TREE_fghT t (maxLev t) (levOK_maxLev t) n (2 * (ts t + 1) + n + 200) le_rfl
  rwa [show 2 * (ts t + 1) + n + 200 + maxLev t + 2 = n + (2 * (ts t + 1) + 200 + maxLev t + 2)
    by omega] at this

end

end TreeLean
