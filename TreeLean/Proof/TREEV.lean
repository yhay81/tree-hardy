import TreeLean.Proof.HardyV

/-!
# M2 corollaries: `TREE` versus the fast-growing hierarchy below `Γ₀`

A two-labelled descent at offset `N` becomes a bad sequence for `TREE(N + 2)`: first `N`
single vertices with the fresh labels `2, …, N + 1`, then the descent, relabelled into
`Fin (N + 2)`. Combined with `hardy_lowerV`:

* `TREE_fgh`: for `α < Γ₀` and `N ≥ 2|α| + n + 100`, some bad sequence for `TREE(N + 2)` has
  length `≥ f_α(n)`;
* `TREE_dominates`: hence `TREE(n + c_α) ≥ f_α(n)` for all `n`;
* `TREE_Gamma0`: `|Γ₀[n]| < 2^(n+2)`, so `TREE(2^(n+3) + n + 102) ≥ f_{Γ₀}(n)`.
-/

open Ordinal

namespace TreeLean

noncomputable section

/-- The relabelling `Fin 2 → Fin (N + 2)`. -/
def lift2 (N : ℕ) : Fin 2 → Fin (N + 2) := Fin.castLE (by omega)

theorem vo_lift2 (N : ℕ) (t : V2) : vo 1 (t.map (lift2 N)) = vv t :=
  vo_map_label 1 1 (lift2 N) (fun a => by simp [Fin.ext_iff, lift2]) t

theorem lift2_lt (N : ℕ) (a : Fin 2) : (lift2 N a : ℕ) < 2 := a.2

/-- A descent of `m` steps at offset `N` from a sum root gives a bad sequence for
`TREE(N + 2)` of length `N + m + 1`. -/
theorem TREE_of_descV {N m : ℕ} {x y : V2} (h : DescV vv N x y m) (hx : ∃ C, x = .node 0 C) :
    ∃ seq : List (T (Fin (N + 2))), Bad seq ∧ seq.length = N + m + 1 := by
  obtain ⟨F, _, hs, hlt⟩ := h.pairwise (r := 0) (fun C => vo_sum 1 (by decide) C) hx
  let pre : List (T (Fin (N + 2))) := List.ofFn fun i : Fin N => .node ⟨i + 2, by omega⟩ []
  let tail : List (T (Fin (N + 2))) := List.ofFn fun j : Fin (m + 1) => (F j).map (lift2 N)
  have hpre : pre.length = N := by simp [pre]
  have htail : tail.length = m + 1 := by simp [tail]
  have gpre : ∀ i (hi : i < pre.length), pre[i] = .node ⟨i + 2, by omega⟩ [] := by
    intro i hi; simp only [pre, List.getElem_ofFn]
  have gtail : ∀ j (hj : j < tail.length), tail[j] = (F j).map (lift2 N) := by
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
      have := cnt_mono (⟨i + 2, by omega⟩ : Fin (N + 2)) e
      simp only [cnt, cntL, Fin.mk.injEq, add_zero] at this
      split_ifs at this with h1 h2 <;> omega
    · rcases lt_or_ge i N with hiN | hiN
      · -- a fresh label never reappears
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega), gpre,
          gtail]
        intro e
        have h1 := cnt_mono (⟨i + 2, by omega⟩ : Fin (N + 2)) e
        rw [cnt_map_avoid (lift2 N) _ (fun x hx => by
          have := lift2_lt N x; rw [hx] at this; simp at this)] at h1
        simp [cnt, cntL] at h1
      · -- inside the descent the value strictly decreases
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega), gtail,
          gtail]
        apply not_emb_of_vo_lt 1
        rw [vo_lift2, vo_lift2]
        exact hlt _ _ (by rw [hpre]; omega) (by rw [hpre]; omega)

/-- **TREE versus `f_α` for `α < Γ₀`.** -/
theorem TREE_fgh (α : Ordinal.{0}) (hΓ : α < Γ₀) (n N : ℕ) (hN : 2 * szO α + n + 100 ≤ N) :
    ∃ seq : List (T (Fin (N + 2))), Bad seq ∧ fgh α n ≤ seq.length := by
  set s := szO α
  have hsα : (toTreeO α).size = s := rfl
  -- first the booster `ω^3`, placed next to the tree of `α`
  set O := N - s
  obtain ⟨m1, hm1, d1⟩ := good_emb0 (good_star3 O (by omega))
  have d1' := d1.ctx [toTreeO α]
  have hO : O + T.sizeL [toTreeO α] = N := by simp [T.sizeL]; omega
  rw [hO] at d1'
  have e1 : ctx [toTreeO α] (T.node 0 [emb0 (star 3)]) = T.node 0 [toTreeO α, emb0 (star 3)] := by
    simp [ctx]
  have e2 : ctx [toTreeO α] (T.node 0 []) = T.node 0 [toTreeO α] := by simp [ctx]
  rw [e1, e2] at d1'
  -- then the tree of `α` itself, now with enough budget
  have hbig := booster_big O (by omega)
  have hbud : Ψ s n ≤ N + m1 := by
    calc Ψ s n = 4 ^ (s + n + 10) := rfl
      _ ≤ 4 ^ (2 * O + 2) := le_pow4 _ _ (by omega)
      _ ≤ _ := by omega
  obtain ⟨m2, hm2, d2⟩ := (hardy_lowerV α hΓ n).mono hbud
  obtain ⟨seq, hbad, hlen⟩ := TREE_of_descV (d1'.trans d2) ⟨_, rfl⟩
  have hΨ : Ψ (szO α) n = Ψ s n := rfl
  exact ⟨seq, hbad, by omega⟩

/-- **`TREE` eventually dominates every `f_α`, `α < Γ₀`**, up to a shift of the argument. -/
theorem TREE_dominates (α : Ordinal.{0}) (hΓ : α < Γ₀) :
    ∃ c, ∀ n, ∃ seq : List (T (Fin (n + c))), Bad seq ∧ fgh α n ≤ seq.length := by
  refine ⟨2 * szO α + 102, fun n => ?_⟩
  have := TREE_fgh α hΓ n (2 * szO α + n + 100) le_rfl
  rwa [show 2 * szO α + n + 100 + 2 = n + (2 * szO α + 102) by omega] at this

/-- `Γ₀[n] = φ(Γ₀[n-1], 0)`, starting from `0`. -/
def gammaSeq (n : ℕ) : Ordinal.{0} := (fun x => veblen x 0)^[n] 0

theorem szO_gammaSeq : ∀ n, szO (gammaSeq n) + 2 ≤ 2 ^ (n + 2)
  | 0 => by simp [gammaSeq, szO_zero]
  | n + 1 => by
    have hΓ : veblen (gammaSeq n) 0 < Γ₀ := by
      have := iterate_veblen_lt_gamma_zero (n + 1)
      rwa [Function.iterate_succ_apply'] at this
    have h1 := szO_veblen_le hΓ
    have h2 := szO_gammaSeq n
    rw [szO_zero] at h1
    have e : gammaSeq (n + 1) = veblen (gammaSeq n) 0 := by
      rw [gammaSeq, Function.iterate_succ_apply']; rfl
    rw [e, pow_succ]; omega

/-- **`TREE(2^(n+3) + n + 102) ≥ f_{Γ₀}(n)`.** -/
theorem TREE_Gamma0 (n : ℕ) :
    ∃ seq : List (T (Fin (2 ^ (n + 3) + n + 102))), Bad seq ∧ fghΓ₀ n ≤ seq.length := by
  have hΓ : gammaSeq n < Γ₀ := iterate_veblen_lt_gamma_zero n
  have hs := szO_gammaSeq n
  have := TREE_fgh (gammaSeq n) hΓ n (2 ^ (n + 3) + n + 100) (by
    rw [pow_succ]; generalize 2 ^ (n + 2) = X at hs ⊢; omega)
  rwa [show 2 ^ (n + 3) + n + 100 + 2 = 2 ^ (n + 3) + n + 102 by ring] at this

end

end TreeLean
