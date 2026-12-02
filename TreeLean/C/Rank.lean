import TreeLean.C.BoundVar

/-!
# The bounding lemma

* `bounding` — **Bounding Lemma** (Weiermann 1994, Lemma 5.1, ordinal part, extended to the
  variadic case): every element `z` of a name `Y` has a residual name `Y'` with a quasi-embedding
  of `{u ∈ Y : z ≰ u}` and `o Y' < o Y`.
-/

open Ordinal Classical

namespace TreeLean.C

open TreeLean

noncomputable section

theorem sizeOf_lt_node {b : ℕ} {l : List U} {c : U} (h : c ∈ l) : sizeOf c < sizeOf (T.node b l) := by
  have := List.sizeOf_lt_of_mem h
  simp only [T.node.sizeOf_spec]; omega

theorem getD_mem_of_lt {l : List U} {i : ℕ} (h : i < l.length) : l.getD i default ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _

/-- **The bounding lemma.** -/
theorem bounding : ∀ (n : ℕ) (z : U), sizeOf z < n → ∀ Y : Nm, mem Y z → ∃ Y' e, Good Y z Y' e
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, z, hn, Y, hz => by
    have IH : ∀ x : U, sizeOf x < sizeOf z → ∀ Y : Nm, mem Y x → ∃ Y' e, Good Y x Y' e :=
      fun x hx => bounding n x (by omega)
    match Y with
    | .sumL Bs =>
      obtain ⟨i, x, rfl, hx⟩ := mem_sumL_inv hz
      obtain ⟨hi, hx⟩ := (memL_iff _ _ _).1 hx
      obtain ⟨B', e, hg⟩ := IH x (sizeOf_lt_node (by simp)) _ hx
      exact ⟨_, _, good_sumL hi hg⟩
    | .prodL Bs =>
      obtain ⟨xs, rfl, hxs⟩ := mem_prodL_inv hz
      obtain ⟨hl, hk⟩ := (memP_iff _ _).1 hxs
      have : ∀ i : ℕ, ∃ B' : Nm, ∃ e : U → U, ∀ hi : i < Bs.length,
          Good Bs[i] (xs.getD i default) B' e := by
        intro i
        by_cases hi : i < Bs.length
        · have hxi : xs.getD i default ∈ xs := getD_mem_of_lt (hl ▸ hi)
          obtain ⟨B', e, hg⟩ := IH _ (sizeOf_lt_node hxi) Bs[i]
            (by rw [List.getD_eq_getElem _ _ (hl ▸ hi)]; exact hk i hi)
          exact ⟨B', e, fun _ => hg⟩
        · exact ⟨default, id, fun h => absurd h hi⟩
      choose B' e hB using this
      exact ⟨_, _, good_prodL hxs B' e fun i hi => hB i hi⟩
    | .tree V Ys =>
      rw [mem_tree] at hz
      have hZ : ∀ zs : List U, (∀ c ∈ zs, MemT V (memL Ys) c) → (∀ c ∈ zs, sizeOf c < sizeOf z) →
          ∃ Z' : ℕ → Nm, ∃ eZ : ℕ → U → U, ∀ i, i < zs.length →
            Good (.tree V Ys) (zs.getD i default) (Z' i) (eZ i) := by
        intro zs hm hs
        have : ∀ i : ℕ, ∃ Z' : Nm, ∃ e : U → U, i < zs.length →
            Good (.tree V Ys) (zs.getD i default) Z' e := by
          intro i
          by_cases hi : i < zs.length
          · obtain ⟨Z', e, hg⟩ := IH _ (hs _ (getD_mem_of_lt hi)) (.tree V Ys)
              (by rw [mem_tree]; exact hm _ (getD_mem_of_lt hi))
            exact ⟨Z', e, fun _ => hg⟩
          · exact ⟨default, id, fun h => absurd h hi⟩
        choose Z' e hB using this
        exact ⟨Z', e, hB⟩
      rcases memT_inv hz with ⟨a, zs, rfl, ha, hc⟩ | ⟨j, f, zs, rfl, hp, hl, hc⟩
      · obtain ⟨Z', eZ, hg⟩ := hZ zs hc fun c hc' => sizeOf_lt_node (by simp [hc'])
        exact ⟨_, _, good_var ha hg⟩
      · obtain ⟨Z', eZ, hg⟩ := hZ zs hc fun c hc' => sizeOf_lt_node (by simp [hc'])
        obtain ⟨hj, hf⟩ := (memL_iff _ _ _).1 hp
        obtain ⟨F', eF, hF⟩ := IH f (sizeOf_lt_node (by simp)) Ys[j] hf
        rw [← List.getD_eq_getElem _ default hj] at hF
        exact ⟨_, _, good_fix hj hl hF fun i hi => hg i (hl ▸ hi)⟩

theorem bounding' {Y : Nm} {z : U} (hz : mem Y z) : ∃ Y' e, Good Y z Y' e :=
  bounding _ z (Nat.lt_succ_self _) Y hz

end

end TreeLean.C
