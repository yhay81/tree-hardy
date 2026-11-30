import TreeLean.C.BoundVar
import Mathlib.Order.OrderIsoNat

/-!
# M8-C3: the bounding lemma, ranks of bad sequences, and the ordinal bound for `TREE_k`

* `bounding` — **Bounding Lemma** (Weiermann 1994, Lemma 5.1, ordinal part, extended to the
  variadic case): every element `z` of a name `Y` has a residual name `Y'` with a quasi-embedding
  of `{u ∈ Y : z ≰ u}` and `o Y' < o Y`.
* `rank_bad` — an ordinal rank on finite bad sequences, `≤ o Y` at the empty sequence and strictly
  decreasing along bad extensions: the maximal order type of `Y` is at most `o Y`.
* `kruskal` — consequently `Y` is a well-quasi-order (no infinite bad sequence).
* `tree_rank` — for `k`-labelled trees with the `TREE` embedding: the bound is
  `o(tree (range k) []) = f_k(1)`, the value of the `k`-th level base at `1`
  (`f_k(0) ≈ ϑ(Ω^ω·k)`).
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

/-! ## Ranks of bad sequences -/

/-- One residual step on a pair (current name, accumulated embedding). -/
def step (p : Nm × (U → U)) (x : U) : Nm × (U → U) :=
  if h : mem p.1 (p.2 x) then
    ((bounding' h).choose, (bounding' h).choose_spec.choose ∘ p.2)
  else p

/-- The residual name after a sequence. -/
def chainN (Y : Nm) (s : List U) : Nm × (U → U) := s.foldl step (Y, id)

/-- The invariant of `chainN` along a bad sequence. -/
theorem chainN_inv (Y : Nm) : ∀ s : List U, (∀ y ∈ s, mem Y y) → BadR (le Y) s →
    o (chainN Y s).1 ≤ o Y ∧
    (∀ w, mem Y w → (∀ y ∈ s, ¬ le Y y w) → mem (chainN Y s).1 ((chainN Y s).2 w)) ∧
    (∀ w w', mem Y w → (∀ y ∈ s, ¬ le Y y w) → mem Y w' → (∀ y ∈ s, ¬ le Y y w') →
      le (chainN Y s).1 ((chainN Y s).2 w) ((chainN Y s).2 w') → le Y w w') := by
  intro s
  induction s using List.reverseRecOn with
  | nil => intro _ _; exact ⟨le_rfl, fun w hw _ => hw, fun w w' _ _ _ _ h => h⟩
  | append_singleton s x ih =>
    intro hm hb
    have hb' : BadR (le Y) s := fun i j hij hj => by
      have := hb i j hij (by simp; omega)
      simpa [List.getElem_append_left hj, List.getElem_append_left (hij.trans hj)] using this
    obtain ⟨h1, h2, h3⟩ := ih (fun y hy => hm y (by simp [hy])) hb'
    have hx : ∀ y ∈ s, ¬ le Y y x := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      have := hb i s.length hi (by simp)
      simpa [List.getElem_append_left hi] using this
    have hxm : mem Y x := hm x (by simp)
    have hmx := h2 x hxm hx
    have hc : chainN Y (s ++ [x]) = step (chainN Y s) x := by simp [chainN, List.foldl_append]
    rw [hc, step, dif_pos hmx]
    set g := (bounding' hmx).choose_spec.choose_spec
    refine ⟨(g.lt).le.trans h1, fun w hw hws => ?_, fun w w' hw hws hw' hws' hle => ?_⟩
    · have hws1 : ∀ y ∈ s, ¬ le Y y w := fun y hy => hws y (by simp [hy])
      refine g.mem _ (h2 w hw hws1) fun hle => hws x (by simp) ?_
      exact h3 x w hxm hx hw hws1 hle
    · have hws1 : ∀ y ∈ s, ¬ le Y y w := fun y hy => hws y (by simp [hy])
      have hws1' : ∀ y ∈ s, ¬ le Y y w' := fun y hy => hws' y (by simp [hy])
      refine h3 w w' hw hws1 hw' hws1' (g.refl _ _ (h2 w hw hws1) ?_ (h2 w' hw' hws1') ?_ hle)
      · exact fun h => hws x (by simp) (h3 x w hxm hx hw hws1 h)
      · exact fun h => hws' x (by simp) (h3 x w' hxm hx hw' hws1' h)

/-- **Ranks**: the maximal order type of `Y` is at most `o Y`. -/
theorem rank_bad (Y : Nm) :
    ∃ ρ : List U → Ordinal.{0}, ρ [] ≤ o Y ∧
      ∀ s x, (∀ y ∈ s ++ [x], mem Y y) → BadR (le Y) (s ++ [x]) → ρ (s ++ [x]) < ρ s := by
  refine ⟨fun s => o (chainN Y s).1, by simp [chainN], fun s x hm hb => ?_⟩
  have hb' : BadR (le Y) s := fun i j hij hj => by
    have := hb i j hij (by simp; omega)
    simpa [List.getElem_append_left hj, List.getElem_append_left (hij.trans hj)] using this
  obtain ⟨-, h2, h3⟩ := chainN_inv Y s (fun y hy => hm y (by simp [hy])) hb'
  have hx : ∀ y ∈ s, ¬ le Y y x := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have := hb i s.length hi (by simp)
    simpa [List.getElem_append_left hi] using this
  have hmx := h2 x (hm x (by simp)) hx
  have hc : chainN Y (s ++ [x]) = step (chainN Y s) x := by simp [chainN, List.foldl_append]
  dsimp only
  rw [hc, step, dif_pos hmx]
  exact (bounding' hmx).choose_spec.choose_spec.lt

/-- **Kruskal-type theorem**: every name denotes a well-quasi-order. -/
theorem kruskal (Y : Nm) (f : ℕ → U) (hf : ∀ n, mem Y (f n)) : ∃ i j, i < j ∧ le Y (f i) (f j) := by
  by_contra hne
  push_neg at hne
  obtain ⟨ρ, -, hρ⟩ := rank_bad Y
  have hbad : ∀ n, BadR (le Y) ((List.range n).map f) := fun n i j hij hj => by
    simp only [List.getElem_map, List.getElem_range]
    exact hne i j hij
  have hdec : StrictAnti fun n => ρ ((List.range n).map f) := by
    refine strictAnti_nat_of_succ_lt fun n => ?_
    have e : (List.range (n + 1)).map f = (List.range n).map f ++ [f n] := by
      simp [List.range_succ]
    rw [e]
    refine hρ _ _ (fun y hy => ?_) (e ▸ hbad (n + 1))
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hy
    rcases hy with ⟨m, -, rfl⟩ | rfl <;> exact hf _
  exact not_strictAnti_of_wellFoundedLT _ hdec

/-! ## `TREE_k` -/

theorem o_tree_range (k : ℕ) : o (.tree (Finset.range k) []) = levelBase k 1 := by
  rw [o_tree]; simp [oT, oL, naddL, Phi]

/-- **Ordinal bound for `TREE_k`.** The bad sequences of `k`-labelled trees (embedding as in the
`TREE` spec) carry a rank `≤ f_k(1)` that drops along every bad extension. -/
theorem tree_rank (k : ℕ) :
    ∃ ρ : List (T (Fin k)) → Ordinal.{0}, ρ [] ≤ levelBase k 1 ∧
      ∀ (s : List (T (Fin k))) (x : T (Fin k)),
        (∀ i j (hj : j < (s ++ [x]).length) (hij : i < j),
          ¬ T.Emb ((s ++ [x])[i]'(Nat.lt_trans hij hj)) (s ++ [x])[j]) →
        ρ (s ++ [x]) < ρ s := by
  obtain ⟨ρ, h0, hρ⟩ := rank_bad (.tree (Finset.range k) [])
  refine ⟨fun s => ρ (s.map enc), by simpa [o_tree_range] using h0, fun s x hb => ?_⟩
  have := hρ (s.map enc) (enc x) (fun y hy => ?_) ?_
  · simpa using this
  · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hy
    rcases hy with ⟨t, -, rfl⟩ | rfl <;> exact mem_enc _
  · have := badR_enc hb
    simpa using this

/-- **Kruskal's theorem for `k` labels** (the `TREE` embedding), as a corollary. -/
theorem tree_kruskal (k : ℕ) (f : ℕ → T (Fin k)) : ∃ i j, i < j ∧ T.Emb (f i) (f j) := by
  obtain ⟨i, j, hij, h⟩ := kruskal (.tree (Finset.range k) []) (fun n => enc (f n))
    (fun n => mem_enc _)
  rw [le_tree] at h
  exact ⟨i, j, hij, emb_of_leT_enc h _ _ rfl rfl⟩

end

end TreeLean.C
