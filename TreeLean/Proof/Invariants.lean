import TreeLean.Proof.Ordinal

/-!
# Invariants that separate the blocks of the `TREE(3)` sequence

Relabelling preserves size and ordinal; label counts and "some `ℓ`-vertex has a child" are
monotone under embedding.
-/

open Ordinal

namespace TreeLean

noncomputable section

variable {L : Type}

/-! ## Relabelling, label counts and a structural invariant -/

mutual
  def T.map {L' : Type} (g : L → L') : T L → T L'
    | .node a ts => .node (g a) (T.mapL g ts)
  def T.mapL {L' : Type} (g : L → L') : List (T L) → List (T L')
    | [] => []
    | t :: ts => T.map g t :: T.mapL g ts
end

theorem T.mapL_eq {L' : Type} (g : L → L') (ts : List (T L)) : T.mapL g ts = ts.map (T.map g) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [T.mapL, ih]

mutual
  theorem ov_map {L' : Type} (g : L → L') : ∀ t : T L, ov (T.map g t) = ov t
    | .node a ts => by
      rw [T.map, ov_node, ov_node, T.mapL_eq, List.map_map]
      congr 1
      exact ovL_map_aux g ts
  theorem ovL_map_aux {L' : Type} (g : L → L') :
      ∀ ts : List (T L), List.map (ov ∘ T.map g) ts = ts.map ov
    | [] => rfl
    | t :: ts => by simp only [List.map_cons, Function.comp, ov_map g t, ovL_map_aux g ts]
end

mutual
  theorem size_map {L' : Type} (g : L → L') : ∀ t : T L, (T.map g t).size = t.size
    | .node a ts => by rw [T.map, T.size, T.size, sizeL_map g ts]
  theorem sizeL_map {L' : Type} (g : L → L') : ∀ ts : List (T L), T.sizeL (T.mapL g ts) = T.sizeL ts
    | [] => rfl
    | t :: ts => by rw [T.mapL, T.sizeL, T.sizeL, size_map g t, sizeL_map g ts]
end

variable [DecidableEq L]

mutual
  /-- Number of vertices labelled `ℓ`. -/
  def cnt (ℓ : L) : T L → Nat
    | .node a ts => (if a = ℓ then 1 else 0) + cntL ℓ ts
  def cntL (ℓ : L) : List (T L) → Nat
    | [] => 0
    | t :: ts => cnt ℓ t + cntL ℓ ts
end

theorem cntL_eq (ℓ : L) (ts : List (T L)) : cntL ℓ ts = (ts.map (cnt ℓ)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [cntL, ih]

theorem nat_le_sum_of_mem {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.sum
  | [], h => by simp at h
  | y :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := nat_le_sum_of_mem h; simp; omega

theorem sum_le_of_forall₂ : ∀ {X Y : List Nat}, List.Forall₂ (· ≤ ·) X Y → X.sum ≤ Y.sum
  | _, _, .nil => le_rfl
  | _, _, .cons h hs => by simp only [List.sum_cons]; have := sum_le_of_forall₂ hs; omega

theorem cnt_mono (ℓ : L) {s t : T L} (e : T.Emb s t) : cnt ℓ s ≤ cnt ℓ t := by
  induction e with
  | @sub s b ts t hm _ ih =>
    rw [cnt, cntL_eq]
    have : cnt ℓ t ≤ (ts.map (cnt ℓ)).sum :=
      nat_le_sum_of_mem (List.mem_map_of_mem hm)
    omega
  | root a ss ts f hf _ ih =>
    rw [cnt, cnt, cntL_eq, cntL_eq]
    obtain ⟨R, hR⟩ := exists_perm_ofFn ts f hf
    rw [(hR.map (cnt ℓ)).sum_eq, List.map_append, List.sum_append, List.map_ofFn]
    have hss : ss.map (cnt ℓ) = List.ofFn (fun i => cnt ℓ (ss.get i)) := by
      conv_lhs => rw [← List.ofFn_get ss]
      rw [List.map_ofFn]; rfl
    have : (ss.map (cnt ℓ)).sum ≤ (List.ofFn ((cnt ℓ) ∘ fun i => ts.get (f i))).sum := by
      rw [hss]
      apply sum_le_of_forall₂
      exact List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => by simpa using ih ⟨i, by simpa using h1⟩⟩
    omega

omit [DecidableEq L] in
theorem cnt_map_ne {L' : Type} [DecidableEq L'] (g : L → L') (c ℓ : L') (hc : ∀ x, g x = c)
    (hne : c ≠ ℓ) : ∀ t : T L, cnt ℓ (T.map g t) = 0 := by
  intro t
  induction t using T.rec (motive_2 := fun ts => cntL ℓ (T.mapL g ts) = 0) with
  | node a ts ih => rw [T.map, cnt, ih, hc]; simp [hne]
  | nil => rfl
  | cons t ts ih1 ih2 => rw [T.mapL, cntL, ih1, ih2]

mutual
  /-- `ℓ` labels some vertex that has a child. -/
  def nl (ℓ : L) : T L → Prop
    | .node a ts => (a = ℓ ∧ ts ≠ []) ∨ nlL ℓ ts
  def nlL (ℓ : L) : List (T L) → Prop
    | [] => False
    | t :: ts => nl ℓ t ∨ nlL ℓ ts
end

omit [DecidableEq L] in
theorem nlL_iff (ℓ : L) : ∀ ts : List (T L), nlL ℓ ts ↔ ∃ t ∈ ts, nl ℓ t
  | [] => by simp [nlL]
  | t :: ts => by rw [nlL, nlL_iff ℓ ts]; simp

omit [DecidableEq L] in
theorem nl_node (ℓ a : L) (ts : List (T L)) :
    nl ℓ (.node a ts) ↔ (a = ℓ ∧ ts ≠ []) ∨ ∃ t ∈ ts, nl ℓ t := by
  rw [nl, nlL_iff]

omit [DecidableEq L] in
theorem nl_mono (ℓ : L) {s t : T L} (e : T.Emb s t) : nl ℓ s → nl ℓ t := by
  induction e with
  | @sub s b ts t hm _ ih => intro h; rw [nl_node]; exact Or.inr ⟨t, hm, ih h⟩
  | root a ss ts f hf _ ih =>
    intro h
    rw [nl_node] at h ⊢
    rcases h with ⟨ha, hss⟩ | ⟨s', hs', hn⟩
    · refine Or.inl ⟨ha, fun hts => ?_⟩
      have : 0 < ss.length := List.length_pos_of_ne_nil hss
      have := (f ⟨0, this⟩).isLt
      simp [hts] at this
    · obtain ⟨i, rfl⟩ := List.get_of_mem hs'
      exact Or.inr ⟨ts.get (f i), List.get_mem _ _, ih i hn⟩

end

end TreeLean
