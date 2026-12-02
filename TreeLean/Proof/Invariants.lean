import TreeLean.Proof.Ordinal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

omit [DecidableEq L] in
theorem T.map_node {L' : Type} (g : L → L') (a : L) (ts : List (T L)) :
    T.map g (T.node a ts) = T.node (g a) (ts.map (T.map g)) := by
  rw [T.map, T.mapL_eq]

omit [DecidableEq L] in
theorem emb_map {L' : Type} (g : L → L') {s t : T L} (e : T.Emb s t) :
    T.Emb (T.map g s) (T.map g t) := by
  induction e with
  | @sub s b ts t hm _ ih =>
    rw [T.map_node]
    exact T.Emb.sub (List.mem_map_of_mem hm) ih
  | root a ss ts f hf _ ih =>
    rw [T.map_node, T.map_node]
    refine T.Emb.root (g a) _ _ (fun i => Fin.cast (by simp) (f (Fin.cast (by simp) i)))
      (fun i j hij => ?_) (fun i => ?_)
    · have h1 : f (Fin.cast (by simp) i) = f (Fin.cast (by simp) j) := Fin.cast_injective _ hij
      exact Fin.cast_injective _ (hf h1)
    · simpa using ih (Fin.cast (by simp) i)

omit [DecidableEq L] in
theorem map_map_eq {L' : Type} (g : L → L') (h : L' → L) (hgh : ∀ x, h (g x) = x) :
    ∀ t : T L, T.map h (T.map g t) = t
  | .node a ts => by
    rw [T.map_node, T.map_node, hgh, List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id ts]
    exact List.map_congr_left (fun t _ => map_map_eq g h hgh t)

omit [DecidableEq L] in
theorem not_emb_map {L' : Type} (g : L → L') (h : L' → L) (hgh : ∀ x, h (g x) = x)
    {s t : T L} (hn : ¬ T.Emb s t) : ¬ T.Emb (T.map g s) (T.map g t) := fun e => by
  have := emb_map h e
  rw [map_map_eq g h hgh, map_map_eq g h hgh] at this
  exact hn this

omit [DecidableEq L] in
theorem cnt_map_avoid {L' : Type} [DecidableEq L'] (g : L → L') (ℓ : L') (hℓ : ∀ x, g x ≠ ℓ) :
    ∀ t : T L, cnt ℓ (T.map g t) = 0 := by
  intro t
  induction t using T.rec (motive_2 := fun ts => cntL ℓ (T.mapL g ts) = 0) with
  | node a ts ih => rw [T.map, cnt, ih]; simp [hℓ a]
  | nil => rfl
  | cons t ts ih1 ih2 => rw [T.mapL, cntL, ih1, ih2]

/-! ## Bad sequences for a general relation and tree-embedding combinators -/

def BadR {X : Type} (le : X → X → Prop) (l : List X) : Prop :=
  ∀ i j, (hij : i < j) → (hj : j < l.length) → ¬ le (l[i]'(Nat.lt_trans hij hj)) l[j]

theorem badR_cons {X : Type} {le : X → X → Prop} {x : X} {xs : List X} :
    BadR le (x :: xs) ↔ (∀ y ∈ xs, ¬ le x y) ∧ BadR le xs := by
  constructor
  · intro h
    refine ⟨fun y hy => ?_, fun i j hij hj => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact h 0 (j + 1) (Nat.zero_lt_succ j) (by simp [hj])
    · exact h (i + 1) (j + 1) (Nat.succ_lt_succ hij) (by simp [hj])
  · rintro ⟨hx, ht⟩ i j hij hj
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j => exact hx _ (List.getElem_mem (by simpa using hj))
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact ht i j (Nat.lt_of_succ_lt_succ hij) (by simpa using hj)

namespace OrdinaryDiagonal

theorem append_badWL {L : Type} {n : ℕ} {xs ys : List (T L)}
    (hx : BadWL n xs) (hy : BadWL (n + xs.length) ys)
    (hcross : ∀ s ∈ xs, ∀ t ∈ ys, ¬ T.Emb s t) : BadWL n (xs ++ ys) := by
  constructor
  · intro i hi
    by_cases hi' : i < xs.length
    · rw [List.getElem_append_left hi']; exact hx.size_le i hi'
    · simp only [List.length_append] at hi
      rw [List.getElem_append_right (by omega)]
      have := hy.size_le (i - xs.length) (by omega)
      omega
  · intro i j hj hij
    simp only [List.length_append] at hj
    by_cases hj' : j < xs.length
    · rw [List.getElem_append_left (hij.trans hj'), List.getElem_append_left hj']
      exact hx.no_emb i j hj' hij
    · rw [List.getElem_append_right (by omega : xs.length ≤ j)]
      by_cases hi' : i < xs.length
      · rw [List.getElem_append_left hi']
        exact hcross _ (List.getElem_mem _) _ (List.getElem_mem _)
      · rw [List.getElem_append_right (by omega : xs.length ≤ i)]
        exact hy.no_emb _ _ (by omega) (by omega)

theorem child_emb {L : Type} {s t : T L} (h : T.Emb s t) :
    ∀ a cs, s = .node a cs → ∀ c ∈ cs, T.Emb c t := by
  induction h with
  | sub hm _ ih => exact fun a cs he c hc => .sub hm (ih a cs he c hc)
  | root a ss ts f _ he _ =>
    rintro _ _ heq c hc
    cases heq
    obtain ⟨i, rfl⟩ := List.get_of_mem hc
    exact .sub (List.get_mem _ _) (he i)

def wrap {L : Type} (a : L) (s : T L) : T L := .node a [s]

theorem wrap_reflect {L : Type} (a : L) {s t : T L}
    (h : T.Emb (wrap a s) (wrap a t)) : T.Emb s t := by
  cases h with
  | sub hm he =>
    obtain rfl := List.mem_singleton.mp hm
    exact child_emb he _ _ rfl _ (by simp)
  | root _ _ _ f _ he =>
    have h := he 0
    rw [Fin.eq_zero (f 0)] at h
    exact h

end OrdinaryDiagonal

namespace FDW

theorem mapped_bad {L K : Type} (f : L → K) (g : K → L) (h : ∀ x, g (f x) = x)
    {m : ℕ} {xs : List (T L)} (hx : BadWL m xs) : BadWL m (xs.map (T.map f)) := by
  constructor
  · intro i hi; simpa only [List.getElem_map, size_map] using hx.size_le i (by simpa using hi)
  · intro i j hj hij
    simp only [List.getElem_map]
    exact not_emb_map f g h (hx.no_emb i j (by simpa using hj) hij)

end FDW

end

end TreeLean
