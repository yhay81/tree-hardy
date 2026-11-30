import TreeLean.Proof.Ordinal

/-!
# Descents

A *step* replaces a nonempty sub-multiset `W` of the root's children by children `Y` that each
lie below some member of `W` (Dershowitz–Manna); it strictly lowers the canonical ordinal.
A *descent* of `n` steps at offset `N` is a sequence `F 0, …, F n` of trees joined by steps
with `size (F i) ≤ N + i + 1`. Descents concatenate and survive adding children at the root.
-/

open Ordinal

namespace TreeLean

noncomputable section

variable {L : Type}

/-- Add the children `A` at the root. -/
def ctx (A : List (T L)) : T L → T L
  | .node a cs => .node a (A ++ cs)

theorem sizeL_append (A B : List (T L)) : T.sizeL (A ++ B) = T.sizeL A + T.sizeL B := by
  induction A with
  | nil => simp [T.sizeL]
  | cons t A ih => simp [T.sizeL, ih]; omega

theorem sizeL_replicate (k : Nat) (e : T L) : T.sizeL (List.replicate k e) = k * e.size := by
  induction k with
  | zero => simp [T.sizeL]
  | succ k ih => simp [List.replicate_succ, T.sizeL, ih, Nat.succ_mul]; omega

theorem size_ctx (A : List (T L)) (x : T L) : (ctx A x).size = T.sizeL A + x.size := by
  cases x with | node a cs => simp [ctx, T.size, sizeL_append]; omega

/-- One Dershowitz–Manna step at the root, measured by a valuation `val`: a nonempty
sub-multiset `W` of the root's children is replaced by children `Y`, each below some member
of `W`. -/
def StepV (val : T L → Ordinal.{0}) (x y : T L) : Prop :=
  ∃ a A W Y, x = .node a (A ++ W) ∧ y = .node a (A ++ Y) ∧ W ≠ [] ∧
    ∀ v ∈ Y, ∃ w ∈ W, val v < val w

/-- `DescV val N x y n`: an `n`-step descent from `x` to `y` at offset `N`. -/
def DescV (val : T L → Ordinal.{0}) (N : Nat) (x y : T L) (n : Nat) : Prop :=
  ∃ F : Nat → T L, F 0 = x ∧ F n = y ∧ (∀ i ≤ n, (F i).size ≤ N + i + 1) ∧
    (∀ i < n, StepV val (F i) (F (i + 1)))

section Generic
variable {val : T L → Ordinal.{0}}

theorem StepV.ctx {x y : T L} (B : List (T L)) (h : StepV val x y) :
    StepV val (ctx B x) (ctx B y) := by
  obtain ⟨a, A, W, Y, rfl, rfl, hW, hY⟩ := h
  exact ⟨a, B ++ A, W, Y, by simp [TreeLean.ctx], by simp [TreeLean.ctx], hW, hY⟩

/-- A step at a root whose valuation is the natural `ω`-sum of the children lowers `val`. -/
theorem StepV.lt {r : L} (hS : ∀ C, val (.node r C) = S (C.map val)) {x y : T L}
    (h : StepV val x y) (hx : ∃ C, x = .node r C) : val y < val x ∧ ∃ C, y = .node r C := by
  obtain ⟨a, A, W, Y, rfl, rfl, hW, hY⟩ := h
  obtain ⟨C, hC⟩ := hx
  obtain ⟨rfl, -⟩ := T.node.inj hC
  refine ⟨?_, _, rfl⟩
  rw [hS, hS, List.map_append, List.map_append]
  exact S_lt_of_dm _ _ (by simpa using hW) (fun v hv => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
    obtain ⟨w, hw, hlt⟩ := hY t ht
    exact ⟨val w, List.mem_map_of_mem hw, hlt⟩) _

theorem DescV.refl {N : Nat} {x : T L} (h : x.size ≤ N + 1) : DescV val N x x 0 :=
  ⟨fun _ => x, rfl, rfl, fun i hi => by simp at hi; subst hi; simpa using h, fun i hi => by omega⟩

theorem DescV.step {N : Nat} {x y : T L} (hx : x.size ≤ N + 1) (hy : y.size ≤ N + 2)
    (h : StepV val x y) : DescV val N x y 1 := by
  refine ⟨fun i => if i = 0 then x else y, by simp, by simp, fun i hi => ?_, fun i hi => ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · simpa using hx
    · simpa using hy
  · obtain rfl : i = 0 := by omega
    simpa using h

theorem DescV.trans {N : Nat} {x y z : T L} {n m : Nat} (h1 : DescV val N x y n)
    (h2 : DescV val (N + n) y z m) : DescV val N x z (n + m) := by
  obtain ⟨F, hF0, hFn, hFs, hFd⟩ := h1
  obtain ⟨G, hG0, hGm, hGs, hGd⟩ := h2
  refine ⟨fun i => if i ≤ n then F i else G (i - n), by simp [hF0], ?_, ?_, ?_⟩
  · by_cases hm : m = 0
    · subst hm; simp [hFn, ← hG0]; exact hGm
    · simp [show ¬ (n + m ≤ n) by omega, hGm]
  · intro i hi
    by_cases hin : i ≤ n
    · simp [hin]; exact hFs i hin
    · simp [hin]; have := hGs (i - n) (by omega); omega
  · intro i hi
    by_cases hin : i + 1 ≤ n
    · simp [hin, show i ≤ n by omega]; exact hFd i (by omega)
    · by_cases hin' : i = n
      · subst hin'; simp; rw [hFn, ← hG0]; simpa using hGd 0 (by omega)
      · simp [hin, show ¬ i ≤ n by omega]
        rw [show i + 1 - n = i - n + 1 by omega]; exact hGd (i - n) (by omega)

theorem DescV.mono {N N' : Nat} {x y : T L} {n : Nat} (h : DescV val N x y n) (hN : N ≤ N') :
    DescV val N' x y n := by
  obtain ⟨F, h0, hn, hs, hd⟩ := h
  exact ⟨F, h0, hn, fun i hi => (hs i hi).trans (by omega), hd⟩

theorem DescV.ctx {N : Nat} {x y : T L} {n : Nat} (A : List (T L)) (h : DescV val N x y n) :
    DescV val (N + T.sizeL A) (TreeLean.ctx A x) (TreeLean.ctx A y) n := by
  obtain ⟨F, h0, hn, hs, hd⟩ := h
  refine ⟨fun i => TreeLean.ctx A (F i), by simp [h0], by simp [hn], fun i hi => ?_,
    fun i hi => (hd i hi).ctx A⟩
  rw [size_ctx]; have := hs i hi; omega

/-- A descent from a root whose valuation is the natural `ω`-sum gives pairwise strictly
decreasing values. -/
theorem DescV.pairwise {r : L} (hS : ∀ C, val (.node r C) = S (C.map val)) {N : Nat}
    {x y : T L} {n : Nat} (h : DescV val N x y n) (hx : ∃ C, x = .node r C) :
    ∃ F : Nat → T L, F 0 = x ∧ (∀ i ≤ n, (F i).size ≤ N + i + 1) ∧
      (∀ i j, i < j → j ≤ n → val (F j) < val (F i)) := by
  obtain ⟨F, h0, _, hs, hd⟩ := h
  have hroot : ∀ i ≤ n, ∃ C, F i = .node r C := by
    intro i hi
    induction i with
    | zero => rw [h0]; exact hx
    | succ i ih => exact (StepV.lt hS (hd i (by omega)) (ih (by omega))).2
  refine ⟨F, h0, hs, fun i j hij hj => ?_⟩
  induction j with
  | zero => omega
  | succ j ih =>
    have hlt := (StepV.lt hS (hd j (by omega)) (hroot j (by omega))).1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
    · exact hlt.trans (ih h (by omega))
    · exact hlt

end Generic

/-! ## The unlabelled instance used in M0/M1: valuation `ov` -/

abbrev Step : T L → T L → Prop := StepV ov
abbrev Desc : Nat → T L → T L → Nat → Prop := DescV ov

theorem Step.ov_lt {x y : T L} (h : Step x y) : ov y < ov x := by
  obtain ⟨a, A, W, Y, rfl, rfl, hW, hY⟩ := h
  exact (StepV.lt (r := a) (ov_node a) ⟨a, A, W, Y, rfl, rfl, hW, hY⟩ ⟨_, rfl⟩).1

theorem Desc.refl {N : Nat} {x : T L} (h : x.size ≤ N + 1) : Desc N x x 0 := DescV.refl h
theorem Desc.step {N : Nat} {x y : T L} (hx : x.size ≤ N + 1) (hy : y.size ≤ N + 2)
    (h : Step x y) : Desc N x y 1 := DescV.step hx hy h
theorem Desc.trans {N : Nat} {x y z : T L} {n m : Nat} (h1 : Desc N x y n)
    (h2 : Desc (N + n) y z m) : Desc N x z (n + m) := DescV.trans h1 h2
theorem Desc.mono {N N' : Nat} {x y : T L} {n : Nat} (h : Desc N x y n) (hN : N ≤ N') :
    Desc N' x y n := DescV.mono h hN
theorem Desc.ctx {N : Nat} {x y : T L} {n : Nat} (A : List (T L)) (h : Desc N x y n) :
    Desc (N + T.sizeL A) (TreeLean.ctx A x) (TreeLean.ctx A y) n := DescV.ctx A h

/-- A descent gives pairwise strictly decreasing ordinals. -/
theorem Desc.pairwise {N : Nat} {x y : T Unit} {n : Nat} (h : Desc N x y n) :
    ∃ F : Nat → T Unit, F 0 = x ∧ (∀ i ≤ n, (F i).size ≤ N + i + 1) ∧
      (∀ i j, i < j → j ≤ n → ov (F j) < ov (F i)) :=
  DescV.pairwise (r := ()) (ov_node ()) h (by cases x with | node a C => exact ⟨C, rfl⟩)

theorem not_emb_of_ov_lt {s t : T L} (h : ov t < ov s) : ¬ T.Emb s t :=
  fun e => absurd (ov_mono e) (not_le.2 h)

end

end TreeLean
