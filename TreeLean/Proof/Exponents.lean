import TreeLean.Proof.Descent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exponent trees and the successor / limit steps

We use the trees
* `lf`       – a single vertex (ordinal `0`),
* `star m`   – a root with `m` leaves (ordinal `m`),
* `P3`       – the path with three vertices (ordinal `ω`),
* `D j`      – a root with `j` leaves and one `star 1` (ordinal `ω + j`),

as *exponents*: the tree `node [e]` has ordinal `ω ^ o(e)`. `Good e M n` says that `node [e]`
can be consumed down to a single vertex by a descent of at least `n` steps at offset `M`.
-/

open Ordinal

namespace TreeLean

noncomputable section

abbrev U := T Unit

def lf : U := .node () []
def star (m : Nat) : U := .node () (List.replicate m lf)
def P3 : U := .node () [star 1]
def D (j : Nat) : U := .node () (List.replicate j lf ++ [star 1])

/-- `node [e]` can be consumed by a descent of at least `n` steps at offset `M`. -/
def Good (e : U) (M n : Nat) : Prop := ∃ m, n ≤ m ∧ Desc M (.node () [e]) lf m

theorem Good.le {e : U} {M n n' : Nat} (h : Good e M n) (hn : n' ≤ n) : Good e M n' := by
  obtain ⟨m, hm, hd⟩ := h; exact ⟨m, hn.trans hm, hd⟩

theorem Good.mono {e : U} {M M' n : Nat} (h : Good e M n) (hM : M ≤ M') : Good e M' n := by
  obtain ⟨m, hm, hd⟩ := h; exact ⟨m, hm, hd.mono hM⟩

/-! ## Sizes and ordinals of the basic trees -/

@[simp] theorem size_lf : lf.size = 1 := by simp [lf, T.size, T.sizeL]

@[simp] theorem size_star (m : Nat) : (star m).size = m + 1 := by
  simp [star, T.size, sizeL_replicate]; omega

@[simp] theorem size_P3 : P3.size = 3 := by simp [P3, T.size, T.sizeL]

@[simp] theorem size_D (j : Nat) : (D j).size = j + 3 := by
  simp [D, T.size, sizeL_append, sizeL_replicate, T.sizeL]; omega

theorem size_node1 (e : U) : (T.node () [e]).size = e.size + 1 := by
  simp [T.size, T.sizeL]; omega

theorem size_node_rep (k : Nat) (e : U) :
    (T.node () (List.replicate k e)).size = k * e.size + 1 := by
  simp [T.size, sizeL_replicate]; omega

@[simp] theorem ov_lf : ov lf = 0 := by simp [lf, ov_node]

theorem S_singleton (x : Ordinal.{0}) : S [x] = ω ^ x := by
  unfold S
  rw [sortDesc_eq_of_pairwise (by simp)]
  simp [sumW]

theorem ov_node1 (e : U) : ov (T.node () [e]) = ω ^ ov e := by
  rw [ov_node]; simp [S_singleton]

theorem ov_star (m : Nat) : ov (star m) = S (List.replicate m 0) := by
  rw [star, ov_node, List.map_replicate, ov_lf]

theorem ov_star1 : ov (star 1) = 1 := by
  rw [ov_star]; simp [S_singleton]

theorem ov_P3 : ov P3 = ω := by
  rw [P3, ov_node1, ov_star1, opow_one]

theorem ov_star_lt_P3 (m : Nat) : ov (star m) < ov P3 := by
  rw [ov_star, ov_P3]
  have := S_lt (a := 1) (l := List.replicate m 0) (by simp)
  simpa using this

theorem ov_succ_lt (Bs : List U) : ov (T.node () Bs) < ov (T.node () (lf :: Bs)) := by
  rw [ov_node, ov_node]; simp only [List.map_cons, ov_lf]; exact S_lt_cons _ _

/-! ## Consuming copies -/

/-- The accumulated length after consuming copies one by one. -/
def psi (φ : Nat → Nat) (B T : Nat) : Nat := T + φ (B + T)

theorem psi_mono {φ : Nat → Nat} (hφ : Monotone φ) (B : Nat) : Monotone (psi φ B) :=
  fun a b h => by unfold psi; have := hφ (show B + a ≤ B + b by omega); omega

theorem le_psi (φ : Nat → Nat) (B T : Nat) : T ≤ psi φ B T := by unfold psi; omega

theorem le_iterate_psi (φ : Nat → Nat) (B : Nat) : ∀ k T, T ≤ (psi φ B)^[k] T
  | 0, T => le_rfl
  | k + 1, T => by
    rw [Function.iterate_succ_apply']
    exact (le_iterate_psi φ B k T).trans (le_psi _ _ _)

/-- Consuming `K` copies of `e'` placed at the root. -/
theorem rep (e' : U) (θ B : Nat) (φ : Nat → Nat) (hφ : Monotone φ) (hθ : θ ≤ B)
    (H : ∀ O, θ ≤ O → Good e' O (φ O)) :
    ∀ K M Tm, Tm + B + K * e'.size ≤ M + e'.size →
      ∃ n, (psi φ B)^[K] Tm ≤ Tm + n ∧ Desc M (.node () (List.replicate K e')) lf n := by
  intro K
  induction K with
  | zero =>
    intro M Tm _
    exact ⟨0, by simp, Desc.refl (by simp [lf, T.size, T.sizeL])⟩
  | succ K ih =>
    intro M Tm hcond
    set s := e'.size
    have hO : Tm + B ≤ M - K * s := by
      have : (K + 1) * s = K * s + s := by ring
      omega
    obtain ⟨n1, hn1, hd1⟩ := H (M - K * s) (by omega)
    have hd1' := hd1.ctx (List.replicate K e')
    have hM : M - K * s + T.sizeL (List.replicate K e') = M := by
      rw [sizeL_replicate]
      change M - K * s + K * s = M
      have : (K + 1) * s = K * s + s := by ring
      omega
    rw [hM] at hd1'
    have e1 : ctx (List.replicate K e') (T.node () [e']) = T.node () (List.replicate (K + 1) e') := by
      simp [ctx, List.replicate_succ']
    have e2 : ctx (List.replicate K e') lf = T.node () (List.replicate K e') := by
      simp [ctx, lf]
    rw [e1, e2] at hd1'
    obtain ⟨n2, hn2, hd2⟩ := ih (M + n1) (Tm + n1) (by
      have : (K + 1) * s = K * s + s := by ring
      omega)
    refine ⟨n1 + n2, ?_, hd1'.trans hd2⟩
    rw [Function.iterate_succ_apply]
    have hstep : psi φ B Tm ≤ Tm + n1 := by
      unfold psi
      have := hφ (show B + Tm ≤ M - K * s by omega)
      omega
    have := (Monotone.iterate (psi_mono hφ B) K) hstep
    omega

/-- **Successor step.** `ω^{β+1} → ω^β · K`, then consume the `K` copies. -/
theorem succ_good (Bs : List U) (θ B : Nat) (φ : Nat → Nat) (hφ : Monotone φ) (hθ : θ ≤ B)
    (H : ∀ O, θ ≤ O → Good (.node () Bs) O (φ O)) (K M : Nat)
    (hK : 1 + K * (T.node () Bs).size ≤ M + 2) (hM : (T.node () Bs).size + 2 ≤ M + 1)
    (hB : B + K * (T.node () Bs).size ≤ M + 1 + (T.node () Bs).size) :
    Good (.node () (lf :: Bs)) M (1 + (psi φ B)^[K] 0) := by
  set e' : U := .node () Bs
  have hstep : Desc M (T.node () [T.node () (lf :: Bs)]) (T.node () (List.replicate K e')) 1 := by
    apply Desc.step
    · rw [size_node1]; simp [e', T.size, T.sizeL] at hM ⊢; omega
    · rw [size_node_rep]; omega
    · refine ⟨(), [], [T.node () (lf :: Bs)], List.replicate K e', rfl, rfl, by simp, ?_⟩
      intro v hv
      exact ⟨_, List.mem_singleton_self _, (List.eq_of_mem_replicate hv) ▸ ov_succ_lt Bs⟩
  obtain ⟨n, hn, hd⟩ := rep e' θ B φ hφ hθ H K (M + 1) 0 (by omega)
  exact ⟨1 + n, by omega, hstep.trans hd⟩

/-- **Limit step.** `ω^ω → ω^k`. -/
theorem lim_good (k M n : Nat) (hk : k ≤ M) (hM : 3 ≤ M) (h : Good (star k) (M + 1) n) :
    Good P3 M (1 + n) := by
  obtain ⟨m, hm, hd⟩ := h
  have hstep : Desc M (T.node () [P3]) (T.node () [star k]) 1 := by
    apply Desc.step
    · rw [size_node1, size_P3]; omega
    · rw [size_node1, size_star]; omega
    · exact ⟨(), [], [P3], [star k], rfl, rfl, by simp, by simpa using ov_star_lt_P3 k⟩
  exact ⟨1 + m, by omega, hstep.trans hd⟩

/-! ## The first levels -/

theorem good_lf (O : Nat) (hO : 1 ≤ O) : Good lf O 1 := by
  refine ⟨1, le_rfl, Desc.step ?_ ?_ ?_⟩
  · rw [size_node1]; simpa using hO
  · simp
  · exact ⟨(), [], [lf], [], rfl, rfl, by simp, by simp⟩

theorem star_succ (m : Nat) : star (m + 1) = .node () (lf :: List.replicate m lf) := by
  simp [star, List.replicate_succ]

/-- `ω` is consumed in `M + 2` steps. -/
theorem good_star1 (M : Nat) (hM : 2 ≤ M) : Good (star 1) M (M + 2) := by
  have h := succ_good [] 1 1 (fun _ => 1) (fun _ _ _ => le_rfl) le_rfl
    (fun O hO => by simpa [lf] using good_lf O hO) (M + 1) M
    (by simp [T.size, T.sizeL]; omega) (by simp [T.size, T.sizeL]; omega)
    (by simp [T.size, T.sizeL]; omega)
  have hit : ∀ k Tm, (psi (fun _ => 1) 1)^[k] Tm = Tm + k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => intro Tm; rw [Function.iterate_succ_apply', ih]; simp [psi]; omega
  rw [hit] at h
  have e : star 1 = .node () (lf :: []) := by simp [star]
  rw [e]; exact h.le (by omega)

theorem pow_two_le_iterate (f : Nat → Nat) (hf : ∀ T, 2 * T + 1 ≤ f T) :
    ∀ k, 2 ^ k ≤ f^[k] 0 + 1
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', pow_succ]
    have := pow_two_le_iterate f hf k
    have := hf (f^[k] 0)
    omega

theorem three_pow_le (y : Nat) (hy : 1 ≤ y) : 3 ^ y + 1 ≤ 2 ^ (2 * y) := by
  obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
  clear hy
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h4 : 2 ^ (2 * (k + 1 + 1)) = 2 ^ (2 * (k + 1)) * 4 := by
      rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by ring, pow_add]; norm_num
    have h3 : 3 ^ (k + 1 + 1) = 3 ^ (k + 1) * 3 := pow_succ _ _
    omega

/-- `ω^2` with budget `M`: at least `3^y` steps whenever `4y ≤ M + 1`. -/
theorem good_star2 (M y : Nat) (hy : 1 ≤ y) (hM : 4 * y ≤ M + 1) : Good (star 2) M (3 ^ y) := by
  have e : star 2 = .node () (lf :: [lf]) := by simp [star, List.replicate_succ]
  have e1 : (T.node () [lf] : U) = star 1 := by simp [star]
  have h := succ_good [lf] 2 (M + 3 - 4 * y) (fun O => O + 2) (fun a b h => by simp; omega)
    (by omega) (fun O hO => by rw [e1]; exact good_star1 O hO) (2 * y) M
    (by simp [T.size, T.sizeL]; omega) (by simp [T.size, T.sizeL]; omega)
    (by simp [T.size, T.sizeL]; omega)
  have hb := pow_two_le_iterate (psi (fun O => O + 2) (M + 3 - 4 * y))
    (fun T => by simp [psi]; omega) (2 * y)
  have := three_pow_le y hy
  rw [e]; exact h.le (by omega)

end

end TreeLean
