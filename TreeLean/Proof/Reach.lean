import TreeLean.Proof.Descent
import TreeLean.Proof.Invariants

/-!
# Consuming exponent trees, for an arbitrary valuation

`GoodV val r e M n`: the tree `node r [e]` (one exponent `e` under a root labelled `r`) can be
consumed down to the bare root by a descent of at least `n` steps at offset `M`.

`rep_reachV` consumes `K` copies of an exponent when each copy started at offset `O ≥ θ` is
guaranteed to reach offset `ρ O`; `succ_reachV` first trades one exponent `e` for `K` copies
of a smaller `e'` with one more vertex. Nothing here depends on the valuation beyond the single
comparison `val e' < val e`.
-/

open Ordinal

namespace TreeLean

noncomputable section

variable {L : Type} {val : T L → Ordinal.{0}} {r : L}

/-- `node r [e]` can be consumed by a descent of at least `n` steps at offset `M`. -/
def GoodV (val : T L → Ordinal.{0}) (r : L) (e : T L) (M n : Nat) : Prop :=
  ∃ m, n ≤ m ∧ DescV val M (.node r [e]) (.node r []) m

theorem GoodV.le {e : T L} {M n n' : Nat} (h : GoodV val r e M n) (hn : n' ≤ n) :
    GoodV val r e M n' := by
  obtain ⟨m, hm, hd⟩ := h; exact ⟨m, hn.trans hm, hd⟩

theorem GoodV.mono {e : T L} {M M' n : Nat} (h : GoodV val r e M n) (hM : M ≤ M') :
    GoodV val r e M' n := by
  obtain ⟨m, hm, hd⟩ := h; exact ⟨m, hm, hd.mono hM⟩

theorem size_root1 (a : L) (e : T L) : (T.node a [e]).size = e.size + 1 := by
  simp [T.size, T.sizeL]; omega

theorem size_root_rep (a : L) (k : Nat) (e : T L) :
    (T.node a (List.replicate k e)).size = k * e.size + 1 := by
  simp [T.size, sizeL_replicate]; omega

theorem rep_reachV (e' : T L) (θ : ℕ) (ρ : ℕ → ℕ) (hρ : Monotone ρ) (hinf : ∀ O, O ≤ ρ O)
    (H : ∀ O, θ ≤ O → GoodV val r e' O (ρ O - O)) :
    ∀ K M B, θ ≤ B → B + (K - 1) * e'.size ≤ M →
      ∃ n, ρ^[K] B ≤ M + n ∧ DescV val M (.node r (List.replicate K e')) (.node r []) n := by
  intro K
  induction K with
  | zero =>
    intro M B _ hB
    exact ⟨0, by simpa using hB, DescV.refl (by simp [T.size, T.sizeL])⟩
  | succ K ih =>
    intro M B hθ hB
    set s := e'.size
    have hKs : K * s ≤ M := by
      have : (K + 1 - 1) * s = K * s := by simp
      omega
    obtain ⟨n1, hn1, hd1⟩ := H (M - K * s) (by simp at hB; omega)
    have hd1' := hd1.ctx (List.replicate K e')
    have hM : M - K * s + T.sizeL (List.replicate K e') = M := by
      rw [sizeL_replicate]; change M - K * s + K * s = M; omega
    rw [hM] at hd1'
    have e1 : ctx (List.replicate K e') (T.node r [e']) =
        T.node r (List.replicate (K + 1) e') := by
      simp [ctx, List.replicate_succ']
    have e2 : ctx (List.replicate K e') (T.node r []) = T.node r (List.replicate K e') := by
      simp [ctx]
    rw [e1, e2] at hd1'
    have hρB : ρ B ≤ ρ (M - K * s) := hρ (by simp at hB; omega)
    have hρO : ρ (M - K * s) ≤ M - K * s + n1 := by omega
    obtain ⟨n2, hn2, hd2⟩ := ih (M + n1) (ρ B) ((hθ.trans (hinf B))) (by
      have : (K - 1) * s ≤ K * s := Nat.mul_le_mul_right _ (by omega)
      omega)
    refine ⟨n1 + n2, ?_, hd1'.trans hd2⟩
    rw [Function.iterate_succ_apply]; omega

/-- Successor step in reach form: `ω^{β+1} → ω^β · K`, then consume the copies. -/
theorem succ_reachV (e' e : T L) (hsz : e.size = e'.size + 1) (hov : val e' < val e)
    (θ : ℕ) (ρ : ℕ → ℕ) (hρ : Monotone ρ) (hinf : ∀ O, O ≤ ρ O)
    (H : ∀ O, θ ≤ O → GoodV val r e' O (ρ O - O)) (K M B : ℕ)
    (hK : 1 + K * e'.size ≤ M + 2) (hM : e'.size + 2 ≤ M + 1) (hθ : θ ≤ B)
    (hB : B + (K - 1) * e'.size ≤ M + 1) : GoodV val r e M (ρ^[K] B - M) := by
  have hstep : DescV val M (T.node r [e]) (T.node r (List.replicate K e')) 1 := by
    apply DescV.step
    · rw [size_root1]; omega
    · rw [size_root_rep]; omega
    · refine ⟨r, [], [e], List.replicate K e', rfl, rfl, by simp, ?_⟩
      intro v hv
      exact ⟨e, List.mem_singleton_self _, (List.eq_of_mem_replicate hv) ▸ hov⟩
  obtain ⟨n, hn, hd⟩ := rep_reachV e' θ ρ hρ hinf H K (M + 1) B hθ hB
  exact ⟨1 + n, by omega, hstep.trans hd⟩

/-! ## Transport along a relabelling -/

/-- Relabelling preserves sizes and steps, provided the valuations agree. -/
theorem DescV.map {L' : Type} {val' : T L' → Ordinal.{0}} (g : L → L')
    (hval : ∀ t, val' (t.map g) = val t) {N : Nat} {x y : T L} {n : Nat}
    (h : DescV val N x y n) : DescV val' N (x.map g) (y.map g) n := by
  obtain ⟨F, h0, hn, hs, hd⟩ := h
  refine ⟨fun i => (F i).map g, by simp [h0], by simp [hn], fun i hi => ?_, fun i hi => ?_⟩
  · rw [size_map]; exact hs i hi
  · obtain ⟨a, A, W, Y, hx, hy, hW, hY⟩ := hd i hi
    refine ⟨g a, A.map (T.map g), W.map (T.map g), Y.map (T.map g), ?_, ?_, by simpa using hW, ?_⟩
    · show T.map g (F i) = _; rw [hx]; simp [T.map, T.mapL_eq]
    · show T.map g (F (i + 1)) = _; rw [hy]; simp [T.map, T.mapL_eq]
    · intro v' hv'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
      obtain ⟨w, hw, hlt⟩ := hY v hv
      exact ⟨w.map g, List.mem_map_of_mem hw, by rw [hval, hval]; exact hlt⟩

theorem GoodV.map {L' : Type} {val' : T L' → Ordinal.{0}} (g : L → L')
    (hval : ∀ t, val' (t.map g) = val t) {e : T L} {M n : Nat} (h : GoodV val r e M n) :
    GoodV val' (g r) (e.map g) M n := by
  obtain ⟨m, hm, hd⟩ := h
  refine ⟨m, hm, ?_⟩
  have := hd.map g hval
  simpa [T.map, T.mapL_eq] using this

end

end TreeLean
