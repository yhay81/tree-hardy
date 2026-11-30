import TreeLean.Proof.Levels
import TreeLean.Proof.ONoteTree
import TreeLean.Proof.Reach

/-!
# M1, part 1: tools for the general descent theorem below ε₀

* sizes along Mathlib's fundamental sequences (`fs_size`);
* consuming copies with a *reach* guarantee (`rep_reach`, `succ_reach`);
* the booster: consuming `ω^a` with `a ≥ 3` from offset `O` takes at least `3↑↑((O+1)/23)`
  steps, which is at least `4^(2O+2)` once `O ≥ 91`.
-/

open Ordinal ONote

namespace TreeLean

noncomputable section

theorem sz_aux1 (X Y i k : ℕ) (hY : Y ≤ (i + 1) * X) :
    (k + 1) * X + Y + 1 ≤ (i + 1) * ((k + 2) * X + 1) := by
  have : (k + 1) * X ≤ (i + 1) * ((k + 1) * X) := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

theorem sz_aux2 (A B Y i m : ℕ) (hY : Y ≤ (i + 1) * B) : m * A + Y ≤ (i + 1) * (m * A + B) := by
  have : m * A ≤ (i + 1) * (m * A) := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

theorem size_toTree_zero : (toTree 0).size = 1 := by simp [toTree, lf, T.size, T.sizeL]

theorem fs_zero_eq {b : ONote} (h : fundamentalSequence b = Sum.inl none) : b = 0 := by
  have := fundamentalSequence_has_prop b; rw [h] at this; exact this

theorem fs_size : ∀ o : ONote,
    (∀ a, fundamentalSequence o = Sum.inl (some a) → (toTree o).size = (toTree a).size + 1) ∧
    (∀ f, fundamentalSequence o = Sum.inr f → ∀ i, (toTree (f i)).size ≤ (i + 1) * (toTree o).size)
  | .zero => by simp [fundamentalSequence]
  | .oadd a m b => by
    obtain ⟨IHa1, IHa2⟩ := fs_size a
    obtain ⟨IHb1, IHb2⟩ := fs_size b
    have hs : ∀ e (n : ℕ+) c, (toTree (.oadd e n c)).size = n * (toTree e).size + (toTree c).size :=
      size_toTree_oadd
    have hpos : ∀ x : ONote, 1 ≤ (toTree x).size := fun x => by
      cases h : toTree x with | node _ cs => simp [T.size]
    rcases hb : fundamentalSequence b with (_ | b') | f
    · have hb0 := fs_zero_eq hb; subst hb0
      rcases ha : fundamentalSequence a with (_ | a') | g
      · have ha0 := fs_zero_eq ha; subst ha0
        rcases hm : m.natPred with _ | k
        · have hm1 : (m : ℕ) = 1 := by rw [← PNat.natPred_add_one m, hm]
          constructor
          · intro c hc
            simp [fundamentalSequence, hb, ha, hm] at hc; subst hc
            rw [hs, hm1]; simp [size_toTree_zero]
          · intro f hf; simp [fundamentalSequence, hb, ha, hm] at hf
        · have hmk : (m : ℕ) = k + 2 := by rw [← PNat.natPred_add_one m, hm]
          constructor
          · intro c hc
            simp [fundamentalSequence, hb, ha, hm] at hc; subst hc
            rw [hs, hs, hmk]; simp [size_toTree_zero]
          · intro f hf; simp [fundamentalSequence, hb, ha, hm] at hf
      · have h1 := IHa1 a' ha
        rcases hm : m.natPred with _ | k
        · have hm1 : (m : ℕ) = 1 := by rw [← PNat.natPred_add_one m, hm]
          constructor
          · intro c hc; simp [fundamentalSequence, hb, ha, hm] at hc
          · intro f hf i
            simp [fundamentalSequence, hb, ha, hm] at hf; subst hf
            simp only [hs, hm1, size_toTree_zero, Nat.succPNat_coe]
            nlinarith
        · have hmk : (m : ℕ) = k + 2 := by rw [← PNat.natPred_add_one m, hm]
          constructor
          · intro c hc; simp [fundamentalSequence, hb, ha, hm] at hc
          · intro f hf i
            simp [fundamentalSequence, hb, ha, hm] at hf; subst hf
            simp only [hs, hmk, size_toTree_zero, Nat.succPNat_coe]
            have := sz_aux1 (toTree a).size ((i + 1) * (toTree a').size) i k
              (Nat.mul_le_mul_left _ (by omega))
            omega
      · rcases hm : m.natPred with _ | k
        · have hm1 : (m : ℕ) = 1 := by rw [← PNat.natPred_add_one m, hm]
          constructor
          · intro c hc; simp [fundamentalSequence, hb, ha, hm] at hc
          · intro f hf i
            simp [fundamentalSequence, hb, ha, hm] at hf; subst hf
            have := IHa2 g ha i
            simp only [hs, hm1, size_toTree_zero, PNat.one_coe]
            nlinarith
        · have hmk : (m : ℕ) = k + 2 := by rw [← PNat.natPred_add_one m, hm]
          constructor
          · intro c hc; simp [fundamentalSequence, hb, ha, hm] at hc
          · intro f hf i
            simp [fundamentalSequence, hb, ha, hm] at hf; subst hf
            have := IHa2 g ha i
            simp only [hs, hmk, size_toTree_zero, Nat.succPNat_coe, PNat.one_coe, Nat.succ_eq_add_one]
            have := sz_aux1 (toTree a).size (toTree (g i)).size i k this
            omega
    · have h1 := IHb1 b' hb
      constructor
      · intro c hc
        simp [fundamentalSequence, hb] at hc; subst hc
        rw [hs, hs]; omega
      · intro f hf; simp [fundamentalSequence, hb] at hf
    · constructor
      · intro c hc; simp [fundamentalSequence, hb] at hc
      · intro g hg i
        simp [fundamentalSequence, hb] at hg; subst hg
        have := IHb2 f hb i
        rw [hs, hs]
        exact sz_aux2 _ _ _ i _ this


/-! ## Consuming copies with a reach guarantee -/

/-- Consuming `K` copies of `e'`, when each copy started at inner offset `O ≥ θ` is guaranteed
to reach offset `ρ O` (instance of `rep_reachV`). -/
theorem rep_reach (e' : U) (θ : ℕ) (ρ : ℕ → ℕ) (hρ : Monotone ρ) (hinf : ∀ O, O ≤ ρ O)
    (H : ∀ O, θ ≤ O → Good e' O (ρ O - O)) :
    ∀ K M B, θ ≤ B → B + (K - 1) * e'.size ≤ M →
      ∃ n, ρ^[K] B ≤ M + n ∧ Desc M (.node () (List.replicate K e')) lf n :=
  rep_reachV (val := ov) (r := ()) e' θ ρ hρ hinf H

/-- Successor step in reach form (instance of `succ_reachV`). -/
theorem succ_reach (e' e : U) (hsz : e.size = e'.size + 1) (hov : ov e' < ov e)
    (θ : ℕ) (ρ : ℕ → ℕ) (hρ : Monotone ρ) (hinf : ∀ O, O ≤ ρ O)
    (H : ∀ O, θ ≤ O → Good e' O (ρ O - O)) (K M B : ℕ)
    (hK : 1 + K * e'.size ≤ M + 2) (hM : e'.size + 2 ≤ M + 1) (hθ : θ ≤ B)
    (hB : B + (K - 1) * e'.size ≤ M + 1) : Good e M (ρ^[K] B - M) :=
  succ_reachV (val := ov) (r := ()) e' e hsz hov θ ρ hρ hinf H K M B hK hM hθ hB

/-! ## Arithmetic for the booster -/

theorem mul_two_pow_le (Z : ℕ) (hZ : 128 ≤ Z) : Z * 2 ^ 92 ≤ 2 ^ Z := by
  induction Z, hZ using Nat.le_induction with
  | base => norm_num
  | succ Z hZ ih =>
    have h92 : 2 ^ 92 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show 2 ^ (Z + 1) = 2 ^ Z * 2 from pow_succ 2 Z]
    generalize (2 : ℕ) ^ 92 = P at h92 ih ⊢
    nlinarith

theorem tower_big : ∀ y, 4 ≤ y → 16 ^ (23 * (y + 1)) ≤ a 2 y := by
  intro y hy
  induction y, hy using Nat.le_induction with
  | base =>
    have h1 : a 2 1 = 3 := a_one_arg 2
    have h2 : a 2 2 = 27 := by rw [show (2 : ℕ) = 1 + 1 from rfl, a_two_succ, h1]; norm_num
    have h3 : a 2 3 = 3 ^ 27 := by rw [show (3 : ℕ) = 2 + 1 from rfl, a_two_succ, h2]
    rw [show (4 : ℕ) = 3 + 1 from rfl, a_two_succ]
    calc 16 ^ (23 * (3 + 1 + 1)) = (2 ^ 4) ^ (23 * (3 + 1 + 1)) := by norm_num
      _ = 2 ^ (4 * (23 * (3 + 1 + 1))) := (pow_mul 2 4 _).symm
      _ ≤ 2 ^ 500 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      _ ≤ 3 ^ 500 := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 3 ^ (a 2 3) := Nat.pow_le_pow_right (by norm_num) (by rw [h3]; norm_num)
  | succ y hy ih =>
    rw [a_two_succ]
    have e : 16 ^ (23 * (y + 1 + 1)) = 16 ^ (23 * (y + 1)) * 2 ^ 92 := by
      rw [show 23 * (y + 1 + 1) = 23 * (y + 1) + 23 by ring, pow_add]; norm_num
    have hZ : 128 ≤ 16 ^ (23 * (y + 1)) := by
      calc 128 ≤ 16 ^ 2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [e]
    generalize 16 ^ (23 * (y + 1)) = Z at hZ ih ⊢
    calc Z * 2 ^ 92 ≤ 2 ^ Z := mul_two_pow_le Z hZ
      _ ≤ 3 ^ Z := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 3 ^ (a 2 y) := Nat.pow_le_pow_right (by norm_num) ih

/-- The booster value dominates `4^(2O+2)`. -/
theorem booster_big (O : ℕ) (hO : 91 ≤ O) : 4 ^ (2 * O + 2) ≤ a 2 ((O + 1) / 23) := by
  have h := tower_big ((O + 1) / 23) (by omega)
  calc 4 ^ (2 * O + 2) = 16 ^ (O + 1) := by
        rw [show 2 * O + 2 = 2 * (O + 1) by ring, pow_mul]; norm_num
    _ ≤ 16 ^ (23 * ((O + 1) / 23 + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ _ := h

theorem Cc_one : Cc 1 = 23 := rfl

/-! ## The booster -/

theorem ov_star_eq (m : ℕ) : ov (star m) = m := by
  rw [ov_star, ← List.append_nil (List.replicate m 0), S_rep_append 0 [] (by simp)]; simp

theorem toTree_ofNat (k : ℕ) : toTree (ofNat k) = star k := by
  cases k with
  | zero => rfl
  | succ k => simp [toTree, star, kids, lf]

theorem good_star3 (O : ℕ) (hO : 22 ≤ O) : Good (star 3) O (a 2 ((O + 1) / 23)) :=
  V 1 _ O (by omega) (by rw [Cc_one, mul_comm]; exact Nat.div_mul_le_self _ _)

/-- Consuming `ω^p` with `p ≥ 3` takes at least `3↑↑((O+1)/23)` steps. -/
theorem booster (p : ONote) [NF p] (h3 : (3 : Ordinal.{0}) ≤ ONote.repr p) (O : ℕ) (hO : 22 ≤ O)
    (hsz : (toTree p).size ≤ O) :
    Good (toTree p) O (a 2 ((O + 1) / 23)) := by
  rcases h3.lt_or_eq with h3 | h3
  · have hstep : Desc O (T.node () [toTree p]) (T.node () [star 3]) 1 := by
      apply Desc.step
      · rw [size_node1]
        omega
      · rw [size_node1, size_star]; omega
      · refine ⟨(), [], [toTree p], [star 3], rfl, rfl, by simp, ?_⟩
        intro v hv
        rw [List.mem_singleton] at hv; subst hv
        exact ⟨toTree p, List.mem_singleton_self _, by rw [ov_star_eq, ov_toTree]; exact_mod_cast h3⟩
    obtain ⟨m, hm, hd⟩ := good_star3 (O + 1) (by omega)
    refine ⟨1 + m, ?_, hstep.trans hd⟩
    have := a_mono 2 (Nat.div_le_div_right (show O + 1 ≤ O + 1 + 1 by omega) (c := 23))
    omega
  · have hp : p = ofNat 3 := by rw [← repr_inj]; simpa using h3.symm
    subst hp
    rw [toTree_ofNat]; exact good_star3 O hO

end

end TreeLean
