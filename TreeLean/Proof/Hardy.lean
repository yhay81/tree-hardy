import TreeLean.Proof.HardyTools
import Mathlib.Tactic.IntervalCases

/-!
# M1: consuming `ω^α` dominates Mathlib's fast-growing hierarchy below ε₀

For every notation `α` in Cantor normal form and every `n`, consuming the tree of `ω^α` from
offset `Ψ |α| n = 4^(|α|+n+10)` reaches offset at least `fastGrowing α n` (Mathlib's
`ONote.fastGrowing`, i.e. the Wainer hierarchy with `ω^{β+1}[i] = ω^β·(i+1)`).

The proof follows the fundamental sequence of `α`. No monotonicity of `fastGrowing` in its
argument is used: before each recursive call, a copy of `ω^3` ("booster") raises the offset
to the budget required by the smaller ordinal.
-/

open Ordinal ONote

namespace TreeLean

noncomputable section

/-- Budget for consuming `ω^α` with `|α| = s` up to `f_α(n)`. -/
def Ψ (s n : ℕ) : ℕ := 4 ^ (s + n + 10)

/-- The number of vertices of the tree of `o`. -/
abbrev sz (o : ONote) : ℕ := (toTree o).size

theorem poly_le_Ψ (s n : ℕ) : 4 * ((n + 1) * s) + 4 * n + 200 ≤ Ψ s n := by
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
  have h3 : (n + 1) * s ≤ 2 ^ (n + s) := by rw [pow_add]; exact Nat.mul_le_mul h1 h2
  have h4 : n ≤ 2 ^ (n + s) := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h5 : 1 ≤ 2 ^ (n + s) := Nat.one_le_two_pow
  have h6 : 2 ^ (n + s) * 2 ^ 8 ≤ Ψ s n := by
    unfold Ψ
    rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize 2 ^ (n + s) = X at h3 h4 h5 h6
  norm_num at h6
  omega

theorem lin_le_Ψ (s n : ℕ) : 1000 * (n + 1) ≤ Ψ s n := by
  have h1 : n + 1 ≤ 4 ^ n := by
    have := (Nat.lt_two_pow_self (n := n)); have := Nat.pow_le_pow_left (show 2 ≤ 4 by norm_num) n
    omega
  have h2 : 4 ^ 10 * 4 ^ n ≤ Ψ s n := by
    unfold Ψ; rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize 4 ^ n = X at h1 h2
  norm_num at h2
  omega

theorem Ψ_succ (s n : ℕ) : Ψ (s + 1) n = 4 * Ψ s n := by
  unfold Ψ; rw [show s + 1 + n + 10 = (s + n + 10) + 1 by ring, pow_succ]; ring

theorem le_pow4 (x y : ℕ) (h : x ≤ y) : 4 ^ x ≤ 4 ^ y := Nat.pow_le_pow_right (by norm_num) h

theorem sz_pos (o : ONote) : 1 ≤ sz o := by
  cases h : toTree o with | node _ cs => simp [sz, h, T.size]

/-! ## Small base cases: `ω^1`, `ω^2`, `ω^3` -/

theorem iter_double (n : ℕ) : ∀ k, (fun x => 2 * x)^[k] n = 2 ^ k * n
  | 0 => by simp
  | k + 1 => by rw [Function.iterate_succ_apply', iter_double n k, pow_succ]; ring

theorem iter_f2_le (j : ℕ) (hj : 1 ≤ j) : ∀ k x, x ≤ a 2 j →
    (fun y => 2 ^ y * y)^[k] x ≤ a 2 (j + 2 * k)
  | 0, x, h => by simpa using h
  | k + 1, x, h => by
    rw [Function.iterate_succ_apply']
    have ih := iter_f2_le j hj k x h
    set Z := a 2 (j + 2 * k)
    set y := (fun y => 2 ^ y * y)^[k] x
    have e : a 2 (j + 2 * (k + 1)) = 3 ^ (3 ^ Z) := by
      rw [show j + 2 * (k + 1) = (j + 2 * k) + 1 + 1 by ring, a_two_succ, a_two_succ]
    rw [e]
    calc 2 ^ y * y ≤ 2 ^ y * 2 ^ y := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 4 ^ y := by rw [← mul_pow]; norm_num
      _ ≤ 4 ^ Z := le_pow4 _ _ ih
      _ ≤ 9 ^ Z := Nat.pow_le_pow_left (by norm_num) _
      _ = 3 ^ (2 * Z) := by rw [pow_mul]; norm_num
      _ ≤ 3 ^ (3 ^ Z) := Nat.pow_le_pow_right (by norm_num) (by
          have := three_mul_le_a 1 Z; rw [a_one] at this; omega)

/-! ## The main theorem -/

theorem hardy_lower (α : ONote) [hα : NF α] :
    ∀ n, Good (toTree α) (Ψ (sz α) n) (fastGrowing α n - Ψ (sz α) n) := by
  have hp := fundamentalSequence_has_prop α
  rcases e : fundamentalSequence α with (_ | p) | f
  · ---------------------------------------------------------------- zero
    rw [e] at hp
    intro n
    rw [fastGrowing_zero' α e]
    subst hp
    have := poly_le_Ψ (sz 0) n
    exact (good_lf _ (by omega)).le (by simp; omega)
  · ---------------------------------------------------------------- successor
    rw [e] at hp
    haveI : NF p := hp.2 hα
    have hlt : p < α := by rw [lt_def, hp.1]; exact Order.lt_succ _
    have IH := hardy_lower p
    have hsz : sz α = sz p + 1 := (fs_size α).1 p e
    have hov : ov (toTree p) < ov (toTree α) := by
      rw [ov_toTree, ov_toTree, hp.1]; exact Order.lt_succ _
    rw [fastGrowing_succ α e]
    by_cases h3 : (3 : Ordinal.{0}) ≤ ONote.repr p
    · set s := sz p with hs
      have hsP : (toTree p).size = s := rfl
      -- the guarantee for one copy: booster or worker
      let W : ℕ → ℕ := fun O =>
        ((Finset.range (O + 1)).filter (fun m => Ψ s m ≤ O)).sup (fastGrowing p)
      let ρ : ℕ → ℕ := fun O => max (O + a 2 ((O + 1) / 23)) (W O)
      have hWmono : Monotone W := fun x y hxy => Finset.sup_mono (by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
        omega)
      have hρ : Monotone ρ := fun x y hxy => by
        have h1 := a_mono 2 (Nat.div_le_div_right (show x + 1 ≤ y + 1 by omega) (c := 23))
        have h2 := hWmono hxy
        simp only [ρ]; omega
      have hinf : ∀ O, O ≤ ρ O := fun O => by simp only [ρ]; omega
      have hW : ∀ O m, Ψ s m ≤ O → fastGrowing p m ≤ W O := fun O m hm => by
        apply Finset.le_sup (f := fastGrowing p)
        simp only [Finset.mem_filter, Finset.mem_range]
        have := poly_le_Ψ s m
        omega
      have H : ∀ O, s + 91 ≤ O → Good (toTree p) O (ρ O - O) := by
        intro O hO
        rcases le_total (O + a 2 ((O + 1) / 23)) (W O) with hle | hle
        · by_cases hne : ((Finset.range (O + 1)).filter (fun m => Ψ s m ≤ O)).Nonempty
          · obtain ⟨m, hm, hval⟩ := Finset.exists_mem_eq_sup _ hne (fastGrowing p)
            simp only [Finset.mem_filter, Finset.mem_range] at hm
            have hρO : ρ O = fastGrowing p m := by
              simp only [ρ, W] at hle ⊢; rw [hval] at hle ⊢; omega
            rw [hρO]
            exact ((IH m).mono hm.2).le (by omega)
          · have hW0 : W O = 0 := by
              simp only [W]; rw [Finset.not_nonempty_iff_eq_empty.1 hne]; rfl
            have hρO : ρ O = O + a 2 ((O + 1) / 23) := by simp only [ρ]; omega
            rw [hρO]
            exact (booster p h3 O (by omega) (by omega)).le (by omega)
        · have hρO : ρ O = O + a 2 ((O + 1) / 23) := by simp only [ρ]; omega
          rw [hρO]
          exact (booster p h3 O (by omega) (by omega)).le (by omega)
      intro n
      beta_reduce
      set M := Ψ (sz α) n with hM
      have hMs : M = 4 * Ψ s n := by rw [hM, hsz, Ψ_succ]
      have hpoly := poly_le_Ψ s n
      set P := 2 * n * s with hPdef
      have hns : P ≤ 2 * ((n + 1) * s) := by rw [hPdef]; nlinarith
      set B := M + 1 - P with hB
      have hBge : Ψ s n ≤ B := by omega
      have hs1 : s ≤ (n + 1) * s := Nat.le_mul_of_pos_left _ (by omega)
      have hpolyB : s + 91 ≤ B := by omega
      have hcopies : (2 * n + 1) * s = P + s := by rw [hPdef]; ring
      have hcopies' : (2 * n + 1 - 1) * s = P := by rw [hPdef, show 2 * n + 1 - 1 = 2 * n by omega]
      refine (succ_reach (toTree p) (toTree α) hsz hov (s + 91) ρ hρ hinf H (2 * n + 1) M B
        (by rw [hsP, hcopies]; omega) (by rw [hsP]; omega) hpolyB
        (by rw [hsP, hcopies']; omega)).le ?_
      -- the invariant: after `2j` copies the offset covers the budget for `f_p^j(n)`
      have inv : ∀ j, Ψ s ((fastGrowing p)^[j] n) ≤ ρ^[2 * j] B := by
        intro j
        induction j with
        | zero => simpa using hBge
        | succ j ih =>
          set O := ρ^[2 * j] B
          set m := (fastGrowing p)^[j] n
          have hX : fastGrowing p m ≤ ρ O := (hW O m ih).trans (le_max_right _ _)
          have hOB : B ≤ O := by
            have : ∀ k, B ≤ ρ^[k] B := fun k => by
              induction k with
              | zero => exact le_rfl
              | succ k ihk => rw [Function.iterate_succ_apply']; exact ihk.trans (hinf _)
            exact this _
          have hXB : B ≤ ρ O := hOB.trans (hinf O)
          have hbig := booster_big (ρ O) (by omega)
          have hρρ : ρ O + a 2 ((ρ O + 1) / 23) ≤ ρ (ρ O) := le_max_left _ _
          rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Function.iterate_succ_apply',
            Function.iterate_succ_apply', Function.iterate_succ_apply']
          calc Ψ s (fastGrowing p m) = 4 ^ (s + fastGrowing p m + 10) := rfl
            _ ≤ 4 ^ (2 * ρ O + 2) := le_pow4 _ _ (by omega)
            _ ≤ ρ (ρ O) := by omega
      have h1 := inv n
      have h2 := poly_le_Ψ s ((fastGrowing p)^[n] n)
      have h3' : ρ^[2 * n] B ≤ ρ^[2 * n + 1] B := by
        rw [Function.iterate_succ_apply']; exact hinf _
      omega
    · -- base cases: `p ∈ {0, 1, 2}`
      have hp3 : ONote.repr p < ((3 : ℕ) : Ordinal.{0}) := by exact_mod_cast lt_of_not_ge h3
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 (hp3.trans (Ordinal.natCast_lt_omega0 3))
      have hk3 : k < 3 := by rw [hk] at hp3; exact_mod_cast hp3
      have hpk : p = ofNat k := by rw [← repr_inj, repr_ofNat]; exact hk
      have hαk : α = ofNat (k + 1) := by
        rw [← repr_inj, repr_ofNat, hp.1, hk]; push_cast; exact Order.succ_eq_add_one _
      subst hpk; subst hαk
      intro n
      beta_reduce
      have hpoly := poly_le_Ψ (sz (ofNat (k + 1))) n
      rw [toTree_ofNat]
      interval_cases k <;> simp only [Nat.reduceAdd] at hpoly ⊢
      · -- `ω^1`
        rw [show ofNat 0 = 0 from rfl, fastGrowing_zero]
        rw [Nat.succ_iterate]
        exact (good_star1 _ (by omega)).le (by omega)
      · -- `ω^2`
        rw [show ofNat 1 = 1 from rfl, fastGrowing_one, iter_double]
        set M := Ψ (sz (ofNat 2)) n
        have hlin := lin_le_Ψ (sz (ofNat 2)) n
        refine (good_star2 M (M / 4) (by omega) (by omega)).le ?_
        calc 2 ^ n * n - M ≤ 2 ^ n * 2 ^ n := by
              have := Nat.mul_le_mul_left (2 ^ n) (Nat.lt_two_pow_self (n := n)).le; omega
          _ = 4 ^ n := by rw [← mul_pow]; norm_num
          _ ≤ 9 ^ n := Nat.pow_le_pow_left (by norm_num) _
          _ = 3 ^ (2 * n) := by rw [pow_mul]; norm_num
          _ ≤ 3 ^ (M / 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      · -- `ω^3`
        rw [show ofNat 2 = 2 from rfl, fastGrowing_two]
        set M := Ψ (sz (ofNat 3)) n
        have hlin := lin_le_Ψ (sz (ofNat 3)) n
        refine (good_star3 M (by omega)).le ?_
        have h1 : n ≤ a 2 (n + 1) := by have := three_mul_le_a 2 (n + 1); omega
        have h2 := iter_f2_le (n + 1) (by omega) n n h1
        have h3 : a 2 (n + 1 + 2 * n) ≤ a 2 ((M + 1) / 23) := a_mono 2 (by omega)
        omega
  · ---------------------------------------------------------------- limit
    rw [e] at hp
    intro n
    rw [fastGrowing_limit α e]
    beta_reduce
    haveI : NF (f n) := (hp.2.1 n).2.2 hα
    have hfn : f n < α := (hp.2.1 n).2.1
    have IH := hardy_lower (f n) n
    set s := sz α
    set t := sz (f n)
    have hsα : (toTree α).size = s := rfl
    have htT : (toTree (f n)).size = t := rfl
    have ht : t ≤ (n + 1) * s := (fs_size α).2 f e n
    set M := Ψ s n
    have hpoly := poly_le_Ψ s n
    have hω : ω ≤ ONote.repr α := omega0_le_of_isSuccLimit hp.1
    have hstep : Desc M (T.node () [toTree α]) (T.node () [toTree (f n), star 3]) 1 := by
      apply Desc.step
      · rw [size_node1]
        have : s ≤ (n + 1) * s := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · simp only [T.size, T.sizeL, size_star]
        change 1 + (t + (1 + 3 + 0)) ≤ M + 2
        omega
      · refine ⟨(), [], [toTree α], [toTree (f n), star 3], rfl, rfl, by simp, ?_⟩
        intro v hv
        refine ⟨toTree α, List.mem_singleton_self _, ?_⟩
        rcases List.mem_pair.1 hv with rfl | rfl
        · rw [ov_toTree, ov_toTree]; exact hfn
        · rw [ov_star_eq, ov_toTree]
          exact lt_of_lt_of_le (by exact_mod_cast Ordinal.natCast_lt_omega0 3) hω
    -- booster in context
    set O := M + 1 - t
    obtain ⟨m2, hm2, d2⟩ := good_star3 O (by omega)
    have d2' := d2.ctx [toTree (f n)]
    have hO : O + T.sizeL [toTree (f n)] = M + 1 := by simp [T.sizeL]; omega
    rw [hO] at d2'
    have e1 : ctx [toTree (f n)] (T.node () [star 3]) = T.node () [toTree (f n), star 3] := by
      simp [ctx]
    have e2 : ctx [toTree (f n)] lf = T.node () [toTree (f n)] := by simp [ctx, lf]
    rw [e1, e2] at d2'
    have hbig := booster_big O (by omega)
    have hbud : Ψ t n ≤ M + 1 + m2 := by
      calc Ψ t n = 4 ^ (t + n + 10) := rfl
        _ ≤ 4 ^ (2 * O + 2) := le_pow4 _ _ (by omega)
        _ ≤ _ := by omega
    obtain ⟨m3, hm3, d3⟩ := IH.mono hbud
    exact ⟨1 + m2 + m3, by omega, (hstep.trans d2').trans (d3.mono (by omega))⟩
termination_by α

end

end TreeLean
