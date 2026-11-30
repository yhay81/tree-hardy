import TreeLean.Proof.FGH
import TreeLean.Proof.Hardy

/-!
# M2: consuming the tree of `α < Γ₀` dominates the fast-growing hierarchy below `Γ₀`

The same induction as `hardy_lower` (M1), now along the canonical fundamental sequences
below `Γ₀` (`Spec/Veblen.lean`) and with two-labelled trees: the exponent `toTreeO α` sits
under a sum root (label `0`), steps are Dershowitz–Manna steps for the valuation `vv`, and the
unlabelled gadgets of M1 (`ω`, `ω²`, `ω³`-consumption, the booster) are transported by the
relabelling `emb0`. Sizes along fundamental sequences now grow like `(n+1)|α|²`, which the
exponential budget `Ψ` absorbs.
-/

open Ordinal

namespace TreeLean

noncomputable section

/-- Consumption of an exponent below a sum root of a two-labelled tree. -/
abbrev GoodL (e : V2) (M n : ℕ) : Prop := GoodV vv 0 e M n

/-- Unlabelled trees as sum-only two-labelled trees. -/
def emb0 (t : U) : V2 := t.map (fun _ => (0 : Fin 2))

theorem vv_emb0 (t : U) : vv (emb0 t) = ov t := vo_map_eq_ov 1 _ (by decide) t

theorem size_emb0 (t : U) : (emb0 t).size = t.size := size_map _ t

theorem good_emb0 {e : U} {M n : ℕ} (h : Good e M n) : GoodL (emb0 e) M n :=
  GoodV.map (val := ov) (r := ()) (fun _ => (0 : Fin 2)) vv_emb0 h

theorem toTreeO_nat' (m : ℕ) : toTreeO m = emb0 (star m) := toTreeO_nat m

theorem poly2_le_Ψ (s n : ℕ) : 4 * ((n + 1) * s * s) + 4 * n + 200 ≤ Ψ s n := by
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
  have h3 : (n + 1) * s * s ≤ 2 ^ (n + s + s) := by
    rw [pow_add, pow_add]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2
  have h4 : n ≤ 2 ^ (n + s + s) :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h6 : 2 ^ (n + s + s) * 2 ^ 8 ≤ Ψ s n := by
    unfold Ψ
    rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 1 ≤ 2 ^ (n + s + s) := Nat.one_le_two_pow
  generalize 2 ^ (n + s + s) = X at h3 h4 h5 h6
  norm_num at h6
  omega

theorem three_lt_gv {p : Ordinal.{0}} (h3 : 3 < p) (hΓ : p < Γ₀) : (3 : Ordinal.{0}) < gv p := by
  rcases lt_or_ge p ω with hω | hω
  · obtain ⟨m, rfl⟩ := lt_omega0.1 hω
    rw [gv_nat]; exact h3
  · exact (natCast_lt_omega0 3).trans_le (omega_le_gv hω hΓ)

/-- The booster for two-labelled trees: consuming `toTreeO p` with `p ≥ 3`. -/
theorem boosterV (p : Ordinal.{0}) (h3 : 3 ≤ p) (hΓ : p < Γ₀) (O : ℕ) (hO : 22 ≤ O)
    (hsz : szO p ≤ O) : GoodL (toTreeO p) O (a 2 ((O + 1) / 23)) := by
  rcases h3.lt_or_eq with h3 | h3
  · have hstep : DescV vv O (T.node 0 [toTreeO p]) (T.node 0 [emb0 (star 3)]) 1 := by
      apply DescV.step
      · rw [size_root1]; exact Nat.add_le_add_right hsz 1
      · rw [size_root1, size_emb0, size_star]; omega
      · refine ⟨0, [], [toTreeO p], [emb0 (star 3)], rfl, rfl, by simp, ?_⟩
        intro v hv
        rw [List.mem_singleton] at hv; subst hv
        refine ⟨toTreeO p, List.mem_singleton_self _, ?_⟩
        rw [vv_emb0, ov_star_eq, vv_toTreeO]; exact_mod_cast three_lt_gv h3 hΓ
    obtain ⟨m, hm, hd⟩ := good_emb0 (good_star3 (O + 1) (by omega))
    refine ⟨1 + m, ?_, hstep.trans hd⟩
    have := a_mono 2 (Nat.div_le_div_right (show O + 1 ≤ O + 1 + 1 by omega) (c := 23))
    omega
  · subst h3
    rw [show (3 : Ordinal.{0}) = ((3 : ℕ) : Ordinal.{0}) by norm_num, toTreeO_nat']
    exact good_emb0 (good_star3 O hO)

/-! ## The main theorem -/

theorem hardy_lowerV (α : Ordinal.{0}) (hΓ : α < Γ₀) :
    ∀ n, GoodL (toTreeO α) (Ψ (szO α) n) (fgh α n - Ψ (szO α) n) := by
  induction α using WellFoundedLT.induction with
  | ind α IH =>
  obtain ⟨F1, F2, F3⟩ := fs_tree α hΓ
  rcases e : fs α with (_ | p) | f
  · ---------------------------------------------------------------- zero
    have hα0 := F1 e; subst hα0
    intro n
    rw [fgh_zero]
    have := poly_le_Ψ (szO 0) n
    have hT : toTreeO 0 = emb0 lf := by simp [toTreeO, emb0, lf, T.map, T.mapL]
    rw [hT]
    exact (good_emb0 (good_lf _ (by omega))).le (by simp; omega)
  · ---------------------------------------------------------------- successor
    have hαp := F2 p e
    have hpα : p < α := by rw [hαp]; exact Order.lt_add_one_iff.2 le_rfl
    have hpΓ : p < Γ₀ := hpα.trans hΓ
    have hαΓ : p + 1 < Γ₀ := hαp ▸ hΓ
    have IHp := IH p hpα hpΓ
    have hsz : szO α = szO p + 1 := by rw [hαp]; exact szO_succ p hαΓ
    have hov : vv (toTreeO p) < vv (toTreeO α) := by
      rw [vv_toTreeO, vv_toTreeO, hαp]; exact gv_succ p hαΓ
    by_cases h3 : (3 : Ordinal.{0}) ≤ p
    · set s := szO p with hs
      have hsP : (toTreeO p).size = s := rfl
      -- the guarantee for one copy: booster or worker
      let W : ℕ → ℕ := fun O =>
        ((Finset.range (O + 1)).filter (fun m => Ψ s m ≤ O)).sup (fgh p)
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
      have hW : ∀ O m, Ψ s m ≤ O → fgh p m ≤ W O := fun O m hm => by
        apply Finset.le_sup (f := fgh p)
        simp only [Finset.mem_filter, Finset.mem_range]
        have := poly_le_Ψ s m
        omega
      have H : ∀ O, s + 91 ≤ O → GoodL (toTreeO p) O (ρ O - O) := by
        intro O hO
        rcases le_total (O + a 2 ((O + 1) / 23)) (W O) with hle | hle
        · by_cases hne : ((Finset.range (O + 1)).filter (fun m => Ψ s m ≤ O)).Nonempty
          · obtain ⟨m, hm, hval⟩ := Finset.exists_mem_eq_sup _ hne (fgh p)
            simp only [Finset.mem_filter, Finset.mem_range] at hm
            have hρO : ρ O = fgh p m := by
              simp only [ρ, W] at hle ⊢; rw [hval] at hle ⊢; omega
            rw [hρO]
            exact ((IHp m).mono hm.2).le (by omega)
          · have hW0 : W O = 0 := by
              simp only [W]; rw [Finset.not_nonempty_iff_eq_empty.1 hne]; rfl
            have hρO : ρ O = O + a 2 ((O + 1) / 23) := by simp only [ρ]; omega
            rw [hρO]
            exact (boosterV p h3 hpΓ O (by omega) (by omega)).le (by omega)
        · have hρO : ρ O = O + a 2 ((O + 1) / 23) := by simp only [ρ]; omega
          rw [hρO]
          exact (boosterV p h3 hpΓ O (by omega) (by omega)).le (by omega)
      intro n
      rw [fgh_of_some e n]
      set M := Ψ (szO α) n with hM
      have hMs : M = 4 * Ψ s n := by rw [hM, hsz, Ψ_succ]
      have hpoly := poly_le_Ψ s n
      set P := 2 * n * s with hPdef
      have hns : P ≤ 2 * ((n + 1) * s) := by rw [hPdef]; nlinarith
      set B := M + 1 - P with hB
      have hBge : Ψ s n ≤ B := by omega
      have hs1 : s ≤ (n + 1) * s := Nat.le_mul_of_pos_left _ (by omega)
      have hpolyB : s + 91 ≤ B := by omega
      have hcopies : (2 * n + 1) * s = P + s := by rw [hPdef]; ring
      have hcopies' : (2 * n + 1 - 1) * s = P := by
        rw [hPdef, show 2 * n + 1 - 1 = 2 * n by omega]
      refine (succ_reachV (val := vv) (r := 0) (toTreeO p) (toTreeO α) hsz hov (s + 91) ρ hρ hinf H
        (2 * n + 1) M B (by rw [hsP, hcopies]; omega) (by rw [hsP]; omega) hpolyB
        (by rw [hsP, hcopies']; omega)).le ?_
      -- the invariant: after `2j` copies the offset covers the budget for `f_p^j(n)`
      have inv : ∀ j, Ψ s ((fgh p)^[j] n) ≤ ρ^[2 * j] B := by
        intro j
        induction j with
        | zero => simpa using hBge
        | succ j ih =>
          set O := ρ^[2 * j] B
          set m := (fgh p)^[j] n
          have hX : fgh p m ≤ ρ O := (hW O m ih).trans (le_max_right _ _)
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
          calc Ψ s (fgh p m) = 4 ^ (s + fgh p m + 10) := rfl
            _ ≤ 4 ^ (2 * ρ O + 2) := le_pow4 _ _ (by omega)
            _ ≤ ρ (ρ O) := by omega
      have h1 := inv n
      have h2 := poly_le_Ψ s ((fgh p)^[n] n)
      have h3' : ρ^[2 * n] B ≤ ρ^[2 * n + 1] B := by
        rw [Function.iterate_succ_apply']; exact hinf _
      omega
    · -- base cases: `p ∈ {0, 1, 2}`
      have hp3 : p < ((3 : ℕ) : Ordinal.{0}) := by exact_mod_cast lt_of_not_ge h3
      obtain ⟨k, rfl⟩ := lt_omega0.1 (hp3.trans (natCast_lt_omega0 3))
      have hk3 : k < 3 := by exact_mod_cast hp3
      have hαk : α = ((k + 1 : ℕ) : Ordinal.{0}) := by rw [hαp]; push_cast; rfl
      intro n
      rw [fgh_of_some e n]
      have hpoly := poly_le_Ψ (szO α) n
      have hlin := lin_le_Ψ (szO α) n
      generalize Ψ (szO α) n = M at hpoly hlin ⊢
      rw [hαk, toTreeO_nat']
      interval_cases k <;> simp only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero,
        Nat.cast_one]
      · -- `ω^1`
        rw [fgh_zero, Nat.succ_iterate]
        exact good_emb0 ((good_star1 _ (by omega)).le (by omega))
      · -- `ω^2`
        rw [show fgh 1 = fun x => 2 * x from funext fgh_one, iter_double]
        refine good_emb0 ((good_star2 M (M / 4) (by omega) (by omega)).le ?_)
        calc 2 ^ n * n - M ≤ 2 ^ n * 2 ^ n := by
              have := Nat.mul_le_mul_left (2 ^ n) (Nat.lt_two_pow_self (n := n)).le; omega
          _ = 4 ^ n := by rw [← mul_pow]; norm_num
          _ ≤ 9 ^ n := Nat.pow_le_pow_left (by norm_num) _
          _ = 3 ^ (2 * n) := by rw [pow_mul]; norm_num
          _ ≤ 3 ^ (M / 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      · -- `ω^3`
        rw [show fgh 2 = fun x => 2 ^ x * x from funext fgh_two]
        refine good_emb0 ((good_star3 M (by omega)).le ?_)
        have h1 : n ≤ a 2 (n + 1) := by have := three_mul_le_a 2 (n + 1); omega
        have h2 := iter_f2_le (n + 1) (by omega) n n h1
        have h3 : a 2 (n + 1 + 2 * n) ≤ a 2 ((M + 1) / 23) := a_mono 2 (by omega)
        omega
  · ---------------------------------------------------------------- limit
    intro n
    rw [fgh_of_inr e n]
    obtain ⟨hω, hfn⟩ := F3 f e
    have hfnα := fs_lt_inr e n
    have IH := IH (f n) hfnα (hfnα.trans hΓ) n
    set s := szO α
    set t := szO (f n)
    have hsα : (toTreeO α).size = s := rfl
    have htT : (toTreeO (f n)).size = t := rfl
    have ht : t ≤ (n + 1) * s * s := (hfn n).2
    set M := Ψ s n
    have hpoly := poly2_le_Ψ s n
    have hs1 : s ≤ (n + 1) * s * s := by
      have := szO_pos α
      calc s = 1 * 1 * s := by ring
        _ ≤ (n + 1) * s * s := by gcongr <;> omega
    have hstep : DescV vv M (T.node 0 [toTreeO α]) (T.node 0 [toTreeO (f n), emb0 (star 3)]) 1 := by
      apply DescV.step
      · rw [size_root1]; omega
      · simp only [T.size, T.sizeL]
        rw [size_emb0, size_star]
        change 1 + (t + (3 + 1 + 0)) ≤ M + 2
        omega
      · refine ⟨0, [], [toTreeO α], [toTreeO (f n), emb0 (star 3)], rfl, rfl, by simp, ?_⟩
        intro v hv
        refine ⟨toTreeO α, List.mem_singleton_self _, ?_⟩
        rcases List.mem_pair.1 hv with rfl | rfl
        · rw [vv_toTreeO, vv_toTreeO]; exact (hfn n).1
        · rw [vv_emb0, ov_star_eq, vv_toTreeO]
          exact lt_of_lt_of_le (by exact_mod_cast natCast_lt_omega0 3) hω
    -- booster in context
    set O := M + 1 - t
    obtain ⟨m2, hm2, d2⟩ := good_emb0 (good_star3 O (by omega))
    have d2' := d2.ctx [toTreeO (f n)]
    have hO : O + T.sizeL [toTreeO (f n)] = M + 1 := by simp [T.sizeL]; omega
    rw [hO] at d2'
    have e1 : ctx [toTreeO (f n)] (T.node 0 [emb0 (star 3)]) =
        T.node 0 [toTreeO (f n), emb0 (star 3)] := by simp [ctx]
    have e2 : ctx [toTreeO (f n)] (T.node 0 []) = T.node 0 [toTreeO (f n)] := by simp [ctx]
    rw [e1, e2] at d2'
    have hbig := booster_big O (by omega)
    have hbud : Ψ t n ≤ M + 1 + m2 := by
      calc Ψ t n = 4 ^ (t + n + 10) := rfl
        _ ≤ 4 ^ (2 * O + 2) := le_pow4 _ _ (by omega)
        _ ≤ _ := by omega
    obtain ⟨m3, hm3, d3⟩ := IH.mono hbud
    exact ⟨1 + m2 + m3, by omega, (hstep.trans d2').trans (d3.mono (by omega))⟩

end

end TreeLean
