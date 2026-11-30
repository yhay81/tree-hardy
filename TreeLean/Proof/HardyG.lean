import TreeLean.Proof.HardyV

/-!
# M4b: the Hardy induction for an abstract notation system

M2's proof (`Proof/HardyV.lean`), made independent of the notation. A `HSys` packages a
valuation on labelled trees, a transport of the unlabelled gadgets of M1, and a notation with
fundamental sequences `fs`, its fast-growing hierarchy `F`, a coding `E`, a size measure `σ`
(an upper bound for code sizes) and a well-founded rank. The requirements are what the induction
uses: codes of successors have one more vertex and value `+ 1`, codes of limits have value
`≥ ω` and decrease along `fs`, `σ` grows at most like `2^((n+2)(σ+1))` along limits, and codes of
finite value are stars.

The budget is `ΨM s n = 4^((s+1)(n+10))` instead of M2's `4^(s+n+10)`, since sizes along
fundamental sequences may now grow exponentially in `n`; the tower booster absorbs this
(`booster_big2`).
-/

open Ordinal

namespace TreeLean

noncomputable section

/-! ## Budget arithmetic -/

/-- The M4 budget. -/
def ΨM (s n : ℕ) : ℕ := 4 ^ ((s + 1) * (n + 10))

theorem Ψ_le_ΨM (s n : ℕ) : Ψ s n ≤ ΨM s n := le_pow4 _ _ (by nlinarith)

theorem polyM (s n : ℕ) : 4 * ((n + 1) * s) + 4 * n + 200 ≤ ΨM s n :=
  (poly_le_Ψ s n).trans (Ψ_le_ΨM s n)

theorem linM (s n : ℕ) : 1000 * (n + 1) ≤ ΨM s n := (lin_le_Ψ s n).trans (Ψ_le_ΨM s n)

theorem ΨM_mono {s s' : ℕ} (h : s ≤ s') (n : ℕ) : ΨM s n ≤ ΨM s' n :=
  le_pow4 _ _ (Nat.mul_le_mul_right _ (by omega))

theorem ΨM_succ (s n : ℕ) : 4 * ΨM s n ≤ ΨM (s + 1) n := by
  unfold ΨM
  rw [show 4 * 4 ^ ((s + 1) * (n + 10)) = 4 ^ ((s + 1) * (n + 10) + 1) by ring]
  exact le_pow4 _ _ (by nlinarith)

theorem sizebound_le_ΨM (s n : ℕ) : 4 * 2 ^ ((n + 2) * (s + 1)) ≤ ΨM s n := by
  unfold ΨM
  calc 4 * 2 ^ ((n + 2) * (s + 1)) = 2 ^ ((n + 2) * (s + 1) + 2) := by ring
    _ ≤ 2 ^ (2 * ((s + 1) * (n + 10))) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    _ = 4 ^ ((s + 1) * (n + 10)) := by rw [pow_mul]; norm_num

theorem sq_le_two_pow (Z : ℕ) (hZ : 4 ≤ Z) : Z ^ 2 ≤ 2 ^ Z := by
  induction Z, hZ using Nat.le_induction with
  | base => norm_num
  | succ Z hZ ih =>
    rw [pow_succ 2 Z]
    nlinarith

theorem four_pow_eq (q : ℕ) : 4 ^ q = 2 ^ (2 * q) := by rw [pow_mul]; norm_num

theorem tower_q : ∀ y, 4 ≤ y → 4 ^ ((46 * y + 47) * (46 * y + 56)) ≤ a 2 y := by
  intro y hy
  induction y, hy using Nat.le_induction with
  | base =>
    have h1 : a 2 1 = 3 := a_one_arg 2
    have h2 : a 2 2 = 27 := by rw [show (2 : ℕ) = 1 + 1 from rfl, a_two_succ, h1]; norm_num
    have h3 : a 2 3 = 3 ^ 27 := by rw [show (3 : ℕ) = 2 + 1 from rfl, a_two_succ, h2]
    rw [show (4 : ℕ) = 3 + 1 from rfl, a_two_succ, four_pow_eq]
    exact (Nat.pow_le_pow_left (by norm_num) _).trans
      (Nat.pow_le_pow_right (by norm_num) (by rw [h3]; norm_num))
  | succ y hy ih =>
    rw [a_two_succ]
    set Z := 4 ^ ((46 * y + 47) * (46 * y + 56))
    have hc : 4232 * y + 6854 ≤ (46 * y + 47) * (46 * y + 56) := by nlinarith
    have hZc : 4 ^ (4232 * y + 6854) ≤ Z := le_pow4 _ _ hc
    have e : 4 ^ ((46 * (y + 1) + 47) * (46 * (y + 1) + 56)) = Z * 4 ^ (4232 * y + 6854) := by
      rw [← pow_add]; congr 1; ring
    have hZ4 : 4 ≤ Z := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ Z := le_pow4 _ _ (by nlinarith)
    rw [e]
    calc Z * 4 ^ (4232 * y + 6854) ≤ Z * Z := Nat.mul_le_mul_left _ hZc
      _ = Z ^ 2 := by ring
      _ ≤ 2 ^ Z := sq_le_two_pow Z hZ4
      _ ≤ 3 ^ Z := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 3 ^ (a 2 y) := Nat.pow_le_pow_right (by norm_num) ih

/-- The tower beats `4^((X+1)(X+10))`. -/
theorem booster_big2 (X : ℕ) (hX : 184 ≤ X) : 4 ^ ((X + 1) * (X + 10)) ≤ a 2 (X / 46) := by
  have hy : 4 ≤ X / 46 := by omega
  have h1 : X + 1 ≤ 46 * (X / 46) + 47 := by omega
  have h2 : X + 10 ≤ 46 * (X / 46) + 56 := by omega
  exact (le_pow4 _ _ (Nat.mul_le_mul h1 h2)).trans (tower_q _ hy)

theorem booster_ΨM (s x Y : ℕ) (hs : s ≤ Y) (hx : x ≤ Y) (hY : 184 ≤ Y) :
    ΨM s x ≤ a 2 ((Y + 1) / 23) :=
  calc ΨM s x ≤ 4 ^ ((Y + 1) * (Y + 10)) := le_pow4 _ _ (Nat.mul_le_mul (by omega) (by omega))
    _ ≤ a 2 (Y / 46) := booster_big2 Y hY
    _ ≤ a 2 ((Y + 1) / 23) := a_mono 2 (by omega)

/-! ## Abstract notation systems -/

/-- What the Hardy induction needs from a notation system and its coding. -/
structure HSys (L ι : Type) where
  val : T L → Ordinal.{0}
  r : L
  emb : U → T L
  good_emb : ∀ {e : U} {M n : ℕ}, Good e M n → GoodV val r (emb e) M n
  size_emb : ∀ e, (emb e).size = e.size
  val_emb : ∀ e, val (emb e) = ov e
  ok : ι → Prop
  fs : ι → Option ι ⊕ (ℕ → ι)
  F : ι → ℕ → ℕ
  E : ι → T L
  σ : ι → ℕ
  rk : ι → Ordinal.{0}
  size_le : ∀ t, ok t → (E t).size ≤ σ t
  none_E : ∀ t, ok t → fs t = .inl none → E t = emb lf
  none_F : ∀ t, ok t → fs t = .inl none → F t = Nat.succ
  some_ok : ∀ t t', ok t → fs t = .inl (some t') → ok t'
  some_rk : ∀ t t', ok t → fs t = .inl (some t') → rk t' < rk t
  some_F : ∀ t t', ok t → fs t = .inl (some t') → ∀ n, F t n = (F t')^[n] n
  some_size : ∀ t t', ok t → fs t = .inl (some t') → (E t).size = (E t').size + 1
  some_σ : ∀ t t', ok t → fs t = .inl (some t') → σ t' + 1 ≤ σ t
  some_val : ∀ t t', ok t → fs t = .inl (some t') → val (E t) = val (E t') + 1
  fin : ∀ t, ok t → val (E t) < ω → ∃ k : ℕ, val (E t) = k ∧ E t = emb (star k) ∧ F t = fgh k
  inr_ok : ∀ t f, ok t → fs t = .inr f → ∀ n, ok (f n)
  inr_rk : ∀ t f, ok t → fs t = .inr f → ∀ n, rk (f n) < rk t
  inr_F : ∀ t f, ok t → fs t = .inr f → ∀ n, F t n = F (f n) n
  inr_val : ∀ t f, ok t → fs t = .inr f → ∀ n, val (E (f n)) < val (E t)
  inr_omega : ∀ t f, ok t → fs t = .inr f → ω ≤ val (E t)
  inr_σ : ∀ t f, ok t → fs t = .inr f → ∀ n, σ (f n) ≤ 2 ^ ((n + 2) * (σ t + 1))

variable {L ι : Type} (H : HSys L ι)

theorem HSys.val_star (k : ℕ) : H.val (H.emb (star k)) = k := by
  rw [H.val_emb, ov_star_eq]

/-- The booster: consuming a code of value `≥ 3`. -/
theorem HSys.booster {t : ι} (hok : H.ok t) (h3 : (3 : Ordinal.{0}) ≤ H.val (H.E t)) (O : ℕ)
    (hO : 22 ≤ O) (hsz : (H.E t).size ≤ O) : GoodV H.val H.r (H.E t) O (a 2 ((O + 1) / 23)) := by
  rcases h3.lt_or_eq with h3 | h3
  · have hstep : DescV H.val O (T.node H.r [H.E t]) (T.node H.r [H.emb (star 3)]) 1 := by
      apply DescV.step
      · rw [size_root1]; omega
      · rw [size_root1, H.size_emb, size_star]; omega
      · refine ⟨H.r, [], [H.E t], [H.emb (star 3)], rfl, rfl, by simp, ?_⟩
        intro v hv
        rw [List.mem_singleton] at hv; subst hv
        exact ⟨H.E t, List.mem_singleton_self _, by rw [H.val_star]; exact_mod_cast h3⟩
    obtain ⟨m, hm, hd⟩ := H.good_emb (good_star3 (O + 1) (by omega))
    refine ⟨1 + m, ?_, hstep.trans hd⟩
    have := a_mono 2 (Nat.div_le_div_right (show O + 1 ≤ O + 1 + 1 by omega) (c := 23))
    omega
  · obtain ⟨k, hk, hE, -⟩ := H.fin t hok (h3 ▸ (by exact_mod_cast natCast_lt_omega0 3))
    have : k = 3 := by exact_mod_cast (hk.symm.trans h3.symm)
    subst this
    rw [hE]
    exact H.good_emb (good_star3 O hO)

/-- **The Hardy lower bound, generically.** -/
theorem HSys.hardy : ∀ t, H.ok t → ∀ n,
    GoodV H.val H.r (H.E t) (ΨM (H.σ t) n) (H.F t n - ΨM (H.σ t) n) := by
  suffices key : ∀ α : Ordinal.{0}, ∀ t, H.rk t = α → H.ok t → ∀ n,
      GoodV H.val H.r (H.E t) (ΨM (H.σ t) n) (H.F t n - ΨM (H.σ t) n) from
    fun t hok => key _ t rfl hok
  intro α
  induction α using WellFoundedLT.induction with
  | ind α IH =>
  intro t hα hok
  rcases e : H.fs t with (_ | t') | f
  · ---------------------------------------------------------------- zero
    intro n
    rw [H.none_F t hok e, H.none_E t hok e]
    have := linM (H.σ t) n
    exact (H.good_emb (good_lf _ (by omega))).le (by simp; omega)
  · ---------------------------------------------------------------- successor
    have hok' := H.some_ok t t' hok e
    have IHp : ∀ n, GoodV H.val H.r (H.E t') (ΨM (H.σ t') n) (H.F t' n - ΨM (H.σ t') n) :=
      IH _ (hα ▸ H.some_rk t t' hok e) t' rfl hok'
    have hsz := H.some_size t t' hok e
    have hov : H.val (H.E t') < H.val (H.E t) := by
      rw [H.some_val t t' hok e]; exact Order.lt_add_one_iff.2 le_rfl
    have hσ := H.some_σ t t' hok e
    by_cases h3 : (3 : Ordinal.{0}) ≤ H.val (H.E t')
    · set s := H.σ t' with hs
      have hes : (H.E t').size ≤ s := H.size_le t' hok'
      -- the guarantee for one copy: booster or worker
      let W : ℕ → ℕ := fun O =>
        ((Finset.range (O + 1)).filter (fun m => ΨM s m ≤ O)).sup (H.F t')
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
      have hW : ∀ O m, ΨM s m ≤ O → H.F t' m ≤ W O := fun O m hm => by
        apply Finset.le_sup (f := H.F t')
        simp only [Finset.mem_filter, Finset.mem_range]
        have := polyM s m
        omega
      have Hc : ∀ O, s + 91 ≤ O → GoodV H.val H.r (H.E t') O (ρ O - O) := by
        intro O hO
        rcases le_total (O + a 2 ((O + 1) / 23)) (W O) with hle | hle
        · by_cases hne : ((Finset.range (O + 1)).filter (fun m => ΨM s m ≤ O)).Nonempty
          · obtain ⟨m, hm, hval⟩ := Finset.exists_mem_eq_sup _ hne (H.F t')
            simp only [Finset.mem_filter, Finset.mem_range] at hm
            have hρO : ρ O = H.F t' m := by
              simp only [ρ, W] at hle ⊢; rw [hval] at hle ⊢; omega
            rw [hρO]
            exact ((IHp m).mono hm.2).le (by omega)
          · have hW0 : W O = 0 := by
              simp only [W]; rw [Finset.not_nonempty_iff_eq_empty.1 hne]; rfl
            have hρO : ρ O = O + a 2 ((O + 1) / 23) := by simp only [ρ]; omega
            rw [hρO]
            exact (H.booster hok' h3 O (by omega) (by omega)).le (by omega)
        · have hρO : ρ O = O + a 2 ((O + 1) / 23) := by simp only [ρ]; omega
          rw [hρO]
          exact (H.booster hok' h3 O (by omega) (by omega)).le (by omega)
      intro n
      rw [H.some_F t t' hok e n]
      set M := ΨM (H.σ t) n with hM
      have hMs : 4 * ΨM s n ≤ M :=
        (ΨM_succ s n).trans (ΨM_mono hσ n)
      have hpoly := polyM s n
      set P := 2 * n * s with hPdef
      have hns : P ≤ 2 * ((n + 1) * s) := by rw [hPdef]; nlinarith
      set B := M + 1 - P with hB
      have hBge : ΨM s n ≤ B := by omega
      have hs1 : s ≤ (n + 1) * s := Nat.le_mul_of_pos_left _ (by omega)
      have hpolyB : s + 91 ≤ B := by omega
      have hK1 : (2 * n + 1) * (H.E t').size ≤ (2 * n + 1) * s := Nat.mul_le_mul_left _ hes
      have hK2 : (2 * n + 1 - 1) * (H.E t').size ≤ (2 * n + 1 - 1) * s :=
        Nat.mul_le_mul_left _ hes
      have hcopies : (2 * n + 1) * s = P + s := by rw [hPdef]; ring
      have hcopies' : (2 * n + 1 - 1) * s = P := by
        rw [hPdef, show 2 * n + 1 - 1 = 2 * n by omega]
      refine (succ_reachV (val := H.val) (r := H.r) (H.E t') (H.E t) hsz hov (s + 91) ρ hρ hinf
        Hc (2 * n + 1) M B (by omega) (by omega) hpolyB (by omega)).le ?_
      -- the invariant: after `2j` copies the offset covers the budget for `F^j(n)`
      have inv : ∀ j, ΨM s ((H.F t')^[j] n) ≤ ρ^[2 * j] B := by
        intro j
        induction j with
        | zero => simpa using hBge
        | succ j ih =>
          set O := ρ^[2 * j] B
          set m := (H.F t')^[j] n
          have hX : H.F t' m ≤ ρ O := (hW O m ih).trans (le_max_right _ _)
          have hOB : B ≤ O := by
            have : ∀ k, B ≤ ρ^[k] B := fun k => by
              induction k with
              | zero => exact le_rfl
              | succ k ihk => rw [Function.iterate_succ_apply']; exact ihk.trans (hinf _)
            exact this _
          have hXB : B ≤ ρ O := hOB.trans (hinf O)
          have hρρ : ρ O + a 2 ((ρ O + 1) / 23) ≤ ρ (ρ O) := le_max_left _ _
          rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Function.iterate_succ_apply',
            Function.iterate_succ_apply', Function.iterate_succ_apply']
          show ΨM s (H.F t' m) ≤ ρ (ρ O)
          have hbig := booster_ΨM s (H.F t' m) (ρ O) (by omega) hX (by omega)
          omega
      have h1 := inv n
      have h2 := polyM s ((H.F t')^[n] n)
      have h3' : ρ^[2 * n] B ≤ ρ^[2 * n + 1] B := by
        rw [Function.iterate_succ_apply']; exact hinf _
      omega
    · -- base cases: codes of value `0, 1, 2` below the successor
      have hlt3 : H.val (H.E t') < 3 := lt_of_not_ge h3
      obtain ⟨k, hk, hEk, hFk⟩ :=
        H.fin t' hok' (hlt3.trans (by exact_mod_cast natCast_lt_omega0 3))
      have hk3 : k < 3 := by
        have : (k : Ordinal.{0}) < (3 : ℕ) := by rw [← hk]; exact_mod_cast hlt3
        exact_mod_cast this
      have hvt : H.val (H.E t) = ((k + 1 : ℕ) : Ordinal.{0}) := by
        rw [H.some_val t t' hok e, hk]; push_cast; rfl
      obtain ⟨k', hk', hEk', -⟩ := H.fin t hok (by rw [hvt]; exact natCast_lt_omega0 _)
      have hkk : k' = k + 1 := by exact_mod_cast (hk'.symm.trans hvt)
      subst hkk
      intro n
      rw [H.some_F t t' hok e n, hFk, hEk']
      have hpoly := polyM (H.σ t) n
      have hlin := linM (H.σ t) n
      generalize ΨM (H.σ t) n = M at hpoly hlin ⊢
      interval_cases k
      · -- `1`
        rw [Nat.cast_zero, fgh_zero, Nat.succ_iterate]
        exact H.good_emb ((good_star1 _ (by omega)).le (by omega))
      · -- `2`
        rw [Nat.cast_one, show fgh 1 = fun x => 2 * x from funext fgh_one, iter_double]
        refine H.good_emb ((good_star2 M (M / 4) (by omega) (by omega)).le ?_)
        calc 2 ^ n * n - M ≤ 2 ^ n * 2 ^ n := by
              have := Nat.mul_le_mul_left (2 ^ n) (Nat.lt_two_pow_self (n := n)).le; omega
          _ = 4 ^ n := by rw [← mul_pow]; norm_num
          _ ≤ 9 ^ n := Nat.pow_le_pow_left (by norm_num) _
          _ = 3 ^ (2 * n) := by rw [pow_mul]; norm_num
          _ ≤ 3 ^ (M / 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      · -- `3`
        rw [show ((2 : ℕ) : Ordinal.{0}) = 2 by norm_num,
          show fgh 2 = fun x => 2 ^ x * x from funext fgh_two]
        refine H.good_emb ((good_star3 M (by omega)).le ?_)
        have h1 : n ≤ a 2 (n + 1) := by have := three_mul_le_a 2 (n + 1); omega
        have h2 := iter_f2_le (n + 1) (by omega) n n h1
        have h3 : a 2 (n + 1 + 2 * n) ≤ a 2 ((M + 1) / 23) := a_mono 2 (by omega)
        omega
  · ---------------------------------------------------------------- limit
    intro n
    rw [H.inr_F t f hok e n]
    have hω := H.inr_omega t f hok e
    have hokn := H.inr_ok t f hok e n
    have IHn := IH _ (hα ▸ H.inr_rk t f hok e n) (f n) rfl hokn n
    set s := H.σ t
    set tσ := H.σ (f n)
    set tz := (H.E (f n)).size
    have htz : tz ≤ tσ := H.size_le (f n) hokn
    have hsα : (H.E t).size ≤ s := H.size_le t hok
    have hbnd : tσ ≤ 2 ^ ((n + 2) * (s + 1)) := H.inr_σ t f hok e n
    set M := ΨM s n
    have hbM := sizebound_le_ΨM s n
    have hlin := linM s n
    have hsM : s ≤ M := by
      have h1 := polyM s n
      have h2 : s ≤ (n + 1) * s := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hsα' : (H.E t).size ≤ M := hsα.trans hsM
    have hstep : DescV H.val M (T.node H.r [H.E t]) (T.node H.r [H.E (f n), H.emb (star 3)]) 1 := by
      apply DescV.step
      · rw [size_root1]; omega
      · simp only [T.size, T.sizeL]
        rw [H.size_emb, size_star]
        change 1 + (tz + (3 + 1 + 0)) ≤ M + 2
        omega
      · refine ⟨H.r, [], [H.E t], [H.E (f n), H.emb (star 3)], rfl, rfl, by simp, ?_⟩
        intro v hv
        refine ⟨H.E t, List.mem_singleton_self _, ?_⟩
        rcases List.mem_pair.1 hv with rfl | rfl
        · exact H.inr_val t f hok e n
        · rw [H.val_star]
          exact lt_of_lt_of_le (by exact_mod_cast natCast_lt_omega0 3) hω
    -- booster in context
    obtain ⟨O, hOdef⟩ : ∃ O, O = M + 1 - tz := ⟨_, rfl⟩
    obtain ⟨m2, hm2, d2⟩ := H.good_emb (good_star3 O (by omega))
    have d2' := d2.ctx [H.E (f n)]
    have hO : O + T.sizeL [H.E (f n)] = M + 1 := by simp [T.sizeL]; omega
    rw [hO] at d2'
    have e1 : ctx [H.E (f n)] (T.node H.r [H.emb (star 3)]) =
        T.node H.r [H.E (f n), H.emb (star 3)] := by simp [ctx]
    have e2 : ctx [H.E (f n)] (T.node H.r []) = T.node H.r [H.E (f n)] := by simp [ctx]
    rw [e1, e2] at d2'
    have hbig := booster_ΨM tσ n O (by omega) (by omega) (by omega)
    have hbud : ΨM tσ n ≤ M + 1 + m2 := by omega
    obtain ⟨m3, hm3, d3⟩ := IHn.mono hbud
    exact ⟨1 + m2 + m3, by omega, (hstep.trans d2').trans (d3.mono (by omega))⟩

end

end TreeLean
