import TreeLean.Proof.PublishedHardyThreeColours
import TreeLean.Proof.ThetaTreeCode
import TreeLean.Proof.OneLabelClock

/-! Explicit startup for simulating the finite-level trace. Ordinary TREE
on the data labels alone supplies the initial budget, paced uniformly by the
fast-growing hierarchy `fgh k = H_{ω^k}` via `OneLabelClock`. -/
namespace TreeLean.FDW
open Ordinal Order OrdinaryDiagonal PublishedHardy Codes
noncomputable section
namespace Startup

/-- Level-2 fast-growing iterates dominating name sizes and tree codes. -/
private def S (k : ℕ) := (fgh 2)^[k] 30
/-- Level-4 fast-growing budget allowing composition of the two `S` bounds. -/
private def A (k : ℕ) := fgh 4 (k + 16)
private def g (k : ℕ) := sizeBound (levelBudget clauseBudget (k + 1)) + 1

private theorem S_succ (k : ℕ) : S (k + 1) = fgh 2 (S k) :=
  Function.iterate_succ_apply' (fgh 2) k 30

private theorem base (k : ℕ) : k + 30 ≤ S k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [S_succ]
    have := fgh_infl 2 (S k) (by omega)
    omega

private theorem S_mono : Monotone S :=
  fun _ _ h => iter_mono (fgh_infl 2) (by decide : 2 ≤ 30) h

private theorem pow_four_le_fgh_two : ∀ z : ℕ, 16 ≤ z → (2 * z) ^ 4 ≤ fgh 2 z
  | 0, h => by omega
  | z + 1, h => by
    by_cases hz : z = 15
    · subst hz; rw [fgh_two]; decide
    · have ih := pow_four_le_fgh_two z (by omega)
      rw [fgh_two] at ih ⊢
      rw [Nat.pow_succ' (m := 2) (n := z)]
      have hz16 : 16 ≤ z := by omega
      have hz2 : 16 * z ≤ z * z := Nat.mul_le_mul_right z hz16
      have hz3 : 16 * (z * z) ≤ z * (z * z) := Nat.mul_le_mul_right (z * z) hz16
      have hz4 : 16 * (z * (z * z)) ≤ z * (z * (z * z)) :=
        Nat.mul_le_mul_right (z * (z * z)) hz16
      have hstep : (2 * (z + 1)) ^ 4 ≤ 2 * (2 * z) ^ 4 := by nlinarith
      have hmul : 2 * (2 ^ z * z) ≤ 2 * 2 ^ z * (z + 1) := by nlinarith
      exact hstep.trans ((Nat.mul_le_mul_left 2 ih).trans hmul)

private theorem fourth_step (k : ℕ) : (2 * S k) ^ 4 ≤ S (k + 1) := by
  rw [S_succ]
  exact pow_four_le_fgh_two (S k) (by have := base k; omega)

private theorem name_size (k : ℕ) : levelBudget clauseBudget k ≤ S k := by
  induction k with
  | zero => exact (by decide : 5 ≤ 30).trans (base 0)
  | succ k ih =>
    change max (k + 1 + 5) (max (levelBudget clauseBudget k)
      (clauseBudget (levelBudget clauseBudget k) k)) ≤ _
    have b := base k
    have c := base (k + 1)
    have sm : S k ≤ S (k + 1) := S_mono (Nat.le_succ k)
    refine max_le (by omega) (max_le (ih.trans sm) ?_)
    apply le_trans _ (fourth_step k)
    generalize eq : levelBudget clauseBudget k = u at *
    change (u + 1) * ((u + k + 30) * (k + 3)) ≤ (2 * S k) ^ 4
    have h := Nat.mul_le_mul (by omega : u + 1 ≤ 2 * S k)
      (Nat.mul_le_mul (by omega : u + k + 30 ≤ 2 * S k) (by omega : k + 3 ≤ 2 * S k))
    exact h.trans (by
      have hp : 1 ≤ 2 * S k := by omega
      nlinarith [Nat.mul_le_mul_left ((2 * S k) ^ 3) hp])

private theorem tree_size_bound (k : ℕ) : sizeBound k ≤ S k := by
  induction k with
  | zero => exact (by decide : 1 ≤ 30).trans (base 0)
  | succ k ih =>
    apply le_trans _ (fourth_step k)
    change (k + 4) * (k + 4) * (k + 4) * (sizeBound k + 2) ≤ _
    have b := base k
    have h : k + 4 ≤ 2 * S k := by omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h h) h)
      (by omega : sizeBound k + 2 ≤ 2 * S k)).trans (le_of_eq (by ring))

private theorem room (k : ℕ) : 4 * (g k + k + 10) ≤ A k := by
  have h30 : 30 ≤ fgh 2 16 := by rw [fgh_two]; decide
  have hS1 : S (k + 1) ≤ fgh 3 (k + 16) := by
    calc S (k + 1) = (fgh 2)^[k + 1] 30 := rfl
      _ ≤ (fgh 2)^[k + 1] (fgh 2 16) := iter_mono_arg (fgh_mono 2) (k + 1) h30
      _ = (fgh 2)^[k + 2] 16 := (Function.iterate_succ_apply (fgh 2) (k + 1) 16).symm
      _ ≤ (fgh 2)^[k + 2] (k + 16) := iter_mono_arg (fgh_mono 2) (k + 2) (by omega)
      _ ≤ (fgh 2)^[k + 16] (k + 16) := iter_mono (fgh_infl 2) (by omega) (by omega)
      _ = fgh 3 (k + 16) := rfl
  let u := levelBudget clauseBudget (k + 1)
  let z := fgh 3 (k + 16)
  have hu : u ≤ z := (name_size (k + 1)).trans hS1
  have hz30 : 30 ≤ z := (by have := base (k + 1); omega : 30 ≤ S (k + 1)).trans hS1
  have hzk : k + 10 ≤ z := (by have := base (k + 1); omega : k + 10 ≤ S (k + 1)).trans hS1
  have hS2 : S u ≤ (fgh 3)^[2] (k + 16) := by
    calc S u ≤ S z := S_mono hu
      _ = (fgh 2)^[z] 30 := rfl
      _ ≤ (fgh 2)^[z] z := iter_mono_arg (fgh_mono 2) z hz30
      _ = fgh 3 z := rfl
  let w := (fgh 3)^[2] (k + 16)
  have hzw : z ≤ w := by
    change z ≤ fgh 3 z
    exact Nat.le_of_succ_le (fgh_infl 3 z (by omega))
  have hsz : sizeBound u ≤ w := (tree_size_bound u).trans hS2
  have hw2 : 4 * (g k + k + 10) ≤ fgh 2 w := by
    rw [fgh_two]
    have hpow : 16 ≤ 2 ^ w :=
      (by decide : 16 ≤ 2 ^ 30).trans (Nat.pow_le_pow_right (by decide) (hz30.trans hzw))
    have hmul : 16 * w ≤ 2 ^ w * w := Nat.mul_le_mul_right w hpow
    unfold g
    change 4 * (sizeBound u + 1 + k + 10) ≤ 2 ^ w * w
    omega
  have hw3 : fgh 2 w ≤ fgh 3 w := by
    rw [fgh_succ 2 w]
    simpa only [Function.iterate_one] using
      iter_mono (fgh_infl 2) (by omega) (by omega : 1 ≤ w)
  have hw4 : fgh 3 w ≤ A k := by
    change (fgh 3)^[3] (k + 16) ≤ (fgh 3)^[k + 16] (k + 16)
    exact iter_mono (fgh_infl 3) (by omega) (by omega)
  exact hw2.trans (hw3.trans hw4)

private theorem opening (n : ℕ) (hn : 3 ≤ n) : A (max 12 n) ≤ treeNumber n := by
  by_cases h : 13 ≤ n
  · obtain ⟨cs, hc, hl⟩ := clock_uniform (n - 1) (by omega)
    obtain ⟨xs, hxs, len⟩ := clock_prefix_with_labels (r := n) (n - 1) (by omega) hc
    have cap := (treeNumber_spec n).2 xs hxs
    rw [show n - 1 + 17 = n + 16 by omega] at hl
    rw [max_eq_right (by omega)]
    exact hl.trans (by omega)
  · obtain ⟨xs, hxs, hl⟩ := TREE3_ge_clock
    have cap := (treeNumber_spec 3).2 xs hxs
    rw [max_eq_left (by omega)]
    have hle : A 12 ≤ fgh 4 29 := fgh_mono 4 (by omega)
    exact hle.trans (hl.le.trans (cap.trans (treeNumber_strictMono.monotone hn)))

private abbrev Colour := Option (Fin 2)
private abbrev tag : Colour := some 0
private abbrev blue : Colour := some 1
private def mix (b : Colour) : T Colour := wrap none (T.leaf b)
private def firstPair := [mix tag, wrap tag (mix blue)]

private theorem mixed_avoids (d : Fin 2) {t : T Colour} (hd : 0 < cnt (some d) t)
    (u : T (Fin 2)) (c : T Unit) : ¬ T.Emb (wrap none t) (timed 0 u c) := by
  intro he
  cases he with
  | sub hm h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have h := cnt_mono none h
      rw [cnt_map_avoid some none (by simp)] at h
      simp [wrap, cnt] at h
    · have h := cnt_mono (some d) (child_emb h _ _ rfl t (by simp))
      have z : cnt (some d) (T.map (fun _ : Unit => (none : Colour)) c) = 0 :=
        cnt_map_avoid _ _ (by simp) _
      change _ ≤ cnt (some d) (T.map (fun _ : Unit => (none : Colour)) c) at h
      omega

private theorem pair_bad : BadWL 1 firstPair := by
  constructor
  · intro i hi
    change i < 2 at hi
    interval_cases i <;> decide +revert
  · intro i j hj hij he
    change j < 2 at hj
    have ei : i = 0 := by omega
    have ej : j = 1 := by omega
    subst i; subst j
    change T.Emb (mix tag) (wrap tag (mix blue)) at he
    cases he with
    | sub hm h =>
      obtain rfl := List.mem_singleton.1 hm
      have bad := cnt_mono tag (wrap_reflect none h)
      simp [cnt, cntL] at bad

/-- The first two mixed trees exclude the tag from the remaining opening.
The latter carries an offset-one two-colour sequence under two wrappers. -/
private theorem two_opening {ys : List (T Colour)} (legal : BadWL (A 12) ys)
    (shape : ∀ y ∈ ys, ∃ t c, y = timed 0 t c) : A 12 + ys.length < treeNumber 4 := by
  let f (i : Fin 2) : Colour := if i = 0 then none else blue
  let fill (t : T (Fin 2)) := wrap none (wrap blue (T.map f t))
  obtain ⟨ts, ht, long⟩ := TREE3_ge_clock
  obtain ⟨xs, hxs, len⟩ := (C.treege_succ_iff 2 (ts.length - 1)).1
    (show TREEge 3 (ts.length - 1 + 1) from ⟨ts, ht, by omega⟩)
  let body := xs.map fill
  have hb : BadWL (1 + firstPair.length) body := by
    constructor
    · intro i hi
      have hi' : i < xs.length := by simpa [body] using hi
      have h := hxs.size_le i hi'
      simpa only [body, List.getElem_map, fill, wrap, T.size, T.sizeL, size_map, firstPair,
        List.length_cons, List.length_nil, Nat.add_zero, Nat.zero_add] using
        (show 1 + (1 + xs[i].size) ≤ i + 1 + (1 + (1 + 1)) by omega)
    · intro i j hj hij e
      simp only [body, List.getElem_map] at e
      apply hxs.no_emb i j (by simpa [body] using hj) hij
      exact of_not_not (fun no => not_emb_map f (fun c => if c = none then 0 else 1)
        (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) no
        (wrap_reflect blue (wrap_reflect none e)))
  let pre := firstPair ++ body
  have hp : BadWL 1 pre := append_badWL pair_bad hb (by
    intro s hs t ht he
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 ht
    have h := cnt_mono tag he
    have z := cnt_map_avoid f tag (fun i => by
      match i with | ⟨0, _⟩ => simp [f, tag] | ⟨1, _⟩ => simp [f, blue, tag]) v
    simp only [firstPair, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [fill, wrap, mix, cnt, cntL, T.leaf, z] at h)
  have hroom : A 12 ≤ pre.length := by
    have hh : A 12 ≤ fgh 4 29 := fgh_mono 4 (by omega)
    simp only [pre, firstPair, List.length_append, List.length_cons, List.length_nil,
      body, List.length_map]
    omega
  apply lt_of_le_of_lt (Nat.add_le_add_right hroom _)
  apply prepend_disjoint_opening hp legal (by omega)
  intro s hs y hy he
  obtain ⟨u, c, rfl⟩ := shape y hy
  rcases List.mem_append.1 hs with h | h
  · simp only [firstPair, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact mixed_avoids 0 (t := T.leaf tag) (by decide) u c he
    · exact mixed_avoids 1 (t := T.leaf blue) (by decide) u c
        (child_emb he _ _ rfl (mix blue) (by simp))
  · obtain ⟨v, _, rfl⟩ := List.mem_map.1 h
    exact mixed_avoids 1 (t := wrap blue (T.map f v)) (by simp [wrap, cnt]) u c he

/-- All `n` data colours can be reused for the opening, which already on
three colours exceeds the cost of starting the simulation. -/
theorem lower (n : ℕ) (hn : 2 ≤ n) :
    hardy buchholzSteps limitOrdinal n < treeNumber (n + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  apply bound_at_strict_level_code 0 ThetaCode.encode ThetaCode.encode_size ThetaCode.encode_reflect k
  intro a enc
  dsimp only
  intro size reflect
  let n := k + 1
  let v := max 12 n
  let xs := (states buchholzSteps a n).map enc
  have mon : Monotone A := fun _ _ h => fgh_mono 4 (by omega)
  have mg : Monotone g := fun _ _ h => Nat.succ_le_succ
    (sizeBound_mono (runBudget_mono _ _ (Nat.succ_le_succ h)))
  have nv : n ≤ v := le_max_right ..
  have st := states_spec buchholzSteps a n
  obtain ⟨ys, legal, len, shape⟩ := clock_blocks_of_pair (timed (0 : Fin n))
    (fun t c => by simp [timed, T.size, T.sizeL, size_map, Nat.add_assoc]) (timed_reflect _)
    g A mon room 12 (fun M h => clock_uniform M h) xs v (A v) (le_max_left ..) le_rfl
    (fun j hj => by
      simp only [xs, List.getElem_map]
      exact (size j (by simpa [xs, n] using hj)).trans (mg (by omega : n + j ≤ v + j)))
    (fun i j hj hij => by
      simp only [xs, List.getElem_map]
      exact reflect _ (List.getElem_mem _) _ (List.getElem_mem _) (List.pairwise_iff_getElem.1 st.2.1
        i j (by simpa [xs] using hij.trans hj) (by simpa [xs] using hj) hij))
  have hs : hardy buchholzSteps a n ≤ n + xs.length := by simpa only [xs, List.length_map] using st.1
  change hardy buchholzSteps a n < treeNumber (n + 2)
  have shape' : ∀ y ∈ ys, ∃ t c, y = timed 0 t c := by
    intro y hy; obtain ⟨t, _, c, h⟩ := shape y hy; exact ⟨t, c, h⟩
  have hroom := room v
  have short : hardy buchholzSteps a n ≤ A v + ys.length := by omega
  apply short.trans_lt
  by_cases big : 3 ≤ n
  · have o := opening n big
    change A v ≤ treeNumber n at o
    exact (Nat.add_le_add_right o _).trans_lt
      (prepend_data_opening legal shape' (treeNumber_spec n).1 (by omega))
  · obtain rfl : k = 1 := by dsimp only [n] at big; omega
    exact two_opening legal shape'

/-- Uniform simulation at any ordinal `a < Θ_r` (`r ≥ 1`) with a normal `ϑ`-term of size `≤ k`,
for any input `x ≤ k` (`k ≥ 12`), once `f_4(k + 16) ≤ TREE(r)`. -/
theorem lower_below {r k x : ℕ} (hr : 1 ≤ r) (hk : 12 ≤ k) {a : Ordinal.{0}}
    (ha : a < collapse (weight * (r : Ordinal.{0})))
    {t₀ : VT} (ht₀ : Normal t₀) (hraw : raw t₀ = a) (hsz : sizeOf t₀ ≤ k)
    (hx : x ≤ k) (hopen : fgh 4 (k + 16) ≤ treeNumber r) :
    hardy buchholzSteps a x < treeNumber (r + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨name, hnames⟩ := names_at_budget buchholzSteps clauseBudget clauseBudget_mono
    (name_bound_of_clauses _ buchholz_sum (cover_of_equation buchholz_principal))
    ht₀ hraw hx hsz
  let stList := states buchholzSteps a x
  let enc (u : Ordinal.{0}) : T (Fin (m + 1)) := ThetaCode.encode m (name u)
  let xs := stList.map enc
  have mon : Monotone A := fun _ _ h => fgh_mono 4 (by omega)
  have st := states_spec buchholzSteps a x
  obtain ⟨ys, legal, len, shape⟩ := clock_blocks_of_pair (timed (0 : Fin (m + 1)))
    (fun t c => by simp [timed, T.size, T.sizeL, size_map, Nat.add_assoc]) (timed_reflect _)
    g A mon room 12 (fun M h => clock_uniform M h) xs k (A k) hk le_rfl
    (fun j hj => by
      have hj' : j < stList.length := by simpa [xs] using hj
      have hspec := hnames j hj'
      have hle : levelBudget clauseBudget (k + j) ≤ levelBudget clauseBudget (k + j + 1) :=
        runBudget_mono _ _ (Nat.le_succ _)
      simpa only [xs, stList, List.getElem_map, enc, g, Nat.add_assoc] using
        (ThetaCode.encode_size m _).trans (Nat.succ_le_succ (sizeBound_mono (hspec.2.2.trans hle))))
    (fun i j hj hij => by
      have hj' : j < stList.length := by simpa [xs] using hj
      have hi' : i < stList.length := hij.trans hj'
      have hi_spec := hnames i hi'
      have hj_spec := hnames j hj'
      have hlt : stList[j] < stList[i] := List.pairwise_iff_getElem.1 st.2.1 i j hi' hj' hij
      have hcap : raw (name stList[i]) < collapse (weight * ((m + 1 : ℕ) : Ordinal.{0})) :=
        hi_spec.2.1.trans_lt ((st.2.2 _ (List.getElem_mem hi')).trans_lt ha)
      simpa only [xs, List.getElem_map, enc] using
        ThetaCode.encode_reflect m hi_spec.1 hj_spec.1 hcap
          (hj_spec.2.1.trans_lt (hlt.trans_eq hi_spec.2.1.symm)))
  have hs : hardy buchholzSteps a x ≤ x + xs.length := by
    simpa only [xs, stList, List.length_map] using st.1
  have shape' : ∀ y ∈ ys, ∃ t c, y = timed 0 t c := by
    intro y hy; obtain ⟨t, _, c, h⟩ := shape y hy; exact ⟨t, c, h⟩
  have hroom := room k
  have hAk : A k = fgh 4 (k + 16) := rfl
  have short : hardy buchholzSteps a x ≤ treeNumber (m + 1) + ys.length := by omega
  exact short.trans_lt (prepend_data_opening legal shape' (treeNumber_spec (m + 1)).1 (by omega))

end Startup
end
end TreeLean.FDW
