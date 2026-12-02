import TreeLean.Proof.PublishedHardyGuarded
import TreeLean.Proof.PublishedHardyNames

/-! Explicit startup for simulating the finite-level trace. Ordinary TREE
on the data labels alone supplies the initial budget. -/
namespace TreeLean.FDW
open Ordinal Order OrdinaryDiagonal PublishedHardy Codes
noncomputable section
namespace Startup

/-- Tetration bounds for names and their tree codes. -/
private def S (k : ℕ) := a 2 (4*k+16)
/-- Three arrows allow for composition of the two tetration bounds. -/
private def A (k : ℕ) := a 3 (4*k+30)
private def g (k : ℕ) := sizeBound (levelBudget clauseBudget (k+1))+1

private theorem base (k : ℕ) : 4*k+40 ≤ S k := by
  have h := three_mul_le_a 2 (4*k+16)
  unfold S; omega

private theorem square_step (j : ℕ) (h : 4 ≤ a 2 j) : (a 2 j)^2 ≤ a 2 (j+1) := by
  rw [a_two_succ]
  exact (sq_le_two_pow _ h).trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)

private theorem fourth_step (k : ℕ) : (2*S k)^4 ≤ S (k+1) := by
  let j := 4*k+16
  have hh (i : ℕ) : 4 ≤ a 2 (j+i) := by have := three_mul_le_a 2 (j+i); dsimp [j] at *; omega
  have h1 := a_succ_ge_three_mul 1 j
  change 3*a 2 j ≤ a 2 (j+1) at h1
  have h2 := square_step (j+1) (hh 1)
  have h3 := square_step (j+2) (hh 2)
  have h4 := a_mono 2 (by omega : j+3 ≤ j+4)
  change (2*a 2 j)^4 ≤ a 2 (j+4)
  rw [show (4:ℕ)=2*2 by decide,pow_mul]
  exact (Nat.pow_le_pow_left ((Nat.pow_le_pow_left (by omega : 2*a 2 j ≤ a 2 (j+1)) 2).trans h2) 2).trans (h3.trans h4)

private theorem name_size (k : ℕ) : levelBudget clauseBudget k ≤ S k := by
  induction k with
  | zero => exact (by decide : 5 ≤ 40).trans (base 0)
  | succ k ih =>
    change max (k+1+5) (max (levelBudget clauseBudget k) (clauseBudget (levelBudget clauseBudget k) k)) ≤ _
    have b := base k
    have c := base (k+1)
    have sm : S k ≤ S (k+1) := a_mono 2 (by omega)
    refine max_le (by omega) (max_le (ih.trans sm) ?_)
    apply le_trans _ (fourth_step k)
    generalize eq : levelBudget clauseBudget k = u at *
    change (u+1)*((u+k+30)*(k+3)) ≤ (2*S k)^4
    have h := Nat.mul_le_mul (by omega : u+1 ≤ 2*S k)
      (Nat.mul_le_mul (by omega : u+k+30 ≤ 2*S k) (by omega : k+3 ≤ 2*S k))
    exact h.trans (by
      have hp : 1 ≤ 2*S k := by omega
      nlinarith [Nat.mul_le_mul_left ((2*S k)^3) hp])

private theorem tree_size_bound (k : ℕ) : sizeBound k ≤ S k := by
  induction k with
  | zero => exact (by decide : 1 ≤ 40).trans (base 0)
  | succ k ih =>
    apply le_trans _ (fourth_step k)
    change (k+4)*(k+4)*(k+4)*(sizeBound k+2) ≤ _
    have b := base k
    have h : k+4 ≤ 2*S k := by omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h h) h)
      (by omega : sizeBound k+2 ≤ 2*S k)).trans (le_of_eq (by ring))

private theorem room (k : ℕ) : 4*(g k+k+10) ≤ A k := by
  let j := 4*k+23
  have h0 : 4*(k+1)+16 ≤ a 3 j := by
    have := three_mul_le_a 3 j; dsimp [j] at *; omega
  have h1 : S (k+1) ≤ a 3 (j+1) := (a_mono 2 h0).trans_eq (a_succ_succ 2 j).symm
  have b := base (k+1)
  have t := name_size (k+1)
  have h2 := a_succ_ge_three_mul 2 (j+1)
  have h3 := a_succ_ge_three_mul 2 (j+2)
  change 3*a 3 (j+1) ≤ a 3 (j+2) at h2
  change 3*a 3 (j+2) ≤ a 3 (j+3) at h3
  have h4 : 4*levelBudget clauseBudget (k+1)+16 ≤ a 3 (j+3) := by omega
  have h5 : S (levelBudget clauseBudget (k+1)) ≤ a 3 (j+4) :=
    (a_mono 2 h4).trans_eq (a_succ_succ 2 (j+3)).symm
  have h6 := a_succ_ge_three_mul 2 (j+4)
  have h7 := a_succ_ge_three_mul 2 (j+5)
  change 3*a 3 (j+4) ≤ a 3 (j+5) at h6
  change 3*a 3 (j+5) ≤ a 3 (j+6) at h7
  have h8 := a_mono 3 (by dsimp [j]; omega : j+6 ≤ 4*k+30)
  have h9 := three_mul_le_a 3 (j+4)
  have sz := tree_size_bound (levelBudget clauseBudget (k+1))
  unfold g A
  have hk : k+10 ≤ a 3 (j+4) := by dsimp only [j] at h9 ⊢; omega
  omega

private theorem small_budget {M : ℕ} (hm : M < 10^13) : A (M+1) ≤ graham := by
  let D := 10^13
  have low : 40 ≤ a 2 3 := by norm_num [a,arrow]
  have huge : 4*(D+1)+30 ≤ a 2 4 :=
    (by decide : 4*(10^13+1)+30 ≤ 3^40).trans ((Nat.pow_le_pow_right (by decide) low).trans_eq (a_two_succ 3).symm)
  have h4 : 4*(M+1)+30 ≤ a 3 3 := by
    rw [a_succ_three 2]; exact (by dsimp only [D] at *; omega : 4*(M+1)+30 ≤ a 2 4).trans (a_mono 2 (by omega))
  have h5 : A (M+1) ≤ a 4 3 := (a_mono 3 h4).trans_eq (a_succ_three 3).symm
  have h6 := a_level_mono (four_le_grahamSeq 63) (by decide : 1 ≤ 3)
  exact h5.trans h6

/-- At large offsets, the hexation-scale one-colour sequence covers `A K` for any `K ≤ 2M + 4`. -/
private theorem clock_large {M K : ℕ} (hM : 10^13 ≤ M) (hK : K ≤ 2*M+4) :
    ∃ cs : List (T Unit), BadWL M cs ∧ A K ≤ cs.length := by
  let C := Cc 3
  have hc : C = 309697 := by decide
  let y := M/C-1
  have hy : 8*C+100 ≤ y := by change 8*309697+100 ≤ M/309697-1; omega
  have hpay : C*(y+1) ≤ M+1 := by
    have := Nat.div_mul_le_self M C
    have eq : y+1=M/C := Nat.sub_add_cancel (by dsimp only [y] at hy; omega)
    rw [eq,Nat.mul_comm]; omega
  obtain ⟨p,hp,d⟩ := V 3 (y+1) M (by omega) hpay
  have bound : 4*K+30 ≤ a 4 y := by
    have rem := Nat.lt_mul_div_succ M (by omega : 0<C)
    have eq : M/C+1 = y+2 := by dsimp only [y] at *; omega
    rw [eq] at rem
    have hyM : M < C*(y+2) := by simpa only [Nat.mul_comm] using rem
    have hh := sq_le_two_pow y (by omega)
    have pwr := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) y).trans
      ((a_one y) ▸ a_level_mono (by decide : 1 ≤ 4) (by omega : 1 ≤ y))
    exact (show 4*K+30 ≤ y^2 by rw [hc] at hy hyM; nlinarith [Nat.mul_le_mul_right y hy]).trans (hh.trans pwr)
  have ba : A K ≤ p := (a_mono 3 bound).trans ((a_succ_succ 3 y).symm.le.trans hp)
  obtain ⟨F,_,sz,desc⟩ := d.pairwise
  refine ⟨List.ofFn (fun i : Fin (p+1) => F i), ⟨?_,?_⟩, by simpa using ba.trans (Nat.le_succ p)⟩
  · intro i hi; simp only [List.getElem_ofFn]; have := sz i (by simpa using hi); omega
  · intro i j hj hij; simp only [List.getElem_ofFn]; exact not_emb_of_ov_lt (desc i j hij (by simpa using hj))

/-- An offset of twelve suffices throughout. At small offsets the fixed
Graham-length sequence pays the budget, and at larger offsets level V 3 does. -/
private theorem clock {M : ℕ} (hm : 12 ≤ M) :
    ∃ cs : List (T Unit), BadWL M cs ∧ A (M+1) ≤ cs.length := by
  let D := 10^13
  by_cases big : D ≤ M
  · exact clock_large big (by omega)
  · obtain ⟨cs,hs,hl⟩ := weakTree12_gt_graham
    exact ⟨cs,⟨fun i hi => (hs.size_le i hi).trans (by omega),hs.no_emb⟩,(small_budget (by dsimp [D] at big; omega)).trans hl.le⟩

private theorem opening (n : ℕ) (hn : 3 ≤ n) : A (max 12 n) ≤ treeNumber n := by
  by_cases h : 13 ≤ n
  · obtain ⟨cs,hc,hl⟩ := clock (M := n-1) (by omega)
    obtain ⟨xs,hxs,len⟩ := clock_prefix_with_labels (r := n) (n-1) (by omega) hc
    have cap := (treeNumber_spec n).2 xs hxs
    rw [show n-1+1=n by omega] at hl
    rw [max_eq_right (by omega)]
    exact hl.trans (by omega)
  · obtain ⟨xs,hxs,hl⟩ := TREE3_gt_graham
    have cap := (treeNumber_spec 3).2 xs hxs
    rw [max_eq_left (by omega)]
    exact (small_budget (M := 11) (by decide)).trans (hl.le.trans
      (cap.trans (treeNumber_strictMono.monotone hn)))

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
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · have h := cnt_mono none h
      rw [cnt_map_avoid some none (by simp)] at h
      simp [wrap,cnt] at h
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
    have ei : i=0 := by omega
    have ej : j=1 := by omega
    subst i; subst j
    change T.Emb (mix tag) (wrap tag (mix blue)) at he
    cases he with
    | sub hm h =>
      obtain rfl := List.mem_singleton.1 hm
      have bad := cnt_mono tag (wrap_reflect none h)
      simp [cnt,cntL] at bad

/-- The first two mixed trees exclude the tag from the remaining opening.
The latter carries an offset-one two-colour sequence under two wrappers. -/
private theorem two_opening {ys : List (T Colour)} (legal : BadWL (A 12) ys)
    (shape : ∀ y ∈ ys, ∃ t c, y = timed 0 t c) : A 12 + ys.length < treeNumber 4 := by
  let f (i : Fin 2) : Colour := if i=0 then none else blue
  let fill (t : T (Fin 2)) := wrap none (wrap blue (T.map f t))
  obtain ⟨ts,ht,long⟩ := TREE3_gt_graham
  obtain ⟨xs,hxs,len⟩ := (C.treege_succ_iff 2 (ts.length-1)).1
    (show TREEge 3 (ts.length-1+1) from ⟨ts,ht,by omega⟩)
  let body := xs.map fill
  have hb : BadWL (1+firstPair.length) body := by
    constructor
    · intro i hi
      have hi' : i < xs.length := by simpa [body] using hi
      have h := hxs.size_le i hi'
      simpa only [body,List.getElem_map,fill,wrap,T.size,T.sizeL,size_map,firstPair,
        List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add] using (show 1+(1+xs[i].size) ≤ i+1+(1+(1+1)) by omega)
    · intro i j hj hij e
      simp only [body,List.getElem_map] at e
      apply hxs.no_emb i j (by simpa [body] using hj) hij
      exact of_not_not (fun no => not_emb_map f (fun c => if c=none then 0 else 1)
        (fun i => by fin_cases i <;> decide) no (wrap_reflect blue (wrap_reflect none e)))
  let pre := firstPair ++ body
  have hp : BadWL 1 pre := append_badWL pair_bad hb (by
    intro s hs t ht he
    obtain ⟨v,_,rfl⟩ := List.mem_map.1 ht
    have h := cnt_mono tag he
    have z := cnt_map_avoid f tag (by intro i; fin_cases i <;> decide) v
    simp only [firstPair,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> simp [fill,wrap,mix,cnt,cntL,T.leaf,z] at h)
  have room : A 12 ≤ pre.length := by
    have hh : A 12 ≤ graham := small_budget (M := 11) (by decide)
    simp only [pre,firstPair,List.length_append,List.length_cons,List.length_nil,body,List.length_map]
    omega
  apply lt_of_le_of_lt (Nat.add_le_add_right room _)
  apply prepend_disjoint_opening hp legal (by omega)
  intro s hs y hy he
  obtain ⟨u,c,rfl⟩ := shape y hy
  rcases List.mem_append.1 hs with h|h
  · simp only [firstPair,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact mixed_avoids 0 (t := T.leaf tag) (by decide) u c he
    · exact mixed_avoids 1 (t := T.leaf blue) (by decide) u c (child_emb he _ _ rfl (mix blue) (by simp))
  · obtain ⟨v,_,rfl⟩ := List.mem_map.1 h
    exact mixed_avoids 1 (t := wrap blue (T.map f v)) (by simp [wrap,cnt]) u c he

/-- All n data colours can be reused for the opening, which already on
three colours exceeds the cost of starting the simulation. -/
theorem lower (n : ℕ) (hn : 2 ≤ n) :
    hardy buchholzSteps limitOrdinal n < treeNumber (n+2) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  apply bound_at_strict_level_code 0 Guarded.code Guarded.code_size Guarded.code_reflect k
  intro a enc
  dsimp only
  intro size reflect
  let n := k+1
  let v := max 12 n
  let xs := (states buchholzSteps a n).map enc
  have mon : Monotone A := fun _ _ h => a_mono 3 (by omega)
  have mg : Monotone g := fun _ _ h => Nat.succ_le_succ
    (sizeBound_mono (runBudget_mono _ _ (Nat.succ_le_succ h)))
  have nv : n ≤ v := le_max_right ..
  have st := states_spec buchholzSteps a n
  obtain ⟨ys,legal,len,shape⟩ := clock_blocks_of_pair (timed (0 : Fin n))
    (fun t c => by simp [timed,T.size,T.sizeL,size_map,Nat.add_assoc]) (timed_reflect _)
    g A mon room 12 (fun M h => clock h) xs v (A v) (le_max_left ..) le_rfl
    (fun j hj => by
      simp only [xs,List.getElem_map]
      exact (size j (by simpa [xs,n] using hj)).trans (mg (by omega : n+j ≤ v+j)))
    (fun i j hj hij => by
      simp only [xs,List.getElem_map]
      exact reflect _ (List.getElem_mem _) _ (List.getElem_mem _) (List.pairwise_iff_getElem.1 st.2.1
        i j (by simpa [xs] using hij.trans hj) (by simpa [xs] using hj) hij))
  have hs : hardy buchholzSteps a n ≤ n+xs.length := by simpa only [xs,List.length_map] using st.1
  change hardy buchholzSteps a n < treeNumber (n+2)
  have shape' : ∀ y ∈ ys, ∃ t c, y = timed 0 t c := by
    intro y hy; obtain ⟨t,_,c,h⟩ := shape y hy; exact ⟨t,c,h⟩
  have hroom := room v
  have short : hardy buchholzSteps a n ≤ A v + ys.length := by omega
  apply short.trans_lt
  by_cases big : 3 ≤ n
  · have o := opening n big
    change A v ≤ treeNumber n at o
    exact (Nat.add_le_add_right o _).trans_lt
      (prepend_data_opening legal shape' (treeNumber_spec n).1 (by omega))
  · obtain rfl : k=1 := by dsimp only [n] at big; omega
    exact two_opening legal shape'

/-- Eventual dominance below `Λ`: for every `α < Λ` and every fixed shift `c`,
`TREE(n)` eventually exceeds `H_α(n + c)` without assuming monotonicity of `H_α`. -/
theorem dominates_below {α : Ordinal.{0}} (hα : α < limitOrdinal) (c : ℕ) :
    ∃ N, ∀ n ≥ N, hardy buchholzSteps α (n + c) < treeNumber n := by
  obtain ⟨t, ht, htr⟩ := exists_normal_name hα
  have hsup : ∃ m₀ : ℕ, α < levelBase m₀ 0 := by
    simpa only [limitOrdinal, Ordinal.lt_iSup_iff] using hα
  obtain ⟨m₀, hm₀⟩ := hsup
  obtain ⟨name, hname⟩ := names_from_budget buchholzSteps clauseBudget
    clauseBudget_mono (name_bound_of_clauses _ buchholz_sum (cover_of_equation buchholz_principal))
  refine ⟨max (10^13 + 3) (max m₀ (sizeOf t) + c + 100), fun n hn => ?_⟩
  let q := n - 3
  have hqn : q + 1 + 2 = n := by dsimp only [q]; omega
  have hqBig : 10^13 ≤ q := by dsimp only [q]; omega
  let k := n + c
  have hcap : α < collapse (weight * (q + 1 : ℕ)) := by
    rw [collapse_level]
    exact hm₀.trans_le (levelBase_mono_level (by dsimp only [q]; omega) 0)
  have hspec := hname α t k k ht htr le_rfl (by dsimp only [k]; omega)
  let st := states_spec buchholzSteps α k
  let enc (u : Ordinal.{0}) : T (Fin (q + 1)) := Guarded.code q (name u)
  let xs := (states buchholzSteps α k).map enc
  have mon : Monotone A := fun _ _ h => a_mono 3 (by omega)
  have hlen_xs : xs.length = (states buchholzSteps α k).length := List.length_map ..
  obtain ⟨ys, legal, len, shape⟩ := clock_blocks_of_pair (timed (0 : Fin (q + 1)))
    (fun u d => by simp [timed, T.size, T.sizeL, size_map, Nat.add_assoc]) (timed_reflect _)
    g A mon room 12 (fun M h => clock h) xs k (A k) (by dsimp only [k]; omega) le_rfl
    (fun j hj => by
      simp only [xs, List.getElem_map, enc]
      have hj' : j < (states buchholzSteps α k).length := by rwa [← hlen_xs]
      have h1 := Guarded.code_size q (name (states buchholzSteps α k)[j])
      have h2 := (hspec j hj').2.2
      have h3 : levelBudget clauseBudget (k + j) ≤ levelBudget clauseBudget (k + j + 1) :=
        runBudget_mono _ _ (Nat.le_succ _)
      exact h1.trans (Nat.succ_le_succ (sizeBound_mono (h2.trans h3))))
    (fun i j hj hij => by
      simp only [xs, List.getElem_map, enc]
      have hj' : j < (states buchholzSteps α k).length := by rwa [← hlen_xs]
      have hi' : i < (states buchholzSteps α k).length := hij.trans hj'
      have hsi := hspec i hi'
      have hsj := hspec j hj'
      have hlt : (states buchholzSteps α k)[j] < (states buchholzSteps α k)[i] :=
        List.pairwise_iff_getElem.1 st.2.1 i j hi' hj' hij
      have hmem := st.2.2 _ (List.getElem_mem hi')
      exact Guarded.code_reflect q hsi.1 hsj.1 (hsi.2.1.trans_lt (hmem.trans_lt hcap))
        (hsj.2.1.trans_lt (hlt.trans_eq hsi.2.1.symm)))
  have hs : hardy buchholzSteps α k ≤ k + xs.length := by simpa only [xs, List.length_map] using st.1
  have hroom := room k
  have short : hardy buchholzSteps α k ≤ A k + ys.length := by omega
  obtain ⟨cs, hc, hcl⟩ := clock_large hqBig (K := k) (by dsimp only [q, k]; omega)
  obtain ⟨os, hos, holen⟩ := clock_prefix_with_labels (r := q + 1) q (Nat.lt_succ_self q) hc
  have hop : A k ≤ treeNumber (q + 1) := hcl.trans (by
    have cap := (treeNumber_spec (q + 1)).2 os hos
    omega)
  have shape' : ∀ y ∈ ys, ∃ u d, y = timed 0 u d := by
    intro y hy; obtain ⟨u, _, d, h⟩ := shape y hy; exact ⟨u, d, h⟩
  have hgoal : hardy buchholzSteps α k < treeNumber (q + 1 + 2) :=
    short.trans_lt ((Nat.add_le_add_right hop _).trans_lt
      (prepend_data_opening legal shape' (treeNumber_spec (q + 1)).1 (by omega)))
  simpa only [k, hqn] using hgoal

end Startup
end
end TreeLean.FDW
