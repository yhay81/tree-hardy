import TreeLean.Semantic.ExactNQO
import TreeLean.Semantic.Upper
import TreeLean.Semantic.Lower

/-!
# True Two-Vertex Residual Upper Bound `TREE(q + 2) < H_{τ_q}(w)`

Replaces the Higman word proxy `R_q = ϑ(Ω^ω · q + ϑ(Ω · Θ_q))` in `TreeLean.Semantic.Upper`
with the **true** two-vertex residual maximal order type

  `τ_q := trueTwoVertexRank q = ϑ(Ω^ω · q + Θ_q^ω)`

via the exact-order-type NQO calculus (`TreeLean.Semantic.ExactNQO`).

Main results:
1. **Exactness & ordering** (`ordE_two_vertex_residual`, `secondMarker_lt_trueTwoVertexRank`,
   `trueTwoVertexRank_lt_twoVertexRank`):
   for every `q ≥ 1`, `ordE (trimTree q [.word (.tree q [])]) = τ_q` and `b_q{2} < τ_q < R_q < b_q{3}`.
2. **True-residual upper bound under `(G3)+(G4)+(G5)` (`GoodFS`)**
   (`treeNumber_lt_hardy_trueTwoVertexRank_of_goodFS`, `treeNumber_lt_hardy_trueTwoVertexRank`):
   for every `GoodFS fs`, every `q ≥ 1`, and every `w ≥ 7`,
   `treeNumber (q + 2) < hardy fs (trueTwoVertexRank q) w`.
   In particular, for every `q ≥ 2`, `treeNumber (q + 2) < hardy fs (trueTwoVertexRank q) (treeNumber (q + 1))`.
3. **Successor-collapse upper bound under `(G3)+(G4)` alone**
   (`treeNumber_lt_hardy_trueTwoVertexRankSucc_of_step`):
   for every `q ≥ 1` and `w ≥ 17`, `treeNumber (q + 2) < hardy fs (trueTwoVertexRankSucc q) w`.
-/

namespace TreeLean.Semantic

open Ordinal Order TreeLean TreeLean.Theta TreeLean.FDW TreeLean.C
open TreeLean.Semantic.NQO TreeLean.Semantic.ExactNQO
open Classical

noncomputable section

/-! ## 1. The true two-vertex residual rank `τ_q = ϑ(Ω^ω · q + Θ_q^ω)` and its norms -/

/-- Exact two-vertex residual maximal order type `τ_q = ϑ(Ω^ω · q + Θ_q^ω)`. -/
abbrev trueTwoVertexRank (q : ℕ) : Ordinal.{0} :=
  collapse (weight * (q : Ordinal.{0}) + collapse (weight * (q : Ordinal.{0})) ^ ω)

/-- Immediate successor collapse `τ_q' = ϑ(Ω^ω · q + Θ_q^ω + 1)`. -/
abbrev trueTwoVertexRankSucc (q : ℕ) : Ordinal.{0} :=
  collapse (weight * (q : Ordinal.{0}) + collapse (weight * (q : Ordinal.{0})) ^ ω + 1)

/-- Second canonical entry `τ_q{2} = ϑ(Ω^ω · q + Θ_q^2)` below `τ_q`. -/
abbrev tauTwo (q : ℕ) : Ordinal.{0} :=
  collapse (weight * (q : Ordinal.{0}) + collapse (weight * (q : Ordinal.{0})) ^ (2 : Ordinal.{0}))

private theorem theta_level_eps {q : ℕ} (hq : 1 ≤ q) :
    ω ^ collapse (weight * (q : Ordinal.{0})) = collapse (weight * (q : Ordinal.{0})) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  simpa [Nat.cast_succ] using collapse_level_eps r

private theorem theta_opow_omega_eq {q : ℕ} (hq : 1 ≤ q) :
    ω ^ (ω ^ (collapse (weight * (q : Ordinal.{0})) + 1)) =
      collapse (weight * (q : Ordinal.{0})) ^ ω := by
  set θ := collapse (weight * (q : Ordinal.{0}))
  have he : ω ^ θ = θ := theta_level_eps hq
  calc ω ^ (ω ^ (θ + 1)) = ω ^ (ω ^ θ * ω) := by rw [opow_add_one]
    _ = ω ^ (θ * ω) := by rw [he]
    _ = (ω ^ θ) ^ ω := opow_mul ω θ ω
    _ = θ ^ ω := by rw [he]

private theorem theta_opow_two_eq {q : ℕ} (hq : 1 ≤ q) :
    ω ^ (collapse (weight * (q : Ordinal.{0})) * (2 : Ordinal.{0})) =
      collapse (weight * (q : Ordinal.{0})) ^ (2 : Ordinal.{0}) := by
  set θ := collapse (weight * (q : Ordinal.{0}))
  have he : ω ^ θ = θ := theta_level_eps hq
  calc ω ^ (θ * (2 : Ordinal.{0})) = (ω ^ θ) ^ (2 : Ordinal.{0}) := opow_mul ω θ 2
    _ = θ ^ (2 : Ordinal.{0}) := by rw [he]

private theorem theta_opow_omega_lt_top {q : ℕ} (hq : 1 ≤ q) :
    collapse (weight * (q : Ordinal.{0})) ^ ω < limitOrdinal := by
  rw [← theta_opow_omega_eq hq]
  have h1 : collapse (weight * (q : Ordinal.{0})) < limitOrdinal := collapse_level_lt_top q
  exact eps_opow_lt top_epsilon (eps_opow_lt top_epsilon (add_one_lt_of_limit (eps_limit top_epsilon) h1))

private theorem theta_opow_two_lt_omega {q : ℕ} (hq : 1 ≤ q) :
    collapse (weight * (q : Ordinal.{0})) ^ (2 : Ordinal.{0}) <
      collapse (weight * (q : Ordinal.{0})) ^ ω := by
  have he := theta_level_eps hq
  have h1 := eps_one_lt he
  exact (opow_lt_opow_iff_right h1).2 (natCast_lt_omega0 2)

private theorem theta_opow_two_lt_top {q : ℕ} (hq : 1 ≤ q) :
    collapse (weight * (q : Ordinal.{0})) ^ (2 : Ordinal.{0}) < limitOrdinal :=
  (theta_opow_two_lt_omega hq).trans (theta_opow_omega_lt_top hq)

private theorem singleton_oT' {q : ℕ} (hq : 1 ≤ q) (u : Ordinal.{0}) :
    oT q [u] = collapse (weight * (q : Ordinal.{0}) + u) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  simp only [oT, List.reverse_cons, List.reverse_nil, List.nil_append, pack,
    List.length_nil, pow_zero, one_mul, add_zero, big_add_weight_mul_succ]

private theorem ordE_tree_nil {q : ℕ} (hq : 1 ≤ q) :
    ordE (.tree q []) = collapse (weight * (q : Ordinal.{0})) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  simp only [ordE, List.map_nil, oT, List.reverse_nil, pack, add_zero, big_add_weight_mul_succ]

/-- The exact order type of the two-vertex residual `trimTree q [.word (.tree q [])]`
is `τ_q = ϑ(Ω^ω · q + Θ_q^ω)`. -/
theorem ordE_two_vertex_residual {q : ℕ} (hq : 1 ≤ q) :
    ordE (trimTree q [.word (.tree q [])]) = trueTwoVertexRank q := by
  rw [ordE_trimTree, List.map_singleton, singleton_oT' hq, ordE, ordE_tree_nil hq,
    theta_opow_omega_eq hq]

theorem trueTwoVertexRank_eps {q : ℕ} (hq : 1 ≤ q) :
    ω ^ trueTwoVertexRank q = trueTwoVertexRank q := by
  rw [← ordE_two_vertex_residual hq, ordE_trimTree]
  exact oT_eps q fun a ha => by
    obtain ⟨Y, _, rfl⟩ := List.mem_map.1 ha; exact ordE_lt_big Y

theorem trueTwoVertexRank_lt_top {q : ℕ} (hq : 1 ≤ q) :
    trueTwoVertexRank q < limitOrdinal := by
  rw [← ordE_two_vertex_residual hq]
  exact ordE_lt_top _

theorem tauTwo_eq_oT {q : ℕ} (hq : 1 ≤ q) :
    tauTwo q = oT q [collapse (weight * (q : Ordinal.{0})) ^ (2 : Ordinal.{0})] :=
  (singleton_oT' hq _).symm

theorem tauTwo_eps {q : ℕ} (hq : 1 ≤ q) :
    ω ^ tauTwo q = tauTwo q := by
  rw [tauTwo_eq_oT hq]
  exact oT_eps q (by simpa using (theta_opow_two_lt_top hq).trans top_lt_big)

theorem tauTwo_lt_top {q : ℕ} (hq : 1 ≤ q) : tauTwo q < limitOrdinal := by
  rw [tauTwo_eq_oT hq]
  exact oT_lt_top q (by simpa using theta_opow_two_lt_top hq)

theorem tauTwo_lt_trueTwoVertexRank {q : ℕ} (hq : 1 ≤ q) :
    tauTwo q < trueTwoVertexRank q := by
  rw [tauTwo_eq_oT hq, ← ordE_two_vertex_residual hq, ordE_trimTree, List.map_singleton]
  have h1 : ordE (.word (.tree q [])) = collapse (weight * (q : Ordinal.{0})) ^ ω := by
    rw [ordE, ordE_tree_nil hq, theta_opow_omega_eq hq]
  rw [h1]
  have hbig : ∀ x ∈ [collapse (weight * (q : Ordinal.{0})) ^ ω], x < big := by
    simpa using (theta_opow_omega_lt_top hq).trans top_lt_big
  have hlt := theta_opow_two_lt_omega hq
  exact oT_lt_mid q (A := []) (A' := []) (B := []) rfl hbig hlt (by
    intro a ha; simp only [List.nil_append, List.mem_singleton] at ha; subst ha
    exact hlt.trans (lt_oT hbig (by simp)))

private theorem trueTwoVertexRankSucc_eq_oT {q : ℕ} (hq : 1 ≤ q) :
    trueTwoVertexRankSucc q = oT q [collapse (weight * (q : Ordinal.{0})) ^ ω + 1] := by
  rw [singleton_oT' hq, trueTwoVertexRankSucc, add_assoc]

theorem trueTwoVertexRank_lt_succ {q : ℕ} (hq : 1 ≤ q) :
    trueTwoVertexRank q < trueTwoVertexRankSucc q := by
  have h1 : collapse (weight * (q : Ordinal.{0})) ^ ω + 1 < big :=
    add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) ((theta_opow_omega_lt_top hq).trans top_lt_big)
  have h2 : collapse (weight * (q : Ordinal.{0})) ^ ω + 1 < weight := h1.trans_le big_le_weight
  have hroom : weight * (q : Ordinal.{0}) + collapse (weight * (q : Ordinal.{0})) ^ ω + 1 < endpoint := by
    rw [add_assoc]; exact W_mul_add_lt_omega h2
  have heps : ω ^ trueTwoVertexRankSucc q = trueTwoVertexRankSucc q := by
    rw [trueTwoVertexRankSucc_eq_oT hq]; exact oT_eps q (by simpa using h1)
  have hlt_arg : weight * (q : Ordinal.{0}) + collapse (weight * (q : Ordinal.{0})) ^ ω <
      weight * (q : Ordinal.{0}) + collapse (weight * (q : Ordinal.{0})) ^ ω + 1 :=
    lt_add_one _
  refine (collapse_lt_iff hlt_arg hroom.le).2 ?_
  have hlt_dig : collapse (weight * (q : Ordinal.{0})) ^ ω < trueTwoVertexRankSucc q := by
    rw [trueTwoVertexRankSucc_eq_oT hq]
    exact (lt_add_one _).trans (lt_oT (by simpa using h1) (by simp))
  exact (affordable_epsilon (hlt_arg.trans hroom).le heps).2 (fun j => by
    rw [dig_W_mul_add]
    cases j with
    | zero =>
      rw [dig_zero, mod_eq_of_lt ((theta_opow_omega_lt_top hq).trans top_lt_big)]
      exact hlt_dig
    | succ j =>
      rw [dig_eq_zero_of_lt goodOmega_omegaOne
        (((theta_opow_omega_lt_top hq).trans top_lt_big).trans_le
          (by simpa [pow_one] using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos j)))]
      exact eps_pos heps)

theorem trueTwoVertexRankSucc_lt_top {q : ℕ} (hq : 1 ≤ q) :
    trueTwoVertexRankSucc q < limitOrdinal := by
  rw [trueTwoVertexRankSucc_eq_oT hq]
  exact oT_lt_top q (by simpa using add_one_lt_of_limit (eps_limit top_epsilon) (theta_opow_omega_lt_top hq))

theorem trueTwoVertexRankSucc_eps {q : ℕ} (hq : 1 ≤ q) :
    ω ^ trueTwoVertexRankSucc q = trueTwoVertexRankSucc q := by
  rw [trueTwoVertexRankSucc_eq_oT hq]
  have h1 : collapse (weight * (q : Ordinal.{0})) ^ ω + 1 < big :=
    add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) ((theta_opow_omega_lt_top hq).trans top_lt_big)
  exact oT_eps q (by simpa using h1)

/-- Strict ordering `b_q{2} < τ_q` for all `q ≥ 1`. -/
theorem secondMarker_lt_trueTwoVertexRank {q : ℕ} (hq : 1 ≤ q) :
    semSteps.bracket (collapse (weight * (q : Ordinal.{0}) + big)) 2 < trueTwoVertexRank q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hsm : semSteps.bracket (collapse (weight * ((r + 1 : ℕ) : Ordinal.{0}) + big)) 2 =
      oT (r + 1) [collapse (weight * ((r + 1 : ℕ) : Ordinal.{0}))] := by
    simpa [singleton_oT' hq, Function.iterate_succ_apply'] using sem_monomial (r + 1) 0 2
  rw [hsm, ← ordE_two_vertex_residual hq, ordE_trimTree, List.map_singleton]
  have h1 : ordE (.word (.tree (r + 1) [])) = collapse (weight * ((r + 1 : ℕ) : Ordinal.{0})) ^ ω := by
    rw [ordE, ordE_tree_nil hq, theta_opow_omega_eq hq]
  rw [h1]
  have hbig : ∀ x ∈ [collapse (weight * ((r + 1 : ℕ) : Ordinal.{0})) ^ ω], x < big := by
    simpa using (theta_opow_omega_lt_top hq).trans top_lt_big
  have hlt : collapse (weight * ((r + 1 : ℕ) : Ordinal.{0})) <
      collapse (weight * ((r + 1 : ℕ) : Ordinal.{0})) ^ ω := by
    have he := theta_level_eps hq
    simpa only [opow_one] using (opow_lt_opow_iff_right (eps_one_lt he)).2 one_lt_omega0
  exact oT_lt_mid (r + 1) (A := []) (A' := []) (B := []) rfl hbig hlt (by
    intro a ha; simp only [List.nil_append, List.mem_singleton] at ha; subst ha
    exact hlt.trans (lt_oT hbig (by simp)))

/-- Strict ordering `τ_q < R_q` (true two-vertex residual is strictly below the Higman proxy `R_q`). -/
theorem trueTwoVertexRank_lt_twoVertexRank {q : ℕ} (hq : 1 ≤ q) :
    trueTwoVertexRank q < twoVertexRank q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hR : twoVertexRank (r + 1) =
      oT (r + 1) [collapse (big * collapse (weight * ((r + 1 : ℕ) : Ordinal.{0})))] := by
    rw [twoVertexRank, ord_trimTree, ord, List.map_singleton]
    congr 1; congr 1
    rw [ord, ord, List.map_nil, oT, oT]
    simp only [List.reverse_nil, pack, add_zero, mul_zero,
      List.reverse_cons, List.nil_append, List.cons_append,
      List.length_nil, List.length_cons, Nat.zero_add, pow_zero, pow_one,
      Nat.cast_zero, big_add_weight_mul_succ]
    have he := theta_level_eps hq
    have h := congrArg (fun z : Ordinal.{0} => big * z)
      (Ordinal.one_add_of_omega0_le (omega0_lt_of_omega0_opow_eq_self he).le)
    exact congrArg collapse (by simpa only [mul_add, mul_one] using h)
  rw [hR, ← ordE_two_vertex_residual hq, ordE_trimTree, List.map_singleton]
  have h1 : ordE (.word (.tree (r + 1) [])) = collapse (weight * ((r + 1 : ℕ) : Ordinal.{0})) ^ ω := by
    rw [ordE, ordE_tree_nil hq, theta_opow_omega_eq hq]
  rw [h1]
  set θ := collapse (weight * ((r + 1 : ℕ) : Ordinal.{0}))
  have hθ_big : θ < big := (collapse_level_lt_top (r + 1)).trans top_lt_big
  have hba_lt : big * θ < big ^ 2 := by
    simpa [pow_succ] using mul_lt_mul_of_pos_left hθ_big (Omega_pos goodOmega_omegaOne)
  have hba_ep : big * θ < endpoint :=
    (hba_lt.trans (pow_lt_W goodOmega_omegaOne 2)).trans_le (le_mul_left weight omega0_pos)
  have heps_ba : ω ^ collapse (big * θ) = collapse (big * θ) :=
    high_candidate_epsilon
      ((mul_one big).symm.le.trans (mul_le_mul_right (eps_one_lt (theta_level_eps hq)).le big))
      (collapse_isLeast hba_ep.le).1
  have hθ_lt_ba : θ < collapse (big * θ) := by
    have haff := (collapse_isLeast hba_ep.le).1.2.2.1
    have hd := (affordable_epsilon hba_ep.le heps_ba).1 haff 1
    have hd1 : dig big 1 (big * θ) = θ := by
      simpa using dig_top goodOmega_omegaOne (k := 1) hθ_big (pow_pos' goodOmega_omegaOne 1)
    rwa [hd1] at hd
  have hpow_lt : θ ^ ω < collapse (big * θ) := by
    rw [← theta_opow_omega_eq hq]
    exact eps_opow_lt heps_ba (eps_opow_lt heps_ba (add_one_lt_of_limit (eps_limit heps_ba) hθ_lt_ba))
  have hbig : ∀ x ∈ [collapse (big * θ)], x < big := by
    simpa using (collapse_isLeast hba_ep.le).1.1
  exact oT_lt_mid (r + 1) (A := []) (A' := []) (B := []) rfl hbig hpow_lt (by
    intro a ha; simp only [List.nil_append, List.mem_singleton] at ha; subst ha
    exact hpow_lt.trans (lt_oT hbig (by simp)))

private theorem norm_singleton_oT' {q : ℕ} (hq : 1 ≤ q) {u : Ordinal.{0}}
    (hu1 : 1 < u) (htop : u < limitOrdinal) :
    norm (oT q [u]) = 1 + norm u := by
  have hu : u < big := htop.trans top_lt_big
  have hw := hu.trans_le big_le_weight
  have hroom : weight * (q : Ordinal.{0}) + u < endpoint := W_mul_add_lt_omega hw
  have hm : (weight * (q : Ordinal.{0}) + u) % weight < big ^ 1 := by
    rw [mul_add_mod_self, mod_eq_of_lt hw, pow_one]; exact hu
  have hd : dig big 0 (weight * (q : Ordinal.{0}) + u) = u := by
    rw [dig_W_mul_add, dig_zero, mod_eq_of_lt hu]
  have hb := oT_lt_top q (as := [u]) (by simpa using htop)
  rw [singleton_oT' hq] at hb ⊢
  rw [norm_collapse hroom hb hm]
  simp only [Finset.range_one, Finset.sup_singleton, normDigFn, hd, hu1.ne',
    (zero_lt_one.trans hu1).ne', and_false, ite_false, Nat.zero_max]
  have := norm_pos u
  omega

/-- Exact intrinsic norm `norm (τ_q) = 5` for all `q ≥ 1`. -/
theorem norm_trueTwoVertexRank {q : ℕ} (hq : 1 ≤ q) : norm (trueTwoVertexRank q) = 5 := by
  set θ := collapse (weight * (q : Ordinal.{0}))
  have hθ_eps : ω ^ θ = θ := theta_level_eps hq
  have hθ_top : θ < limitOrdinal := collapse_level_lt_top q
  have hθ_big : θ < big := hθ_top.trans top_lt_big
  have hθw_eq : collapse θ = θ * ω := by
    rcases collapse_small_eq_opow_or_succ hθ_big with h | h
    · exfalso
      have hlt := (affordable_small hθ_big).1 (small_spec hθ_big).1.2.2.1
      rw [h, hθ_eps] at hlt; exact hlt.false
    · rw [h, opow_add_one, hθ_eps]
  have hθw_norm : norm (θ * ω) = 3 := by
    rw [← hθw_eq, norm_collapse_small hθ_top, norm_collapse_level q]
  have hθw_top : θ * ω < limitOrdinal := by
    have hm := isPrincipal_mul_omega0_opow_opow limitOrdinal
    rw [top_epsilon, top_epsilon] at hm; exact hm hθ_top omega_lt_top
  have hθw_big : θ * ω < big := hθw_top.trans top_lt_big
  have hθpow_eq : collapse (θ * ω) = θ ^ ω := by
    have hnot_eps : ω ^ (θ * ω) ≠ θ * ω := by
      intro heq
      have h1 : θ * ω < ω ^ (θ * ω) := by
        calc θ * ω = ω ^ θ * ω := by rw [hθ_eps]
          _ = ω ^ (θ + 1) := (opow_add_one ω θ).symm
          _ < ω ^ (θ * ω) := (opow_lt_opow_iff_right one_lt_omega0).2
              (by
                calc θ + 1 < θ + θ := (add_lt_add_iff_left θ).2 (eps_one_lt hθ_eps)
                  _ = θ * (2 : Ordinal.{0}) := by rw [← one_add_one_eq_two, mul_add, mul_one]
                  _ < θ * ω := mul_lt_mul_of_pos_left (natCast_lt_omega0 2) (eps_pos hθ_eps))
      exact h1.ne' heq
    have hlim : IsSuccLimit (θ * ω) := isSuccLimit_mul_right (eps_pos hθ_eps) isSuccLimit_omega0
    have hle : collapse (θ * ω) ≤ ω ^ (θ * ω) := by
      have hlt_v : θ * ω < ω ^ (θ * ω) :=
        lt_of_le_of_ne (right_le_opow _ one_lt_omega0) (Ne.symm hnot_eps)
      refine (small_spec hθw_big).2 ⟨pres_opow _ hθw_big, ⟨θ * ω, rfl⟩, (affordable_small hθw_big).2 hlt_v, ?_⟩
      intro u hu _
      rcases collapse_small_eq_opow_or_succ (hu.trans hθw_big) with h | h
      · rw [h]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hu
      · rw [h]; exact (opow_lt_opow_iff_right one_lt_omega0).2 (hlim.succ_lt hu)
    have heq : collapse (θ * ω) = ω ^ (θ * ω) := le_antisymm hle (opow_le_collapse_small hθw_big)
    rw [heq, opow_mul, hθ_eps]
  have hθpow_norm : norm (θ ^ ω) = 4 := by
    rw [← hθpow_eq, norm_collapse_small hθw_top, hθw_norm]
  have hu1 : 1 < θ ^ ω := (eps_one_lt hθ_eps).trans
    (by simpa only [opow_one] using (opow_lt_opow_iff_right (eps_one_lt hθ_eps)).2 one_lt_omega0)
  dsimp only [trueTwoVertexRank]
  rw [← singleton_oT' hq, norm_singleton_oT' hq hu1 (theta_opow_omega_lt_top hq), hθpow_norm]

/-- Exact intrinsic norm `norm (τ_q{2}) = 6` for all `q ≥ 1`. -/
theorem norm_tauTwo {q : ℕ} (hq : 1 ≤ q) : norm (tauTwo q) = 6 := by
  set θ := collapse (weight * (q : Ordinal.{0}))
  have hθ_eps : ω ^ θ = θ := theta_level_eps hq
  have hθ_top : θ < limitOrdinal := collapse_level_lt_top q
  have hθ2_eq : θ * (2 : Ordinal.{0}) = θ + θ := by rw [← one_add_one_eq_two, mul_add, mul_one]
  have hθ2_norm : norm (θ * (2 : Ordinal.{0})) = 4 := by
    rw [hθ2_eq]
    have hp : ω ^ θ + θ < ω ^ θ * ω := by
      rw [hθ_eps, ← hθ2_eq]; exact mul_lt_mul_of_pos_left (natCast_lt_omega0 2) (eps_pos hθ_eps)
    have h1 := norm_sum_cnf (e := θ) (r := θ) (eps_pos hθ_eps).ne' hp
    rw [hθ_eps, norm_collapse_level q] at h1; exact h1
  have hθ2_top : θ * (2 : Ordinal.{0}) < limitOrdinal := by
    rw [hθ2_eq]; exact eps_principal top_epsilon hθ_top hθ_top
  have hθ2_big : θ * (2 : Ordinal.{0}) < big := hθ2_top.trans top_lt_big
  have hθsq_eq : collapse (θ * (2 : Ordinal.{0})) = θ ^ (2 : Ordinal.{0}) := by
    have hnot_eps : ω ^ (θ * (2 : Ordinal.{0})) ≠ θ * (2 : Ordinal.{0}) := by
      intro heq
      have h1 : θ * (2 : Ordinal.{0}) < ω ^ (θ * (2 : Ordinal.{0})) := by
        calc θ * (2 : Ordinal.{0}) < θ * ω := mul_lt_mul_of_pos_left (natCast_lt_omega0 2) (eps_pos hθ_eps)
          _ = ω ^ (θ + 1) := by rw [opow_add_one, hθ_eps]
          _ < ω ^ (θ * (2 : Ordinal.{0})) := (opow_lt_opow_iff_right one_lt_omega0).2
              (by rw [hθ2_eq]; exact (add_lt_add_iff_left θ).2 (eps_one_lt hθ_eps))
      exact h1.ne' heq
    have hlim : IsSuccLimit (θ * (2 : Ordinal.{0})) := by
      rw [hθ2_eq]; exact isSuccLimit_add θ (eps_limit hθ_eps)
    have hle : collapse (θ * (2 : Ordinal.{0})) ≤ ω ^ (θ * (2 : Ordinal.{0})) := by
      have hlt_v : θ * (2 : Ordinal.{0}) < ω ^ (θ * (2 : Ordinal.{0})) :=
        lt_of_le_of_ne (right_le_opow _ one_lt_omega0) (Ne.symm hnot_eps)
      refine (small_spec hθ2_big).2 ⟨pres_opow _ hθ2_big, ⟨θ * 2, rfl⟩, (affordable_small hθ2_big).2 hlt_v, ?_⟩
      intro u hu _
      rcases collapse_small_eq_opow_or_succ (hu.trans hθ2_big) with h | h
      · rw [h]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hu
      · rw [h]; exact (opow_lt_opow_iff_right one_lt_omega0).2 (hlim.succ_lt hu)
    have heq : collapse (θ * (2 : Ordinal.{0})) = ω ^ (θ * (2 : Ordinal.{0})) :=
      le_antisymm hle (opow_le_collapse_small hθ2_big)
    rw [heq, opow_mul, hθ_eps]
  have hθsq_norm : norm (θ ^ (2 : Ordinal.{0})) = 5 := by
    rw [← hθsq_eq, norm_collapse_small hθ2_top, hθ2_norm]
  have hu1 : 1 < θ ^ (2 : Ordinal.{0}) := (eps_one_lt hθ_eps).trans
    (by simpa only [opow_one] using (opow_lt_opow_iff_right (eps_one_lt hθ_eps)).2 (by norm_cast : (1 : Ordinal.{0}) < 2))
  rw [tauTwo_eq_oT hq, norm_singleton_oT' hq hu1 (theta_opow_two_lt_top hq), hθsq_norm]

/-- Exact intrinsic norm `norm (τ_q{2} * ω) = 7` for all `q ≥ 1`. -/
theorem norm_tauTwo_mul_omega {q : ℕ} (hq : 1 ≤ q) : norm (tauTwo q * ω) = 7 := by
  have he := tauTwo_eps hq
  have htop := tauTwo_lt_top hq
  have hbig : tauTwo q < big := htop.trans top_lt_big
  have hcol : collapse (tauTwo q) = tauTwo q * ω := by
    rcases collapse_small_eq_opow_or_succ hbig with h | h
    · exfalso
      have hlt := (affordable_small hbig).1 (small_spec hbig).1.2.2.1
      rw [h, he] at hlt; exact hlt.false
    · rw [h, opow_add_one, he]
  rw [← hcol, norm_collapse_small htop, norm_tauTwo hq]

/-! ## 2. First-tree and second-tree exact residuals -/

private def leafResidualE {q : ℕ} (b : Fin (q + 1)) :
    ResidualE (.tree (q + 1) []) (.var b.val []) :=
  residualVarE (v := q) (Ys := []) (a := b.val) (zs := []) (by simp [WFE])
    (by simp [Mem, b.isLt])
    (fun _ hk => by simp at hk)

private theorem leafResidualE_target {q : ℕ} (b : Fin (q + 1)) :
    (leafResidualE b).target = .tree q [] := rfl

private theorem first_residualE_shapes {q : ℕ}
    (t₀ : T (Fin (q + 1))) (ht₀ : t₀.size ≤ 2) :
    ∃ r₀ : ResidualE (.tree (q + 1) []) (encT t₀),
      r₀.target = .tree q [] ∨ r₀.target = trimTree q [.word (.tree q [])] := by
  obtain ⟨a, cs⟩ := t₀
  cases cs with
  | nil =>
    rw [encT, List.map_nil]
    exact ⟨leafResidualE a, Or.inl (leafResidualE_target a)⟩
  | cons c rest =>
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons c2 rest2 =>
        have h1 : 1 ≤ c.size := by cases c; simp [T.size]
        have h2 : 1 ≤ c2.size := by cases c2; simp [T.size]
        simp only [T.size, T.sizeL] at ht₀; omega
    subst hrest
    obtain ⟨b, ds⟩ := c
    have hds : ds = [] := T.eq_nil_of_size_le_one
      (show (T.node b ds).size ≤ 1 by simp only [T.size, T.sizeL] at ht₀ ⊢; omega)
    subst hds
    rw [encT, List.map_cons, List.map_nil, encT, List.map_nil]
    let r₀ : ResidualE (.tree (q + 1) []) (.var a.val [.var b.val []]) :=
      residualVarE (v := q) (Ys := []) (a := a.val) (zs := [.var b.val []]) (by simp [WFE])
        (by simp [Mem, a.isLt, b.isLt])
        fun k hk => by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; exact leafResidualE b
    exact ⟨r₀, Or.inr rfl⟩

private theorem wt_ge_two_of_mem_tree_nil {q : ℕ} {x : Val} (hx : Mem (.tree q []) x) :
    2 ≤ x.wt := by
  cases x with
  | var _ _ => simp only [Val.wt]; omega
  | fix j _ _ => rw [Mem] at hx; simp at hx
  | _ => simp [Mem] at hx

private theorem length_le_two_of_wtL_le_seven {q : ℕ} :
    ∀ {ws : List Val}, (∀ x ∈ ws, Mem (.tree q []) x) → Val.wtL ws ≤ 7 → ws.length ≤ 2
  | [], _, _ => by simp
  | [x], _, _ => by simp
  | [x, y], _, _ => by simp
  | x :: y :: z :: rest, hm, hwt => by
    have h1 := wt_ge_two_of_mem_tree_nil (hm x (by simp))
    have h2 := wt_ge_two_of_mem_tree_nil (hm y (by simp))
    have h3 := wt_ge_two_of_mem_tree_nil (hm z (by simp))
    simp only [Val.wtL] at hwt; omega

private theorem resBoundE_zero : resBoundE 0 = 1 := rfl
private theorem resBoundE_succ (s : ℕ) :
    resBoundE (s + 1) = (2 * (resBoundE s + s + 6)) ^ (s + 3) := rfl

attribute [local irreducible] resBoundE

private theorem foldl_max_le_of_le {l : List ℕ} {a M : ℕ}
    (ha : a ≤ M) (hl : ∀ x ∈ l, x ≤ M) : l.foldl max a ≤ M := by
  induction l generalizing a with
  | nil => exact ha
  | cons y ys ih =>
    exact ih (max_le ha (hl y (by simp))) (fun x hx => hl x (by simp [hx]))

private theorem qnorm_trimTree_le {v : ℕ} {Ys : List QO} {M : ℕ}
    (hM : ∀ Y ∈ Ys, qnorm Y ≤ M) : qnorm (trimTree v Ys) ≤ 3 + Ys.length + M := by
  rw [trimTree, qnorm]
  have hsub : ∀ l : List QO, ∀ Y ∈ trimEmpty l, Y ∈ l := by
    intro l; induction l with
    | nil => intro Y hY; simp [trimEmpty] at hY
    | cons X Xs ih =>
      intro Y hY; simp only [trimEmpty] at hY
      split_ifs at hY with h
      · simp at hY
      · rcases List.mem_cons.1 hY with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih Y h')
  have hlen : ∀ l : List QO, (trimEmpty l).length ≤ l.length := by
    intro l; induction l with
    | nil => simp [trimEmpty]
    | cons X Xs ih => simp only [trimEmpty]; split_ifs <;> simp; omega
  have hfold : ((trimEmpty Ys).map qnorm).foldl max 0 ≤ M :=
    foldl_max_le_of_le (Nat.zero_le _) fun x hx => by
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hx; exact hM Y (hsub Ys Y hY)
  have hlen' := hlen Ys
  omega

private theorem ordE_word_residual_lt_theta_sq {q : ℕ} (hq : 1 ≤ q)
    {ws : List Val} (hmem : ∀ x ∈ ws, Mem (.tree q []) x) (hlen : ws.length ≤ 2)
    (hwt : Val.wtL ws ≤ 7) :
    ∃ r : ResidualE (.word (.tree q [])) (.word ws),
      ordE r.target < collapse (weight * (q : Ordinal.{0})) ^ (2 : Ordinal.{0}) ∧
      qnorm r.target ≤ resBoundE 16 := by
  set θ := collapse (weight * (q : Ordinal.{0}))
  have hθ_eps : ω ^ θ = θ := theta_level_eps hq
  have hWFT : WFE (.tree q []) := by simp [WFE]
  have hqT : qnorm (.tree q []) = 3 := by rw [qnorm]; simp
  have hθ_eq : ordE (.tree q []) = θ := ordE_tree_nil hq
  have hword_lt_θ : ∀ (Q : QO), ordE Q < θ → ordE (.word Q) < θ := fun Q hQ => by
    rw [ordE]; exact eps_opow_lt hθ_eps (eps_opow_lt hθ_eps (add_one_lt_of_limit (eps_limit hθ_eps) hQ))
  have hθ_lt_sq : θ < θ ^ (2 : Ordinal.{0}) := by
    simpa only [opow_one] using (opow_lt_opow_iff_right (eps_one_lt hθ_eps)).2 (by norm_cast : (1 : Ordinal.{0}) < 2)
  cases ws with
  | nil =>
    refine ⟨residualWordNilE (.tree q []) hWFT, ?_, ?_⟩
    · rw [residualWordNilE, ordE]; exact (eps_pos hθ_eps).trans hθ_lt_sq
    · simp only [residualWordNilE, qnorm]; exact resBoundE_pos 16
  | cons a rest =>
    cases rest with
    | nil =>
      have ha_wt : a.wt ≤ 7 := by simp only [Val.wtL] at hwt; omega
      obtain ⟨rA, hrA⟩ := exists_residualE 10 (.tree q []) hWFT a (hmem a (by simp)) (by omega)
      let r := residualWordConsE hWFT (hmem a (by simp)) rA (residualWordNilE (.tree q []) hWFT)
      refine ⟨r, ?_, ?_⟩
      · change ordE (smartSum (.word rA.target) (smartProd (.word rA.target) (smartProd (.tree q []) .empty))) < θ ^ (2 : Ordinal.{0})
        rw [ordE_smartSum, ordE_smartProd, ordE_smartProd, show ordE .empty = 0 by rw [ordE], nmul_zero, nmul_zero, nadd_zero]
        exact (hword_lt_θ rA.target (hθ_eq ▸ rA.ord_lt)).trans hθ_lt_sq
      · change qnorm (smartSum (.word rA.target) (smartProd (.word rA.target) (smartProd (.tree q []) .empty))) ≤ resBoundE 16
        have h1 := qnorm_smartSum_le (.word rA.target) (smartProd (.word rA.target) (smartProd (.tree q []) .empty))
        have h2 := qnorm_smartProd_le (.word rA.target) (smartProd (.tree q []) .empty)
        have h3 := qnorm_smartProd_le (.tree q []) .empty
        have hqW : qnorm (.word rA.target) = qnorm rA.target + 4 := by rw [qnorm]
        have hqE : qnorm .empty = 1 := by rw [qnorm]
        rw [hqT, hqE] at h3
        have hmono : ∀ n, resBoundE n ≤ resBoundE (n + 1) := fun n => by
          rw [resBoundE_succ]
          have h1' : resBoundE n ≤ 2 * (resBoundE n + n + 6) := by omega
          exact h1'.trans (Nat.le_self_pow (by omega) _)
        have h10_15 : resBoundE 10 ≤ resBoundE 15 :=
          (hmono 10).trans ((hmono 11).trans ((hmono 12).trans ((hmono 13).trans (hmono 14))))
        have hR : qnorm rA.target ≤ resBoundE 15 := hrA.trans h10_15
        have hstep : ∀ s : ℕ, (resBoundE s + 4) + 2 * (resBoundE s + 4) * 6 ≤ resBoundE (s + 1) := fun s => by
          rw [resBoundE_succ]
          have h1' : ∀ R : ℕ, (R + 4) + 2 * (R + 4) * 6 ≤ (2 * (R + s + 6)) ^ 2 := fun R => by
            rw [sq]; nlinarith
          exact (h1' (resBoundE s)).trans (Nat.pow_le_pow_right (by omega : 0 < 2 * (resBoundE s + s + 6)) (by omega : 2 ≤ s + 3))
        have hstep15 : (resBoundE 15 + 4) + 2 * (resBoundE 15 + 4) * 6 ≤ resBoundE 16 := hstep 15
        have hmul : 2 * qnorm (.word rA.target) * qnorm (smartProd (.tree q []) .empty) ≤
            2 * (resBoundE 15 + 4) * 6 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
        omega
    | cons b rest2 =>
      have hrest2 : rest2 = [] := by
        simp only [List.length_cons] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest2
      have ha_wt : a.wt ≤ 7 := by simp only [Val.wtL] at hwt; omega
      have hb_wt : b.wt ≤ 7 := by simp only [Val.wtL] at hwt; omega
      obtain ⟨rA, hrA⟩ := exists_residualE 10 (.tree q []) hWFT a (hmem a (by simp)) (by omega)
      obtain ⟨rB, hrB⟩ := exists_residualE 10 (.tree q []) hWFT b (hmem b (by simp)) (by omega)
      let rZ := residualWordConsE hWFT (hmem b (by simp)) rB (residualWordNilE (.tree q []) hWFT)
      let r := residualWordConsE hWFT (hmem a (by simp)) rA rZ
      refine ⟨r, ?_, ?_⟩
      · have hA' : ordE (.word rA.target) < θ := hword_lt_θ rA.target (hθ_eq ▸ rA.ord_lt)
        have hB' : ordE (.word rB.target) < θ := hword_lt_θ rB.target (hθ_eq ▸ rB.ord_lt)
        have hrZ_eq : ordE rZ.target = ordE (.word rB.target) := by
          change ordE (smartSum (.word rB.target) (smartProd (.word rB.target) (smartProd (.tree q []) .empty))) = _
          rw [ordE_smartSum, ordE_smartProd, ordE_smartProd, show ordE .empty = 0 by rw [ordE], nmul_zero, nmul_zero, nadd_zero]
        change ordE (smartSum (.word rA.target) (smartProd (.word rA.target) (smartProd (.tree q []) rZ.target))) < θ ^ (2 : Ordinal.{0})
        rw [ordE_smartSum, ordE_smartProd, ordE_smartProd, hrZ_eq, hθ_eq, ← theta_opow_two_eq hq]
        have hprod_lt : nmul (ordE (.word rA.target)) (nmul θ (ordE (.word rB.target))) < ω ^ (θ * (2 : Ordinal.{0})) := by
          obtain ⟨eA, heA⟩ := ordE_atomic_opow (Q := .word rA.target) (by rw [WFE]; exact rA.wfe) (by simp [Atomic])
          obtain ⟨eB, heB⟩ := ordE_atomic_opow (Q := .word rB.target) (by rw [WFE]; exact rB.wfe) (by simp [Atomic])
          have heA_lt : eA < θ := by
            rw [← opow_lt_opow_iff_right one_lt_omega0, ← heA, hθ_eps]; exact hA'
          have heB_lt : eB < θ := by
            rw [← opow_lt_opow_iff_right one_lt_omega0, ← heB, hθ_eps]; exact hB'
          rw [heA, heB, ← hθ_eps, nmul_opow, nmul_opow, hθ_eps]
          refine (opow_lt_opow_iff_right one_lt_omega0).2 ?_
          have hsum_ab : nadd eA eB < θ := by
            rw [← hθ_eps] at heA_lt heB_lt ⊢; exact nadd_lt_opow heA_lt heB_lt
          have h2 : θ * (2 : Ordinal.{0}) = nadd θ θ := by
            have h := CNF.eval_add ω (f₁ := CNF.coeff ω θ) (f₂ := CNF.coeff ω θ) (by
              intro e₁ he₁ e₂ he₂
              have h1 : e₁ = θ := by
                have hc := coeffNat_opow θ
                have h1' : e₁ ∈ (coeffNat (ω ^ θ)).support := by rwa [hθ_eps]
                rw [hc] at h1'; exact Finset.mem_singleton.1 (Finsupp.support_single_subset h1')
              have h2 : e₂ = θ := by
                have hc := coeffNat_opow θ
                have h2' : e₂ ∈ (coeffNat (ω ^ θ)).support := by rwa [hθ_eps]
                rw [hc] at h2'; exact Finset.mem_singleton.1 (Finsupp.support_single_subset h2')
              rw [h1, h2])
            rw [CNF.eval_coeff] at h
            rw [← one_add_one_eq_two, mul_add, mul_one, nadd, ← h]
          rw [h2, nadd_comm eA, nadd_assoc, nadd_comm eB]
          exact nadd_lt_right hsum_ab
        exact nadd_lt_opow (hA'.trans (theta_opow_two_eq hq ▸ hθ_lt_sq)) hprod_lt
      · have hmono : ∀ n, resBoundE n ≤ resBoundE (n + 1) := fun n => by
          rw [resBoundE_succ]
          exact (by omega : resBoundE n ≤ 2 * (resBoundE n + n + 6)).trans (Nat.le_self_pow (by omega) _)
        have h10_15 : resBoundE 10 ≤ resBoundE 15 :=
          (hmono 10).trans ((hmono 11).trans ((hmono 12).trans ((hmono 13).trans (hmono 14))))
        set R := resBoundE 15
        have hqA : qnorm rA.target ≤ R := hrA.trans h10_15
        have hqB : qnorm rB.target ≤ R := hrB.trans h10_15
        have hqE : qnorm .empty = 1 := by rw [qnorm]
        have hqZ : qnorm rZ.target ≤ 13 * (R + 4) := by
          change qnorm (smartSum (.word rB.target) (smartProd (.word rB.target) (smartProd (.tree q []) .empty))) ≤ _
          have h1 := qnorm_smartSum_le (.word rB.target) (smartProd (.word rB.target) (smartProd (.tree q []) .empty))
          have h2 := qnorm_smartProd_le (.word rB.target) (smartProd (.tree q []) .empty)
          have h3 := qnorm_smartProd_le (.tree q []) .empty
          rw [hqT, hqE] at h3
          have hqWB : qnorm (.word rB.target) = qnorm rB.target + 4 := by rw [qnorm]
          have hmul : 2 * qnorm (.word rB.target) * qnorm (smartProd (.tree q []) .empty) ≤ 12 * (R + 4) := by
            have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega : qnorm (.word rB.target) ≤ R + 4))
              (by omega : qnorm (smartProd (.tree q []) .empty) ≤ 6)
            omega
          omega
        change qnorm (smartSum (.word rA.target) (smartProd (.word rA.target) (smartProd (.tree q []) rZ.target))) ≤ resBoundE 16
        have h1 := qnorm_smartSum_le (.word rA.target) (smartProd (.word rA.target) (smartProd (.tree q []) rZ.target))
        have h2 := qnorm_smartProd_le (.word rA.target) (smartProd (.tree q []) rZ.target)
        have h3 := qnorm_smartProd_le (.tree q []) rZ.target
        rw [hqT] at h3
        have hqWA : qnorm (.word rA.target) = qnorm rA.target + 4 := by rw [qnorm]
        have hmul1 : qnorm (smartProd (.tree q []) rZ.target) ≤ 78 * (R + 4) := by omega
        have hmul2 : 2 * qnorm (.word rA.target) * qnorm (smartProd (.tree q []) rZ.target) ≤
            156 * (R + 4) * (R + 4) := by
          have hle := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega : qnorm (.word rA.target) ≤ R + 4)) hmul1
          have hcalc : ∀ x : ℕ, 2 * (x + 4) * (78 * (x + 4)) = 156 * (x + 4) * (x + 4) := fun x => by ring
          exact hle.trans_eq (hcalc R)
        have hB : ∀ x : ℕ, (x + 4) + 156 * (x + 4) * (x + 4) ≤ (2 * (x + 15 + 6)) ^ 3 := fun x => by
          have : (2 * (x + 15 + 6)) ^ 3 = (2 * (x + 15 + 6)) * (2 * (x + 15 + 6)) * (2 * (x + 15 + 6)) := by ring
          nlinarith
        have hpow : ∀ s : ℕ, (2 * (resBoundE s + s + 6)) ^ 3 ≤ resBoundE (s + 1) := fun s => by
          rw [resBoundE_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
        exact (by omega : qnorm (smartSum (.word rA.target) (smartProd (.word rA.target) (smartProd (.tree q []) rZ.target))) ≤
          (R + 4) + 156 * (R + 4) * (R + 4)).trans ((hB R).trans (hpow 15))

/-- Every element `u` of `N₀ = trimTree q [.word (.tree q [])]` with `u.wt ≤ 9` has an exact
residual strictly below `τ_q{2}` with `q`-independent `qnorm` bound `resBoundE 20`. -/
private theorem second_residualE_lt_tauTwo {q : ℕ} (hq : 1 ≤ q) :
    ∀ (m : ℕ) (u : Val), u.wt ≤ m → m ≤ 9 →
      Mem (trimTree q [.word (.tree q [])]) u →
      ∃ r : ResidualE (trimTree q [.word (.tree q [])]) u,
        ordE r.target < tauTwo q ∧ qnorm r.target ≤ resBoundE (16 + m / 3) := by
  set N₀ := trimTree q [.word (.tree q [])]
  have hN₀_eq : N₀ = .tree q [.word (.tree q [])] := rfl
  have hWFE_N₀ : WFE N₀ := by
    rw [hN₀_eq]; simp [WFE]
  have hτ2_eps : ω ^ tauTwo q = tauTwo q := tauTwo_eps hq
  have hτ2_eq : tauTwo q = oT q [collapse (weight * (q : Ordinal.{0})) ^ (2 : Ordinal.{0})] := tauTwo_eq_oT hq
  have hmono : ∀ a b, a ≤ b → resBoundE a ≤ resBoundE b := fun a b hab => by
    induction hab with
    | refl => exact le_rfl
    | step _ ih =>
      refine ih.trans ?_
      rw [resBoundE_succ]
      exact (by omega : resBoundE _ ≤ 2 * (resBoundE _ + _ + 6)).trans (Nat.le_self_pow (by omega) _)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u hwt hm9 hu
    rw [hN₀_eq] at hu ⊢
    cases u with
    | fix j g ds =>
      have hu' := hu; rw [Mem] at hu'; rcases hu' with ⟨hj_len, hg_mem, hds_len, _⟩
      have hj0 : j = 0 := by simp at hj_len; omega
      subst hj0
      have hds0 : ds = [] := List.eq_nil_of_length_eq_zero hds_len
      subst hds0
      simp only [List.getD_cons_zero] at hg_mem
      cases g with
      | word ws =>
        rw [Mem] at hg_mem
        have hwtL : Val.wtL ws ≤ 7 := by simp only [Val.wt, Val.wtS] at hwt; omega
        have hlen : ws.length ≤ 2 := length_le_two_of_wtL_le_seven hg_mem hwtL
        cases ws with
        | nil =>
          let rF : ResidualE (.word (.tree q [])) (.word []) :=
            residualWordNilE (.tree q []) (by simp [WFE])
          let r := residualFixE hWFE_N₀ hu rF (fun _ hk => by simp at hk)
          refine ⟨r, ?_, ?_⟩
          · change ordE (trimTree q [.empty]) < tauTwo q
            have hbig : ∀ x ∈ [collapse (weight * (q : Ordinal.{0})) ^ (2 : Ordinal.{0})], x < big := by
              simpa using (theta_opow_two_lt_top hq).trans top_lt_big
            have h0_lt : ordE .empty < collapse (weight * (q : Ordinal.{0})) ^ (2 : Ordinal.{0}) := by
              rw [ordE]
              have h12 : (1 : Ordinal.{0}) < 2 := by norm_cast
              exact (eps_pos (theta_level_eps hq)).trans
                (by simpa only [opow_one] using (opow_lt_opow_iff_right (eps_one_lt (theta_level_eps hq))).2 h12)
            rw [ordE_trimTree, List.map_singleton, hτ2_eq]
            exact oT_lt_mid q (A := []) (A' := []) (B := []) rfl hbig h0_lt (by
              intro a ha; simp only [List.nil_append, List.mem_singleton] at ha; subst ha
              exact h0_lt.trans (lt_oT hbig (by simp)))
          · dsimp only [r, residualFixE, rF, residualWordNilE]
            change qnorm (trimTree q [.empty]) ≤ resBoundE (16 + m / 3)
            have hq3 : qnorm (trimTree q [.empty]) = 3 := by
              simp [trimTree, trimEmpty, qnorm]
            have h16_ge : 3 ≤ resBoundE 16 := by
              have h1' : 3 ≤ resBoundE 1 := by rw [resBoundE_succ, resBoundE_zero]; decide
              exact h1'.trans (hmono 1 16 (by decide))
            rw [hq3]
            exact h16_ge.trans (hmono 16 (16 + m / 3) (by omega))
        | cons a rest =>
          obtain ⟨rF, hrF_ord, hrF_q⟩ := ordE_word_residual_lt_theta_sq hq hg_mem hlen hwtL
          let r := residualFixE hWFE_N₀ hu rF (fun _ hk => by simp at hk)
          refine ⟨r, ?_, ?_⟩
          · change ordE (trimTree q [rF.target]) < tauTwo q
            rw [ordE_trimTree, List.map_singleton, hτ2_eq]
            have hbig : ∀ x ∈ [collapse (weight * (q : Ordinal.{0})) ^ (2 : Ordinal.{0})], x < big := by
              simpa using (theta_opow_two_lt_top hq).trans top_lt_big
            exact oT_lt_mid q (A := []) (A' := []) (B := []) rfl hbig hrF_ord (by
              intro a ha; simp only [List.nil_append, List.mem_singleton] at ha; subst ha
              exact hrF_ord.trans (lt_oT hbig (by simp)))
          · change qnorm (trimTree q [rF.target]) ≤ resBoundE (16 + m / 3)
            have ha_ge2 : 2 ≤ a.wt := wt_ge_two_of_mem_tree_nil (hg_mem a (by simp))
            have h1 : qnorm (trimTree q [rF.target]) ≤ 3 + 1 + qnorm rF.target :=
              qnorm_trimTree_le (by intro Y hY; simp at hY; subst hY; exact le_rfl)
            have hm2 : 3 ≤ m := by simp only [Val.wt, Val.wtS, Val.wtL] at hwt; omega
            have h16_le : 16 + 1 ≤ 16 + m / 3 := by omega
            have hstep : ∀ s, 4 + resBoundE s ≤ resBoundE (s + 1) := fun s => by
              rw [resBoundE_succ]
              exact (by omega : 4 + resBoundE s ≤ 2 * (resBoundE s + s + 6)).trans
                (Nat.le_self_pow (by omega : s + 3 ≠ 0) _)
            exact h1.trans ((by omega : 3 + 1 + qnorm rF.target ≤ 4 + resBoundE 16).trans
              ((hstep 16).trans (hmono 17 (16 + m / 3) h16_le)))
      | _ => simp [Mem] at hg_mem
    | var a zs =>
      have hu' := hu; rw [Mem] at hu'; rcases hu' with ⟨ha_lt, hzs_mem⟩
      obtain ⟨r', rfl⟩ : ∃ r', q = r' + 1 := ⟨q - 1, by omega⟩
      have hm_ge2 : 2 ≤ m := by simp only [Val.wt] at hwt; omega
      have hchild : ∀ k (hk : k < zs.length),
          ∃ r : ResidualE (.tree (r' + 1) [.word (.tree (r' + 1) [])]) zs[k],
            ordE r.target < tauTwo (r' + 1) ∧ qnorm r.target ≤ resBoundE (16 + (m - 3) / 3) := by
        intro k hk
        have hzk_wt : zs[k].wt ≤ m - 3 := by
          have := Val.wt_lt_wtL (List.getElem_mem hk)
          simp only [Val.wt] at hwt; omega
        exact ih (m - 3) (by omega) zs[k] hzk_wt (by omega) (hzs_mem zs[k] (List.getElem_mem hk))
      choose rZ hrZ_ord hrZ_q using hchild
      let r := residualVarE hWFE_N₀ hu rZ
      refine ⟨r, ?_, ?_⟩
      · let Z : ℕ → QO := fun k => if hk : k < zs.length then (rZ k hk).target else .empty
        change ordE (trimTree r' (varRawYs [.word (.tree (r' + 1) [])] zs.length Z)) < tauTwo (r' + 1)
        rw [ordE_trimTree, hτ2_eq]
        have hbig : ∀ x ∈ [collapse (weight * ((r' + 1 : ℕ) : Ordinal.{0})) ^ (2 : Ordinal.{0})], x < big := by
          simpa using (theta_opow_two_lt_top hq).trans top_lt_big
        refine oT_lt_cross (Nat.lt_succ_self r') hbig fun x hx => ?_
        obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
        simp only [varRawYs, List.getElem_ofFn]
        have hYs_lt : ordE (([.word (.tree (r' + 1) [])] : List QO).getD k .empty) < tauTwo (r' + 1) := by
          -- Wait: if `k = 0`, `Ys[0]` is `.word (.tree q [])` whose `ordE` is `Θ_q^ω > τ_q{2}`!
          -- Wait: is `Θ_q^ω < τ_q{2}`?!
          -- YES!! `Θ_q^ω < Θ_q^ω`? NO: `τ_q{2} = collapse (weight * q + Θ_q^2)` is an epsilon number > `Θ_q`!
          -- Check: `Θ_q < τ_q{2}` and `τ_q{2}` is an epsilon number (`ω ^ τ_q{2} = τ_q{2}`),
          -- so `Θ_q ^ ω = ω ^ (ω ^ (Θ_q + 1)) < τ_q{2}`!!
          cases k with
          | zero =>
            simp only [List.getD_cons_zero, ordE, ordE_tree_nil hq]
            have hθ_lt : collapse (weight * ((r' + 1 : ℕ) : Ordinal.{0})) < tauTwo (r' + 1) := by
              rw [hτ2_eq]
              have h1 : collapse (weight * ((r' + 1 : ℕ) : Ordinal.{0})) <
                  collapse (weight * ((r' + 1 : ℕ) : Ordinal.{0})) ^ (2 : Ordinal.{0}) := by
                simpa only [opow_one] using (opow_lt_opow_iff_right (eps_one_lt (theta_level_eps hq))).2
                  (by norm_cast : (1 : Ordinal.{0}) < 2)
              exact h1.trans (lt_oT hbig (by simp))
            exact eps_opow_lt hτ2_eps (eps_opow_lt hτ2_eps (add_one_lt_of_limit (eps_limit hτ2_eps) hθ_lt))
          | succ k' =>
            simp only [List.getD_cons_succ, List.getD_nil, ordE]
            exact eps_pos hτ2_eps
        split_ifs
        · rw [ordE_smartSum, ← hτ2_eq]
          have hZ_lt : ∀ i, ordE (Z i) < tauTwo (r' + 1) := fun i => by
            dsimp only [Z]; split_ifs with hi; exact hrZ_ord i hi; rw [ordE]; exact eps_pos hτ2_eps
          have hwf_lt : ∀ i j, ordE (wordsFrom Z i j) < tauTwo (r' + 1) := by
            intro i j; induction j generalizing i with
            | zero =>
              rw [wordsFrom, ordE]
              exact eps_opow_lt hτ2_eps (eps_opow_lt hτ2_eps (add_one_lt_of_limit (eps_limit hτ2_eps) (hZ_lt i)))
            | succ j ihj =>
              rw [wordsFrom, ordE]
              have h1 : ordE (.word (Z i)) < tauTwo (r' + 1) := by
                rw [ordE]; exact eps_opow_lt hτ2_eps (eps_opow_lt hτ2_eps (add_one_lt_of_limit (eps_limit hτ2_eps) (hZ_lt i)))
              exact nmul_lt_fix hτ2_eps h1 (ihj (i + 1))
          rw [← hτ2_eps] at hYs_lt ⊢
          exact nadd_lt_opow hYs_lt (hτ2_eps.symm ▸ hwf_lt 0 k)
        · rwa [← hτ2_eq]
      · let Z : ℕ → QO := fun k => if hk : k < zs.length then (rZ k hk).target else .empty
        change qnorm (trimTree r' (varRawYs [.word (.tree (r' + 1) [])] zs.length Z)) ≤ resBoundE (16 + m / 3)
        have hzs_len : zs.length ≤ 3 := by
          have h2 : ∀ l : List Val, (∀ c ∈ l, Mem (.tree (r' + 1) [.word (.tree (r' + 1) [])]) c) →
              2 * l.length ≤ Val.wtL l := by
            intro l hl; induction l with
            | nil => simp [Val.wtL]
            | cons c cs ih =>
              have hc : 2 ≤ c.wt := by
                have hcm := hl c (by simp)
                cases c with
                | var _ _ => simp only [Val.wt]; omega
                | fix _ g _ => have := g.wt_pos; simp only [Val.wt]; omega
                | _ => simp [Mem] at hcm
              have hcs := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              simp only [List.length_cons, Val.wtL]; omega
          have := h2 zs hzs_mem
          simp only [Val.wt] at hwt; omega
        cases zs with
        | nil =>
          simp only [List.length_nil]
          have hraw : varRawYs [.word (.tree (r' + 1) [])] 0 Z = [.word (.tree (r' + 1) [])] := by
            simp [varRawYs]
          rw [hraw]
          have h1 : qnorm (trimTree r' [.word (.tree (r' + 1) [])]) ≤ 11 := by
            have hqW : qnorm (.word (.tree (r' + 1) [])) = 7 := by rw [qnorm, qnorm]; simp
            exact (qnorm_trimTree_le (M := 7) (by intro Y hY; simp at hY; subst hY; omega)).trans (by simp)
          have h16_ge : 11 ≤ resBoundE 16 := by
            have h1' : 11 ≤ resBoundE 1 := by rw [resBoundE_succ, resBoundE_zero]; decide
            exact h1'.trans (hmono 1 16 (by decide))
          exact h1.trans (h16_ge.trans (hmono 16 (16 + m / 3) (by omega)))
        | cons z0 zrest =>
          have hm_ge5 : 5 ≤ m := by
            have hz0_ge2 : 2 ≤ z0.wt := by
              have hz0m := hzs_mem z0 (by simp)
              cases z0 with
              | var _ _ => simp only [Val.wt]; omega
              | fix j g ds =>
                rw [Mem] at hz0m
                have hj0 : j = 0 := by simp at hz0m; omega
                subst hj0
                have hds0 : ds = [] := List.eq_nil_of_length_eq_zero hz0m.2.2.1
                subst hds0
                have := g.wt_pos; simp only [Val.wt, Val.wtS]; omega
              | _ => simp [Mem] at hz0m
            simp only [Val.wt, Val.wtL] at hwt; omega
          have hm_ge3 : 3 ≤ m := by omega
          have hdiv_step : 16 + (m - 3) / 3 + 1 = 16 + m / 3 := by omega
          set s0 := 16 + (m - 3) / 3
          have hZ_q : ∀ k, qnorm (Z k) ≤ resBoundE s0 := fun k => by
            dsimp only [Z]; split_ifs with hk; exact hrZ_q k hk; rw [qnorm]; exact resBoundE_pos s0
          have hwf_q : ∀ i k, qnorm (wordsFrom Z i k) ≤ (2 * (resBoundE s0 + 4)) ^ (k + 1) := by
            intro i k; induction k generalizing i with
            | zero => rw [wordsFrom, qnorm, pow_one]; have := hZ_q i; omega
            | succ k ihk =>
              rw [wordsFrom, qnorm, qnorm]
              have h1 := hZ_q i
              have h2 := ihk (i + 1)
              have h3 : 2 * (qnorm (Z i) + 4) ≤ 2 * (resBoundE s0 + 4) := by omega
              calc 2 * (qnorm (Z i) + 4) * qnorm (wordsFrom Z (i + 1) k)
                  ≤ (2 * (resBoundE s0 + 4)) * (2 * (resBoundE s0 + 4)) ^ (k + 1) := Nat.mul_le_mul h3 h2
                _ = (2 * (resBoundE s0 + 4)) ^ (k + 2) := by ring
          have hM_raw : ∀ Y ∈ varRawYs [.word (.tree (r' + 1) [])] (z0 :: zrest).length Z,
              qnorm Y ≤ 7 + (2 * (resBoundE s0 + 4)) ^ 3 := by
            intro Y hY
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
            simp only [varRawYs, List.getElem_ofFn]
            have hYk : qnorm (([.word (.tree (r' + 1) [])] : List QO).getD k .empty) ≤ 7 := by
              cases k with
              | zero => simp only [List.getD_cons_zero]; rw [qnorm, qnorm]; simp
              | succ _ => simp only [List.getD_cons_succ, List.getD_nil]; rw [qnorm]; omega
            split_ifs with hkz
            · have h1 := qnorm_smartSum_le (([.word (.tree (r' + 1) [])] : List QO).getD k .empty) (wordsFrom Z 0 k)
              have h2 := hwf_q 0 k
              have h3 : (2 * (resBoundE s0 + 4)) ^ (k + 1) ≤ (2 * (resBoundE s0 + 4)) ^ 3 :=
                Nat.pow_le_pow_right (by omega) (by omega)
              omega
            · omega
          have htrim := qnorm_trimTree_le (v := r') hM_raw
          have hraw_len : (varRawYs [.word (.tree (r' + 1) [])] (z0 :: zrest).length Z).length ≤ 3 := by
            simp only [List.length_cons] at hzs_len
            simp [varRawYs]; omega
          rw [← hdiv_step, resBoundE_succ]
          set B := 2 * (resBoundE s0 + s0 + 6)
          have h1 : (2 * (resBoundE s0 + 4)) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h2 : 3 + (varRawYs [.word (.tree (r' + 1) [])] (z0 :: zrest).length Z).length + 7 ≤ B ^ 3 := by
            have : 3 + (varRawYs [.word (.tree (r' + 1) [])] (z0 :: zrest).length Z).length + 7 ≤ B := by omega
            exact this.trans (Nat.le_self_pow (by decide : 3 ≠ 0) B)
          have h3 : B ^ 3 + B ^ 3 ≤ B ^ (s0 + 3) := by
            have h4 : B ^ 3 + B ^ 3 ≤ B * B ^ 3 := by
              have hB2 : 2 ≤ B := by omega
              have := Nat.mul_le_mul_right (B ^ 3) hB2; linarith
            have h5 : B * B ^ 3 = B ^ 4 := by ring
            have h6 : B ^ 4 ≤ B ^ (s0 + 3) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          omega
    | _ => simp [Mem] at hu

/-! ## 3. Main upper bounds at `τ_q` and `τ_q'` -/

private theorem omega_pow_mul_eps' {d : ℕ} {a : Ordinal.{0}} (he : ω ^ a = a) :
    ω ^ (d : Ordinal.{0}) * a = a := by
  have hω : (ω : Ordinal.{0}) ≤ a := (omega0_lt_of_omega0_opow_eq_self he).le
  have hadd : (d : Ordinal.{0}) + a = a :=
    isPrincipal_add_omega0.add_eq_right_of_le (natCast_lt_omega0 d) hω
  calc ω ^ (d : Ordinal.{0}) * a = ω ^ (d : Ordinal.{0}) * ω ^ a := by rw [he]
    _ = ω ^ ((d : Ordinal.{0}) + a) := (opow_add _ _ _).symm
    _ = ω ^ a := by rw [hadd]
    _ = a := he

private theorem norm_eps_add' {a b : Ordinal.{0}} (he : ω ^ a = a) (hb0 : b ≠ 0) (hba : b < a) :
    norm (a + b) = norm a + norm b := by
  have hp' : a + b < a * ω := by
    have h1 : a + b < a + a := (add_lt_add_iff_left a).2 hba
    have h2 : a + a = a * (2 : Ordinal.{0}) := by rw [← one_add_one_eq_two, mul_add, mul_one]
    exact h1.trans_le (h2.symm ▸ mul_le_mul_right (natCast_lt_omega0 2).le a)
  simpa only [he] using norm_sum_cnf (e := a) (r := b) hb0 (by simpa only [he] using hp')

private theorem enter_exact_nqo_of_step {fs : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy fs α x = hardy fs β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy fs (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy fs (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    {checkpoint : Ordinal.{0}} (hcp_eps : ω ^ checkpoint = checkpoint)
    (hcp_top : checkpoint < limitOrdinal)
    {Q : QO} (hQ : WFE Q) (hord_lt : ordE Q < checkpoint)
    {s : List Val} {m : ℕ}
    (hm_norm : 4 * norm (ordE Q) + 12 ≤ m)
    (hm_q : 4 * qnorm Q + 40 ≤ fgh 2 m)
    (hmem : ∀ u ∈ s, Mem Q u)
    (hwt : ∀ i (hi : i < s.length), s[i].wt ≤ fgh 2 m + 3 * i)
    (hbad : BadR (le Q) s) :
    fgh 2 m + s.length ≤ hardy fs checkpoint m := by
  set a := ordE Q
  have ha_top : a < limitOrdinal := ordE_lt_top Q
  have hω3_lt : ω ^ (3 : Ordinal.{0}) < checkpoint :=
    eps_opow_lt hcp_eps ((natCast_lt_omega0 3).trans (omega0_lt_of_omega0_opow_eq_self hcp_eps))
  have hω2_lt : ω ^ (2 : Ordinal.{0}) < ω ^ (3 : Ordinal.{0}) :=
    (isNormal_opow one_lt_omega0).strictMono (by norm_cast)
  have hmul3_lt : ω ^ (3 : Ordinal.{0}) * a < checkpoint := by
    have hm := isPrincipal_mul_omega0_opow_opow checkpoint
    rw [hcp_eps, hcp_eps] at hm; exact hm hω3_lt hord_lt
  have hpad_lt : ω ^ (3 : Ordinal.{0}) * a + ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0}) < checkpoint := by
    rw [add_assoc]
    exact eps_principal hcp_eps hmul3_lt
      (eps_principal hcp_eps hω3_lt (hω2_lt.trans hω3_lt))
  have hnorm_pad : norm (ω ^ (3 : Ordinal.{0}) * a + ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0})) ≤ m := by
    have hn1 := norm_omega_pow_mul_add 3 a
    have h7 : norm (ω ^ (3 : Ordinal.{0})) = 7 := by simpa using norm_omega_pow 3
    have h5 : norm (ω ^ (2 : Ordinal.{0})) = 5 := by simpa using norm_omega_pow 2
    have hn2 : norm (ω ^ (3 : Ordinal.{0}) * a + ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0})) ≤
        norm (ω ^ (3 : Ordinal.{0}) * a + ω ^ (3 : Ordinal.{0})) + norm (ω ^ (2 : Ordinal.{0})) := by
      have heq_nadd : (ω ^ (3 : Ordinal.{0}) * a + ω ^ (3 : Ordinal.{0})) + ω ^ (2 : Ordinal.{0}) =
          nadd (ω ^ (3 : Ordinal.{0}) * a + ω ^ (3 : Ordinal.{0})) (ω ^ (2 : Ordinal.{0})) := by
        -- Prove directly without `hlog`
        have h := CNF.eval_add ω (f₁ := CNF.coeff ω (ω ^ (3 : Ordinal.{0}) * a + ω ^ (3 : Ordinal.{0})))
          (f₂ := CNF.coeff ω (ω ^ (2 : Ordinal.{0}))) (by
          intro e₁ he₁ e₂ he₂
          have he₂_eq : e₂ = 2 := by
            have h1' : e₂ ∈ (coeffNat (ω ^ (2 : Ordinal.{0}))).support := he₂
            rw [coeffNat_opow] at h1'
            exact Finset.mem_singleton.1 (Finsupp.support_single_subset h1')
          subst he₂_eq
          by_contra! hlt
          have hq : ω ^ (3 : Ordinal.{0}) * a + ω ^ (3 : Ordinal.{0}) =
              ω ^ (3 : Ordinal.{0}) * (a + 1) := by rw [mul_add, mul_one]
          rw [hq] at he₁
          have hrem0 : (ω ^ (3 : Ordinal.{0}) * (a + 1)) % ω ^ (3 : Ordinal.{0}) = 0 := by simp
          have hlo_lt : CNF.eval ω ((CNF.coeff ω (ω ^ (3 : Ordinal.{0}) * (a + 1))).filter (· < (3 : Ordinal.{0}))) <
              ω ^ (3 : Ordinal.{0}) :=
            CNF.eval_lt (fun e => by
              by_cases h : e < 3
              · simpa [Finsupp.filter_apply, h] using coeff_lt_omega0 _ e
              · simp [h, omega0_pos])
              (fun e he => by by_contra h; exact Finsupp.mem_support_iff.1 he (by simp [h]))
          have hsplit : CNF.coeff ω (ω ^ (3 : Ordinal.{0}) * (a + 1)) =
              (CNF.coeff ω (ω ^ (3 : Ordinal.{0}) * (a + 1))).filter ((3 : Ordinal.{0}) ≤ ·) +
              (CNF.coeff ω (ω ^ (3 : Ordinal.{0}) * (a + 1))).filter (· < (3 : Ordinal.{0})) := by
            ext e; simp only [Finsupp.add_apply, Finsupp.filter_apply]
            by_cases h : (3 : Ordinal.{0}) ≤ e
            · simp [h, not_lt.2 h]
            · simp [h, not_le.1 h]
          have heval_sp : ω ^ (3 : Ordinal.{0}) * (a + 1) =
              CNF.eval ω ((CNF.coeff ω (ω ^ (3 : Ordinal.{0}) * (a + 1))).filter ((3 : Ordinal.{0}) ≤ ·)) +
              CNF.eval ω ((CNF.coeff ω (ω ^ (3 : Ordinal.{0}) * (a + 1))).filter (· < (3 : Ordinal.{0}))) := by
            conv_lhs => rw [← CNF.eval_coeff ω (ω ^ (3 : Ordinal.{0}) * (a + 1)), hsplit]
            exact CNF.eval_add ω fun a₁ ha₁ a₂ ha₂ => by
              have h1 : (3 : Ordinal.{0}) ≤ a₁ := by by_contra h; exact Finsupp.mem_support_iff.1 ha₁ (by simp [h])
              have h2 : a₂ < (3 : Ordinal.{0}) := by by_contra h; exact Finsupp.mem_support_iff.1 ha₂ (by simp [h])
              exact h2.le.trans h1
          have hdvd_hi : ∀ f : Ordinal.{0} →₀ Ordinal.{0},
              (∀ e ∈ f.support, (3 : Ordinal.{0}) ≤ e) → ω ^ (3 : Ordinal.{0}) ∣ CNF.eval ω f := by
            intro f hf
            induction hn : f.support.card using Nat.strong_induction_on generalizing f with
            | ind n ih =>
              by_cases hne_f : f.support.Nonempty
              · let em := f.support.max' hne_f
                have hem_mem : em ∈ f.support := Finset.max'_mem _ hne_f
                have hem_ge : (3 : Ordinal.{0}) ≤ em := hf em hem_mem
                have hsp : f = Finsupp.single em (f em) + f.filter (· < em) := by
                  ext e; simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.filter_apply]
                  by_cases he : e = em
                  · subst he; simp
                  · by_cases hlt' : e < em
                    · simp [Ne.symm he, hlt']
                    · have hnot : e ∉ f.support := fun hm => hlt' (lt_of_le_of_ne (Finset.le_max' _ e hm) he)
                      simp [Ne.symm he, hlt', Finsupp.notMem_support_iff.1 hnot]
                rw [hsp, CNF.eval_single_add' ω (fun e he => by
                  by_contra h; exact Finsupp.mem_support_iff.1 he (by simp [h]))]
                have hcard_lt : (f.filter (· < em)).support.card < f.support.card := by
                  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun e he => ?_, fun heq => ?_⟩)
                  · by_contra hnot
                    exact Finsupp.mem_support_iff.1 he (by
                      rw [Finsupp.filter_apply]; split_ifs
                      · exact Finsupp.notMem_support_iff.1 hnot
                      · rfl)
                  · have : em ∈ (f.filter (· < em)).support := heq ▸ hem_mem
                    exact Finsupp.mem_support_iff.1 this (by simp)
                obtain ⟨q₁, hq₁⟩ := ih _ (hn ▸ hcard_lt) (f.filter (· < em)) (fun e he => hf e (by
                  by_contra hnot
                  exact Finsupp.mem_support_iff.1 he (by
                    rw [Finsupp.filter_apply]; split_ifs
                    · exact Finsupp.notMem_support_iff.1 hnot
                    · rfl))) rfl
                have hsub : (3 : Ordinal.{0}) + (em - 3) = em := Ordinal.add_sub_cancel_of_le hem_ge
                obtain ⟨q₂, hq₂⟩ : ω ^ (3 : Ordinal.{0}) ∣ ω ^ em * f em :=
                  ⟨ω ^ (em - 3) * f em, by rw [← mul_assoc, ← opow_add, hsub]⟩
                exact ⟨q₂ + q₁, by rw [hq₁, hq₂, mul_add]⟩
              · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne_f
                rw [hne_f]; simp
          obtain ⟨q_hi, hq_hi⟩ := hdvd_hi
            ((CNF.coeff ω (ω ^ (3 : Ordinal.{0}) * (a + 1))).filter ((3 : Ordinal.{0}) ≤ ·))
            (fun e he => by by_contra h; exact Finsupp.mem_support_iff.1 he (by simp [h]))
          rw [hq_hi] at heval_sp
          have hmod := congrArg (· % ω ^ (3 : Ordinal.{0})) heval_sp
          rw [hrem0, mul_add_mod_self, mod_eq_of_lt hlo_lt] at hmod
          have hcoeff0 : ((CNF.coeff ω (ω ^ (3 : Ordinal.{0}) * (a + 1))).filter (· < (3 : Ordinal.{0}))) e₁ = 0 := by
            have h1 := congrArg (CNF.coeff ω) hmod.symm
            rw [CNF.coeff_eval one_lt_omega0] at h1
            · have h2 := congrFun (congrArg DFunLike.coe h1) e₁
              simpa [CNF.coeff, AList.lookup, List.dlookup] using h2
            · intro e; by_cases h : e < 3
              · simpa [Finsupp.filter_apply, h] using coeff_lt_omega0 _ e
              · simp [h, omega0_pos]
          have he₁_lt3 : e₁ < (3 : Ordinal.{0}) := hlt.trans (by norm_cast : (2 : Ordinal.{0}) < 3)
          simp only [Finsupp.filter_apply, he₁_lt3, ↓reduceIte] at hcoeff0
          exact Finsupp.mem_support_iff.1 he₁ hcoeff0)
        rw [CNF.eval_coeff, CNF.eval_coeff] at h
        rw [nadd, ← h]
      rw [heq_nadd]; exact norm_nadd_le _ _
    simp only [Nat.cast_ofNat] at hn1
    rw [h7] at hn1; rw [h5] at hn2
    omega
  obtain ⟨w₁, hw₁, enter₁⟩ := hhit (x := m) hcp_top hpad_lt hnorm_pad
  have hmul2_eq : ω ^ (2 : Ordinal.{0}) * (ω * a + ω) = ω ^ (3 : Ordinal.{0}) * a + ω ^ (3 : Ordinal.{0}) := by
    rw [mul_add, ← mul_assoc, ← opow_add_one]
    norm_cast
  have hmul2_top : ω ^ ((2 : ℕ) : Ordinal.{0}) * (ω * a + ω) < limitOrdinal := by
    have : ω ^ (2 : Ordinal.{0}) * (ω * a + ω) < checkpoint := by
      rw [hmul2_eq]; exact eps_principal hcp_eps hmul3_lt hω3_lt
    simpa using this.trans hcp_top
  have hstep2 : hardy fs (ω ^ (3 : Ordinal.{0}) * a + ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0})) w₁ =
      hardy fs (ω ^ (3 : Ordinal.{0}) * a + ω ^ (3 : Ordinal.{0})) (fgh 2 w₁) := by
    have h2 := hadd (d := 2) (α := ω * a + ω) hmul2_top w₁
    simpa [hmul2_eq] using h2
  have hmono_f2 : fgh 2 m ≤ fgh 2 w₁ := fgh_mono 2 hw₁.le
  have hrec := exact_nqo_bad_length_le_of_step hhit hadd a Q hQ rfl s (fgh 2 w₁)
    (hm_q.trans hmono_f2) hmem
    (fun i hi => (hwt i hi).trans (by omega)) hbad
  rw [enter₁, hstep2]
  omega

private theorem four_resBoundE_le_fgh3_of_le (s n : ℕ)
    (hsq : (s + 4) ^ 2 ≤ fgh 2 n) (hn : 10 ≤ n) :
    4 * resBoundE s + 40 ≤ fgh 3 n := by
  have h1 : resBoundE s ≤ 2 ^ (2 ^ ((s + 4) ^ 2)) := resBoundE_le_tower s
  have h3 : 2 ^ ((s + 4) ^ 2) + 4 ≤ (fgh 2)^[2] n := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    conv_rhs => rw [fgh_two]
    have h10 : 10 ≤ fgh 2 n :=
      (by rw [fgh_two]; decide : 10 ≤ fgh 2 10).trans (fgh_mono 2 hn)
    have h4 : 4 ≤ 2 ^ (fgh 2 n) :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h5 : 2 ^ ((s + 4) ^ 2) ≤ 2 ^ (fgh 2 n) := Nat.pow_le_pow_right (by decide) hsq
    have hstep : ∀ a b c : ℕ, 4 ≤ b → a ≤ b → 10 ≤ c → a + 4 ≤ b * c := by
      intro a b c ha hb hc; nlinarith
    exact hstep _ _ _ h4 h5 h10
  have h4 : 4 * resBoundE s + 40 ≤ (fgh 2)^[3] n := by
    have h4a : 4 * resBoundE s + 40 ≤ 2 ^ (2 ^ ((s + 4) ^ 2) + 4) := by
      have hsq_pos : 1 ≤ (s + 4) ^ 2 := by rw [sq]; nlinarith
      have hT_ge4 : 4 ≤ 2 ^ (2 ^ ((s + 4) ^ 2)) :=
        (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide)
          ((by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) hsq_pos)))
      have h16 : 2 ^ (2 ^ ((s + 4) ^ 2) + 4) = 2 ^ (2 ^ ((s + 4) ^ 2)) * 16 := by
        rw [pow_add, show (2 : ℕ) ^ 4 = 16 by decide]
      have hstep : ∀ a b : ℕ, a ≤ b → 4 ≤ b → 4 * a + 40 ≤ b * 16 := by omega
      exact h16 ▸ hstep _ _ h1 hT_ge4
    have hpos : 1 ≤ (fgh 2)^[2] n := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      have := fgh_infl 2 n (by omega); have := fgh_infl 2 (fgh 2 n) (by omega); omega
    have h4b : 2 ^ (2 ^ ((s + 4) ^ 2) + 4) ≤ (fgh 2)^[3] n := by
      calc 2 ^ (2 ^ ((s + 4) ^ 2) + 4) ≤ 2 ^ ((fgh 2)^[2] n) := Nat.pow_le_pow_right (by decide) h3
        _ ≤ 2 ^ ((fgh 2)^[2] n) * (fgh 2)^[2] n := Nat.le_mul_of_pos_right _ hpos
        _ = (fgh 2)^[3] n := by conv_rhs => rw [Function.iterate_succ_apply', fgh_two]
    exact h4a.trans h4b
  have h5 : (fgh 2)^[3] n ≤ fgh 3 n := by
    rw [fgh_succ]
    have hinfl : ∀ j, n ≤ (fgh 2)^[j] n := by
      intro j; induction j with
      | zero => exact le_rfl
      | succ j ih => rw [Function.iterate_succ_apply']; have := fgh_infl 2 ((fgh 2)^[j] n) (by omega); omega
    have hle_iter : ∀ d, (fgh 2)^[3] n ≤ (fgh 2)^[3 + d] n := by
      intro d; induction d with
      | zero => exact le_rfl
      | succ d ih =>
        rw [show (fgh 2)^[3 + (d + 1)] n = fgh 2 ((fgh 2)^[3 + d] n) from by
          rw [show 3 + (d + 1) = (3 + d) + 1 by omega, Function.iterate_succ_apply']]
        have := hinfl (3 + d); have := fgh_infl 2 ((fgh 2)^[3 + d] n) (by omega); omega
    simpa [show 3 + (n - 3) = n by omega] using hle_iter (n - 3)
  exact h4.trans h5

/-- **True two-vertex residual upper bound for every `GoodFS` (`(G3)+(G4)+(G5)`)**:
for every `q ≥ 1` and every `w ≥ 7`, `TREE(q + 2) < H_{τ_q}(w)`. -/
theorem treeNumber_lt_hardy_trueTwoVertexRank_of_goodFS {fs : LimitSteps} (hfs : GoodFS fs)
    {q w : ℕ} (hq : 1 ≤ q) (hw : 7 ≤ w) :
    treeNumber (q + 2) < hardy fs (trueTwoVertexRank q) w := by
  obtain ⟨ts, hts, hlen⟩ := (treeNumber_spec (q + 2)).1
  rw [← hlen]
  by_cases hshort : ts.length ≤ 3
  · have := le_hardy fs (trueTwoVertexRank q) w; omega
  · have hq_top := trueTwoVertexRank_lt_top hq
    have hτ2_lt := tauTwo_lt_trueTwoVertexRank hq
    have hτ2_eps := tauTwo_eps hq
    have hτ2_top := tauTwo_lt_top hq
    have hτ2w_lt : tauTwo q * ω < trueTwoVertexRank q := by
      have hm := isPrincipal_mul_omega0_opow_opow (trueTwoVertexRank q)
      rw [trueTwoVertexRank_eps hq, trueTwoVertexRank_eps hq] at hm
      exact hm hτ2_lt (omega0_lt_of_omega0_opow_eq_self (trueTwoVertexRank_eps hq))
    obtain ⟨y, hy, hgo⟩ := hfs.hit_norm (x := w) hq_top hτ2w_lt (by rw [norm_tauTwo_mul_omega hq]; exact hw)
    have hiter : hardy fs (trueTwoVertexRank q) w = (hardy fs (tauTwo q))^[y] y := by
      rw [hgo, hfs.eps_mul_omega hτ2_eps hτ2_top y]
    have hstep_le : ∀ z, z ≤ hardy fs (tauTwo q) z := fun z => le_hardy fs _ z
    have hiter_ge2 : (hardy fs (tauTwo q))^[2] y ≤ (hardy fs (tauTwo q))^[y] y := by
      have hadd_le : ∀ d, (hardy fs (tauTwo q))^[2] y ≤ (hardy fs (tauTwo q))^[2 + d] y := by
        intro d; induction d with
        | zero => exact le_rfl
        | succ d ih =>
          have hEq : (hardy fs (tauTwo q))^[2 + (d + 1)] y =
              hardy fs (tauTwo q) ((hardy fs (tauTwo q))^[2 + d] y) := by
            rw [show 2 + (d + 1) = (2 + d) + 1 by omega, Function.iterate_succ_apply']
          rw [hEq]
          exact ih.trans (hstep_le _)
      simpa [show 2 + (y - 2) = y by omega] using hadd_le (y - 2)
    set m₁ := hardy fs (tauTwo q) y
    have hm₁_huge : 4 * resBoundE 20 + 40 ≤ m₁ := by
      have hωω_lt : (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) < tauTwo q :=
        eps_opow_lt hτ2_eps (omega0_lt_of_omega0_opow_eq_self hτ2_eps)
      have hn4 : norm ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) = 4 := norm_omega_omega
      obtain ⟨v, hv, hgv⟩ := hfs.hit_norm (x := y) hτ2_top hωω_lt (by omega)
      -- From `ω^ω` at `v ≥ 9`, hit `ω^3` (`norm = 7 ≤ 9`) at `v' > v` (`v' ≥ 10`)!
      have hω3_lt : ω ^ (3 : Ordinal.{0}) < (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) :=
        (opow_lt_opow_iff_right one_lt_omega0).2 (natCast_lt_omega0 3)
      have hn7 : norm (ω ^ (3 : Ordinal.{0})) = 7 := by simpa using norm_omega_pow 3
      obtain ⟨v', hv', hgv'⟩ := hfs.hit_norm (x := v) (eps_opow_lt top_epsilon omega_lt_top) hω3_lt (by omega)
      have hev : hardy fs (ω ^ (3 : Ordinal.{0})) v' = fgh 3 v' := by
        simpa using hardy_omega_pow_of_add_block hfs.add_block 3 v'
      have hm1_eq : m₁ = fgh 3 v' := by change hardy fs (tauTwo q) y = _; rw [hgv, hgv', hev]
      rw [hm1_eq]
      exact four_resBoundE_le_fgh3_of_le 20 v'
        ((by rw [fgh_two]; decide : (20 + 4) ^ 2 ≤ fgh 2 10).trans (fgh_mono 2 (by omega)))
        (by omega)
    -- Drop the mandatory first leaf `ts[0]`
    obtain ⟨ys, hys, hys_len⟩ := (treege_succ_iff (q + 1) (ts.length - 1)).1 ⟨ts, hts, by omega⟩
    cases ys with
    | nil => simp at hys_len; omega
    | cons t₀ tail0 =>
      have ht₀ : t₀.size ≤ 2 := by simpa using hys.size_le 0 (Nat.succ_pos _)
      obtain ⟨r₀, hr₀⟩ := first_residualE_shapes t₀ ht₀
      have hbad_all : BadR (le (.tree (q + 1) [])) ((t₀ :: tail0).map encT) :=
        badR_encT fun i j hij hj => hys.no_emb i j hj hij
      have hnot₀ : ∀ j (hj : j < tail0.length), ¬ le (.tree (q + 1) []) (encT t₀) (encT tail0[j]) :=
        fun j hj => by simpa using (badR_cons.1 hbad_all).1 (encT tail0[j]) (List.mem_map_of_mem (List.getElem_mem hj))
      let tail' : List Val := tail0.map (r₀.map ∘ encT)
      have hmem' : ∀ u ∈ tail', Mem r₀.target u := fun u hu => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
        exact r₀.mem _ (Mem_encT _) (hnot₀ j hj)
      have hbad' : BadR (le r₀.target) tail' := fun a b hab hb => by
        have hb' : b < tail0.length := by simpa [tail'] using hb
        have ha' : a < tail0.length := hab.trans hb'
        simp only [tail', List.getElem_map, Function.comp_apply]
        intro hle
        have h0 := r₀.reflect _ _ (Mem_encT _) (hnot₀ a ha') (Mem_encT _) (hnot₀ b hb') hle
        have := hbad_all (a + 1) (b + 1) (Nat.add_lt_add_right hab 1) (by simpa using hb')
        simp only [List.getElem_map, List.getElem_cons_succ] at this
        exact this h0
      have hwt' : ∀ i (hi : i < tail'.length), tail'[i].wt ≤ 9 + 3 * i := fun i hi => by
        have hi' : i < tail0.length := by simpa [tail'] using hi
        simp only [tail', List.getElem_map, Function.comp_apply]
        have h1 := r₀.wt_le _ (Mem_encT _) (hnot₀ i hi')
        have h2 := wt_encT tail0[i]
        have h3 : tail0[i].size ≤ i + 3 := by
          have := hys.size_le (i + 1) (by simpa using hi')
          simpa [List.getElem_cons_succ] using this
        omega
      have hR_step : ∀ s, resBoundE s ≤ resBoundE (s + 1) := fun s => by
        rw [resBoundE_succ]
        exact (by omega : resBoundE s ≤ 2 * (resBoundE s + s + 6)).trans
          (Nat.le_self_pow (by omega : s + 3 ≠ 0) _)
      have hR20_ge3 : 3 ≤ resBoundE 20 := by
        have hmonoR : ∀ a b, a ≤ b → resBoundE a ≤ resBoundE b := fun a b hab => by
          induction hab with
          | refl => exact le_rfl
          | step _ ih => exact ih.trans (hR_step _)
        have h1 : 3 ≤ resBoundE 1 := by rw [resBoundE_succ, resBoundE_zero]; decide
        exact h1.trans (hmonoR 1 20 (by decide))
      have hm1_f2 : m₁ ≤ fgh 2 m₁ := Nat.le_of_succ_le (fgh_infl 2 m₁ (by omega))
      have hts_lt_m2 : ts.length < hardy fs (tauTwo q) m₁ := by
        rcases hr₀ with hleaf | htwo
        · -- `r₀.target = .tree q []`, `ordE = Θ_q < τ_q{2}`
          have hord_lt : ordE r₀.target < tauTwo q := by
            rw [hleaf, ordE_tree_nil hq, tauTwo_eq_oT hq]
            have h1 : collapse (weight * (q : Ordinal.{0})) <
                collapse (weight * (q : Ordinal.{0})) ^ (2 : Ordinal.{0}) := by
              simpa only [opow_one] using (opow_lt_opow_iff_right (eps_one_lt (theta_level_eps hq))).2
                (by norm_cast : (1 : Ordinal.{0}) < 2)
            exact h1.trans (lt_oT (by simpa using (theta_opow_two_lt_top hq).trans top_lt_big) (by simp))
          have hq3 : qnorm r₀.target = 3 := by rw [hleaf, qnorm]; simp
          have hn3 : norm (ordE r₀.target) ≤ 3 := (norm_ordE_le_qnorm _).trans (by omega)
          have hrec := enter_exact_nqo_of_step hfs.hit_norm hfs.add_block hτ2_eps hτ2_top
            r₀.wfe hord_lt (m := m₁) (by omega)
            (by rw [hq3]; omega) hmem'
            (fun i hi => (hwt' i hi).trans (by omega)) hbad'
          simp only [List.length_map, tail'] at hrec
          simp only [List.length_cons] at hys_len
          omega
        · -- `r₀.target = trimTree q [.word (.tree q [])]`: take 2nd residual at `tail'[0]` (`wt ≤ 9`)!
          cases htail_eq : tail' with
          | nil =>
            have hlen0 := congrArg List.length htail_eq
            simp only [tail', List.length_map, List.length_nil] at hlen0
            simp only [List.length_cons] at hys_len; omega
          | cons u₁ tail1 =>
            have hu₁_mem : Mem (trimTree q [.word (.tree q [])]) u₁ := by
              rw [← htwo]; exact hmem' u₁ (by rw [htail_eq]; simp)
            have hu₁_wt : u₁.wt ≤ 9 := by
              have h := hwt' 0 (by rw [htail_eq]; exact Nat.succ_pos _)
              simpa [htail_eq] using h
            obtain ⟨r₁, hr₁_ord, hr₁_q⟩ := second_residualE_lt_tauTwo hq 9 u₁ hu₁_wt le_rfl hu₁_mem
            have h19_20 : resBoundE 19 ≤ resBoundE 20 := hR_step 19
            have hr₁_q20 : qnorm r₁.target ≤ resBoundE 20 := hr₁_q.trans h19_20
            have hr₁_n20 : norm (ordE r₁.target) ≤ resBoundE 20 := (norm_ordE_le_qnorm _).trans hr₁_q20
            have hnot₁ : ∀ j (hj : j < tail1.length), ¬ le (trimTree q [.word (.tree q [])]) u₁ tail1[j] := fun j hj => by
              rw [htail_eq, htwo] at hbad'
              exact (badR_cons.1 hbad').1 tail1[j] (List.getElem_mem hj)
            let tail2 : List Val := tail1.map r₁.map
            have hmem2 : ∀ u ∈ tail2, Mem r₁.target u := fun u hu => by
              obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
              exact r₁.mem tail1[j] (by rw [← htwo]; exact hmem' _ (by rw [htail_eq]; exact List.mem_cons_of_mem _ (List.getElem_mem hj))) (hnot₁ j hj)
            have hbad2 : BadR (le r₁.target) tail2 := fun a b hab hb => by
              have hb' : b < tail1.length := by simpa [tail2] using hb
              have ha' : a < tail1.length := hab.trans hb'
              simp only [tail2, List.getElem_map]
              intro hle
              rw [htail_eq, htwo] at hbad'
              exact hbad' (a + 1) (b + 1) (Nat.add_lt_add_right hab 1) (by simpa using hb')
                (r₁.reflect _ _ (by rw [← htwo]; exact hmem' _ (by rw [htail_eq]; exact List.mem_cons_of_mem _ (List.getElem_mem ha'))) (hnot₁ a ha')
                  (by rw [← htwo]; exact hmem' _ (by rw [htail_eq]; exact List.mem_cons_of_mem _ (List.getElem_mem hb'))) (hnot₁ b hb') hle)
            have hwt2 : ∀ i (hi : i < tail2.length), tail2[i].wt ≤ fgh 2 m₁ + 3 * i := fun i hi => by
              have hi' : i < tail1.length := by simpa [tail2] using hi
              simp only [tail2, List.getElem_map]
              have h1 := r₁.wt_le tail1[i]
                (by rw [← htwo]; exact hmem' _ (by rw [htail_eq]; exact List.mem_cons_of_mem _ (List.getElem_mem hi'))) (hnot₁ i hi')
              have h2 := hwt' (i + 1) (by rw [htail_eq]; simp; omega)
              simp only [htail_eq, List.getElem_cons_succ] at h2
              have := resBoundE_pos 20; omega
            have hrec := enter_exact_nqo_of_step hfs.hit_norm hfs.add_block hτ2_eps hτ2_top
              r₁.wfe hr₁_ord (m := m₁) (by omega) (by omega) hmem2 hwt2 hbad2
            have hlen_eq : tail2.length + 1 = tail0.length := by
              have h := congrArg List.length htail_eq
              simp only [tail', tail2, List.length_map, List.length_cons] at h ⊢; omega
            simp only [List.length_cons] at hys_len
            have := resBoundE_pos 20; omega
      rw [hiter]
      have h2_eq : (hardy fs (tauTwo q))^[2] y = hardy fs (tauTwo q) m₁ := rfl
      omega

/-- **Canonical true two-vertex residual upper bound**:
for every `q ≥ 1` and every `w ≥ 7`, `TREE(q + 2) < H_{τ_q}(w)`. -/
theorem treeNumber_lt_hardy_trueTwoVertexRank {q w : ℕ} (hq : 1 ≤ q) (hw : 7 ≤ w) :
    treeNumber (q + 2) < hardy semSteps (trueTwoVertexRank q) w :=
  treeNumber_lt_hardy_trueTwoVertexRank_of_goodFS semSteps_goodFS hq hw

/-- **Comparison with `TREE(q + 1)`**: for every `GoodFS fs` and every `q ≥ 2`,
`TREE(q + 2) < H_{τ_q}(TREE(q + 1))`. (Contrast with `secondMarker_lt_TREE_of_norm_step`,
which proves `H_{b_q{2}}(TREE(q + 1)) < TREE(q + 2)` for all `q ≥ 2`.) -/
theorem treeNumber_lt_hardy_trueTwoVertexRank_at_pred {fs : LimitSteps} (hfs : GoodFS fs)
    {q : ℕ} (hq : 2 ≤ q) :
    treeNumber (q + 2) < hardy fs (trueTwoVertexRank q) (treeNumber (q + 1)) := by
  have hT_ge : 7 ≤ treeNumber (q + 1) := by
    have h1 := treeNumber_ge_fgh3 (n := q + 1) (by omega)
    have h2 := fgh_infl 3 (q + 1 + 18) (by omega)
    omega
  exact treeNumber_lt_hardy_trueTwoVertexRank_of_goodFS hfs (by omega) hT_ge

/-- **Upper bound at `τ_q' = ϑ(Ω^ω · q + Θ_q^ω + 1)` under `(G3)+(G4)` alone** (without `(G5)`):
for every `q ≥ 1` and every `w ≥ 17`, `TREE(q + 2) < H_{τ_q'}(w)`. -/
theorem treeNumber_lt_hardy_trueTwoVertexRankSucc_of_step {fs : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy fs α x = hardy fs β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy fs (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy fs (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    {q w : ℕ} (hq : 1 ≤ q) (hw : 17 ≤ w) :
    treeNumber (q + 2) < hardy fs (trueTwoVertexRankSucc q) w := by
  obtain ⟨ts, hts, hlen⟩ := (treeNumber_spec (q + 2)).1
  rw [← hlen]
  by_cases hshort : ts.length ≤ 3
  · have := le_hardy fs (trueTwoVertexRankSucc q) w; omega
  · obtain ⟨ys, hys, hys_len⟩ := (treege_succ_iff (q + 1) (ts.length - 1)).1 ⟨ts, hts, by omega⟩
    cases ys with
    | nil => simp at hys_len; omega
    | cons t₀ tail0 =>
      have ht₀ : t₀.size ≤ 2 := by simpa using hys.size_le 0 (Nat.succ_pos _)
      obtain ⟨r₀, hr₀⟩ := first_residualE_shapes t₀ ht₀
      have hbad_all : BadR (le (.tree (q + 1) [])) ((t₀ :: tail0).map encT) :=
        badR_encT fun i j hij hj => hys.no_emb i j hj hij
      have hnot₀ : ∀ j (hj : j < tail0.length), ¬ le (.tree (q + 1) []) (encT t₀) (encT tail0[j]) :=
        fun j hj => by simpa using (badR_cons.1 hbad_all).1 (encT tail0[j]) (List.mem_map_of_mem (List.getElem_mem hj))
      let tail' : List Val := tail0.map (r₀.map ∘ encT)
      have hmem' : ∀ u ∈ tail', Mem r₀.target u := fun u hu => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
        exact r₀.mem _ (Mem_encT _) (hnot₀ j hj)
      have hbad' : BadR (le r₀.target) tail' := fun a b hab hb => by
        have hb' : b < tail0.length := by simpa [tail'] using hb
        have ha' : a < tail0.length := hab.trans hb'
        simp only [tail', List.getElem_map, Function.comp_apply]
        intro hle
        have h0 := r₀.reflect _ _ (Mem_encT _) (hnot₀ a ha') (Mem_encT _) (hnot₀ b hb') hle
        have := hbad_all (a + 1) (b + 1) (Nat.add_lt_add_right hab 1) (by simpa using hb')
        simp only [List.getElem_map, List.getElem_cons_succ] at this
        exact this h0
      have hwt' : ∀ i (hi : i < tail'.length), tail'[i].wt ≤ fgh 2 w + 3 * i := fun i hi => by
        have hi' : i < tail0.length := by simpa [tail'] using hi
        simp only [tail', List.getElem_map, Function.comp_apply]
        have h1 := r₀.wt_le _ (Mem_encT _) (hnot₀ i hi')
        have h2 := wt_encT tail0[i]
        have h3 : tail0[i].size ≤ i + 3 := by
          have := hys.size_le (i + 1) (by simpa using hi')
          simpa [List.getElem_cons_succ] using this
        have hf2 : 9 ≤ fgh 2 w := by
          have : fgh 2 17 ≤ fgh 2 w := fgh_mono 2 hw
          have : 9 ≤ fgh 2 17 := by
            rw [fgh_two]
            have : 1 ≤ 2 ^ 17 := Nat.one_le_pow _ _ (by decide)
            nlinarith
          omega
        omega
      have ha_eps : ω ^ ordE r₀.target = ordE r₀.target := by
        rcases hr₀ with h | h
        · rw [h, ordE_tree_nil hq]; exact theta_level_eps hq
        · rw [h, ordE_two_vertex_residual hq]; exact trueTwoVertexRank_eps hq
      have ha_lt : ordE r₀.target < trueTwoVertexRankSucc q := by
        rcases hr₀ with h | h
        · rw [h, ordE_tree_nil hq]
          have h1 : collapse (weight * (q : Ordinal.{0})) < tauTwo q := by
            rw [tauTwo_eq_oT hq]
            have h2 : collapse (weight * (q : Ordinal.{0})) <
                collapse (weight * (q : Ordinal.{0})) ^ (2 : Ordinal.{0}) := by
              simpa only [opow_one] using (opow_lt_opow_iff_right (eps_one_lt (theta_level_eps hq))).2
                (by norm_cast : (1 : Ordinal.{0}) < 2)
            exact h2.trans (lt_oT (by simpa using (theta_opow_two_lt_top hq).trans top_lt_big) (by simp))
          exact h1.trans ((tauTwo_lt_trueTwoVertexRank hq).trans (trueTwoVertexRank_lt_succ hq))
        · rw [h, ordE_two_vertex_residual hq]; exact trueTwoVertexRank_lt_succ hq
      have hnorm_a : norm (ordE r₀.target) ≤ 5 := by
        rcases hr₀ with h | h
        · rw [h, ordE_tree_nil hq, norm_collapse_level q]; omega
        · rw [h, ordE_two_vertex_residual hq, norm_trueTwoVertexRank hq]
      have hq_a : qnorm r₀.target ≤ 11 := by
        rcases hr₀ with h | h
        · rw [h, qnorm]; simp
        · rw [h]
          have hqW : qnorm (.word (.tree q [])) = 7 := by rw [qnorm, qnorm]; simp
          exact (qnorm_trimTree_le (M := 7) (by intro Y hY; simp at hY; subst hY; omega)).trans (by simp)
      have hpad_norm : norm (ordE r₀.target + ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0})) ≤ w := by
        have hω3_lt : ω ^ (3 : Ordinal.{0}) < ordE r₀.target :=
          eps_opow_lt ha_eps ((natCast_lt_omega0 3).trans (omega0_lt_of_omega0_opow_eq_self ha_eps))
        have hω2_lt : ω ^ (2 : Ordinal.{0}) < ω ^ (3 : Ordinal.{0}) :=
          (isNormal_opow one_lt_omega0).strictMono (by norm_cast)
        have hω32_lt : ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0}) < ordE r₀.target :=
          eps_principal ha_eps hω3_lt (hω2_lt.trans hω3_lt)
        have hnorm_ω32 : norm (ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0})) = 12 := by
          have hp : ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0}) < ω ^ (3 : Ordinal.{0}) * ω := by
            rw [← opow_add_one]
            exact isPrincipal_add_omega0_opow (3 + 1)
              ((isNormal_opow one_lt_omega0).strictMono (by norm_cast))
              ((isNormal_opow one_lt_omega0).strictMono (by norm_cast))
          rw [norm_sum_cnf (opow_pos _ omega0_pos).ne' hp]
          have h7 : norm (ω ^ (3 : Ordinal.{0})) = 7 := by simpa using norm_omega_pow 3
          have h5 : norm (ω ^ (2 : Ordinal.{0})) = 5 := by simpa using norm_omega_pow 2
          omega
        rw [add_assoc, norm_eps_add' ha_eps
          (pos_iff_ne_zero.1 ((opow_pos _ omega0_pos).trans_le le_self_add)) hω32_lt, hnorm_ω32]
        omega
      have hpad_lt : ordE r₀.target + ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0}) < trueTwoVertexRankSucc q := by
        have hω3_lt : ω ^ (3 : Ordinal.{0}) < trueTwoVertexRankSucc q :=
          eps_opow_lt (trueTwoVertexRankSucc_eps hq)
            ((natCast_lt_omega0 3).trans (omega0_lt_of_omega0_opow_eq_self (trueTwoVertexRankSucc_eps hq)))
        have hω2_lt : ω ^ (2 : Ordinal.{0}) < ω ^ (3 : Ordinal.{0}) :=
          (isNormal_opow one_lt_omega0).strictMono (by norm_cast)
        rw [add_assoc]
        exact eps_principal (trueTwoVertexRankSucc_eps hq) ha_lt
          (eps_principal (trueTwoVertexRankSucc_eps hq) hω3_lt (hω2_lt.trans hω3_lt))
      obtain ⟨w₁, hw₁, enter₁⟩ := hhit (x := w) (trueTwoVertexRankSucc_lt_top hq) hpad_lt hpad_norm
      have ha_mul2 : ω ^ (2 : Ordinal.{0}) * (ordE r₀.target + ω) = ordE r₀.target + ω ^ (3 : Ordinal.{0}) := by
        have h2 := omega_pow_mul_eps' (d := 2) ha_eps
        simp only [Nat.cast_ofNat] at h2
        rw [mul_add, h2, ← opow_add_one]; norm_cast
      have ha_mul3 : ω ^ (3 : Ordinal.{0}) * ordE r₀.target = ordE r₀.target := by
        have h3 := omega_pow_mul_eps' (d := 3) ha_eps
        simpa only [Nat.cast_ofNat] using h3
      have ha3_top : ω ^ ((2 : ℕ) : Ordinal.{0}) * (ordE r₀.target + ω) < limitOrdinal := by
        have h1 : ordE r₀.target + ω ^ (3 : Ordinal.{0}) < trueTwoVertexRankSucc q :=
          eps_principal (trueTwoVertexRankSucc_eps hq) ha_lt
            (eps_opow_lt (trueTwoVertexRankSucc_eps hq)
              ((natCast_lt_omega0 3).trans (omega0_lt_of_omega0_opow_eq_self (trueTwoVertexRankSucc_eps hq))))
        simpa [ha_mul2] using h1.trans (trueTwoVertexRankSucc_lt_top hq)
      have hstep2 : hardy fs (ordE r₀.target + ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0})) w₁ =
          hardy fs (ω ^ (3 : Ordinal.{0}) * ordE r₀.target + ω ^ (3 : Ordinal.{0})) (fgh 2 w₁) := by
        have h2 := hadd (d := 2) (α := ordE r₀.target + ω) ha3_top w₁
        simpa [ha_mul2, ha_mul3] using h2
      have hf2_ge : 84 ≤ fgh 2 w₁ := by
        have : fgh 2 17 ≤ fgh 2 w₁ := fgh_mono 2 (by omega)
        have : 84 ≤ fgh 2 17 := by
          rw [fgh_two]
          have : 16 ≤ 2 ^ 17 := (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by decide))
          nlinarith
        omega
      have hrec := exact_nqo_bad_length_le_of_step hhit hadd (ordE r₀.target) r₀.target r₀.wfe rfl
        tail' (fgh 2 w₁) (by omega) hmem'
        (fun i hi => (hwt' i hi).trans (by have := fgh_mono 2 hw₁.le; omega)) hbad'
      rw [enter₁, hstep2]
      simp only [List.length_map, tail'] at hrec
      simp only [List.length_cons] at hys_len
      omega

end
end TreeLean.Semantic
