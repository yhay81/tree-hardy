import TreeLean.C.CanonicalInputShift
import TreeLean.C.OrdinaryAdmissibleSharp

/-! # Six extra units reach the next ordinary TREE value

At shift six the canonical first step is the successor of the first cap. All
possible second trees have arity at most one, and their residuals lie strictly
below that cap. Several of the successor iterations pay the numerical cost of
simulating the residual descent; one further iteration bounds its length.
-/

open Ordinal
namespace TreeLean.GapOne
open OrdinaryDiagonal C C.FiniteLabel

/-- At exactly six extra units the canonical first step reaches the successor
of the first cap. Its norm uses the whole allowance. -/
theorem canonical_first_step_six (K : ℕ) :
    canFS (levelIndex (K+1)) (K+1+6) = (cap K 0).succ := by
  let p := cap K 0
  have hp := cap_nf K 0
  have hnf : NF p.succ := (NF_add_iff ..).2
    ⟨rfl, hp, NF_one1, by simp [VT.one], by
      simpa only [show VT.one.lead = VT.one from rfl, repr_one1] using (one_lt_of_fix (cap_fix K 0)).le⟩
  have hval : p.succ.repr = p.repr+1 := by rw [VT.succ, repr_add, repr_one1]
  have hnorm : ts p.succ = 3*K+11 := by rw [ts_succ_eq, cap_norm]; omega
  have hlt : p.succ.repr < (levelIndex (K+1)).repr := by
    rw [hval, levelIndex_repr]
    exact succ_lt_fix (levelBase_eps K 0) (cap_lt_level K 0)
  let s := canFS (levelIndex (K+1)) (K+1+6)
  have hpos : 0 < (levelIndex (K+1)).repr := by rw [levelIndex_repr]; exact (nf_levelBase _).2
  obtain ⟨hs, hsize, hlevel, hmax⟩ := canFS_spec hpos (K+1+6)
  have hle : p.succ.repr ≤ s.repr := hmax _ hnf (by rw [hnorm, levelIndex_norm]; omega) hlt
  have hsN : ts s ≤ 3*K+11 := by rw [levelIndex_norm] at hsize; dsimp [s]; omega
  rw [levelIndex_repr] at hlevel
  rw [hval] at hle
  obtain ⟨i,r,hr,_,hv,hw⟩ := cap_window K 0 s hs hlevel
    ((le_add_right le_rfl).trans hle) (by omega)
  simp only [Nat.zero_add] at hv hw
  have hi : i = 0 := by
    by_contra! h
    have := Nat.mul_le_mul_left (K+3) (show 4 ≤ i+3 by omega)
    omega
  subst i
  have hr0 : r ≠ VT.zero := by
    intro he
    rw [he, repr_zero, add_zero] at hv
    rw [hv] at hle
    exact (Order.add_one_le_iff.mp hle).false
  have hr1 := OneLabel.one_of_norm_two hr (by have := OneLabel.norm_two hr hr0; omega)
  exact NF_unique hs hnf (by simpa only [hr1, repr_one1, hval, p] using hv)

/-- The singleton and the two chain branches all satisfy this same arity bound. -/
private theorem second_arity_one {L : Type} {z : T L} (hz : z.size ≤ 2) : OneLabel.ArityLE 1 z := by
  have leaf (a : L) : OneLabel.ArityLE 1 (T.leaf a) := .node a [] (by simp) (by simp)
  have chain (a b : L) : OneLabel.ArityLE 1 (T.node a [T.leaf b]) :=
    .node _ _ (by simp) (by simpa using leaf b)
  rcases second_shapes hz with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,b,_,rfl⟩
  · exact leaf a
  · exact chain a a
  · exact chain a b

/-- The second-tree estimate works for any strict upper bound on its residual. -/
theorem weak_length_at_index {K : ℕ} (v : Nm → Ordinal.{0})
    (step : ∀ {s b} (S : ResidualState (@T.Emb (Fin (K+1))) T.size s b) u, Avoids T.Emb s u → ∀ m, u.size ≤ m →
      ∃ S' : ResidualState T.Emb T.size (s ++ [u]) (b.next m), v S'.name < v S.name)
    (form : ∀ b Y, OneLabel.nameSize Y ≤ b → HasForm (v Y) (formBudget b))
    (R : Ordinal.{0})
    (bound : ∀ z : T (Fin (K+1)), z.size ≤ 2 → v (residual z) < R)
    {xs : List (T (Fin (K+1)))} (hb : BadWL 1 xs) :
    xs.length ≤ 1 + Gf (OneLabel.weakControl (clockInput K 1)) 0 R := by
  cases xs with
  | nil => simp
  | cons z ys =>
    let W := clockInput K 1
    have hz : z.size ≤ 2 := hb.size_le 0 (by simp)
    obtain ⟨S, he⟩ := finite_label_initial_state K 1 z hz
    have hc : v S.name < R := he ▸ bound z hz
    have hbad : BadR T.Emb (z :: ys) := fun i j hij hj => hb.no_emb i j hj hij
    obtain ⟨ha, ht⟩ := badR_cons.mp hbad
    obtain ⟨l, hl, hctrl, hlo⟩ := controlled_tail_with v step form (OneLabel.firstBudget (W+1))
      (fun i => W+i+2) ys 0 S ht (fun t h => by simpa [Avoids] using ha t h)
      (fun i hi => by
        have hs := hb.size_le (i+1) (by simp; omega)
        change ys[i].size ≤ i+1+1+1 at hs
        have hW : 1 ≤ W := by dsimp [W, clockInput]; omega
        omega)
    have hu := (Gf_eq_max (OneLabel.weakControl W) 0 R).2 l hctrl
      (fun t h => (hlo t h).trans hc)
    change ys.length + 1 ≤ 1 + Gf (OneLabel.weakControl W) 0 R
    omega

theorem weak_length_at_cap {K : ℕ} (hK : 0 < K) {xs : List (T (Fin (K+1)))}
    (hb : BadWL 1 xs) :
    xs.length ≤ 1 + Gf (OneLabel.weakControl (clockInput K 1)) 0 (cap K 0).repr :=
  weak_length_at_index o (fun S u hu m hm => S.advance u hu m hm) name_hasForm _ (fun _ hz => residual_lt_cap (second_arity_one hz) (by decide) (.inr hK)) hb

/-- The simulation stays below any positive index fixed by Mt. -/
theorem residual_length_at_fixed (p : VT) (hp : 0 < p.repr) (fixed : (Mt p).repr = p.repr) (W : ℕ) :
    Gf (OneLabel.weakControl W) 0 p.repr ≤
      1 + Gc 7 (OneLabel.reserve (OneLabel.clock W 1)) 0 p.repr := by
  let u := predTm (OneLabel.weakControl W 0) p.repr
  obtain ⟨hu, hs, hlt, _⟩ := predTm_spec hp (OneLabel.weakControl W 0)
  have h := OneLabel.simulate_control _ (OneLabel.clock W) (OneLabel.weakControl_le_clock W)
    (fun _ => le_rfl) 1 u hu (hs.trans (OneLabel.weakControl_le_clock W 0))
  have hβ := TreeLean.Mt_two_le hlt
  rw [fixed] at hβ
  rw [Gf_pos hp.ne']
  exact Nat.add_le_add_left (h.trans (Gc_mono_right 7 _ 0 hβ)) 1

theorem residual_length_at_cap (K W : ℕ) :
    Gf (OneLabel.weakControl W) 0 (cap K 0).repr ≤
      1 + Gc 7 (OneLabel.reserve (OneLabel.clock W 1)) 0 (cap K 0).repr :=
  residual_length_at_fixed _ (cap_pos K 0) (congrArg VT.repr (Mt_cap K 0)) W

/-- At this successor the canonical recursion is exactly iteration at the cap. -/
theorem canonical_shift_six_iterate (K : ℕ) :
    fghS canFS (levelIndex (K+1)) (K+1+6) =
      (fghS canFS (cap K 0))^[K+1+6] (K+1+6) := by
  let x := K+1+6
  have hp : 0 < (levelIndex (K+1)).repr := by rw [levelIndex_repr]; exact (nf_levelBase _).2
  have hlt := (canFS_spec hp x).2.2.1
  rw [fghS_lim canFS (by rfl : (levelIndex (K+1)).isZ = false)
    (by rfl : (levelIndex (K+1)).lastS.isOne = false) _ hlt, canonical_first_step_six]
  rw [fghS_succ canFS (by rfl : (cap K 0).succ.isZ = false)
    (by rfl : (cap K 0).succ.lastS.isOne = true)]
  change (fghS canFS ((VT.add (cap K 0) VT.one).predT))^[x] x = _
  rw [predT_add]
  rfl

theorem reserve_le_exp {z : ℕ} (hz : 128 ≤ z) : OneLabel.reserve z ≤ 2^z := by
  have hs := Nat.pow_le_pow_left (show z+16 ≤ 3*(z/2) by omega) 2
  calc
    OneLabel.reserve z = 2^30*(z+16)^2 := rfl
    _ ≤ 2^34*(z/2)^2 := by nlinarith only [hs, Nat.zero_le ((z/2)^2)]
    _ ≤ 2^34*2^(z/2) := Nat.mul_le_mul_left _ (sq_le_two_pow _ (by omega))
    _ = 2^(34+z/2) := (pow_add ..).symm
    _ ≤ 2^z := Nat.pow_le_pow_right (by decide) (by omega)

/-- Six applications of any function growing at least as fast as level two
cover the first residual update, starting from `K+7` or larger. -/
theorem reserve_le_six_iterates {K x : ℕ} (hx : 8 ≤ x) (hKx : K+7 ≤ x)
    (f : ℕ → ℕ) (hinfl : ∀ z, 2 ≤ z → z+1 ≤ f z)
    (hgrow : ∀ z, 8 ≤ z → 2^z*z ≤ f z) :
    OneLabel.reserve (OneLabel.clock (clockInput K 1) 1) ≤ f^[6] x := by
  let W := clockInput K 1
  let B := OneLabel.clock W 0
  let u := fun i : ℕ => f^[i] x
  have inc : Monotone u := canonical_iter_mono hinfl (by omega : 2 ≤ x)
  have base (i : ℕ) : 8 ≤ u i := hx.trans (inc (Nat.zero_le i))
  have grow (i : ℕ) : 2^(u i) * u i ≤ u (i+1) := by
    rw [show u (i+1) = f (u i) from Function.iterate_succ_apply' f i x]
    exact hgrow _ (base i)
  have step (i : ℕ) : 2^(u i) ≤ u (i+1) :=
    (Nat.le_mul_of_pos_right _ (by have := base i; omega)).trans (grow i)
  have hpow : 2^8 ≤ 2^x := Nat.pow_le_pow_right (by decide) hx
  have large (i : ℕ) (hi : 1 ≤ i) : 128 ≤ u i :=
    (by decide : 128 ≤ 2^8).trans ((hpow.trans (step 0)).trans (inc hi))
  have hscale : 32*(W+2) ≤ u 1 := calc
    _ ≤ 160*x := by dsimp [W,clockInput]; omega
    _ ≤ 2^x*x := Nat.mul_le_mul_right x ((by decide : 160 ≤ 2^8).trans hpow)
    _ ≤ u 1 := grow 0
  have hseed : B ≤ u 2 := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hscale).trans (step 1)
  have hcost : OneLabel.growthExponent B ≤ OneLabel.reserve (u 2) :=
    Nat.mul_le_mul (by decide : 16 ≤ 2^30) (Nat.pow_le_pow_left (Nat.add_le_add_right hseed 16) 2)
  have h3 := hcost.trans ((reserve_le_exp (large 2 (by decide))).trans (step 2))
  have h4 := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h3).trans (step 3)
  have h5 : OneLabel.clock W 1 ≤ u 5 :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h4).trans (step 4)
  have hres : OneLabel.reserve (OneLabel.clock W 1) ≤ OneLabel.reserve (u 5) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h5 16) 2)
  exact hres.trans ((reserve_le_exp (large 5 (by decide))).trans (step 5))

/-- Passing from the residual descent to TREE costs at most three units.
The canonical bound includes its entire numerical input as an additive term. -/
theorem treeNumber_add_le_fixed_of_seed {K x y : ℕ} (hx : 8 ≤ x) (hKx : K+7 ≤ x)
    (p : VT) (np : NF p) (hp : 0 < p.repr) (fixed : (Mt p).repr = p.repr)
    (seed : (fghS canFS (cpy VT.one 2))^[6] x ≤ y)
    (bound : ∀ {xs : List (T (Fin (K+1)))}, BadWL 1 xs → xs.length ≤ 1 + Gf (OneLabel.weakControl (clockInput K 1)) 0 p.repr) :
    treeNumber (K+1+1) + (y-3) ≤ fghS canFS p y := by
  let g := fghS canFS (cpy VT.one 2)
  let W := clockInput K 1
  have nf2 := NF_cpy NF_one1 rfl 2
  have hxy : x ≤ y := (canonical_iter_mono (canonical_infl _ nf2) (by omega : 2 ≤ x) (by decide : 0 ≤ 6)).trans seed
  have hres := reserve_le_six_iterates (K := K) hx hKx g (canonical_infl _ nf2)
    (fun z hz => canonical_ge_two_of _ nf2 (by rw [repr_cpy,repr_one1,one_mul]; rfl) z (by omega))
  obtain ⟨m, hm, _, _⟩ := C.FiniteLabel.weak_tree_sandwich K 1
  have hmax : maxLength (K+1) 1 = m := hm.csSup_eq
  obtain ⟨xs, hxs, hlen⟩ := hm.1
  have hmle := bound hxs
  rw [hlen] at hmle
  have hsim := residual_length_at_fixed p hp fixed W
  have hgc := Gc_mono_x 7 0 (hres.trans seed) p.repr
  have hl : (1+m) + (y-3) ≤ y + Gc 7 y 0 p.repr := by
    change Gc 7 (OneLabel.reserve (OneLabel.clock W 1)) 0 _ ≤ Gc 7 y 0 _ at hgc
    change m ≤ 1 + Gf (OneLabel.weakControl W) 0 _ at hmle
    omega
  rw [treeNumber_succ, hmax]
  exact hl.trans (canonical_Gc_le _ np y (by omega))

theorem treeNumber_add_le_fixed_after_finite {K x : ℕ} (hx : 8 ≤ x) (hKx : K+7 ≤ x)
    (p : VT) (np : NF p) (hp : 0 < p.repr) (fixed : (Mt p).repr = p.repr)
    (bound : ∀ {xs : List (T (Fin (K+1)))}, BadWL 1 xs → xs.length ≤ 1 + Gf (OneLabel.weakControl (clockInput K 1)) 0 p.repr) :
    treeNumber (K+1+1) + (x-3) ≤ fghS canFS p ((fghS canFS (cpy VT.one 2))^[6] x) := by
  have hxy : x ≤ (fghS canFS (cpy VT.one 2))^[6] x :=
    canonical_iter_mono (canonical_infl _ (NF_cpy NF_one1 rfl 2)) (by omega : 2 ≤ x) (by decide : 0 ≤ 6)
  exact (Nat.add_le_add_left (Nat.sub_le_sub_right hxy 3) _).trans
    (treeNumber_add_le_fixed_of_seed hx hKx p np hp fixed le_rfl bound)

theorem treeNumber_le_fixed_after_finite {K x : ℕ} (hx : 8 ≤ x) (hKx : K+7 ≤ x)
    (p : VT) (np : NF p) (hp : 0 < p.repr) (fixed : (Mt p).repr = p.repr)
    (bound : ∀ {xs : List (T (Fin (K+1)))}, BadWL 1 xs → xs.length ≤ 1 + Gf (OneLabel.weakControl (clockInput K 1)) 0 p.repr) :
    treeNumber (K+1+1) ≤ fghS canFS p ((fghS canFS (cpy VT.one 2))^[6] x) :=
  (Nat.le_add_right _ _).trans (treeNumber_add_le_fixed_after_finite hx hKx p np hp fixed bound)

theorem treeNumber_le_cap_after_finite {K : ℕ} (hk : 1 ≤ K) :
    treeNumber (K+1+1) ≤ fghS canFS (cap K 0) ((fghS canFS (cpy VT.one 2))^[6] (K+1+6)) :=
  treeNumber_le_fixed_after_finite (by omega) le_rfl _ (cap_nf K 0) (cap_pos K 0)
    (congrArg VT.repr (Mt_cap K 0)) (weak_length_at_cap hk)

/-- The first cap call covers the entire finite clock, so two cap calls suffice. -/
theorem treeNumber_le_cap_twice {K : ℕ} (hk : 1 ≤ K) :
    treeNumber (K+1+1) ≤ (fghS canFS (cap K 0))^[2] (K+1+6) := by
  let x := K+1+6
  have hx : 8 ≤ x := by dsimp [x]; omega
  have nf2 := NF_cpy NF_one1 rfl 2
  have mono := canonical_iter_mono (canonical_infl _ nf2) (by omega : 2 ≤ x)
  have access := canonical_access _ (NF_cpy NF_one1 rfl 3) x (by omega)
    (fun _ _ _ => by rw [ts_cpy_one]; omega) _ (cap_nf K 0) (by
      rw [repr_cpy,repr_one1,one_mul]; exact (natCast_lt_omega0 3).le.trans (omega_le_of_eps (cap_fix K 0)))
  rw [fghS_succ canFS rfl rfl] at access
  have base : x ≤ (fghS canFS (cpy VT.one 2))^[6] x := mono (by decide : 0 ≤ 6)
  exact (treeNumber_le_cap_after_finite hk).trans
    (canonical_input_mono _ (cap_nf K 0) (by exact (by omega : 2 ≤ x).trans base)
      ((mono (by omega : 6 ≤ x)).trans access))

/-- Six extra units cover TREE with one additional label at every positive label count. -/
theorem treeNumber_le_canonical_shift_six {n : ℕ} (hn : 1 ≤ n) :
    treeNumber (n+1) ≤ fghS canFS (levelIndex n) (n+6) := by
  by_cases h : n = 1
  · subst n
    rw [show 1+1 = 2 by rfl, treeNumber_two]
    exact (by decide : 3 ≤ 7+1).trans (canonical_infl _ (levelIndex_nf 1) 7 (by decide))
  obtain ⟨K, rfl⟩ : ∃ K, n = K+1 := ⟨n-1, by omega⟩
  rw [canonical_shift_six_iterate]
  exact (treeNumber_le_cap_twice (K := K) (by omega)).trans
    (canonical_iter_mono (canonical_infl _ (cap_nf K 0)) (by omega) (by omega))

/-- No positive label count requires a seventh extra input unit. -/
theorem coveringShift_le_six {n : ℕ} (hn : 1 ≤ n) : coveringShift n hn ≤ 6 := by
  classical
  unfold coveringShift
  exact Nat.find_min' _ (treeNumber_le_canonical_shift_six hn)

/-- The exact least canonical input shift for all sufficiently large label counts. -/
theorem coveringShift_eq_six {n : ℕ} (hn : 2201 ≤ n) : coveringShift n (by omega) = 6 :=
  le_antisymm (coveringShift_le_six (by omega)) (six_le_coveringShift hn)

end TreeLean.GapOne
