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

end TreeLean.GapOne
