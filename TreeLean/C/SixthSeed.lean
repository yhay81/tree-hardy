import TreeLean.C.SixthProduct

namespace TreeLean.GapOne.Layers
open C C.OneLabel Ordinal OrdinaryDiagonal

noncomputable abbrev seedInput := fghS canFS (leafIndex 3) 6

theorem seed_room : 1024 + stepBudget 256 64 + formBudget 128 ≤ seedInput := by
  let G := fghS canFS (cpy VT.one 2)
  let y := G 6
  have n2 := NF_cpy NF_one1 rfl 2
  have grow (x) (hx : 3 ≤ x) : 2^x*x ≤ G x :=
    canonical_ge_two_of _ n2 (by rw [repr_cpy,repr_one1,one_mul]; rfl) x hx
  have access := canonical_access _ (NF_cpy NF_one1 rfl 3) 6 (by decide)
    (fun _ _ _ => by rw [ts_cpy_one]; omega) _ (leafIndex_nf 3) (by
      rw [repr_cpy,repr_one1,one_mul,leafIndex_repr]; exact (natCast_lt_omega0 3).le.trans (omega_le_of_eps (levelBase_eps 0 _)))
  rw [fghS_succ canFS rfl rfl] at access
  apply le_trans _ ((canonical_iter_mono (canonical_infl _ n2) (by decide : 2 ≤ 6) (by decide : 3 ≤ 6)).trans access)
  have hy : 384 ≤ y := grow 6 (by decide)
  have fy := grow y (by omega)
  have res := reserve_le_exp (by omega : 128 ≤ y)
  have poly : 4*(y+8)^2 ≤ reserve y := by unfold reserve; nlinarith [Nat.zero_le (y*y)]
  have step := (step_estimate (b := y) (by omega : 256 ≤ y) (by omega : 64 ≤ y)).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (poly.trans res))
  have norm := (form_estimate 128).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega : 128+8 ≤ y+8) 2)).trans (poly.trans res)))
  have exp : 2^y ≤ G y := (Nat.le_mul_of_pos_right _ (by omega : 0 < y)).trans fy
  have hbig : 1024 ≤ 2^(G y) := (by decide : 1024 ≤ 2^10).trans (Nat.pow_le_pow_right (by decide)
    (by have := Nat.lt_two_pow_self (n := y); omega))
  have hb := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) exp
  have three : 3 ≤ G y := by have := Nat.lt_two_pow_self (n := y); omega
  have h := (Nat.mul_le_mul_left (2^(G y)) three).trans (grow _ three)
  change _ ≤ G (G y); omega

theorem product_at_forest {xs : List Tree} {k : ℕ} (hk : k ≤ 12) (hb : BadWL k xs)
    (P : PairCover xs seedInput) (rh : FiniteLeaf.rank P.H ≤ (leafIndex 3).repr)
    (rs : FiniteLeaf.rank P.S < (leafIndex 3).repr) (rl : FiniteLeaf.rank P.L ≤ (leafIndex 0).repr)
    (low : nameSize P.L ≤ 128) : xs.length+k < forestBound := by
  have room := seed_room
  obtain ⟨l,nl,vl,tl⟩ := FiniteLeaf.hasForm _ _ low
  let p := pre (leafIndex 3) l
  have hδ : (leafIndex 1).repr < (leafIndex 3).repr := by rw [leafIndex_repr,leafIndex_repr]; exact lb_lt (by exact_mod_cast (by decide : 1 < 3))
  have rlδ : FiniteLeaf.rank P.L < (leafIndex 1).repr := rl.trans_lt (SumExpansion.leaf_lt (by decide : 0 < 1))
  have np : NF p := NF_pre (leafIndex_nf _) rfl nl ((lead_le _).trans (vl ▸ (rlδ.trans hδ).le))
  obtain ⟨s,ns,vs,ts',zs,ss,ps,_⟩ := nf_succ_exists p np
  have bound := product_length_bounds (by omega) (by omega) hb P rh rs rlδ l nl vl s ns zs ss ps
  have idx : p.repr ≤ forestBase.repr := by
    rw [show p.repr = (leafIndex 3).repr+l.repr from repr_pre ..,forestBase_repr,vl]
    exact (add_le_add_iff_left _).mpr rl
  let F := fghS canFS (leafIndex 3)
  have seed : 128 ≤ seedInput := by omega
  have grow : seedInput ≤ F^[7] seedInput :=
    canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by omega : 2 ≤ seedInput) (by decide : 0 ≤ 7)
  have norm : ts p ≤ seedInput := by
    rw [show ts p = _ from ts_pre (leafIndex 3) l,leafIndex_norm]; omega
  have reach := canonical_access _ np (F^[7] seedInput) (by omega) (fun _ _ _ => by omega) _ forestBase_nf idx
  exact bound.2.trans_le reach

end TreeLean.GapOne.Layers
