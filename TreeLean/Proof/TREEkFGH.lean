import TreeLean.Proof.Hardy7

/-!
# M7: `TREE_{K+1}` and `tree` dominate the fast-growing hierarchy, for every admissible FS

Combining `hardy7` (controlled descents realise `f^S_t`) with `TREEk_ge_Gc` (bad sequences of
`K + 1`-labelled trees from controlled descents): for every admissible `S`, every normal form
`t < f_{K+1}(0)` and every `n`, the weak `TREE_{K+1}` at offset `7·(ρ7 (ts t) + ⌊n/8⌋)` is at
least `f^S_t(n)`. With one label this is Friedman's weak `tree` function below the small Veblen
ordinal.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

theorem Mt_two_lt_levelBase (K : ℕ) {t : VT} (ht : t.repr < levelBase (K + 1) 0) :
    (Mt t).repr * 2 ≤ levelBase (K + 1) 0 := by
  set L := levelBase (K + 1) 0 with hLdef
  have hL : ω ^ L = L := levelBase_eps K 0
  have hpos : 0 < L := by rw [← hL]; exact opow_pos _ omega0_pos
  have hωL : ω ≤ L := by
    rw [← hL]; exact left_le_opow _ hpos
  have h3 : (3 : Ordinal.{0}) < L := (natCast_lt_omega0 3).trans_le hωL
  have hprin : ∀ a b, a < L → b < L → a + b < L := fun a b ha hb => by
    rw [← hL] at ha hb ⊢; exact isPrincipal_add_omega0_opow L ha hb
  have h1 : (Mt t).repr < L := by
    rw [repr_Mt, ← hL]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 (hprin _ _ h3 ht)
  rw [← le_two_mul]
  exact (hprin _ _ h1 h1).le

end

end TreeLean
