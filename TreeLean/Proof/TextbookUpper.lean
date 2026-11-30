import TreeLean.Proof.TextbookBachmann
import TreeLean.Proof.VTFacts
import TreeLean.Proof.GreedyDesc
import TreeLean.Proof.GreedyC

/-!
# The textbook fast-growing hierarchy bounds controlled descents

At a limit `t`, the Bachmann property `vfs_bach` puts every normal form of norm at most `x`
below `t` under `t[x]`, so a controlled descent below `t` lies below `t[x]`. At a successor,
one iteration pays for the increase of the budget and another bounds the remaining list.
No normal-form hypothesis on `t` and no monotonicity in the ordinal index are needed.
-/

namespace TreeLean

open Ordinal

private theorem iterate_ge' {f : ℕ → ℕ} (hf : ∀ m, 2 ≤ m → m+1 ≤ f m)
    (m : ℕ) (hm : 2 ≤ m) (j : ℕ) : m ≤ f^[j] m := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (by have := hf _ (hm.trans ih); omega)

/-- A slope-one controlled descent of length `L` below any term `t` costs less than
`f_t(x) - x` for `x ≥ 2`, where `f` is the hierarchy along the textbook sequences. -/
theorem textbook_ctrl_bound (t : VT) (x : ℕ) (hx : 2 ≤ x)
    (l : List VT) (hl : CtrlDesc x l) (hb : ∀ u ∈ l, u.repr < t.repr) :
    x + l.length + 1 ≤ fghT t x := by
  rcases hv : vfs t with (_ | t') | g
  · rw [fghT_of_none hv]
    cases l with
    | nil => rfl
    | cons u us =>
      have h := hb u (by simp)
      rw [repr_of_isZ t (vfs_none t hv)] at h
      exact absurd h (not_lt.2 zero_le)
  · have hrep := vfs_some_repr t t' hv
    let f := fghT t'
    have ih (y : ℕ) (hy : 2 ≤ y) (ys : List VT) (hys : CtrlDesc y ys)
        (hyb : ∀ u ∈ ys, u.repr < t'.repr) :=
      textbook_ctrl_bound t' y hy ys hys hyb
    have hf (y : ℕ) (hy : 2 ≤ y) : y+1 ≤ f y := by
      simpa [f] using ih y hy [] (by simp [CtrlDesc]) (by simp)
    have hfx := hf x hx
    have hfy : 2 ≤ f x := by omega
    have htwo : x+l.length+1 ≤ f (f x) := by
      cases l with
      | nil => have := hf _ hfy; simp; omega
      | cons u us =>
        have hu := hb u (by simp)
        rw [hrep] at hu
        have hup : u.repr ≤ t'.repr := Order.lt_add_one_iff.mp hu
        obtain ⟨hctl, hbelow⟩ := ctrlDesc_tail hl
        have hctl' : CtrlDesc (f x) us :=
          ⟨fun i hi => ⟨(hctl.1 i hi).1, (hctl.1 i hi).2.trans (by omega)⟩, hctl.2⟩
        have hh : f x + us.length + 1 ≤ f (f x) :=
          ih (f x) hfy us hctl' (fun v hv => (hbelow v hv).trans_le hup)
        simp only [List.length_cons]
        omega
    rw [fghT_of_some hv]
    change _ ≤ f^[x] x
    obtain ⟨j, hj⟩ : ∃ j, x = j+2 := ⟨x-2, by omega⟩
    nth_rw 2 [hj]
    rw [Function.iterate_add_apply]
    exact htwo.trans (iterate_ge' hf _ (by have := hf _ hfy; omega) j)
  · have hB := vfs_bach t g hv
    have hbelow : ∀ u ∈ l, u.repr < (g x).repr := by
      cases l with
      | nil => simp
      | cons a as =>
        obtain ⟨ha, hsize⟩ := ctrlDesc_head hl
        have hstrict : a.repr < (g x).repr :=
          hB x (by omega) a ha ((tn_le_ts a).trans hsize) (hb a (by simp))
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hstrict
        · exact ((ctrlDesc_tail hl).2 _ hu).trans hstrict
    rw [fghT_of_inr hv]
    exact textbook_ctrl_bound (g x) x hx l hl hbelow
termination_by wv t
decreasing_by
  · exact wv_lt_of_some hv
  · exact wv_lt_of_inr t g hv x

theorem textbook_infl (t : VT) (x : ℕ) (hx : 2 ≤ x) : x+1 ≤ fghT t x := by
  simpa using textbook_ctrl_bound t x hx [] (by simp [CtrlDesc]) (by simp)

/-- The slope-`1/7` greedy length used for the ordinary TREE comparisons is bounded even after
adding the initial input. -/
theorem textbook_Gc_le (t : VT) (x : ℕ) (hx : 2 ≤ x) :
    x + Gc 7 x 0 t.repr ≤ fghT t x := by
  obtain ⟨⟨l, hl, hb, hlen⟩, _⟩ := Gc_eq_max 7 x t.repr
  have hc : CtrlDesc x l :=
    ⟨fun i hi => ⟨(hl.1 i hi).1, (hl.1 i hi).2.trans (by omega)⟩, hl.2⟩
  have := textbook_ctrl_bound t x hx l hc hb
  omega

/-- At arguments at least two, iterating an inflationary function is monotone in the count. -/
theorem textbook_iter_mono {f : ℕ → ℕ} (hf : ∀ x, 2 ≤ x → x+1 ≤ f x)
    {x : ℕ} (hx : 2 ≤ x) : Monotone (fun i : ℕ => f^[i] x) := by
  have hbase (i : ℕ) : x ≤ f^[i] x := iterate_ge' hf x hx i
  apply monotone_nat_of_le_succ
  intro i
  rw [Function.iterate_succ_apply']
  exact (Nat.le_succ _).trans (hf _ (hx.trans (hbase i)))

/-- At input one every textbook level gives at least two. -/
theorem textbook_at_one (t : VT) : 2 ≤ fghT t 1 := by
  rcases hv : vfs t with (_ | t') | g
  · rw [fghT_of_none hv]
  · rw [fghT_of_some hv, Function.iterate_one]; exact textbook_at_one t'
  · rw [fghT_of_inr hv]; exact textbook_at_one (g 1)
termination_by wv t
decreasing_by
  · exact wv_lt_of_some hv
  · exact wv_lt_of_inr t g hv 1

/-- A term whose value is a successor has a textbook predecessor of the preceding value. -/
theorem vfs_of_repr_succ {t : VT} {o : Ordinal.{0}} (h : t.repr = o + 1) :
    ∃ t', vfs t = .inl (some t') ∧ t'.repr = o := by
  rcases hv : vfs t with (_ | t') | g
  · rw [repr_of_isZ t (vfs_none t hv)] at h
    exact absurd h.symm (by rw [← Order.succ_eq_add_one]; exact (Order.bot_lt_succ o).ne')
  · refine ⟨t', rfl, ?_⟩
    rw [vfs_some_repr t t' hv] at h
    exact Order.succ_injective (by simpa [Order.succ_eq_add_one] using h)
  · have := vfs_inr_limit t g hv
    rw [h, ← Order.succ_eq_add_one] at this
    exact absurd this (Order.not_isSuccLimit_succ o)

theorem fghT_of_repr_zero {t : VT} (h : t.repr = 0) : fghT t = Nat.succ := by
  apply fghT_of_none
  rw [vfs_none_iff]
  by_contra hz
  exact (repr_pos_of_isZ_false t (Bool.eq_false_iff.2 hz)).ne' h

/-- Every term of value two gives `2^y * y`, whatever its form. -/
theorem fghT_of_repr_two {t : VT} (h : t.repr = 2) (y : ℕ) : fghT t y = 2^y * y := by
  obtain ⟨t1, h1, hr1⟩ := vfs_of_repr_succ (o := 1) (by rw [h]; norm_num)
  obtain ⟨t0, h0, hr0⟩ := vfs_of_repr_succ (o := 0) (t := t1) (by rw [hr1]; norm_num)
  have e1 : fghT t1 = fun x => 2 * x := by
    funext x
    rw [fghT_of_some h0, fghT_of_repr_zero hr0, Nat.succ_iterate]; ring
  rw [fghT_of_some h1, e1]
  have iter : ∀ k, (fun x : ℕ => 2 * x)^[k] y = 2 ^ k * y := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ring
  exact iter y

/-- **Access.** Every normal form `s` of level-free norm at most `x` below or at the value of
`t` is reached, up to value, along the textbook recursion of `f_t(x)`. -/
theorem textbook_access (s : VT) (hs : NF s) (x : ℕ) (hx : 2 ≤ x) (hsx : tn s ≤ x) :
    ∀ t : VT, s.repr ≤ t.repr → ∃ u : VT, u.repr = s.repr ∧ fghT u x ≤ fghT t x
  | t, hle => by
    rcases hle.eq_or_lt with he | hlt
    · exact ⟨t, he.symm, le_rfl⟩
    rcases hv : vfs t with (_ | t') | g
    · rw [repr_of_isZ t (vfs_none t hv)] at hlt
      exact absurd hlt (not_lt.2 zero_le)
    · have hrep := vfs_some_repr t t' hv
      rw [hrep] at hlt
      obtain ⟨u, hu, hle'⟩ := textbook_access s hs x hx hsx t' (Order.lt_add_one_iff.mp hlt)
      refine ⟨u, hu, hle'.trans ?_⟩
      rw [fghT_of_some hv]
      simpa only [Function.iterate_one] using
        textbook_iter_mono (textbook_infl t') hx (show 1 ≤ x by omega)
    · have hB := vfs_bach t g hv x (by omega) s hs hsx hlt
      obtain ⟨u, hu, hle'⟩ := textbook_access s hs x hx hsx (g x) hB.le
      exact ⟨u, hu, hle'.trans (by rw [fghT_of_inr hv])⟩
termination_by t => wv t
decreasing_by
  · exact wv_lt_of_some hv
  · exact wv_lt_of_inr t g hv x

end TreeLean
