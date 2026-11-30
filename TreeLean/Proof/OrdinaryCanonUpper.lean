import TreeLean.C.NameNormalForm
import TreeLean.Proof.OrdinaryLimit

/-!
# The canonical fast-growing hierarchy bounds controlled descents

At a limit, the canonical choice admits the successor of the first term of
a controlled descent. The two extra norm units fit in the norm of the
limit itself. At a successor, one iteration pays for the increase of the
budget and another bounds the remaining list. No monotonicity of the
fast-growing functions in their ordinal index is needed.
-/

namespace TreeLean.OrdinaryDiagonal
open Ordinal

theorem repr_isSuccLimit : ∀ (t : VT), IsLimitNF t → Order.IsSuccLimit t.repr
  | .zero, ⟨_, hz, _⟩ => by simp [VT.isZ] at hz
  | .add p r, ⟨ht, _, hs⟩ => by
    obtain ⟨_, _, hr, hr0, _⟩ := (NF_add_iff ..).mp ht
    rw [repr_add]
    exact isSuccLimit_add _ (repr_isSuccLimit r ⟨hr, NF_ne_zero_isZ hr hr0, hs⟩)
  | .phi l as g, ⟨ht, _, hs⟩ => by
    obtain ⟨e, he⟩ := repr_phi_opow l as g
    rw [he]
    apply isSuccLimit_opow_left isSuccLimit_omega0
    rintro rfl
    have ht1 : VT.phi l as g = VT.one := NF_unique ht NF_one1 (by simpa [repr_one1] using he)
    rw [ht1] at hs
    contradiction

private theorem iterate_ge {f : ℕ → ℕ} (hf : ∀ m, 2 ≤ m → m+1 ≤ f m)
    (m : ℕ) (hm : 2 ≤ m) (j : ℕ) : m ≤ f^[j] m := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (by have := hf _ (hm.trans ih); omega)

/-- A slope-one controlled descent of length `L` below a normal form `t`
costs less than `f^can_t(x)-x` for `x ≥ 2`. -/
theorem canonical_ctrl_bound (t : VT) (ht : NF t) (x : ℕ) (hx : 2 ≤ x)
    (l : List VT) (hl : CtrlDesc x l) (hb : ∀ u ∈ l, u.repr < t.repr) :
    x + l.length + 1 ≤ fghS canFS t x := by
  by_cases h0 : t.isZ = true
  · have ht0 := NF_isZ ht h0
    rw [fghS_zero canFS h0]
    cases l with
    | nil => rfl
    | cons u us =>
      have h := hb u (by simp)
      simp [ht0, repr_zero] at h
  have hz := Bool.eq_false_iff.mpr h0
  by_cases hs : t.lastS.isOne = true
  · let p := t.predT
    let f := fghS canFS p
    have hp : NF p := NF_predT ht hs
    have hpLt : p.repr < t.repr := predT_lt hs
    have ih (y : ℕ) (hy : 2 ≤ y) (ys : List VT) (hys : CtrlDesc y ys)
        (hyb : ∀ u ∈ ys, u.repr < p.repr) :=
      canonical_ctrl_bound p hp y hy ys hys hyb
    have hf (y : ℕ) (hy : 2 ≤ y) : y+1 ≤ f y := by
      simpa [f] using ih y hy [] (by simp [CtrlDesc]) (by simp)
    have hfx := hf x hx
    have hfy : 2 ≤ f x := by omega
    have htwo : x+l.length+1 ≤ f (f x) := by
      cases l with
      | nil => have := hf _ hfy; simp; omega
      | cons u us =>
        have hu := hb u (by simp)
        rw [(succ_struct 0 t hs).2.2.2] at hu
        have hup : u.repr ≤ p.repr := Order.lt_add_one_iff.mp hu
        obtain ⟨hctl, hbelow⟩ := ctrlDesc_tail hl
        have hctl' : CtrlDesc (f x) us :=
          ⟨fun i hi => ⟨(hctl.1 i hi).1, (hctl.1 i hi).2.trans (by omega)⟩, hctl.2⟩
        have hh : f x + us.length + 1 ≤ f (f x) :=
          ih (f x) hfy us hctl' (fun v hv => (hbelow v hv).trans_le hup)
        simp only [List.length_cons]
        omega
    rw [fghS_succ canFS hz hs]
    change _ ≤ f^[x] x
    obtain ⟨j, hj⟩ : ∃ j, x = j+2 := ⟨x-2, by omega⟩
    nth_rw 2 [hj]
    rw [Function.iterate_add_apply]
    exact htwo.trans (iterate_ge hf _ (by have := hf _ hfy; omega) j)
  · have hlim : IsLimitNF t := ⟨ht, hz, Bool.eq_false_iff.mpr hs⟩
    have hlimit := repr_isSuccLimit _ hlim
    obtain ⟨hw, _, hwt, hmax⟩ := canFS_spec hlimit.pos x
    have htSize := two_le_ts t hz
    have hbelow : ∀ u ∈ l, u.repr < (canFS t x).repr := by
      cases l with
      | nil => simp
      | cons a as =>
        obtain ⟨ha, hsize⟩ := ctrlDesc_head hl
        obtain ⟨v, hv, hrepr, hvsize⟩ :=
          C.HasForm.succ (n := x) (α := a.repr) ⟨a, ha, rfl, hsize⟩
        have hvlt : v.repr < t.repr := by
          rw [hrepr, ← Order.succ_eq_add_one]
          exact hlimit.succ_lt (hb a (by simp))
        have hstrict : a.repr < (canFS t x).repr :=
          (Order.lt_succ _).trans_le ((show Order.succ a.repr = v.repr by
            rw [hrepr, Order.succ_eq_add_one]) ▸ (hmax v hv (by omega) hvlt))
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hstrict
        · exact ((ctrlDesc_tail hl).2 _ hu).trans hstrict
    rw [fghS_lim canFS hz hlim.2.2 x hwt]
    exact canonical_ctrl_bound _ hw x hx l hl hbelow
termination_by t.repr

theorem canonical_infl (t : VT) (ht : NF t) (x : ℕ) (hx : 2 ≤ x) :
    x+1 ≤ fghS canFS t x := by
  simpa using canonical_ctrl_bound t ht x hx [] (by simp [CtrlDesc]) (by simp)

/-- The slope-`1/7` greedy length used for the ordinary TREE comparisons
is bounded even after adding the initial input. -/
theorem canonical_Gc_le (t : VT) (ht : NF t) (x : ℕ) (hx : 2 ≤ x) :
    x + Gc 7 x 0 t.repr ≤ fghS canFS t x := by
  obtain ⟨⟨l, hl, hb, hlen⟩, _⟩ := Gc_eq_max 7 x t.repr
  have hc : CtrlDesc x l :=
    ⟨fun i hi => ⟨(hl.1 i hi).1, (hl.1 i hi).2.trans (by omega)⟩, hl.2⟩
  have := canonical_ctrl_bound t ht x hx l hc hb
  omega

end TreeLean.OrdinaryDiagonal
