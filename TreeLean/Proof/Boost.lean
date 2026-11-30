import TreeLean.Proof.Mt

/-!
# M7-A2: the booster and the blocks

* `boost`: below `M·2` (`M = ω^{3+t}`) one may first run a padding below `ω^3` under the prefix
  `M` (at least `2^Q` steps once the offset passes `ts M + padT Q`), then continue below `M`.
  This is the ordinal-side booster: it raises the index by `2^Q` before any large jump.
* `blocks`: below `M·2(j+1)` the `j + 1` blocks `M·2` are consumed one after another; if each
  block realises `F`, the whole realises `F^[j+1]`.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

theorem repr_Mt_pos (t : VT) : 0 < (Mt t).repr := by rw [repr_Mt]; exact opow_pos _ omega0_pos

theorem omega3_le_Mt (t : VT) : (wk 3).repr ≤ (Mt t).repr := by
  rw [repr_wk, repr_Mt]
  exact (opow_le_opow_iff_right one_lt_omega0).2 (by simpa using le_add_right (le_refl (3 : Ordinal.{0})))

theorem le_two_mul (o : Ordinal.{0}) : o + o = o * 2 := by
  rw [show (2 : Ordinal.{0}) = 1 + 1 by norm_num, mul_add, mul_one]

/-- **The booster.** -/
theorem boost {t : VT} (ht : NF t) {X Q : ℕ} {β : Ordinal.{0}} (hβ : β ≤ (Mt t).repr)
    (hX : ts (Mt t) + padT Q ≤ X) :
    2 ^ Q + Gc 7 X (2 ^ Q) β ≤ Gc 7 X 0 ((Mt t).repr * 2) := by
  have hcomp := Gc_compose' (c := 7) (x := X - ts (Mt t)) (i := 0) (q := wk 3) (NF_Mt ht)
    (isPhi_Mt ht) (fun u hu hlt => (lead_le u).trans (hlt.le.trans (omega3_le_Mt t)))
  have hXe : X - ts (Mt t) + ts (Mt t) = X := by omega
  rw [hXe, Nat.zero_add] at hcomp
  have hL : 2 ^ Q ≤ Gc 7 (X - ts (Mt t)) 0 (wk 3).repr := pad_big (by simp; omega)
  have h1 : Gc 7 X (2 ^ Q) β ≤ Gc 7 X (Gc 7 (X - ts (Mt t)) 0 (wk 3).repr) (Mt t).repr :=
    (Gc_mono_right 7 X (2 ^ Q) hβ).trans (Gc_mono_i 7 X hL _)
  have h2 : Gc 7 X 0 ((Mt t).repr + (wk 3).repr) ≤ Gc 7 X 0 ((Mt t).repr * 2) :=
    Gc_mono_right 7 X 0 (by rw [← le_two_mul]; exact add_le_add_right (omega3_le_Mt t) _)
  omega

/-! ## Prefixing by two copies -/

theorem lead_pre_le (p u : VT) : (pre p u).lead.repr ≤ p.repr := by
  cases u with
  | zero => exact lead_le p
  | add a b => simp [pre, VT.lead]
  | phi ℓ A γ => simp [pre, VT.lead]

/-- Composition under a prefix of two copies of `p`. -/
theorem Gc_compose2 {c x i : ℕ} {p q : VT} (hp : NF p) (hphi : p.isPhi = true)
    (hlead : ∀ u, NF u → u.repr < q.repr → u.lead.repr ≤ p.repr) :
    Gc c x i q.repr + Gc c (x + ts p + ts p) (i + Gc c x i q.repr) (p.repr * 2) ≤
      Gc c (x + ts p + ts p) i (p.repr * 2 + q.repr) := by
  obtain ⟨l₁, h₁, hb₁, hlen₁⟩ := Gc_witness c x i q.repr
  obtain ⟨l₂, h₂, hb₂, hlen₂⟩ :=
    Gc_witness c (x + ts p + ts p) (i + Gc c x i q.repr) (p.repr * 2)
  have hl₁ : ∀ u ∈ l₁, u.lead.repr ≤ p.repr := fun u hu =>
    hlead u (ctrlFrom_NF_mem h₁ hu) (hb₁ u hu)
  have hA := ctrlFrom_pre hp hphi h₁ hl₁
  have hB := ctrlFrom_pre hp hphi hA (fun u hu => by
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
    exact lead_pre_le p u')
  rw [List.map_map] at hB
  have h₂' : CtrlFrom c (x + ts p + ts p) (i + (l₁.map (pre p ∘ pre p)).length) l₂ := by
    rw [List.length_map, hlen₁]; exact h₂
  have hrepr : ∀ u, (pre p (pre p u)).repr = p.repr * 2 + u.repr := fun u => by
    rw [repr_pre, repr_pre, ← add_assoc, le_two_mul]
  have hcat := ctrlFrom_append hB h₂' (fun u hu w hw => by
    obtain ⟨u', -, rfl⟩ := List.mem_map.1 hu
    simp only [Function.comp, hrepr]
    exact (hb₂ w hw).trans_le (le_add_right le_rfl))
  have := Gc_ge_of_ctrlFrom hcat (fun u hu => by
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
      simp only [Function.comp, hrepr]
      exact (add_lt_add_iff_left _).2 (hb₁ u' hu')
    · exact (hb₂ u hu).trans_le (le_add_right le_rfl))
  rw [List.length_append, List.length_map, hlen₁, hlen₂] at this
  exact this

/-! ## Blocks -/

theorem repr_cpy_two_mul (p : VT) (j : ℕ) :
    (cpy p (2 * (j + 1 + 1))).repr = p.repr * 2 + (cpy p (2 * (j + 1))).repr := by
  rw [repr_cpy, repr_cpy, show 2 * (j + 1 + 1) = 2 + 2 * (j + 1) by ring, Nat.cast_add,
    mul_add]
  norm_cast

/-- **Blocks.** If every block `M·2` realises `F` (with requirement `ρ + m/8 ≤ X`), then `j + 1`
blocks realise `F^[j+1]`. -/
theorem blocks {s : VT} (hs : NF s) {F : ℕ → ℕ} {ρ : ℕ}
    (IH : ∀ m X, ρ + m / 8 ≤ X → F m ≤ Gc 7 X 0 ((Mt s).repr * 2)) :
    ∀ j n X, ρ + n / 8 + 2 * j * ts (Mt s) ≤ X →
      F^[j + 1] n ≤ Gc 7 X 0 (cpy (Mt s) (2 * (j + 1))).repr
  | 0, n, X, hX => by
    rw [Function.iterate_one, show 2 * (0 + 1) = 1 + 1 from rfl, repr_cpy]
    simpa using IH n X (by omega)
  | j + 1, n, X, hX => by
    have e2 : 2 * (j + 1) * ts (Mt s) = 2 * j * ts (Mt s) + ts (Mt s) + ts (Mt s) := by ring
    have hX' : ρ + n / 8 + 2 * j * ts (Mt s) ≤ X - ts (Mt s) - ts (Mt s) := by omega
    have IHj := blocks hs IH j n (X - ts (Mt s) - ts (Mt s)) hX'
    have hcomp := Gc_compose2 (c := 7) (x := X - ts (Mt s) - ts (Mt s)) (i := 0)
      (q := cpy (Mt s) (2 * (j + 1))) (NF_Mt hs) (isPhi_Mt hs)
      (fun u hu hlt => lead_le_of_lt_cpy (repr_Mt (t := s)) hu (by rwa [repr_cpy] at hlt))
    have hXe : X - ts (Mt s) - ts (Mt s) + ts (Mt s) + ts (Mt s) = X := by omega
    rw [hXe, Nat.zero_add, ← repr_cpy_two_mul] at hcomp
    have htop : F (F^[j + 1] n) ≤
        Gc 7 X (Gc 7 (X - ts (Mt s) - ts (Mt s)) 0 (cpy (Mt s) (2 * (j + 1))).repr)
          ((Mt s).repr * 2) := by
      refine le_trans (IH _ (X + Gc 7 (X - ts (Mt s) - ts (Mt s)) 0
        (cpy (Mt s) (2 * (j + 1))).repr / 7) ?_) ?_
      · have := Nat.div_le_div_right (c := 8) IHj
        have h8 : Gc 7 (X - ts (Mt s) - ts (Mt s)) 0 (cpy (Mt s) (2 * (j + 1))).repr / 8 ≤
            Gc 7 (X - ts (Mt s) - ts (Mt s)) 0 (cpy (Mt s) (2 * (j + 1))).repr / 7 :=
          Nat.div_le_div_left (by norm_num) (by norm_num)
        omega
      · have := Gc_after (c := 7) (x := X) (i := 0)
          (L := Gc 7 (X - ts (Mt s) - ts (Mt s)) 0 (cpy (Mt s) (2 * (j + 1))).repr)
          (by norm_num) ((Mt s).repr * 2)
        simpa using this
    rw [Function.iterate_succ_apply']
    omega

end

end TreeLean
