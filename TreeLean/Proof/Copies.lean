import TreeLean.Proof.HardyP

/-!
# M7-A2: copies and the first levels of the padding

`cpy p m = p·m` for a principal normal form `p`. Below `p·(m+1)` one consumes the copies one
after another (`Gc_copies`): if `g` bounds the yardstick below `p` from below, the yardstick below
`p·(m+1)` is at least the `m`-fold iterate `Bit g x m` of `b ↦ b + g(x + b/c)`. Jumping into the
copies (`Gc_jump_copies`) gives the next level. Levels `1` and `ω` are worked out explicitly.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## Copies -/

/-- `p·m` as a normal form. -/
def cpy (p : VT) : ℕ → VT
  | 0 => VT.zero
  | m + 1 => pre p (cpy p m)

theorem pre_zero (p : VT) : pre p VT.zero = p := rfl

theorem lead_pre_cpy {p : VT} (hphi : p.isPhi = true) : ∀ m, (cpy p (m + 1)).lead = p
  | 0 => by
    cases p <;> simp_all [cpy, pre, VT.lead, isPhi]
  | m + 1 => by
    rw [cpy]
    cases h : cpy p (m + 1) with
    | zero => simp [pre]; cases p <;> simp_all [VT.lead, isPhi]
    | add a b => simp [pre, VT.lead]
    | phi ℓ A γ => simp [pre, VT.lead]

theorem NF_cpy {p : VT} (hp : NF p) (hphi : p.isPhi = true) : ∀ m, NF (cpy p m)
  | 0 => NF_zero
  | m + 1 => by
    rw [cpy]
    refine NF_pre hp hphi (NF_cpy hp hphi m) ?_
    rcases m with _ | m
    · simp [cpy, VT.lead, repr_zero]
    · rw [lead_pre_cpy hphi m]

theorem repr_cpy (p : VT) : ∀ m : ℕ, (cpy p m).repr = p.repr * m
  | 0 => by simp [cpy, repr_zero]
  | m + 1 => by
    rw [cpy, repr_pre, repr_cpy p m, ← mul_one_add]
    congr 1
    norm_cast; omega

theorem ts_cpy (p : VT) : ∀ m : ℕ, ts (cpy p m) = m * ts p
  | 0 => by simp [cpy, ts]
  | m + 1 => by rw [cpy, ts_pre, ts_cpy p m]; ring

/-- Below `p·m`, every normal form has leading summand at most `p` (`p` a power of `ω`). -/
theorem lead_le_of_lt_cpy {p : VT} {z : Ordinal.{0}} (hz : p.repr = ω ^ z) {m : ℕ} {u : VT}
    (hu : NF u) (hlt : u.repr < p.repr * m) : u.lead.repr ≤ p.repr := by
  have key : ∀ y : Ordinal.{0}, ω ^ y ≤ u.repr → ω ^ y ≤ ω ^ z := fun y hy => by
    by_contra hc
    have hzy : z < y := (opow_lt_opow_iff_right one_lt_omega0).1 (not_le.1 hc)
    have h1 : ω ^ z * (m : Ordinal) < ω ^ (z + 1) := by
      rw [opow_add, opow_one]
      exact (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 m)
    have h2 : ω ^ (z + 1) ≤ ω ^ y :=
      (opow_le_opow_iff_right one_lt_omega0).2 (Order.add_one_le_iff.2 hzy)
    rw [hz] at hlt
    exact absurd (hy.trans_lt (hlt.trans_le (h1.le.trans h2))) (lt_irrefl _)
  cases u with
  | zero => change VT.zero.repr ≤ p.repr; rw [repr_zero]; exact zero_le
  | add a b =>
    obtain ⟨ha, -⟩ := (NF_add_iff a b).1 hu
    rw [VT.lead]
    cases a with
    | phi ℓ A γ =>
      obtain ⟨y, hy⟩ := repr_phi_opow ℓ A γ
      rw [hy, hz]
      exact key y (hy ▸ lead_le (VT.add (VT.phi ℓ A γ) b))
    | _ => simp [isPhi] at ha
  | phi ℓ A γ =>
    obtain ⟨y, hy⟩ := repr_phi_opow ℓ A γ
    change (VT.phi ℓ A γ).repr ≤ p.repr
    rw [hy, hz]
    exact key y (hy ▸ le_rfl)

theorem ctrlFrom_NF_mem {c x i : ℕ} {l : List VT} (hl : CtrlFrom c x i l) {u : VT} (hu : u ∈ l) :
    NF u := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
  exact (hl.1 j hj).1

/-- **Composition**, with a general hypothesis on leading summands. -/
theorem Gc_compose' {c x i : ℕ} {p q : VT} (hp : NF p) (hphi : p.isPhi = true)
    (hlead : ∀ u, NF u → u.repr < q.repr → u.lead.repr ≤ p.repr) :
    Gc c x i q.repr + Gc c (x + ts p) (i + Gc c x i q.repr) p.repr ≤
      Gc c (x + ts p) i (p.repr + q.repr) := by
  obtain ⟨l₁, h₁, hb₁, hlen₁⟩ := Gc_witness c x i q.repr
  obtain ⟨l₂, h₂, hb₂, hlen₂⟩ := Gc_witness c (x + ts p) (i + Gc c x i q.repr) p.repr
  have h₁' := ctrlFrom_pre hp hphi h₁ (fun u hu => hlead u (ctrlFrom_NF_mem h₁ hu) (hb₁ u hu))
  have h₂' : CtrlFrom c (x + ts p) (i + (l₁.map (pre p)).length) l₂ := by
    rw [List.length_map, hlen₁]; exact h₂
  have hcat := ctrlFrom_append h₁' h₂' (fun u hu w hw => by
    obtain ⟨u', -, rfl⟩ := List.mem_map.1 hu
    rw [repr_pre]
    exact (hb₂ w hw).trans_le (le_add_right le_rfl))
  have := Gc_ge_of_ctrlFrom hcat (fun u hu => by
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
      rw [repr_pre]; exact (add_lt_add_iff_left _).2 (hb₁ u' hu')
    · exact (hb₂ u hu).trans_le (le_add_right le_rfl))
  rw [List.length_append, List.length_map, hlen₁, hlen₂] at this
  exact this

/-! ## Consuming copies -/

/-- The iterate `b ↦ b + g (x + b / c)`, started at `g x`. -/
def Bit (c : ℕ) (g : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => g x
  | m + 1 => Bit c g x m + g (x + Bit c g x m / c)

/-- A lower bound for the yardstick below `p`, uniform in offset and index. -/
def LowerBd (c : ℕ) (p : VT) (g : ℕ → ℕ) : Prop :=
  Monotone g ∧ ∀ X i, g (X + i / c) ≤ Gc c X i p.repr

/-- **Copies.** Below `p·(m+1)`, at offset `X ≥ m·ts p`, the yardstick is at least the
iterate `Bit c g (X − m·ts p) m`. -/
theorem Gc_copies {c : ℕ} {p : VT} {z : Ordinal.{0}} (hp : NF p) (hphi : p.isPhi = true)
    (hz : p.repr = ω ^ z) {g : ℕ → ℕ} (hg : LowerBd c p g) :
    ∀ m X i, m * ts p ≤ X → Bit c g (X - m * ts p) m ≤ Gc c X i (cpy p (m + 1)).repr
  | 0, X, i, _ => by
    simp only [Bit, Nat.zero_mul, Nat.sub_zero]
    rw [show cpy p (0 + 1) = p from rfl]
    exact (hg.1 (Nat.le_add_right X (i / c))).trans (hg.2 X i)
  | m + 1, X, i, hX => by
    have hX' : m * ts p ≤ X - ts p := by rw [Nat.succ_mul] at hX; omega
    have IH := Gc_copies hp hphi hz hg m (X - ts p) i hX'
    have hcomp := Gc_compose' (c := c) (x := X - ts p) (i := i) (q := cpy p (m + 1)) hp hphi
      (fun u hu hlt => lead_le_of_lt_cpy hz hu (by rwa [repr_cpy] at hlt))
    have hXe : X - ts p + ts p = X := by rw [Nat.succ_mul] at hX; omega
    rw [hXe] at hcomp
    have hrepr : p.repr + (cpy p (m + 1)).repr = (cpy p (m + 1 + 1)).repr := by
      rw [show cpy p (m + 1 + 1) = pre p (cpy p (m + 1)) from rfl, repr_pre]
    rw [hrepr] at hcomp
    set A := Gc c (X - ts p) i (cpy p (m + 1)).repr with hA
    have hsub : X - ts p - m * ts p = X - (m + 1) * ts p := by rw [Nat.succ_mul]; omega
    rw [hsub] at IH
    set b := Bit c g (X - (m + 1) * ts p) m with hb
    have hg2 : g (X - (m + 1) * ts p + b / c) ≤ Gc c X (i + A) p.repr := by
      refine le_trans (hg.1 ?_) (hg.2 X (i + A))
      have := Nat.div_le_div_right (c := c) IH
      have h2 := Nat.div_le_div_right (c := c) (show A ≤ i + A by omega)
      omega
    show b + g (X - (m + 1) * ts p + b / c) ≤ _
    omega

theorem Bit_mono {c : ℕ} {g : ℕ → ℕ} (hg : Monotone g) {x x' : ℕ} (hx : x ≤ x') :
    ∀ m, Bit c g x m ≤ Bit c g x' m
  | 0 => hg hx
  | m + 1 => by
    have IH := Bit_mono (c := c) hg hx m
    simp only [Bit]
    have : g (x + Bit c g x m / c) ≤ g (x' + Bit c g x' m / c) :=
      hg (by have := Nat.div_le_div_right (c := c) IH; omega)
    omega

/-- **Jumping into copies**: below `P`, if `p·(m+1) < P` and its norm fits the current bound. -/
theorem Gc_jump_copies {c : ℕ} (hc : 0 < c) {p : VT} {z : Ordinal.{0}} (hp : NF p)
    (hphi : p.isPhi = true) (hz : p.repr = ω ^ z) {g : ℕ → ℕ} (hg : LowerBd c p g)
    {P : Ordinal.{0}} {X i m : ℕ} (hlt : (cpy p (m + 1)).repr < P)
    (hts : (m + 1) * ts p ≤ X + i / c) :
    1 + Bit c g (X + i / c - m * ts p) m ≤ Gc c X i P := by
  have hstep := Gc_step (c := c) (x := X) (i := i) (NF_cpy hp hphi (m + 1))
    (by rw [ts_cpy]; exact hts) hlt
  have hafter := Gc_after (c := c) (x := X) (i := 0) (L := i + 1) hc (cpy p (m + 1)).repr
  rw [Nat.zero_add] at hafter
  have hX' : m * ts p ≤ X + (i + 1) / c := by
    have h1 : m * ts p ≤ (m + 1) * ts p := Nat.mul_le_mul_right _ (by omega)
    have h2 := Nat.div_le_div_right (c := c) (show i ≤ i + 1 by omega)
    omega
  have hcop := Gc_copies hp hphi hz hg m (X + (i + 1) / c) 0 hX'
  have hmono := Bit_mono (c := c) hg.1 (show X + i / c - m * ts p ≤ X + (i + 1) / c - m * ts p by
    have := Nat.div_le_div_right (c := c) (show i ≤ i + 1 by omega); omega) m
  omega

end

end TreeLean
