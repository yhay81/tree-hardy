import TreeLean.Proof.GreedyC

/-!
# M7-A2 (groundwork): an algebra of controlled descents

Tools for building long controlled descents of normal forms directly, without trees:
monotonicity of the yardstick `Gc`, a single step, concatenation, and prefixing every element
of a descent by a fixed leading summand `p` (`p + u`), which shifts norms by `ts p`.
These are the ordinal-side counterparts of `Proof/Descent.lean`.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## The yardstick -/

theorem Gc_ge_of_ctrlFrom {c x i : ℕ} {β : Ordinal.{0}} {l : List VT} (hl : CtrlFrom c x i l)
    (hb : ∀ u ∈ l, u.repr < β) : l.length ≤ Gc c x i β :=
  ctrlFrom_le_Gc l c x i β hl hb

theorem Gc_witness (c x i : ℕ) (β : Ordinal.{0}) :
    ∃ l, CtrlFrom c x i l ∧ (∀ u ∈ l, u.repr < β) ∧ l.length = Gc c x i β := by
  obtain ⟨h1, h2, h3⟩ := greedyC_props c x β i
  exact ⟨_, h3, h2, h1⟩

/-- Monotone in the bound. -/
theorem Gc_mono_right (c x i : ℕ) {β β' : Ordinal.{0}} (h : β ≤ β') : Gc c x i β ≤ Gc c x i β' := by
  obtain ⟨l, hl, hb, hlen⟩ := Gc_witness c x i β
  rw [← hlen]
  exact Gc_ge_of_ctrlFrom hl (fun u hu => (hb u hu).trans_le h)

/-- Monotone in the offset. -/
theorem ctrlFrom_mono_x {c x x' i : ℕ} (hx : x ≤ x') {l : List VT} (hl : CtrlFrom c x i l) :
    CtrlFrom c x' i l :=
  ⟨fun j hj => ⟨(hl.1 j hj).1, (hl.1 j hj).2.trans (by omega)⟩, hl.2⟩

theorem Gc_mono_x (c i : ℕ) {x x' : ℕ} (hx : x ≤ x') (β : Ordinal.{0}) :
    Gc c x i β ≤ Gc c x' i β := by
  obtain ⟨l, hl, hb, hlen⟩ := Gc_witness c x i β
  rw [← hlen]
  exact Gc_ge_of_ctrlFrom (ctrlFrom_mono_x hx hl) hb

/-- Starting later only weakens the control. -/
theorem ctrlFrom_mono_i {c x i i' : ℕ} (hi : i ≤ i') {l : List VT} (hl : CtrlFrom c x i l) :
    CtrlFrom c x i' l :=
  ⟨fun j hj => ⟨(hl.1 j hj).1, (hl.1 j hj).2.trans (by
    have := Nat.div_le_div_right (show i + j ≤ i' + j by omega) (c := c); omega)⟩, hl.2⟩

/-- **One step.** -/
theorem Gc_step {c x i : ℕ} {β : Ordinal.{0}} {u : VT} (hu : NF u) (hts : ts u ≤ x + i / c)
    (hlt : u.repr < β) : 1 + Gc c x (i + 1) u.repr ≤ Gc c x i β := by
  obtain ⟨l, hl, hb, hlen⟩ := Gc_witness c x (i + 1) u.repr
  have hcons : CtrlFrom c x i (u :: l) := by
    refine ⟨fun j hj => ?_, fun j k hjk hk => ?_⟩
    · cases j with
      | zero => simpa using ⟨hu, hts⟩
      | succ j =>
        simp only [List.getElem_cons_succ]
        have := hl.1 j (by simpa using hj)
        exact ⟨this.1, by rw [show i + (j + 1) = i + 1 + j by omega]; exact this.2⟩
    · cases k with
      | zero => omega
      | succ k =>
        simp only [List.getElem_cons_succ]
        cases j with
        | zero => simpa using hb _ (List.getElem_mem _)
        | succ j => simpa using hl.2 j k (by omega) (by simpa using hk)
  have := Gc_ge_of_ctrlFrom hcons (fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hlt
    · exact (hb w hw).trans hlt)
  simp only [List.length_cons] at this
  omega

/-! ## Concatenation -/

/-- **Concatenation**: a descent from index `i`, followed by a descent from index `i + |l₁|`
lying below its last element. -/
theorem ctrlFrom_append {c x i : ℕ} {l₁ l₂ : List VT} (h₁ : CtrlFrom c x i l₁)
    (h₂ : CtrlFrom c x (i + l₁.length) l₂) (hlt : ∀ u ∈ l₁, ∀ w ∈ l₂, w.repr < u.repr) :
    CtrlFrom c x i (l₁ ++ l₂) := by
  refine ⟨fun j hj => ?_, fun j k hjk hk => ?_⟩
  · by_cases hj1 : j < l₁.length
    · rw [List.getElem_append_left hj1]; exact h₁.1 j hj1
    · rw [List.getElem_append_right (by omega)]
      have := h₂.1 (j - l₁.length) (by simp at hj; omega)
      exact ⟨this.1, this.2.trans_eq (by congr 2; omega)⟩
  · by_cases hk1 : k < l₁.length
    · rw [List.getElem_append_left hk1, List.getElem_append_left (by omega)]
      exact h₁.2 j k hjk hk1
    · rw [List.getElem_append_right (by omega)]
      by_cases hj1 : j < l₁.length
      · rw [List.getElem_append_left hj1]
        exact hlt _ (List.getElem_mem _) _ (List.getElem_mem _)
      · rw [List.getElem_append_right (by omega)]
        exact h₂.2 (j - l₁.length) (k - l₁.length) (by omega) (by simp at hk; omega)

/-! ## Prefixing by a leading summand -/

/-- `p + u` as a normal form (`p` itself when `u = 0`). -/
def pre (p : VT) : VT → VT
  | VT.zero => p
  | VT.add a b => VT.add p (VT.add a b)
  | VT.phi ℓ A γ => VT.add p (VT.phi ℓ A γ)

theorem repr_pre (p u : VT) : (pre p u).repr = p.repr + u.repr := by
  cases u with
  | zero => rw [pre, repr_zero, add_zero]
  | add a b => rw [pre, repr_add]
  | phi ℓ A γ => rw [pre, repr_add]

theorem ts_pre (p u : VT) : ts (pre p u) = ts p + ts u := by
  cases u with
  | zero => simp [pre, ts]
  | add a b => rw [pre, ts_add]
  | phi ℓ A γ => rw [pre, ts_add]

theorem NF_pre {p u : VT} (hp : NF p) (hphi : p.isPhi = true) (hu : NF u)
    (hlead : u.lead.repr ≤ p.repr) : NF (pre p u) := by
  cases u with
  | zero => exact hp
  | add a b => exact (NF_add_iff p _).2 ⟨hphi, hp, hu, by simp, hlead⟩
  | phi ℓ A γ => exact (NF_add_iff p _).2 ⟨hphi, hp, hu, by simp, hlead⟩

/-- **Prefixing**: if every element of a descent has leading summand at most `p`, the descent
`p + u₀ > p + u₁ > ⋯` is controlled at offset `x + ts p`. -/
theorem ctrlFrom_pre {c x i : ℕ} {p : VT} (hp : NF p) (hphi : p.isPhi = true) {l : List VT}
    (hl : CtrlFrom c x i l) (hlead : ∀ u ∈ l, u.lead.repr ≤ p.repr) :
    CtrlFrom c (x + ts p) i (l.map (pre p)) := by
  refine ⟨fun j hj => ?_, fun j k hjk hk => ?_⟩
  · simp only [List.getElem_map]
    have hj' : j < l.length := by simpa using hj
    obtain ⟨h1, h2⟩ := hl.1 j hj'
    exact ⟨NF_pre hp hphi h1 (hlead _ (List.getElem_mem _)), by rw [ts_pre]; omega⟩
  · simp only [List.getElem_map, repr_pre]
    have hk' : k < l.length := by simpa using hk
    exact add_lt_add_right (hl.2 j k hjk hk') _

/-! ## Index and offset -/

theorem ctrlFrom_shift {c x i k : ℕ} (hc : 0 < c) {l : List VT} :
    CtrlFrom c x (i + c * k) l ↔ CtrlFrom c (x + k) i l := by
  have key : ∀ j, x + (i + c * k + j) / c = x + k + (i + j) / c := fun j => by
    rw [show i + c * k + j = (i + j) + c * k by ring, Nat.add_mul_div_left _ _ hc]; ring
  constructor
  · exact fun h => ⟨fun j hj => ⟨(h.1 j hj).1, (h.1 j hj).2.trans_eq (key j)⟩, h.2⟩
  · exact fun h => ⟨fun j hj => ⟨(h.1 j hj).1, (h.1 j hj).2.trans_eq (key j).symm⟩, h.2⟩

/-- `c` more steps of index are worth one more unit of offset. -/
theorem Gc_shift {c x i k : ℕ} (hc : 0 < c) (β : Ordinal.{0}) :
    Gc c x (i + c * k) β = Gc c (x + k) i β := by
  apply le_antisymm
  · obtain ⟨l, hl, hb, hlen⟩ := Gc_witness c x (i + c * k) β
    rw [← hlen]; exact Gc_ge_of_ctrlFrom ((ctrlFrom_shift hc).1 hl) hb
  · obtain ⟨l, hl, hb, hlen⟩ := Gc_witness c (x + k) i β
    rw [← hlen]; exact Gc_ge_of_ctrlFrom ((ctrlFrom_shift hc).2 hl) hb

theorem Gc_mono_i (c x : ℕ) {i i' : ℕ} (hi : i ≤ i') (β : Ordinal.{0}) :
    Gc c x i β ≤ Gc c x i' β := by
  obtain ⟨l, hl, hb, hlen⟩ := Gc_witness c x i β
  rw [← hlen]
  exact Gc_ge_of_ctrlFrom (ctrlFrom_mono_i hi hl) hb

/-- A long run raises the offset: after `L` steps the offset is at least `x + L / c`. -/
theorem Gc_after {c x i L : ℕ} (hc : 0 < c) (β : Ordinal.{0}) :
    Gc c (x + L / c) i β ≤ Gc c x (i + L) β := by
  rw [← Gc_shift hc]
  exact Gc_mono_i c x (by have := Nat.mul_div_le L c; omega) β

/-! ## Composition below a leading summand -/

/-- **Composition.** Below `p + q` (with `q ≤ p`, `p` a principal normal form) one may first
descend below `q` under the prefix `p`, then below `p` itself. -/
theorem Gc_compose {c x i : ℕ} {p q : VT} (hp : NF p) (hphi : p.isPhi = true)
    (hqp : q.repr ≤ p.repr) :
    Gc c x i q.repr + Gc c (x + ts p) (i + Gc c x i q.repr) p.repr ≤
      Gc c (x + ts p) i (p.repr + q.repr) := by
  obtain ⟨l₁, h₁, hb₁, hlen₁⟩ := Gc_witness c x i q.repr
  obtain ⟨l₂, h₂, hb₂, hlen₂⟩ := Gc_witness c (x + ts p) (i + Gc c x i q.repr) p.repr
  have hlead : ∀ u ∈ l₁, u.lead.repr ≤ p.repr := fun u hu =>
    (lead_le u).trans ((hb₁ u hu).le.trans hqp)
  have h₁' := ctrlFrom_pre hp hphi h₁ hlead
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

end

end TreeLean
