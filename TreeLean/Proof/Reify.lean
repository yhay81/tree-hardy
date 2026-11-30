import TreeLean.Proof.TREEkFGH

/-!
# M8-C1: upper bounds from reifications

The upper-bound side. A **reification** of a quasi-order `(X, ≤)` assigns to every finite bad
sequence `σ` a normal form `r σ` (the "ordinal of what is still allowed"), strictly decreasing
whenever `σ` is extended badly, with norm controlled by the norms in `σ`. Then every bad sequence
yields a controlled descent of normal forms, so its length is bounded by the greedy yardstick
`Gf` with the corresponding control (`bad_le_Gf`).

`Gf φ i β` is the greedy yardstick with control `φ` (the `j`-th element of norm `≤ φ (i + j)`);
it is exactly the maximal length of such descents (`Gf_eq_max`). `Gc` is the case
`φ j = x + j / c`.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## The yardstick with a general control -/

/-- The greedy length with control `φ`, started at index `i`. -/
def Gf (φ : ℕ → ℕ) (i : ℕ) (β : Ordinal.{0}) : ℕ :=
  if h : β = 0 then 0 else 1 + Gf φ (i + 1) (predTm (φ i) β).repr
termination_by β
decreasing_by exact (predTm_spec (pos_iff_ne_zero.2 h) _).2.2.1

def greedyF (φ : ℕ → ℕ) (i : ℕ) (β : Ordinal.{0}) : List VT :=
  if _h : β = 0 then [] else predTm (φ i) β :: greedyF φ (i + 1) (predTm (φ i) β).repr
termination_by β
decreasing_by exact (predTm_spec (pos_iff_ne_zero.2 _h) _).2.2.1

/-- Descents with control `φ` from index `i`. -/
def CtrlF (φ : ℕ → ℕ) (i : ℕ) (l : List VT) : Prop :=
  (∀ j (h : j < l.length), NF l[j] ∧ ts l[j] ≤ φ (i + j)) ∧
    ∀ j k (hjk : j < k) (hk : k < l.length), l[k].repr < (l[j]'(hjk.trans hk)).repr

theorem Gf_zero (φ : ℕ → ℕ) (i : ℕ) : Gf φ i 0 = 0 := by rw [Gf]; simp

theorem Gf_pos {φ : ℕ → ℕ} {i : ℕ} {β : Ordinal.{0}} (h : β ≠ 0) :
    Gf φ i β = 1 + Gf φ (i + 1) (predTm (φ i) β).repr := by rw [Gf]; simp [h]

theorem greedyF_zero (φ : ℕ → ℕ) (i : ℕ) : greedyF φ i 0 = [] := by rw [greedyF]; simp

theorem greedyF_pos {φ : ℕ → ℕ} {i : ℕ} {β : Ordinal.{0}} (h : β ≠ 0) :
    greedyF φ i β = predTm (φ i) β :: greedyF φ (i + 1) (predTm (φ i) β).repr := by
  rw [greedyF]; simp [h]

theorem ctrlF_le_Gf : ∀ (l : List VT) (φ : ℕ → ℕ) (i : ℕ) (β : Ordinal.{0}), CtrlF φ i l →
    (∀ u ∈ l, u.repr < β) → l.length ≤ Gf φ i β
  | [], _, _, _, _, _ => by simp
  | u :: l, φ, i, β, hl, hb => by
    have huβ : u.repr < β := hb u (by simp)
    have hβ0 : β ≠ 0 := (lt_of_le_of_lt zero_le huβ).ne'
    have hhead := hl.1 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hhead
    have htl : CtrlF φ (i + 1) l := by
      refine ⟨fun j hj => ?_, fun j k hjk hk => ?_⟩
      · have := hl.1 (j + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        exact ⟨this.1, by rw [show i + 1 + j = i + (j + 1) by omega]; exact this.2⟩
      · have := hl.2 (j + 1) (k + 1) (by omega) (by simp; omega)
        simpa using this
    have hlt : ∀ w ∈ l, w.repr < u.repr := fun w hw => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      have := hl.2 0 (k + 1) (by omega) (by simp; omega)
      simpa using this
    have hle : u.repr ≤ (predTm (φ i) β).repr :=
      (predTm_spec (pos_iff_ne_zero.2 hβ0) _).2.2.2 u hhead.1 hhead.2 huβ
    have IH := ctrlF_le_Gf l φ (i + 1) (predTm (φ i) β).repr htl
      (fun w hw => (hlt w hw).trans_le hle)
    rw [Gf_pos hβ0, List.length_cons]
    omega

theorem greedyF_props (φ : ℕ → ℕ) : ∀ (β : Ordinal.{0}) (i : ℕ),
    (greedyF φ i β).length = Gf φ i β ∧ (∀ u ∈ greedyF φ i β, u.repr < β) ∧
      CtrlF φ i (greedyF φ i β) := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β IH =>
    intro i
    by_cases hβ : β = 0
    · subst hβ
      rw [greedyF_zero, Gf_zero]
      exact ⟨rfl, by simp, fun j hj => by simp at hj, fun j k _ hk => by simp at hk⟩
    · have hs := predTm_spec (pos_iff_ne_zero.2 hβ) (φ i)
      obtain ⟨hlen, hlt, h1, h2⟩ := IH _ hs.2.2.1 (i + 1)
      rw [greedyF_pos hβ, Gf_pos hβ]
      refine ⟨by rw [List.length_cons, hlen]; omega, fun u hu => ?_, fun j hj => ?_,
        fun j k hjk hk => ?_⟩
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact hs.2.2.1
        · exact (hlt u hu).trans hs.2.2.1
      · cases j with
        | zero => simpa using ⟨hs.1, hs.2.1⟩
        | succ j =>
          simp only [List.getElem_cons_succ]
          have := h1 j (by simpa using hj)
          exact ⟨this.1, by rw [show i + (j + 1) = i + 1 + j by omega]; exact this.2⟩
      · cases k with
        | zero => omega
        | succ k =>
          simp only [List.getElem_cons_succ]
          cases j with
          | zero => simpa using hlt _ (List.getElem_mem _)
          | succ j => simpa using h2 j k (by omega) (by simpa using hk)

/-- **`Gf φ i β` is exactly the maximal length of a `φ`-controlled descent below `β`.** -/
theorem Gf_eq_max (φ : ℕ → ℕ) (i : ℕ) (β : Ordinal.{0}) :
    (∃ l, CtrlF φ i l ∧ (∀ u ∈ l, u.repr < β) ∧ l.length = Gf φ i β) ∧
      ∀ l, CtrlF φ i l → (∀ u ∈ l, u.repr < β) → l.length ≤ Gf φ i β := by
  obtain ⟨h1, h2, h3⟩ := greedyF_props φ β i
  exact ⟨⟨_, h3, h2, h1⟩, fun l hl hb => ctrlF_le_Gf l φ i β hl hb⟩

/-! ## Reifications -/

/-- A sequence is *bad* for a relation `le` if no earlier element is below a later one. -/
def BadR {X : Type} (le : X → X → Prop) (l : List X) : Prop :=
  ∀ i j (hij : i < j) (hj : j < l.length), ¬ le (l[i]'(hij.trans hj)) l[j]

end

end TreeLean
