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

/-- **A reification** of `(X, le)` with norm `nrm` and norm control `ψ`: an assignment of normal
forms to finite bad sequences, strictly decreasing along bad extensions, with
`ts (r σ) ≤ ψ (max norm in σ)`. -/
structure Reif (X : Type) (le : X → X → Prop) (nrm : X → ℕ) (ψ : ℕ → ℕ) where
  r : List X → VT
  nf : ∀ σ, NF (r σ)
  dec : ∀ σ x, BadR le (σ ++ [x]) → (r (σ ++ [x])).repr < (r σ).repr
  norm : ∀ σ (N : ℕ), (∀ y ∈ σ, nrm y ≤ N) → ts (r σ) ≤ ψ N

theorem badR_take {X : Type} {le : X → X → Prop} {l : List X} (h : BadR le l) (k : ℕ) :
    BadR le (l.take k) := fun i j hij hj => by
  simp only [List.getElem_take]
  exact h i j hij (by simp at hj; omega)

theorem Reif.step {X : Type} {le : X → X → Prop} {nrm : X → ℕ} {ψ : ℕ → ℕ}
    (R : Reif X le nrm ψ) {l : List X} (hbad : BadR le l) {a : ℕ} (ha : a < l.length) :
    (R.r (l.take (a + 1))).repr < (R.r (l.take a)).repr := by
  have hsplit : l.take (a + 1) = l.take a ++ [l[a]] := by
    rw [List.take_succ, List.getElem?_eq_getElem ha]; rfl
  rw [hsplit]
  apply R.dec
  rw [← hsplit]; exact badR_take hbad _

theorem Reif.chain {X : Type} {le : X → X → Prop} {nrm : X → ℕ} {ψ : ℕ → ℕ}
    (R : Reif X le nrm ψ) {l : List X} (hbad : BadR le l) {a : ℕ} :
    ∀ b, a < b → b ≤ l.length → (R.r (l.take b)).repr < (R.r (l.take a)).repr
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | b + 1, h, hb => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (R.step hbad (by omega)).trans (Reif.chain R hbad b h (by omega))
    · exact R.step hbad (by omega)

/-- **Upper bound from a reification.** A bad sequence whose `i`-th element has norm `≤ N + i`
has length at most `Gf (ψ ∘ (N + ·)) 0 (r []).repr`. -/
theorem bad_le_Gf {X : Type} {le : X → X → Prop} {nrm : X → ℕ} {ψ : ℕ → ℕ}
    (R : Reif X le nrm ψ) {N : ℕ} (l : List X) (hbad : BadR le l)
    (hn : ∀ i (h : i < l.length), nrm l[i] ≤ N + i) :
    l.length ≤ Gf (fun j => ψ (N + j)) 0 (R.r []).repr := by
  let D : List VT := (List.range l.length).map fun k => R.r (l.take (k + 1))
  have hlen : D.length = l.length := by simp [D]
  have hD : CtrlF (fun j => ψ (N + j)) 0 D := by
    refine ⟨fun j hj => ⟨?_, ?_⟩, fun j k hjk hk => ?_⟩
    · simp only [D, List.getElem_map, List.getElem_range]; exact R.nf _
    · simp only [D, List.getElem_map, List.getElem_range, Nat.zero_add]
      refine R.norm _ _ (fun y hy => ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      simp only [List.length_take, List.getElem_take] at hi ⊢
      have := hn i (by omega)
      omega
    · simp only [D, List.getElem_map, List.getElem_range]
      rw [hlen] at hk
      exact R.chain hbad (k + 1) (by omega) (by omega)
  have hbelow : ∀ u ∈ D, u.repr < (R.r []).repr := fun u hu => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
    have hk' := List.mem_range.1 hk
    have := R.chain hbad (a := 0) (k + 1) (by omega) (by omega)
    simpa using this
  have := ctrlF_le_Gf D _ 0 _ hD hbelow
  omega

end

end TreeLean
