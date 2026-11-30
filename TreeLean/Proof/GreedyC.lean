import TreeLean.Proof.Code1Tree
import TreeLean.Proof.Code2

/-!
# M7-B: the greedy yardstick with slope `1/c`

`Gc c x i β`: greedy descent below `β` whose `j`-th element (counting from `i`) has norm at most
`x + ⌊j / c⌋`. `Gc c x 0 β` is exactly the maximal length of a `CtrlDescC c x` descent below `β`
(`Gc_eq_max`); so `TREE_{K+1}` at `7x` is at least `Gc 7 x 0 β` for `β ≤ f_{K+1}(0)`.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-- The greedy length with slope `1/c`, started at index `i`. -/
def Gc (c x i : ℕ) (β : Ordinal.{0}) : ℕ :=
  if h : β = 0 then 0 else 1 + Gc c x (i + 1) (predTm (x + i / c) β).repr
termination_by β
decreasing_by exact (predTm_spec (pos_iff_ne_zero.2 h) _).2.2.1

def greedyC (c x i : ℕ) (β : Ordinal.{0}) : List VT :=
  if _h : β = 0 then [] else predTm (x + i / c) β :: greedyC c x (i + 1) (predTm (x + i / c) β).repr
termination_by β
decreasing_by exact (predTm_spec (pos_iff_ne_zero.2 _h) _).2.2.1

theorem Gc_zero (c x i : ℕ) : Gc c x i 0 = 0 := by rw [Gc]; simp

theorem Gc_pos {c x i : ℕ} {β : Ordinal.{0}} (h : β ≠ 0) :
    Gc c x i β = 1 + Gc c x (i + 1) (predTm (x + i / c) β).repr := by rw [Gc]; simp [h]

theorem greedyC_zero (c x i : ℕ) : greedyC c x i 0 = [] := by rw [greedyC]; simp

theorem greedyC_pos {c x i : ℕ} {β : Ordinal.{0}} (h : β ≠ 0) :
    greedyC c x i β = predTm (x + i / c) β :: greedyC c x (i + 1) (predTm (x + i / c) β).repr := by
  rw [greedyC]; simp [h]

/-- Descents controlled from index `i` on. -/
def CtrlFrom (c x i : ℕ) (l : List VT) : Prop :=
  (∀ j (h : j < l.length), NF l[j] ∧ ts l[j] ≤ x + (i + j) / c) ∧
    ∀ j k (hjk : j < k) (hk : k < l.length), l[k].repr < (l[j]'(hjk.trans hk)).repr

theorem ctrlFrom_zero {c x : ℕ} {l : List VT} : CtrlFrom c x 0 l ↔ CtrlDescC c x l := by
  simp [CtrlFrom, CtrlDescC]

theorem ctrlFrom_tail {c x i : ℕ} {u : VT} {l : List VT} (h : CtrlFrom c x i (u :: l)) :
    CtrlFrom c x (i + 1) l ∧ ∀ w ∈ l, w.repr < u.repr := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨fun j hj => ?_, fun j k hjk hk => ?_⟩, fun w hw => ?_⟩
  · have := h1 (j + 1) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    exact ⟨this.1, by rw [show i + 1 + j = i + (j + 1) by omega]; exact this.2⟩
  · have := h2 (j + 1) (k + 1) (by omega) (by simp; omega)
    simpa using this
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    have := h2 0 (k + 1) (by omega) (by simp; omega)
    simpa using this

theorem ctrlFrom_le_Gc : ∀ (l : List VT) (c x i : ℕ) (β : Ordinal.{0}), CtrlFrom c x i l →
    (∀ u ∈ l, u.repr < β) → l.length ≤ Gc c x i β
  | [], _, _, _, _, _, _ => by simp
  | u :: l, c, x, i, β, hl, hb => by
    have huβ : u.repr < β := hb u (by simp)
    have hβ0 : β ≠ 0 := (lt_of_le_of_lt zero_le huβ).ne'
    have hhead := hl.1 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hhead
    obtain ⟨htl, hlt⟩ := ctrlFrom_tail hl
    have hle : u.repr ≤ (predTm (x + i / c) β).repr :=
      (predTm_spec (pos_iff_ne_zero.2 hβ0) _).2.2.2 u hhead.1 hhead.2 huβ
    have IH := ctrlFrom_le_Gc l c x (i + 1) (predTm (x + i / c) β).repr htl
      (fun w hw => (hlt w hw).trans_le hle)
    rw [Gc_pos hβ0, List.length_cons]
    omega

theorem greedyC_props (c x : ℕ) : ∀ (β : Ordinal.{0}) (i : ℕ),
    (greedyC c x i β).length = Gc c x i β ∧ (∀ u ∈ greedyC c x i β, u.repr < β) ∧
      CtrlFrom c x i (greedyC c x i β) := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β IH =>
    intro i
    by_cases hβ : β = 0
    · subst hβ
      rw [greedyC_zero, Gc_zero]
      exact ⟨rfl, by simp, fun j hj => by simp at hj, fun j k _ hk => by simp at hk⟩
    · have hs := predTm_spec (pos_iff_ne_zero.2 hβ) (x + i / c)
      obtain ⟨hlen, hlt, h1, h2⟩ := IH _ hs.2.2.1 (i + 1)
      rw [greedyC_pos hβ, Gc_pos hβ]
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

/-- **`Gc c x 0 β` is exactly the maximal length of a slope-`1/c` controlled descent below `β`.** -/
theorem Gc_eq_max (c x : ℕ) (β : Ordinal.{0}) :
    (∃ l, CtrlDescC c x l ∧ (∀ u ∈ l, u.repr < β) ∧ l.length = Gc c x 0 β) ∧
      ∀ l, CtrlDescC c x l → (∀ u ∈ l, u.repr < β) → l.length ≤ Gc c x 0 β := by
  obtain ⟨h1, h2, h3⟩ := greedyC_props c x β 0
  exact ⟨⟨_, ctrlFrom_zero.1 h3, h2, h1⟩,
    fun l hl hb => ctrlFrom_le_Gc l c x 0 β (ctrlFrom_zero.2 hl) hb⟩

/-- **`K + 1` labels**: `TREE_{K+1}` (weak form, offset `x`) is at least `Gc 7 x 0 β` for every
`β ≤ f_{K+1}(0)`, through the code `E2` at one vertex per norm unit. -/
theorem TREEk_ge_Gc (K x : ℕ) {β : Ordinal.{0}} (hβ : β ≤ levelBase (K + 1) 0) :
    ∃ seq : List (T (Fin (K + 1))), BadWL x seq ∧ seq.length = Gc 7 x 0 β := by
  obtain ⟨⟨l, hl, hb, hlen⟩, -⟩ := Gc_eq_max 7 x β
  obtain ⟨seq, hbad, hs⟩ := TREEk_ge_ctrlDescC2 K 7 x l hl (fun u hu => (hb u hu).trans_le hβ)
  exact ⟨seq, hbad, hs.trans hlen⟩

/-- **One label at offset `x`**: every controlled descent of slope `1/c` below the small Veblen
ordinal gives a bad sequence for the weak `tree` function at `x` of the same length, through the
code `E2` relabelled to `Unit`. -/
theorem tree_ge_ctrlDescC2 (c x : ℕ) (l : List VT) (hl : CtrlDescC c x l)
    (hK : ∀ u ∈ l, u.repr < levelBase 1 0) :
    ∃ seq : List (T Unit), BadW x seq ∧ seq.length = l.length := by
  obtain ⟨seq, hbad, hlen⟩ := TREEk_ge_ctrlDescC2 0 c x l hl hK
  refine ⟨seq.map (T.map fun _ => ()), ⟨fun i hi => ?_, fun i j hj hij => ?_⟩, by simpa⟩
  · rw [List.getElem_map, size_map]
    exact hbad.size_le i (by simpa using hi)
  · rw [List.getElem_map, List.getElem_map]
    exact not_emb_map _ (fun _ => (0 : Fin 1)) (fun x => (Fin.fin_one_eq_zero x).symm)
      (hbad.no_emb i j (by simpa using hj) hij)

/-- **One label**: `tree(x) ≥ Gc 7 x 0 β` for every `β ≤ ϑ(Ω^ω)` (the small Veblen ordinal). -/
theorem tree_ge_Gc (x : ℕ) {β : Ordinal.{0}} (hβ : β ≤ levelBase 1 0) :
    ∃ seq : List (T Unit), BadW x seq ∧ seq.length = Gc 7 x 0 β := by
  obtain ⟨⟨l, hl, hb, hlen⟩, -⟩ := Gc_eq_max 7 x β
  obtain ⟨seq, hbad, hs⟩ := tree_ge_ctrlDescC2 7 x l hl (fun u hu => (hb u hu).trans_le hβ)
  exact ⟨seq, hbad, hs.trans hlen⟩

end

end TreeLean
