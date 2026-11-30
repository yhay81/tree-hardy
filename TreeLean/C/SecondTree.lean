import TreeLean.C.OrdinaryGrowth

/-! # The second tree of an ordinary bad sequence

After the mandatory singleton, every tree with at most two vertices is a singleton
or a chain. In a chain, equality of the two labels gives the two distinct cases.
The three branches below describe all attainable tail lengths exactly. -/

namespace TreeLean.OrdinaryDiagonal

/-- A bad sequence with a specified property of its second tree and at least
`m` further trees. All vertices use the original `k` labels. -/
def SecondBranch (k m : ℕ) (P : T (Fin k) → Prop) : Prop :=
  ∃ a t tail, P t ∧ Bad (T.leaf a :: t :: tail) ∧ m ≤ tail.length

def Singleton {L : Type} (t : T L) : Prop := ∃ a, t = T.leaf a

def SameChain {L : Type} (t : T L) : Prop := ∃ a, t = T.node a [T.leaf a]

def MixedChain {L : Type} (t : T L) : Prop := ∃ a b, a ≠ b ∧ t = T.node a [T.leaf b]

theorem second_shapes {L : Type} {t : T L} (h : t.size ≤ 2) :
    Singleton t ∨ SameChain t ∨ MixedChain t := by
  obtain ⟨a, cs⟩ := t
  cases cs with
  | nil => exact Or.inl ⟨a, rfl⟩
  | cons u rest =>
    have hu := T.size_pos u
    have hr : rest = [] := by
      cases rest with
      | nil => rfl
      | cons v vs =>
        have hv := T.size_pos v
        simp only [T.size, T.sizeL] at h
        omega
    subst rest
    obtain ⟨b, ds⟩ := u
    have hds : ds = [] := T.eq_nil_of_size_le_one (a := b) (by
      simp only [T.size, T.sizeL] at h ⊢; omega)
    subst ds
    by_cases hab : a = b
    · subst b; exact Or.inr (Or.inl ⟨a, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, b, hab, rfl⟩)

/-- An exact decomposition by the three possible second moves. -/
theorem treeNumber_second_branches (k m : ℕ) :
    m+2 ≤ treeNumber k ↔
      SecondBranch k m Singleton ∨ SecondBranch k m SameChain ∨ SecondBranch k m MixedChain := by
  constructor
  · intro h
    obtain ⟨xs, hb, hlen⟩ := (treeNumber_spec k).1
    obtain ⟨v, z, tail, rfl⟩ : ∃ v z tail, xs = v :: z :: tail := by
      cases xs with
      | nil => simp at hlen; omega
      | cons v vs =>
        cases vs with
        | nil => simp at hlen; omega
        | cons z tail => exact ⟨_, _, _, rfl⟩
    obtain ⟨a, cs⟩ := v
    obtain rfl := T.eq_nil_of_size_le_one (show (T.node a cs).size ≤ 1 from hb.size_le 0 (by simp))
    have hz : z.size ≤ 2 := hb.size_le 1 (by simp)
    have ht : m ≤ tail.length := by simp at hlen; omega
    rcases second_shapes hz with hs | hs | hs
    · exact Or.inl ⟨a, z, tail, hs, hb, ht⟩
    · exact Or.inr (Or.inl ⟨a, z, tail, hs, hb, ht⟩)
    · exact Or.inr (Or.inr ⟨a, z, tail, hs, hb, ht⟩)
  · have bound {P : T (Fin k) → Prop} (h : SecondBranch k m P) : m+2 ≤ treeNumber k := by
      obtain ⟨a, z, tail, _, hb, ht⟩ := h
      have hu := (treeNumber_spec k).2 _ hb
      simp only [List.length_cons] at hu
      omega
    rintro (h | h | h) <;> exact bound h

end TreeLean.OrdinaryDiagonal
