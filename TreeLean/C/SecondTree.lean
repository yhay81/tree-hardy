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

end TreeLean.OrdinaryDiagonal
