import TreeLean.C.QuantitativeStep

/-! # Exact normal-form ranks for successive residuals

A state keeps both the size of its receiving order and the cost of mapping a
fresh input into that order. The same update works at every bad extension.
-/
namespace TreeLean.C
open OneLabel Ordinal

/-- Bounds on the receiving name and on image vertices per original vertex. -/
structure Budget where
  constructors : ℕ
  factor : ℕ

def Budget.next (p : Budget) (m : ℕ) : Budget :=
  ⟨stepBudget p.constructors (p.factor*m), 8*p.factor⟩

def Avoids {X : Type} (R : X → X → Prop) (s : List X) (x : X) := ∀ y ∈ s, ¬ R y x

theorem avoids_snoc {X : Type} {R : X → X → Prop} {s : List X} {u x : X} :
    Avoids R (s ++ [u]) x ↔ Avoids R s x ∧ ¬ R u x := by
  constructor
  · intro h
    exact ⟨fun y hy => h y (by simp [hy]), h u (by simp)⟩
  · rintro ⟨h,hu⟩ y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h y hy
    · obtain rfl := List.mem_singleton.1 hy; exact hu

/-- An order-reflecting map on exactly the domain specified by a forbidden prefix. -/
structure ResidualState {X : Type} (R : X → X → Prop) (sz : X → ℕ) (s : List X) (p : Budget) where
  name : Nm
  embed : X → U
  weight : nameSize name ≤ p.constructors
  image : ∀ x, (embed x).size ≤ p.factor * sz x
  member : ∀ x, Avoids R s x → mem name (embed x)
  reflect : ∀ x y, Avoids R s x → Avoids R s y → le name (embed x) (embed y) → R x y

namespace ResidualState
variable {X : Type} {R : X → X → Prop} {sz : X → ℕ} {s : List X} {p : Budget}

/-- One update, including the invariant required to use it again. The input
size bound may be an upper estimate fixed before the actual input is known. -/
theorem advance_with (D : Nm → Nm → Prop) (rules : ResidualRules D) (S : ResidualState R sz s p) (u : X) (hu : Avoids R s u) (m : ℕ) (hm : sz u ≤ m) :
    ∃ S' : ResidualState R sz (s ++ [u]) (p.next m), o S'.name < o S.name ∧ D S'.name S.name := by
  have hsize := (S.image u).trans (Nat.mul_le_mul_left p.factor hm)
  obtain ⟨B,e,⟨hg,hD⟩,he,hw⟩ := quantitative_step_with D rules _ _ _ _ S.weight hsize (S.member u hu)
  have avoids (x : X) (hx : Avoids R (s ++ [u]) x) : ¬ le S.name (S.embed u) (S.embed x) :=
    fun h => (avoids_snoc.1 hx).2 (S.reflect u x hu (avoids_snoc.1 hx).1 h)
  refine ⟨{ name := B, embed := e ∘ S.embed, weight := hw, image := ?_,
            member := ?_, reflect := ?_ }, hg.lt,hD⟩
  · intro x
    have h := he (S.embed x)
    have hx := S.image x
    change (e (S.embed x)).size ≤ (8*p.factor) * sz x
    rw [Nat.mul_assoc]; omega
  · intro x hx
    exact hg.mem _ (S.member x (avoids_snoc.1 hx).1) (avoids x hx)
  · intro x y hx hy h
    exact S.reflect x y (avoids_snoc.1 hx).1 (avoids_snoc.1 hy).1 (hg.refl _ _
      (S.member x (avoids_snoc.1 hx).1) (avoids x hx) (S.member y (avoids_snoc.1 hy).1) (avoids y hy) h)

theorem advance (S : ResidualState R sz s p) (u : X) (hu : Avoids R s u) (m : ℕ) (hm : sz u ≤ m) :
    ∃ S' : ResidualState R sz (s ++ [u]) (p.next m), o S'.name < o S.name := by
  have rules : ResidualRules (fun _ _ => True) := ⟨by intros; trivial,by intros; trivial,by intros; trivial,by intros; trivial⟩
  obtain ⟨S',h,_⟩ := S.advance_with _ rules u hu m hm
  exact ⟨S',h⟩

end ResidualState

namespace OneLabel

/-- Cost of the first state on raw, one-label trees. -/
def firstBudget (n : ℕ) : Budget := ⟨2^(26*n-20),16⟩

end OneLabel

/-- Budgets along any prescribed sequence of vertex limits. -/
def budgets (p : Budget) (limits : ℕ → ℕ) : ℕ → Budget
  | 0 => p
  | i+1 => (budgets p limits i).next (limits i)

/-- Every bad tail gives a strictly decreasing sequence of exact residual
ordinals, with one uniform, numerical norm bound per position. -/
theorem controlled_tail_with {X : Type} {R : X → X → Prop} {sz : X → ℕ}
    (v : Nm → Ordinal.{0})
    (step : ∀ {s b} (S : ResidualState R sz s b) u, Avoids R s u → ∀ m, sz u ≤ m →
      ∃ S' : ResidualState R sz (s ++ [u]) (b.next m), v S'.name < v S.name)
    (form : ∀ b Y, nameSize Y ≤ b → HasForm (v Y) (formBudget b))
    (p : Budget) (limits : ℕ → ℕ) (xs : List X) :
    ∀ {s : List X} (i : ℕ) (S : ResidualState R sz s (budgets p limits i)),
    BadR R xs → (∀ x ∈ xs, Avoids R s x) →
    (∀ j (hj : j < xs.length), sz xs[j] ≤ limits (i+j)) →
    ∃ l : List VT, l.length = xs.length ∧
      CtrlF (fun j => formBudget (budgets p limits (j+1)).constructors) i l ∧
      ∀ b ∈ l, b.repr < v S.name := by
  induction xs with
  | nil => intro s i S _ _ _; exact ⟨[],rfl,by simp [CtrlF],by simp⟩
  | cons x xs ih =>
    intro s i S hb ha hn
    obtain ⟨hx,ht⟩ := badR_cons.1 hb
    obtain ⟨S',hS⟩ := step S x (ha _ (by simp)) (limits i) (by
      have hh := hn 0 (by simp)
      change sz x ≤ limits (i+0) at hh
      simpa using hh)
    obtain ⟨b,hf,hv,hbnd⟩ := form _ _ S'.weight
    obtain ⟨bs,hlen,hctrl,hbelow⟩ := ih (i+1) S' ht (fun y hy =>
      avoids_snoc.2 ⟨ha y (List.mem_cons_of_mem _ hy),hx y hy⟩) (fun j hj => by
        have hh := hn (j+1) (by simp; omega)
        change sz xs[j] ≤ limits (i+(j+1)) at hh
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh)
    refine ⟨b :: bs,by simp [hlen],⟨?_,?_⟩,?_⟩
    · intro j hj
      cases j with
      | zero => exact ⟨hf,by simpa [budgets] using hbnd⟩
      | succ j => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hctrl.1 j (by simpa using hj)
    · intro j k hjk hk
      cases k with
      | zero => omega
      | succ k =>
        cases j with
        | zero =>
          have hk' : k < bs.length := by simpa using hk
          change bs[k].repr < b.repr
          rw [hv]; exact hbelow _ (List.getElem_mem hk')
        | succ j => exact hctrl.2 j k (by omega) (by simpa using hk)
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hv ▸ hS
      · exact (hbelow _ ht).trans hS

theorem controlled_tail {X : Type} {R : X → X → Prop} {sz : X → ℕ}
    (p : Budget) (limits : ℕ → ℕ) (xs : List X) :
    ∀ {s : List X} (i : ℕ) (S : ResidualState R sz s (budgets p limits i)),
    BadR R xs → (∀ x ∈ xs, Avoids R s x) →
    (∀ j (hj : j < xs.length), sz xs[j] ≤ limits (i+j)) →
    ∃ l : List VT, l.length = xs.length ∧
      CtrlF (fun j => formBudget (budgets p limits (j+1)).constructors) i l ∧
      ∀ b ∈ l, b.repr < o S.name :=
  controlled_tail_with o (fun S u hu m hm => S.advance u hu m hm) name_hasForm p limits xs

end TreeLean.C
