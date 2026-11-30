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

theorem normalForm (S : ResidualState R sz s p) : HasForm (o S.name) (formBudget p.constructors) :=
  name_hasForm _ _ S.weight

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

/-- Uniform for `|z| ≤ n` and `|u| ≤ m`. Both inputs are vertex counts. -/
def twoNorm (n m : ℕ) := formBudget (((firstBudget n).next m).constructors)

mutual
  private theorem encode_map {L M : Type} (f : L → M) :
      ∀ t : T L, encode (T.map f t) = encode t
    | .node _ cs => by rw [T.map,encode,encode,encodeForest_map f cs]
  private theorem encodeForest_map {L M : Type} (f : L → M) :
      ∀ cs : List (T L), encodeForest (T.mapL f cs) = encodeForest cs
    | [] => rfl
    | t :: cs => by rw [T.mapL,encodeForest,encodeForest,encode_map f t,encodeForest_map f cs]
end

/-- The first forbidden tree supplies a residual state with a bounded name and image size. -/
theorem initial (z : T Unit) (n : ℕ) (hn : z.size ≤ n) :
    ∃ S : ResidualState T.Emb T.size [z] (firstBudget n), S.name = residual z := by
  let f := T.map (fun _ : Unit => (0 : Fin 1))
  obtain ⟨e,hs,hm,hr⟩ := firstResidual_small (f z)
  have hy : residual (f z) = residual z := by unfold residual; rw [show encode (f z) = encode z from encode_map _ _]
  rw [hy] at hm hr
  have avoid (t : T Unit) (ht : Avoids T.Emb [z] t) : ¬ T.Emb (f z) (f t) :=
    not_emb_map _ (fun _ => ()) (fun _ => rfl) (ht _ (by simp))
  refine ⟨{ name := residual z, embed := e ∘ f, weight := ?_, image := ?_, member := ?_, reflect := ?_ }, rfl⟩
  · exact (residual_size z).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · intro t
    have h := hs (f t)
    simp only [f,size_map] at h
    exact Nat.le_of_add_right_le h
  · intro t ht; exact hm _ (avoid t ht)
  · intro v w hv hw h
    have rel := emb_map (fun _ : Fin 1 => ()) (hr _ _ (avoid v hv) (avoid w hw) h)
    simpa only [f,map_map_eq (fun _ : Unit => (0 : Fin 1)) (fun _ => ()) (fun _ => rfl)] using rel

/-- The second receiving order, with its exact ordinal in normal form. The same
state is the input to `ResidualState.advance` for the third forbidden tree. -/
theorem two_residual (z u : T Unit) (hzu : ¬ T.Emb z u) (n m : ℕ) (hn : z.size ≤ n) (hm : u.size ≤ m) :
    ∃ S : ResidualState T.Emb T.size [z,u] ((firstBudget n).next m),
      HasForm (o S.name) (twoNorm n m) ∧ o S.name < o (residual z) := by
  obtain ⟨S,hs⟩ := initial z n hn
  obtain ⟨S',h'⟩ := S.advance u (by simpa [Avoids] using hzu) m hm
  exact ⟨S',S'.normalForm,hs ▸ h'⟩

/-- The norm estimate also covers a pair that is not a bad prefix, including repeated
trees. On a bad extension the receiving ordinal strictly decreases. -/
theorem two_residual_all (z u : T Unit) (n m : ℕ) (hn : z.size ≤ n) (hm : u.size ≤ m) :
    ∃ S : ResidualState T.Emb T.size [z,u] ((firstBudget n).next m),
      HasForm (o S.name) (twoNorm n m) ∧ o S.name ≤ o (residual z) ∧
      (¬ T.Emb z u → o S.name < o (residual z)) := by
  classical
  by_cases hzu : ¬ T.Emb z u
  · obtain ⟨S,hf,h⟩ := two_residual z u hzu n m hn hm
    exact ⟨S,hf,h.le,fun _ => h⟩
  · obtain ⟨A,hA⟩ := initial z n hn
    have hp : 0 < u.size := by cases u; simp [T.size]
    let S : ResidualState T.Emb T.size [z,u] ((firstBudget n).next m) :=
      { name := A.name
        embed := A.embed
        weight := A.weight.trans (base_le_stepBudget _ _ (show 0 < 16*m by omega))
        image := fun x => (A.image x).trans (Nat.mul_le_mul_right _ (by decide : 16 ≤ 8*16))
        member := fun x hx => A.member x (avoids_snoc.1 hx).1
        reflect := fun x y hx hy => A.reflect x y (avoids_snoc.1 hx).1 (avoids_snoc.1 hy).1 }
    exact ⟨S,S.normalForm,(congrArg o hA).le,fun h => (hzu h).elim⟩

/-- A strict majorant, still below the previous singleton rank, for the same receiving order. -/
theorem two_strict_bound (z u : T Unit) (hzu : ¬ T.Emb z u) (n m : ℕ) (hn : z.size ≤ n) (hm : u.size ≤ m) :
    ∃ S : ResidualState T.Emb T.size [z,u] ((firstBudget n).next m),
      ∃ b : VT, NF b ∧ ts b ≤ twoNorm n m + 2 ∧ o S.name < b.repr ∧ b.repr < (cap z.size).repr := by
  obtain ⟨S,hform,hlt⟩ := two_residual z u hzu n m hn hm
  obtain ⟨b,hb,hv,hbnd⟩ := hform.succ
  refine ⟨S,b,hb,hbnd,?_,?_⟩
  · rw [hv]; exact Order.lt_add_one_iff.2 le_rfl
  · rw [hv]; exact (Order.add_one_le_of_lt hlt).trans_lt (residual_lt_size_cap z)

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

namespace OneLabel

/-- Tail length with an upper bound for the initial size and ordinal. -/
theorem tail_length (z : T Unit) (n : ℕ) (hz : z.size ≤ n) (xs : List (T Unit)) (limits : ℕ → ℕ)
    (hb : BadR T.Emb (z :: xs)) (hn : ∀ j (hj : j < xs.length), xs[j].size ≤ limits j)
    (β : Ordinal.{0}) (hβ : o (residual z) ≤ β) :
    xs.length ≤ Gf (fun j => formBudget (budgets (firstBudget n) limits (j+1)).constructors) 0 β := by
  obtain ⟨S,hs⟩ := initial z n hz
  obtain ⟨ha,ht⟩ := badR_cons.1 hb
  obtain ⟨l,hl,hc,hbelow⟩ := controlled_tail (firstBudget n) limits xs 0 S ht
    (fun x hx => by simpa [Avoids] using ha x hx) (by simpa using hn)
  rw [← hl]
  exact ctrlF_le_Gf l _ _ _ hc fun b hm => (hbelow b hm).trans_le (by simpa only [hs] using hβ)

/-- A uniform upper bound for the weak tree function under its original linear
vertex control. The numerical control in the ordinal yardstick is deliberately coarse. -/
theorem weak_tree_length (N : ℕ) (trees : List (T Unit)) (hb : BadW N trees) :
    trees.length ≤ 1 + Gf (fun j => formBudget
      (budgets (firstBudget (N+1)) (fun i => N+i+2) (j+1)).constructors) 0 (cap (N+1)).repr := by
  cases trees with
  | nil => simp
  | cons z xs =>
    have hz : z.size ≤ N+1 := by
      have h := hb.size_le 0 (by simp)
      change z.size ≤ 0+1+N at h; omega
    have ht := tail_length z (N+1) hz xs (fun i => N+i+2) (fun i j hij hj => hb.no_emb i j hj hij)
      (fun j hj => by
        have h := hb.size_le (j+1) (by simp; omega)
        change xs[j].size ≤ j+1+1+N at h; omega)
      _ (residual_lt_size_bound z (N+1) hz).le
    simp only [List.length_cons]; omega

end OneLabel
end TreeLean.C
