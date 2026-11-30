import TreeLean.C.IteratedResidual

/-! # Maximum bad-sequence length from residuals and an ordinal coding

`limit i` is the size allowed at position `i`, starting at zero. The first
object opens a residual below an ordinal ceiling. Each further prohibition
strictly lowers its rank and yields a normal form of bounded size. In the
other direction a pointwise coding turns descending normal forms into bad
objects, with a specified cost in object size. Neither side assumes a
bound on the length of a sequence. -/

namespace TreeLean.C

variable {X : Type} {R : X → X → Prop} {size : X → ℕ}
  {limit upperControl : ℕ → ℕ} {ceiling : Ordinal.{0}}

/-- At tail index `i`, a state describes the objects avoiding prefix `s`.
The first rank may equal the ceiling. Only ranks produced by subsequent
steps must have a normal form within the corresponding budget. -/
structure ResidualPresentation (R : X → X → Prop) (size : X → ℕ)
    (limit upperControl : ℕ → ℕ) (ceiling : Ordinal.{0}) where
  State : List X → ℕ → Type
  rank : ∀ {s i}, State s i → Ordinal.{0}
  first : ∀ z, size z ≤ limit 0 → ∃ S : State [z] 0, rank S ≤ ceiling
  step : ∀ {s i} (S : State s i) (x : X), Avoids R s x → size x ≤ limit (i+1) →
    ∃ S' : State (s ++ [x]) (i+1), rank S' < rank S ∧ HasForm (rank S') (upperControl i)

/-- If residuals are described by a separate syntax, a single normalization
estimate converts a bound on expression size at each step into norm control. -/
def ResidualPresentation.ofNames {Name : Type} (value : Name → Ordinal.{0})
    (nameSize : Name → ℕ) (normBound nameBudget : ℕ → ℕ)
    (normalize : ∀ k a, nameSize a ≤ k → HasForm (value a) (normBound k))
    (State : List X → ℕ → Type) (name : ∀ {s i}, State s i → Name)
    (first : ∀ z, size z ≤ limit 0 → ∃ S : State [z] 0, value (name S) ≤ ceiling)
    (step : ∀ {s i} (S : State s i) (x : X), Avoids R s x → size x ≤ limit (i+1) →
      ∃ S' : State (s ++ [x]) (i+1),
        value (name S') < value (name S) ∧ nameSize (name S') ≤ nameBudget i) :
    ResidualPresentation R size limit (fun i => normBound (nameBudget i)) ceiling where
  State := State
  rank S := value (name S)
  first := first
  step S x hx hsize := by
    obtain ⟨S', hlt, hname⟩ := step S x hx hsize
    exact ⟨S', hlt, normalize _ _ hname⟩

/-- An embedding between codes reflects ordinal comparison. The cost applies
only to normal forms in the interval used for the lower bound. -/
structure OrdinalCoding (R : X → X → Prop) (size : X → ℕ) (α : Ordinal.{0}) (cost : ℕ → ℕ) where
  encode : VT → X
  size_le : ∀ t, NF t → t.repr < α → size (encode t) ≤ cost (ts t)
  reflect : ∀ {a b : VT}, NF a → NF b → a.repr < α → b.repr < α →
    R (encode a) (encode b) → a.repr ≤ b.repr

/-- A bad sequence satisfying the original size constraint at each position. -/
structure ControlledBad (R : X → X → Prop) (size : X → ℕ) (limit : ℕ → ℕ) (xs : List X) : Prop where
  bad : BadR R xs
  bounded : ∀ i (hi : i < xs.length), size xs[i] ≤ limit i

private theorem ResidualPresentation.tail_le (P : ResidualPresentation R size limit upperControl ceiling)
    (xs : List X) : ∀ {s i} (S : P.State s i) (β : Ordinal.{0}), P.rank S ≤ β →
    BadR R xs → (∀ x ∈ xs, Avoids R s x) →
    (∀ j (hj : j < xs.length), size xs[j] ≤ limit (i+1+j)) →
    xs.length ≤ Gf upperControl i β := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro s i S β hβ hb ha hn
    obtain ⟨hx, hxs⟩ := badR_cons.1 hb
    obtain ⟨S', hstep, t, hnf, hrepr, hnorm⟩ := P.step S x (ha _ (by simp))
      (hn 0 (by simp))
    have hlt : t.repr < β := hrepr ▸ hstep.trans_le hβ
    have hpos : 0 < β := zero_le.trans_lt hlt
    have hpred := (predTm_spec hpos (upperControl i)).2.2.2 t hnf hnorm hlt
    have ht := ih S' _ (hrepr ▸ hpred) hxs
      (fun y hy => avoids_snoc.2 ⟨ha y (List.mem_cons_of_mem _ hy), hx y hy⟩)
      (fun j hj => by
        rw [show i+1+1+j = i+1+(j+1) by omega]
        exact hn (j+1) (by simpa using hj))
    rw [Gf_pos hpos.ne', List.length_cons]
    omega

/-- Length upper bound, paying one position for the first forbidden object. -/
theorem ResidualPresentation.length_le (P : ResidualPresentation R size limit upperControl ceiling)
    {xs : List X} (h : ControlledBad R size limit xs) :
    xs.length ≤ 1 + Gf upperControl 0 ceiling := by
  cases xs with
  | nil => simp
  | cons z xs =>
    obtain ⟨S, hs⟩ := P.first z (h.bounded 0 (by simp))
    obtain ⟨hz, hb⟩ := badR_cons.1 h.bad
    have ht := P.tail_le xs S ceiling hs hb
      (fun x hx => by simpa [Avoids] using hz x hx)
      (fun j hj => by
        rw [show 0+1+j = j+1 by omega]
        exact h.bounded (j+1) (by simpa using hj))
    simpa [Nat.add_comm] using Nat.succ_le_succ ht

/-- Coding the greedy descent realizes the lower bound with exactly its length. -/
theorem OrdinalCoding.realize {α : Ordinal.{0}} {cost : ℕ → ℕ}
    (E : OrdinalCoding R size α cost) (lowerControl : ℕ → ℕ)
    (fits : ∀ i n, n ≤ lowerControl i → cost n ≤ limit i) :
    ∃ xs, ControlledBad R size limit xs ∧ xs.length = Gf lowerControl 0 α := by
  obtain ⟨⟨l, hl, hb, hlen⟩, _⟩ := Gf_eq_max lowerControl 0 α
  refine ⟨l.map E.encode, ⟨?_, ?_⟩, by simpa using hlen⟩
  · intro i j hij hj he
    have hj' : j < l.length := by simpa using hj
    have hi := hij.trans hj'
    simp only [List.getElem_map] at he
    exact (hl.2 i j hij hj').not_ge (E.reflect (hl.1 i hi).1 (hl.1 j hj').1
      (hb _ (List.getElem_mem hi)) (hb _ (List.getElem_mem hj')) he)
  · intro i hi
    have hi' : i < l.length := by simpa using hi
    rw [List.getElem_map]
    obtain ⟨hf, hn⟩ := hl.1 i hi'
    exact (E.size_le _ hf (hb _ (List.getElem_mem hi'))).trans
      (fits i _ (by simpa using hn))

/-- An attained maximum, between the two greedy ordinal lengths determined
by the local residual and coding bounds. No finiteness of `X`, monotonicity
of the controls, or a priori existence of a maximum is required. -/
theorem max_bad_length_of_residuals_and_coding
    (P : ResidualPresentation R size limit upperControl ceiling)
    {α : Ordinal.{0}} {cost : ℕ → ℕ} (E : OrdinalCoding R size α cost)
    (lowerControl : ℕ → ℕ) (fits : ∀ i n, n ≤ lowerControl i → cost n ≤ limit i) :
    ∃ m, IsGreatest {n | ∃ xs, ControlledBad R size limit xs ∧ xs.length = n} m ∧
      Gf lowerControl 0 α ≤ m ∧ m ≤ 1 + Gf upperControl 0 ceiling := by
  classical
  let attained := fun n => ∃ xs, ControlledBad R size limit xs ∧ xs.length = n
  let bound := 1 + Gf upperControl 0 ceiling
  obtain ⟨xs, hxs, hlen⟩ := E.realize lowerControl fits
  have witness : attained (Gf lowerControl 0 α) := ⟨xs, hxs, hlen⟩
  have le_bound : ∀ {n}, attained n → n ≤ bound := by
    rintro n ⟨ys, hys, rfl⟩
    exact P.length_le hys
  refine ⟨Nat.findGreatest attained bound, ⟨Nat.findGreatest_spec (le_bound witness) witness, ?_⟩,
    Nat.le_findGreatest (le_bound witness) witness, Nat.findGreatest_le _⟩
  exact fun _ h => Nat.le_findGreatest (le_bound h) h

/-- The general control specializes to the usual fixed-slope comparison. -/
theorem Gf_slope_eq_Gc (c x i : ℕ) (β : Ordinal.{0}) :
    Gf (fun j => x + j/c) i β = Gc c x i β := by
  by_cases h : β = 0
  · simp [h, Gf_zero, Gc_zero]
  · rw [Gf_pos h, Gc_pos h, Gf_slope_eq_Gc c x (i+1) (predTm (x+i/c) β).repr]
termination_by β
decreasing_by exact (predTm_spec (pos_iff_ne_zero.2 h) _).2.2.1

end TreeLean.C
