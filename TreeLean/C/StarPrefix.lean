import TreeLean.C.StarFirst

/-! # A uniform opening for the full star

Each tree in the opening has all its non-leaf vertices on a single path.
A letter `a` on that path contributes `a` leaves beside the next child.
The two large degrees can be increased together without changing the
comparisons of the words. -/

namespace TreeLean.C.OneLabel.StarPrefix

private def leaf : T Unit := T.leaf ()

private def spine : List ℕ → T Unit
  | [] => leaf
  | a :: as => .node () (spine as :: List.replicate a leaf)

private def fits : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => fits (a :: as) bs || (decide (a ≤ b) && fits as bs)
termination_by structural _ bs => bs

private theorem nil_of_emb_leaf {as : List ℕ} (he : T.Emb (spine as) leaf) : as = [] := by
  cases as with
  | nil => rfl
  | cons a as =>
    cases he with
    | sub hm _ => simp at hm
    | root _ _ _ f _ _ => exact (f ⟨0, by simp⟩).elim0

private theorem fits_of_emb : ∀ as bs, T.Emb (spine as) (spine bs) → fits as bs = true
  | [], bs, _ => by rw [fits]
  | a :: as, [], he => by cases nil_of_emb_leaf he
  | a :: as, b :: bs, he => by
    rw [fits, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    cases he with
    | sub hm e =>
      rcases List.mem_cons.1 hm with rfl | h
      · exact .inl (fits_of_emb _ _ e)
      · cases List.eq_of_mem_replicate h
        cases nil_of_emb_leaf e
    | root _ _ _ f hf e =>
      have hc := Fintype.card_le_of_injective f hf
      have hab : a ≤ b := by simpa using hc
      refine .inr ⟨hab, ?_⟩
      let i : Fin (spine as :: List.replicate a leaf).length := ⟨0, by simp⟩
      have em : T.Emb (spine as) ((spine bs :: List.replicate b leaf).get (f i)) := e i
      have hm := List.get_mem (spine bs :: List.replicate b leaf) (f i)
      rcases List.mem_cons.mp hm with h | h
      · rw [h] at em
        exact fits_of_emb _ _ em
      · rw [List.eq_of_mem_replicate h] at em
        rw [nil_of_emb_leaf em, fits]
termination_by _ bs _ => bs.length

private theorem spine_size (as : List ℕ) : (spine as).size = 1 + as.sum + as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hs := size_star a
    change 1 + T.sizeL (List.replicate a leaf) = a+1 at hs
    simp only [spine, T.size, T.sizeL, List.sum_cons, List.length_cons]
    omega

private theorem letter_lt_of_arity {d : ℕ} : ∀ {as : List ℕ}, ArityLE d (spine as) →
    ∀ a ∈ as, a < d
  | b :: bs, h, a, ha => by
    cases h with
    | node _ _ hw hc =>
      rcases List.mem_cons.mp ha with rfl | hm
      · simp at hw; omega
      · exact letter_lt_of_arity (hc _ (List.mem_cons_self ..)) a hm
  | [], _, _, h => by cases h

private def inflate (n a : ℕ) := if 2 ≤ a then a+n else a

private theorem inflate_le (n a b : ℕ) : inflate n a ≤ inflate n b ↔ a ≤ b := by
  unfold inflate
  split_ifs <;> omega

private theorem fits_inflate (n : ℕ) : ∀ as bs,
    fits (as.map (inflate n)) (bs.map (inflate n)) = fits as bs
  | [], bs => by simp only [List.map_nil, fits]
  | a :: as, [] => by simp only [List.map_nil, List.map_cons, fits]
  | a :: as, b :: bs => by
    simp only [List.map_cons, fits, inflate_le]
    rw [← List.map_cons, fits_inflate n (a :: as) bs, fits_inflate n as bs]
termination_by _ bs => bs.length

private theorem sum_inflate (n : ℕ) (as : List ℕ) :
    (as.map (inflate n)).sum = as.sum + n * as.countP (fun a => decide (2 ≤ a)) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    by_cases ha : 2 ≤ a <;> simp [inflate, ha, ih, Nat.mul_succ] <;> omega

/-- A unary stem above the large vertex and a unary arm below it. -/
private def broom (stem arm : ℕ) := List.replicate stem 0 ++ [2] ++ List.replicate arm 0

private def words : List (List ℕ) :=
  [[3], [1,2], broom 3 0] ++
    ((List.range 3).reverse.map (broom 2)) ++
    ((List.range 7).reverse.map (broom 1)) ++
    ((List.range 15).reverse.map (broom 0))

private theorem checked_words :
    words.length = 28 ∧ words.Pairwise (fun a b => fits a b = false) ∧
    (∀ i : Fin words.length, (words.get i).sum + (words.get i).length ≤ 4+i.val ∧
      (words.get i).countP (fun a => decide (2 ≤ a)) = 1 ∧ ∃ a ∈ words.get i, 2 ≤ a) := by
  decide

private def opening (n : ℕ) := words.map fun w => spine (w.map (inflate n))

private theorem opening_bad (n : ℕ) : BadW (n+4) (opening n) := by
  obtain ⟨_, hp, hc⟩ := checked_words
  constructor
  · intro i hi
    have hi' : i < words.length := by simpa [opening] using hi
    obtain ⟨hs, he, _⟩ := hc ⟨i, hi'⟩
    simp only [opening, List.getElem_map, spine_size, sum_inflate, List.length_map]
    change words[i].countP _ = 1 at he
    rw [he, Nat.mul_one]
    change words[i].sum + words[i].length ≤ 4+i at hs
    omega
  · intro i j hj hij he
    have hj' : j < words.length := by simpa [opening] using hj
    simp only [opening, List.getElem_map] at he
    have h := fits_of_emb _ _ he
    rw [fits_inflate] at h
    rw [List.pairwise_iff_getElem.mp hp i j (hij.trans hj') hj' hij] at h
    contradiction

/-- Every member of this legal opening has a vertex of degree at least `n+3`. -/
theorem exists_opening (n : ℕ) :
    ∃ xs, BadW (n+4) (star (n+4) :: xs) ∧ xs.length+1 = 28 ∧
      ∀ t ∈ star (n+4) :: xs, ¬ ArityLE (n+2) t := by
  have he : (opening n).head? = some (star (n+4)) := by
    change some (.node () (leaf :: List.replicate (3+n) leaf) : T Unit) = some (star (n+4))
    simp [star, leaf, show n+4 = (3+n)+1 by omega, List.replicate_succ]
  obtain ⟨xs, hx⟩ := List.head?_eq_some_iff.mp he
  refine ⟨xs, hx ▸ opening_bad n, ?_, ?_⟩
  · have hs : (opening n).length = 28 := by simpa [opening] using checked_words.1
    simpa [hx] using hs
  · intro t ht hb
    rw [← hx] at ht
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hw
    obtain ⟨a, ha, h2⟩ := (checked_words.2.2 i).2.2
    have hh := letter_lt_of_arity hb _ (List.mem_map_of_mem (f := inflate n) ha)
    simp [inflate, h2] at hh
    omega

end TreeLean.C.OneLabel.StarPrefix
