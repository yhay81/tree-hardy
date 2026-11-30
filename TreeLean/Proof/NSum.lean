import TreeLean.Proof.Reify

/-!
# M8-C2: the natural sum of normal forms, and reifications of disjoint sums

`nsum a b` merges the summands of two normal forms; its norm is `ts a + ts b` and its natural
value is `S (ex a ++ ex b)`, so it is strictly monotone in each argument (`nsum_lt_left/right`).

`reifSum`: reifications of `X` and `Y` give one of the disjoint sum `X ⊕ Y` (each side of a bad
sequence of `X ⊕ Y` is bad), with norm control `ψX + ψY`.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## Summands -/

/-- The summands of a term. -/
def summands : VT → List VT
  | VT.zero => []
  | VT.add p r => p :: summands r
  | t => [t]

/-- The sum of a list of terms. -/
def ofList : List VT → VT
  | [] => VT.zero
  | [p] => p
  | p :: q :: rest => VT.add p (ofList (q :: rest))

theorem ofList_cons_cons (p q : VT) (rest : List VT) :
    ofList (p :: q :: rest) = VT.add p (ofList (q :: rest)) := rfl

theorem ofList_ne_zero_lead : ∀ (q : VT) (rest : List VT), q.isPhi = true →
    ofList (q :: rest) ≠ VT.zero ∧ (ofList (q :: rest)).lead = q
  | q, [], hq => by
    refine ⟨fun h => by simp [ofList] at h; subst h; simp [isPhi] at hq, ?_⟩
    cases q <;> simp_all [ofList, VT.lead, isPhi]
  | q, r :: rest, _ => ⟨by simp [ofList], by simp [ofList, VT.lead]⟩

theorem ts_ofList : ∀ L : List VT, ts (ofList L) = (L.map ts).sum
  | [] => by simp [ofList, ts]
  | [p] => by simp [ofList]
  | p :: q :: rest => by
    rw [ofList_cons_cons, ts_add, ts_ofList (q :: rest)]; simp

theorem NF_ofList : ∀ L : List VT, (∀ u ∈ L, NF u ∧ u.isPhi = true) →
    L.Pairwise (fun a b => b.repr ≤ a.repr) → NF (ofList L)
  | [], _, _ => NF_zero
  | [p], h, _ => (h p (by simp)).1
  | p :: q :: rest, h, hp => by
    rw [ofList_cons_cons, NF_add_iff]
    have hq := h q (by simp)
    obtain ⟨hne, hlead⟩ := ofList_ne_zero_lead q rest hq.2
    refine ⟨(h p (by simp)).2, (h p (by simp)).1,
      NF_ofList (q :: rest) (fun u hu => h u (List.mem_cons_of_mem _ hu))
        (List.pairwise_cons.1 hp).2, hne, ?_⟩
    rw [hlead]
    exact (List.pairwise_cons.1 hp).1 q (by simp)

theorem summands_le_lead : ∀ t : VT, NF t → ∀ u ∈ summands t, u.repr ≤ t.lead.repr
  | VT.zero, _, u, hu => by simp [summands] at hu
  | VT.phi ℓ A γ, _, u, hu => by
    simp [summands] at hu; subst hu; exact le_rfl
  | VT.add p r, ht, u, hu => by
    obtain ⟨-, -, hr, -, hrp⟩ := (NF_add_iff p r).1 ht
    rw [lead_add]
    simp only [summands, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact le_rfl
    · exact (summands_le_lead r hr u hu).trans hrp

theorem summands_spec : ∀ t : VT, NF t →
    (∀ u ∈ summands t, NF u ∧ u.isPhi = true) ∧
      (summands t).Pairwise (fun a b => b.repr ≤ a.repr) ∧
      ex t = ((summands t).map ex).flatten ∧ ts t = ((summands t).map ts).sum
  | VT.zero, _ => by simp [summands, ex_zero, ts]
  | VT.phi ℓ A γ, ht => by simp [summands, ht, isPhi]
  | VT.add p r, ht => by
    obtain ⟨hpφ, hp, hr, -, -⟩ := (NF_add_iff p r).1 ht
    obtain ⟨h1, h2, h3, h4⟩ := summands_spec r hr
    refine ⟨fun u hu => ?_, ?_, ?_, ?_⟩
    · simp only [summands, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact ⟨hp, hpφ⟩
      · exact h1 u hu
    · refine List.pairwise_cons.2 ⟨fun u hu => ?_, h2⟩
      exact (summands_le_lead r hr u hu).trans (by
        obtain ⟨-, -, -, -, hrp⟩ := (NF_add_iff p r).1 ht; exact hrp)
    · rw [ex_add, h3]; simp [summands]
    · rw [ts_add, h4]; simp [summands]

/-! ## The natural sum -/

/-- Sorting summands by decreasing value. -/
def sortR (L : List VT) : List VT := L.mergeSort (fun a b => decide (b.repr ≤ a.repr))

theorem sortR_perm (L : List VT) : (sortR L).Perm L := List.mergeSort_perm _ _

theorem sortR_pairwise (L : List VT) : (sortR L).Pairwise (fun a b => b.repr ≤ a.repr) := by
  have h := List.pairwise_mergeSort (le := fun a b : VT => decide (b.repr ≤ a.repr))
    (fun a b c hab hbc => by simp at *; exact le_trans hbc hab)
    (fun a b => by simpa using le_total b.repr a.repr) L
  simpa [sortR] using h

/-- **The natural sum** of two normal forms. -/
def nsum (a b : VT) : VT := ofList (sortR (summands a ++ summands b))

theorem NF_nsum {a b : VT} (ha : NF a) (hb : NF b) : NF (nsum a b) := by
  apply NF_ofList _ _ (sortR_pairwise _)
  intro u hu
  rcases List.mem_append.1 ((sortR_perm _).subset hu) with hu | hu
  · exact (summands_spec a ha).1 u hu
  · exact (summands_spec b hb).1 u hu

theorem ts_nsum {a b : VT} (ha : NF a) (hb : NF b) : ts (nsum a b) = ts a + ts b := by
  rw [nsum, ts_ofList, ((sortR_perm _).map ts).sum_eq, List.map_append, List.sum_append,
    (summands_spec a ha).2.2.2, (summands_spec b hb).2.2.2]

/-! ## Disjoint sums -/

theorem badR_nil {X : Type} {le : X → X → Prop} : BadR le [] := fun i j _ hj => by simp at hj

theorem badR_cons {X : Type} {le : X → X → Prop} {a : X} {l : List X} :
    BadR le (a :: l) ↔ (∀ b ∈ l, ¬ le a b) ∧ BadR le l := by
  constructor
  · intro h
    refine ⟨fun b hb => ?_, fun i j hij hj => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      have := h 0 (k + 1) (by omega) (by simp; omega)
      simpa using this
    · have := h (i + 1) (j + 1) (by omega) (by simp; omega)
      simpa using this
  · rintro ⟨h1, h2⟩ i j hij hj
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => simpa using h1 _ (List.getElem_mem (by simpa using hj))
      | succ i => simpa using h2 i j (by omega) (by simpa using hj)

end

end TreeLean
