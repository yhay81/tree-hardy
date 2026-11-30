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

/-! ## Comparing by value or by natural value -/

theorem repr_lt_iff_wv {s t : VT} (hs : NF s) (ht : NF t) : s.repr < t.repr ↔ wv s < wv t := by
  constructor
  · exact wv_strictMono_NF hs ht
  · intro h
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with hc | hc
    · exact absurd (wv_strictMono_NF ht hs hc) (not_lt.2 h.le)
    · rw [NF_unique ht hs hc] at h; exact lt_irrefl _ h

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

theorem ex_ofList : ∀ L : List VT, ex (ofList L) = (L.map ex).flatten
  | [] => by simp [ofList, ex_zero]
  | [p] => by simp [ofList]
  | p :: q :: rest => by
    rw [ofList_cons_cons, ex_add, ex_ofList (q :: rest)]; simp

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

theorem wv_nsum {a b : VT} (ha : NF a) (hb : NF b) : wv (nsum a b) = S (ex a ++ ex b) := by
  rw [wv, nsum, ex_ofList, (summands_spec a ha).2.2.1, (summands_spec b hb).2.2.1]
  apply S_congr
  rw [← List.flatten_append, ← List.map_append]
  exact ((sortR_perm _).map ex).flatten

theorem nsum_lt_left {a a' b : VT} (ha : NF a) (ha' : NF a') (hb : NF b)
    (h : a'.repr < a.repr) : (nsum a' b).repr < (nsum a b).repr := by
  rw [repr_lt_iff_wv (NF_nsum ha' hb) (NF_nsum ha hb), wv_nsum ha' hb, wv_nsum ha hb,
    S_append_comm, S_append_comm (ex a)]
  exact S_append_lt ((repr_lt_iff_wv ha' ha).1 h) _

theorem nsum_lt_right {a b b' : VT} (ha : NF a) (hb : NF b) (hb' : NF b')
    (h : b'.repr < b.repr) : (nsum a b').repr < (nsum a b).repr := by
  rw [repr_lt_iff_wv (NF_nsum ha hb') (NF_nsum ha hb), wv_nsum ha hb', wv_nsum ha hb]
  exact S_append_lt ((repr_lt_iff_wv hb' hb).1 h) _

/-! ## Disjoint sums -/

/-- The quasi-order on a disjoint sum. -/
def sumLe {X Y : Type} (leX : X → X → Prop) (leY : Y → Y → Prop) : X ⊕ Y → X ⊕ Y → Prop
  | .inl a, .inl b => leX a b
  | .inr a, .inr b => leY a b
  | _, _ => False

def sumNrm {X Y : Type} (nX : X → ℕ) (nY : Y → ℕ) : X ⊕ Y → ℕ
  | .inl a => nX a
  | .inr b => nY b

def lefts {X Y : Type} (σ : List (X ⊕ Y)) : List X := σ.filterMap fun z => z.getLeft?
def rights {X Y : Type} (σ : List (X ⊕ Y)) : List Y := σ.filterMap fun z => z.getRight?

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

theorem lefts_cons_inl {X Y : Type} (a : X) (l : List (X ⊕ Y)) :
    lefts (.inl a :: l) = a :: lefts l := rfl
theorem lefts_cons_inr {X Y : Type} (b : Y) (l : List (X ⊕ Y)) :
    lefts (.inr b :: l) = lefts l := rfl
theorem rights_cons_inl {X Y : Type} (a : X) (l : List (X ⊕ Y)) :
    rights (.inl a :: l) = rights l := rfl
theorem rights_cons_inr {X Y : Type} (b : Y) (l : List (X ⊕ Y)) :
    rights (.inr b :: l) = b :: rights l := rfl

theorem mem_lefts {X Y : Type} {l : List (X ⊕ Y)} {a : X} : a ∈ lefts l ↔ .inl a ∈ l := by
  simp [lefts]

theorem mem_rights {X Y : Type} {l : List (X ⊕ Y)} {b : Y} : b ∈ rights l ↔ .inr b ∈ l := by
  simp [rights]

theorem badR_lefts {X Y : Type} {leX : X → X → Prop} {leY : Y → Y → Prop} :
    ∀ {σ : List (X ⊕ Y)}, BadR (sumLe leX leY) σ → BadR leX (lefts σ)
  | [], _ => badR_nil
  | .inl a :: l, h => by
    rw [badR_cons] at h
    rw [lefts_cons_inl, badR_cons]
    exact ⟨fun b hb => h.1 _ (mem_lefts.1 hb), badR_lefts h.2⟩
  | .inr b :: l, h => by
    rw [badR_cons] at h
    rw [lefts_cons_inr]; exact badR_lefts h.2

theorem badR_rights {X Y : Type} {leX : X → X → Prop} {leY : Y → Y → Prop} :
    ∀ {σ : List (X ⊕ Y)}, BadR (sumLe leX leY) σ → BadR leY (rights σ)
  | [], _ => badR_nil
  | .inl a :: l, h => by
    rw [badR_cons] at h
    rw [rights_cons_inl]; exact badR_rights h.2
  | .inr b :: l, h => by
    rw [badR_cons] at h
    rw [rights_cons_inr, badR_cons]
    exact ⟨fun c hc => h.1 _ (mem_rights.1 hc), badR_rights h.2⟩

theorem lefts_append {X Y : Type} (σ τ : List (X ⊕ Y)) :
    lefts (σ ++ τ) = lefts σ ++ lefts τ := by simp [lefts]
theorem rights_append {X Y : Type} (σ τ : List (X ⊕ Y)) :
    rights (σ ++ τ) = rights σ ++ rights τ := by simp [rights]

/-- **Reification of a disjoint sum**: the natural sum of the reifications of both sides. -/
def reifSum {X Y : Type} {leX : X → X → Prop} {leY : Y → Y → Prop} {nX : X → ℕ} {nY : Y → ℕ}
    {ψX ψY : ℕ → ℕ} (RX : Reif X leX nX ψX) (RY : Reif Y leY nY ψY) :
    Reif (X ⊕ Y) (sumLe leX leY) (sumNrm nX nY) (fun N => ψX N + ψY N) where
  r σ := nsum (RX.r (lefts σ)) (RY.r (rights σ))
  nf σ := NF_nsum (RX.nf _) (RY.nf _)
  dec σ z h := by
    cases z with
    | inl a =>
      rw [lefts_append, rights_append]
      simp only [lefts, rights, List.filterMap_cons, List.filterMap_nil, Sum.getLeft?_inl,
        Sum.getRight?_inl, List.append_nil]
      apply nsum_lt_left (RX.nf _) (RX.nf _) (RY.nf _)
      apply RX.dec
      have := badR_lefts h
      rwa [lefts_append] at this
    | inr b =>
      rw [lefts_append, rights_append]
      simp only [lefts, rights, List.filterMap_cons, List.filterMap_nil, Sum.getLeft?_inr,
        Sum.getRight?_inr, List.append_nil]
      apply nsum_lt_right (RX.nf _) (RY.nf _) (RY.nf _)
      apply RY.dec
      have := badR_rights h
      rwa [rights_append] at this
  norm σ N h := by
    rw [ts_nsum (RX.nf _) (RY.nf _)]
    have h1 := RX.norm (lefts σ) N (fun a ha => by
      have := h _ (mem_lefts.1 ha); simpa [sumNrm] using this)
    have h2 := RY.norm (rights σ) N (fun b hb => by
      have := h _ (mem_rights.1 hb); simpa [sumNrm] using this)
    omega

end

end TreeLean
