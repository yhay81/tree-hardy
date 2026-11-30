import TreeLean.C.StarPrefix
import TreeLean.C.ConstantOffset
import TreeLean.C.CanonicalShiftSmall

/-! # The full-budget star passes Hardy input `3N+3`

The first four terms cannot all remain above the cap for the star with one
fewer leaf. The 28-tree opening replaces the first three terms and leaves
enough budget for the existing one-label code. -/

namespace TreeLean.C.OneLabel
open VT Ordinal

theorem arity_source {s t : T Unit} {d : ℕ} (h : T.Emb s t) :
    ArityLE d t → ArityLE d s := by
  induction h with
  | sub hm _ ih =>
    rintro ⟨_, _, _, hc⟩
    exact ih (hc _ hm)
  | root a ss ts f hf _ ih =>
    rintro ⟨_, _, ht, hc⟩
    apply ArityLE.node
    · have hw := Fintype.card_le_of_injective f hf
      simp at hw
      omega
    · intro c hm
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
      exact ih i (hc _ (List.get_mem _ _))

/-- The only three ordinal values in the top window at the initial budget. -/
private theorem top_three {k : ℕ} (hk : 5 ≤ k) {u : VT} (hu : NF u)
    (hS : u.repr < levelBase 1 0) (hs : ts u ≤ 3*(k+4)) (hh : (cap k).repr ≤ u.repr) :
    u.repr = (cap k).repr ∨ u.repr = (cap k).repr + 1 ∨ u.repr = (cap (k+1)).repr := by
  obtain ⟨e, r, hn, _, hv, ht⟩ := cap_window k u hu hS hh (by omega)
  rcases e with _ | e
  · simp only [Nat.add_zero] at hv ht
    rcases GapOne.zero_or_one_of_norm_le_three hn (by omega) with rfl | rfl
    · exact .inl (by simpa only [repr_zero, add_zero] using hv)
    · exact .inr (.inl (by simpa only [repr_one1] using hv))
  · obtain rfl : e = 0 := by omega
    obtain rfl := zero_of_norm_zero hn (by omega)
    exact .inr (.inr (by simpa only [repr_zero, add_zero] using hv))

/-- Clock increments start only at index seven. Four strictly decreasing
terms in the initial window would need four different members of a triple. -/
private theorem below_after_three {k : ℕ} (hk : 5 ≤ k) {j : ℕ}
    (hj : j < (FiniteLabel.gdesc 0 (k+1)).length) (h3 : 3 ≤ j) :
    (FiniteLabel.gdesc 0 (k+1))[j].repr < (cap k).repr := by
  classical
  let l := FiniteLabel.gdesc 0 (k+1)
  have hc := FiniteLabel.gdesc_ctrl 0 (k+1)
  have hs : ∀ u ∈ l, u.repr < levelBase 1 0 :=
    (greedyC_props 7 (3*(k+4)) (levelBase 1 0) 0).2.1
  by_contra! hh
  let vals : Finset Ordinal.{0} := {(cap k).repr, (cap k).repr + 1, (cap (k+1)).repr}
  have hi (i : Fin 4) : i.val < l.length := lt_of_le_of_lt (by omega) hj
  let v (i : Fin 4) := l[i.val]'(hi i)
  have hmem (i : Fin 4) : (v i).repr ∈ vals := by
    have hh' : (cap k).repr ≤ (v i).repr := by
      by_cases he : i.val = j
      · simpa only [v, l, he] using hh
      · exact hh.trans (hc.2 i.val j (by omega) hj).le
    obtain ⟨hn, hw⟩ := hc.1 i.val (hi i)
    have hw' : ts (v i) ≤ 3*(k+4) := by
      simp only [Nat.zero_add, Nat.div_eq_of_lt (show i.val < 7 by omega), Nat.add_zero] at hw
      exact hw
    obtain ht := top_three hk hn (hs _ (List.getElem_mem (hi i))) hw' hh'
    simpa only [vals, Finset.mem_insert, Finset.mem_singleton] using ht
  let f (i : Fin 4) : vals := ⟨(v i).repr, hmem i⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have heq : (v a).repr = (v b).repr := congrArg Subtype.val hab
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact ((hc.2 a.val b.val h (hi b)).ne heq.symm).elim
    · exact Fin.ext h
    · exact ((hc.2 b.val a.val h (hi a)).ne heq).elim
  have hcard := Fintype.card_le_of_injective f hinj
  have hmax : vals.card ≤ 3 := by
    apply (Finset.card_insert_le ..).trans
    have h := Finset.card_insert_le ((cap k).repr + 1) ({(cap (k+1)).repr} : Finset Ordinal.{0})
    simp only [Finset.card_singleton] at h
    omega
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  omega

/-- Splice a high-degree opening onto a coded greedy tail. The first `b`
terms may be discarded once the descent is below the cap. The opening has to
pay for these discarded indices as well as the code's initial vertex budget. -/
theorem extend_high_degree_prefix {N k d b : ℕ} (hk : 2 ≤ k) {P : List (T Unit)}
    (hpre : BadW N P) (hdeg : ∀ s ∈ P, ¬ ArityLE (k+1) s)
    (hbudget : b+d+18 ≤ N+P.length)
    (hcut : ∀ j (hj : j < (FiniteLabel.gdesc 0 d).length), b ≤ j →
      (FiniteLabel.gdesc 0 d)[j].repr < (cap k).repr) :
    ∃ ys, BadW N (P ++ ys) ∧ ys.length = svoLength (3*(d+3)) - b := by
  let l := FiniteLabel.gdesc 0 d
  let enc := fun u => T.map (fun _ => ()) (E4 0 u)
  let ys := (l.drop b).map enc
  have horig := FiniteLabel.badW_gdesc_E4 d
  have htail : BadWL (N+P.length) ys := by
    constructor
    · intro i hi
      have hilen : i < l.length-b := by simpa [ys] using hi
      have hi' : b+i < l.length := by omega
      have hs := horig.size_le (b+i) (by simpa using hi')
      simp only [List.getElem_map] at hs
      simp only [ys, List.getElem_map, List.getElem_drop]
      change (enc l[b+i]).size ≤ b+i+1+(d+18) at hs
      omega
    · intro i j hj hij
      have hjlen : j < l.length-b := by simpa [ys] using hj
      have hj' : b+j < l.length := by omega
      have he := horig.no_emb (b+i) (b+j) (by simpa using hj') (by omega)
      simpa only [ys, List.getElem_map, List.getElem_drop, enc, l] using he
  have hcross (s) (hs : s ∈ P) (t) (ht : t ∈ ys) : ¬ T.Emb s t := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hu
    have hjlen : j < l.length-b := by simpa using hj
    have hidx : b+j < l.length := by omega
    rw [List.getElem_drop] at he
    have hlow : u.repr < (cap k).repr := he ▸ hcut _ hidx (by omega)
    have hnf : NF u := he ▸ ((FiniteLabel.gdesc_ctrl 0 d).1 (b+j) hidx).1
    have hn : ¬ T.Emb (star (k+2)) (enc u) := by
      rw [← map_E4_cap (by omega : 2 ≤ k)]
      apply not_emb_map _ (fun _ => (0 : Fin 1)) (fun x => (Fin.fin_one_eq_zero x).symm)
      exact fun e => hlow.not_ge (E4_reflect 0 (cap_nf k) hnf (cap_lt_svo k)
        (hlow.trans (cap_lt_svo k)) e)
    exact fun e => hdeg s hs (arity_source e ((avoids_star_iff (k+1) _).1 hn))
  have hcat := OrdinaryDiagonal.append_badWL (xs := P) ⟨hpre.size_le, hpre.no_emb⟩ htail hcross
  refine ⟨ys, ⟨hcat.size_le, hcat.no_emb⟩, ?_⟩
  have hg : l.length = svoLength (3*(d+3)) := (greedyC_props 7 (3*(d+3)) (levelBase 1 0) 0).1
  simp [ys, hg]

/-- For any fixed cap gap, one uniform number of initial moves suffices to
splice the greedy tail, provided the opening keeps the prescribed degree and
covers the vertex budget. Both constants are independent of the arity. -/
theorem uniform_high_degree_extension (e : ℕ) : ∃ b k₀ : ℕ, ∀ k ≥ k₀,
    ∀ N (P : List (T Unit)), BadW N P → (∀ t ∈ P, ¬ ArityLE (k+1) t) →
      b+(k+e)+18 ≤ N+P.length →
      ∃ ys, BadW N (P ++ ys) ∧ ys.length = svoLength (3*(k+e+3)) - b := by
  obtain ⟨b, hcut⟩ := uniform_cap_cutoff (3*(e+4))
  refine ⟨b, 3*(e+4)+b+1, ?_⟩
  intro k hk N P hp ha hbudget
  apply extend_high_degree_prefix (by omega : 2 ≤ k) hp ha hbudget
  intro j hj hbj
  have hc := FiniteLabel.gdesc_ctrl 0 (k+e)
  have eqn : 3*(k-1)+3*(e+4) = (0+3)*(k+e+3) := by omega
  rw [← eqn] at hc
  have hs : ∀ u ∈ FiniteLabel.gdesc 0 (k+e), u.repr < levelBase 1 0 :=
    (greedyC_props 7 (3*(k+e+3)) (levelBase 1 0) 0).2.1
  simpa only [show k-1+1 = k by omega] using
    hcut (k-1) (by omega) hc hs j hj hbj

/-- The opening spends all `N+1` vertices on the first star. Including
the opening, the sequence exceeds the Hardy comparison by at least 25 moves. -/
theorem full_star_above_three {N : ℕ} (hN : 8 ≤ N) :
    ∃ xs, BadW N (star N :: xs) ∧ svoLength (3*N+3) + 25 ≤ xs.length + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k+3 := ⟨N-3, by omega⟩
  have hk : 5 ≤ k := by omega
  obtain ⟨pre, hpre, hlen, hdeg⟩ := StarPrefix.exists_opening (k-1)
  rw [show k-1+4 = k+3 by omega] at hpre hdeg
  rw [show k-1+2 = k+1 by omega] at hdeg
  let P := star (k+3) :: pre
  have hp : P.length = 28 := hlen
  obtain ⟨ys, hcat, hy⟩ := extend_high_degree_prefix (d := k+1) (b := 3)
    (by omega : 2 ≤ k) (P := P) hpre hdeg (by omega) (fun _ hj h3 => below_after_three hk hj h3)
  refine ⟨pre ++ ys, hcat, ?_⟩
  rw [show 3*(k+1+3) = 3*(k+3)+3 by omega] at hy
  simp only [List.length_append]
  omega

/-- Every Hardy input reaching the unrestricted maximum is at least `3N+4`. -/
theorem input_lower_of_full_star {N m y : ℕ} (hN : 8 ≤ N) (hm : IsWeakTree N m)
    (hy : m ≤ svoLength y) : 3*N+4 ≤ y := by
  obtain ⟨xs, hb, hl⟩ := full_star_above_three hN
  have hmax := hm.2 _ hb
  simp only [List.length_cons] at hmax
  by_contra! h
  have hu : svoLength y ≤ svoLength (3*N+3) := Gc_mono_x 7 0 (by omega) _
  omega

/-- For the full-budget star the bound holds on the original degree-limited problem too. -/
theorem boundedLength_lower_of_full_star {N : ℕ} (hN : 8 ≤ N) :
    svoLength (3*N+3) + 24 ≤ boundedLength (N-1) (N+1) := by
  obtain ⟨xs, hb, hl⟩ := full_star_above_three hN
  have h := star_first_max (d := N-1) (N := N) (by omega)
  have he : N-1+1 = N := by omega
  rw [he] at h
  have hu : xs.length+1 ≤ boundedLength (N-1) (N+1)+1 := h.2 ⟨xs, hb, rfl⟩
  omega

end TreeLean.C.OneLabel
