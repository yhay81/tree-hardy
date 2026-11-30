import TreeLean.Proof.OrdinaryCanonUpper

/-! # Reaching affordable normal forms in the canonical hierarchy -/

namespace TreeLean.OrdinaryDiagonal

/-- At arguments at least two, iterating an inflationary function is monotone in the count. -/
theorem canonical_iter_mono {f : ℕ → ℕ} (hf : ∀ x, 2 ≤ x → x+1 ≤ f x)
    {x : ℕ} (hx : 2 ≤ x) : Monotone (fun i : ℕ => f^[i] x) := by
  have hbase (i : ℕ) : x ≤ f^[i] x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have := hf _ (hx.trans ih)
      omega
  apply monotone_nat_of_le_succ
  intro i
  rw [Function.iterate_succ_apply']
  exact (Nat.le_succ _).trans (hf _ (hx.trans (hbase i)))

/-- A target affordable at every intervening limit is available during the
canonical recursion. Successors give at least one iteration. -/
theorem canonical_access_interval (s : VT) (hs : NF s) (x : ℕ) (hx : 2 ≤ x)
    (t : VT) (ht : NF t) (hle : s.repr ≤ t.repr)
    (room : ∀ u : VT, NF u → s.repr < u.repr → u.repr ≤ t.repr → ts s ≤ ts u + x) :
    fghS canFS s x ≤ fghS canFS t x := by
  rcases hle.eq_or_lt with he | hlt
  · rw [NF_unique hs ht he]
  have hp := zero_le.trans_lt hlt
  have hz : t.isZ = false := by
    by_contra! h
    rw [NF_isZ ht (by simpa using h), repr_zero] at hp
    exact hp.false
  cases hsucc : t.lastS.isOne with
  | false =>
    obtain ⟨hv, _, hvt, hmax⟩ := canFS_spec hp x
    rw [fghS_lim canFS hz hsucc x hvt]
    exact canonical_access_interval s hs x hx _ hv (hmax s hs (room t ht hlt le_rfl) hlt)
      (fun u hu he hb => room u hu he (hb.trans hvt.le))
  | true =>
    have hv := NF_predT ht hsucc
    have htarget : s.repr ≤ t.predT.repr := by
      rw [(succ_struct 0 t hsucc).2.2.2] at hlt
      exact Order.lt_add_one_iff.mp hlt
    have hi := canonical_access_interval s hs x hx _ hv htarget
      (fun u hu he hb => room u hu he (hb.trans (predT_lt hsucc).le))
    rw [fghS_succ canFS hz hsucc x]
    exact hi.trans (by
      simpa only [Function.iterate_one] using
        (canonical_iter_mono (canonical_infl _ hv) hx (show 1 ≤ x by omega)))
termination_by t.repr
decreasing_by all_goals first | exact hvt | exact predT_lt hsucc

/-- A global affordability bound works in every interval. -/
theorem canonical_access (s : VT) (hs : NF s) (x : ℕ) (hx : 2 ≤ x)
    (room : ∀ u : VT, NF u → s.repr < u.repr → ts s ≤ ts u + x)
    (t : VT) (ht : NF t) (hle : s.repr ≤ t.repr) : fghS canFS s x ≤ fghS canFS t x :=
  canonical_access_interval s hs x hx t ht hle (fun u hu he _ => room u hu he)

/-- The canonical hierarchy is monotone in its numerical input from two on.
At a limit every intervening index above the old maximum exceeded its norm budget. -/
theorem canonical_input_mono (t : VT) (ht : NF t) {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    fghS canFS t x ≤ fghS canFS t y := by
  by_cases hz : t.isZ = true
  · rw [fghS_zero canFS hz]; omega
  have hz' : t.isZ = false := by simpa using hz
  cases h : t.lastS.isOne with
  | false =>
    have hp := NF_repr_pos ht (by rintro rfl; contradiction)
    obtain ⟨ha,haN,haT,hmax⟩ := canFS_spec hp x
    obtain ⟨hb,_,hbT,_⟩ := canFS_spec hp y
    rw [fghS_lim canFS hz' h x haT, fghS_lim canFS hz' h y hbT]
    apply (canonical_input_mono _ ha hx hxy).trans
    apply canonical_access_interval _ ha y (hx.trans hxy) _ hb (canFS_mono hp hxy)
    intro u hu hstrict hub
    by_contra! hw
    exact hstrict.not_ge (hmax u hu (by omega) (hub.trans_lt hbT))
  | true =>
    let f := fghS canFS t.predT
    have hn := NF_predT ht h
    have hinc := canonical_iter_mono (canonical_infl _ hn) hx
    have hiter (i : ℕ) : f^[i] x ≤ f^[i] y := by
      induction i with
      | zero => exact hxy
      | succ i ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact canonical_input_mono _ hn (hx.trans (hinc (Nat.zero_le i))) ih
    rw [fghS_succ canFS hz' h x, fghS_succ canFS hz' h y]
    exact (hiter x).trans (canonical_iter_mono (canonical_infl _ hn) (hx.trans hxy) hxy)
termination_by t.repr
decreasing_by all_goals first | exact haT | exact predT_lt h

end TreeLean.OrdinaryDiagonal
