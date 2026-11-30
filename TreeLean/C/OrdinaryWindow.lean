import TreeLean.Proof.OrdinaryLimit
import TreeLean.C.FiniteDescentBound

/-!
# The first normal forms that reach a new level

Writing a principal at level `k+1` costs at least `2*(k+2)`. Below
`3*(k+2)` every normal form reaching that level has exactly one high
principal, with no preceding arguments, and a lower remainder.
-/

namespace TreeLean.OrdinaryDiagonal
open Ordinal

private theorem high_principal {k l : ℕ} {A : List VT} {u : VT} (ht : NF (.phi l A u))
    (h : levelBase (k+1) 0 ≤ (VT.phi l A u).repr)
    (hw : ts (.phi l A u) < 3*(k+2)) : k+1 ≤ l ∧ A = [] := by
  have hn := (NF_phi_iff ..).mp ht
  rw [ts_phi] at hw
  have hl : k < l := by
    by_contra! hl
    apply h.not_gt
    apply repr_lt_of_levOK k _ ht
    apply (levOK_phi_iff ..).mpr
    refine ⟨hl, ?_, levOK_of_repr_lt k _ hn.2.1
      (repr_lt_level_of_small (k+1) hn.2.1 (by nlinarith))⟩
    intro a ha
    have hs : ts a ≤ (A.map ts).sum := le_sum_of_mem (List.mem_map_of_mem ha)
    exact levOK_of_repr_lt k _ (hn.1 a ha).1
      (repr_lt_level_of_small (k+1) (hn.1 a ha).1 (by nlinarith))
  refine ⟨hl, ?_⟩
  cases A with
  | nil => rfl
  | cons a as =>
    simp only [List.length_cons] at hw
    nlinarith

/-- In this window the excess level, last argument, and remainder use only
the norm left after paying for one occurrence of the threshold level. -/
theorem level_window (k : ℕ) (t : VT) (ht : NF t) (h : levelBase (k+1) 0 ≤ t.repr)
    (hw : ts t < 3*(k+2)) :
    ∃ d u r, NF u ∧ NF r ∧ u.repr < levelBase (k+1) 0 ∧ r.repr < levelBase (k+1) 0 ∧
      t.repr = levelBase (k+1+d) u.repr + r.repr ∧
      ts t = 2*(k+2) + 2*d + 2*ts u + ts r := by
  have principal (l : ℕ) (A : List VT) (u r : VT) (hp : NF (.phi l A u)) (hr : NF r)
      (hh : levelBase (k+1) 0 ≤ (VT.phi l A u).repr)
      (hw' : ts (.phi l A u) + ts r < 3*(k+2)) :
      ∃ d, NF u ∧ NF r ∧ u.repr < levelBase (k+1) 0 ∧ r.repr < levelBase (k+1) 0 ∧
        (VT.phi l A u).repr + r.repr = levelBase (k+1+d) u.repr + r.repr ∧
        ts (.phi l A u) + ts r = 2*(k+2) + 2*d + 2*ts u + ts r := by
    obtain ⟨hl, rfl⟩ := high_principal hp hh (by omega)
    have hu := ((NF_phi_iff ..).mp hp).2.1
    have hw'' : ts (.phi l [] u) = 2*(1+l+ts u) := by simp [ts_phi]
    rw [hw''] at hw'
    refine ⟨l-(k+1), hu, hr, repr_lt_level_of_small (k+1) hu (by omega),
      repr_lt_level_of_small (k+1) hr (by omega), ?_, ?_⟩
    · simp [repr_phi, Phi, show k+1+(l-(k+1)) = l by omega]
    · rw [hw'']; omega
  cases t with
  | zero =>
    rw [repr_zero] at h
    exact False.elim ((nf_levelBase (k+1)).2.not_ge h)
  | phi l A u =>
    obtain ⟨d, hd⟩ := principal l A u .zero ht NF_zero h (by simpa [ts] using hw)
    exact ⟨d, u, .zero, by simpa only [repr_zero, show ts VT.zero = 0 by rw [ts], add_zero] using hd⟩
  | add p r =>
    obtain ⟨hp, hpn, hr, _, _⟩ := (NF_add_iff ..).mp ht
    have hh : levelBase (k+1) 0 ≤ p.repr := by
      by_contra! hl
      apply h.not_gt
      obtain ⟨z, hz⟩ := levelBase_opow (k+1) 0
      rw [hz] at hl ⊢
      exact repr_lt_of_lead ht (by simp) hl
    cases p with
    | phi l A u =>
      obtain ⟨d, hd⟩ := principal l A u r hpn hr hh (by rwa [ts_add] at hw)
      exact ⟨d, u, r, by simpa only [repr_add, ts_add] using hd⟩
    | _ => cases hp

private abbrev Key := ℕ ×ₗ (Ordinal.{0} ×ₗ Ordinal.{0})

private def key (d : ℕ) (u r : Ordinal.{0}) : Key := toLex (d, toLex (u,r))

private noncomputable def evalKey (k : ℕ) (p : Key) : Ordinal.{0} :=
  levelBase (k+1+(ofLex p).1) (ofLex (ofLex p).2).1 + (ofLex (ofLex p).2).2

private theorem eval_lt {k : ℕ} {x y : Key} (hu : (ofLex (ofLex x).2).1 < levelBase (k+1) 0)
    (hr : (ofLex (ofLex x).2).2 < levelBase (k+1) 0) (h : x < y) : evalKey k x < evalKey k y := by
  obtain ⟨⟨d, ⟨u, r⟩⟩, rfl⟩ := toLex.surjective x
  obtain ⟨⟨e, ⟨v, s⟩⟩, rfl⟩ := toLex.surjective y
  change u < levelBase (k+1) 0 at hu
  change r < levelBase (k+1) 0 at hr
  have hbase : levelBase (k+1) 0 ≤ levelBase (k+1+e) v :=
    (levelBase_zero_le (by omega)).trans ((nf_levelBase _).1.strictMono.monotone zero_le)
  have add_lt (hmain : levelBase (k+1+d) u < levelBase (k+1+e) v) :
      evalKey k (key d u r) < evalKey k (key e v s) := by
    apply lt_of_lt_of_le _ (le_add_right le_rfl)
    change levelBase (k+1+d) u + r < levelBase (k+1+e) v
    have htail := hr.trans_le hbase
    obtain ⟨z, hz⟩ := levelBase_opow (k+1+e) v
    rw [hz] at hmain htail ⊢
    exact isPrincipal_add_omega0_opow z hmain htail
  obtain hd | ⟨he, hs⟩ := Prod.Lex.toLex_lt_toLex.mp h
  · apply add_lt
    change d < e at hd
    have hfix : levelBase (k+1+d) (levelBase (k+1+e) v) = levelBase (k+1+e) v :=
      lift_fix_of_lt (by omega) v 0
    exact ((nf_levelBase _).1.strictMono (hu.trans_le hbase)).trans_eq hfix
  · change d = e at he
    subst e
    rcases Prod.Lex.toLex_lt_toLex.mp hs with huv | ⟨huv, hrs⟩
    · exact add_lt ((nf_levelBase _).1.strictMono huv)
    · change u = v at huv
      subst v
      exact (add_lt_add_iff_left _).mpr hrs

noncomputable section
open Classical

private def candidates (b : ℕ) : Finset Key :=
  let terms := (finite_NF_ts b).toFinset
  ((Finset.range (b+1)) ×ˢ (terms ×ˢ terms)).image (fun p => key p.1 p.2.1.repr p.2.2.repr)

private theorem mem_candidates {b d : ℕ} {u r : VT} (hd : d ≤ b)
    (hu : NF u) (hun : ts u ≤ b) (hr : NF r) (hrn : ts r ≤ b) :
    key d u.repr r.repr ∈ candidates b := by
  apply Finset.mem_image.mpr
  refine ⟨(d,u,r), ?_, rfl⟩
  simpa [Finset.mem_product] using
    (And.intro hd (And.intro (And.intro hu hun) (And.intro hr hrn)))

private theorem key_bound (C : ℕ) : ∃ M, ∀ n (f : Fin n → Key), StrictAnti f →
    (∀ i, f i ∈ candidates (C+i.val)) → n ≤ M := by
  obtain ⟨M, hM⟩ := TreeLean.C.finite_descent_family_bound (wellFounded_lt (α := Key))
    (fun j => candidates (C+j))
  exact ⟨M, fun n f hf hm => hM n f (fun _ _ h => hf h) hm⟩

/-- A bound on the number of initial terms at or above the threshold level,
depending only on the spare norm. -/
def highPrefixBound (C : ℕ) := (key_bound C).choose

theorem below_after_high_prefix {k C : ℕ} (hroom : C + highPrefixBound C ≤ k+1)
    {l : List VT} (hc : CtrlFrom 7 (2*(k+2)+C) 0 l) (hl : highPrefixBound C < l.length) :
    l[highPrefixBound C].repr < levelBase (k+1) 0 := by
  let B := highPrefixBound C
  let t (j : Fin (B+1)) := l[j.val]'(by dsimp [B] at *; omega)
  by_contra! hhigh
  have ht (j : Fin (B+1)) : levelBase (k+1) 0 ≤ (t j).repr := by
    by_cases he : j.val = B
    · simpa only [t, he, B] using hhigh
    · exact hhigh.trans (hc.2 j.val B (by omega) hl).le
  have hnorm (j : Fin (B+1)) : ts (t j) ≤ 2*(k+2)+C+j.val/7 := by
    simpa only [t, zero_add] using (hc.1 j.val (by dsimp [B] at *; omega)).2
  have hw (j : Fin (B+1)) := level_window k (t j)
    (hc.1 j.val (by dsimp [B] at *; omega)).1 (ht j) (by
      have := hnorm j
      have : j.val ≤ highPrefixBound C := Nat.le_of_lt_succ j.isLt
      omega)
  choose d u r hu hr hulo hrlo hv hs using hw
  let f (j : Fin (B+1)) := key (d j) (u j).repr (r j).repr
  have hsize (j : Fin (B+1)) : 2*d j + 2*ts (u j) + ts (r j) ≤ C+j.val/7 := by
    have := hnorm j; rw [hs j] at this; omega
  have hd : StrictAnti f := by
    intro i j hij
    have hlt : evalKey k (f j) < evalKey k (f i) := by
      change levelBase (k+1+d j) (u j).repr + (r j).repr <
        levelBase (k+1+d i) (u i).repr + (r i).repr
      rw [← hv j, ← hv i]
      exact hc.2 i.val j.val hij (by dsimp [B] at *; omega)
    by_contra! he
    rcases he.lt_or_eq with he | he
    · exact hlt.asymm (eval_lt (x := f i) (y := f j) (hulo i) (hrlo i) he)
    · exact hlt.ne (congrArg (evalKey k) he.symm)
  have hlen := (key_bound C).choose_spec (B+1) f hd
    (fun j => mem_candidates (by have := hsize j; omega) (hu j) (by have := hsize j; omega)
      (hr j) (by have := hsize j; omega))
  change B+1 ≤ B at hlen
  omega

/-- A fixed excess over twice the level index buys only a uniformly bounded
prefix before descent goes below that level. Its remaining length is a
descent at the finite level with a uniformly increased initial allowance. -/
theorem limitLength_fixed_window (C : ℕ) : ∃ b, ∀ k ≥ b,
    limitLength (2*k+C) ≤ b + Gc 7 (2*k+C+b) 0 (levelBase k 0) := by
  let B := highPrefixBound C
  let b := C+B+1
  refine ⟨b, ?_⟩
  intro k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by dsimp [b] at hk; omega : k ≠ 0)
  let x := 2*(k+1)+C
  obtain ⟨l, hc, _, hl⟩ := Gc_witness 7 x 0 limitOrdinal
  change Gc 7 x 0 limitOrdinal ≤ b + Gc 7 (x+b) 0 (levelBase (k+1) 0)
  rw [← hl]
  by_cases hB : B < l.length
  · have hlow := below_after_high_prefix (k := k) (C := C) (by dsimp [b] at hk; omega)
      (ctrlFrom_mono_x (show x ≤ 2*(k+2)+C by dsimp [x]; omega) hc) hB
    have suffix : CtrlFrom 7 (x+b) 0 (l.drop B) := by
      constructor
      · intro j hj
        have hidx : B+j < l.length := by simp only [List.length_drop] at hj; omega
        obtain ⟨hn, hs⟩ := hc.1 (B+j) hidx
        simp only [List.getElem_drop, zero_add] at *
        exact ⟨hn, by dsimp [b]; omega⟩
      · intro i j hij hj
        simp only [List.getElem_drop]
        exact hc.2 (B+i) (B+j) (by omega) (by simp only [List.length_drop] at hj; omega)
    have hs := ctrlFrom_le_Gc (l.drop B) 7 (x+b) 0 (levelBase (k+1) 0) suffix (by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
      rw [List.getElem_drop]
      cases j with
      | zero => simpa [B] using hlow
      | succ j =>
        have hidx : B+(j+1) < l.length := by simp only [List.length_drop] at hj; omega
        exact (hc.2 B _ (by omega) hidx).trans hlow)
    simp only [List.length_drop] at hs
    dsimp [b] at *; omega
  · dsimp [b]; omega

end
end TreeLean.OrdinaryDiagonal
