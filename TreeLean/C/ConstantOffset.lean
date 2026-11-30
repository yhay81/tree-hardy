import TreeLean.C.CapWindow
import TreeLean.Check.FinVeblenNF

/-! # The fixed-offset obstruction for the residual upper bound

A descent with very little norm left after writing a cap can spend only a
bounded number of steps at or above that cap. The bound depends on the spare
norm and is uniform in the arity. Below the cap the residual control can
replay the entire descent, including a replacement for those initial steps. -/

namespace TreeLean.C.OneLabel
open Ordinal

noncomputable section

theorem family_le_Gf {n : ℕ} {a : Fin n → Ordinal.{0}} {φ : ℕ → ℕ} {β : Ordinal.{0}}
    (hf : ∀ j, HasForm (a j) (φ j)) (hd : StrictAnti a) (hb : ∀ j, a j < β) :
    n ≤ Gf φ 0 β := by
  choose f hnf heq hn using hf
  have hc : CtrlF φ 0 (List.ofFn f) := by
    refine ⟨fun j hj => ?_,fun j k hjk hk => ?_⟩
    · have hj' : j < n := by simpa using hj
      simpa only [List.getElem_ofFn,zero_add] using And.intro (hnf ⟨j,hj'⟩) (hn ⟨j,hj'⟩)
    · simp only [List.getElem_ofFn, heq]
      exact hd (show (⟨j,by simpa using hjk.trans hk⟩ : Fin n) < ⟨k,by simpa using hk⟩ from hjk)
  have h := ctrlF_le_Gf _ _ _ _ hc (by
    intro t ht
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    rw [heq]; exact hb j)
  simpa using h

private theorem shifted_tail (d : ℕ) {r : VT} (hr : NF r) (hs : r.repr < levelBase 1 0) :
    HasForm (levelBase 1 0 * d + r.repr) (4*d+ts r) := by
  let f : ℕ → VT := fun j => (pre tSVO)^[j] r
  have aux (j : ℕ) : NF (f j) ∧ (f j).lead.repr ≤ tSVO.repr ∧
      (f j).repr = levelBase 1 0 * j + r.repr ∧ ts (f j) = 4*j + ts r := by
    induction j with
    | zero => simpa [f,repr_tSVO] using And.intro hr ((lead_le r).trans hs.le)
    | succ j ih =>
      have eqf : f (j+1) = pre tSVO (f j) := Function.iterate_succ_apply' _ _ _
      rw [eqf]
      refine ⟨NF_pre NF_tSVO rfl ih.1 ih.2.1,lead_pre_le _ _,?_,?_⟩
      · rw [repr_pre,repr_tSVO,ih.2.2.1,← add_assoc,← mul_one_add]
        congr 2
        norm_cast
        omega
      · rw [ts_pre,ih.2.2.2,show ts tSVO = 4 by simp [tSVO,ts_phi,ts]]; omega
  exact ⟨f d,(aux d).1,(aux d).2.2.1,(aux d).2.2.2.le⟩

private theorem shifted_block_lt {d e : ℕ} (h : d < e) {R r s : Ordinal.{0}} (hr : r < R) :
    R*d+r < R*e+s := calc
  R*d+r < R*d+R := (add_lt_add_iff_left _).2 hr
  _ = R*(d+1 : ℕ) := by rw [Nat.cast_add_one, mul_add_one]
  _ ≤ R*e := mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.succ_le_of_lt h)) zero_le
  _ ≤ _ := le_add_right le_rfl

private theorem cap_block_lt {k d e : ℕ} (h : d < e) {r s : Ordinal.{0}}
    (hr : r < (cap k).repr) :
    (cap (k+d)).repr+r < (cap (k+e)).repr+s := by
  have hm : StrictMono (fun n => (cap n).repr) := strictMono_nat_of_lt_succ cap_lt_next
  have ha : (cap (k+d)).repr < (cap (k+e)).repr := hm (show k+d < k+e by omega)
  have hb := hr.trans_le (hm.monotone (show k ≤ k+e by omega))
  apply lt_of_lt_of_le _ (le_add_right le_rfl)
  rw [← cap_fix (k+e)] at ha hb ⊢
  exact isPrincipal_add_omega0_opow _ ha hb

/-- Maximum length used to bound the initial segment above the cap. The
ordinal counts the excess arity first, and the tail of the term second. -/
private def prefixBound (C : ℕ) :=
  Gf (fun j => 4*(C+j+1)) 0 (levelBase 1 0 * ω)

/-- At this fixed index every sufficiently large arity has already fallen
below its starting cap, for every descent allowed by the yardstick. -/
private theorem below_after_prefix {C N : ℕ} (hN : C + prefixBound C ≤ N)
    {l : List VT} (hc : CtrlFrom 7 (3*N+C) 0 l) (hs : ∀ t ∈ l, t.repr < levelBase 1 0)
    (hl : prefixBound C < l.length) : l[prefixBound C].repr < (cap (N+1)).repr := by
  let B := prefixBound C
  let t (j : Fin (B+1)) := l[j.val]'(by dsimp [B] at *; omega)
  by_contra! hhigh
  have hall (j : Fin (B+1)) : (cap (N+1)).repr ≤ (t j).repr := by
    by_cases he : j.val = B
    · simpa only [t,he,B] using hhigh
    · exact hhigh.trans (hc.2 j.val B (by omega) hl).le
  have hw (j : Fin (B+1)) := by
    have hj : j.val < l.length := by dsimp [B] at *; omega
    have ⟨hn,ht⟩ := hc.1 j.val hj
    exact cap_window (N+1) (t j) hn (hs _ (List.getElem_mem hj)) (hall j) (by
      dsimp only [t]
      have : j.val ≤ prefixBound C := Nat.le_of_lt_succ j.isLt
      omega)
  choose d r hnf hr hrepr hnorm using hw
  let a (j : Fin (B+1)) := levelBase 1 0 * d j + (r j).repr
  have hform (j : Fin (B+1)) : HasForm (a j) (4*(C+j+1)) := by
    obtain ⟨v,hv,he,hvsize⟩ := shifted_tail (d j) (hnf j) ((hr j).trans (cap_lt_svo _))
    refine ⟨v,hv,he,hvsize.trans ?_⟩
    have hsiz := (hc.1 j.val (show j.val < l.length by dsimp [B] at *; omega)).2
    change ts (t j) ≤ 3*N+C+(0+j.val)/7 at hsiz
    rw [hnorm j] at hsiz
    omega
  have hdesc : StrictAnti a := by
    intro i j hij
    have hlt := hc.2 i.val j.val hij (show j.val < l.length by dsimp [B] at *; omega)
    change (t j).repr < (t i).repr at hlt
    rw [hrepr j,hrepr i] at hlt
    rcases lt_trichotomy (d j) (d i) with h | h | h
    · exact shifted_block_lt h ((hr j).trans (cap_lt_svo _))
    · dsimp only [a]
      rw [h] at hlt ⊢
      exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).1 hlt)
    · exact (hlt.asymm (cap_block_lt h (hr i))).elim
  have hbelow (j : Fin (B+1)) : a j < levelBase 1 0 * ω := by
    have hb := (hr j).trans (cap_lt_svo _)
    calc
      a j < levelBase 1 0 * ((d j+1 : ℕ) : Ordinal) + 0 := shifted_block_lt (Nat.lt_succ_self _) hb
      _ ≤ _ := by rw [add_zero]; exact mul_le_mul_of_nonneg_left (natCast_lt_omega0 _).le zero_le
  have hbad : B+1 ≤ B := family_le_Gf hform hdesc hbelow
  omega

/-- For fixed spare norm the cutoff index is independent of arity. -/
theorem uniform_cap_cutoff (C : ℕ) : ∃ B : ℕ, ∀ n ≥ C+B,
    ∀ {l : List VT}, CtrlFrom 7 (3*n+C) 0 l → (∀ t ∈ l, t.repr < levelBase 1 0) →
    ∀ j (hj : j < l.length), B ≤ j → l[j].repr < (cap (n+1)).repr := by
  refine ⟨prefixBound C, ?_⟩
  intro n hn l hc hs j hj hB
  have h := below_after_prefix hn hc hs (hB.trans_lt hj)
  rcases hB.eq_or_lt with rfl | hlt
  · exact h
  · exact (hc.2 _ _ hlt hj).trans h

theorem hasForm_add_nat {α : Ordinal.{0}} {b : ℕ} (hf : HasForm α b) (n : ℕ) :
    HasForm (α+n) (b+2*n) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc, Nat.mul_succ, ← Nat.add_assoc]
    exact ih.succ

private theorem add_nat_lt_cap {α : Ordinal.{0}} {k : ℕ} (h : α < (cap k).repr) (n : ℕ) :
    α+n < (cap k).repr := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact succ_lt_fix (cap_fix _) ih

/-- Even the linear part of the residual control covers the replacement prefix. -/
theorem weakControl_floor (N i : ℕ) : 8*(N+i+2) ≤ weakControl N i := by
  have hf (j : ℕ) : 8 ≤ (weakBudget N j).factor := by
    induction j with
    | zero => change 8 ≤ 16; decide
    | succ j ih => change 8 ≤ 8 * (weakBudget N j).factor; omega
  have hd (K h : ℕ) : h ≤ stepBudget K h := by
    cases h with
    | zero => exact Nat.zero_le _
    | succ h =>
      rw [stepBudget]
      have hm := Nat.mul_le_mul_left ((K+h+4)^3) (show 1 ≤ K+stepBudget K h+5 by omega)
      simp only [Nat.mul_one] at hm
      have hp : (K+h+4)^1 ≤ (K+h+4)^3 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      rw [pow_one] at hp
      exact (show h+1 ≤ K+h+4 by omega).trans (hp.trans hm)
  have hs (s : ℕ) : s ≤ formBudget s := by
    cases s with
    | zero => exact Nat.zero_le _
    | succ s =>
      rw [formBudget]
      have hm := Nat.mul_le_mul_left (16*(s+2)^2) (show 1 ≤ formBudget s+1 by omega)
      simp only [Nat.mul_one] at hm
      exact (show s+1 ≤ 16*(s+2)^2 by nlinarith).trans hm
  exact ((Nat.mul_le_mul_right (N+i+2) (hf i)).trans (hd _ _)).trans (hs _)

/-- Replace the finitely many high terms by successive ordinals just above
the first low term. The spare norm also pays for `N` additional successors. -/
private theorem replay {C N : ℕ} (hN : C + prefixBound C ≤ N)
    {l : List VT} (hc : CtrlFrom 7 (3*N+C) 0 l) (hs : ∀ t ∈ l, t.repr < levelBase 1 0) :
    l.length + N ≤ Gf (weakControl N) 0 (cap (N+1)).repr := by
  let B := prefixBound C
  have hbudget : C+B ≤ N := hN
  obtain ⟨base,hb,hn,hlow,hrest⟩ :
      ∃ base : VT, NF base ∧ ts base ≤ 4*N ∧ base.repr < (cap (N+1)).repr ∧
        ∀ j, B ≤ j → ∀ hj : j < l.length, l[j].repr ≤ base.repr := by
    by_cases hB : B < l.length
    · obtain ⟨hform,hsize⟩ := hc.1 B hB
      refine ⟨l[B],hform,by omega,below_after_prefix hN hc hs hB,?_⟩
      intro j hj hjl
      rcases hj.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (hc.2 B j h hjl).le
    · exact ⟨VT.zero,NF_zero,by rw [ts]; omega,repr_zero ▸ cap_pos _,fun j hj hjl => by omega⟩
  let ix (j : Fin (l.length+N)) (_ : B+N ≤ j.val) : Fin l.length :=
    ⟨j.val-N,by omega⟩
  let a (j : Fin (l.length+N)) : Ordinal.{0} :=
    if h : B+N ≤ j.val then (l.get (ix j h)).repr
    else base.repr + ((B+N-j.val : ℕ) : Ordinal)
  have hform (j : Fin (l.length+N)) : HasForm (a j) (weakControl N j) := by
    have hroom := weakControl_floor N j.val
    by_cases hj : B+N ≤ j.val
    · let i := ix j hj
      obtain ⟨hv,hnv⟩ := hc.1 i.val i.isLt
      have hindex : i.val = j.val-N := rfl
      exact ⟨_,hv,by simp [a,hj,i],by omega⟩
    · obtain ⟨v,hv,he,hnv⟩ := hasForm_add_nat (show HasForm base.repr (4*N) from ⟨base,hb,rfl,hn⟩)
        (B+N-j.val)
      exact ⟨v,hv,by simpa [a,hj] using he,by omega⟩
  apply family_le_Gf hform
  · intro i j hij
    have hij' : i.val < j.val := hij
    by_cases hi : B+N ≤ i.val
    · have hj : B+N ≤ j.val := by omega
      simpa only [a,dite_eq_left hi,dite_eq_left hj,List.get_eq_getElem] using
        hc.2 (ix i hi).val (ix j hj).val (by dsimp [ix]; omega) (ix j hj).isLt
    · by_cases hj : B+N ≤ j.val
      · simp only [a,dite_eq_left hj,dite_eq_right hi,List.get_eq_getElem]
        apply (hrest _ (by dsimp [ix]; omega) (ix j hj).isLt).trans_lt
        apply lt_add_of_pos_right
        exact_mod_cast (show 0 < B+N-i.val by omega)
      · simp only [a,dite_eq_right hj,dite_eq_right hi]
        apply (add_lt_add_iff_left _).2
        exact_mod_cast (show B+N-j.val < B+N-i.val by omega)
  · intro j
    by_cases hj : B+N ≤ j.val
    · simpa only [a,dite_eq_left hj,List.get_eq_getElem] using
        (hrest _ (by dsimp [ix]; omega) (ix j hj).isLt).trans_lt hlow
    · simpa only [a,dite_eq_right hj] using add_nat_lt_cap hlow (B+N-j.val)

/-- For every fixed spare norm, the residual upper bound eventually strictly
exceeds the yardstick at offset `3*N+C`. -/
theorem fixed_offset_eventually_fails (C : ℕ) :
    ∃ M, ∀ N ≥ M, svoLength (3*N+C) + N < residualUpper N := by
  refine ⟨C + prefixBound C,fun N hN => ?_⟩
  obtain ⟨l,hc,hs,he⟩ := Gc_witness 7 (3*N+C) 0 (levelBase 1 0)
  have h := replay hN hc hs
  unfold svoLength residualUpper
  omega

theorem no_constant_offset :
    ¬ ∃ C : ℕ, ∀ N, residualUpper N ≤ svoLength (3*N+C) := by
  rintro ⟨C,h⟩
  obtain ⟨M,hM⟩ := fixed_offset_eventually_fails C
  have := hM M le_rfl
  have := h M
  omega

/-- Every sufficient additive correction to slope three tends to infinity. -/
theorem correction_must_diverge {g : ℕ → ℕ} {N₀ : ℕ}
    (hg : ∀ N ≥ N₀, residualUpper N ≤ svoLength (3*N + g N)) :
    ∀ C, ∃ M, ∀ N ≥ M, C < g N := by
  intro C
  obtain ⟨M,hM⟩ := fixed_offset_eventually_fails C
  refine ⟨max N₀ M,fun N hN => ?_⟩
  obtain ⟨h₀,h₁⟩ := max_le_iff.1 hN
  by_contra! h
  have hmono := Gc_mono_x 7 0 (Nat.add_le_add_left h (3*N)) (levelBase 1 0)
  change svoLength (3*N+g N) ≤ svoLength (3*N+C) at hmono
  have := hM N h₁
  have := hg N h₀
  omega

end
end TreeLean.C.OneLabel
