import TreeLean.C.FiniteLabelSharpness

/-!
# The fixed-offset obstruction at every finite label count

Fix `k+1` labels and the residual upper bound `U(N)`. Its first cap
`cap k (N+2)` has norm `(k+3)(N+5)`. For every fixed spare norm `C`,

```text
hardy k ((k+3)(N+5) + C) + N < U(N)    for all large N.
```

This generalizes the one-label theorem in `ConstantOffset`. In the norm window
below `(k+4)(d+3)` every normal form at or above `cap k d` is a single cap
`cap k (d+e)` followed by a tail below `cap k d`; its norm is
`(k+3)(d+e+3)` plus the norm of the tail. Encoding such a term as
`Θ·e + r`, with `Θ = levelBase (k+1) 0`, bounds the number of initial terms at
or above the cap independently of `N`. The rest of the descent lies below the
cap and the residual control replays it.

Consequently every sufficient Hardy input `(k+3)N + g(N)` has `g(N) → ∞`.
-/

namespace TreeLean.C.FiniteLabel
open Ordinal

noncomputable section

private theorem level_le {k l : ℕ} {A : List VT} {g : VT} (ht : NF (.phi l A g))
    (h : (VT.phi l A g).repr < levelBase (k+1) 0) : l ≤ k :=
  ((levOK_phi_iff k l A g).1 (levOK_of_repr_lt k _ ht h)).1

private theorem argument_norm {A : List VT} {a : VT} (ha : a ∈ A) :
    ts a ≤ (A.map ts).sum := le_sum_of_mem (List.mem_map_of_mem ha)

/-- In the window below `(k+4)(d+3)`, a principal term at or above `cap k d`
is itself a cap of larger arity at the same level. -/
private theorem principal_window (k d l : ℕ) (A : List VT) (g : VT) (ht : NF (.phi l A g))
    (hS : (VT.phi l A g).repr < levelBase (k+1) 0)
    (hhigh : (cap k d).repr ≤ (VT.phi l A g).repr)
    (hn : ts (.phi l A g) < (k+4)*(d+3)) : ∃ e, VT.phi l A g = cap k (d+e) := by
  have hl := level_le ht hS
  obtain ⟨ha,hg,hgv,hhead⟩ := (NF_phi_iff ..).1 ht
  rw [ts_phi] at hn
  have hwin : (k+4)*(d+3) ≤ 2*((k+3)*(d+3)) := by nlinarith
  have htwo : 2*((A.map ts).sum + ts g) ≤ (A.length+2)*(1+l+(A.map ts).sum+ts g) := by
    nlinarith
  have hA : ∀ v ∈ A.map VT.repr, v < (cap k d).repr := by
    intro v hv
    obtain ⟨a,hm,rfl⟩ := List.mem_map.1 hv
    have := argument_norm hm
    exact below_cap_of_norm_lt k d a (ha a hm).1 ((ha a hm).2.trans hS) (by omega)
  have hG : g.repr < (cap k d).repr :=
    below_cap_of_norm_lt k d g hg (hgv.trans hS) (by omega)
  rcases hl.lt_or_eq with hlt | rfl
  · exfalso
    apply not_lt_of_ge hhigh
    rw [repr_phi]
    exact Phi_lt_of_fp _ (nf_levelBase l) (by rw [cap_repr]; exact lift_fix_Phi hlt _ _ _) hA hG
  · have hlen : d < A.length := by
      by_contra! h
      apply not_lt_of_ge hhigh
      rw [repr_phi]
      exact phi_lt_cap _ (by simpa using h) hA hG
    have htotal : (A.map ts).sum + ts g ≤ 2 := by
      by_contra! hb
      have := Nat.mul_le_mul (show d+3 ≤ A.length+2 by omega)
        (show l+4 ≤ 1+l+(A.map ts).sum+ts g by omega)
      rw [Nat.mul_comm (d+3)] at this
      omega
    cases A with
    | nil => simp at hlen
    | cons a as =>
      have ha2 := OneLabel.norm_two (ha a (by simp)).1 (by simpa using hhead)
      simp only [List.map_cons,List.sum_cons] at htotal
      have he := OneLabel.one_of_norm_two (ha a (by simp)).1 (by omega)
      have hg0 := OneLabel.zero_of_norm_zero hg (by omega)
      have has : as = List.replicate as.length VT.zero := by
        apply List.eq_replicate_iff.2
        refine ⟨rfl,fun x hx => ?_⟩
        have := argument_norm hx
        exact OneLabel.zero_of_norm_zero (ha x (List.mem_cons_of_mem _ hx)).1 (by omega)
      simp only [List.length_cons] at hlen
      refine ⟨as.length-d, ?_⟩
      unfold cap
      rw [show d+(as.length-d) = as.length by omega, ← has, he, hg0]

/-- Every term in the window is one cap followed by a tail below `cap k d`. -/
theorem cap_window (k d : ℕ) (t : VT) (ht : NF t) (hS : t.repr < levelBase (k+1) 0)
    (hhigh : (cap k d).repr ≤ t.repr) (hn : ts t < (k+4)*(d+3)) :
    ∃ e r, NF r ∧ r.repr < (cap k d).repr ∧
      t.repr = (cap k (d+e)).repr + r.repr ∧ ts t = (k+3)*(d+e+3)+ts r := by
  have hsmall : d+3 ≤ (k+3)*(d+3) := by nlinarith
  cases t with
  | zero => rw [repr_zero] at hhigh; exact False.elim ((cap_pos k d).not_ge hhigh)
  | phi l A g =>
    obtain ⟨e,he⟩ := principal_window k d l A g ht hS hhigh hn
    exact ⟨e,.zero,NF_zero,repr_zero ▸ cap_pos k d,by rw [he,repr_zero,add_zero],
      by simp only [he,cap_norm,show ts VT.zero = 0 by rw [ts],add_zero]⟩
  | add p r =>
    obtain ⟨hp,hpn,hr,_,_⟩ := (NF_add_iff ..).1 ht
    have hph : (cap k d).repr ≤ p.repr := by
      by_contra! hl
      apply (not_lt_of_ge hhigh)
      rw [← cap_fix k d] at hl ⊢
      exact repr_lt_of_lead ht (by simp) hl
    rw [repr_add] at hS ⊢
    rw [ts_add] at hn ⊢
    cases p with
    | phi l A g =>
      obtain ⟨e,he⟩ := principal_window k d l A g hpn ((le_add_right le_rfl).trans_lt hS)
        hph (by omega)
      rw [he,cap_norm] at hn
      have hn' : ts r < (k+3)*(d+3) := by
        have : (k+3)*(d+3) ≤ (k+3)*(d+e+3) := Nat.mul_le_mul_left _ (by omega)
        have : (k+4)*(d+3) = (k+3)*(d+3)+(d+3) := by ring
        omega
      exact ⟨e,r,hr,below_cap_of_norm_lt k d r hr ((le_add_left le_rfl).trans_lt hS) hn',
        by rw [he],by rw [he,cap_norm]⟩
    | _ => cases hp

/-- The base of the next level as a term. -/
def theta (k : ℕ) : VT := VT.phi (k+1) [] VT.zero

theorem repr_theta (k : ℕ) : (theta k).repr = levelBase (k+1) 0 := by
  simp [theta, VT.repr, Phi]

theorem NF_theta (k : ℕ) : NF (theta k) := by
  rw [theta, NF_phi_iff]
  exact ⟨by simp, NF_zero, by rw [repr_zero]; exact repr_phi_pos _ _ _, by simp⟩

theorem ts_theta (k : ℕ) : ts (theta k) = 2*(k+2) := by
  simp [theta, ts_phi, show ts VT.zero = 0 by rw [ts]]
  ring

private theorem shifted_tail (k e : ℕ) {r : VT} (hr : NF r) (hs : r.repr < levelBase (k+1) 0) :
    HasForm (levelBase (k+1) 0 * e + r.repr) (2*(k+2)*e+ts r) := by
  let f : ℕ → VT := fun j => (pre (theta k))^[j] r
  have aux (j : ℕ) : NF (f j) ∧ (f j).lead.repr ≤ (theta k).repr ∧
      (f j).repr = levelBase (k+1) 0 * j + r.repr ∧ ts (f j) = 2*(k+2)*j + ts r := by
    induction j with
    | zero => simpa [f,repr_theta] using And.intro hr ((lead_le r).trans hs.le)
    | succ j ih =>
      have eqf : f (j+1) = pre (theta k) (f j) := Function.iterate_succ_apply' _ _ _
      rw [eqf]
      refine ⟨NF_pre (NF_theta k) rfl ih.1 ih.2.1,lead_pre_le _ _,?_,?_⟩
      · rw [repr_pre,repr_theta,ih.2.2.1,← add_assoc,← mul_one_add]
        congr 2
        norm_cast
        omega
      · rw [ts_pre,ih.2.2.2,ts_theta]; ring
  exact ⟨f e,(aux e).1,(aux e).2.2.1,(aux e).2.2.2.le⟩

private theorem shifted_block_lt {d e : ℕ} (h : d < e) {R r s : Ordinal.{0}} (hr : r < R) :
    R*d+r < R*e+s := calc
  R*d+r < R*d+R := (add_lt_add_iff_left _).2 hr
  _ = R*(d+1 : ℕ) := by rw [Nat.cast_add_one, mul_add_one]
  _ ≤ R*e := mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.succ_le_of_lt h)) zero_le
  _ ≤ _ := le_add_right le_rfl

private theorem cap_block_lt {k d e e' : ℕ} (h : e < e') {r s : Ordinal.{0}}
    (hr : r < (cap k d).repr) :
    (cap k (d+e)).repr+r < (cap k (d+e')).repr+s := by
  have hm : StrictMono (fun n => (cap k n).repr) := strictMono_nat_of_lt_succ (cap_lt_next k)
  have ha : (cap k (d+e)).repr < (cap k (d+e')).repr := hm (show d+e < d+e' by omega)
  have hb := hr.trans_le (hm.monotone (show d ≤ d+e' by omega))
  apply lt_of_lt_of_le _ (le_add_right le_rfl)
  rw [← cap_fix k (d+e')] at ha hb ⊢
  exact isPrincipal_add_omega0_opow _ ha hb

/-- Maximum length bounding the initial segment above the cap: excess arity
first, then the tail. -/
def prefixBound (k C : ℕ) :=
  Gf (fun j => 2*(C+j+1)) 0 (levelBase (k+1) 0 * ω)

private theorem below_after_prefix {k C N : ℕ} (hN : C + prefixBound k C ≤ N)
    {l : List VT} (hc : CtrlFrom 7 ((k+3)*(N+5)+C) 0 l)
    (hs : ∀ t ∈ l, t.repr < levelBase (k+1) 0)
    (hl : prefixBound k C < l.length) : l[prefixBound k C].repr < (cap k (N+2)).repr := by
  let B := prefixBound k C
  let t (j : Fin (B+1)) := l[j.val]'(by dsimp [B] at *; omega)
  by_contra! hhigh
  have hall (j : Fin (B+1)) : (cap k (N+2)).repr ≤ (t j).repr := by
    by_cases he : j.val = B
    · simpa only [t,he,B] using hhigh
    · exact hhigh.trans (hc.2 j.val B (by omega) hl).le
  have hw (j : Fin (B+1)) := by
    have hj : j.val < l.length := by dsimp [B] at *; omega
    have ⟨hn,ht⟩ := hc.1 j.val hj
    exact cap_window k (N+2) (t j) hn (hs _ (List.getElem_mem hj)) (hall j) (by
      dsimp only [t]
      have : j.val ≤ prefixBound k C := Nat.le_of_lt_succ j.isLt
      have : (0+j.val)/7 ≤ j.val := by omega
      have e : (k+4)*(N+2+3) = (k+3)*(N+5)+(N+5) := by ring
      omega)
  choose e r hnf hr hrepr hnorm using hw
  let a (j : Fin (B+1)) := levelBase (k+1) 0 * e j + (r j).repr
  have hrS (j : Fin (B+1)) : (r j).repr < levelBase (k+1) 0 :=
    (hr j).trans (cap_lt_level k _)
  have hform (j : Fin (B+1)) : HasForm (a j) (2*(C+j+1)) := by
    obtain ⟨v,hv,he,hvsize⟩ := shifted_tail k (e j) (hnf j) (hrS j)
    refine ⟨v,hv,he,hvsize.trans ?_⟩
    have hsiz := (hc.1 j.val (show j.val < l.length by dsimp [B] at *; omega)).2
    change ts (t j) ≤ (k+3)*(N+5)+C+(0+j.val)/7 at hsiz
    rw [hnorm j] at hsiz
    have : (0+j.val)/7 ≤ j.val := by omega
    have e1 : (k+3)*(N+2+e j+3) = (k+3)*(N+5)+(k+3)*e j := by ring
    have e2 : 2*(k+2)*e j + (k+2)*0 ≤ 2*((k+3)*e j) := by nlinarith
    omega
  have hdesc : StrictAnti a := by
    intro i j hij
    have hlt := hc.2 i.val j.val hij (show j.val < l.length by dsimp [B] at *; omega)
    change (t j).repr < (t i).repr at hlt
    rw [hrepr j,hrepr i] at hlt
    rcases lt_trichotomy (e j) (e i) with h | h | h
    · exact shifted_block_lt h (hrS j)
    · dsimp only [a]
      rw [h] at hlt ⊢
      exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).1 hlt)
    · exact (hlt.asymm (cap_block_lt h (hr i))).elim
  have hbelow (j : Fin (B+1)) : a j < levelBase (k+1) 0 * ω := by
    calc
      a j < levelBase (k+1) 0 * ((e j+1 : ℕ) : Ordinal) + 0 :=
        shifted_block_lt (Nat.lt_succ_self _) (hrS j)
      _ ≤ _ := by rw [add_zero]; exact mul_le_mul_of_nonneg_left (natCast_lt_omega0 _).le zero_le
  have hbad : B+1 ≤ B := OneLabel.family_le_Gf hform hdesc hbelow
  omega

private theorem add_nat_lt_cap {α : Ordinal.{0}} {k d : ℕ} (h : α < (cap k d).repr) (n : ℕ) :
    α+n < (cap k d).repr := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact succ_lt_fix (cap_fix _ _) ih

/-- Replace the finitely many high terms by successors of the first low term;
the spare norm pays for `N` additional successors. -/
private theorem replay {k C N : ℕ} (hN : C + prefixBound k C ≤ N)
    {l : List VT} (hc : CtrlFrom 7 ((k+3)*(N+5)+C) 0 l)
    (hs : ∀ t ∈ l, t.repr < levelBase (k+1) 0) :
    l.length + N ≤ Gf (OneLabel.weakControl (clockInput k N)) 0 (cap k (N+2)).repr := by
  let B := prefixBound k C
  let W := clockInput k N
  have hbudget : C+B ≤ N := hN
  have hroomW : (k+3)*(N+5)+C+B+2*(B+N) ≤ 8*(W+2) := by
    dsimp [W, clockInput]; nlinarith
  obtain ⟨base,hb,hn,hlow,hrest⟩ :
      ∃ base : VT, NF base ∧ ts base ≤ (k+3)*(N+5)+C+B ∧ base.repr < (cap k (N+2)).repr ∧
        ∀ j, B ≤ j → ∀ hj : j < l.length, l[j].repr ≤ base.repr := by
    by_cases hB : B < l.length
    · obtain ⟨hform,hsize⟩ := hc.1 B hB
      refine ⟨l[B],hform,by omega,below_after_prefix hN hc hs hB,?_⟩
      intro j hj hjl
      rcases hj.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (hc.2 B j h hjl).le
    · exact ⟨VT.zero,NF_zero,by rw [ts]; omega,repr_zero ▸ cap_pos _ _,fun j hj hjl => by omega⟩
  let ix (j : Fin (l.length+N)) (_ : B+N ≤ j.val) : Fin l.length :=
    ⟨j.val-N,by omega⟩
  let a (j : Fin (l.length+N)) : Ordinal.{0} :=
    if h : B+N ≤ j.val then (l.get (ix j h)).repr
    else base.repr + ((B+N-j.val : ℕ) : Ordinal)
  have hform (j : Fin (l.length+N)) : HasForm (a j) (OneLabel.weakControl W j) := by
    have hroom := OneLabel.weakControl_floor W j.val
    by_cases hj : B+N ≤ j.val
    · let i := ix j hj
      obtain ⟨hv,hnv⟩ := hc.1 i.val i.isLt
      have hindex : i.val = j.val-N := rfl
      have : (0+i.val)/7 ≤ j.val := by omega
      have : (k+3)*(N+5) ≤ 8*W := by dsimp [W, clockInput]; nlinarith
      exact ⟨_,hv,by simp [a,hj,i],by omega⟩
    · obtain ⟨v,hv,he,hnv⟩ := OneLabel.hasForm_add_nat
        (show HasForm base.repr ((k+3)*(N+5)+C+B) from ⟨base,hb,rfl,hn⟩) (B+N-j.val)
      exact ⟨v,hv,by simpa [a,hj] using he,by omega⟩
  apply OneLabel.family_le_Gf hform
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
exceeds the Hardy function at the norm of its first cap plus that spare norm. -/
theorem fixed_offset_eventually_fails (k C : ℕ) :
    ∃ M, ∀ N ≥ M, hardy k ((k+3)*(N+5)+C) + N < residualUpper k N := by
  refine ⟨C + prefixBound k C,fun N hN => ?_⟩
  obtain ⟨l,hc,hs,he⟩ := Gc_witness 7 ((k+3)*(N+5)+C) 0 (levelBase (k+1) 0)
  have h := replay hN hc hs
  unfold hardy residualUpper
  omega

/-- Every sufficient correction to the slope `k+3` tends to infinity. -/
theorem correction_must_diverge {k N₀ : ℕ} {g : ℕ → ℕ}
    (hg : ∀ N ≥ N₀, residualUpper k N ≤ hardy k ((k+3)*N + g N)) :
    ∀ C, ∃ M, ∀ N ≥ M, C < g N := by
  intro C
  obtain ⟨M,hM⟩ := fixed_offset_eventually_fails k C
  refine ⟨max N₀ M,fun N hN => ?_⟩
  obtain ⟨h₀,h₁⟩ := max_le_iff.1 hN
  by_contra! h
  have hmono := hardy_mono (k := k) (show (k+3)*N + g N ≤ (k+3)*(N+5)+C by nlinarith)
  have := hM N h₁
  have := hg N h₀
  omega

end
end TreeLean.C.FiniteLabel
