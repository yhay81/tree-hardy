import TreeLean.Proof.PublishedHardyRegularInduction

/-! Norm regularity at a collapse whose basic sequence iterates a
positive-power substitution, including a nonzero initial correction. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section

/-- Ordinals in the discarded constant interval are controlled by the
initial correction of Definition 4.4. -/
def ControlsTail (U g z : Ordinal.{0}) : Prop :=
  g ≤ z ∧ ∀ b, U ≤ b → b < U+g → collapse b ≤ z

theorem controls_zero (U : Ordinal.{0}) : ControlsTail U 0 0 :=
  ⟨le_rfl,fun _ h e => ((add_zero U ▸ e).not_ge h).elim⟩

theorem strictAt_iteration {rel : Bool} {F : Ordinal.{0} → Ordinal.{0}} [WrittenExtension F] {d : ℕ} {V g z : Ordinal.{0}} (mult : big^(d+1) ∣ V)
    (hP : V+big^(d+1)+g ≤ endpoint) (hL : collapse (V+big^(d+1)+g) ≤ limitOrdinal) (lim : IsSuccLimit (collapse (V+big^(d+1)+g)))
    (tail : ControlsTail (V+big^(d+1)) g z)
    (seed : buchholzSteps.bracket (collapse (V+big^(d+1)+g)) 0 = z)
    (step : ∀ n : ℕ, buchholzSteps.bracket (collapse (V+big^(d+1)+g)) (n+1) =
      collapse (V+big^d*buchholzSteps.bracket (collapse (V+big^(d+1)+g)) n)) :
    StrictAt (collapse (V+big^(d+1)+g)) F rel := by
  let U := V+big^(d+1)
  let P := U+g
  let f := buchholzSteps.bracket (collapse P)
  let K := fun n => V+big^d*f (n-1)
  have hU : U ≤ P := le_self_add
  have small (n : ℕ) : f n < big := (buchholzSteps.lt _ lim n).trans (collapse_isLeast hP).1.1
  have before (n : ℕ) : K n < U := by
    exact (add_lt_add_iff_left V).2 (by rw [pow_succ]; exact mul_lt_mul_of_pos_left (small _) (pow_pos' goodOmega_omegaOne _))
  have bounded (n : ℕ) : K n ≤ endpoint := (before n).le.trans (hU.trans hP)
  have eq (n : ℕ) (hn : n>0) : f n=collapse (K n) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact step m
  have inc : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    rw [eq (n+1) (by omega)]
    have hd := ((collapse_isLeast (bounded (n+1))).1.2.2.1.2.2.2 d).1
    simpa only [K,Nat.add_sub_cancel,digit_at mult (small n)] using hd
  apply strictAt_of_gap hP hL K (fun n _ => bounded n) eq
  intro t a info n hn _ ht nz shorter
  cases n with
  | zero => exact (Nat.not_succ_le_zero _ (show 1≤0 from (cost_pos _).trans_le hn)).elim
  | succ m =>
    have hK : K (m+1) = V+big^d*f m := rfl
    have positive : 1 ≤ m := by have := info.two; omega
    have hC := (collapse_candidate_or_zero a).resolve_right nz
    have large : big ≤ P := ((show big ≤ big^(d+1) by
      simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (show 1 ≤ d+1 by omega)).trans le_add_self).trans hU
    by_cases below : a<U
    · left
      by_contra! hle
      have hh : V+big^d*f m ≤ a := hle
      have hb : a<V+big^d*big := by simpa only [U,pow_succ] using below
      have lo := (digit_interval mult hh hb le_rfl).1
      have hval := (hC.2.2.1.2.2.2 d).1
      rcases info.digit d with ⟨v,hv,hs⟩ | ⟨hv,heavy,_⟩
      · exact lo.not_gt (hv ▸ shorter v hs (hv.trans_lt (hval.trans ht)) m (by omega))
      · have vp : 0 < V := by
          by_contra! bad
          have low := heavy.trans_lt below
          rw [show U=V+big^(d+1) from rfl,le_zero_iff.1 bad,zero_add] at low
          exact (pow_lt_W goodOmega_omegaOne _).not_gt low
        have ck := (collapse_isLeast (bounded 1)).1
        have prior := ck.2.2.2 0 (vp.trans_le le_self_add : 0 < K 1)
          ((affordable_small (Omega_pos goodOmega_omegaOne)).2 ck.2.2.1.1)
        rw [collapse_zero,← eq 1 (by decide)] at prior
        exact lo.not_gt (hv ▸ prior.trans_le (inc.monotone positive))
    · right
      have upper := le_of_not_gt below
      have grow : z < collapse (K (m+1)) := by rw [← eq _ (by omega),← seed]; exact inc (Nat.zero_lt_succ m)
      rcases lt_trichotomy a P with h|h|h
      · exact (tail.2 _ upper h).trans_lt grow
      · exact (ht.ne (congrArg collapse h)).elim
      · by_contra! hle
        have ep := high_candidate_epsilon (large.trans h.le) hC
        have hVK : affordable (K (m+1)) (collapse a) := affordable_mono (collapse_isLeast (bounded _)).1.2.2.1 hle
        have pref := affordable_prefix mult (small m) (bounded (m+1)) ep hC.1.le hVK
        have hg := (tail.1.trans_lt grow).trans_le hle
        have aff : affordable P (collapse a) := by
          apply (affordable_epsilon hP ep).2
          apply dig_lt_of_DD goodOmega_omegaOne ep hC.1.le
          have pow : DD big (collapse a) (big^(d+1)) := by simpa only [mul_one] using DD.pow_mul goodOmega_omegaOne (d+1) (eps_one_lt ep)
          exact .add (.add pref pow) (.base hg)
        exact ht.not_ge (hC.2.2.2 P h aff).le

end
end TreeLean.FDW
