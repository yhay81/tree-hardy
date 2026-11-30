import TreeLean.Proof.PublishedHardyPolynomial
import TreeLean.C.OrdinaryResolution

/-! Raw Ω-normal form clauses (FDW 2.2, 2.3) and the first endpoint
transition from the uncorrected case of 6.2(3,4). Coefficients are
countable atoms. Positive powers and their remainders are recursive. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal
noncomputable section

inductive OmegaForm
  | atom (c : Ordinal.{0})
  | digit (e : OmegaForm) (c : Ordinal.{0}) (r : OmegaForm)

namespace OmegaForm

def value : OmegaForm → Ordinal.{0}
  | .atom c => c
  | .digit e c r => big^value e*c+value r

def Valid : OmegaForm → Prop
  | .atom c => c < big
  | .digit e c r => Valid e ∧ Valid r ∧ 0 < value e ∧ 0 < c ∧ c < big ∧ value r < big^value e

open Classical in
def angle : OmegaForm → Ordinal.{0} → Ordinal.{0}
  | .atom c, u => if c=0 then 0 else if h : ∃ p, c=p+1 then h.choose else u
  | .digit e c r, u =>
    if value r ≠ 0 then big^value e*c+angle r u
    else if h : ∃ p, c=p+1 then
      big^value e*h.choose + (if k : ∃ b, value e=b+1 then big^k.choose*u else big^angle e u)
    else big^value e*u

open Classical in
def terminal : OmegaForm → Ordinal.{0}
  | .atom c => if ∃ p, c=p+1 then 1 else c
  | .digit e c r =>
    if value r ≠ 0 then terminal r
    else if ∃ p, c=p+1 then (if ∃ b, value e=b+1 then big else terminal e)
    else c

/-- For values in the TREE interval the three affordable tests express
ξ[1]* < ξ* = τ. The witness may range over the entire external domain. -/
def Fix (D : Set Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) (t : OmegaForm) : Prop :=
  affordable (t.angle 1) t.terminal ∧ ¬ affordable t.value t.terminal ∧
    affordable t.value (t.terminal+1) ∧ ∃ b ∈ D, t.value < b ∧ f b=t.terminal

def topForm := digit (.atom ω) ω (.atom 0)

private theorem omega_not_succ : ¬ ∃ p : Ordinal.{0}, ω=p+1 := by
  rintro ⟨p,h⟩
  exact not_isSuccLimit_succ p (by simpa only [succ_eq_add_one,← h] using isSuccLimit_omega0)

theorem top_value : topForm.value = endpoint := by simp [topForm,value,endpoint,weight]

theorem top_valid : topForm.Valid := by
  exact ⟨omega0_lt_omegaOne,Omega_pos goodOmega_omegaOne,omega0_pos,omega0_pos,omega0_lt_omegaOne,
    opow_pos ω (Omega_pos goodOmega_omegaOne)⟩

theorem top_terminal : topForm.terminal = ω := by
  simp [topForm,terminal,value,omega_not_succ]

theorem top_angle (u : Ordinal.{0}) : topForm.angle u = weight*u := by
  simp [topForm,angle,value,omega_not_succ,weight]

private theorem endpoint_gt_one : (1 : Ordinal.{0}) < endpoint := by
  have h : big ≤ weight := by simpa only [weight,pow_one] using (pow_lt_W goodOmega_omegaOne 1).le
  exact (one_lt_Omega goodOmega_omegaOne).trans_le
    (h.trans (le_mul_left weight omega0_pos))

theorem top_not_fix {D : Set Ordinal.{0}} {f : Ordinal.{0} → Ordinal.{0}}
    (domain : Set.Iic endpoint ⊆ D) (agrees : ∀ a ≤ endpoint, f a = collapse a)
    (inj : Set.InjOn f D) : ¬ Fix D f topForm := by
  rintro ⟨_,_,_,b,hb,hlt,hbval⟩
  have hone : f 1 = ω := (agrees _ endpoint_gt_one.le).trans (by
    simpa only [Nat.cast_one,opow_one] using collapse_nat 1)
  have he := inj hb (domain endpoint_gt_one.le) (hbval.trans (top_terminal.trans hone.symm))
  exact (endpoint_gt_one.trans (top_value ▸ hlt)).ne' he

/-- The uncorrected, countable-terminal limit clause of Definitions 6.2(3,4).
The uncountable raw recursion in that clause is evaluated by 'angle'. -/
def UncorrectedRule (s : LimitSteps) (D : Set Ordinal.{0})
    (f : Ordinal.{0} → Ordinal.{0}) : Prop :=
  ∀ t : OmegaForm, Valid t → big ≤ t.value → t.value ≤ endpoint →
    IsSuccLimit t.value → ¬ Fix D f t → IsSuccLimit t.terminal → t.terminal < big →
    ∀ n, s.bracket (f t.value) n = f (t.angle (s.bracket t.terminal n))

theorem endpoint_bracket {s D f} (domain : Set.Iic endpoint ⊆ D)
    (agrees : ∀ a ≤ endpoint, f a = collapse a) (inj : Set.InjOn f D)
    (rule : UncorrectedRule s D f) (omegaStep : ∀ n : ℕ, s.bracket ω n=n) (n : ℕ) :
    s.bracket limitOrdinal n = collapse (weight*n) := by
  have hbig : big ≤ weight := by simpa only [weight,pow_one] using (pow_lt_W goodOmega_omegaOne 1).le
  have he : big ≤ endpoint := hbig.trans (le_mul_left weight omega0_pos)
  have hl : IsSuccLimit endpoint := isSuccLimit_mul_right (opow_pos _ (Omega_pos goodOmega_omegaOne)) isSuccLimit_omega0
  have h := rule topForm top_valid (top_value ▸ he) top_value.le (top_value ▸ hl)
    (top_not_fix domain agrees inj) (top_terminal ▸ isSuccLimit_omega0)
    (top_terminal ▸ omega0_lt_omegaOne) n
  rwa [top_value,agrees _ le_rfl,collapse_endpoint,top_terminal,omegaStep,top_angle,
    agrees _ (mul_le_mul_right (natCast_lt_omega0 _).le _)] at h

end OmegaForm

/-- Transfer from the minimum norm, uncorrected Buchholz rule and the
polynomial principal equations; the endpoint identity is now a conclusion. -/
theorem ordinary_TREE_of_buchholz_rules {s D f} (domain : Set.Iic endpoint ⊆ D)
    (least : ∀ a ≤ endpoint, IsLeast (candidates f a) (f a)) (inj : Set.InjOn f D)
    (reg : NormRegular s f) (uncorrected : OmegaForm.UncorrectedRule s D f)
    (omegaStep : ∀ n : ℕ, s.bracket ω n=n) (sumLaw : Codes.CantorSumLaw s)
    (principal : Codes.PrincipalEquation s) :
    ∀ᶠ n in Filter.atTop, treeNumber n ≤ hardy s limitOrdinal (96*n+100) ∧
      hardy s limitOrdinal n ≤ treeNumber (n+6) :=
  Codes.ordinary_TREE_of_polynomial_equations s (localRegular_of_writtenNorm least reg)
    (OmegaForm.endpoint_bracket domain (agrees_of_least_candidates least) inj uncorrected omegaStep)
    sumLaw principal

/-- All-input form of the transfer. Enlarging the two constants absorbs the
finite initial segment. No monotonicity of the Hardy function is needed. -/
theorem all_inputs_of_eventual (s : LimitSteps)
    (h : ∀ᶠ n in Filter.atTop, treeNumber n ≤ hardy s limitOrdinal (96*n+100) ∧
      hardy s limitOrdinal n ≤ treeNumber (n+6)) :
    ∃ b d : ℕ, ∀ n : ℕ, treeNumber n ≤ hardy s limitOrdinal (96*n+b) ∧
      hardy s limitOrdinal n ≤ treeNumber (n+d) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 h
  let H := hardy s limitOrdinal
  let D := max N ((Finset.range N).sup H)
  have mono : Monotone treeNumber := treeNumber_strictMono.monotone
  refine ⟨96*N+100,D+6,fun n => ⟨?_,?_⟩⟩
  · have hupper := (mono (Nat.le_add_right n N)).trans (hN (n+N) (Nat.le_add_left N n)).1
    simpa only [Nat.mul_add,Nat.add_assoc] using hupper
  · by_cases hn : N ≤ n
    · exact (hN n hn).2.trans (mono (by omega))
    · have hsmall : H n ≤ D :=
        (Finset.le_sup (f := H) (Finset.mem_range.2 (by omega : n < N))).trans (le_max_right ..)
      have large : N ≤ n+D := (le_max_left .. : N ≤ D).trans (Nat.le_add_left D n)
      have hbound := (hsmall.trans (Nat.le_add_left D n)).trans
        ((le_hardy s limitOrdinal (n+D)).trans (hN (n+D) large).2)
      simpa only [Nat.add_assoc] using hbound

end
end TreeLean.FDW
