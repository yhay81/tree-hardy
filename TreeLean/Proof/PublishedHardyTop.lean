import TreeLean.Proof.PublishedHardyPolynomial
import TreeLean.C.OrdinaryGrowth
import TreeLean.Proof.OrdinaryDiagonalLower
import TreeLean.Proof.OrdinaryLimit
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.ChainOfFn
import TreeLean.Proof.TREEkFGH
import TreeLean.Proof.OrdinaryCanonAccess
import TreeLean.Proof.TextbookHardy
import TreeLean.Proof.TextbookBachmann
import TreeLean.Proof.VTFacts
import TreeLean.Proof.GreedyDesc
import TreeLean.Proof.GreedyC
import TreeLean.Proof.Padding
import TreeLean.Proof.Code1Tree
import Mathlib.Analysis.SpecificLimits.Basic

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

end OmegaForm

end
end TreeLean.FDW
