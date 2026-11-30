import TreeLean.Proof.PublishedHardyEndpoint
import TreeLean.Proof.PublishedHardyReach

/-! Addition, finite repetition and limit brackets on countable Cantor sums.
All output names are normal and the bounds use unary syntax size. -/

namespace TreeLean.FDW.Codes
open Ordinal Order Theta OrdinaryDiagonal
noncomputable section

open Classical in
def prepend (p u : VT) : VT :=
  if u = .zero then p else if raw p < raw u.lead then u else .add p u

theorem prepend_spec {p u : VT} (hp : Normal p) (hphi : p.isPhi = true) (hu : Normal u) :
    Normal (prepend p u) ∧ raw (prepend p u) = raw p+raw u ∧
      sizeOf (prepend p u) ≤ 1+sizeOf p+sizeOf u := by
  classical
  unfold prepend
  split_ifs with hz h
  · subst u; simp [raw,hp]; omega
  · have hpos : u.lead.isPhi = true := by
      cases u with
      | zero => contradiction
      | phi => rfl
      | add a b => rw [Normal] at hu; exact hu.1
    have hprincipal : ∃ z : Ordinal.{0}, raw u.lead = ω^z := by
      cases e : u.lead with
      | phi q A g => exact (raw_candidate q A g).2.1
      | _ => rw [e] at hpos; cases hpos
    obtain ⟨z,he⟩ := hprincipal
    have hle : raw u.lead ≤ raw u := by
      cases u with
      | zero => contradiction
      | phi => exact le_rfl
      | add a b => rw [VT.lead,raw]; exact le_self_add
    exact ⟨hu,((isPrincipal_add_omega0_opow z).add_eq_right_of_le (h.trans_eq he) (he ▸ hle)).symm,by omega⟩
  · exact ⟨by rw [Normal]; exact ⟨hphi,hp,hu,hz,not_lt.1 h⟩,by rw [raw],by simp⟩

/-- Normalize ordinary ordinal addition by dropping the absorbed suffix. -/
def plus (t u : VT) : VT :=
  match t with
  | .zero => u
  | .phi q A g => prepend (.phi q A g) u
  | .add p r => prepend p (plus r u)

theorem plus_spec {t u : VT} (ht : Normal t) (hu : Normal u) :
    Normal (plus t u) ∧ raw (plus t u) = raw t+raw u ∧ sizeOf (plus t u) ≤ sizeOf t+sizeOf u+1 := by
  induction t using VT.ind with
  | hz => simp [plus,raw,hu]; omega
  | hp q A g _ _ =>
    obtain ⟨hn,he,hs⟩ := prepend_spec ht (by rfl) hu
    exact ⟨hn,he,by simpa only [plus,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hs⟩
  | ha p r _ ih =>
    rw [Normal] at ht
    obtain ⟨hr,he,hs⟩ := ih ht.2.2.1
    obtain ⟨hp,he',hs'⟩ := prepend_spec ht.2.1 ht.1 hr
    refine ⟨hp,by rw [plus,he',he,raw,add_assoc],?_⟩
    simp only [plus,VT.add.sizeOf_spec]
    omega

def copies (t : VT) : ℕ → VT
  | 0 => .zero
  | n+1 => plus (copies t n) t

/-- FDW 6.6(2): copying a correction n times preserves normality and
uses at most linear space in n and the size of the correction. -/
theorem copies_spec (t : VT) (ht : Normal t) (n : ℕ) :
    Normal (copies t n) ∧ raw (copies t n) = raw t*n ∧ sizeOf (copies t n) ≤ 1+n*(sizeOf t+1) := by
  induction n with
  | zero => simp [copies,Normal,raw]
  | succ n ih =>
    obtain ⟨hn,he,hs⟩ := plus_spec ih.1 ht
    refine ⟨hn,by simp only [copies,he,ih.2.1,Nat.cast_succ,mul_add,mul_one],?_⟩
    rw [copies,Nat.succ_mul]
    have := ih.2.2
    omega

/-- FDW 6.6(1) at decomposable limits. -/
def CantorSumLaw (s : LimitSteps) : Prop :=
  ∀ p r : VT, Normal (.add p r) → IsSuccLimit (raw r) → ∀ x,
    s.bracket (raw p+raw r) x = raw p+s.bracket (raw r) x

def PrincipalNameBound (s : LimitSteps) (step : ℕ → ℕ → ℕ) : Prop :=
  ∀ q A g, Normal (.phi q A g) → IsSuccLimit (raw (.phi q A g)) → ∀ x,
    ∃ u, Normal u ∧ raw u = s.bracket (raw (.phi q A g)) x ∧ sizeOf u ≤ step (sizeOf (.phi q A g : VT)) x

/-- Once the principal cases are controlled, the same uniform estimate
extends to every Cantor sum, paying its original size only once. -/
theorem limitNameBound_of_principal (s : LimitSteps) (sumLaw : CantorSumLaw s)
    (step : ℕ → ℕ → ℕ) (mono : ∀ x, Monotone (fun k => step k x))
    (principal : PrincipalNameBound s step) :
    LimitNameBound s (fun k x => k+step k x) := by
  intro t
  induction t using VT.ind with
  | hz =>
    intro _ hl
    rw [raw] at hl; exact (hl.ne_bot rfl).elim
  | hp q A g _ _ =>
    intro ht hl x
    obtain ⟨u,hn,he,hs⟩ := principal q A g ht hl x
    exact ⟨u,hn,he,hs.trans (Nat.le_add_left ..)⟩
  | ha p r _ ih =>
    intro ht hl x
    have hn := ht
    rw [Normal] at hn
    have hr := (positive hn.2.2.1 hn.2.2.2.1).1
    have hlim : IsSuccLimit (raw r) := by
      rw [raw,isSuccLimit_add_iff] at hl
      exact hl.resolve_right (fun h => hr.ne' h.1)
    obtain ⟨u,hu,he,hs⟩ := ih hn.2.2.1 hlim x
    obtain ⟨hh,hh',hc⟩ := prepend_spec hn.2.1 hn.1 hu
    refine ⟨_,hh,?_,?_⟩
    · rw [raw,sumLaw p r ht hlim x,hh',he]
    · have h := mono x (show sizeOf r ≤ sizeOf (.add p r : VT) by simp only [VT.add.sizeOf_spec]; omega)
      simp only [VT.add.sizeOf_spec] at *
      omega

/-- The two bounds in the comparison note. The upper simulation uses only
local regularity. The lower simulation uses the top equation, the Cantor sum
rule and a uniform size estimate for brackets of individual principals. -/
theorem ordinary_TREE_sandwich (s : LimitSteps) (reg : LocalRegular s)
    (top : ∀ n, s.bracket limitOrdinal n = collapse (weight*n)) (sumLaw : CantorSumLaw s)
    (step : ℕ → ℕ → ℕ) (hp : Primrec₂ step)
    (mt : ∀ {i j x y}, i ≤ j → x ≤ y → step i x ≤ step j y)
    (principal : PrincipalNameBound s step) :
    ∀ᶠ n in Filter.atTop, treeNumber n ≤ hardy s limitOrdinal (96*n+100) ∧
      hardy s limitOrdinal n ≤ treeNumber (n+6) := by
  apply (tree_le_hardy_of_local_regular s reg).and
  apply hardy_endpoint_le_TREE s top (fun k x => k+step k x) (Primrec.nat_add.comp₂ Primrec₂.left hp)
    (fun hij hxy => Nat.add_le_add hij (mt hij hxy))
  exact limitNameBound_of_principal s sumLaw step (fun _ _ _ h => mt h le_rfl) principal

end
end TreeLean.FDW.Codes
