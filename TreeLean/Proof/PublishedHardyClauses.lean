import TreeLean.Proof.PublishedHardyIteration
import TreeLean.Proof.PublishedHardySums

/-! A size analysis of the local output shapes of FDW 4.4, 6.2 and 6.6.
The cases below are a cover, not a redefinition of which case applies.
In particular choosing the FIX case does not require a bound on the time
used to decide FIX. No numerical estimate occurs in the cover hypothesis. -/

namespace TreeLean.FDW.Codes
open Ordinal Order Theta OrdinaryDiagonal
noncomputable section

def polyValue (q : ℕ) (A : List Ordinal.{0}) (g : Ordinal.{0}) := weight*q+pack (A++[g])

private theorem raw_eq (q : ℕ) (A : List VT) (g : VT) :
    raw (.phi q A g) = collapse (polyValue q (A.map raw) (raw g)) := by rw [raw]; rfl

inductive Correction (q : ℕ) (A : List VT) (g : VT) : Ordinal.{0} → Prop
  | zero : Correction q A g 0
  | omega : Correction q A g ω
  | digit {t} : t ∈ A++[g] → Correction q A g (raw t)
  | pred {z} : raw g = z+1 → Correction q A g (collapse (polyValue q (A.map raw) z))

private def oneName := VT.phi 0 [] .zero
private theorem one_spec : Normal oneName ∧ raw oneName = 1 := by
  simp [oneName,Normal,raw_eq,polyValue,pack,raw,collapse_zero]

theorem correction_name {q A g z} (hn : Normal (.phi q A g)) (h : Correction q A g z) :
    ∃ t, Normal t ∧ raw t=z ∧ sizeOf t ≤ sizeOf (.phi q A g : VT)+10 := by
  rw [Normal] at hn
  cases h with
  | zero => exact ⟨.zero,by simp [Normal],by rw [raw],by simp⟩
  | omega =>
    refine ⟨.phi 0 [] oneName,by simp [Normal,oneName],?_,by simp [oneName]⟩
    have h1 : collapse 1=ω := by simpa only [Nat.cast_one,opow_one] using collapse_nat 1
    simp [raw_eq,polyValue,pack,one_spec.2,h1]
  | @digit t h =>
    rcases List.mem_append.1 h with ha | ha
    · exact ⟨t,hn.1 t ha,rfl,by have := size_arg_lt (ℓ := q) (γ := g) ha; omega⟩
    · obtain rfl := List.mem_singleton.1 ha
      exact ⟨t,hn.2,rfl,by have := size_last_lt q A t; omega⟩
  | pred he =>
    obtain ⟨v,hv,he',hs,_⟩ := pred_name g hn.2 he
    exact ⟨.phi q A v,by rw [Normal]; exact ⟨hn.1,hv⟩,by rw [raw_eq,he'],
      by simp only [VT.phi.sizeOf_spec]; omega⟩

def iterValue (q d : ℕ) (P : List VT) (c u : Ordinal.{0}) :=
  if d=0 then collapse (polyValue q (P.map raw++[c]) u) else
    collapse (polyValue q (P.map raw++c::u::List.replicate (d-1) 0) 0)

private theorem plug_value (q d : ℕ) (P : List VT) (c u : VT) :
    raw (plug q P c u d) = iterValue q d P (raw c) (raw u) := by
  cases d <;> simp [plug,iterValue,raw_eq,List.map_append,List.map_replicate,raw]

theorem block_value (q d : ℕ) (P : List VT) (c s : VT) (x : ℕ) :
    raw (block q d P c s x) = (iterValue q d P (raw c))^[x] (raw s) := by
  induction x with
  | zero => rfl
  | succ x ih => simp only [block,Function.iterate_succ_apply',plug_value] at ih ⊢; rw [ih]

/-- Necessary local alternatives in the hereditary polynomial grammar. The
inequalities selecting FIX and the distinction between successors and limits
of a coefficient are not needed to bound the size of these expressions. -/
inductive PrincipalClause (s : LimitSteps) (q : ℕ) (A : List VT) (g : VT) (x : ℕ) :
    Ordinal.{0} → Prop
  | copies {z} : Correction q A g z → PrincipalClause s q A g x (z*x)
  | constant {z} : Correction q A g z → IsSuccLimit (raw g) →
      PrincipalClause s q A g x (collapse (polyValue q (A.map raw) (s.bracket (raw g) x+z)))
  | coefficient {P c d z} : A=P++c::List.replicate d .zero → Correction q A g z →
      IsSuccLimit (raw c) → PrincipalClause s q A g x
        (collapse (polyValue q (P.map raw++s.bracket (raw c) x::List.replicate d 0) z))
  | level {z} : 0<q → Correction q A g z →
      PrincipalClause s q A g x (collapse (weight*(q-1 : ℕ)+big^x+z))
  | iterate {P c d v z} : A=P++c::List.replicate d .zero → raw c=v+1 → Correction q A g z →
      PrincipalClause s q A g x ((iterValue q d P v)^[x] z)

def PrincipalCover (s : LimitSteps) : Prop :=
  ∀ q A g, Normal (.phi q A g) → IsSuccLimit (raw (.phi q A g)) → ∀ x,
    PrincipalClause s q A g x (s.bracket (raw (.phi q A g)) x)

private theorem append_size (P R : List VT) : sizeOf (P++R)+1=sizeOf P+sizeOf R := by
  induction P with
  | nil => simp; omega
  | cons a P ih => simp only [List.cons_append,List.cons.sizeOf_spec]; omega

private theorem zeros_size (d : ℕ) : sizeOf (List.replicate d VT.zero)=2*d+1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [List.replicate_succ,List.cons.sizeOf_spec,VT.zero.sizeOf_spec,ih]; omega

private theorem plug_parent {q d P c b v} (hs : sizeOf v ≤ sizeOf c) :
    sizeOf (plug q P v .zero d) ≤ sizeOf (parent q d P c b)+3 := by
  cases d with
  | zero =>
    have ha := append_size P [v]
    have hb := append_size P [c]
    simp only [plug,parent,List.replicate_zero,VT.phi.sizeOf_spec,List.cons.sizeOf_spec,VT.zero.sizeOf_spec] at *
    omega
  | succ d =>
    have ha := append_size P (v::VT.zero::List.replicate d .zero)
    have hb := append_size P (c::List.replicate (d+1) .zero)
    simp only [plug,parent,VT.phi.sizeOf_spec,List.replicate_succ,List.cons.sizeOf_spec,VT.zero.sizeOf_spec] at *
    omega

private def allowance (k x : ℕ) := (k+x+30)*(x+3)
def clauseBudget (k x : ℕ) := (k+1)*allowance k x

theorem clauseBudget_primrec : Primrec₂ clauseBudget := by
  have add : Primrec₂ (fun k x : ℕ => k+x+30) := Primrec.nat_add.comp₂ Primrec.nat_add (.const 30)
  exact Primrec.nat_mul.comp₂ (Primrec.succ.comp₂ Primrec₂.left)
    (Primrec.nat_mul.comp₂ add (Primrec.nat_add.comp₂ Primrec₂.right (.const 3)))

private theorem allowance_mono {k l x y : ℕ} (hk : k≤l) (hx : x≤y) :
    allowance k x ≤ allowance l y := Nat.mul_le_mul (by omega) (by omega)

theorem clauseBudget_mono {k l x y : ℕ} (hk : k≤l) (hx : x≤y) :
    clauseBudget k x ≤ clauseBudget l y :=
  Nat.mul_le_mul (by omega) (allowance_mono hk hx)

private theorem budget_step {k l x : ℕ} (h : k < l) :
    clauseBudget k x+allowance l x ≤ clauseBudget l x := by
  have := Nat.mul_le_mul (show k+1 ≤ l by omega) (allowance_mono h.le (le_rfl : x≤x))
  change (k+1)*allowance k x+allowance l x ≤ (l+1)*allowance l x
  rw [Nat.succ_mul l]; exact Nat.add_le_add_right this _

private theorem allowance_le (k x : ℕ) : allowance k x ≤ clauseBudget k x :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem zero_tail (d : ℕ) (z : Ordinal.{0}) : pack (List.replicate d 0++[z]) = z := by
  induction d with
  | zero => simp [pack]
  | succ d ih => simpa only [List.replicate_succ,List.cons_append,pack,mul_zero,zero_add] using ih

private theorem room (k x : ℕ) : 2*k+2*x+30 ≤ allowance k x := by
  dsimp [allowance]; nlinarith

private theorem level_output (q x : ℕ) (z : VT) (hz : Normal z) :
    ∃ u : VT, Normal u ∧ raw u=collapse (weight*(q-1 : ℕ)+big^x+raw z) ∧
      sizeOf u ≤ q+2*x+sizeOf z+12 := by
  cases x with
  | zero =>
    obtain ⟨h,he,hs⟩ := plus_spec one_spec.1 hz
    refine ⟨.phi (q-1) [] (plus oneName z),by simp [Normal,h],?_,?_⟩
    · simp [raw_eq,polyValue,pack,he,one_spec.2,add_assoc]
    · simp [oneName] at hs ⊢; omega
  | succ d =>
    let A := oneName::List.replicate d VT.zero
    have hn : ∀ t ∈ A, Normal t := by
      intro t ht; rcases List.mem_cons.1 ht with rfl | ht
      · exact one_spec.1
      · obtain rfl := List.eq_of_mem_replicate ht; simp [Normal]
    refine ⟨.phi (q-1) A z,by rw [Normal]; exact ⟨hn,hz⟩,?_,?_⟩
    · simp only [raw_eq,polyValue,A,List.map_cons,List.map_replicate,one_spec.2,
        List.cons_append,pack,List.length_append,List.length_replicate,List.length_singleton,
        mul_one,show raw VT.zero=0 by rw [raw],zero_tail,add_assoc]
    · simp only [VT.phi.sizeOf_spec,A,List.cons.sizeOf_spec,zeros_size,oneName]
      simp; omega

/-- A uniform polynomial bounds one whole published rewrite, including all
recursive calls on coefficients and all inner iterates. Only the *shape*
of the local rules is assumed. -/
theorem name_bound_of_clauses (s : LimitSteps) (sumLaw : CantorSumLaw s) (cover : PrincipalCover s) :
    LimitNameBound s clauseBudget := by
  intro t
  induction t using VT.ind with
  | hz => intro _ hl; rw [raw] at hl; exact (hl.ne_bot rfl).elim
  | ha p r _ ih =>
    intro ht hl x
    have hn := ht
    rw [Normal] at hn
    have hr := (positive hn.2.2.1 hn.2.2.2.1).1
    have hm : IsSuccLimit (raw r) := by
      rw [raw,isSuccLimit_add_iff] at hl; exact hl.resolve_right (fun h => hr.ne' h.1)
    obtain ⟨u,hu,he,hs⟩ := ih hn.2.2.1 hm x
    obtain ⟨hv,he',hs'⟩ := prepend_spec hn.2.1 hn.1 hu
    refine ⟨_,hv,by rw [raw,sumLaw p r ht hm x,he',he],?_⟩
    let k := sizeOf (.add p r : VT)
    have hcost := budget_step (x := x) (show sizeOf r < k by simp [k])
    have hroom := room k x
    change _ ≤ clauseBudget k x
    have : 1+sizeOf p ≤ k := by simp [k]
    omega
  | hp q A g ih hg =>
    intro ht hl x
    let K := sizeOf (.phi q A g : VT)
    have hbudget := allowance_le K x
    have hroom := room K x
    have hn := ht
    rw [Normal] at hn
    have prove_case {y} (caseProof : PrincipalClause s q A g x y) :
        ∃ u, Normal u ∧ raw u=y ∧ sizeOf u ≤ clauseBudget (sizeOf (.phi q A g : VT)) x := by
      cases caseProof with
      | copies h =>
        obtain ⟨z,hz,he,hsize⟩ := correction_name ht h
        obtain ⟨hu,hr,hs⟩ := copies_spec z hz x
        refine ⟨_,hu,hr.trans (by rw [he]),(hs.trans ?_).trans hbudget⟩
        change sizeOf z ≤ K+10 at hsize
        have hh := Nat.mul_le_mul_left x (Nat.succ_le_succ hsize)
        dsimp [allowance]; nlinarith
      | constant h hm =>
        obtain ⟨v,hv,he,hs⟩ := hg hn.2 hm x
        obtain ⟨z,hz,he',hs'⟩ := correction_name ht h
        obtain ⟨hu,hr,hsize⟩ := plus_spec hv hz
        refine ⟨.phi q A (plus v z),by rw [Normal]; exact ⟨hn.1,hu⟩,by rw [raw_eq,hr,he,he'],?_⟩
        have hb := budget_step (x := x) (size_last_lt q A g)
        change clauseBudget (sizeOf g) x+allowance K x ≤ clauseBudget K x at hb
        change sizeOf z ≤ K+10 at hs'
        have hk : 1+sizeOf q+sizeOf A ≤ K := by simp [K]
        change _ ≤ clauseBudget K x
        simp only [VT.phi.sizeOf_spec]; omega
      | @coefficient P c d z hA hc hlim =>
        subst A
        obtain ⟨u,hu,he,hs⟩ := ih c (by simp) (hn.1 _ (by simp)) hlim x
        obtain ⟨w,hw,hwv,hws⟩ := correction_name ht hc
        have hnorm : ∀ v ∈ P++u::List.replicate d VT.zero, Normal v := by
          intro v hv; rcases List.mem_append.1 hv with hv | hv
          · exact hn.1 _ (List.mem_append_left _ hv)
          · rcases List.mem_cons.1 hv with rfl | hv
            · exact hu
            · obtain rfl := List.eq_of_mem_replicate hv; simp [Normal]
        refine ⟨.phi q (P++u::List.replicate d .zero) w,by rw [Normal]; exact ⟨hnorm,hw⟩,?_,?_⟩
        · simp only [raw_eq,List.map_append,List.map_cons,List.map_replicate,he,hwv,show raw VT.zero=0 by rw [raw]]
        · have hcsize : sizeOf c < K := size_arg_lt (by simp : c ∈ P++c::List.replicate d VT.zero)
          have hb := budget_step (x := x) hcsize
          have h1 := append_size P (u::List.replicate d VT.zero)
          have h2 := append_size P (c::List.replicate d VT.zero)
          change sizeOf w ≤ K+10 at hws
          have hk : 1+sizeOf q+sizeOf (P++c::List.replicate d VT.zero) ≤ K := by simp [K]
          change _ ≤ clauseBudget K x
          simp only [VT.phi.sizeOf_spec,List.cons.sizeOf_spec] at h1 h2 ⊢
          omega
      | level _ hc =>
        obtain ⟨w,hw,hv,hs⟩ := correction_name ht hc
        obtain ⟨u,hu,he,hsize⟩ := level_output q x w hw
        refine ⟨u,hu,he.trans (by rw [hv]),(hsize.trans ?_).trans hbudget⟩
        change sizeOf w ≤ K+10 at hs
        have : q ≤ K := by simp [K]; omega
        omega
      | @iterate P c d v z hA he hc =>
        subst A
        obtain ⟨w,hw,hv,hws⟩ := correction_name ht hc
        obtain ⟨c',hc',hcv,hcs,_⟩ := pred_name c (hn.1 _ (by simp)) he
        refine ⟨block q d P c' w x,block_normal (fun u hu => hn.1 u (List.mem_append_left _ hu)) hc' hw x,
          by rw [block_value,hv,hcv],?_⟩
        have h := block_size q d P c' w x
        have hcst : sizeOf (plug q P c' .zero d) ≤ K+3 := plug_parent (b := g) hcs
        have hm := Nat.mul_le_mul_left x hcst
        change sizeOf w ≤ K+10 at hws
        apply (h.trans ?_).trans hbudget
        dsimp [allowance]; nlinarith
    exact prove_case (cover q A g ht hl x)

theorem tree_sandwich_of_clauses (s : LimitSteps) (reg : LocalRegular s)
    (top : ∀ n, s.bracket limitOrdinal n = collapse (weight*n)) (sumLaw : CantorSumLaw s)
    (cover : PrincipalCover s) :
    ∀ᶠ n in Filter.atTop, treeNumber n ≤ hardy s limitOrdinal (96*n+100) ∧
      hardy s limitOrdinal n ≤ treeNumber (n+6) :=
  (tree_le_hardy_of_local_regular s reg).and
    (hardy_endpoint_le_TREE s top clauseBudget clauseBudget_primrec clauseBudget_mono
      (name_bound_of_clauses s sumLaw cover))

end
end TreeLean.FDW.Codes
