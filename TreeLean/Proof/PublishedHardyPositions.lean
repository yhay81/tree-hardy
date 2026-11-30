import TreeLean.Proof.PublishedHardyIteratedNorm

/-! Ordinal positions of the digits used in a fundamental-sequence step. -/

namespace TreeLean.FDW.Codes
open Ordinal Order Theta OrdinaryDiagonal
noncomputable section

theorem pack_append (P S : List Ordinal.{0}) :
    pack (P++S) = big^S.length*pack P + pack S := by
  induction P with
  | nil => simp [pack]
  | cons p P ih =>
    simp only [List.cons_append,pack,List.length_append,ih,mul_add,← mul_assoc,← pow_add,add_assoc]
    rw [Nat.add_comm P.length S.length]

def highPart (q k : ℕ) (P : List Ordinal.{0}) := weight*q+big^k*pack P

theorem prefix_multiple (q k : ℕ) (P : List Ordinal.{0}) : big^k ∣ highPart q k P :=
  ⟨weight*q+pack P,by rw [highPart,mul_add,← mul_assoc,pow_mul_W]⟩

theorem prefix_value (q d : ℕ) (P : List Ordinal.{0}) (c g : Ordinal.{0}) :
    polyValue q (P++c::List.replicate d 0) g = highPart q (d+2) P+big^(d+1)*c+g := by
  have hz (k : ℕ) : pack (List.replicate k 0 ++ [g])=g := by
    induction k with
    | zero => simp [pack]
    | succ k ih => simpa only [List.replicate_succ,List.cons_append,pack,mul_zero,zero_add] using ih
  simp only [polyValue,List.append_assoc,pack_append P,List.cons_append,List.length_cons,List.length_append,
    List.length_replicate,List.length_nil,Nat.zero_add,pack,hz,highPart,add_assoc]

theorem arg_position (q d : ℕ) (P : List VT) (c g : VT) :
    arg q (P++c::List.replicate d .zero) g = highPart q (d+2) (P.map raw)+big^(d+1)*raw c+raw g := by
  simp only [poly_arg,List.map_append,List.map_cons,List.map_replicate,show raw .zero=0 by rw [raw],prefix_value]

theorem iter_position (q d : ℕ) (P : List VT) (c u : Ordinal.{0}) :
    iterValue q d P c u = collapse (highPart q (d+2) (P.map raw)+big^(d+1)*c+big^d*u) := by
  cases d with
  | zero => simp only [iterValue,ite_true,pow_zero,one_mul]; exact congrArg collapse (prefix_value q 0 (P.map raw) c u)
  | succ d =>
    simp only [iterValue,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,polyValue,List.append_assoc,
      pack_append (P.map raw),List.cons_append,List.length_cons,List.length_append,List.length_replicate,
      List.length_nil,Nat.zero_add,pack,highPart,add_assoc]
    have hz : pack (List.replicate d 0 ++ [0])=0 := by
      induction d with
      | zero => simp [pack]
      | succ d ih => simpa only [List.replicate_succ,List.cons_append,pack,mul_zero,zero_add] using ih
    rw [hz,add_zero]

theorem monomial_brackets (q d : ℕ) :
    IsSuccLimit (collapse (weight*q+big^(d+1))) ∧ collapse (weight*q+big^(d+1)) ≤ limitOrdinal ∧
    ∀ j, buchholzSteps.bracket (collapse (weight*q+big^(d+1))) j = (iterValue q d [] 0)^[j] 0 := by
  let one := VT.phi 0 [] .zero
  let t := parent q d [] one .zero
  have ho : raw one=1 := by simp [one,raw,pack,collapse_zero]
  have hn : Normal t := by
    simp only [t,parent,Normal,List.nil_append,List.mem_cons,one,and_true]
    intro a ha
    rcases ha with rfl|ha
    · simp [Normal]
    · obtain rfl := (List.mem_replicate.1 ha).2; simp [Normal]
  have he : arg q ([]++one::List.replicate d .zero) .zero=weight*q+big^(d+1) := by
    rw [arg_position]; simp [highPart,pack,raw,ho]
  have val : raw t=collapse (weight*q+big^(d+1)) := by simp only [t,parent,raw_phi,he]
  have keybound : weight*q+big^(d+1) ≤ endpoint := W_mul_add_lt_omega (pow_lt_W goodOmega_omegaOne _ ) |>.le
  have hbig : big ≤ weight*q+big^(d+1) := (show big ≤ big^(d+1) by
    simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (show 1≤d+1 by omega)).trans le_add_self
  have lim := eps_limit (high_candidate_epsilon hbig (collapse_isLeast keybound).1)
  have fit (j : ℕ) : buchholzSteps.bracket (collapse (weight*q+big^(d+1))) j =
      (iterValue q d [] 0)^[j] 0 := by
    rw [← val,buchholz_rule hn (val ▸ lim)]
    simp only [t,parent,nameOutput]
    have np : ¬ ∃ v : Ordinal.{0}, raw .zero=v+1 := by rintro ⟨v,h⟩; rw [raw] at h; exact (zero_le.trans_lt (lt_add_one v)).ne h
    have hp : ∃ v, raw one=v+1 := ⟨0,by simpa using ho⟩
    have eh : hp.choose=0 := succ_injective (hp.choose_spec.symm.trans (by simpa using ho : raw one=0+1))
    simp only [principalOutput,dite_eq_right np,dite_true]
    change (upperPart buchholzSteps q j _ .zero (show Normal (.phi q ([]++one::List.replicate d .zero) .zero) from hn) 0 .zero _).1 = _
    refine (upperPart_tail_eq buchholzSteps q j _ .zero (.digit [] one d (by simp [one]))).trans ?_
    simp only [upperPart,dite_eq_left hp,eh]
  exact ⟨lim,val ▸ (raw_below t).le,fit⟩

theorem monomial_strict (q d : ℕ) : StrictAt (collapse (weight*q+big^(d+1))) := by
  obtain ⟨lim,below,fit⟩ := monomial_brackets q d
  have keybound : weight*q+big^(d+1) ≤ endpoint := (W_mul_add_lt_omega (i := q) (pow_lt_W goodOmega_omegaOne (d+1))).le
  have mult : big^(d+1) ∣ weight*q := ⟨_,by rw [← mul_assoc,pow_mul_W]⟩
  suffices result : StrictAt (collapse (weight*q+big^(d+1)+0)) by simpa using result
  apply strictAt_iteration mult (by simpa using keybound) (by simpa only [add_zero] using below) (by simpa using lim) (controls_zero _)
  · simpa using fit 0
  · intro n
    simp only [add_zero,fit,Function.iterate_succ_apply',iter_position,List.map_nil,highPart,pack,mul_zero,add_zero]

end
end TreeLean.FDW.Codes
