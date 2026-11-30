import TreeLean.Proof.PublishedHardyThreeColours
import TreeLean.Proof.PublishedHardyUnshifted
import TreeLean.C.MarkedHardyUpper
import TreeLean.Proof.PublishedHardyIncreasing
import TreeLean.C.CanonicalShiftSix

/-! The first two TREE moves put the residual below a fixed member of a
finite level. Short interior names finance the simulation at the predecessor
input. The older conditional comparisons at the end use an index-one
Bachmann premise refuted in PublishedHardyFirstMember. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section

private def level (k : ℕ) := collapse (weight*(k+2 : ℕ))
private def member (k i : ℕ) := buchholzSteps.bracket (level k) i

private theorem level_lim (k : ℕ) : IsSuccLimit (level k) := by
  rw [level,collapse_level]; exact eps_limit (levelBase_eps _ _)

private theorem level_below (k : ℕ) : level k < limitOrdinal := by
  rw [level,← buchholz_top]; exact buchholzSteps.lt _ (eps_limit top_epsilon) _

private theorem member_epsilon (k i : ℕ) : ω^(member k i) = member k i := by
  unfold member level
  rw [buchholz_level]
  apply high_candidate_epsilon _ (collapse_isLeast (W_mul_add_lt_omega (pow_lt_W goodOmega_omegaOne i)).le).1
  exact ((argument_ge_big k []).trans_eq (by simp only [argument,pack,add_zero])).trans le_self_add

private theorem cap_below_member (k j : ℕ) (hkj : k ≤ j+1) :
    Unshifted.value (C.FiniteLabel.cap k 0) < member j 2 := by
  let u := Unshifted.value VT.one
  have ep := member_epsilon j 2
  have pos := eps_pos ep
  have bound := (buchholzSteps.lt _ (level_lim j) 2).trans (level_below j)
  have me : member j 2 = collapse (weight*(j+1 : ℕ)+big^2) := buchholz_level _ _
  have absorbed : big + weight*(j+1 : ℕ) = weight*(j+1 : ℕ) := by
    apply (pow_principal goodOmega_omegaOne 2).add_eq_right_of_le
    · simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
    · exact (pow_lt_W goodOmega_omegaOne 2).le.trans (le_mul_left _ (by positivity))
  have cmp (q : ℕ) (hq : q ≤ j+1) (l : List Ordinal.{0}) (small : ∀ x ∈ l, x < member j 2)
      (short : pack l < big^2) : collapse (big+(weight*q+pack l)) < member j 2 := by
    have left := add_le_add_right (mul_le_mul_right (by exact_mod_cast hq :
      (q : Ordinal.{0}) ≤ (j+1 : ℕ)) weight) big
    rw [absorbed] at left
    have lt := (add_le_add_left left (pack l)).trans_lt ((add_lt_add_iff_left _).2 short)
    have aff := Unshifted.affordableV q small ep (bound.trans top_lt_big).le
    rw [me] at aff ⊢
    exact (collapse_lt_iff (by rwa [← add_assoc]) (W_mul_add_lt_omega (pow_lt_W goodOmega_omegaOne 2)).le).2 aff
  have hu : u < member j 2 := by
    change Unshifted.value (.phi 0 [] .zero) < _
    rw [Unshifted.value_phi,Unshifted.argV]
    exact cmp 0 (by omega) _ (by simpa [Unshifted.valZero] using pos)
      (by simpa [Unshifted.valZero,pack] using pow_pos' goodOmega_omegaOne 2)
  let A := [u,(0 : Ordinal.{0})]
  have smallA : ∀ v ∈ A, v < member j 2 := by simp [A,hu,pos]
  have short := pack_bound (fun v hv => ((smallA v hv).trans bound).trans top_lt_big)
  have capEq : Unshifted.value (C.FiniteLabel.cap k 0) = collapse (big+(weight*k+pack A)) := by
    simp only [C.FiniteLabel.cap,List.replicate_zero,Unshifted.value_phi,Unshifted.argV,List.cons_append,List.nil_append,
      List.map_cons,List.map_nil,Unshifted.valZero,A,u]
  rw [capEq]
  exact cmp _ hkj _ smallA short

private theorem simulation_from_member {k j m : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j+1) (hm : 3*k+60 ≤ m) :
    treeNumber (k+2) < hardy buchholzSteps (member j 2) m := by
  let t := C.FiniteLabel.cap k 0
  let b := Unshifted.value t
  have eps : ω^b = b := Unshifted.model.epsilon ..
  have eb := Unshifted.value_below t
  have omega_lt : ω < b := by simpa only [opow_one] using eps_opow_lt eps (eps_one_lt eps)
  have small : ω^(3 : Ordinal.{0}) < b := eps_opow_lt eps ((natCast_lt_omega0 3).trans omega_lt)
  let w := Term.add (Unshifted.write t) (.theta (numeral 3))
  have local_w : localTerm w := by
    refine ⟨Unshifted.local_write t, local_numeral 3, ?_⟩
    rw [denote_numeral]
    exact ((natCast_lt_omega0 3).trans omega0_lt_omegaOne).le.trans
      ((argument_ge_big 0 []).trans (by
        simpa only [argument,pack,add_zero] using
          (show weight*(0+1 : ℕ) ≤ endpoint from mul_le_mul_right (natCast_lt_omega0 1).le _)))
  have den : denote w = b+ω^(3 : Ordinal.{0}) := by
    simp only [w, denote, denote_numeral, collapse_nat, Unshifted.value, b]; norm_num
  have cheap : PublishedHardy.cost w ≤ m := (Unshifted.cap_checkpoint_cost k).trans hm
  have cb := cap_below_member k j hkj
  have bound := (buchholzSteps.lt _ (level_lim j) 2).trans (level_below j)
  obtain ⟨y,hy,go⟩ := hits_term buchholzSteps buchholz_local_regular local_w bound.le
    (den ▸ (eps_principal (member_epsilon j 2) cb (small.trans cb)).le) cheap
  rw [den] at go
  have payment := C.OneLabel.Marked.hits_block (e := b) (v := 1)
    (by rwa [eps]) (eps_one_lt top_epsilon) (by rwa [eps,mul_one])
    (by simpa only [eps] using small.le) y
  rw [eps,mul_one,show hardy buchholzSteps (ω^(3 : Ordinal.{0})) y = fgh 3 y by
    simpa using congrFun (C.OneLabel.Marked.finite_power_eval 3) y,
      show fgh 3 y = (fgh 2)^[y] y from fgh_nat_succ 2 y] at payment
  rw [member,(go.trans payment).same_output]
  let A := C.OneLabel.reserve (C.OneLabel.clock (C.FiniteLabel.clockInput k 1) 1)
  have infl (z : ℕ) (hz : 2 ≤ z) : z+1 ≤ fgh 2 z := by
    rw [fgh_two]; have h := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2) hz); omega
  have absorb : A ≤ (fgh 2)^[6] y := GapOne.reserve_le_six_iterates (by omega) (by omega) _
    infl (fun z _ => (fgh_two z).ge)
  have mono := canonical_iter_mono infl (show 2 ≤ y by omega)
  let v := (fgh 2)^[6] y
  have large : y ≤ v := mono (by decide : 0 ≤ 6)
  have pp : 2^8 ≤ 2^v := Nat.pow_le_pow_right (by decide) (by omega)
  have seven : (fgh 2)^[7] y = 2^v*v := by rw [Function.iterate_succ_apply',fgh_two]
  have fuel : 32*A+100+32*0 ≤ (fgh 2)^[y] y := by
    apply le_trans _ (mono (by omega : 7 ≤ y))
    change _ ≤ (fgh 2)^[7] y
    rw [seven]
    have := Nat.mul_le_mul_right v pp
    change A ≤ v at absorb
    omega
  obtain ⟨l,hl,cap,count⟩ := Gc_witness 7 A 0 t.repr
  have out := Unshifted.length_bound hl b eb.le (fun s hs => by
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hs
    exact Unshifted.model.image_gap (hl.1 j hj).1 (C.FiniteLabel.cap_nf ..) (cap _ (List.getElem_mem _)) 32) _ fuel
  obtain ⟨M,maxM,_,_⟩ := C.FiniteLabel.weak_tree_sandwich k 1
  obtain ⟨xs,hxs,hlen⟩ := maxM.1
  have residual := GapOne.weak_length_at_cap hk hxs
  rw [hlen] at residual
  have sim := GapOne.residual_length_at_cap k (C.FiniteLabel.clockInput k 1)
  change _ ≤ 1 + Gc 7 A 0 t.repr at sim
  rw [← count] at sim
  have hmax : C.FiniteLabel.maxLength (k+1) 1 = M := maxM.csSup_eq
  rw [treeNumber_succ (k+1),hmax]
  omega

/-- For a checkpoint strictly below the current position, strict interior
regularity forces at least one successor step before the checkpoint. -/
theorem hit_relative {t : Term true} {a : Ordinal.{0}} {x : ℕ}
    (ha : a < limitOrdinal) (lt : termValue collapse t < a) (budget : PublishedHardy.cost t ≤ x) :
    ∃ y > x, Hits buchholzSteps a x (termValue collapse t) y := by
  induction a using Ordinal.limitRecOn generalizing x with
  | zero => exact (not_lt_zero lt).elim
  | add_one a ih =>
    rcases (lt_succ_iff.1 lt).lt_or_eq with h | h
    · obtain ⟨y,hy,go⟩ := ih ((lt_add_one _).trans ha) h (budget.trans (Nat.le_succ _))
      exact ⟨y,by omega,.succ go⟩
    · exact ⟨_,Nat.lt_succ_self _,.succ (h ▸ Hits.refl ..)⟩
  | limit a hl ih =>
    have step := buchholzSteps.lt a hl x
    obtain ⟨y,hy,go⟩ := ih _ step (step.trans ha) (buchholz_strict_below ha hl t lt x budget) budget
    exact ⟨y,hy,.limit hl go⟩

private def memberTerm (k d : ℕ) : Term true := .theta (.row rfl k d false (.theta .zero))

private theorem memberTerm_value (k d : ℕ) :
    termValue collapse (memberTerm k d) = collapse (weight*k+big^(d+1)) := by
  simp only [memberTerm,termValue,collapse_zero,ite_eq_left (one_lt_Omega goodOmega_omegaOne),mul_one,Bool.false_eq_true,ite_false,add_zero]

private theorem double_at_member (j x : ℕ) (hx : 3 ≤ x) :
    2*x ≤ hardy buchholzSteps (member j 2) x := by
  let t : Term true := .theta (.theta .zero)
  have name : termValue collapse t = ω := by
    simpa only [t,termValue,collapse_zero,Nat.cast_one,opow_one] using collapse_nat 1
  have lim := member_epsilon j 2
  have lt : ω < member j 2 := by simpa only [opow_one] using eps_opow_lt lim (eps_one_lt lim)
  obtain ⟨y,hy,go⟩ := hit_relative ((buchholzSteps.lt _ (level_lim j) 2).trans (level_below j))
    (t := t) (x := x) (name ▸ lt) (by simpa only [t,PublishedHardy.cost] using hx)
  rw [name] at go
  change Hits buchholzSteps (member j 2) x ω y at go
  have eval : hardy buchholzSteps ω y = 2*y := by
    have h := congrFun (C.OneLabel.Marked.finite_power_eval 1) y
    simpa only [Nat.cast_one,opow_one,fgh_one] using h
  rw [go.same_output,eval]
  omega

private theorem eps_mul_lt {a b c : Ordinal.{0}} (ep : ω^c=c) (ha : a<c) (hb : b<c) : a*b<c := by
  have h := isPrincipal_mul_omega0_opow_opow c
  rw [ep,ep] at h
  exact h ha hb

private theorem four_copies_pay (j x : ℕ) (hx : 5 ≤ x) :
    ∃ y ≥ 16*x, Hits buchholzSteps (member j 2*x) x (member j 2) y := by
  let b := member j 2
  have ep := member_epsilon j 2
  have below := (buchholzSteps.lt _ (level_lim j) 2).trans (level_below j)
  have run (m i : ℕ) (hm : 3 ≤ m) :
      ∃ y ≥ 2^i*m, Hits buchholzSteps (b*(i+1 : ℕ)) m b y := by
    induction i generalizing m with
    | zero => exact ⟨m,by simp,by simpa using Hits.refl (s := buchholzSteps) b m⟩
    | succ i ih =>
      let z := hardy buchholzSteps b m
      have grow : 2*m ≤ z := double_at_member j m hm
      have small : b*(i+1 : ℕ) < limitOrdinal := eps_mul_lt top_epsilon below
        ((natCast_lt_omega0 _).trans (by simpa only [opow_one] using eps_opow_lt top_epsilon (eps_one_lt top_epsilon)))
      have pay := C.OneLabel.Marked.hits_block (e := b) (a := b) (v := (i+1 : ℕ))
        (ep ▸ below) ((natCast_lt_omega0 _).trans (by simpa only [opow_one] using eps_opow_lt top_epsilon (eps_one_lt top_epsilon)))
        (by rwa [ep]) ep.ge m
      rw [ep] at pay
      obtain ⟨y,hy,go⟩ := ih z (by omega)
      refine ⟨y,?_,?_⟩
      · apply le_trans _ hy
        simpa only [pow_succ,Nat.mul_assoc] using Nat.mul_le_mul_left (2^i) grow
      · simpa only [Nat.cast_succ,mul_add_one] using pay.trans go
  obtain ⟨i,hi⟩ : ∃ i, x=i+1 := ⟨x-1,by omega⟩
  obtain ⟨y,hy,go⟩ := run x i (by omega)
  exact ⟨y,(Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0<2) (show 4 ≤ i by omega))).trans hy,by rwa [← hi] at go⟩

/-- A distinct higher epsilon number has the same interior cost as the
second member. Reaching it strictly raises the clock from three to four. -/
private theorem higher_marker (j : ℕ) :
    ∃ t : Term true, PublishedHardy.cost t = 3 ∧
      member j 2 * ω < termValue collapse t ∧ termValue collapse t < level j := by
  let P := weight*(j+1 : ℕ)+big^2
  let a := P+1
  let t : Term true := .theta (.row rfl (j+1) 1 true (.theta .zero))
  have name : termValue collapse t = collapse a := by
    simp only [t,termValue,collapse_zero,ite_eq_left (one_lt_Omega goodOmega_omegaOne),ite_true,mul_one,a,P,add_assoc]
  have hp : big^2+1 < weight := (succ_le_iff.2 (pow_lt_pow' goodOmega_omegaOne (show 2 < 3 by decide))).trans_lt (pow_lt_W goodOmega_omegaOne 3)
  have lt : a < weight*(j+2 : ℕ) := by
    simpa only [a,P,add_assoc] using (W_mul_add_lt_succ (i := j+1) hp)
  have eb : weight*(j+2 : ℕ) ≤ endpoint := mul_le_mul_right (natCast_lt_omega0 _).le _
  have ca := (collapse_isLeast (lt.le.trans eb)).1
  have high : big ≤ P := ((argument_ge_big j []).trans_eq (by simp only [argument,pack,add_zero])).trans le_self_add
  have ea := high_candidate_epsilon (high.trans (lt_add_one P).le) ca
  have levelE : ω^(level j) = level j := by rw [level,collapse_level]; exact levelBase_eps _ _
  have digits {b : Ordinal.{0}} (ep : ω^b=b) : DD big b P :=
    .add (DD.W_mul goodOmega_omegaOne _) (by simpa only [mul_one] using DD.pow_mul goodOmega_omegaOne 2 (eps_one_lt ep))
  have low : member j 2 < collapse a := by
    rw [member,level,buchholz_level]
    exact ca.2.2.2 P (lt_add_one P) (dd_affordable ((lt_add_one P).le.trans (lt.le.trans eb)) ea ca.1.le (digits ea))
  refine ⟨t,rfl,name ▸ eps_mul_lt ea low (by simpa only [opow_one] using eps_opow_lt ea (eps_one_lt ea)),?_⟩
  rw [name]
  apply (collapse_lt_iff lt eb).2
  exact dd_affordable (lt.le.trans eb) levelE (level_below j |>.trans top_lt_big).le
    (.add (digits levelE) (.base (eps_one_lt levelE)))

/-- After the endpoint step the level is fixed. An interior name of cost four
reaches the next additive principal above the second member. -/
theorem ordinary_TREE_lt_buchholz_pred_from_four {n : ℕ} (hn : 4 ≤ n) :
    treeNumber n < hardy buchholzSteps limitOrdinal (n-1) := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+3 := ⟨n-3,by omega⟩
  let x := j+2
  let b := member j 2
  have ep := member_epsilon j 2
  have below := (buchholzSteps.lt _ (level_lim j) 2).trans (level_below j)
  have name : termValue collapse (.theta (memberTerm (j+1) 1)) = b*ω := by
    rw [termValue,memberTerm_value,collapse_high_value]
    · rw [show b = collapse (weight*(j+1 : ℕ)+big^2) from buchholz_level _ _]
    · exact ((argument_ge_big j []).trans_eq (by simp only [argument,pack,add_zero])).trans le_self_add
    · exact (W_mul_add_lt_omega (pow_lt_W goodOmega_omegaOne 2)).le
  have levelE : ω^(level j) = level j := by rw [level,collapse_level]; exact levelBase_eps _ _
  have bl := buchholzSteps.lt _ (level_lim j) 2
  have bw : b*ω < level j := eps_mul_lt levelE bl (by simpa only [opow_one] using eps_opow_lt levelE (eps_one_lt levelE))
  obtain ⟨t,price,above,belowLevel⟩ := higher_marker j
  obtain ⟨u,hu,first⟩ := hit_relative (level_below j) belowLevel (x := x) (by rw [price]; dsimp [x]; omega)
  obtain ⟨y,hy,second⟩ := hit_relative (belowLevel.trans (level_below j)) (name ▸ above) (x := u)
    (by change 4 ≤ u; dsimp [x] at hu; omega)
  rw [name] at second
  have go := first.trans second
  have lim : IsSuccLimit (b*ω) := isSuccLimit_mul_right (eps_pos ep) isSuccLimit_omega0
  have rule := buchholz_succ_power b (by rw [ep]; exact bw.trans (level_below j)) y
  rw [ep] at rule
  obtain ⟨z,hz,finish⟩ := four_copies_pay j y (by dsimp [x] at hu; omega)
  have paid : Hits buchholzSteps (b*ω) y b z := .limit lim (rule ▸ finish)
  rw [show j+3-1=x by dsimp [x],hardy_limit _ (eps_limit top_epsilon),buchholz_top]
  change _ < hardy buchholzSteps (level j) x
  rw [(go.trans paid).same_output]
  apply simulation_from_member (k := j+1) (by omega) le_rfl
  dsimp [x] at hu
  omega

end
end TreeLean.FDW
