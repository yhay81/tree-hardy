import TreeLean.Proof.PublishedHardyThreshold

/-! FDW 2024, Definitions 2.2, 4.1, 4.4, 6.2, 6.6 and 10.1 on the TREE interval.
Clause 6.2(5) applies to a countable collapse even when its raw argument has
terminal part Ω, as in the computation after Lemma 6.9. The printed leading
quantifier of 6.2 excludes such raw arguments.
All raw collapse evaluations on the interval use the Section 3 minimum. The
witness for FIX can range over the full domain of the published collapse. -/

namespace TreeLean.FDW.Published
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section
open Classical

/-- In Definition 6.2 the raw monomials Ω^(d+1) are outside the printed
quantifier τ(ξ) < Ω. Their countable collapses still need fundamental sequences. -/
theorem monomial_terminal (d : ℕ) :
    (OmegaForm.digit (.atom ((d : Ordinal.{0})+1)) 1 (.atom 0)).terminal = big := by
  have one : ∃ p : Ordinal.{0}, 1=p+1 := ⟨0,(zero_add 1).symm⟩
  simp [OmegaForm.terminal,OmegaForm.value,one]

/-- The Ω-multiple left after removing the countable constant. In the digit
case the displayed position is the least nonzero one. -/
inductive Multiple where
  | level (q : ℕ)
  | digit (higher : Ordinal.{0}) (d : ℕ) (c : Ordinal.{0})

def Multiple.value : Multiple → Ordinal.{0}
  | .level q => weight*q
  | .digit V d c => V+big^(d+1)*c

def Multiple.valid : Multiple → Prop
  | .level _ => True
  | .digit V d c => big^(d+2) ∣ V ∧ 0<c ∧ c<big

/-- The three coefficient tests are ξ[1]* < τ and ξ* = τ. -/
def Fixed (D : Set Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) (ξ one τ : Ordinal.{0}) : Prop :=
  affordable one τ ∧ ¬ affordable ξ τ ∧ affordable ξ (τ+1) ∧ ∃ b ∈ D, ξ<b ∧ f b=τ

/-- Def. 6.6(2), the Ω^ω level, and the two possibilities at a finite power.
In the last case a FIX of the positive digit can occur only with zero constant. -/
def Multiple.step (s : LimitSteps) (D : Set Ordinal.{0}) (f eval : Ordinal.{0} → Ordinal.{0})
    (g z : Ordinal.{0}) (n : ℕ) : Multiple → Ordinal.{0}
  | .level 0 => z*n
  | .level (q+1) => eval (weight*q+big^n+z)
  | .digit V d c =>
    if h : ∃ v, c=v+1 then
      (fun u => eval (V+big^(d+1)*h.choose+big^d*u))^[n] z
    else
      let seed := if g=0 ∧ Fixed D f (V+big^(d+1)*c+g) (V+big^(d+1)) c then c else z
      eval (V+big^(d+1)*s.bracket c n+seed)

/-- Split ξ = U+g as in Section 6. The successor and FIX branches discard
the constant and retain its correction. The ordinary limit constant recurses. -/
def principalStep (s : LimitSteps) (D : Set Ordinal.{0}) (f eval : Ordinal.{0} → Ordinal.{0})
    (U : Multiple) (g : Ordinal.{0}) (n : ℕ) : Ordinal.{0} :=
  if h : ∃ v, g=v+1 then U.step s D f eval g (eval (U.value+h.choose)) n
  else if g=0 then U.step s D f eval g 0 n
  else if Fixed D f (U.value+g) (U.value+1) g then U.step s D f eval g g n
  else eval (U.value+s.bracket g n)

def Multiple.ofTail (q : ℕ) {A : List VT} : PolynomialTail A → Multiple
  | .empty _ => .level q
  | .digit P c d _ => .digit (highPart q (d+2) (P.map raw)) d (raw c)

private theorem valid {q A g} (hn : Normal (.phi q A g)) (t : PolynomialTail A) :
    (Multiple.ofTail q t).valid := by
  cases t with
  | empty => trivial
  | digit P c d nz =>
    rw [Normal] at hn
    exact ⟨prefix_multiple ..,(positive (hn.1 c (by simp)) nz).1,(raw_below _).trans top_lt_big⟩

private theorem raw_value (q : ℕ) {A : List VT} (t : PolynomialTail A) (v : Ordinal.{0}) :
    polyValue q (A.map raw) v = (Multiple.ofTail q t).value+v := by
  cases t with
  | empty d =>
    have hz (k : ℕ) : pack (List.replicate k 0 ++ [v])=v := by
      induction k with
      | zero => simp [pack]
      | succ k ih => simp only [List.replicate_succ,List.cons_append,pack,mul_zero,zero_add,ih]
    simp only [polyValue,List.map_replicate,show raw .zero=0 by rw [raw],hz,Multiple.ofTail,Multiple.value]
  | digit P c d nz =>
    simp only [List.map_append,List.map_cons,List.map_replicate,show raw .zero=0 by rw [raw],
      prefix_value,Multiple.ofTail,Multiple.value]

/-- The paper's global collapse, restricted to the raw interval by the
candidate minimum. Injectivity is used only to identify the later FIX witness. -/
structure CollapseOn (D : Set Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) : Prop where
  domain : Set.Iic endpoint ⊆ D
  least : ∀ a ≤ endpoint, IsLeast (candidates f a) (f a)
  inj : Set.InjOn f D
  principal : ∀ a ∈ D, ∃ e : Ordinal.{0}, f a=ω^e

private theorem fix_iff {D f} (F : CollapseOn D f) {t : VT} (ht : Normal t) (a u : Ordinal.{0}) :
    fixTest a u t ↔ Fixed D f a u (raw t) := by
  unfold fixTest Fixed
  rw [later_witness F.domain (agrees_of_least_candidates F.least) F.inj F.principal t ht a]

private theorem upper_eq {D f} (F : CollapseOn D f) (s : LimitSteps) {q A g z}
    (hn : Normal (.phi q A g)) (cr : Correction q A g z) (tail : PolynomialTail A) (n : ℕ) :
    (upperPart s q n A g hn z cr tail).1 = (Multiple.ofTail q tail).step s D f collapse (raw g) z n := by
  cases tail with
  | empty d =>
    cases q <;> simp [upperPart,Multiple.ofTail,Multiple.step]
  | digit P c d nz =>
    let V := highPart q (d+2) (P.map raw)
    have h := hn
    rw [Normal] at h
    have zero : g=.zero ↔ raw g=0 := ⟨fun h => by rw [h,raw],fun hz => by
      by_contra ng; exact (positive h.2 ng).1.ne' hz⟩
    have test : fixTest (arg q (P++c::List.replicate d .zero) g)
        (polyValue q (P.map raw++1::List.replicate d 0) 0) c ↔
        Fixed D f (V+big^(d+1)*raw c+raw g) (V+big^(d+1)) (raw c) := by
      rw [fix_iff F (h.1 c (by simp)),arg_position,prefix_value,mul_one,add_zero]
    by_cases pred : ∃ v, raw c=v+1
    · simp only [upperPart,dite_eq_left pred,Multiple.ofTail,Multiple.step]
      have eq : iterValue q d P pred.choose = fun u => collapse (V+big^(d+1)*pred.choose+big^d*u) :=
        funext (fun _ => iter_position ..)
      rw [eq]
    · by_cases fx : g=.zero ∧ fixTest (arg q (P++c::List.replicate d .zero) g)
          (polyValue q (P.map raw++1::List.replicate d 0) 0) c
      · have fx' := (and_congr zero test).1 fx
        dsimp only [V] at fx'
        simp only [upperPart,dite_eq_right pred,dite_eq_left fx,Multiple.ofTail,Multiple.step,ite_eq_left fx']
        rw [prefix_value]
      · have fx' := mt (and_congr zero test).2 fx
        dsimp only [V] at fx'
        simp only [upperPart,dite_eq_right pred,dite_eq_right fx,Multiple.ofTail,Multiple.step,ite_eq_right fx']
        rw [prefix_value]

theorem principal_eq {D f} (F : CollapseOn D f) (s : LimitSteps) {q A g}
    (hn : Normal (.phi q A g)) (n : ℕ) :
    (principalOutput s q A g hn n).1 =
      principalStep s D f collapse (Multiple.ofTail q (polynomialTail A)) (raw g) n := by
  let tail := polynomialTail A
  have key := raw_value q tail
  have val : arg q A g=(Multiple.ofTail q tail).value+raw g := (poly_arg ..).trans (key _)
  have hg := hn
  rw [Normal] at hg
  by_cases pred : ∃ v, raw g=v+1
  · simp only [principalOutput,principalStep,dite_eq_left pred,upper_eq F,key,tail]
  · by_cases gz : g=.zero
    · have rz : raw g=0 := by rw [gz,raw]
      simp only [principalOutput,principalStep,dite_eq_right pred,dite_eq_left gz,ite_eq_left rz,upper_eq F]
    · have rz := (positive hg.2 gz).1.ne'
      have test : fixTest (arg q A g) (polyValue q (A.map raw) 1) g ↔
          Fixed D f ((Multiple.ofTail q tail).value+raw g) ((Multiple.ofTail q tail).value+1) (raw g) :=
        (fix_iff F hg.2 _ _).trans (by rw [val,key])
      dsimp only [tail] at test
      by_cases yes : fixTest (arg q A g) (polyValue q (A.map raw) 1) g
      · simp only [principalOutput,principalStep,dite_eq_right pred,dite_eq_right gz,ite_eq_right rz,
          dite_eq_left yes,ite_eq_left (test.1 yes),upper_eq F]
      · simp only [principalOutput,principalStep,dite_eq_right pred,dite_eq_right gz,ite_eq_right rz,
          dite_eq_right yes,ite_eq_right (mt test.2 yes)]
        simp only [add_zero,key]; rfl

private theorem add_below {v w : Ordinal.{0}} (hv : v<endpoint) (hw : w<weight) : v+w<endpoint := by
  obtain ⟨q,r,hr,he⟩ := exists_decomp goodOmega_omegaOne hv
  rw [he,add_assoc]
  exact W_mul_add_lt_omega (principal_weight hr hw)

private theorem power_digit {c : Ordinal.{0}} (d : ℕ) (hc : c<big) : big^d*c < weight := by
  have h := mul_lt_mul_of_pos_left hc (pow_pos' goodOmega_omegaOne d)
  rw [← pow_succ] at h
  exact h.trans (pow_lt_W goodOmega_omegaOne _)

private theorem limit_of_ne {v : Ordinal.{0}} (hz : v≠0) (hp : ¬ ∃ u, v=u+1) : IsSuccLimit v := by
  rcases zero_or_succ_or_isSuccLimit v with h | ⟨u,h⟩ | h
  · exact (hz h).elim
  · exact (hp ⟨u,h.symm⟩).elim
  · exact h

/-- Every intermediate argument, including each iterate, stays in the raw
interval. The external and local collapses therefore evaluate the same step. -/
private theorem step_local {D f} (F : CollapseOn D f) (s : LimitSteps) (U : Multiple) (hu : U.valid)
    (room : U.value < endpoint) (g z : Ordinal.{0}) (small : z<big) (n : ℕ) :
    U.step s D f f g z n = U.step s D f collapse g z n := by
  have eq := agrees_of_least_candidates F.least
  have bigW : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
  cases U with
  | level q =>
    cases q with
    | zero => rfl
    | succ q =>
      apply eq
      rw [add_assoc]
      exact (W_mul_add_lt_omega (principal_weight (pow_lt_W goodOmega_omegaOne n) (small.trans bigW))).le
  | digit V d c =>
    obtain ⟨_,pos,hc⟩ := hu
    have hV := (le_self_add : V ≤ V+big^(d+1)*c).trans_lt room
    by_cases pr : ∃ u, c=u+1
    · simp only [Multiple.step,dite_eq_left pr]
      have pred : pr.choose<big := (lt_add_one pr.choose).trans (pr.choose_spec ▸ hc)
      induction n generalizing z with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
        have hk := add_below (add_below hV (power_digit (d+1) pred)) (power_digit d small)
        rw [eq _ hk.le]
        exact ih _ (collapse_countable _)
    · have lim := limit_of_ne pos.ne' pr
      have hs := (s.lt _ lim n).trans hc
      simp only [Multiple.step,dite_eq_right pr]
      apply eq
      apply (add_below (add_below hV (power_digit _ hs)) _).le
      split <;> first | exact hc.trans bigW | exact small.trans bigW

private theorem principal_local {D f} (F : CollapseOn D f) (s : LimitSteps) (U : Multiple)
    (hu : U.valid) (g : Ordinal.{0}) (hg : g<big) (room : U.value+g<endpoint) (n : ℕ) :
    principalStep s D f f U g n = principalStep s D f collapse U g n := by
  have eq := agrees_of_least_candidates F.least
  have hU := (le_self_add : U.value ≤ U.value+g).trans_lt room
  by_cases pr : ∃ v, g=v+1
  · have hk := ((add_lt_add_iff_left U.value).2 ((lt_add_one pr.choose).trans_eq pr.choose_spec.symm)).trans room
    simp only [principalStep,dite_eq_left pr,eq _ hk.le]
    exact step_local F s U hu hU _ _ (collapse_countable _) n
  · by_cases zero : g=0
    · simp only [principalStep,dite_eq_right pr,ite_eq_left zero]
      exact step_local F s U hu hU _ _ (Omega_pos goodOmega_omegaOne) n
    · simp only [principalStep,dite_eq_right pr,ite_eq_right zero]
      split
      · exact step_local F s U hu hU _ _ hg n
      · exact eq _ (((add_lt_add_iff_left U.value).2 (s.lt _ (limit_of_ne zero pr) n)).trans room).le

/-- Each concrete principal bracket actually computes the ordinal recursion
above, for any presentation of the Section 3 collapse. Normal names exhaust
the interval, and the assertion also includes the successor principal 1. -/
theorem realizes_principal {D f} (F : CollapseOn D f) {q A g}
    (hn : Normal (.phi q A g)) (n : ℕ) :
    buchholzSteps.bracket (f (arg q A g)) n =
      principalStep buchholzSteps D f f (Multiple.ofTail q (polynomialTail A)) (raw g) n := by
  let U := Multiple.ofTail q (polynomialTail A)
  have key : arg q A g=U.value+raw g := (poly_arg ..).trans (raw_value ..)
  have room : arg q A g < endpoint := below q (small (l := A++[g]))
  rw [agrees_of_least_candidates F.least _ room.le,← raw_phi,buchholz_principal_all _ _ _ hn,
    principal_eq F]
  exact (principal_local F buchholzSteps U (valid hn _) _ ((raw_below g).trans top_lt_big)
    (key ▸ room) n).symm

/-- The interval collapse itself supplies the minimum and the FIX witness
when only local data are available. -/
theorem interval_collapse : CollapseOn (Set.Iic endpoint) collapse :=
  ⟨fun _ h => h, fun _ h => collapse_isLeast h, collapse_injective_on,
   fun _ h => (collapse_isLeast h).1.2.1⟩

/-- The recursive clauses of Definitions 6.2 and 6.6 on the ordinal forms
needed by TREE, with the scope of 6.2(5) specified above.
The endpoint clause is the uncorrected substitution at Ω^ω·ω. -/
structure BracketsOn (s : LimitSteps) (D : Set Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) : Prop where
  zero : ∀ n, s.bracket 0 n=0
  succ : ∀ a, a+1<limitOrdinal → ∀ n, s.bracket (a+1) n=a
  sum : ∀ e r : Ordinal.{0}, IsSuccLimit r → ω^e+r < ω^e*ω → ω^e+r < f endpoint →
    ∀ n, s.bracket (ω^e+r) n = ω^e+s.bracket r n
  uncorrected : ∀ t : OmegaForm, t.Valid → big ≤ t.value → t.value ≤ endpoint →
    f t.value ≤ f endpoint → IsSuccLimit t.value → ¬ OmegaForm.Fix D f t →
    IsSuccLimit t.terminal → t.terminal < big →
    ∀ n, s.bracket (f t.value) n = f (t.angle (s.bracket t.terminal n))
  principal : ∀ U : Multiple, U.valid → ∀ g < big, U.value+g < endpoint →
    f (U.value+g) < f endpoint → IsSuccLimit (f (U.value+g)) → ∀ n,
    s.bracket (f (U.value+g)) n = principalStep s D f f U g n

private theorem principalEquation {s D f} (F : CollapseOn D f) (S : BracketsOn s D f) :
    PrincipalEquation s := by
  intro q A g hn hl n
  let U := Multiple.ofTail q (polynomialTail A)
  have argEq : arg q A g=U.value+raw g := (poly_arg ..).trans (raw_value ..)
  have name : raw (.phi q A g)=collapse (U.value+raw g) := (raw_phi ..).trans (congrArg collapse argEq)
  rw [principal_eq F,name]
  have eq := agrees_of_least_candidates F.least
  have room := (argEq ▸ below q (small (l := A++[g])) : U.value+raw g < endpoint)
  have v := valid hn (polynomialTail A)
  have sm := (raw_below g).trans top_lt_big
  have law := S.principal U v _ sm room
  rw [eq _ room.le,eq _ le_rfl,collapse_endpoint] at law
  exact (law (name ▸ raw_below _) (name ▸ hl) n).trans (principal_local F s U v _ sm room n)

private theorem omegaStep {s D f} (F : CollapseOn D f) (S : BracketsOn s D f) (n : ℕ) : s.bracket ω n=n := by
  have omega_lt : ω < limitOrdinal := by simpa only [opow_one] using eps_opow_lt top_epsilon (eps_one_lt top_epsilon)
  have name : collapse ((Multiple.level 0).value+1) = ω := by
    simpa only [Multiple.value,Nat.cast_zero,mul_zero,zero_add,Nat.cast_one,opow_one] using collapse_nat 1
  have room : big ≤ endpoint := ((argument_ge_big 0 []).trans_eq (by simp only [argument,pack,add_zero])).trans
    (mul_le_mul_right (natCast_lt_omega0 1).le _)
  have small : (Multiple.level 0).value+1 < endpoint := by
    simpa only [Multiple.value,Nat.cast_zero,mul_zero,zero_add] using (one_lt_Omega goodOmega_omegaOne).trans_le room
  have eqF := agrees_of_least_candidates F.least
  have law := S.principal (.level 0) trivial 1 (one_lt_Omega goodOmega_omegaOne) small
  rw [eqF _ small.le,eqF _ le_rfl,collapse_endpoint,name] at law
  have rule := (law omega_lt isSuccLimit_omega0 n).trans
    (principal_local F s (.level 0) trivial _ (one_lt_Omega goodOmega_omegaOne) small n)
  have pred : ∃ v : Ordinal.{0}, 1=v+1 := ⟨0,by simp⟩
  have eq : pred.choose=0 := succ_injective (pred.choose_spec.symm.trans (zero_add 1).symm)
  simpa only [principalStep,dite_eq_left pred,eq,Multiple.value,Nat.cast_zero,mul_zero,add_zero,
    Multiple.step,collapse_zero,one_mul] using rule

private theorem sumLaw {s D f} (F : CollapseOn D f) (S : BracketsOn s D f) : CantorSumLaw s := by
  intro p r hn hl n
  have hs := hn
  rw [Normal] at hs
  obtain ⟨e,he⟩ : ∃ e : Ordinal.{0}, raw p=ω^e := by
    cases p with
    | phi q A g => exact (raw_candidate ..).2.1
    | _ => cases hs.1
  have proper : raw (.add p r) < ω^e*ω := by
    rw [← opow_add_one]; exact leading hn (by simp) (by
      simp only [VT.lead,he]; exact (isNormal_opow one_lt_omega0).strictMono (lt_add_one _))
  have name : raw (.add p r)=ω^e+raw r := by rw [raw,he]
  rw [he]
  apply S.sum e _ hl (name ▸ proper) _ n
  rw [agrees_of_least_candidates F.least _ le_rfl,collapse_endpoint,← name]
  exact raw_below _

theorem brackets_agree {s D f} (F : CollapseOn D f) (S : BracketsOn s D f)
    {a : Ordinal.{0}} (ha : a≤limitOrdinal) (n : ℕ) :
    s.bracket a n=buchholzSteps.bracket a n := by
  apply buchholz_unique s S.zero S.succ _ (sumLaw F S) (principalEquation F S) _ ha
  intro i
  have eq := agrees_of_least_candidates F.least
  have bigW : big ≤ weight := by simpa only [pow_one] using (pow_lt_W goodOmega_omegaOne 1).le
  have bigTop := bigW.trans (le_mul_left weight omega0_pos)
  have lim := isSuccLimit_mul_right (opow_pos ω (Omega_pos goodOmega_omegaOne)) isSuccLimit_omega0
  have h := S.uncorrected _ OmegaForm.top_valid (OmegaForm.top_value ▸ bigTop)
    OmegaForm.top_value.le (by rw [OmegaForm.top_value]) (OmegaForm.top_value ▸ lim)
    (OmegaForm.top_not_fix F.domain eq F.inj) (OmegaForm.top_terminal ▸ isSuccLimit_omega0)
    (OmegaForm.top_terminal ▸ omega0_lt_omegaOne) i
  rwa [OmegaForm.top_value,eq _ le_rfl,collapse_endpoint,OmegaForm.top_terminal,omegaStep F S,
    OmegaForm.top_angle,eq _ (mul_le_mul_right (natCast_lt_omega0 i).le _)] at h

/-- The between-limits property in Theorem 8.1 is incompatible with these
equations already on the closed TREE interval. -/
theorem not_bachmann {s D f} (F : CollapseOn D f) (S : BracketsOn s D f) :
    ¬ BachmannBelow s limitOrdinal := by
  intro B
  apply not_bachmann_below_endpoint
  constructor
  · intro a ha lim i j hij
    simpa only [← brackets_agree F S ha] using B.mono a ha lim hij
  · intro b hb n hn a bLim aLim lo hi
    have ha := hi.le.trans hb
    rw [← brackets_agree F S hb] at lo
    simpa only [brackets_agree F S hb,brackets_agree F S ha] using
      B.between b hb n hn a bLim aLim lo hi

/-- Definition 10.1 only uses ordinals in the closed interval. -/
structure HardyOn (H : Ordinal.{0} → ℕ → ℕ) (s : LimitSteps) : Prop where
  zero : ∀ n, H 0 n=n
  succ : ∀ a, a+1≤limitOrdinal → ∀ n, H (a+1) n=H a (n+1)
  limit : ∀ a ≤ limitOrdinal, IsSuccLimit a → ∀ n, H a n=H (s.bracket a n) n

theorem hardy_agrees {s D f H} (F : CollapseOn D f) (S : BracketsOn s D f) (R : HardyOn H s)
    {a : Ordinal.{0}} (ha : a≤limitOrdinal) (n : ℕ) :
    H a n=hardy buchholzSteps a n := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => rw [R.zero,hardy_zero]
  | add_one a ih => rw [R.succ a ha,hardy_succ]; exact ih ((lt_add_one a).le.trans ha) _
  | limit a lim ih =>
    rw [R.limit a ha lim,hardy_limit _ lim,brackets_agree F S ha]
    exact ih _ (buchholzSteps.lt _ lim _) ((buchholzSteps.lt _ lim _).le.trans ha) _

/-- The adjacent-input theorem for the Hardy hierarchy specified by the
published defining equations, including its exact first stable input. -/
theorem tree_comparison {s D f H} (F : CollapseOn D f) (S : BracketsOn s D f) (R : HardyOn H s) :
    (∀ n ≥ 3, H (f endpoint) (n-2) < treeNumber n ∧ treeNumber n < H (f endpoint) (n-1)) ∧
    (∀ N, (∀ n ≥ N, IsLeast {i | treeNumber n ≤ H (f endpoint) i} (n-1)) ↔ 3 ≤ N) := by
  have atTop := (agrees_of_least_candidates F.least _ le_rfl).trans collapse_endpoint
  have same : H (f endpoint)=hardy buchholzSteps limitOrdinal := by
    rw [atTop]; exact funext (hardy_agrees F S R le_rfl)
  rw [same]
  exact ⟨fun _ hn => adjacent_hardy_inputs hn,least_hardy_pred_stabilization⟩

end
end TreeLean.FDW.Published
