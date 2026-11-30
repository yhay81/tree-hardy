import TreeLean.Proof.HardyPrimitiveClock

/-! The reverse translation of §5.3. A VT here serves as a parse tree for a
hereditary Ω-polynomial: its phi constructor stores the coefficient of Ω^ω,
the positive-power digits, and the constant digit. The two interpretations
are separate. In particular level zero denotes a raw collapse with no Ω^ω
summand. -/

namespace TreeLean.FDW.Codes
open Ordinal Order Theta OrdinaryDiagonal
noncomputable section

def raw : VT → Ordinal.{0}
  | .zero => 0
  | .add p r => raw p+raw r
  | .phi q A g => collapse (weight*q+pack (A.map raw ++ [raw g]))
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

def arg (q : ℕ) (A : List VT) (g : VT) := weight*q+pack ((A++[g]).map raw)

theorem raw_phi (q : ℕ) (A : List VT) (g : VT) : raw (.phi q A g) = collapse (arg q A g) := by
  simp only [raw,arg,List.map_append,List.map_singleton]

theorem below (q : ℕ) {l : List Ordinal.{0}} (h : ∀ x ∈ l, x < big) :
    weight*q+pack l < endpoint :=
  W_mul_add_lt_omega ((pack_bound h).trans (pow_lt_W goodOmega_omegaOne _))

theorem affordable_poly (q : ℕ) {l : List Ordinal.{0}} {b : Ordinal.{0}} (h : ∀ x ∈ l, x < b)
    (he : ω^b = b) (hb : b ≤ big) : affordable (weight*q+pack l) b := by
  apply (affordable_epsilon (below q (fun x hx => (h x hx).trans_le hb)).le he).2
  exact dig_lt_of_DD goodOmega_omegaOne he hb (.add (DD.W_mul goodOmega_omegaOne _) (pack_dd h))

theorem raw_below (t : VT) : raw t < limitOrdinal := by
  induction t using VT.ind with
  | hz => rw [raw]; exact eps_pos top_epsilon
  | ha p r hp hr => rw [raw]; exact eps_principal top_epsilon hp hr
  | hp q A g ih hg =>
    have hh : ∀ v ∈ (A++[g]).map raw, v < limitOrdinal := by
      intro v hv; obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hv
      rcases List.mem_append.1 hx with h | h
      · exact ih x h
      · exact List.mem_singleton.1 h ▸ hg
    rw [raw_phi,← collapse_endpoint]
    apply (collapse_lt_iff (below q (fun v hv => (hh v hv).trans top_lt_big)) le_rfl).2
    rw [collapse_endpoint]
    exact affordable_poly q hh top_epsilon top_lt_big.le

theorem small {l : List VT} : ∀ v ∈ l.map raw, v < big := by
  intro v hv; obtain ⟨x,_,rfl⟩ := List.mem_map.1 hv; exact (raw_below _).trans top_lt_big

theorem raw_candidate (q : ℕ) (A : List VT) (g : VT) :
    raw (.phi q A g) ∈ candidates collapse (arg q A g) := by
  rw [raw_phi]; exact (collapse_isLeast (below q small).le).1

theorem coefficient_lt {q A g x} (h : x ∈ A++[g]) : raw x < raw (.phi q A g) := by
  obtain ⟨j,_,hd⟩ := mem_digit small (List.mem_map_of_mem (f := raw) h)
  simpa only [arg,dig_W_mul_add,hd] using ((raw_candidate q A g).2.2.1.2.2.2 j).1

/-- The level bound holds at all depths in the hereditary notation, even when
a coefficient is itself represented by a collapse. -/
def Levels (n : ℕ) (t : VT) := levOK n t = true

theorem levels_of_raw_le {n : ℕ} (t : VT) (ht : raw t ≤ collapse (weight*n)) : Levels n t := by
  induction t using VT.ind with
  | hz => simp [Levels,levOK]
  | ha p r hp hr =>
    rw [raw] at ht
    rw [Levels,levOK]
    exact Bool.and_eq_true_iff.2 ⟨hp (le_self_add.trans ht),hr (le_add_self.trans ht)⟩
  | hp q A g ih hg =>
    have hq : q ≤ n := by
      by_contra! hn
      have hh : arg q A g ≥ big := by
        have e : q = (q-1)+1 := by omega
        simpa only [arg,argument,← e] using argument_ge_big (q-1) ((A++[g]).map raw)
      have he := high_candidate_epsilon hh (raw_candidate q A g)
      have hlt : weight*n < arg q A g := (mul_lt_mul_of_pos_left
        (show (n : Ordinal.{0}) < q by exact_mod_cast hn) (opow_pos _ (Omega_pos goodOmega_omegaOne))).trans_le le_self_add
      apply ht.not_gt
      rw [raw_phi]
      apply (collapse_lt_iff hlt (below q small).le).2
      rw [← raw_phi]
      have ha := affordable_poly n (l := []) (by simp) he (raw_candidate q A g).1.le
      simpa only [pack,add_zero] using ha
    have hchild {x} (hx : x ∈ A++[g]) := (coefficient_lt (q := q) hx).le.trans ht
    simpa only [Levels,levOK,Bool.and_eq_true,decide_eq_true_eq,List.all_map,List.all_eq_true,Function.comp_def,id] using
      And.intro (And.intro hq (fun x hx => ih x hx (hchild (List.mem_append_left _ hx)))) (hg (hchild (by simp)))

def encode : VT → VT
  | .zero => .zero
  | .add p r => .add (encode p) (encode r)
  | .phi q A g =>
    let l := A.map encode
    .phi (q+1) l ((l.foldr VT.add (encode g)).succ)
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

theorem fold_lt {b : Ordinal.{0}} (he : ω^b=b) (l : List VT) (g : VT)
    (h : ∀ x ∈ l, x.repr < b) (hg : g.repr < b) : (l.foldr VT.add g).repr < b := by
  induction l with
  | nil => exact hg
  | cons a l ih =>
    rw [List.foldr_cons,repr_add]
    exact (eps_principal he) (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- The encoded principal uses its level plus one. Every node of every
represented state below B_n still fits strictly below the (n+2)-label limit. -/
theorem encode_level {n : ℕ} (t : VT) (ht : Levels n t) :
    (encode t).repr < levelBase (n+2) 0 := by
  have he := levelBase_eps (n+1) 0
  induction t using VT.ind with
  | hz => rw [encode,repr_zero]; exact eps_pos he
  | ha p r hp hr =>
    rw [Levels,levOK] at ht
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.1 ht
    rw [encode,repr_add]; exact eps_principal he (hp h1) (hr h2)
  | hp q A g ih hg =>
    simp only [Levels,levOK,Bool.and_eq_true,decide_eq_true_eq,List.all_map,List.all_eq_true,Function.comp_def,id] at ht
    have hm : ∀ x ∈ A.map encode, x.repr < levelBase (n+2) 0 := by
      intro x hx; obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hx; exact ih y hy (ht.1.2 y hy)
    have hlast := add_one_lt_of_limit (eps_limit he) (fold_lt he _ _ hm (hg ht.2))
    have htop : (VT.phi (n+2) [] .zero).repr = levelBase (n+2) 0 := by simp [repr_phi,repr_zero,Phi]
    rw [encode,← htop]
    apply repr_lt_cross (by omega) _ _ _ _ (fun x hx => htop ▸ hm x hx)
    rw [htop,VT.succ,repr_add,repr_one1]
    exact hlast

theorem fold_size (l : List VT) (g : VT) :
    ts (l.foldr VT.add g) = (l.map ts).sum+ts g := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons,ts_add,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

def grow (k v : ℕ) := (k+4)*(k+4)*(k+4)*(v+2)
def sizeBound : ℕ → ℕ := Nat.rec 1 grow

theorem sizeBound_primrec : Primrec sizeBound := by
  have h : Primrec₂ (fun (k _ : ℕ) => k+4) := Primrec.nat_add.comp₂ Primrec₂.left (.const 4)
  exact Primrec.nat_rec₁ _ (Primrec.nat_mul.comp₂ (Primrec.nat_mul.comp₂ (Primrec.nat_mul.comp₂ h h) h)
    (Primrec.nat_add.comp₂ Primrec₂.right (.const 2)))

theorem sizeBound_mono : Monotone sizeBound := by
  apply monotone_nat_of_le_succ
  intro k
  change sizeBound k ≤ grow k (sizeBound k)
  unfold grow
  exact (Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem len_le (A : List VT) : A.length ≤ sizeOf A := by
  induction A with
  | nil => simp
  | cons a A ih => simp only [List.length_cons,List.cons.sizeOf_spec]; omega

/-- A primitive recursive tree-size bound uniform in every coefficient, exponent
and level. sizeOf uses unary size for natural numbers, including the level. -/
theorem encode_size (k : ℕ) : ∀ t : VT, sizeOf t ≤ k → ts (encode t) ≤ sizeBound k := by
  induction k with
  | zero => intro t h; cases t <;> simp at h
  | succ k ih =>
    intro t h
    cases t with
    | zero => simp [encode,ts]
    | add p r =>
      simp only [VT.add.sizeOf_spec] at h
      have hp := ih p (by omega)
      have hr := ih r (by omega)
      rw [encode,ts_add]
      change _ ≤ grow k (sizeBound k)
      unfold grow
      have two : 2 ≤ (k+4)*(k+4)*(k+4) := by nlinarith
      exact (Nat.add_le_add hp hr).trans (by
        rw [← two_mul]; exact Nat.mul_le_mul two (Nat.le_add_right _ _))
    | phi q A g =>
      simp only [VT.phi.sizeOf_spec] at h
      have hlen := len_le A
      have hq : q ≤ sizeOf q := by simp
      have hg := ih g (by omega)
      have hA : (A.map (fun x => ts (encode x))).sum ≤ A.length*sizeBound k := by
        have hh := List.sum_le_sum (l := A) (f := fun x => ts (encode x))
          (g := Function.const VT (sizeBound k)) (fun x hx => ih x (by have := List.sizeOf_lt_of_mem hx; omega))
        simpa only [List.map_const,List.sum_replicate,smul_eq_mul] using hh
      rw [encode,ts_phi,VT.succ,ts_add,fold_size,ts_one]
      simp only [List.length_map,List.map_map,Function.comp_def]
      change _ ≤ grow k (sizeBound k)
      apply le_trans (Nat.mul_le_mul (show A.length+2 ≤ k+4 by omega)
        (show 1+(q+1)+(A.map (fun x => ts (encode x))).sum+
          ((A.map (fun x => ts (encode x))).sum+ts (encode g)+2) ≤
          (k+4)*(k+4)*(sizeBound k+2) by
            have hz := Nat.mul_le_mul_right (sizeBound k) (show A.length ≤ k by omega)
            nlinarith [Nat.zero_le (k*k*sizeBound k)]))
      unfold grow; exact le_of_eq (by ring)

def normal (t : VT) := (exists_NF (encode t)).choose

def tree (n : ℕ) (t : VT) := E2 (n+1) (normal t)

theorem tree_size (n : ℕ) (t : VT) : (tree n t).size ≤ sizeBound (sizeOf t)+1 := by
  exact (size_E2_le _ _).trans (Nat.succ_le_succ
    ((exists_NF (encode t)).choose_spec.2.2.trans (encode_size _ _ le_rfl)))

theorem tree_reflect {n : ℕ} {t u : VT} (ht : raw t ≤ collapse (weight*n))
    (hu : raw u ≤ collapse (weight*n)) (h : T.Emb (tree n t) (tree n u)) :
    (encode t).repr ≤ (encode u).repr := by
  obtain ⟨hnt,het,_⟩ := (exists_NF (encode t)).choose_spec
  obtain ⟨hnu,heu,_⟩ := (exists_NF (encode u)).choose_spec
  rw [← het,← heu]
  exact E2_reflect _ hnt hnu (het.trans_lt (encode_level t (levels_of_raw_le t ht)))
    (heu.trans_lt (encode_level u (levels_of_raw_le u hu))) h

end
end TreeLean.FDW.Codes
