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

theorem fold_size (l : List VT) (g : VT) :
    ts (l.foldr VT.add g) = (l.map ts).sum+ts g := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons,ts_add,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

def grow (k v : ℕ) := (k+4)*(k+4)*(k+4)*(v+2)
def sizeBound : ℕ → ℕ := Nat.rec 1 grow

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

end
end TreeLean.FDW.Codes
