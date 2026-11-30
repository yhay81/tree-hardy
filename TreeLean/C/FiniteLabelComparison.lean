import TreeLean.C.FiniteLabelRank
import TreeLean.C.WeakTreeComparison

/-!
# Matching controlled-descent bounds at each finite label level

Fix `k+1` labels. For the original vertex allowance `N+i+1`, the maximum
length lies between values of the same slope-one-seventh ordinal descent
at `levelBase (k+1) 0`. Keeping the padding logarithm gives leading
upper coefficient `k+3` for these `k+1` labels.
-/

namespace TreeLean.C.FiniteLabel

/-- A clock input covering the first residual and every original vertex limit. -/
def clockInput (k N : ℕ) := (k+4)*(N+4)

private noncomputable def presentation (k N : ℕ) :
    ResidualPresentation (X := T (Fin (k+1))) T.Emb T.size (OneLabel.vertexLimit N)
      (OneLabel.weakControl (clockInput k N)) (cap k (N+2)).repr := by
  let W := clockInput k N
  apply ResidualPresentation.ofNames o OneLabel.nameSize formBudget
    (fun i => (OneLabel.weakBudget W (i+1)).constructors) name_hasForm
    (fun s i => ResidualState T.Emb T.size s (OneLabel.weakBudget W i)) (fun S => S.name)
  · intro z hz
    have hn : z.size ≤ N+1 := by simpa [OneLabel.vertexLimit, Nat.add_comm] using hz
    obtain ⟨S, hS⟩ := finite_label_first_state k N z hn
    exact ⟨S, hS.le⟩
  · intro s i S x hx hsize
    have hW : N ≤ W := by dsimp [W, clockInput]; nlinarith
    have hn : x.size ≤ W+i+2 := by unfold OneLabel.vertexLimit at hsize; omega
    obtain ⟨S', hlt⟩ := S.advance x hx (W+i+2) hn
    exact ⟨S', hlt, S'.weight⟩

/-- The Hardy length of the slope-one-seventh descent at the indicated
label level. Here `k` numbers levels starting with the one-label case. -/
noncomputable def hardy (k x : ℕ) := Gc 7 x 0 (levelBase (k+1) 0)

/-- The explicit residual upper bound for `k+1` labels: one forbidden tree
followed by a descent below the first cap under the residual control. -/
noncomputable def residualUpper (k N : ℕ) :=
  1 + Gf (OneLabel.weakControl (clockInput k N)) 0 (cap k (N+2)).repr

private theorem upper_before_padding (k N : ℕ) :
    1 + Gf (OneLabel.weakControl (clockInput k N)) 0 (cap k (N+2)).repr ≤
      hardy k (ts (cap k (N+3)) + padT (128*(clockInput k N+2))) := by
  let W := clockInput k N
  have hc : ts (cap k (N+2)) ≤ OneLabel.clock W 0 := by
    rw [cap_norm]
    apply (show (k+3)*(N+2+3) ≤ 32*(W+2) by dsimp [W, clockInput]; nlinarith).trans
    exact Nat.lt_two_pow_self.le
  have h := OneLabel.controlled_le_padded W _ (OneLabel.weakControl_le_clock W)
    (cap_nf k (N+2)) (cap_nf k (N+3)) hc (cap_lt_next k (N+2))
  apply h.trans
  apply (Gc_mono_right 7 _ 0 (Mt_two_lt_levelBase k (cap_lt_level k (N+3)))).trans
  apply Gc_mono_x
  rw [Mt_cap]

private theorem log_clock (W : ℕ) :
    Nat.log 2 (128*(W+2)+1) ≤ Nat.log 2 (W+3)+7 := by
  rw [← log_mul_two_pow (W+3) (by omega) 7]
  apply Nat.log_mono_right
  omega

/-- Indexed by the actual number of labels. The coefficient of the vertex
offset is k+2, with a separate binary logarithm in each parameter. -/
def upperInput (k N : ℕ) :=
  (k+2)*(N+6) + 11760*(Nat.log 2 (N+5) + Nat.log 2 (k+3)) + 270930

private theorem upper_at_level (r N : ℕ) :
    1 + Gf (OneLabel.weakControl (clockInput r N)) 0 (cap r (N+2)).repr ≤
      hardy r (upperInput (r+1) N) := by
  apply (upper_before_padding r N).trans
  apply Gc_mono_x
  rw [cap_norm]
  have hscale : clockInput r N + 3 ≤ (N+5)*2^(Nat.log 2 (r+4)+1) := calc
    _ ≤ (N+5)*(r+4) := by unfold clockInput; nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide) _).le
  have hlog := Nat.log_mono_right (b := 2) hscale
  rw [log_mul_two_pow _ (by omega)] at hlog
  have hclock := log_clock (clockInput r N)
  have hpad := padT_le (128*(clockInput r N+2))
  change (r+3)*(N+6) + padT (128*(clockInput r N+2)) ≤
    (r+3)*(N+6) + 11760*(Nat.log 2 (N+5) + Nat.log 2 (r+4)) + 270930
  omega

/-- An affine version valid even at offset zero. -/
theorem upperInput_le_affine (k N : ℕ) :
    upperInput k N ≤ (k+3)*N + 6*(k+2) + 11760*Nat.log 2 (k+3) + 529651 := by
  have hlog := log_lin (N+2)
  change 11760*Nat.log 2 (N+5) ≤ (N+2)/8 + 258721 at hlog
  unfold upperInput
  simp only [Nat.mul_add, Nat.add_mul]
  omega

/-- Maximum length of a bad sequence for the original Friedman embedding
on `k+1` labels with offset `N`. -/
def IsMaximum (k N m : ℕ) : Prop :=
  IsGreatest {n | ∃ xs : List (T (Fin (k+1))), BadWL N xs ∧ xs.length = n} m

/-- The maximum bad length as a function of the actual label count and the
initial vertex allowance. Attainment is part of the public sandwich theorem. -/
noncomputable def maxLength (k N : ℕ) : ℕ :=
  sSup {n | ∃ xs : List (T (Fin k)), BadWL N xs ∧ xs.length = n}

/-- Each descent step is encoded with at most seven vertices per unit of
normal-form norm plus the root, uniformly in the alphabet size. -/
def ordinalCoding (r : ℕ) :
    OrdinalCoding (X := T (Fin (r+1))) T.Emb T.size (levelBase (r+1) 0) (fun n => 7*n+1) where
  encode := E1 r
  size_le t _ _ := size_E1_le r t
  reflect := by
    intro a b ha hb hα hβ he
    apply le_of_not_gt
    intro hlt
    apply not_emb_of_v1_lt r _ he
    rw [v1_E1 r b hb (levOK_of_repr_lt r _ hb hβ), v1_E1 r a ha (levOK_of_repr_lt r _ ha hα)]
    exact wv_strictMono_NF hb ha hlt

private theorem maximum_from_comparison (r N : ℕ) :
    ∃ m, IsMaximum r N m ∧ hardy r (N/7) ≤ m ∧
      m ≤ 1 + Gf (OneLabel.weakControl (clockInput r N)) 0 (cap r (N+2)).repr := by
  obtain ⟨m, hm, hlo, hhi⟩ := max_bad_length_of_residuals_and_coding (presentation r N)
    (ordinalCoding r) (fun j => N/7+j/7) (by
      intro i n hn
      have := Nat.mul_div_le i 7
      have := Nat.mul_div_le N 7
      unfold OneLabel.vertexLimit
      omega)
  have hiff (xs : List (T (Fin (r+1)))) :
      ControlledBad T.Emb T.size (OneLabel.vertexLimit N) xs ↔ BadWL N xs :=
    ⟨fun h => ⟨h.bounded, fun i j hj hij => h.bad i j hij hj⟩,
      fun h => ⟨fun i j hij hj => h.no_emb i j hj hij, h.size_le⟩⟩
  obtain ⟨xs, hxs, hlen⟩ := hm.1
  rw [Gf_slope_eq_Gc] at hlo
  exact ⟨m, ⟨⟨xs, (hiff xs).1 hxs, hlen⟩, fun _ ⟨ys, hy, hlen⟩ =>
    hm.2 ⟨ys, (hiff ys).2 hy, hlen⟩⟩, hlo, hhi⟩

/-- The maximum length is at most the residual upper bound. -/
theorem maximum_le_residualUpper (r N : ℕ) :
    ∃ m, IsMaximum r N m ∧ hardy r (N/7) ≤ m ∧ m ≤ residualUpper r N :=
  maximum_from_comparison r N

/-- The residual upper bound itself is covered by the logarithmic input. -/
theorem residualUpper_le (r N : ℕ) : residualUpper r N ≤ hardy r (upperInput (r+1) N) :=
  upper_at_level r N

/-- The same Hardy function bounds the actual maximum from both sides. -/
theorem weak_tree_sandwich_log (r N : ℕ) :
    ∃ m, IsMaximum r N m ∧ hardy r (N/7) ≤ m ∧ m ≤ hardy r (upperInput (r+1) N) := by
  obtain ⟨m, hm, hl, hu⟩ := maximum_from_comparison r N
  exact ⟨m, hm, hl, hu.trans (upper_at_level r N)⟩

/-- The original affine estimate at every offset. -/
theorem weak_tree_sandwich (k N : ℕ) :
    ∃ m, IsMaximum k N m ∧ hardy k (N/7) ≤ m ∧
      m ≤ hardy k (2*(k+4)*N + (10*(k+4)+518000)) := by
  obtain ⟨m, hm, hl, hu⟩ := maximum_from_comparison k N
  refine ⟨m, hm, hl, hu.trans ?_⟩
  apply (upper_before_padding k N).trans
  apply Gc_mono_x
  rw [cap_norm]
  let W := clockInput k N
  have := log_clock W
  have := padT_le (128*(W+2))
  have := log_lin W
  have hpad : padT (128*(W+2)) ≤ W + 518000 := by omega
  apply (Nat.add_le_add_left hpad _).trans
  dsimp [W, clockInput]
  nlinarith

end TreeLean.C.FiniteLabel
