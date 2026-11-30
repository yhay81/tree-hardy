import TreeLean.C.OrdinaryGapOne
import TreeLean.C.SecondTree
import TreeLean.C.FiniteLabelOffset

/-!
# The canonical input shift for the next ordinary TREE value

For shifts zero through five, one or two canonical limit steps give an index
strictly below the first cap. A small index there cannot use a nonempty argument
list at the top level. Unary chains above that index supply a long bad sequence
in the same-colour branch of the second-tree classification.
-/

open Ordinal
namespace TreeLean.GapOne
open OrdinaryDiagonal C.FiniteLabel

/-- A nonzero leading argument at level `K` reaches the first cap. -/
theorem first_cap_le_phi (K : ℕ) {a : VT} (ha : 0 < a.repr) (A : List VT) (g : VT) :
    (cap K 0).repr ≤ (VT.phi K (a :: A) g).repr := by
  have mono : Monotone (fun d => (cap K d).repr) :=
    monotone_nat_of_le_succ (fun d => (cap_lt_next K d).le)
  apply (mono (Nat.zero_le A.length)).trans
  change (cap K A.length).repr ≤ _
  rw [cap_repr, repr_phi, List.map_cons]
  have hz : List.Forall₂ (· ≤ ·) (List.replicate A.length (0 : Ordinal.{0})) (A.map VT.repr) := by
    induction A with
    | nil => exact .nil
    | cons b bs ih => simpa only [List.length_cons, List.replicate_succ, List.map_cons] using
        (List.Forall₂.cons (show (0 : Ordinal.{0}) ≤ b.repr from zero_le) ih)
  exact Phi_mono (nf_levelBase K) (.cons (Order.one_le_iff_pos.mpr ha) hz) zero_le

/-- Below the first cap a top-level normal form has only unary top-level symbols.
Its unary argument has less than half of the remaining size budget. -/
private theorem below_chain_floor (J m U : ℕ) (hm : U+2 ≤ 2*(J+1)+4*m) :
    ∀ t : VT, NF t → t.repr < (cap (J+1) 0).repr → ts t ≤ U →
      t.repr < (ph (J+1) (th m)).repr := by
  have hE : ω ^ (ph (J+1) (th m)).repr = (ph (J+1) (th m)).repr := by
    rw [repr_ph]; exact levelBase_eps J _
  intro t
  induction t using VT.ind with
  | hz => intro _ _ _; rw [repr_zero, repr_ph]; exact lb_pos _ _
  | ha p r ihp ihr =>
    intro ht hc hs
    obtain ⟨_, hp, hr, _, _⟩ := (NF_add_iff p r).1 ht
    rw [repr_add] at hc ⊢
    rw [ts_add] at hs
    have h1 := ihp hp ((le_add_right le_rfl).trans_lt hc) (by omega)
    have h2 := ihr hr ((le_add_left le_rfl).trans_lt hc) (by omega)
    rw [← hE] at h1 h2 ⊢
    exact isPrincipal_add_omega0_opow _ h1 h2
  | hp L A g ihA ihg =>
    intro ht hc hs
    obtain ⟨ha, hg, hgv, hhead⟩ := (NF_phi_iff L A g).1 ht
    have hL := ((levOK_phi_iff (J+1) L A g).1
      (levOK_of_repr_lt (J+1) _ ht (hc.trans (cap_lt_level _ _)))).1
    rw [ts_phi] at hs
    have hbase : 1+L+(A.map ts).sum+ts g ≤
        (A.length+2)*(1+L+(A.map ts).sum+ts g) := Nat.le_mul_of_pos_left _ (by omega)
    rcases hL.lt_or_eq with hL | rfl
    · apply repr_lt_cross hL
      · intro a h
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := ts) h)
        exact ihA a h (ha a h).1 ((ha a h).2.trans hc) (by omega)
      · exact ihg hg (hgv.trans hc) (by omega)
    · cases A with
      | nil =>
        simp only [List.length_nil, List.map_nil, List.sum_nil] at hs
        have := two_maxLev_le g
        have hlt := (repr_lt_of_levOK (maxLev g) g hg (levOK_maxLev g)).trans_le
          (levelBase_mono_level (show maxLev g + 1 ≤ m by omega) 0)
        simpa only [repr_ph, repr_th, repr_zero] using (lb_lt (ℓ := J+1) hlt)
      | cons a A =>
        have hpos := NF_repr_pos (ha a (by simp)).1 (fun hz => hhead (by simp [hz]))
        exact False.elim (hc.not_ge (first_cap_le_phi _ hpos A g))

/-- In the one-unit norm window above the first cap, reaching it forces equality.
A further limit step then yields a strictly smaller index with norm at most `4K+15`. -/
theorem reduce_below_first_cap (K x : ℕ) (hx : x ≤ K+6) :
    ∃ t, NF t ∧ t.repr < (cap K 0).repr ∧ ts t ≤ 4*K+15 ∧
      fghS canFS (levelIndex (K+1)) x = fghS canFS t x := by
  let s := canFS (levelIndex (K+1)) x
  have hp : 0 < (levelIndex (K+1)).repr := by rw [levelIndex_repr]; exact (nf_levelBase _).2
  obtain ⟨hs, hn, hlt, _⟩ := canFS_spec hp x
  have hs' : NF s := hs
  have hsLevel : s.repr < levelBase (K+1) 0 := by simpa only [s, levelIndex_repr] using hlt
  have hnorm : ts s ≤ 3*K+10 := by rw [levelIndex_norm] at hn; dsimp [s]; omega
  have heq := fghS_lim canFS (by rfl : (levelIndex (K+1)).isZ = false)
    (by rfl : (levelIndex (K+1)).lastS.isOne = false) x hlt
  by_cases hlow : s.repr < (cap K 0).repr
  · exact ⟨s, hs', hlow, by omega, heq⟩
  obtain ⟨i,r,hr,_,hv,hw⟩ := cap_window K 0 s hs' hsLevel (le_of_not_gt hlow) (by omega)
  simp only [Nat.zero_add] at hv hw
  have hi : i = 0 := by
    by_contra! h
    have := Nat.mul_le_mul_left (K+3) (show 4 ≤ i+3 by omega)
    omega
  subst i
  have hr0 : r = VT.zero := by
    by_contra! h
    have := C.OneLabel.norm_two hr h
    omega
  rw [hr0, repr_zero, add_zero] at hv
  have he : s = cap K 0 := NF_unique hs' (cap_nf K 0) hv
  obtain ⟨ht, hsize, hbelow, _⟩ := canFS_spec (cap_pos K 0) x
  refine ⟨_, ht, hbelow, ?_, ?_⟩
  · rw [cap_norm] at hsize; omega
  · change fghS canFS (levelIndex (K+1)) x = fghS canFS s x at heq
    rw [he] at heq
    exact heq.trans (fghS_lim canFS rfl (by cases K <;> rfl) x hbelow)

/-- With `m = ⌊K/2⌋ + 5`, the `(K-m)m` short chains pay the entire Hardy budget. -/
private theorem shift_budget (K : ℕ) (hK : 2200 ≤ K) :
    let m := K/2+5
    ρ7 (4*K+16) + (K+7)/8 ≤ (K-m)*m+2 := by
  dsimp only
  have hm : 1105 ≤ K/2+5 := by omega
  have hprod := Nat.mul_le_mul_left (K-(K/2+5)) hm
  by_cases hk : K ≤ 4000
  · have hlog : Nat.log 2 (4*K+16+3) < 14 :=
      Nat.log_lt_of_lt_pow (by omega) (by norm_num; omega)
    unfold ρ7
    omega
  · have hlog := log_lin (4*K+16)
    unfold ρ7
    omega

/-- A choice of m short chain colours pays separately for ordinal size and
for the initial clock of the descent. -/
theorem same_chain_subcap_budget {J x m : ℕ} {t : VT} (ht : NF t) (hc : t.repr < (cap (J+1) 0).repr)
    (hm : 1 ≤ m) (hmK : m < J+1)
    (width : ts t+2 ≤ 2*(J+1)+4*m) (budget : ρ7 (ts t)+x/8 ≤ (J+1-m)*m+2) :
    SecondBranch (J+1+1+1) (fghS canFS t x) SameChain := by
  let K := J+1
  let X := ρ7 (ts t)+x/8
  have hfloor := below_chain_floor J m (ts t) width t ht hc le_rfl
  have hpay : X ≤ (K-m)*m+2 := budget
  have hf := hardy7 canFS admissible_canFS t ht x X le_rfl
  obtain ⟨⟨l, hl, hb, hlen⟩, _⟩ := Gc_eq_max 7 X ((Mt t).repr * 2)
  obtain ⟨tail, hbad, htail⟩ := monochrome_chain_of_descent (K := K)
    hm hmK hl
    (fun u hu => (hb u hu).trans_le (Mt_two_le J m hfloor)) hpay
  let a : Fin (K+1+1) := 0
  let b := lab1 K K
  have hz := (C.bad_leaf_lift_iff a _).2 hbad
  refine ⟨a, T.node (a.succAbove b) [T.leaf (a.succAbove b)],
    tail.map (T.map a.succAbove), ⟨_, rfl⟩, ?_, ?_⟩
  · simpa only [b, List.map_cons, List.map_nil, T.map_node] using hz
  · rw [List.length_map]
    exact hf.trans (hlen ▸ htail)

theorem same_chain_subcap {J x : ℕ} (hn : 2200 ≤ J+1) (hx : x ≤ J+1+7)
    {t : VT} (ht : NF t) (hc : t.repr < (cap (J+1) 0).repr) (hs : ts t ≤ 4*(J+1)+16) :
    SecondBranch (J+1+1+1) (fghS canFS t x) SameChain := by
  apply same_chain_subcap_budget (m := (J+1)/2+5) ht hc (by omega) (by omega) (by omega)
  have := ρ7_mono hs
  have := shift_budget (J+1) hn
  omega

/-- The same-colour second move alone admits a tail at least as long as the
canonical hierarchy at any shift through five. -/
theorem canonical_same_chain {n d : ℕ} (hn : 2201 ≤ n) (hd : d ≤ 5) :
    SecondBranch (n+1) (fghS canFS (levelIndex n) (n+d)) SameChain := by
  obtain ⟨J, rfl⟩ : ∃ J, n = J+1+1 := ⟨n-2, by omega⟩
  let K := J+1
  let x := K+1+d
  obtain ⟨t, ht, hc, hs, heq⟩ := reduce_below_first_cap K x (by dsimp [x]; omega)
  rw [heq]
  exact same_chain_subcap (by omega) (by dsimp [x,K]; omega) ht hc (by dsimp [K] at *; omega)

/-- The first singleton and the monochromatic second tree both precede the long tail. -/
theorem canonical_shift_add_two_le {n d : ℕ} (hn : 2201 ≤ n) (hd : d ≤ 5) :
    fghS canFS (levelIndex n) (n+d) + 2 ≤ treeNumber (n+1) :=
  (treeNumber_second_branches _ _).2 (.inr (.inl (canonical_same_chain hn hd)))

private theorem covering_shift_exists (n : ℕ) (hn : 1 ≤ n) :
    ∃ d, treeNumber (n+1) ≤ fghS canFS (levelIndex n) (n+d) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  refine ⟨12*(k+4)+518000-(k+1), ?_⟩
  rw [show k+1+(12*(k+4)+518000-(k+1)) = 12*(k+4)+518000 by omega]
  exact treeNumber_le_canonical_finite k

/-- Least nonnegative increase of the canonical input that reaches the next ordinary TREE. -/
noncomputable def coveringShift (n : ℕ) (hn : 1 ≤ n) : ℕ := by
  classical
  exact Nat.find (covering_shift_exists n hn)

theorem coveringShift_spec {n : ℕ} (hn : 1 ≤ n) :
    treeNumber (n+1) ≤ fghS canFS (levelIndex n) (n+coveringShift n hn) := by
  classical
  exact Nat.find_spec (covering_shift_exists n hn)

theorem six_le_coveringShift {n : ℕ} (hn : 2201 ≤ n) : 6 ≤ coveringShift n (by omega) := by
  classical
  by_contra! h
  unfold coveringShift at h
  have hle := Nat.find_spec (covering_shift_exists n (by omega))
  have := canonical_shift_add_two_le hn (by omega : Nat.find (covering_shift_exists n (by omega)) ≤ 5)
  omega

end TreeLean.GapOne
