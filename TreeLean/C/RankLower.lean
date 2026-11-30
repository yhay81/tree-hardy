import TreeLean.C.NameNormalForm
import TreeLean.Proof.Code1

/-! # Normal-form coverage and lower bounds on ranks of bad sequences

Every ordinal below a finite level base has a normal form. A first missing
ordinal would be a common fixed point of the Veblen functions at every finite
arity, and hence at least the first fixed point of the next level. -/

namespace TreeLean.C

open Ordinal

private abbrev Represented (α : Ordinal.{0}) := ∃ t : VT, NF t ∧ t.repr = α

/-- A Veblen term whose arguments are all strictly below its value has a normal
form. Remove leading zeros before applying the normal-form constructor. -/
private theorem represent_phi (l : ℕ) (as : List VT) (g : VT) (hg : NF g)
    (hγ : g.repr < (VT.phi l as g).repr)
    (ha : ∀ a ∈ as, NF a ∧ a.repr < (VT.phi l as g).repr) :
    Represented (VT.phi l as g).repr := by
  by_cases hz : as.head? = some VT.zero
  · obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.1 hz
    have he : (VT.phi l (VT.zero :: xs) g).repr = (VT.phi l xs g).repr := by
      simp [repr_phi, repr_zero, Phi_zero_cons]
    rw [he] at hγ ⊢
    exact represent_phi l xs g hg hγ fun a h => by
      simpa only [← he] using ha a (List.mem_cons_of_mem _ h)
  · exact ⟨_, (NF_phi_iff ..).2 ⟨ha, hg, hγ, hz⟩, rfl⟩
termination_by as.length

private theorem no_phi_at_gap {μ : Ordinal.{0}} (hμ : ¬ Represented μ)
    (hprev : ∀ ξ < μ, Represented ξ) (l : ℕ) (xs : List Ordinal.{0})
    (hxs : ∀ x ∈ xs, x < μ) (γ : Ordinal.{0}) (hγ : γ < μ) :
    Phi (levelBase l) xs γ ≠ μ := by
  classical
  intro he
  let code (x : Ordinal.{0}) := if h : x < μ then (hprev x h).choose else VT.zero
  have spec (x) (hx : x < μ) : NF (code x) ∧ (code x).repr = x := by
    simpa [code, hx] using (hprev x hx).choose_spec
  have hmap : (xs.map code).map VT.repr = xs := by
    rw [List.map_map]
    exact (List.map_congr_left (l := xs) fun x hx => (spec x (hxs x hx)).2 :
      xs.map (VT.repr ∘ code) = xs.map id).trans (List.map_id xs)
  have hv : (VT.phi l (xs.map code) (code γ)).repr = μ := by
    rw [repr_phi, hmap, (spec _ hγ).2, he]
  apply hμ
  rw [← hv]
  apply represent_phi _ _ _ (spec _ hγ).1
  · rwa [hv, (spec _ hγ).2]
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    exact ⟨(spec _ (hxs _ hx)).1, by rw [hv, (spec _ (hxs _ hx)).2]; exact hxs x hx⟩

/-- The first missing ordinal must already be a fixed point of ordinal
exponentiation. Multiple Cantor summands split into two smaller natural sums. -/
private theorem gap_opow_fixed {μ : Ordinal.{0}} (hμ : ¬ Represented μ)
    (hprev : ∀ ξ < μ, Represented ξ) : ω ^ μ = μ := by
  obtain ⟨xs, he⟩ := exists_S_eq μ
  cases xs with
  | nil => exact (hμ ⟨VT.zero, NF_zero, by simpa [repr_zero] using he⟩).elim
  | cons x xs =>
    cases xs with
    | nil =>
      have hx : ω ^ x = μ := by simpa [S, sortDesc, sumW] using he
      have hle : x ≤ μ := (right_le_opow x one_lt_omega0).trans_eq hx
      rcases hle.lt_or_eq with h | rfl
      · exact (no_phi_at_gap hμ hprev 0 [] (by simp) x h hx).elim
      · exact hx
    | cons y ys =>
      have hs : S (y :: ys) < μ := (S_lt_cons x _).trans_eq he
      have hh : S [x] < μ := by
        have h := S_lt_cons y (x :: ys)
        have hperm := S_congr (List.Perm.swap x y ys)
        exact (S_le_append [x] ys).trans_lt (h.trans_eq (hperm.trans he))
      obtain ⟨a, ha, hv⟩ := hprev _ hh
      obtain ⟨b, hb, hw⟩ := hprev _ hs
      exact (hμ ⟨nsum a b, NF_nsum ha hb, by rw [repr_nsum ha hb, hv, hw, nadd_S]; exact he⟩).elim

/-- Every ordinal below the first value of a finite level has a normal form
in the project's finitary Veblen notation. -/
theorem normalForm_below_levelBase (k : ℕ) (α : Ordinal.{0}) (hα : α < levelBase k 0) :
    ∃ t : VT, NF t ∧ t.repr = α := by
  induction α using WellFoundedLT.induction with
  | ind μ ih =>
    by_contra hμ
    have hprev : ∀ ξ < μ, Represented ξ := fun ξ h => ih ξ h (h.trans hα)
    have hpos : 0 < μ := pos_iff_ne_zero.2 fun he =>
      hμ ⟨VT.zero, NF_zero, repr_zero.trans he.symm⟩
    have hfix : ∀ l, levelBase l μ = μ := by
      intro l
      induction l with
      | zero => exact gap_opow_fixed hμ hprev
      | succ l rec =>
        obtain ⟨ξ, hξ⟩ := (fp_iff_derivFamily
          (fun j : ℕ => ((goodOp_lift (j+1)).nf _ (nf_levelBase l)).1)).1 fun j =>
            lift_fixed_at_gap hpos (j+1) _ (nf_levelBase l) rec fun xs _ =>
              no_phi_at_gap hμ hprev l xs
        change levelBase (l+1) ξ = μ at hξ
        have hle : ξ ≤ μ := hξ ▸ (nf_levelBase (l+1)).1.strictMono.le_apply
        rcases hle.lt_or_eq with h | rfl
        · exact (no_phi_at_gap hμ hprev (l+1) [] (by simp) ξ h hξ).elim
        · exact hξ
    exact hα.not_ge (((nf_levelBase k).1.monotone zero_le).trans_eq (hfix k))

private theorem bad_snoc {X : Type} {R : X → X → Prop} {s : List X} {x : X}
    (hb : BadR R s) (ha : ∀ y ∈ s, ¬ R y x) : BadR R (s ++ [x]) := by
  induction s with
  | nil => exact badR_cons.2 ⟨by simp, badR_nil⟩
  | cons z s ih =>
    obtain ⟨hz,hs⟩ := badR_cons.1 hb
    apply badR_cons.2
    refine ⟨fun y hy => ?_, ih hs (fun y hy => ha y (List.mem_cons_of_mem _ hy))⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact hz y hy
    · obtain rfl := List.mem_singleton.1 hy
      exact ha _ (by simp)

/-- A declining ordinal rank must start at least at the height of any ordinal
interval that admits an order-reflecting coding into the objects. -/
theorem rank_lower_of_coding {X : Type} {R : X → X → Prop} (α : Ordinal.{0})
    (code : Set.Iio α → X)
    (reflect : ∀ a b, b < a → ¬ R (code a) (code b))
    (ρ : List X → Ordinal.{0})
    (drop : ∀ s x, BadR R (s ++ [x]) → ρ (s ++ [x]) < ρ s) : α ≤ ρ [] := by
  suffices lower : ∀ β ≤ α, ∀ s, BadR R s →
      (∀ a : Set.Iio α, a.val < β → ∀ y ∈ s, ¬ R y (code a)) → β ≤ ρ s by
    exact lower α le_rfl [] badR_nil (by simp)
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hβ s hb ha
    apply le_of_forall_lt
    intro γ hγ
    let a : Set.Iio α := ⟨γ, hγ.trans_le hβ⟩
    have hs := bad_snoc hb (ha a hγ)
    apply (ih γ hγ (hγ.le.trans hβ) (s ++ [code a]) hs ?_).trans_lt (drop _ _ hs)
    intro b hba y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact ha b (hba.trans hγ) y hy
    · obtain rfl := List.mem_singleton.1 hy
      exact reflect a b hba

/-- For `k+1` equality labels every ordinal rank decreasing along bad
extensions starts at least at `levelBase (k+1) 0`. -/
theorem tree_rank_lower (k : ℕ) (ρ : List (T (Fin (k+1))) → Ordinal.{0})
    (drop : ∀ s x, BadR T.Emb (s ++ [x]) → ρ (s ++ [x]) < ρ s) :
    levelBase (k+1) 0 ≤ ρ [] := by
  let term (a : Set.Iio (levelBase (k+1) 0)) :=
    (normalForm_below_levelBase (k+1) a.val a.2).choose
  have spec (a) : NF (term a) ∧ (term a).repr = a.val :=
    (normalForm_below_levelBase (k+1) a.val a.2).choose_spec
  apply rank_lower_of_coding _ (fun a => E1 k (term a)) _ ρ drop
  intro a b hba
  apply not_emb_of_v1_lt k
  have ok (v) := levOK_of_repr_lt k (term v) (spec v).1 ((spec v).2.trans_lt v.2)
  rw [v1_E1 k _ (spec b).1 (ok b), v1_E1 k _ (spec a).1 (ok a)]
  apply wv_strictMono_NF (spec b).1 (spec a).1
  simpa only [(spec b).2, (spec a).2] using (show b.val < a.val from hba)

end TreeLean.C
