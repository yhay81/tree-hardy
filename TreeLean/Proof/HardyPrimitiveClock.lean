import TreeLean.Proof.PublishedHardyClock
import TreeLean.Proof.TextbookHardy
import Mathlib.Computability.Primrec.List

/-! One-colour clocks dominate every unary primitive recursive budget. This
uses the finite levels of the repo's hierarchy, with exactly x iterations
at a successor, then the one-label bad-sequence theorem. -/

namespace TreeLean.FDW
open Ordinal Order OrdinaryDiagonal
noncomputable section

private abbrev F (k : ℕ) := fgh (k : Ordinal.{0})

private theorem nextF (k x : ℕ) : F (k+1) x = (F k)^[x] x := by
  simp only [F,Nat.cast_succ,fgh_nat_succ]

private theorem inflF (k x : ℕ) (hx : 2 ≤ x) : x+1 ≤ F k x := by
  induction k generalizing x with
  | zero => simp [F,fgh_zero]
  | succ k ih =>
    rw [nextF]
    exact (ih x hx).trans (canonical_iter_mono ih hx (show 1 ≤ x by omega))

private theorem levelF {k l : ℕ} (h : k ≤ l) {x : ℕ} (hx : 2 ≤ x) : F k x ≤ F l x := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    rw [nextF]
    exact ih.trans (canonical_iter_mono (inflF _) hx (show 1 ≤ x by omega))

private theorem vector_bound {m : ℕ} {f : List.Vector ℕ m → ℕ} (hf : Nat.Primrec' f) :
    ∃ k, ∀ x ≥ 2, ∀ v, (∀ i, v.get i ≤ x) → f v ≤ F k x := by
  induction hf with
  | zero => exact ⟨0,fun _ _ _ _ => Nat.zero_le _⟩
  | succ =>
    refine ⟨0,fun x _ v hv => ?_⟩
    simpa [F,fgh_zero,List.Vector.get_zero] using Nat.succ_le_succ (hv 0)
  | get i => exact ⟨0,fun x hx v hv => (hv i).trans ((Nat.le_succ _).trans (inflF 0 x hx))⟩
  | @comp m n f g _ _ ihf ihg =>
    obtain ⟨j,hj⟩ := ihf
    choose d hd using ihg
    let k := max j (Finset.univ.sup d)
    have hjk : j ≤ k := le_max_left ..
    have hdk (i) : d i ≤ k := (Finset.le_sup (f := d) (Finset.mem_univ i)).trans (le_max_right ..)
    refine ⟨k+1,fun x hx v hv => ?_⟩
    have h2 : 2 ≤ F k x := hx.trans ((Nat.le_succ x).trans (inflF k x hx))
    have hh := hj (F k x) h2 (List.Vector.ofFn (fun i => g i v)) (fun i => by
      simpa only [List.Vector.get_ofFn] using (hd i x hx v hv).trans (levelF (hdk i) hx))
    rw [nextF]
    exact (hh.trans (levelF hjk h2)).trans (canonical_iter_mono (inflF k) hx (show 2 ≤ x from hx))
  | @prec n f g _ _ ihf ihg =>
    obtain ⟨i,hi⟩ := ihf
    obtain ⟨j,hj⟩ := ihg
    let k := max i j
    refine ⟨k+2,fun x hx v hv => ?_⟩
    have hh : v.head ≤ x := by simpa only [List.Vector.get_zero] using hv 0
    have ht (l : Fin n) : v.tail.get l ≤ x := by simpa using hv l.succ
    let R (b : ℕ) := Nat.rec (motive := fun _ => ℕ) (f v.tail) (fun y z => g (List.Vector.cons y (List.Vector.cons z v.tail))) b
    have inc := canonical_iter_mono (inflF k) hx
    have hb (b : ℕ) (h : b ≤ x) : R b ≤ (F k)^[b+1] x := by
      induction b with
      | zero => exact (hi x hx v.tail ht).trans (levelF (le_max_left ..) hx)
      | succ b ih =>
        let z := (F k)^[b+1] x
        have hxz : x ≤ z := inc (Nat.zero_le (b+1))
        have hz := hx.trans hxz
        have hg := hj z hz (List.Vector.cons b (List.Vector.cons (R b) v.tail)) (fun l => by
          refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun t => ?_) l) l
          · exact (Nat.le_of_succ_le h).trans hxz
          · exact ih (Nat.le_of_succ_le h)
          · simpa using (ht t).trans hxz)
        rw [show b+1+1 = (b+1).succ by rfl,Function.iterate_succ_apply']
        exact hg.trans (levelF (le_max_right ..) hz)
    have hlast := (hb v.head hh).trans (inc (Nat.succ_le_succ hh))
    change R v.head ≤ (F k)^[x+1] x at hlast
    rw [Function.iterate_succ_apply',← nextF] at hlast
    have hz : 2 ≤ F (k+1) x := hx.trans ((Nat.le_succ x).trans (inflF _ x hx))
    rw [nextF (k+1)]
    exact (hlast.trans (levelF (Nat.le_succ k) hz)).trans (canonical_iter_mono (inflF _) hx hx)

theorem finite_dominates_primrec {f : ℕ → ℕ} (h : Primrec f) :
    ∃ k : ℕ, ∀ x ≥ 2, f x ≤ fgh (k : Ordinal.{0}) x := by
  obtain ⟨k,hk⟩ := vector_bound (Nat.Primrec'.of_prim (n := 1) (h.comp Primrec.vector_head))
  refine ⟨k,fun x hx => ?_⟩
  simpa using hk x hx (List.Vector.ofFn fun _ => x) (by simp)

private theorem fghT_of_finite_repr (k : ℕ) (t : VT) (hr : t.repr = k) : fghT t = F k := by
  induction k generalizing t with
  | zero => rw [fghT_of_repr_zero (by simpa using hr)]; exact fgh_zero.symm
  | succ k ih =>
    obtain ⟨u,hu,he⟩ := vfs_of_repr_succ (by simpa only [Nat.cast_succ] using hr)
    funext x
    rw [fghT_of_some hu, ih u he, nextF]

/-- Every sufficiently large available slack M buys an entire clock of any
prescribed primitive recursive length f(M), with one colour. -/
theorem one_colour_clock {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ n, ∀ M ≥ n, ∃ cs : List (T Unit), BadWL M cs ∧ f M ≤ cs.length := by
  obtain ⟨k,hk⟩ := finite_dominates_primrec hf
  have hlim : ω ≤ levelBase 1 0 := (left_le_opow _ (nf_levelBase 1).2).trans_eq (levelBase_eps 0 0)
  obtain ⟨t,_,he⟩ := C.normalForm_below_levelBase 1 k ((natCast_lt_omega0 k).trans_le hlim)
  refine ⟨2*ρ7 (ts t)+2,fun M hM => ?_⟩
  obtain ⟨xs,hb,hl⟩ := TREEk_ge_fghT 0 t (he ▸ (natCast_lt_omega0 k).trans_le hlim) M
  let e : Fin 1 ≃ Unit := Equiv.ofUnique _ _
  have h := mapped_bad e e.symm e.symm_apply_apply hb
  rw [fghT_of_finite_repr k t he] at hl
  refine ⟨_,⟨fun i hi => ?_,h.no_emb⟩,?_⟩
  · have := h.size_le i hi
    omega
  · simpa only [List.length_map] using (hk M (by omega)).trans hl

/-- Uniform size control of the coded states by a single monotone primitive
recursive function suffices; there is no clock hypothesis in this theorem. -/
theorem hardy_le_TREE_of_primrec_code (s : LimitSteps) (start : ℕ → Ordinal.{0})
    (code : (n : ℕ) → Ordinal.{0} → T (Fin (n+2))) (g : ℕ → ℕ)
    (hg : Primrec g) (hm : Monotone g)
    (size : ∀ n j (hj : j < (states s (start n) n).length),
      (code n (states s (start n) n)[j]).size ≤ g (n+j))
    (reflect : ∀ n u, u ≤ start n → ∀ v < u, ¬ T.Emb (code n u) (code n v)) :
    ∀ᶠ n in Filter.atTop, hardy s (start n) n ≤ treeNumber (n+6) := by
  let A (k : ℕ) := 4*(g k+k+10)
  have hp : Primrec A := Primrec.nat_mul.comp (.const 4)
    (Primrec.nat_add.comp (Primrec.nat_add.comp hg .id) (.const 10))
  obtain ⟨n0,hn⟩ := one_colour_clock (hp.comp Primrec.succ)
  filter_upwards [Filter.eventually_ge_atTop n0] with n h
  exact hardy_le_TREE_of_clock s (start n) n (code n) g A
    (fun _ _ hle => Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.add_le_add (hm hle) hle) 10))
    (fun _ => le_rfl) (fun m hm => hn m (h.trans hm)) (size n) (reflect n)

/-- Primitive recursive closure of the local cost estimates. The bound at
position j only uses n+j, independently of how long the computation runs. -/
def runBudget (seed : ℕ → ℕ) (step : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (seed 0) (fun k u => max (seed (k+1)) (max u (step u k)))

theorem runBudget_primrec {seed : ℕ → ℕ} {step : ℕ → ℕ → ℕ}
    (hs : Primrec seed) (ht : Primrec₂ step) : Primrec (runBudget seed step) :=
  Primrec.nat_rec₁ _ (Primrec.nat_max.comp₂ (hs.comp₂ (Primrec.succ.comp₂ Primrec₂.left))
    (Primrec.nat_max.comp₂ Primrec₂.right (ht.comp₂ Primrec₂.right Primrec₂.left)))

theorem runBudget_mono (seed : ℕ → ℕ) (step : ℕ → ℕ → ℕ) : Monotone (runBudget seed step) :=
  monotone_nat_of_le_succ (fun _ => (le_max_left ..).trans (le_max_right ..))

/-- Both the starting representation and one local update may depend on the
moving level. Their numerical bounds must be uniform in that level. The
result is the ordinary TREE lower bound with the paper's six extra labels. -/
theorem hardy_le_TREE_of_local_cost (s : LimitSteps) (start : ℕ → Ordinal.{0})
    (code : (n : ℕ) → Ordinal.{0} → T (Fin (n+2))) (C : ℕ → Ordinal.{0} → ℕ)
    (seed V : ℕ → ℕ) (step : ℕ → ℕ → ℕ)
    (hs : Primrec seed) (hv : Primrec V) (ht : Primrec₂ step)
    (mv : Monotone V) (mt : ∀ {x y i j}, x ≤ y → i ≤ j → step x i ≤ step y j)
    (initial : ∀ n, C n (start n) ≤ seed n)
    (succCost : ∀ n a, a+1 ≤ start n → ∀ k, C n a ≤ step (C n (a+1)) k)
    (limCost : ∀ n a, a ≤ start n → IsSuccLimit a → ∀ x, C n (s.bracket a x) ≤ step (C n a) x)
    (size : ∀ n a, a ≤ start n → (code n a).size ≤ V (C n a))
    (reflect : ∀ n u, u ≤ start n → ∀ v < u, ¬ T.Emb (code n u) (code n v)) :
    ∀ᶠ n in Filter.atTop, hardy s (start n) n ≤ treeNumber (n+6) := by
  let U := runBudget seed step
  have hseed (n : ℕ) : seed n ≤ U n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left ..
  have hstep (k : ℕ) : step (U k) k ≤ U (k+1) := (le_max_right ..).trans (le_max_right ..)
  apply hardy_le_TREE_of_primrec_code s start code (V ∘ U) (hv.comp (runBudget_primrec hs ht))
    (mv.comp (runBudget_mono seed step)) _ reflect
  intro n j hj
  obtain ⟨_,_,hb⟩ := states_spec s (start n) n
  apply (size _ _ (hb _ (List.getElem_mem _))).trans
  apply mv
  exact states_cost s (C n) U (start n)
    (fun a ha k h => (succCost n a ha k).trans ((mt h le_rfl).trans (hstep k)))
    (fun a ha hl x k hx h => (limCost n a ha hl x).trans ((mt h hx).trans (hstep k)))
    (start n) n n le_rfl le_rfl ((initial n).trans (hseed n)) j hj

end
end TreeLean.FDW
