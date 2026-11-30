import TreeLean.C.BadLengthComparison
import TreeLean.C.FiniteLabelResidual
import TreeLean.C.RankLower
import Mathlib.Data.Fin.Tuple.Basic

/-! # A uniform rank ceiling for finitely many labels

Forbidding a node removes its root label from the variadic constructors. Its
children contribute word orders and finite prefix products. Induction shows
that all these ordinals stay below the first common fixed point of the lower
Veblen levels, including when the forbidden tree has unbounded arity across
instances. Once the first tree is forbidden, the usual residual rank suffices.
-/

namespace TreeLean.C
open Ordinal
open OneLabel (nameSize)

/-- The receiving order after one prohibition lies strictly below the ceiling,
even though the original name itself has ordinal `levelBase (k+1) 1`. -/
theorem finite_label_residual {k d : ℕ} (t : T (Fin (k+1))) (ht : OneLabel.ArityLE d t) :
    ∃ B e, Good (.tree (Finset.range (k+1)) []) (enc t) B e ∧ o B < (FiniteLabel.cap k (d+1)).repr ∧
      SmallImage e ∧ nameSize B ≤ (k+1) * nameSize (OneLabel.residual t) := by
  obtain ⟨e, hg, hs⟩ := FiniteLabel.residual_good_small t
  exact ⟨FiniteLabel.residual t, e, hg, FiniteLabel.residual_lt_cap ht (by omega) (Or.inl (by omega)),
    hs, FiniteLabel.residual_weight t⟩

/-- A rank on finite bad prefixes of unordered, unbounded-arity trees with any
positive number of labels. The empty prefix starts at argument zero of its level. -/
theorem finite_label_rank (k : ℕ) :
    ∃ ρ : List (T (Fin (k+1))) → Ordinal.{0}, ρ [] = levelBase (k+1) 0 ∧
      ∀ s x, BadR T.Emb (s ++ [x]) → ρ (s ++ [x]) < ρ s := by
  classical
  choose B e hg using fun z : T (Fin (k+1)) =>
    finite_label_residual z (OneLabel.arity_of_size z z.size le_rfl)
  choose r hr hstep using fun z => rank_bad (B z)
  let ρ : List (T (Fin (k+1))) → Ordinal.{0}
    | [] => levelBase (k+1) 0
    | z :: xs => r z (xs.map (e z ∘ enc))
  refine ⟨ρ, rfl, ?_⟩
  rintro (_ | ⟨z, xs⟩) x hb
  · exact (hr x).trans_lt ((hg x).2.1.trans (FiniteLabel.cap_lt_level k _))
  · have henc := badR_enc (fun i j hj hij => hb i j hij hj)
    obtain ⟨havoid, hbad⟩ := badR_cons.1 (by simpa only [List.cons_append, List.map_cons] using henc)
    let ys := (xs ++ [x]).map enc
    have hm : ∀ u ∈ ys, mem (.tree (Finset.range (k+1)) []) u := by
      intro u hu
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hu
      exact mem_enc t
    have hmem : ∀ y ∈ ys.map (e z), mem (B z) y := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
      exact (hg z).1.mem _ (hm _ hu) (havoid _ hu)
    have htail : BadR (le (B z)) (ys.map (e z)) := by
      intro i j hij hj h
      have hj' : j < ys.length := by simpa using hj
      have hi := hij.trans hj'
      simp only [List.getElem_map] at h
      exact hbad i j hij hj' ((hg z).1.refl _ _ (hm _ (List.getElem_mem hi)) (havoid _ (List.getElem_mem hi))
        (hm _ (List.getElem_mem hj')) (havoid _ (List.getElem_mem hj')) h)
    simp only [List.cons_append, ρ, List.map_append, List.map_singleton, Function.comp_apply]
    apply hstep z (xs.map (e z ∘ enc)) (e z (enc x))
    · simpa [ys, List.map_map] using hmem
    · simpa [ys, List.map_map] using htail

/-- The initial state uses the actual residual name, so arity information about
the forbidden tree can be used before the next residual step. -/
theorem finite_label_initial_state (k N : ℕ) (z : T (Fin (k+1))) (hz : z.size ≤ N+1) :
    ∃ S : ResidualState T.Emb T.size [z] (OneLabel.firstBudget ((k+4)*(N+4)+1)),
      S.name = FiniteLabel.residual z := by
  obtain ⟨e, good, hsmall⟩ := FiniteLabel.residual_good_small z
  have reflect (u v : T (Fin (k+1)))
      (h : le (.tree (Finset.range (k+1)) []) (enc u) (enc v)) : T.Emb u v :=
    emb_of_leT_enc h u v rfl rfl
  have avoid (u : T (Fin (k+1))) (hu : Avoids T.Emb [z] u) :
      ¬ le (.tree (Finset.range (k+1)) []) (enc z) (enc u) :=
    fun h => hu z (by simp) (reflect _ _ h)
  refine ⟨{ name := FiniteLabel.residual z, embed := e ∘ enc, weight := ?_, image := ?_,
            member := fun u hu => good.mem _ (mem_enc u) (avoid u hu)
            reflect := fun u v hu hv h => reflect _ _ (good.refl _ _ (mem_enc u) (avoid u hu)
              (mem_enc v) (avoid v hv) h) }, rfl⟩
  · have count := OneLabel.residual_size_shifted z
    have hn : nameSize (OneLabel.residual z) ≤ 2^(z.size+2) := by
      rw [pow_add]; omega
    apply (FiniteLabel.residual_weight z).trans ((Nat.mul_le_mul (Nat.lt_two_pow_self.le : k+1 ≤ 2^(k+1)) hn).trans _)
    change 2^(k+1)*2^(z.size+2) ≤ 2^(26*((k+4)*(N+4)+1)-20)
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have : k + N + 8 ≤ (k+4)*(N+4) := by nlinarith
    omega
  · intro u
    have h := hsmall (enc u)
    rw [OneLabel.size_enc] at h
    change (e (enc u)).size ≤ 16*u.size
    omega

/-- The general size bound on the first residual, without an arity restriction. -/
theorem finite_label_first_state (k N : ℕ) (z : T (Fin (k+1))) (hz : z.size ≤ N+1) :
    ∃ S : ResidualState T.Emb T.size [z] (OneLabel.firstBudget ((k+4)*(N+4)+1)),
      o S.name < (FiniteLabel.cap k (N+2)).repr := by
  obtain ⟨S, hs⟩ := finite_label_initial_state k N z hz
  exact ⟨S, hs ▸ FiniteLabel.residual_lt_cap (OneLabel.arity_of_size z _ hz) (by omega)
    (Or.inl (by omega))⟩

namespace FiniteLabel

/-- Ordinal ranks that decrease along bad sequences consisting of avoiders of z. -/
def RanksAvoiders (z : T (Fin k)) (ρ : List (T (Fin k)) → Ordinal.{0}) : Prop :=
  ∀ s x, (∀ y ∈ s ++ [x], ¬ T.Emb z y) → BadR T.Emb (s ++ [x]) → ρ (s ++ [x]) < ρ s

/-- Height of the bad-prefix tree of the actual residual. -/
noncomputable def residualRank (z : T (Fin k)) : Ordinal.{0} :=
  sInf {β | ∃ ρ, ρ [] = β ∧ RanksAvoiders z ρ}

/-- The infimum is attained. The size-controlled name bounds the true rank
of the residual from above. -/
theorem residualRank_spec {k : ℕ} (hk : 0 < k) (z : T (Fin k)) :
    IsLeast {β | ∃ ρ, ρ [] = β ∧ RanksAvoiders z ρ} (residualRank z) ∧
      residualRank z ≤ o (residual z) := by
  obtain ⟨e, _, hm, he, _⟩ := first_residual hk z
  obtain ⟨β, h0, hstep⟩ := rank_bad (residual z)
  have liftRank : RanksAvoiders z (fun s => β (s.map e)) := by
    intro s x ha hb
    have hmem : ∀ t ∈ (s ++ [x]).map e, mem (residual z) t := by
      intro t ht
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      exact hm v (ha v hv)
    have hbad : BadR (le (residual z)) ((s ++ [x]).map e) := by
      intro i j hij hj h
      have hj' : j < (s ++ [x]).length := by simpa using hj
      rw [List.getElem_map, List.getElem_map] at h
      exact hb i j hij hj' (he _ _ (ha _ (List.getElem_mem (hij.trans hj')))
        (ha _ (List.getElem_mem hj')) h)
    simpa using hstep (s.map e) (e x) (by simpa using hmem) (by simpa using hbad)
  let ranks := {γ | ∃ ρ, ρ [] = γ ∧ RanksAvoiders z ρ}
  have hw : β [] ∈ ranks := ⟨_, rfl, liftRank⟩
  have least : IsLeast ranks (sInf ranks) :=
    ⟨csInf_mem ⟨_, hw⟩, fun _ h => csInf_le (OrderBot.bddBelow _) h⟩
  exact ⟨least, (least.2 hw).trans h0⟩

/-- Omitting the root label leaves a complete copy of the tree order on one
fewer label in the residual. This lower bound applies whenever two or more
labels are available. -/
theorem level_le_residualRank (z : T (Fin (r+2))) :
    levelBase (r+1) 0 ≤ residualRank z := by
  obtain ⟨ρ, h0, hρ⟩ := (residualRank_spec (by omega) z).1.1
  rw [← h0]
  cases z with
  | node a cs =>
    let f := T.map a.succAbove
    have fresh (t : T (Fin (r+1))) : ¬ T.Emb (.node a cs) (f t) := by
      intro he
      have hc := cnt_mono a he
      dsimp only [f] at hc
      rw [cnt_map_avoid _ _ (Fin.succAbove_ne a)] at hc
      simp [cnt] at hc
    apply tree_rank_lower r (fun s => ρ (s.map f))
    intro s x hb
    have hbad : BadR T.Emb ((s ++ [x]).map f) := by
      intro i j hij hj
      rw [List.getElem_map, List.getElem_map]
      exact not_emb_map a.succAbove (a.insertNth 0 id) (by simp) (hb i j hij (by simpa using hj))
    have havoid : ∀ y ∈ (s ++ [x]).map f, ¬ T.Emb (.node a cs) y := by
      intro y hy
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
      exact fresh t
    simpa using hρ (s.map f) (f x) (by simpa using havoid) (by simpa using hbad)

end FiniteLabel

end TreeLean.C
