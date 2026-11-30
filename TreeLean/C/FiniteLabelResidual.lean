import TreeLean.C.FiniteLabelCap
import TreeLean.C.NameNormalForm
import TreeLean.C.NotationControl

/-! # A shared residual expression for every finite equality alphabet

Each variadic constructor lists the full alphabet except the forbidden root
label. The instruction encodes the alphabet size and the excluded label in
binary. Binding the previous prefix lets all fixed-arity products share it.
-/

namespace TreeLean.C.FiniteLabel
open OneLabel (NameExpr NamesExpr prefixLabels nameSize namesSize ArityLE)

mutual
  /-- Shared prefixes use the same two registers as for one-label trees. -/
  def encode : T (Fin k) → NameExpr
    | .node a cs => .bind .nil (.bind .nil (encodeForest a cs))
  def encodeForest (a : Fin k) : List (T (Fin k)) → NameExpr
    | [] => .treeExcept k a .newest
    | c :: cs => .bind (.snoc .previous (OneLabel.word (encode c)))
        (.bind (.snoc .previous OneLabel.label) (encodeForest a cs))
end

mutual
  theorem encode_tokens : ∀ t : T (Fin k), (encode t).tokens + 20 = (25 + OneLabel.exceptTokens k)*t.size
    | .node a cs => by
      simp only [encode, NameExpr.tokens, NamesExpr.tokens, T.size, encodeForest_tokens,
        Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
  theorem encodeForest_tokens (a : Fin k) : ∀ cs : List (T (Fin k)),
      (encodeForest a cs).tokens = (25 + OneLabel.exceptTokens k)*T.sizeL cs + (1 + OneLabel.exceptTokens k)
    | [] => by simp [encodeForest, NameExpr.tokens, NamesExpr.tokens, T.sizeL]
    | c :: cs => by
      simp only [encodeForest, OneLabel.word, OneLabel.label, NameExpr.tokens, NamesExpr.tokens,
        T.sizeL, encodeForest_tokens a cs, Nat.mul_add]
      have := encode_tokens c
      omega
end

def residual (t : T (Fin k)) : Nm := (encode t).eval [] []

private theorem encode_closed (t : T (Fin k)) (xs ys : List Nm) :
    (encode t).eval xs ys = residual t := by cases t; rfl

private theorem evalForest (a : Fin k) (cs : List (T (Fin k))) (labels ws : List Nm) :
    (encodeForest a cs).eval labels ws =
      .tree ((Finset.range k).erase a.val) (labels ++ prefixLabels ws (cs.map fun c => wordN (residual c))) := by
  induction cs generalizing labels ws with
  | nil => simp [encodeForest, NameExpr.eval, NamesExpr.eval, prefixLabels]
  | cons c cs ih =>
    simp only [encodeForest, NameExpr.eval, NamesExpr.eval, OneLabel.word, OneLabel.label,
      encode_closed, List.map_cons, prefixLabels, ih, List.append_assoc,
      List.cons_append, List.nil_append]
    rfl

theorem residual_node (a : Fin k) (cs : List (T (Fin k))) :
    residual (.node a cs) = .tree ((Finset.range k).erase a.val)
      (prefixLabels [] (cs.map fun c => wordN (residual c))) := by
  change (encodeForest a cs).eval [] [] = _
  rw [evalForest, List.nil_append]

theorem residual_good_small : ∀ t : T (Fin k),
    ∃ e, Good (.tree (Finset.range k) []) (enc t) (residual t) e ∧ SmallImage e
  | .node a cs => by
    classical
    have h : ∀ i : ℕ, ∃ e : U → U, SmallImage e ∧ ∀ hi : i < (cs.map enc).length,
        Good (.tree (Finset.range k) []) ((cs.map enc).getD i default)
          ((cs.map residual).getD i default) e := by
      intro i
      by_cases hi : i < cs.length
      · obtain ⟨e, hg, hs⟩ := residual_good_small cs[i]
        exact ⟨e, hs, fun _ => by simpa [List.getElem?_eq_getElem hi] using hg⟩
      · exact ⟨id, small_id, fun hc => False.elim (hi (by simpa using hc))⟩
    choose e he hg using h
    have hlabels := OneLabel.prefixLabels_eq_YsV (cs.map residual) (cs.map enc) (by simp)
    simp only [List.map_map, Function.comp_def] at hlabels
    rw [enc_node, residual_node, hlabels]
    exact ⟨_, good_var (Finset.mem_range.mpr a.isLt) hg, small_eVar _ _ _ _ he⟩
termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem (List.getElem_mem hi); simp_wf; omega

private theorem prefix_size_le {k : ℕ} (hk : 1 ≤ k) {xs ys : List Nm}
    (h : List.Forall₂ (fun x y => nameSize x ≤ k * nameSize y) xs ys)
    (ws vs : List Nm) (hw : namesSize ws ≤ k * namesSize vs) :
    namesSize (prefixLabels ws xs) ≤ k * namesSize (prefixLabels vs ys) := by
  induction h generalizing ws vs with
  | nil => simp [prefixLabels, namesSize]
  | @cons x y xs ys hxy _ ih =>
    have hw' : namesSize (ws ++ [x]) ≤ k * namesSize (vs ++ [y]) := by
      simp only [OneLabel.namesSize_append, namesSize, Nat.add_zero, Nat.mul_add]; omega
    have ht := ih _ _ hw'
    simp only [prefixLabels, namesSize, nameSize, Nat.add_zero, Nat.mul_add, Nat.mul_one,
      show (default : Nm) = .sumL [] from rfl] at *
    omega

theorem residual_weight : ∀ t : T (Fin (r+1)),
    nameSize (residual t) ≤ (r+1) * nameSize (OneLabel.residual t)
  | .node a cs => by
    have h : List.Forall₂ (fun x y => nameSize x ≤ (r+1)*nameSize y)
        (cs.map fun c => wordN (residual c)) (cs.map fun c => wordN (OneLabel.residual c)) := by
      apply List.forall₂_iff_get.2
      refine ⟨by simp, fun i hi hj => ?_⟩
      have hi' : i < cs.length := by simpa using hi
      have := residual_weight cs[i]
      simp [wordN, nameSize, namesSize, Nat.mul_add]
      omega
    have hp := prefix_size_le (Nat.succ_pos r) h [] [] (by simp [namesSize])
    rw [residual_node, OneLabel.residual_eq]
    simp only [nameSize, Finset.card_erase_of_mem (Finset.mem_range.mpr a.isLt), Finset.card_range,
      Nat.add_one_sub_one, Finset.card_empty, Nat.add_zero, Nat.mul_add, Nat.mul_one]
    simp only [Nat.succ_eq_add_one] at hp
    omega
termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem (List.getElem_mem hi'); simp_wf; omega


/-- Expanded size counts every occurrence of each remaining variadic label. -/
theorem residual_size (z : T (Fin (r+1))) :
    nameSize (residual z) ≤ (r+1) * (3 * 2^z.size - 5) :=
  (residual_weight z).trans (Nat.mul_le_mul_left _ (by
    have := OneLabel.residual_size_shifted z
    omega))

/-- The budget at level zero also covers the binary word constructor. At
higher levels word orders already lie below the cap at any arity. -/
theorem residual_lt_cap {z : T (Fin (r+1))} {d j : ℕ} (hz : ArityLE d z)
    (harity : d ≤ j+1) (hword : 1 ≤ j ∨ 0 < r) : o (residual z) < (cap r j).repr := by
  induction hz with
  | node a cs hc _ ih =>
    rw [residual_node, o_tree, Finset.card_erase_of_mem (Finset.mem_range.mpr a.isLt),
      Finset.card_range, Nat.add_one_sub_one]
    apply tree_lt_cap
    · simp [oL_eq, OneLabel.prefixLabels_length]; omega
    · apply OneLabel.names_below
      apply OneLabel.prefix_below (cap_fix r j) _ _ (by simp)
      intro w hw
      obtain ⟨c, hcs, rfl⟩ := List.mem_map.1 hw
      rw [o_wordN]
      rcases hword with hj | hr
      · exact word_lt_cap hj (ih c hcs)
      · apply lower_tree_lt_cap hr
        simpa using And.intro (one_lt_of_fix (cap_fix r j)) (ih c hcs)

/-- The same explicit receiving name has a short shared expression, a bounded
expanded size, and a strict ordinal majorant whose norm is linear in the
vertex count. The map reflects the original unordered embedding on avoiders. -/
theorem first_residual {k : ℕ} (hk : 0 < k) (z : T (Fin k)) :
    ∃ e : T (Fin k) → U,
      (∀ t, (e t).size + 2 ≤ 16*t.size) ∧
      (∀ u, ¬ T.Emb z u → mem (residual z) (e u)) ∧
      (∀ u v, ¬ T.Emb z u → ¬ T.Emb z v → le (residual z) (e u) (e v) → T.Emb u v) ∧
      (encode z).tokens + 20 = (30 + 3*Nat.log 2 k)*z.size ∧
      nameSize (residual z) ≤ k*(3*2^z.size - 5) ∧
      HasForm (o (residual z)) (formBudget (k*(3*2^z.size - 5))) ∧
      NF (cap (k-1) z.size) ∧ ts (cap (k-1) z.size) = (k+2)*(z.size+3) ∧
      o (residual z) < (cap (k-1) z.size).repr ∧ (cap (k-1) z.size).repr < levelBase k 0 := by
  cases k with
  | zero => omega
  | succ r =>
    obtain ⟨e, hg, hs⟩ := residual_good_small z
    have reflect (u v : T (Fin (r+1))) (h : le (.tree (Finset.range (r+1)) []) (enc u) (enc v)) :=
      emb_of_leT_enc h u v rfl rfl
    have avoid (u) (hu : ¬ T.Emb z u) := fun h => hu (reflect z u h)
    have hn : 0 < z.size := by cases z; simp [T.size]
    have hcost : 25 + OneLabel.exceptTokens (r+1) = 30 + 3 * Nat.log 2 (r+1) := by
      unfold OneLabel.exceptTokens; omega
    refine ⟨e ∘ enc, ?_, fun u hu => hg.mem _ (mem_enc u) (avoid u hu),
      fun u v hu hv h => reflect u v (hg.refl _ _ (mem_enc u) (avoid u hu)
        (mem_enc v) (avoid v hv) h), hcost ▸ encode_tokens z, residual_size z,
      name_hasForm _ _ (residual_size z), cap_nf r _, cap_norm r _,
      residual_lt_cap (OneLabel.arity_of_size z z.size le_rfl) (by omega) (Or.inl hn),
      cap_lt_level r _⟩
    intro t
    have h := hs (enc t)
    rw [OneLabel.size_enc] at h
    change (e (enc t)).size + 2 ≤ 16*t.size
    omega

end TreeLean.C.FiniteLabel
