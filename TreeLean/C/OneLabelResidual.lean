import TreeLean.C.ResidualImage

/-!
# Size of the first residual for one label and unbounded branching

In the variadic bounding lemma the label at arity `p` contains a product of the
first `p+1` word orders. The two-register syntax below lets successive products
share that prefix. It has a fixed alphabet, including its two variable names.
Its semantics expands into the existing order names, with their usual ordinal
interpretation `o`. No instruction is specific to forbidden trees.
-/

open Ordinal

namespace TreeLean.C.OneLabel

/-- One opcode, a unary-delimited bit width, then two fields of that width
for the alphabet size and the excluded label. -/
def exceptTokens (k : ℕ) := 2 + 3 * (Nat.log 2 k + 1)

mutual
  /-- Tree expressions have fixed-arity constructors and can designate one
  of two labels for an additional variadic constructor. -/
  inductive NameExpr where
    | sum (xs : NamesExpr)
    | prod (xs : NamesExpr)
    | tree (labels : NamesExpr)
    | treeVar (v : Fin 2) (labels : NamesExpr)
    | treeExcept (k : ℕ) (v : Fin k) (labels : NamesExpr)
    | bind (value : NamesExpr) (body : NameExpr)
  /-- Expressions denoting lists of names. Variables refer to the two most recent bindings. -/
  inductive NamesExpr where
    | nil | newest | previous
    | snoc (xs : NamesExpr) (x : NameExpr)
end

mutual
  def NameExpr.eval : NameExpr → List Nm → List Nm → Nm
    | .sum xs, a, b => .sumL (xs.eval a b)
    | .prod xs, a, b => .prodL (xs.eval a b)
    | .tree xs, a, b => .tree ∅ (xs.eval a b)
    | .treeVar v xs, a, b => .tree {v.val} (xs.eval a b)
    | .treeExcept k v xs, a, b => .tree ((Finset.range k).erase v.val) (xs.eval a b)
    | .bind v body, a, b => body.eval (v.eval a b) a
  def NamesExpr.eval : NamesExpr → List Nm → List Nm → List Nm
    | .nil, _, _ => []
    | .newest, a, _ => a
    | .previous, _, b => b
    | .snoc xs x, a, b => xs.eval a b ++ [x.eval a b]
end

mutual
  def NameExpr.tokens : NameExpr → ℕ
    | .sum xs | .prod xs | .tree xs => xs.tokens + 1
    | .treeVar _ xs => xs.tokens + 2
    | .treeExcept k _ xs => xs.tokens + exceptTokens k
    | .bind v body => v.tokens + body.tokens + 1
  def NamesExpr.tokens : NamesExpr → ℕ
    | .nil | .newest | .previous => 1
    | .snoc xs x => xs.tokens + x.tokens + 1
end

def word (x : NameExpr) : NameExpr := .tree (.snoc (.snoc .nil (.prod .nil)) x)
def label : NameExpr := .sum (.snoc (.snoc .nil (.sum .nil)) (.prod .newest))

mutual
  /-- Code for the residual after forbidding one tree. -/
  def encode {L : Type} : T L → NameExpr
    | .node _ cs => .bind .nil (.bind .nil (encodeForest cs))
  /-- Registers on entry are completed labels, then word orders processed so far. -/
  def encodeForest {L : Type} : List (T L) → NameExpr
    | [] => .tree .newest
    | c :: cs => .bind (.snoc .previous (word (encode c)))
        (.bind (.snoc .previous label) (encodeForest cs))
end

mutual
  theorem encode_tokens {L : Type} : ∀ t : T L, (encode t).tokens + 20 = 26 * t.size
    | .node _ cs => by
      simp only [encode, NameExpr.tokens, NamesExpr.tokens, T.size, encodeForest_tokens]; omega
  theorem encodeForest_tokens {L : Type} : ∀ cs : List (T L),
      (encodeForest cs).tokens = 26 * T.sizeL cs + 2
    | [] => rfl
    | c :: cs => by
      simp only [encodeForest, word, label, NameExpr.tokens, NamesExpr.tokens, T.sizeL,
        encodeForest_tokens cs]
      have := encode_tokens c
      omega
end

/-- Unfolded order name described by the compact expression. -/
def residual {L : Type} (t : T L) : Nm := (encode t).eval [] []

private theorem encode_closed {L : Type} (t : T L) (a b : List Nm) :
    (encode t).eval a b = residual t := by cases t; rfl

/-- One label per prefix, in arity order. -/
def prefixLabels (ws : List Nm) : List Nm → List Nm
  | [] => []
  | w :: rest => .sumL [default, .prodL (ws ++ [w])] :: prefixLabels (ws ++ [w]) rest

private theorem evalForest {L : Type} (cs : List (T L)) (labels ws : List Nm) :
    (encodeForest cs).eval labels ws =
      .tree ∅ (labels ++ prefixLabels ws (cs.map fun c => wordN (residual c))) := by
  induction cs generalizing labels ws with
  | nil => simp [encodeForest, NameExpr.eval, NamesExpr.eval, prefixLabels]
  | cons c cs ih =>
    simp only [encodeForest, NameExpr.eval, NamesExpr.eval, word, label, encode_closed,
      List.map_cons, prefixLabels, ih, List.append_assoc, List.cons_append, List.nil_append]
    rfl

/-- The ordinary name consists of one fixed-arity label for each nonempty prefix. -/
theorem residual_eq {L : Type} (a : L) (cs : List (T L)) :
    residual (.node a cs) = .tree ∅ (prefixLabels [] (cs.map fun c => wordN (residual c))) := by
  change (encodeForest cs).eval [] [] = _
  rw [evalForest, List.nil_append]

theorem prefixLabels_length (ws rest : List Nm) : (prefixLabels ws rest).length = rest.length := by
  induction rest generalizing ws with
  | nil => rfl
  | cons x xs ih => simp [prefixLabels, ih]

theorem prefixLabels_get (ws rest : List Nm) (i : ℕ) (h : i < rest.length) :
    (prefixLabels ws rest)[i]'(by rwa [prefixLabels_length]) =
      .sumL [default, .prodL (ws ++ rest.take (i+1))] := by
  induction rest generalizing ws i with
  | nil => simp at h
  | cons w rest ih =>
    cases i with
    | zero => simp [prefixLabels]
    | succ i => simpa [prefixLabels, List.append_assoc] using ih (ws ++ [w]) i (by simpa using h)

/-- Prefixes describe the fixed-arity labels produced by the variadic residual step. -/
theorem prefixLabels_eq_YsV (cs : List Nm) (zs : List U) (hl : cs.length = zs.length) :
    prefixLabels [] (cs.map wordN) = YsV [] zs (fun i => cs.getD i default) := by
  apply List.ext_getElem
  · simp [prefixLabels_length, YsV_length, hl]
  · intro i hi hj
    have hc : i < cs.length := by simpa [prefixLabels_length] using hi
    rw [prefixLabels_get _ _ _ (by simpa using hc), YsV_lt _ _ _ (hl ▸ hc)]
    simp only [List.nil_append, List.getD_nil]
    congr 2
    unfold Lp
    simp only [List.cons.injEq, Nm.prodL.injEq, and_true]
    apply List.ext_getElem
    · simp [Nat.min_eq_left (show i + 1 ≤ cs.length by omega)]
    · intro j hleft hright
      have hjc : j < cs.length := by
        simp only [List.length_take, List.length_map, Nat.lt_min] at hleft
        exact hleft.2
      rw [List.getElem_take, List.getElem_map, List.getElem_ofFn,
        List.getD_eq_getElem _ default hjc]

private theorem residual_node {L : Type} (a : L) (cs : List (T L)) (zs : List U)
    (hl : cs.length = zs.length) :
    residual (.node a cs) = .tree ∅ (YsV [] zs (fun i => (cs.map residual).getD i default)) := by
  rw [residual_eq, ← prefixLabels_eq_YsV (cs.map residual) zs (by simpa using hl)]
  simp [List.map_map, Function.comp_def]

/-- Soundness for the actual variadic residual construction. -/
theorem residual_good_small : ∀ t : T (Fin 1), ∃ e, Good (.tree (Finset.range 1) []) (enc t) (residual t) e ∧ SmallImage e
  | .node a cs => by
    classical
    rw [enc_node, residual_node a cs (cs.map enc) (by simp)]
    have h : ∀ i : ℕ, ∃ e : U → U, SmallImage e ∧ ∀ hi : i < (cs.map enc).length,
        Good (.tree (Finset.range 1) []) ((cs.map enc).getD i default)
          ((cs.map residual).getD i default) e := by
      intro i
      by_cases hi : i < cs.length
      · obtain ⟨e, he, hs⟩ := residual_good_small cs[i]
        exact ⟨e, hs, fun _ => by simpa [List.getElem?_eq_getElem hi] using he⟩
      · exact ⟨id, small_id, fun hc => False.elim (hi (by simpa using hc))⟩
    choose e hs he using h
    have ha : a.val = 0 := by omega
    have hg := good_var (Ys := []) (zs := cs.map enc) (a := a.val) (Z' := _)
      (eZ := e) (V := Finset.range 1) (by simp) he
    exact ⟨_, by simpa [ha] using hg, small_eVar _ _ _ _ hs⟩
termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem (List.getElem_mem hi); simp_wf; omega

theorem residual_good (t : T (Fin 1)) : ∃ e, Good (.tree (Finset.range 1) []) (enc t) (residual t) e :=
  let ⟨e,h,_⟩ := residual_good_small t
  ⟨e,h⟩

theorem size_enc {k : ℕ} : ∀ t : T (Fin k), (enc t).size = 2*t.size
  | .node a cs => by
    have h (x) (_hx : x ∈ cs) := size_enc x
    have aux (l : List (T (Fin k))) (hl : ∀ x ∈ l, (enc x).size = 2*x.size) :
        T.sizeL (l.map enc) = 2*T.sizeL l := by
      induction l with
      | nil => rfl
      | cons c l ih =>
        have := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        simp [T.sizeL,hl c (by simp)]; omega
    rw [enc_node]; simp [T.size,T.sizeL,aux cs h]; omega
termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem _hx; simp_wf; omega

/-- Order reflection on trees with Friedman's unordered embedding. -/
theorem firstResidual_small (z : T (Fin 1)) :
    ∃ e : T (Fin 1) → U, (∀ t, (e t).size + 2 ≤ 16*t.size) ∧
      (∀ u, ¬ T.Emb z u → mem (residual z) (e u)) ∧
      (∀ u v, ¬ T.Emb z u → ¬ T.Emb z v → le (residual z) (e u) (e v) → T.Emb u v) := by
  obtain ⟨e, hg, hs⟩ := residual_good_small z
  have reflect (u v : T (Fin 1)) (h : le (.tree (Finset.range 1) []) (enc u) (enc v)) :
      T.Emb u v := emb_of_leT_enc h u v rfl rfl
  have hbound (t : T (Fin 1)) := hs (enc t)
  exact ⟨e ∘ enc, fun t => by have := hbound t; rw [size_enc] at this; dsimp; omega, fun u hu => hg.mem _ (mem_enc u) (fun h => hu (reflect _ _ h)),
    fun u v hu hv h => reflect _ _ (hg.refl _ _ (mem_enc u) (fun h => hu (reflect _ _ h))
      (mem_enc v) (fun h => hv (reflect _ _ h)) h)⟩

theorem firstResidual (z : T (Fin 1)) :
    ∃ e : T (Fin 1) → U,
      (∀ u, ¬ T.Emb z u → mem (residual z) (e u)) ∧
      (∀ u v, ¬ T.Emb z u → ¬ T.Emb z v → le (residual z) (e u) (e v) → T.Emb u v) :=
  let ⟨e,_,h⟩ := firstResidual_small z
  ⟨e,h⟩

mutual
  /-- Fully expanded constructor count. All variadic label sets in the output are empty. -/
  def nameSize : Nm → ℕ
    | .sumL xs | .prodL xs => namesSize xs + 1
    | .tree v xs => namesSize xs + v.card + 1
  def namesSize : List Nm → ℕ
    | [] => 0
    | x :: xs => nameSize x + namesSize xs
end

theorem namesSize_append (xs ys : List Nm) :
    namesSize (xs ++ ys) = namesSize xs + namesSize ys := by
  induction xs with
  | nil => simp [namesSize]
  | cons x xs ih => simp [namesSize, ih, Nat.add_assoc]

private theorem expand_node {s B v : ℕ} (hB : 1 ≤ B) (hv : v ≤ 2 ^ s * B) :
    v + 1 ≤ 2 ^ (s + 1) * B := by
  have h := Nat.one_le_two_pow (n := s)
  rw [pow_succ]; nlinarith

private theorem expand_pair {s t B u v : ℕ} (hu : u ≤ 2 ^ s * B) (hv : v ≤ 2 ^ t * B) :
    u + v ≤ 2 ^ (s + t + 1) * B := by
  have hs : 2 ^ s * B ≤ 2 ^ (s + t) * B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have ht : 2 ^ t * B ≤ 2 ^ (s + t) * B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_succ]; nlinarith

mutual
  private theorem expand_bound (x : NameExpr) (a b : List Nm) (B : ℕ)
      (hB : 1 ≤ B) (ha : namesSize a ≤ B) (hb : namesSize b ≤ B) :
      nameSize (x.eval a b) ≤ 2 ^ x.tokens * B := by
    cases x with
    | sum xs | prod xs => exact expand_node hB (expandList_bound xs _ _ _ hB ha hb)
    | tree xs =>
      simpa [NameExpr.eval, nameSize, NameExpr.tokens] using
        expand_node hB (expandList_bound xs _ _ _ hB ha hb)
    | treeVar v xs =>
      simpa [NameExpr.eval, nameSize, NameExpr.tokens] using
        expand_node hB (expand_node hB (expandList_bound xs _ _ _ hB ha hb))
    | treeExcept k v xs =>
      have hk := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) k
      have htag : ((Finset.range k).erase v.val).card + 1 ≤ 2^(Nat.log 2 k + 1)*B := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr v.isLt), Finset.card_range]
        exact (by omega : k - 1 + 1 ≤ 2^(Nat.log 2 k + 1)).trans (Nat.le_mul_of_pos_right _ hB)
      have h := expand_pair (expandList_bound xs _ _ _ hB ha hb) htag
      simp only [NameExpr.eval, nameSize, NameExpr.tokens, Nat.add_assoc]
      apply h.trans
      apply Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)
      unfold exceptTokens
      omega
    | bind v body =>
      have h1 : B ≤ 2 ^ v.tokens * B := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      have h2 := expand_bound body (v.eval a b) a (2 ^ v.tokens * B) (hB.trans h1)
        (expandList_bound v _ _ _ hB ha hb) (ha.trans h1)
      change _ ≤ 2 ^ (v.tokens + body.tokens + 1) * B
      calc _ ≤ _ := h2
           _ = 2 ^ (v.tokens + body.tokens) * B := by rw [pow_add]; ring
           _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  private theorem expandList_bound (xs : NamesExpr) (a b : List Nm) (B : ℕ)
      (hB : 1 ≤ B) (ha : namesSize a ≤ B) (hb : namesSize b ≤ B) :
      namesSize (xs.eval a b) ≤ 2 ^ xs.tokens * B := by
    cases xs with
    | nil => simp [NamesExpr.eval, namesSize]
    | newest => simpa [NamesExpr.eval, NamesExpr.tokens] using (show namesSize a ≤ 2 * B by omega)
    | previous => simpa [NamesExpr.eval, NamesExpr.tokens] using (show namesSize b ≤ 2 * B by omega)
    | snoc xs x =>
      simp only [NamesExpr.eval, namesSize_append, namesSize, Nat.add_zero, NamesExpr.tokens]
      exact expand_pair (expandList_bound xs _ _ _ hB ha hb) (expand_bound x _ _ _ hB ha hb)
end

/-- Bound even when all shared prefixes have been expanded into an ordinary name. -/
theorem residual_size {L : Type} (t : T L) : nameSize (residual t) ≤ 2 ^ (26 * t.size - 20) := by
  have h := expand_bound (encode t) [] [] 1 (by decide) (by decide) (by decide)
  have ht := encode_tokens t
  simpa [residual, show 26 * t.size - 20 = (encode t).tokens by omega] using h

/-- Each new binary root has the preceding tree as its first child and a leaf as its second. -/
def comb : ℕ → T (Fin 1)
  | 0 => .leaf 0
  | d+1 => .node 0 [comb d, .leaf 0]

/-- This family uses just two more vertices per step. -/
theorem comb_size (d : ℕ) : (comb d).size = 2*d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [comb, T.size, T.sizeL, ih]; omega

/-- Literal expansion duplicates the preceding name even on binary trees. -/
theorem comb_expansion (d : ℕ) : nameSize (residual (comb d)) + 14 = 15 * 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have step : nameSize (residual (comb (d+1))) = 2 * nameSize (residual (comb d)) + 14 := by
      change nameSize (residual (.node 0 [comb d, .leaf 0])) = _
      rw [residual_eq]
      simp [prefixLabels, wordN, residual_eq, T.leaf, nameSize, namesSize,
        show (default : Nm) = .sumL [] from rfl]
      omega
    rw [step, pow_succ]
    omega

end TreeLean.C.OneLabel
