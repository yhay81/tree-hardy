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

end TreeLean.C.OneLabel
