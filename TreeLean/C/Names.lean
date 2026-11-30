import TreeLean.Proof.NSum

/-!
# M8-C3: names of quasi-orders (after Weiermann 1994, §5)

All quasi-orders live on one carrier, the trees `U = T ℕ`. A *name* `Nm` denotes a set of
elements (`mem`) with a quasi-order (`le`):

* `sumL Bs` — tagged elements `node i [x]`, `x` in `Bs[i]`, same tag and `≤` there;
* `prodL Bs` — tuples `node 0 xs`, componentwise;
* `tree V Ys` — homeomorphic embedding of trees with two kinds of nodes:
  *variadic* nodes `node 0 (node a [] :: cs)` with label `a ∈ V` (flat) and any number of
  children, compared by Higman (strictly increasing child map); and *fixed-arity* nodes
  `node (j+1) (ℓ :: cs)` with `j` children and label `ℓ` from `Ys[j]`, compared positionally.

Ordered (Higman) child maps are stronger than the injective maps of `TREE`, so an embedding of
encodings yields an embedding in the sense of the spec (`emb_of_leT_enc`): bad sequences for
`TREE_k` stay bad for the name `tree (range k) []`.
-/

namespace TreeLean.C

open TreeLean

abbrev U := T ℕ

/-- Homeomorphic embedding of `tree V Ys`, given the orders `lY j` on the arity-`j` labels. -/
inductive LeT (lY : ℕ → U → U → Prop) : U → U → Prop where
  | sub {s : U} {b : ℕ} {ℓ : U} {ds : List U} {d : U} :
      d ∈ ds → LeT lY s d → LeT lY s (T.node b (ℓ :: ds))
  | var {ℓ : U} {cs ds : List U} (f : Fin cs.length → Fin ds.length) :
      StrictMono f → (∀ i, LeT lY (cs.get i) (ds.get (f i))) →
      LeT lY (T.node 0 (ℓ :: cs)) (T.node 0 (ℓ :: ds))
  | fix {j : ℕ} {ℓ ℓ' : U} {cs ds : List U} (h : cs.length = ds.length) :
      lY j ℓ ℓ' → (∀ i, LeT lY (cs.get i) (ds.get (Fin.cast h i))) →
      LeT lY (T.node (j + 1) (ℓ :: cs)) (T.node (j + 1) (ℓ' :: ds))

/-- Membership in `tree V Ys`. -/
inductive MemT (V : Finset ℕ) (pY : ℕ → U → Prop) : U → Prop where
  | var {a : ℕ} {cs : List U} :
      a ∈ V → (∀ c ∈ cs, MemT V pY c) → MemT V pY (T.node 0 (T.node a [] :: cs))
  | fix {j : ℕ} {ℓ : U} {cs : List U} :
      pY j ℓ → cs.length = j → (∀ c ∈ cs, MemT V pY c) → MemT V pY (T.node (j + 1) (ℓ :: cs))

/-- Names of quasi-orders. Finite tagged sums, finite products, and tree orders. (Words over
`A` are the unary trees `wordN A`; flat orders are not needed.) -/
inductive Nm where
  | sumL (Bs : List Nm)
  | prodL (Bs : List Nm)
  | tree (V : Finset ℕ) (Ys : List Nm)

/-- Higman domination of lists. -/
def Hig {α : Type} (R : α → α → Prop) (xs ys : List α) : Prop :=
  ∃ f : Fin xs.length → Fin ys.length, StrictMono f ∧ ∀ i, R (xs.get i) (ys.get (f i))

mutual
  /-- **Membership.** `sumL`: `node i [x]` with `x` in the `i`-th summand; `prodL`:
  `node 0 xs` with `xs` componentwise in the factors. -/
  def mem : Nm → U → Prop
    | .sumL Bs, T.node i cs => ∃ x, cs = [x] ∧ memL Bs i x
    | .prodL Bs, T.node a cs => a = 0 ∧ memP Bs cs
    | .tree V Ys, u => MemT V (memL Ys) u
  /-- Membership in the `j`-th name of a list. -/
  def memL : List Nm → ℕ → U → Prop
    | [], _, _ => False
    | Y :: _, 0, x => mem Y x
    | _ :: Ys, j + 1, x => memL Ys j x
  /-- Componentwise membership. -/
  def memP : List Nm → List U → Prop
    | [], [] => True
    | Y :: Ys, x :: xs => mem Y x ∧ memP Ys xs
    | _, _ => False
end

mutual
  /-- **The quasi-order.** -/
  def le : Nm → U → U → Prop
    | .sumL Bs, T.node i [x], T.node i' [x'] => i = i' ∧ leL Bs i x x'
    | .sumL _, _, _ => False
    | .prodL Bs, T.node _ xs, T.node _ ys => leP Bs xs ys
    | .tree _ Ys, x, y => LeT (leL Ys) x y
  /-- The order of the `j`-th name of a list. -/
  def leL : List Nm → ℕ → U → U → Prop
    | [], _, _, _ => False
    | Y :: _, 0, x, y => le Y x y
    | _ :: Ys, j + 1, x, y => leL Ys j x y
  /-- Componentwise order. -/
  def leP : List Nm → List U → List U → Prop
    | [], [], [] => True
    | Y :: Ys, x :: xs, y :: ys => le Y x y ∧ leP Ys xs ys
    | _, _, _ => False
end

/-! ## TREE trees as elements of `tree (range k) []` -/

/-- The encoding of a `k`-labelled tree. -/
def enc {k : ℕ} : T (Fin k) → U
  | T.node a ts => T.node 0 (T.node a.val [] :: ts.attach.map fun ⟨t, _⟩ => enc t)

theorem enc_node {k : ℕ} (a : Fin k) (ts : List (T (Fin k))) :
    enc (T.node a ts) = T.node 0 (T.node a.val [] :: ts.map enc) := by
  rw [enc]; congr 2
  conv_rhs => rw [← List.attach_map_subtype_val ts]
  rw [List.map_map]; rfl

theorem memT_enc {k : ℕ} : ∀ t : T (Fin k), MemT (Finset.range k) (memL []) (enc t)
  | T.node a ts => by
    rw [enc_node]
    refine MemT.var (by simp) (fun c hc => ?_)
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hc
    have : sizeOf t' < sizeOf (T.node a ts) := by
      have := List.sizeOf_lt_of_mem ht'
      simp only [T.node.sizeOf_spec]; omega
    exact memT_enc t'
termination_by t => sizeOf t

theorem mem_enc {k : ℕ} (t : T (Fin k)) : mem (.tree (Finset.range k) []) (enc t) := by
  rw [mem]; exact memT_enc t

/-- **Reflection.** An ordered embedding of encodings is an embedding of `TREE` trees. -/
theorem emb_of_leT_enc {k : ℕ} {lY : ℕ → U → U → Prop} :
    ∀ {x y : U}, LeT lY x y → ∀ (s t : T (Fin k)), x = enc s → y = enc t → T.Emb s t := by
  intro x y h
  induction h with
  | @sub s b ℓ ds d hd _ ih =>
    intro s' t hs ht
    obtain ⟨a, ts⟩ := t
    rw [enc_node] at ht
    simp only [T.node.injEq] at ht
    obtain ⟨-, -, rfl⟩ := ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
    exact T.Emb.sub hc (ih s' c hs rfl)
  | @var ℓ cs ds f hf _ ih =>
    intro s t hs ht
    obtain ⟨a, ss⟩ := s
    obtain ⟨b, ts⟩ := t
    rw [enc_node] at hs ht
    simp only [T.node.injEq, List.cons.injEq] at hs ht
    obtain ⟨-, hℓ, rfl⟩ := hs
    obtain ⟨-, hℓ', rfl⟩ := ht
    have hab : a = b := by
      have := hℓ.symm.trans hℓ'
      simp only [T.node.injEq] at this
      exact Fin.ext this.1
    subst hab
    refine T.Emb.root a ss ts (fun i => Fin.cast (by simp) (f (Fin.cast (by simp) i)))
      (fun i j hij => ?_) (fun i => ?_)
    · have h1 := Fin.cast_injective _ hij
      exact Fin.cast_injective _ (hf.injective h1)
    · have := ih (Fin.cast (by simp) i) (ss.get i) (ts.get (Fin.cast (by simp)
        (f (Fin.cast (by simp) i)))) (by simp) (by simp)
      exact this
  | fix h _ _ _ =>
    intro s t hs ht
    obtain ⟨a, ss⟩ := s
    rw [enc_node] at hs
    simp only [T.node.injEq] at hs
    omega

/-- **Bad sequences transfer.** A bad sequence for `TREE_k` encodes a bad sequence for the
name `tree (range k) []`. -/
theorem badR_enc {k : ℕ} {seq : List (T (Fin k))}
    (h : ∀ i j (hj : j < seq.length) (hij : i < j),
      ¬ T.Emb (seq[i]'(Nat.lt_trans hij hj)) seq[j]) :
    BadR (le (.tree (Finset.range k) [])) (seq.map enc) := by
  intro i j hij hj hle
  simp only [List.length_map] at hj
  simp only [List.getElem_map] at hle
  rw [le] at hle
  exact h i j hj hij (emb_of_leT_enc hle _ _ rfl rfl)

end TreeLean.C
