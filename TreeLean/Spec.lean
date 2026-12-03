import Mathlib.Order.Lattice.Nat
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Trusted Specification Base (`TreeLean/Spec.lean`)

This single file contains **all** definitions that appear in the public theorem statements of
`TreeHardy.lean` (importing only Mathlib, with zero `TreeLean.*` proof imports):

1. **Finite labelled trees, embeddings, and `TREE`** (`T`, `T.size`, `T.Emb`, `T.InfEmb`, `Bad`,
   `IsTREE`, `TREEge`, `BadW`, `BadWL`, `maxLength`);
2. **Base-`Ω` digits, the collapsing function `ϑ`, `Λ`, and Hardy / FGH recursion**
   (`dig`, `omegaOne`, `big`, `weight`, `endpoint`, `affordable`, `candidates`, `collapse`,
   `limitOrdinal`, `LimitSteps`, `hardy`, `fgh`);
3. **Intrinsic ordinal norm `norm` and defining clauses (H1)–(H4)**
   (`norm`, `Multiple`, `Fixed`, `Multiple.step`, `principalStep`, `CollapseOn`, `BracketsOn`,
   `HardyOn`, `diagonal`, `BracketsAway`).
-/

namespace TreeLean

/-! ## 1. Finite labelled trees, embeddings, and `TREE` -/

/-- Finite rooted trees with vertex labels in `L` (Definition 2.1). -/
inductive T (L : Type) : Type where
  | node : L → List (T L) → T L

namespace T
variable {L : Type}

/-- A single vertex. -/
abbrev leaf (a : L) : T L := node a []

mutual
  /-- Number of vertices. -/
  def size : T L → Nat
    | node _ ts => 1 + sizeL ts
  /-- Total number of vertices of a forest. -/
  def sizeL : List (T L) → Nat
    | [] => 0
    | t :: ts => size t + sizeL ts
end

/-- Label- and inf-preserving embedding (Definition 2.2), in recursive form. -/
inductive Emb : T L → T L → Prop where
  | sub {s : T L} {b : L} {ts : List (T L)} {t : T L} :
      t ∈ ts → Emb s t → Emb s (node b ts)
  | root (a : L) (ss ts : List (T L)) (f : Fin ss.length → Fin ts.length) :
      Function.Injective f → (∀ i, Emb (ss.get i) (ts.get (f i))) →
      Emb (node a ss) (node a ts)

/-- Root label. -/
def label : T L → L
  | node a _ => a

/-- Subtree at a path, if the path addresses a vertex of the tree. -/
def at? : T L → List Nat → Option (T L)
  | t, [] => some t
  | node _ ts, i :: p => (ts[i]?).bind (fun t' => at? t' p)

/-- Longest common prefix: the infimum of two vertices. -/
def lcp : List Nat → List Nat → List Nat
  | a :: x, b :: y => if a = b then a :: lcp x y else []
  | _, _ => []

/-- `h` is an injective, label-preserving, inf-preserving map on tree vertices. -/
structure IsInfEmb (s t : T L) (h : List Nat → List Nat) : Prop where
  map : ∀ p u, s.at? p = some u → ∃ v, t.at? (h p) = some v ∧ v.label = u.label
  inj : ∀ p q u v, s.at? p = some u → s.at? q = some v → h p = h q → p = q
  inf : ∀ p q u v, s.at? p = some u → s.at? q = some v → h (lcp p q) = lcp (h p) (h q)

/-- Friedman's inf-preserving embeddability. -/
def InfEmb (s t : T L) : Prop := ∃ h, IsInfEmb s t h

end T

/-- A *bad sequence* for `TREE` (Definition 2.3): the `i`-th tree (1-indexed) has at most `i`
vertices and no tree embeds into a later one. -/
structure Bad {L : Type} (seq : List (T L)) : Prop where
  size_le : ∀ (i : Nat) (h : i < seq.length), (seq[i]).size ≤ i + 1
  no_emb : ∀ (i j : Nat) (hj : j < seq.length) (hij : i < j),
      ¬ T.Emb (seq[i]'(Nat.lt_trans hij hj)) seq[j]

/-- `IsTREE n m`: the longest bad sequence over `n` labels has length `m`, i.e. `TREE(n) = m`. -/
def IsTREE (n m : Nat) : Prop :=
  (∃ seq : List (T (Fin n)), Bad seq ∧ seq.length = m) ∧
  ∀ seq : List (T (Fin n)), Bad seq → seq.length ≤ m

/-- `TREE(n) ≥ m`. -/
def TREEge (n m : Nat) : Prop :=
  ∃ seq : List (T (Fin n)), Bad seq ∧ seq.length = m

/-- A bad sequence for the unlabelled weak tree function `tree(n)`. -/
structure BadW (n : Nat) (seq : List (T Unit)) : Prop where
  size_le : ∀ (i : Nat) (h : i < seq.length), (seq[i]).size ≤ i + 1 + n
  no_emb : ∀ (i j : Nat) (hj : j < seq.length) (hij : i < j),
      ¬ T.Emb (seq[i]'(Nat.lt_trans hij hj)) seq[j]

/-- A `w`-controlled bad sequence over `L`: the `i`-th tree (1-indexed) has at most `i + w`
vertices, none embedding into a later one. -/
structure BadWL {L : Type} (n : Nat) (seq : List (T L)) : Prop where
  size_le : ∀ (i : Nat) (h : i < seq.length), (seq[i]).size ≤ i + 1 + n
  no_emb : ∀ (i j : Nat) (hj : j < seq.length) (hij : i < j),
      ¬ T.Emb (seq[i]'(Nat.lt_trans hij hj)) seq[j]

end TreeLean

/-! ## 2. Base-`Ω` digits, the collapsing function `ϑ`, and Hardy recursion -/

namespace TreeLean.Theta
open Ordinal

/-- The base-`Ω` digit at position `m`. -/
noncomputable def dig (Ω : Ordinal.{0}) (m : ℕ) (x : Ordinal.{0}) : Ordinal.{0} :=
  x % Ω ^ (m + 1) / Ω ^ m

/-- The first uncountable ordinal `Ω = ω₁`. -/
noncomputable abbrev omegaOne : Ordinal.{0} := (Cardinal.aleph 1).ord

end TreeLean.Theta

namespace TreeLean.FDW
open Ordinal Order TreeLean.Theta

noncomputable abbrev big : Ordinal.{0} := omegaOne
noncomputable abbrev weight : Ordinal.{0} := big ^ ω
noncomputable abbrev endpoint : Ordinal.{0} := weight * ω

/-- Affordability `mc(a) < b` on `[0, Ω^ω · ω]`, in base-`Ω` positional notation (Definition 2.4). -/
def affordable (a b : Ordinal.{0}) : Prop :=
  0 < b ∧ a / weight < b ∧ (a / weight ≠ 0 → ω < b) ∧
    ∀ j : ℕ, dig big j a < b ∧ (dig big j a ≠ 0 → (j : Ordinal.{0}) < b)

def candidates (f : Ordinal.{0} → Ordinal.{0}) (a : Ordinal.{0}) : Set Ordinal.{0} :=
  {b | b < big ∧ (∃ e : Ordinal.{0}, b = ω ^ e) ∧ affordable a b ∧
    ∀ z < a, affordable z b → f z < b}

/-- The collapsing function `ϑ` on `[0, Ω^ω · ω]` (Definition 2.4). -/
noncomputable def collapse (a : Ordinal.{0}) : Ordinal.{0} :=
  sInf (candidates (fun z => if _h : z < a then collapse z else 0) a)
termination_by a

/-- The endpoint ordinal `Λ = ϑ(Ω^ω · ω)`. -/
noncomputable abbrev limitOrdinal : Ordinal.{0} := collapse endpoint

/-- Fundamental-sequence assignment `α{n} < α` at limit ordinals. -/
structure LimitSteps where
  bracket : Ordinal.{0} → ℕ → Ordinal.{0}
  lt : ∀ a, IsSuccLimit a → ∀ n, bracket a n < a

/-- The Hardy hierarchy `H_α(n)` with stationary clock at limits, equation (2.1). -/
noncomputable def hardy (s : LimitSteps) (a : Ordinal.{0}) : ℕ → ℕ :=
  a.limitRecOn (motive := fun _ => ℕ → ℕ) id (fun _ f n => f (n + 1))
    (fun a ha ih n => ih _ (s.lt a ha n) n)

/-- Finite fast-growing hierarchy `fgh k = H_{ω^k}`. -/
def fgh : ℕ → ℕ → ℕ
  | 0, n => n + 1
  | k + 1, n => (fgh k)^[n] n

end TreeLean.FDW

/-! ## 3. Intrinsic ordinal norm and defining clauses (H1)–(H4) -/

namespace TreeLean.Semantic
open Ordinal Order Classical TreeLean.Theta TreeLean.FDW

noncomputable section

/-- Maximum bad length as a function of the label count `k` and vertex offset `N`. -/
def maxLength (k N : ℕ) : ℕ :=
  sSup {n | ∃ xs : List (T (Fin k)), BadWL N xs ∧ xs.length = n}

/-- Intrinsic syntax-free ordinal norm `N(a)` (Definition 5.2):
additive over Cantor normal form summands, taking `1 + max_{j ∈ S} max(j, N_dig(q, c_j))`
on additively principal `a = ϑ(Ω^ω · q + ∑ Ω^j · c_j) < Λ` (with unit digits at `q ≥ 1`
contributing `0`), and `1` on additively principal `a ≥ Λ`. -/
def norm (a : Ordinal.{0}) : ℕ :=
  if ha : a = 0 then 1
  else
    let head := ω ^ Ordinal.log ω a
    let tail := a - head
    if htail : tail ≠ 0 then norm head + norm tail
    else if hξ : a < limitOrdinal ∧ ∃ (ξ : Ordinal.{0}) (m : ℕ),
        ξ < endpoint ∧ ξ % weight < big ^ m ∧ collapse ξ = a ∧ affordable ξ a then
      let ξ := Classical.choose hξ.2
      let m := Classical.choose (Classical.choose_spec hξ.2)
      1 + (((Finset.range m).sup fun j =>
        let c := dig big j ξ
        if c = 0 then 0
        else max j (if 1 ≤ ξ / weight ∧ c = 1 then 0 else norm c)) ⊔ 1)
    else 1
termination_by a
decreasing_by
  · have hle := Ordinal.opow_log_le_self ω ha
    calc head < head + tail := lt_add_of_pos_right head (pos_iff_ne_zero.2 htail)
      _ = a := Ordinal.add_sub_cancel_of_le hle
  · exact Ordinal.sub_omega0_opow_log_lt ha
  · exact ((Classical.choose_spec (Classical.choose_spec hξ.2)).2.2.2.2.2.2 j).1

/-- Decomposition of a multiple of `Ω` below `Ω^ω · ω` into `Ω^ω · q` or `V + Ω^{d+1} · c`. -/
inductive Multiple where
  | level (q : ℕ)
  | digit (higher : Ordinal.{0}) (d : ℕ) (c : Ordinal.{0})

def Multiple.value : Multiple → Ordinal.{0}
  | .level q => weight * q
  | .digit V d c => V + big ^ (d + 1) * c

def Multiple.valid : Multiple → Prop
  | .level _ => True
  | .digit V d c => big ^ (d + 2) ∣ V ∧ 0 < c ∧ c < big

/-- Fixed-point condition of Section 2.3: `τ` is a limit ordinal with `mc(prefixVal) < τ`
and `τ = f(γ)` for some `γ ∈ D` strictly above `ξ`. -/
def Fixed (D : Set Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0})
    (ξ prefixVal τ : Ordinal.{0}) : Prop :=
  IsSuccLimit τ ∧ affordable prefixVal τ ∧ ∃ γ ∈ D, ξ < γ ∧ f γ = τ

/-- Subclauses (H4b)–(H4e) given the seed `z`. -/
def Multiple.step (s : LimitSteps) (D : Set Ordinal.{0}) (f eval : Ordinal.{0} → Ordinal.{0})
    (g z : Ordinal.{0}) (n : ℕ) : Multiple → Ordinal.{0}
  | .level 0 => z * n
  | .level (q + 1) => eval (weight * q + big ^ n + z)
  | .digit V d c =>
    if h : ∃ v, c = v + 1 then
      (fun u => eval (V + big ^ (d + 1) * h.choose + big ^ d * u))^[n] z
    else
      let z' := if g = 0 ∧ Fixed D f (V + big ^ (d + 1) * c) V c then c else z
      eval (V + big ^ (d + 1) * s.bracket c n + z')

/-- Clause (H4) for an additively principal limit `f(U + g)`. -/
def principalStep (s : LimitSteps) (D : Set Ordinal.{0}) (f eval : Ordinal.{0} → Ordinal.{0})
    (U : Multiple) (g : Ordinal.{0}) (n : ℕ) : Ordinal.{0} :=
  if h : ∃ v, g = v + 1 then U.step s D f eval g (eval (U.value + h.choose)) n
  else if g = 0 then U.step s D f eval g 0 n
  else if Fixed D f (U.value + g) U.value g then U.step s D f eval g g n
  else eval (U.value + s.bracket g n)

/-- Collapsing function extending Definition 2.4 to a domain `D ⊇ [0, Ω^ω · ω]`. -/
structure CollapseOn (D : Set Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) : Prop where
  domain : Set.Iic endpoint ⊆ D
  least : ∀ a ≤ endpoint, IsLeast (candidates f a) (f a)
  inj : Set.InjOn f D
  principal : ∀ a ∈ D, ∃ e : Ordinal.{0}, f a = ω ^ e

/-- Defining clauses (H1)–(H4) of Definition 2.6 on `[0, f(Ω^ω · ω)]`. -/
structure BracketsOn (s : LimitSteps) (D : Set Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) : Prop where
  zero : ∀ n, s.bracket 0 n = 0
  succ : ∀ a, a + 1 < f endpoint → ∀ n, s.bracket (a + 1) n = a
  sum : ∀ e r : Ordinal.{0}, IsSuccLimit r → ω ^ e + r < ω ^ e * ω → ω ^ e + r < f endpoint →
    ∀ n, s.bracket (ω ^ e + r) n = ω ^ e + s.bracket r n
  top : ∀ n, s.bracket (f endpoint) n = f (weight * n)
  principal : ∀ U : Multiple, U.valid → ∀ g < big, U.value + g < endpoint →
    f (U.value + g) < f endpoint → IsSuccLimit (f (U.value + g)) → ∀ n,
    s.bracket (f (U.value + g)) n = principalStep s D f f U g n

/-- Defining recursion (2.1) of the Hardy functions on `[0, top]`. -/
structure HardyOn (H : Ordinal.{0} → ℕ → ℕ) (s : LimitSteps) (top : Ordinal.{0}) : Prop where
  zero : ∀ n, H 0 n = n
  succ : ∀ a, a + 1 ≤ top → ∀ n, H (a + 1) n = H a (n + 1)
  limit : ∀ a ≤ top, IsSuccLimit a → ∀ n, H a n = H (s.bracket a n) n

/-- The diagonal ordinals `α_{q+1} = ϑ(Ω^ω · q + Ω^{q+1})` of Remark 2.13. -/
def diagonal (q : ℕ) : Ordinal.{0} := collapse (weight * q + big ^ (q + 1))

/-- Every clause of Definition 2.6 except (H4e) at the diagonal ordinals `diagonal q`. -/
structure BracketsAway (s : LimitSteps) : Prop where
  zero : ∀ n, s.bracket 0 n = 0
  succ : ∀ a, a + 1 < limitOrdinal → ∀ n, s.bracket (a + 1) n = a
  top : ∀ n, s.bracket limitOrdinal n = collapse (weight * n)
  sum : ∀ e r : Ordinal.{0}, IsSuccLimit r → ω ^ e + r < ω ^ e * ω → ω ^ e + r < limitOrdinal →
    ∀ n, s.bracket (ω ^ e + r) n = ω ^ e + s.bracket r n
  principal : ∀ U : Multiple, U.valid → ∀ g < big, U.value + g < endpoint →
    collapse (U.value + g) < limitOrdinal → IsSuccLimit (collapse (U.value + g)) →
    (∀ q : ℕ, collapse (U.value + g) ≠ diagonal q) →
    ∀ n, s.bracket (collapse (U.value + g)) n =
      principalStep s (Set.Iic endpoint) collapse collapse U g n

/-- Linear norm control (G2) at limit ordinals strictly below the endpoint. -/
abbrev NormStep (s : LimitSteps) : Prop :=
  ∀ {α : Ordinal.{0}}, α < limitOrdinal → IsSuccLimit α → ∀ n,
    norm (s.bracket α n) ≤ (n + 2) * norm α + n + 4

/-- Hardy-hit regularity (G3) below the endpoint. -/
abbrev HitNorm (s : LimitSteps) : Prop :=
  ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
    ∃ w > x, hardy s α x = hardy s β w

/-- Additive padding by a finite power of omega (G4). -/
abbrev AddBlock (s : LimitSteps) : Prop :=
  ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
    hardy s (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
      hardy s (ω ^ (d : Ordinal.{0}) * α) (fgh d x)

/-- Five axioms (Definition 5.4) on a fundamental-sequence system `s` below
`Λ = ϑ(Ω^ω · ω)` sufficient for the two-sided Hardy sandwich (`n ≥ 4`), level upper bounds
(`n ≥ 2, y ≥ 2`), uniform ordinal minimality below `Λ`, and the `ϑ`-free regular
descent-to-Hardy theorem:
1. `top`: top-level diagonal `Λ{n} = Θ_n`.
2. `norm_step`: linear norm control `N(α{n}) ≤ (n + 2) · N(α) + n + 4` on limits `α < Λ`.
3. `hit_norm`: global strict regularity in Hardy-hit form (`β < α < Λ`, `N(β) ≤ x` implies
   `H_α(x) = H_β(w)` for some `w > x`).
4. `add_block`: additive `ω^d`-padding law `H_{ω^d · α + ω^d}(x) = H_{ω^d · α}(f_d(x))`.
5. `eps_mul_omega`: epsilon-number iteration law `H_{e · ω}(n) = (H_e)^[n](n)`. -/
structure GoodFS (s : LimitSteps) : Prop where
  top : ∀ n, s.bracket limitOrdinal n = collapse (weight * n)
  norm_step : NormStep s
  hit_norm : HitNorm s
  add_block : AddBlock s
  eps_mul_omega : ∀ {e : Ordinal.{0}}, ω ^ e = e → e < limitOrdinal → ∀ n,
    hardy s (e * ω) n = (hardy s e)^[n] n

end
end TreeLean.Semantic
