import TreeLean.Semantic.Norm
import TreeLean.Ordinal.NatSum
import TreeLean.Proof.Invariants
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weight-Nonincreasing Normed Quasi-Orders (`NQO`)

This module replaces the 8-file quasi-order name calculus (`TreeLean/C/{Names,Ord,Bound,
BoundTree,BoundVar,Higman,ResidualImage,QuantitativeStep}.lean`, 2,397 lines) with a single
self-contained weight-nonincreasing construction:

1. **Uniform values with exact intrinsic weight** (`Val`, `Val.wt`): every element carries a
   structure-independent positive weight `wt u ≥ 1`.
2. **Exact weight conservation**: every residual map `e : Val → Val` is strictly
   weight-nonincreasing (`(e u).wt ≤ u.wt`, factor `1`, zero exponential blowup).
3. **Direct `ϑ`-ordinal and intrinsic norm control**: every well-formed `Q : QO` receives
   `ord Q < Λ`, with every sub-QO's intrinsic `norm` strictly below `norm (ord Q)`.
   A single-variable recurrence `resBound (u.wt + norm (ord Q)) ≤ (s + 6)^(2 * s)` bounds
   `norm (ord Q')` with no auxiliary `nameSize` and no dependence on the variadic label count `v`.
4. **$\vartheta$-free fuel pad and transfinite induction** (`norm_omega_pow_mul_add`,
   `nqo_bad_length_le`): bounds the length of any controlled bad sequence in `Q` directly by
   `H_{ω^3 · ord Q + ω^3}(w)`.
-/

namespace TreeLean.Semantic.NQO

open Ordinal Order TreeLean TreeLean.Theta TreeLean.FDW TreeLean.Semantic
open Classical

/-! ## 1. Higman embedding, uniform values `Val`, exact weight `Val.wt`, and tree order `TLe` -/

/-- Higman's subsequence embedding on lists. -/
inductive Hig {α : Type} (r : α → α → Prop) : List α → List α → Prop
  | nil : Hig r [] []
  | skip {x y : List α} (b : α) : Hig r x y → Hig r x (b :: y)
  | cons {a b : α} {x y : List α} : r a b → Hig r x y → Hig r (a :: x) (b :: y)

theorem Hig.nil_left {α : Type} {r : α → α → Prop} : ∀ y : List α, Hig r [] y
  | [] => .nil
  | b :: y => .skip b (Hig.nil_left y)

theorem Hig.append {α : Type} {r : α → α → Prop} {x₁ y₁ x₂ y₂ : List α}
    (h₁ : Hig r x₁ y₁) (h₂ : Hig r x₂ y₂) : Hig r (x₁ ++ x₂) (y₁ ++ y₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | skip b _ ih => exact .skip b ih
  | cons hab _ ih => exact .cons hab ih

theorem Hig.append_left {α : Type} {r : α → α → Prop} (u : List α) {x y : List α}
    (h : Hig r x y) : Hig r x (u ++ y) := by
  simpa using (Hig.nil_left (r := r) u).append h

theorem Hig.cons_left_iff {α : Type} {r : α → α → Prop} {a : α} {xs y : List α} :
    Hig r (a :: xs) y ↔ ∃ u b v, y = u ++ b :: v ∧ r a b ∧ Hig r xs v := by
  constructor
  · intro h
    induction y with
    | nil => cases h
    | cons c y ih =>
      cases h with
      | skip _ h' =>
        obtain ⟨u, b, v, rfl, hab, hv⟩ := ih h'
        exact ⟨c :: u, b, v, rfl, hab, hv⟩
      | cons hab h' => exact ⟨[], c, y, rfl, hab, h'⟩
  · rintro ⟨u, b, v, rfl, hab, hv⟩
    exact Hig.append_left u (.cons hab hv)

theorem Hig.map_reflect {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {P₁ P₂ : α → Prop} (f : α → β)
    (hmap : ∀ x y, P₁ x → P₂ y → s (f x) (f y) → r x y) :
    ∀ {xs ys : List α}, (∀ x ∈ xs, P₁ x) → (∀ y ∈ ys, P₂ y) →
      Hig s (xs.map f) (ys.map f) → Hig r xs ys
  | [], ys, _, _, _ => Hig.nil_left ys
  | _ :: _, [], _, _, h => by cases h
  | x :: xs, y :: ys, hxs, hys, h => by
    simp only [List.map_cons] at h
    cases h with
    | skip _ h' =>
      exact .skip y (Hig.map_reflect f hmap hxs
        (fun z hz => hys z (List.mem_cons_of_mem _ hz)) h')
    | cons hxy h' =>
      exact .cons
        (hmap x y (hxs x (by simp)) (hys y (by simp)) hxy)
        (Hig.map_reflect f hmap
          (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
          (fun z hz => hys z (List.mem_cons_of_mem _ hz)) h')

/-- Classical first-match decomposition of a list against a predicate `P`. -/
noncomputable def splitFirst {α : Type} (P : α → Prop) :
    (w : List α) → PSum (∀ x ∈ w, ¬ P x) {p : List α × α × List α //
      w = p.1 ++ p.2.1 :: p.2.2 ∧ (∀ x ∈ p.1, ¬ P x) ∧ P p.2.1}
  | [] => .inl (fun _ h => by simp at h)
  | x :: xs =>
    if hx : P x then
      .inr ⟨([], x, xs), rfl, fun _ h => by simp at h, hx⟩
    else
      match splitFirst P xs with
      | .inl hxs => .inl fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hx
          · exact hxs y hy
      | .inr ⟨⟨u, b, v⟩, heq, hu, hb⟩ =>
          .inr ⟨(x :: u, b, v), by simp [heq], fun y hy => by
            rcases List.mem_cons.1 hy with rfl | hy
            · exact hx
            · exact hu y hy, hb⟩

/-- Uniform value universe for all quasi-orders. -/
inductive Val : Type
  | inl : Val → Val
  | inr : Val → Val
  | pair : Val → Val → Val
  | word : List Val → Val
  | var : ℕ → List Val → Val
  | fix : ℕ → Val → List Val → Val

mutual
  /-- Exact intrinsic weight of a value (`≥ 1`). -/
  def Val.wt : Val → ℕ
    | .inl x => Val.wt x
    | .inr x => Val.wt x
    | .pair x y => Val.wt x + Val.wt y
    | .word xs => 1 + Val.wtL xs
    | .var _ cs => 2 + Val.wtL cs
    | .fix _ ℓ cs => 1 + Val.wt ℓ + Val.wtS cs

  /-- Higman-list weight `∑ (wt c + 1)`. -/
  def Val.wtL : List Val → ℕ
    | [] => 0
    | c :: cs => (Val.wt c + 1) + Val.wtL cs

  /-- Fixed-arity child-list weight `∑ wt c`. -/
  def Val.wtS : List Val → ℕ
    | [] => 0
    | c :: cs => Val.wt c + Val.wtS cs
end

theorem Val.wt_pos : ∀ u : Val, 1 ≤ u.wt
  | .inl x => x.wt_pos
  | .inr x => x.wt_pos
  | .pair x y => by have := x.wt_pos; have := y.wt_pos; simp only [Val.wt]; omega
  | .word _ => by simp only [Val.wt]; omega
  | .var _ _ => by simp only [Val.wt]; omega
  | .fix _ _ _ => by simp only [Val.wt]; omega

theorem Val.wtL_append : ∀ u v : List Val, Val.wtL (u ++ v) = Val.wtL u + Val.wtL v
  | [], _ => by simp [Val.wtL]
  | x :: u, v => by simp [Val.wtL, Val.wtL_append u v, Nat.add_assoc]

theorem Val.wt_lt_wtL : ∀ {cs : List Val} {c : Val}, c ∈ cs → c.wt < Val.wtL cs
  | [], _, h => by simp at h
  | d :: ds, c, h => by
    simp only [Val.wtL]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := Val.wt_lt_wtL h; omega

theorem Val.wt_le_wtS : ∀ {cs : List Val} {c : Val}, c ∈ cs → c.wt ≤ Val.wtS cs
  | [], _, h => by simp at h
  | d :: ds, c, h => by
    simp only [Val.wtS]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := Val.wt_le_wtS h; omega

theorem Val.wt_lt_var {a : ℕ} {cs : List Val} {c : Val} (hc : c ∈ cs) :
    c.wt < (Val.var a cs).wt := by
  simp only [Val.wt]; have := Val.wt_lt_wtL hc; omega

theorem Val.wt_lt_fix {j : ℕ} {ℓ : Val} {cs : List Val} {c : Val} (hc : c ∈ cs) :
    c.wt < (Val.fix j ℓ cs).wt := by
  simp only [Val.wt]; have := Val.wt_le_wtS hc; omega

theorem Val.length_le_wtL : ∀ cs : List Val, cs.length ≤ Val.wtL cs
  | [] => by simp [Val.wtL]
  | c :: cs => by have := Val.length_le_wtL cs; simp only [List.length_cons, Val.wtL]; omega

theorem Val.length_le_wtS : ∀ cs : List Val, cs.length ≤ Val.wtS cs
  | [] => by simp [Val.wtS]
  | c :: cs => by
    have h1 := c.wt_pos; have h2 := Val.length_le_wtS cs
    simp only [List.length_cons, Val.wtS]; omega

theorem Val.wtL_map_le (f : Val → Val) :
    ∀ {cs : List Val}, (∀ c ∈ cs, (f c).wt ≤ c.wt) → Val.wtL (cs.map f) ≤ Val.wtL cs
  | [], _ => le_rfl
  | c :: cs, h => by
    simp only [List.map_cons, Val.wtL]
    have h1 := h c (by simp)
    have h2 := Val.wtL_map_le f (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem Val.wtS_map_le (f : Val → Val) :
    ∀ {cs : List Val}, (∀ c ∈ cs, (f c).wt ≤ c.wt) → Val.wtS (cs.map f) ≤ Val.wtS cs
  | [], _ => le_rfl
  | c :: cs, h => by
    simp only [List.map_cons, Val.wtS]
    have h1 := h c (by simp)
    have h2 := Val.wtS_map_le f (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem Val.wtS_eraseIdx : ∀ {cs : List Val} {i : ℕ} (hi : i < cs.length),
    cs[i].wt + Val.wtS (cs.eraseIdx i) = Val.wtS cs
  | [], _, hi => by simp at hi
  | c :: cs, 0, _ => by simp [Val.wtS]
  | c :: cs, i + 1, hi => by
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, Val.wtS]
    have ih := Val.wtS_eraseIdx (cs := cs) (i := i) (by simpa using hi)
    omega

theorem forall₂_of_getElem {α : Type} {r : α → α → Prop} :
    ∀ {xs ys : List α}, xs.length = ys.length →
      (∀ i (h1 : i < xs.length) (h2 : i < ys.length), r xs[i] ys[i]) → List.Forall₂ r xs ys
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, hlen, h =>
    .cons (h 0 (Nat.succ_pos _) (Nat.succ_pos _))
      (forall₂_of_getElem (by simpa using hlen) fun i h1 h2 =>
        h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))

theorem forall₂_of_eraseIdx {α : Type} {r : α → α → Prop} :
    ∀ {cs ds : List α} {i : ℕ} (hi : i < cs.length) (hd : i < ds.length),
      r cs[i] ds[i] → List.Forall₂ r (cs.eraseIdx i) (ds.eraseIdx i) → List.Forall₂ r cs ds
  | [], _, _, hi, _, _, _ => by simp at hi
  | _, [], _, _, hd, _, _ => by simp at hd
  | c :: cs, d :: ds, 0, _, _, hcd, her => .cons hcd her
  | c :: cs, d :: ds, i + 1, hi, hd, hcd, her => by
    cases her with
    | cons h0 hrest =>
      exact .cons h0 (forall₂_of_eraseIdx (by simpa using hi) (by simpa using hd) hcd hrest)

theorem forall₂_map_reflect {α : Type} {r s : α → α → Prop} {P₁ P₂ : α → Prop} (f : α → α)
    (hmap : ∀ x y, P₁ x → P₂ y → s (f x) (f y) → r x y) :
    ∀ {cs ds : List α}, (∀ x ∈ cs, P₁ x) → (∀ y ∈ ds, P₂ y) →
      List.Forall₂ s (cs.map f) (ds.map f) → List.Forall₂ r cs ds
  | [], [], _, _, _ => .nil
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | c :: cs, d :: ds, hc, hd, h => by
    cases h with
    | cons hcd hrest =>
      exact .cons (hmap c d (hc c (by simp)) (hd d (by simp)) hcd)
        (forall₂_map_reflect f hmap
          (fun x hx => hc x (List.mem_cons_of_mem _ hx))
          (fun y hy => hd y (List.mem_cons_of_mem _ hy)) hrest)

mutual
  /-- Homeomorphic embedding on mixed variadic / fixed-arity trees in `Val`. -/
  def TLe (r : ℕ → Val → Val → Prop) : Val → Val → Prop
    | u, .var b ds =>
        (∃ d, ∃ (_ : d ∈ ds), TLe r u d) ∨
        match u with
        | .var a cs => a = b ∧ TLeHig r cs ds
        | _ => False
    | u, .fix k g ds =>
        (∃ d, ∃ (_ : d ∈ ds), TLe r u d) ∨
        match u with
        | .fix j f cs => j = k ∧ r k f g ∧ TLeAll r cs ds
        | _ => False
    | _, _ => False
  termination_by _ t => sizeOf t
  decreasing_by
    all_goals (simp_wf; try omega)
    · have := List.sizeOf_lt_of_mem ‹_›; omega
    · have := List.sizeOf_lt_of_mem ‹_›; omega

  def TLeHig (r : ℕ → Val → Val → Prop) : List Val → List Val → Prop
    | [], _ => True
    | _ :: _, [] => False
    | c :: cs, d :: ds => TLeHig r (c :: cs) ds ∨ (TLe r c d ∧ TLeHig r cs ds)
  termination_by _ ds => sizeOf ds

  def TLeAll (r : ℕ → Val → Val → Prop) : List Val → List Val → Prop
    | [], [] => True
    | c :: cs, d :: ds => TLe r c d ∧ TLeAll r cs ds
    | _, _ => False
  termination_by _ ds => sizeOf ds
end

theorem TLeHig_iff_Hig {r : ℕ → Val → Val → Prop} :
    ∀ {cs ds : List Val}, TLeHig r cs ds ↔ Hig (TLe r) cs ds
  | [], ds => ⟨fun _ => Hig.nil_left ds, fun _ => by simp [TLeHig]⟩
  | _ :: _, [] => ⟨fun h => by simp [TLeHig] at h, fun h => by cases h⟩
  | c :: cs, d :: ds => by
    rw [TLeHig]
    constructor
    · rintro (h | ⟨hcd, hrest⟩)
      · exact .skip d (TLeHig_iff_Hig.1 h)
      · exact .cons hcd (TLeHig_iff_Hig.1 hrest)
    · intro h
      cases h with
      | skip _ h' => exact Or.inl (TLeHig_iff_Hig.2 h')
      | cons hcd h' => exact Or.inr ⟨hcd, TLeHig_iff_Hig.2 h'⟩

theorem TLeAll_iff_Forall₂ {r : ℕ → Val → Val → Prop} :
    ∀ {cs ds : List Val}, TLeAll r cs ds ↔ List.Forall₂ (TLe r) cs ds
  | [], [] => ⟨fun _ => .nil, fun _ => by simp [TLeAll]⟩
  | [], _ :: _ => ⟨fun h => by simp [TLeAll] at h, fun h => by cases h⟩
  | _ :: _, [] => ⟨fun h => by simp [TLeAll] at h, fun h => by cases h⟩
  | c :: cs, d :: ds => by
    rw [TLeAll, List.forall₂_cons, TLeAll_iff_Forall₂]

theorem TLe_var_iff {r : ℕ → Val → Val → Prop} {u : Val} {b : ℕ} {ds : List Val} :
    TLe r u (.var b ds) ↔
      (∃ d ∈ ds, TLe r u d) ∨ ∃ cs, u = .var b cs ∧ Hig (TLe r) cs ds := by
  cases u <;> simp [TLe, TLeHig_iff_Hig, eq_comm]

theorem TLe_fix_iff {r : ℕ → Val → Val → Prop} {u : Val} {k : ℕ} {g : Val} {ds : List Val} :
    TLe r u (.fix k g ds) ↔
      (∃ d ∈ ds, TLe r u d) ∨ ∃ f cs, u = .fix k f cs ∧ r k f g ∧ List.Forall₂ (TLe r) cs ds := by
  cases u <;> simp [TLe, TLeAll_iff_Forall₂, eq_comm]

theorem TLe_congr {r₁ r₂ : ℕ → Val → Val → Prop} (hr : ∀ j f g, r₁ j f g ↔ r₂ j f g) :
    ∀ (t u : Val), TLe r₁ u t ↔ TLe r₂ u t := by
  intro t
  induction hn : sizeOf t using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    intro u
    cases t with
    | var b ds =>
      rw [TLe_var_iff, TLe_var_iff]
      have hd : ∀ d ∈ ds, ∀ x, TLe r₁ x d ↔ TLe r₂ x d := fun d hd x =>
        ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.var.sizeOf_spec] at hn; omega) d rfl x
      have hH : ∀ cs (ds' : List Val), (∀ d ∈ ds', ∀ x, TLe r₁ x d ↔ TLe r₂ x d) →
          (Hig (TLe r₁) cs ds' ↔ Hig (TLe r₂) cs ds') := by
        intro cs ds' hd'
        induction cs generalizing ds' with
        | nil => exact ⟨fun _ => Hig.nil_left _, fun _ => Hig.nil_left _⟩
        | cons c cs ihc =>
          induction ds' with
          | nil => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
          | cons d ds' ihd =>
            have htail : ∀ y ∈ ds', ∀ x, TLe r₁ x y ↔ TLe r₂ x y :=
              fun y hy => hd' y (List.mem_cons_of_mem _ hy)
            constructor
            · intro h; cases h with
              | skip _ h' => exact .skip d ((ihd htail).1 h')
              | cons hcd h' => exact .cons ((hd' d (by simp) c).1 hcd) ((ihc ds' htail).1 h')
            · intro h; cases h with
              | skip _ h' => exact .skip d ((ihd htail).2 h')
              | cons hcd h' => exact .cons ((hd' d (by simp) c).2 hcd) ((ihc ds' htail).2 h')
      constructor
      · rintro (⟨d, hdm, h⟩ | ⟨cs, rfl, h⟩)
        · exact Or.inl ⟨d, hdm, (hd d hdm u).1 h⟩
        · exact Or.inr ⟨cs, rfl, (hH cs ds hd).1 h⟩
      · rintro (⟨d, hdm, h⟩ | ⟨cs, rfl, h⟩)
        · exact Or.inl ⟨d, hdm, (hd d hdm u).2 h⟩
        · exact Or.inr ⟨cs, rfl, (hH cs ds hd).2 h⟩
    | fix k g ds =>
      rw [TLe_fix_iff, TLe_fix_iff]
      have hd : ∀ d ∈ ds, ∀ x, TLe r₁ x d ↔ TLe r₂ x d := fun d hd x =>
        ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.fix.sizeOf_spec] at hn; omega) d rfl x
      have hA : ∀ cs (ds' : List Val), (∀ d ∈ ds', ∀ x, TLe r₁ x d ↔ TLe r₂ x d) →
          (List.Forall₂ (TLe r₁) cs ds' ↔ List.Forall₂ (TLe r₂) cs ds') := by
        intro cs ds' hd'
        induction cs generalizing ds' with
        | nil => cases ds' <;> simp
        | cons c cs ihc =>
          cases ds' with
          | nil => simp
          | cons d ds' =>
            simp only [List.forall₂_cons, hd' d (by simp) c,
              ihc ds' (fun y hy => hd' y (List.mem_cons_of_mem _ hy))]
      constructor
      · rintro (⟨d, hdm, h⟩ | ⟨f, cs, rfl, hfg, h⟩)
        · exact Or.inl ⟨d, hdm, (hd d hdm u).1 h⟩
        · exact Or.inr ⟨f, cs, rfl, (hr k f g).1 hfg, (hA cs ds hd).1 h⟩
      · rintro (⟨d, hdm, h⟩ | ⟨f, cs, rfl, hfg, h⟩)
        · exact Or.inl ⟨d, hdm, (hd d hdm u).2 h⟩
        · exact Or.inr ⟨f, cs, rfl, (hr k f g).2 hfg, (hA cs ds hd).2 h⟩
    | _ => simp [TLe]

/-! ## 2. Quasi-order grammar `QO`, membership `Mem`, order `le`, `WF`, `smartSum`, `trimEmpty` -/

/-- Grammar of quasi-orders closed under residuals. -/
inductive QO : Type
  | empty : QO
  | sum : QO → QO → QO
  | prod : QO → QO → QO
  | word : QO → QO
  | tree : ℕ → List QO → QO

def QO.isEmpty : QO → Bool
  | .empty => true
  | _ => false

@[simp] theorem QO.isEmpty_eq_true {Q : QO} : Q.isEmpty = true ↔ Q = .empty := by
  cases Q <;> simp [QO.isEmpty]

@[simp] theorem QO.isEmpty_eq_false {Q : QO} : Q.isEmpty = false ↔ Q ≠ .empty := by
  cases Q <;> simp [QO.isEmpty]

/-- Membership predicate `Mem Q u`. -/
def Mem : QO → Val → Prop
  | .empty, _ => False
  | .sum A _, .inl x => Mem A x
  | .sum _ B, .inr y => Mem B y
  | .sum _ _, _ => False
  | .prod A B, .pair x y => Mem A x ∧ Mem B y
  | .prod _ _, _ => False
  | .word A, .word xs => ∀ x ∈ xs, Mem A x
  | .word _, _ => False
  | .tree v Ys, .var a cs => a < v ∧ ∀ c ∈ cs, Mem (.tree v Ys) c
  | .tree v Ys, .fix j ℓ cs =>
      j < Ys.length ∧ Mem (Ys.getD j .empty) ℓ ∧ cs.length = j ∧ ∀ c ∈ cs, Mem (.tree v Ys) c
  | .tree _ _, _ => False
termination_by Q u => (sizeOf Q, sizeOf u)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega))
  · exact Prod.Lex.left _ _ (by
      by_cases hj : j < Ys.length
      · rw [List.getElem?_eq_getElem hj, Option.getD_some]
        have := List.sizeOf_lt_of_mem (List.getElem_mem hj); omega
      · rw [List.getElem?_eq_none (not_lt.1 hj), Option.getD_none]
        have h1 : sizeOf QO.empty = 1 := rfl
        have h2 : 1 ≤ sizeOf Ys := by cases Ys with | nil => simp | cons _ _ => simp; omega
        omega)
  · exact Prod.Lex.right _ (Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega))

theorem ne_empty_of_mem {Q : QO} {u : Val} (h : Mem Q u) : Q ≠ .empty := by
  intro he; subst he; rw [Mem] at h; exact h

/-- Order relation `le Q u t`. -/
def le : QO → Val → Val → Prop
  | .empty, _, _ => False
  | .sum A _, .inl x, .inl y => le A x y
  | .sum _ B, .inr x, .inr y => le B x y
  | .sum _ _, _, _ => False
  | .prod A B, .pair x₁ y₁, .pair x₂ y₂ => le A x₁ x₂ ∧ le B y₁ y₂
  | .prod _ _, _, _ => False
  | .word A, .word xs, .word ys => Hig (le A) xs ys
  | .word _, _, _ => False
  | .tree _ Ys, u, t => TLe (fun j => le (Ys.getD j .empty)) u t
termination_by Q => sizeOf Q
decreasing_by
  all_goals (simp_wf; try omega)
  by_cases hj : j < Ys.length
  · rw [List.getElem?_eq_getElem hj, Option.getD_some]
    have := List.sizeOf_lt_of_mem (List.getElem_mem hj); omega
  · rw [List.getElem?_eq_none (not_lt.1 hj), Option.getD_none]
    have h1 : sizeOf QO.empty = 1 := rfl
    have h2 : 1 ≤ sizeOf Ys := by cases Ys with | nil => simp | cons _ _ => simp; omega
    omega

theorem le_tree_iff {v : ℕ} {Ys : List QO} {u t : Val} :
    le (.tree v Ys) u t ↔ TLe (fun j => le (Ys.getD j .empty)) u t := by
  rw [le]

theorem le_tree_eq_TLe {v : ℕ} {Ys : List QO} :
    le (.tree v Ys) = TLe (fun j => le (Ys.getD j .empty)) := by
  funext x y; exact propext le_tree_iff

/-- Well-formedness invariant: no `.empty` summands and no trailing `.empty` arities. -/
def WF : QO → Prop
  | .empty => True
  | .sum A B => WF A ∧ WF B ∧ A ≠ .empty ∧ B ≠ .empty
  | .prod A B => WF A ∧ WF B
  | .word A => WF A
  | .tree _ Ys => (∀ Y ∈ Ys, WF Y) ∧ ∀ h : Ys ≠ [], Ys.getLast h ≠ .empty

/-- Smart disjoint sum eliminating `.empty` summands. -/
def smartSum (A B : QO) : QO :=
  if A.isEmpty then B else if B.isEmpty then A else .sum A B

def sInl (B : QO) (x : Val) : Val := if B.isEmpty then x else .inl x
def sInr (A : QO) (y : Val) : Val := if A.isEmpty then y else .inr y

@[simp] theorem wt_sInl (B : QO) (x : Val) : (sInl B x).wt = x.wt := by
  unfold sInl; split_ifs <;> rfl

@[simp] theorem wt_sInr (A : QO) (y : Val) : (sInr A y).wt = y.wt := by
  unfold sInr; split_ifs <;> rfl

theorem WF_smartSum {A B : QO} (hA : WF A) (hB : WF B) : WF (smartSum A B) := by
  unfold smartSum
  split_ifs with h1 h2
  · exact hB
  · exact hA
  · rw [WF]; exact ⟨hA, hB, QO.isEmpty_eq_false.1 (by simpa using h1), QO.isEmpty_eq_false.1 (by simpa using h2)⟩

theorem Mem_sInl {A B : QO} {x : Val} (hx : Mem A x) : Mem (smartSum A B) (sInl B x) := by
  have hA : A.isEmpty = false := QO.isEmpty_eq_false.2 (ne_empty_of_mem hx)
  simp only [smartSum, sInl, hA, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hB
  · exact hx
  · rw [Mem]; exact hx

theorem Mem_sInr {A B : QO} {y : Val} (hy : Mem B y) : Mem (smartSum A B) (sInr A y) := by
  have hB : B.isEmpty = false := QO.isEmpty_eq_false.2 (ne_empty_of_mem hy)
  simp only [smartSum, sInr, hB, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hA
  · exact hy
  · rw [Mem]; exact hy

theorem le_sInl_iff {A B : QO} {x₁ x₂ : Val} (h₁ : Mem A x₁) :
    le (smartSum A B) (sInl B x₁) (sInl B x₂) ↔ le A x₁ x₂ := by
  have hA : A.isEmpty = false := QO.isEmpty_eq_false.2 (ne_empty_of_mem h₁)
  simp only [smartSum, sInl, hA, Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · exact Iff.rfl
  · rw [le]

theorem le_sInr_iff {A B : QO} {y₁ y₂ : Val} (h₁ : Mem B y₁) :
    le (smartSum A B) (sInr A y₁) (sInr A y₂) ↔ le B y₁ y₂ := by
  have hB : B.isEmpty = false := QO.isEmpty_eq_false.2 (ne_empty_of_mem h₁)
  simp only [smartSum, sInr, hB, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hA
  · exact Iff.rfl
  · rw [le]

theorem not_le_sInl_sInr {A B : QO} {x y : Val} (hx : Mem A x) (hy : Mem B y) :
    ¬ le (smartSum A B) (sInl B x) (sInr A y) := by
  have hA : A.isEmpty = false := QO.isEmpty_eq_false.2 (ne_empty_of_mem hx)
  have hB : B.isEmpty = false := QO.isEmpty_eq_false.2 (ne_empty_of_mem hy)
  simp only [smartSum, sInl, sInr, hA, hB, Bool.false_eq_true, ↓reduceIte]
  simp [le]

theorem not_le_sInr_sInl {A B : QO} {y x : Val} (hy : Mem B y) (hx : Mem A x) :
    ¬ le (smartSum A B) (sInr A y) (sInl B x) := by
  have hA : A.isEmpty = false := QO.isEmpty_eq_false.2 (ne_empty_of_mem hx)
  have hB : B.isEmpty = false := QO.isEmpty_eq_false.2 (ne_empty_of_mem hy)
  simp only [smartSum, sInl, sInr, hA, hB, Bool.false_eq_true, ↓reduceIte]
  simp [le]

/-- Strip trailing `.empty` entries from an arity list. -/
def trimEmpty : List QO → List QO
  | [] => []
  | Y :: Ys =>
    let r := trimEmpty Ys
    if Y.isEmpty && r.isEmpty then [] else Y :: r

theorem trimEmpty_getD : ∀ (Ys : List QO) (j : ℕ),
    (trimEmpty Ys).getD j .empty = Ys.getD j .empty
  | [], _ => rfl
  | Y :: Ys, j => by
    simp only [trimEmpty]
    split_ifs with h
    · simp only [Bool.and_eq_true, QO.isEmpty_eq_true, List.isEmpty_iff] at h
      rcases h with ⟨rfl, hr⟩
      cases j with
      | zero => rfl
      | succ j => have ih := trimEmpty_getD Ys j; rw [hr] at ih; simpa using ih
    · cases j with
      | zero => rfl
      | succ j => exact trimEmpty_getD Ys j

theorem trimEmpty_last_ne : ∀ (Ys : List QO) (h : trimEmpty Ys ≠ []),
    (trimEmpty Ys).getLast h ≠ .empty
  | [], h => absurd rfl h
  | Y :: Ys, h => by
    simp only [trimEmpty] at h ⊢
    split_ifs at h ⊢ with hc
    · exact absurd rfl h
    · by_cases hr : trimEmpty Ys = []
      · have hY : Y ≠ .empty := by
          intro he; apply hc
          simp [he, hr, QO.isEmpty]
        simp only [hr, List.getLast_singleton]; exact hY
      · rw [List.getLast_cons hr]; exact trimEmpty_last_ne Ys hr

theorem trimEmpty_mem : ∀ {Ys : List QO} {Y : QO}, Y ∈ trimEmpty Ys → Y ∈ Ys
  | [], _, h => by simp [trimEmpty] at h
  | Z :: Ys, Y, h => by
    simp only [trimEmpty] at h
    split_ifs at h
    · simp at h
    · rcases List.mem_cons.1 h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (trimEmpty_mem h')

def trimTree (v : ℕ) (Ys : List QO) : QO := .tree v (trimEmpty Ys)

theorem WF_trimTree {v : ℕ} {Ys : List QO} (h : ∀ Y ∈ Ys, WF Y) : WF (trimTree v Ys) := by
  rw [trimTree, WF]; exact ⟨fun Y hY => h Y (trimEmpty_mem hY), trimEmpty_last_ne Ys⟩

theorem Mem_trimTree_iff {v : ℕ} {Ys : List QO} :
    ∀ u : Val, Mem (trimTree v Ys) u ↔ Mem (.tree v Ys) u := by
  intro u
  induction hn : sizeOf u using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    cases u with
    | var a cs =>
      rw [trimTree, Mem, Mem]
      constructor <;> rintro ⟨ha, hcs⟩ <;> refine ⟨ha, fun c hc => ?_⟩
      · exact (ih (sizeOf c) (by have := List.sizeOf_lt_of_mem hc; simp only [Val.var.sizeOf_spec] at hn; omega) c rfl).1 (hcs c hc)
      · exact (ih (sizeOf c) (by have := List.sizeOf_lt_of_mem hc; simp only [Val.var.sizeOf_spec] at hn; omega) c rfl).2 (hcs c hc)
    | fix j ℓ cs =>
      rw [trimTree, Mem, Mem]
      have hget := trimEmpty_getD Ys j
      have hlen_iff : (j < (trimEmpty Ys).length ∧ Mem ((trimEmpty Ys).getD j .empty) ℓ) ↔
          (j < Ys.length ∧ Mem (Ys.getD j .empty) ℓ) := by
        rw [hget]
        constructor <;> rintro ⟨_, hm⟩
        · refine ⟨?_, hm⟩
          by_contra! hge
          rw [List.getD_eq_default _ _ hge] at hm
          exact ne_empty_of_mem hm rfl
        · refine ⟨?_, hm⟩
          by_contra! hge
          have h1 := List.getD_eq_default (trimEmpty Ys) .empty hge
          rw [hget] at h1
          rw [h1] at hm
          exact ne_empty_of_mem hm rfl
      constructor
      · rintro ⟨hj, hℓ, hcl, hcs⟩
        obtain ⟨hj', hℓ'⟩ := hlen_iff.1 ⟨hj, hℓ⟩
        exact ⟨hj', hℓ', hcl, fun c hc =>
          (ih (sizeOf c) (by have := List.sizeOf_lt_of_mem hc; simp only [Val.fix.sizeOf_spec] at hn; omega) c rfl).1 (hcs c hc)⟩
      · rintro ⟨hj, hℓ, hcl, hcs⟩
        obtain ⟨hj', hℓ'⟩ := hlen_iff.2 ⟨hj, hℓ⟩
        exact ⟨hj', hℓ', hcl, fun c hc =>
          (ih (sizeOf c) (by have := List.sizeOf_lt_of_mem hc; simp only [Val.fix.sizeOf_spec] at hn; omega) c rfl).2 (hcs c hc)⟩
    | _ => simp [trimTree, Mem]

theorem le_trimTree_iff {v : ℕ} {Ys : List QO} {u t : Val} :
    le (trimTree v Ys) u t ↔ le (.tree v Ys) u t := by
  rw [trimTree, le, le]
  exact TLe_congr (fun j f g => by rw [trimEmpty_getD]) t u

/-- Finite smart sum of a list of QOs. -/
def sumL : List QO → QO
  | [] => .empty
  | X :: Xs => smartSum X (sumL Xs)

def sumLIn : ℕ → List QO → Val → Val
  | _, [], x => x
  | 0, _ :: Xs, x => sInl (sumL Xs) x
  | i + 1, X :: Xs, x => sInr X (sumLIn i Xs x)

theorem WF_sumL : ∀ {Zs : List QO}, (∀ Z ∈ Zs, WF Z) → WF (sumL Zs)
  | [], _ => by simp [sumL, WF]
  | Z :: Zs, h => WF_smartSum (h Z (by simp)) (WF_sumL fun X hX => h X (List.mem_cons_of_mem _ hX))

theorem wt_sumLIn : ∀ (i : ℕ) (Zs : List QO) (x : Val), (sumLIn i Zs x).wt = x.wt
  | _, [], _ => by simp [sumLIn]
  | 0, _ :: Xs, x => wt_sInl (sumL Xs) x
  | i + 1, X :: Xs, x => (wt_sInr X _).trans (wt_sumLIn i Xs x)

theorem Mem_sumLIn : ∀ {i : ℕ} {Zs : List QO} (hi : i < Zs.length) {x : Val},
    Mem Zs[i] x → Mem (sumL Zs) (sumLIn i Zs x)
  | _, [], hi, _, _ => by simp at hi
  | 0, _ :: _, _, _, hx => by simpa [sumL, sumLIn] using Mem_sInl hx
  | i + 1, X :: _, hi, _, hx => by
      simp only [sumL, sumLIn]
      exact Mem_sInr (A := X) (Mem_sumLIn (by simpa using hi) (by simpa using hx))

theorem le_sumLIn : ∀ {Zs : List QO} {i j : ℕ} (hi : i < Zs.length) (hj : j < Zs.length)
    {x y : Val}, Mem Zs[i] x → Mem Zs[j] y →
    le (sumL Zs) (sumLIn i Zs x) (sumLIn j Zs y) → i = j ∧ le Zs[i] x y
  | [], _, _, hi, _, _, _, _, _, _ => by simp at hi
  | _ :: _, 0, 0, _, _, _, _, hx, _, hle => ⟨rfl, (le_sInl_iff (by simpa using hx)).1 hle⟩
  | _ :: _, 0, j + 1, _, hj, _, _, hx, hy, hle =>
      absurd hle (not_le_sInl_sInr (by simpa using hx) (Mem_sumLIn (by simpa using hj) (by simpa using hy)))
  | _ :: _, i + 1, 0, hi, _, _, _, hx, hy, hle =>
      absurd hle (not_le_sInr_sInl (Mem_sumLIn (by simpa using hi) (by simpa using hx)) (by simpa using hy))
  | _ :: Zs, i + 1, j + 1, hi, hj, _, _, hx, hy, hle => by
      have h1 := (le_sInr_iff (Mem_sumLIn (by simpa using hi) (by simpa using hx))).1 hle
      obtain ⟨hij, hxy⟩ := le_sumLIn (by simpa using hi) (by simpa using hj) (by simpa using hx) (by simpa using hy) h1
      exact ⟨congrArg Nat.succ hij, hxy⟩

/-- Right-nested word products `wordsFrom Z i k = word(Z i) × ⋯ × word(Z (i + k))`. -/
def wordsFrom (Z : ℕ → QO) : ℕ → ℕ → QO
  | i, 0 => .word (Z i)
  | i, k + 1 => .prod (.word (Z i)) (wordsFrom Z (i + 1) k)

theorem WF_wordsFrom {Z : ℕ → QO} (hZ : ∀ i, WF (Z i)) :
    ∀ i k, WF (wordsFrom Z i k)
  | i, 0 => by rw [wordsFrom, WF]; exact hZ i
  | i, k + 1 => by rw [wordsFrom, WF]; exact ⟨by rw [WF]; exact hZ i, WF_wordsFrom hZ (i + 1) k⟩

/-! ## 3. Direct `ϑ`-ordinal `ord Q` and intrinsic norm bounds -/

noncomputable section

private theorem nadd_lt_fix {R x y : Ordinal.{0}} (hR : ω ^ R = R) (hx : x < R) (hy : y < R) :
    nadd x y < R := by
  rw [← hR] at hx hy ⊢; exact nadd_lt_opow hx hy

theorem big_add_weight_mul_succ (q : ℕ) :
    big + weight * ((q + 1 : ℕ) : Ordinal.{0}) = weight * ((q + 1 : ℕ) : Ordinal.{0}) := by
  have hP : IsPrincipal (· + ·) weight := by
    rw [weight, W_eq_opow goodOmega_omegaOne]; exact isPrincipal_add_omega0_opow _
  have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
  exact hP.add_eq_right_of_le hbw (le_mul_left _ (by exact_mod_cast Nat.succ_pos q))

theorem big_add_pack_lt_weight {l : List Ordinal.{0}} (h : ∀ x ∈ l, x < big) :
    big + pack l < weight := by
  have hP : IsPrincipal (· + ·) weight := by
    rw [weight, W_eq_opow goodOmega_omegaOne]; exact isPrincipal_add_omega0_opow _
  have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
  exact hP hbw ((pack_bound h).trans (pow_lt_W goodOmega_omegaOne _))

private theorem oT_arg_lt (m : ℕ) {l : List Ordinal.{0}} (h : ∀ x ∈ l, x < big) :
    big + weight * (m : Ordinal.{0}) + pack l < endpoint := by
  cases m with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero]
    exact (big_add_pack_lt_weight h).trans_le (le_mul_left _ omega0_pos)
  | succ q =>
    rw [big_add_weight_mul_succ q]
    exact W_mul_add_lt_omega ((pack_bound h).trans (pow_lt_W goodOmega_omegaOne _))

private theorem affordable_big_add_weight_pack (m : ℕ) {l : List Ordinal.{0}} {R : Ordinal.{0}}
    (he : ω ^ R = R) (hR : R ≤ big) (h : ∀ x ∈ l, x < R) :
    affordable (big + weight * (m : Ordinal.{0}) + pack l) R := by
  have hlt := oT_arg_lt m fun x hx => (h x hx).trans_le hR
  refine (affordable_epsilon hlt.le he).2 ?_
  exact dig_lt_of_DD goodOmega_omegaOne he hR
    (.add (.add .omega (DD.W_mul goodOmega_omegaOne m)) (pack_dd h))

private theorem dig_le_big_add (j : ℕ) (x : Ordinal.{0}) : dig big j x ≤ dig big j (big + x) := by
  by_cases hx : big ^ 2 ≤ x
  · have h1 : big < big ^ 2 := by
      simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
    rw [(pow_principal goodOmega_omegaOne 2).add_eq_right_of_le h1 hx]
  · push Not at hx
    set c1 := x / big; set c0 := x % big
    have hc0 : c0 < big := mod_lt x (Omega_pos goodOmega_omegaOne).ne'
    have hc1 : c1 < big := (lt_mul_iff_div_lt (Omega_pos goodOmega_omegaOne).ne').1
      (by simpa only [pow_two] using hx)
    have hc1' : 1 + c1 < big :=
      (eps_principal goodOmega_omegaOne.opow_eq) (one_lt_Omega goodOmega_omegaOne) hc1
    have hv : x = big * c1 + c0 := (div_add_mod x big).symm
    have hv' : big + x = big * (1 + c1) + c0 := by rw [hv, ← add_assoc, mul_add, mul_one]
    match j with
    | 0 => rw [hv', hv, dig_zero, dig_zero, mul_add_mod_self, mul_add_mod_self]
    | 1 =>
      rw [hv', hv]
      have h1 : dig big 1 (big * c1 + c0) = c1 := by
        simpa only [pow_one] using dig_top goodOmega_omegaOne (k := 1) hc1 (by simpa only [pow_one] using hc0)
      have h2 : dig big 1 (big * (1 + c1) + c0) = 1 + c1 := by
        simpa only [pow_one] using dig_top goodOmega_omegaOne (k := 1) hc1' (by simpa only [pow_one] using hc0)
      rw [h1, h2]; exact le_add_self
    | j + 2 =>
      rw [dig_eq_zero_of_lt goodOmega_omegaOne (hx.trans_le (pow_le_pow' goodOmega_omegaOne (by omega)))]
      exact zero_le

/-- Tree ordinal `oT m [a₀, ..., a_{n-1}] = ϑ(Ω + Ω^ω · m + ∑ Ω^j · a_j)`. -/
def oT (m : ℕ) (as : List Ordinal.{0}) : Ordinal.{0} :=
  collapse (big + weight * (m : Ordinal.{0}) + pack as.reverse)

theorem oT_eps (m : ℕ) {as : List Ordinal.{0}} (h : ∀ a ∈ as, a < big) :
    ω ^ oT m as = oT m as :=
  high_candidate_epsilon (le_self_add.trans le_self_add)
    (collapse_isLeast (oT_arg_lt m fun a ha => h a (List.mem_reverse.1 ha)).le).1

theorem oT_lt_top (m : ℕ) {as : List Ordinal.{0}} (h : ∀ a ∈ as, a < limitOrdinal) :
    oT m as < limitOrdinal := by
  have hbig : ∀ a ∈ as.reverse, a < big := fun a ha => (h a (List.mem_reverse.1 ha)).trans top_lt_big
  rw [oT, ← collapse_endpoint]
  refine (collapse_lt_iff (oT_arg_lt m hbig) le_rfl).2 ?_
  rw [collapse_endpoint]
  exact affordable_big_add_weight_pack m top_epsilon top_lt_big.le fun a ha => h a (List.mem_reverse.1 ha)

theorem lt_oT {m : ℕ} {as : List Ordinal.{0}} (hbig : ∀ a ∈ as, a < big)
    {a : Ordinal.{0}} (ha : a ∈ as) : a < oT m as := by
  have hbig' : ∀ x ∈ as.reverse, x < big := fun x hx => hbig x (List.mem_reverse.1 hx)
  obtain ⟨j, _, hd⟩ := mem_digit hbig' (List.mem_reverse.2 ha)
  have hc := (collapse_isLeast (oT_arg_lt m hbig').le).1.2.2.1
  have hdj := (hc.2.2.2 j).1
  cases m with
  | zero =>
    rw [oT]; simp only [Nat.cast_zero, mul_zero, add_zero] at hdj ⊢
    exact (hd ▸ dig_le_big_add j (pack as.reverse)).trans_lt hdj
  | succ q =>
    rw [oT, big_add_weight_mul_succ q]
    rw [big_add_weight_mul_succ q, dig_W_mul_add, hd] at hdj; exact hdj

theorem oT_lt_cross {m' m : ℕ} (hm : m' < m) {as' as : List Ordinal.{0}}
    (hbig : ∀ a ∈ as, a < big) (h : ∀ a ∈ as', a < oT m as) : oT m' as' < oT m as := by
  have hbigR : ∀ a ∈ as.reverse, a < big := fun a ha => hbig a (List.mem_reverse.1 ha)
  have hR_lt : oT m as < big := (collapse_isLeast (oT_arg_lt m hbigR).le).1.1
  have hbigL : ∀ a ∈ as'.reverse, a < big := fun a ha => (h a (List.mem_reverse.1 ha)).trans hR_lt
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have harg : big + weight * (m' : Ordinal.{0}) + pack as'.reverse <
      big + weight * ((q + 1 : ℕ) : Ordinal.{0}) + pack as.reverse := by
    rw [big_add_weight_mul_succ q]
    cases m' with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      exact (big_add_pack_lt_weight hbigL).trans_le
        ((le_mul_left _ (by exact_mod_cast Nat.succ_pos q)).trans le_self_add)
    | succ r =>
      rw [big_add_weight_mul_succ r]
      exact (W_mul_add_lt ((pack_bound hbigL).trans (pow_lt_W goodOmega_omegaOne _)) hm).trans_le le_self_add
  refine (collapse_lt_iff harg (oT_arg_lt (q + 1) hbigR).le).2 ?_
  exact affordable_big_add_weight_pack m' (oT_eps (q + 1) hbig) hR_lt.le
    fun a ha => h a (List.mem_reverse.1 ha)

theorem oT_lt_mid (m : ℕ) {A A' B : List Ordinal.{0}} {a' a : Ordinal.{0}}
    (hl : A'.length = A.length) (hbig : ∀ x ∈ A ++ a :: B, x < big) (h : a' < a)
    (hb : ∀ x ∈ A' ++ a' :: B, x < oT m (A ++ a :: B)) :
    oT m (A' ++ a' :: B) < oT m (A ++ a :: B) := by
  have hbigR : ∀ x ∈ (A ++ a :: B).reverse, x < big := fun x hx => hbig x (List.mem_reverse.1 hx)
  have hR_lt : oT m (A ++ a :: B) < big := (collapse_isLeast (oT_arg_lt m hbigR).le).1.1
  have hpack : pack (A' ++ a' :: B).reverse < pack (A ++ a :: B).reverse := by
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact pack_prefix B.reverse A'.reverse A.reverse a' a h (by simp [hl])
      fun x hx => (hb x (List.mem_append_left _ (List.mem_reverse.1 hx))).trans hR_lt
  have harg : big + weight * (m : Ordinal.{0}) + pack (A' ++ a' :: B).reverse <
      big + weight * (m : Ordinal.{0}) + pack (A ++ a :: B).reverse :=
    (add_lt_add_iff_left _).2 hpack
  refine (collapse_lt_iff harg (oT_arg_lt m hbigR).le).2 ?_
  exact affordable_big_add_weight_pack m (oT_eps m hbig) hR_lt.le
    fun x hx => hb x (List.mem_reverse.1 hx)

theorem collapse_big_add_lt_oT {m : ℕ} {as : List Ordinal.{0}}
    (hbig : ∀ x ∈ as, x < big) (hhi : 0 < m ∨ ∃ a ∈ as.drop 1, a ≠ 0)
    {α : Ordinal.{0}} (hα : α < oT m as) :
    collapse (big + α) < oT m as := by
  have hbigR : ∀ x ∈ as.reverse, x < big := fun x hx => hbig x (List.mem_reverse.1 hx)
  have hR_lt : oT m as < big := (collapse_isLeast (oT_arg_lt m hbigR).le).1.1
  have hR_eps := oT_eps m hbig
  have hα_big : α < big := hα.trans hR_lt
  have h2 : big + big ≤ big + weight * (m : Ordinal.{0}) + pack as.reverse := by
    rcases hhi with hm | ⟨a, ha, ha0⟩
    · obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
      rw [big_add_weight_mul_succ q]
      have hbw : big + big < weight :=
        ((pow_principal goodOmega_omegaOne 2)
          (by simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide))
          (by simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide))).trans
          (pow_lt_W goodOmega_omegaOne 2)
      exact (hbw.le.trans (le_mul_left _ (by exact_mod_cast Nat.succ_pos q))).trans le_self_add
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have hpos : 0 < (as.drop 1)[j] := pos_iff_ne_zero.2 ha0
      have hj1 : j + 1 < as.length := by simp at hj; omega
      have hidx : as.length - 1 - (j + 1) < as.reverse.length := by rw [List.length_reverse]; omega
      have hsplit : as.reverse = as.reverse.take (as.length - 1 - (j + 1)) ++
          as.reverse[as.length - 1 - (j + 1)] :: as.reverse.drop (as.length - 1 - (j + 1) + 1) := by
        conv_lhs => rw [← List.take_append_drop (as.length - 1 - (j + 1)) as.reverse,
          List.drop_eq_getElem_cons hidx]
      have hval_eq : as.reverse[as.length - 1 - (j + 1)] = (as.drop 1)[j] := by
        rw [List.getElem_reverse, List.getElem_drop]; congr 1; omega
      have hdrop_len : (as.reverse.drop (as.length - 1 - (j + 1) + 1)).length = j + 1 := by
        simp only [List.length_drop, List.length_reverse]; omega
      have hpack_append : ∀ (P : List Ordinal.{0}) (v : Ordinal.{0}) (Q : List Ordinal.{0}),
          big ^ Q.length * v ≤ pack (P ++ v :: Q) := by
        intro P v Q; induction P with
        | nil => exact le_self_add
        | cons p P ih => exact ih.trans le_add_self
      have hge := hpack_append (as.reverse.take (as.length - 1 - (j + 1)))
        as.reverse[as.length - 1 - (j + 1)] (as.reverse.drop (as.length - 1 - (j + 1) + 1))
      rw [← hsplit, hval_eq, hdrop_len] at hge
      have hpow : big ≤ big ^ (j + 1) := by
        simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos j)
      exact (add_le_add_right ((hpow.trans (le_mul_left _ hpos)).trans hge) big).trans
        (add_le_add_left le_self_add _)
  have harg : big + α < big + weight * (m : Ordinal.{0}) + pack as.reverse :=
    ((add_lt_add_iff_left big).2 hα_big).trans_le h2
  refine (collapse_lt_iff harg (oT_arg_lt m hbigR).le).2 ?_
  have hba : big + α = big + weight * (0 : ℕ) + pack [α] := by simp [pack]
  rw [hba]
  exact affordable_big_add_weight_pack 0 hR_eps hR_lt.le (by simpa [oT] using hα)

/-- Direct `ϑ`-ordinal assignment on `QO`. -/
def ord : QO → Ordinal.{0}
  | .empty => 0
  | .sum A B => nadd (ord A) (ord B)
  | .prod A B => collapse (big + nadd (ord A) (ord B))
  | .word A => oT 0 [0, ord A]
  | .tree v Ys => oT v (Ys.map ord)

theorem ord_lt_top : ∀ Q : QO, ord Q < limitOrdinal
  | .empty => by rw [ord]; exact eps_pos top_epsilon
  | .sum A B => by rw [ord]; exact nadd_lt_fix top_epsilon (ord_lt_top A) (ord_lt_top B)
  | .prod A B => by rw [ord]; exact checkpoint_lt_top (nadd_lt_fix top_epsilon (ord_lt_top A) (ord_lt_top B))
  | .word A => by
      rw [ord]; exact oT_lt_top 0 fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact eps_pos top_epsilon
        · exact ord_lt_top A
  | .tree v Ys => by
      rw [ord]; exact oT_lt_top v fun a ha => by
        obtain ⟨Y, _, rfl⟩ := List.mem_map.1 ha; exact ord_lt_top Y

theorem ord_lt_big (Q : QO) : ord Q < big := (ord_lt_top Q).trans top_lt_big

theorem ord_eq_zero_or_omega_le : ∀ {Q : QO}, WF Q →
    (Q = .empty ∧ ord Q = 0) ∨ (Q ≠ .empty ∧ ω ≤ ord Q)
  | .empty, _ => Or.inl ⟨rfl, by rw [ord]⟩
  | .sum A B, h => by
      rw [WF] at h; rcases h with ⟨hA, _, hAne, _⟩
      rcases ord_eq_zero_or_omega_le hA with ⟨rfl, _⟩ | ⟨_, hω⟩
      · exact absurd rfl hAne
      · exact Or.inr ⟨by simp, by rw [ord]; exact hω.trans (le_nadd_left _ _)⟩
  | .prod A B, _ => by
      have he := checkpoint_eps (nadd_lt_fix top_epsilon (ord_lt_top A) (ord_lt_top B))
      exact Or.inr ⟨by simp, by rw [ord]; exact (omega0_lt_of_omega0_opow_eq_self he).le⟩
  | .word A, _ => by
      have he : ω ^ ord (.word A) = ord (.word A) := by
        rw [ord]; exact oT_eps 0 fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact Omega_pos goodOmega_omegaOne
          · exact ord_lt_big A
      exact Or.inr ⟨by simp, (omega0_lt_of_omega0_opow_eq_self he).le⟩
  | .tree v Ys, _ => by
      have he : ω ^ ord (.tree v Ys) = ord (.tree v Ys) := by
        rw [ord]; exact oT_eps v fun a ha => by
          obtain ⟨Y, _, rfl⟩ := List.mem_map.1 ha; exact ord_lt_big Y
      exact Or.inr ⟨by simp, (omega0_lt_of_omega0_opow_eq_self he).le⟩

theorem omega_le_ord {Q : QO} (hQ : WF Q) (hne : Q ≠ .empty) : ω ≤ ord Q :=
  (ord_eq_zero_or_omega_le hQ).resolve_left (fun h => hne h.1) |>.2

theorem ord_pos_of_ne {Q : QO} (hQ : WF Q) (hne : Q ≠ .empty) : 0 < ord Q :=
  omega0_pos.trans_le (omega_le_ord hQ hne)

theorem ord_ne_zero_of_ne {Q : QO} (hQ : WF Q) (hne : Q ≠ .empty) : ord Q ≠ 0 :=
  (ord_pos_of_ne hQ hne).ne'

theorem ord_ne_one_of_ne {Q : QO} (hQ : WF Q) (hne : Q ≠ .empty) : ord Q ≠ 1 :=
  (one_lt_omega0.trans_le (omega_le_ord hQ hne)).ne'

theorem ord_smartSum (A B : QO) : ord (smartSum A B) = nadd (ord A) (ord B) := by
  unfold smartSum; split_ifs with hA hB
  · rw [QO.isEmpty_eq_true.1 hA, ord, zero_nadd]
  · rw [QO.isEmpty_eq_true.1 hB, ord, nadd_zero]
  · rw [ord]

theorem pack_trimEmpty : ∀ Ys : List QO,
    pack ((trimEmpty Ys).map ord).reverse = pack (Ys.map ord).reverse
  | [] => rfl
  | Y :: Ys => by
    simp only [trimEmpty]
    split_ifs with hc
    · simp only [Bool.and_eq_true, QO.isEmpty_eq_true, List.isEmpty_iff] at hc
      rcases hc with ⟨rfl, hr⟩
      have ih := pack_trimEmpty Ys
      rw [hr] at ih
      simp only [List.map_nil, List.reverse_nil, pack] at ih
      simp only [List.map_cons, List.reverse_cons, ord]
      have hzero : ∀ l : List Ordinal.{0}, pack l = 0 → pack (l ++ [0]) = 0 := by
        intro l hl; induction l with
        | nil => simp [pack]
        | cons a l ihl =>
          simp only [List.cons_append, pack] at hl ⊢
          have h1 : big ^ l.length * a = 0 := le_antisymm (le_self_add.trans_eq hl) bot_le
          have h2 : pack l = 0 := le_antisymm (le_add_self.trans_eq hl) bot_le
          have ha : a = 0 := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero' goodOmega_omegaOne l.length)
          rw [ha, mul_zero, zero_add, ihl h2]
      exact (hzero _ ih.symm).symm
    · simp only [List.map_cons, List.reverse_cons]
      have hstep : ∀ (l : List Ordinal.{0}) (a : Ordinal.{0}), pack (l ++ [a]) = big * pack l + a := by
        intro l a; induction l with
        | nil => simp [pack]
        | cons x l ihl =>
          simp only [List.cons_append, List.length_append, List.length_singleton, pack, ihl]
          rw [mul_add, ← mul_assoc, pow_succ', add_assoc]
      rw [hstep, hstep, pack_trimEmpty Ys]

theorem ord_trimTree (v : ℕ) (Ys : List QO) : ord (trimTree v Ys) = ord (.tree v Ys) := by
  simp only [trimTree, ord, oT, pack_trimEmpty]

theorem ord_sumL_lt {R : Ordinal.{0}} (hR : ω ^ R = R) :
    ∀ {Zs : List QO}, (∀ Z ∈ Zs, ord Z < R) → ord (sumL Zs) < R
  | [], _ => by rw [sumL, ord]; exact eps_pos hR
  | Z :: Zs, h => by
    rw [sumL, ord_smartSum]
    exact nadd_lt_fix hR (h Z (by simp)) (ord_sumL_lt hR fun X hX => h X (List.mem_cons_of_mem _ hX))

theorem ord_word_lt_oT {v : ℕ} {Ys : List QO} (hv : 0 < v) {Z : QO}
    (hZ : ord Z < ord (.tree v Ys)) : ord (.word Z) < ord (.tree v Ys) := by
  have hbig : ∀ x ∈ Ys.map ord, x < big := fun x hx => by
    obtain ⟨Y, _, rfl⟩ := List.mem_map.1 hx; exact ord_lt_big Y
  simp only [ord] at hZ ⊢
  exact oT_lt_cross hv hbig fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact eps_pos (oT_eps v hbig)
    · exact hZ

theorem ord_wordsFrom_lt_oT {v : ℕ} {Ys : List QO} (hv : 0 < v) {Z : ℕ → QO}
    (hZ : ∀ i, ord (Z i) < ord (.tree v Ys)) :
    ∀ i k, ord (wordsFrom Z i k) < ord (.tree v Ys)
  | i, 0 => ord_word_lt_oT hv (hZ i)
  | i, k + 1 => by
    have hbig : ∀ x ∈ Ys.map ord, x < big := fun x hx => by
      obtain ⟨Y, _, rfl⟩ := List.mem_map.1 hx; exact ord_lt_big Y
    have h1 := ord_word_lt_oT hv (hZ i)
    have h2 := ord_wordsFrom_lt_oT hv hZ (i + 1) k
    simp only [wordsFrom, ord] at h1 h2 ⊢
    exact collapse_big_add_lt_oT hbig (Or.inl hv) (nadd_lt_fix (oT_eps v hbig) h1 h2)

/-! ### Intrinsic `norm` upper and lower bounds on `ord Q` -/

private theorem normDigFn_le (ξ : Ordinal.{0}) (j : ℕ) :
    normDigFn ξ j ≤ max j (norm (dig big j ξ)) := by
  unfold normDigFn; dsimp only; split_ifs <;> omega

private theorem opow_mul_nat_succ (e : Ordinal.{0}) : ∀ k : ℕ,
    ω ^ e * ((k + 1 : ℕ) : Ordinal.{0}) = ω ^ e + ω ^ e * (k : Ordinal.{0})
  | 0 => by simp
  | k + 1 => by
    conv_lhs => rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, opow_mul_nat_succ e k, add_assoc]
    congr 1
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]

private theorem norm_opow_mul_nat_succ (e : Ordinal.{0}) : ∀ k : ℕ,
    norm (ω ^ e * ((k + 1 : ℕ) : Ordinal.{0})) = (k + 1) * norm (ω ^ e)
  | 0 => by simp
  | k + 1 => by
    have hne : ω ^ e * ((k + 1 : ℕ) : Ordinal.{0}) ≠ 0 :=
      mul_ne_zero (opow_ne_zero e omega0_ne_zero) (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k))
    have hlt : ω ^ e + ω ^ e * ((k + 1 : ℕ) : Ordinal.{0}) < ω ^ e * ω := by
      rw [← opow_mul_nat_succ e (k + 1)]
      exact (mul_lt_mul_iff_right₀ (opow_pos e omega0_pos)).2 (natCast_lt_omega0 _)
    rw [opow_mul_nat_succ e (k + 1), norm_sum_cnf hne hlt, norm_opow_mul_nat_succ e k]
    ring

private theorem norm_opow_mul_nat_add (e : Ordinal.{0}) {r : Ordinal.{0}}
    (hr0 : r ≠ 0) (hr : r < ω ^ e) : ∀ k : ℕ,
    norm (ω ^ e * ((k + 1 : ℕ) : Ordinal.{0}) + r) = (k + 1) * norm (ω ^ e) + norm r
  | 0 => by
    have hlt : ω ^ e + r < ω ^ e * ω := by
      have h1 : ω ^ e + r < ω ^ e + ω ^ e := (add_lt_add_iff_left _).2 hr
      have h2 : ω ^ e + ω ^ e = ω ^ e * (2 : ℕ) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      exact h1.trans (h2 ▸ (mul_lt_mul_iff_right₀ (opow_pos e omega0_pos)).2 (natCast_lt_omega0 2))
    simpa using norm_sum_cnf hr0 hlt
  | k + 1 => by
    have htail_ne : ω ^ e * ((k + 1 : ℕ) : Ordinal.{0}) + r ≠ 0 := by
      have hpos : (0 : Ordinal.{0}) < ω ^ e * ((k + 1 : ℕ) : Ordinal.{0}) :=
        mul_pos (opow_pos e omega0_pos) (by exact_mod_cast Nat.succ_pos k)
      exact (hpos.trans_le le_self_add).ne'
    have hlt : ω ^ e + (ω ^ e * ((k + 1 : ℕ) : Ordinal.{0}) + r) < ω ^ e * ω := by
      rw [← add_assoc, ← opow_mul_nat_succ e (k + 1)]
      have h1 : ω ^ e * ((k + 2 : ℕ) : Ordinal.{0}) + r <
          ω ^ e * ((k + 2 : ℕ) : Ordinal.{0}) + ω ^ e := (add_lt_add_iff_left _).2 hr
      have h2 : ω ^ e * ((k + 2 : ℕ) : Ordinal.{0}) + ω ^ e =
          ω ^ e * ((k + 3 : ℕ) : Ordinal.{0}) := by
        conv_rhs => rw [show k + 3 = (k + 2) + 1 from rfl, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      exact h1.trans (h2 ▸ (mul_lt_mul_iff_right₀ (opow_pos e omega0_pos)).2 (natCast_lt_omega0 _))
    rw [opow_mul_nat_succ e (k + 1), add_assoc, norm_sum_cnf htail_ne hlt,
      norm_opow_mul_nat_add e hr0 hr k]
    ring

private def cnfNorm (f : Ordinal.{0} →₀ Ordinal.{0}) : ℕ :=
  f.sum fun e c => Cardinal.toNat c.card * norm (ω ^ e)

private theorem cnfNorm_add {f g : Ordinal.{0} →₀ Ordinal.{0}}
    (hf : ∀ e, f e < ω) (hg : ∀ e, g e < ω) :
    cnfNorm (f + g) = cnfNorm f + cnfNorm g := by
  let S := f.support ∪ g.support
  have h1 : cnfNorm (f + g) = ∑ e ∈ S, Cardinal.toNat ((f + g) e).card * norm (ω ^ e) := by
    unfold cnfNorm Finsupp.sum
    refine Finset.sum_subset Finsupp.support_add fun e _ he => ?_
    simp [Finsupp.notMem_support_iff.1 he]
  have h2 : cnfNorm f = ∑ e ∈ S, Cardinal.toNat (f e).card * norm (ω ^ e) := by
    unfold cnfNorm Finsupp.sum
    refine Finset.sum_subset Finset.subset_union_left fun e _ he => ?_
    simp [Finsupp.notMem_support_iff.1 he]
  have h3 : cnfNorm g = ∑ e ∈ S, Cardinal.toNat (g e).card * norm (ω ^ e) := by
    unfold cnfNorm Finsupp.sum
    refine Finset.sum_subset Finset.subset_union_right fun e _ he => ?_
    simp [Finsupp.notMem_support_iff.1 he]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨m, hm⟩ := lt_omega0.1 (hf e)
  obtain ⟨n, hn⟩ := lt_omega0.1 (hg e)
  simp [Finsupp.add_apply, hm, hn, ← Nat.cast_add, add_mul]

private theorem norm_cnf_eval : ∀ (n : ℕ) {f : Ordinal.{0} →₀ Ordinal.{0}},
    f.support.card ≤ n → f ≠ 0 → (∀ e, f e < ω) → norm (CNF.eval ω f) = cnfNorm f
  | 0, f, hn, hne, _ => by
    exfalso
    have hpos : 0 < f.support.card := Finset.card_pos.2 (Finsupp.support_nonempty_iff.2 hne)
    omega
  | n + 1, f, hn, hne, hf => by
    have hsupp : f.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
    let e₀ := f.support.max' hsupp
    have he₀ : e₀ ∈ f.support := Finset.max'_mem _ hsupp
    let g := f.erase e₀
    have hfg : f = Finsupp.single e₀ (f e₀) + g := by
      ext e
      simp only [g, Finsupp.add_apply, Finsupp.single_apply, Finsupp.erase_apply]
      by_cases h : e = e₀
      · subst h; simp
      · simp [h, Ne.symm h]
    have hg_lt : ∀ e ∈ g.support, e < e₀ := fun e he => by
      rw [Finsupp.support_erase, Finset.mem_erase] at he
      exact lt_of_le_of_ne (Finset.le_max' _ e he.2) he.1
    have hg_fin : ∀ e, g e < ω := fun e => by
      by_cases h : e = e₀
      · simp [g, h, omega0_pos]
      · simpa [g, h] using hf e
    have heval : CNF.eval ω f = ω ^ e₀ * f e₀ + CNF.eval ω g := by
      conv_lhs => rw [hfg]
      exact CNF.eval_single_add' ω hg_lt
    have hfe₀_ne : f e₀ ≠ 0 := Finsupp.mem_support_iff.1 he₀
    obtain ⟨m, hm⟩ := lt_omega0.1 (hf e₀)
    have hm_pos : 0 < m := by
      rcases m with _ | m
      · exact absurd (by simpa using hm) hfe₀_ne
      · exact Nat.succ_pos m
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hcn_split : cnfNorm f = (k + 1) * norm (ω ^ e₀) + cnfNorm g := by
      rw [hfg, cnfNorm_add (fun e => by
        by_cases h : e = e₀
        · subst h; simpa using hf e₀
        · simp [Ne.symm h, omega0_pos]) hg_fin]
      congr 1
      unfold cnfNorm
      rw [Finsupp.sum_single_index (by simp)]
      simp [hm]
    rw [heval, hm, hcn_split]
    by_cases hg0 : g = 0
    · rw [hg0, show CNF.eval ω 0 = 0 by simp, add_zero, norm_opow_mul_nat_succ]
      simp [cnfNorm]
    · have hg_eval_ne : CNF.eval ω g ≠ 0 := fun h0 => by
        have := CNF.coeff_eval one_lt_omega0 hg_fin
        rw [h0] at this
        simp at this
        exact hg0 this.symm
      have hg_eval_lt : CNF.eval ω g < ω ^ e₀ := CNF.eval_lt hg_fin hg_lt
      have hg_card : g.support.card ≤ n := by
        have hsub : g.support = f.support.erase e₀ := Finsupp.support_erase
        rw [hsub, Finset.card_erase_of_mem he₀]
        omega
      rw [norm_opow_mul_nat_add e₀ hg_eval_ne hg_eval_lt k, norm_cnf_eval n hg_card hg0 hg_fin]

theorem norm_nadd_eq {x y : Ordinal.{0}} (hx : x ≠ 0) (hy : y ≠ 0) :
    norm (nadd x y) = norm x + norm y := by
  have hfx : CNF.coeff ω x ≠ 0 := fun h => hx (by rw [← CNF.eval_coeff ω x, h]; simp)
  have hfy : CNF.coeff ω y ≠ 0 := fun h => hy (by rw [← CNF.eval_coeff ω y, h]; simp)
  have hsum_ne : CNF.coeff ω x + CNF.coeff ω y ≠ 0 := by
    intro h
    obtain ⟨e, he⟩ := Finsupp.support_nonempty_iff.2 hfx
    have h0 : (CNF.coeff ω x + CNF.coeff ω y) e = 0 := by rw [h]; rfl
    rw [Finsupp.add_apply] at h0
    obtain ⟨m, hm⟩ := lt_omega0.1 (coeff_lt_omega0 x e)
    obtain ⟨n, hn⟩ := lt_omega0.1 (coeff_lt_omega0 y e)
    rw [hm, hn, ← Nat.cast_add, Nat.cast_eq_zero] at h0
    exact Finsupp.mem_support_iff.1 he (by rw [hm, show m = 0 by omega]; simp)
  have h1 := norm_cnf_eval _ le_rfl hsum_ne
    (finsupp_add_lt_omega0 (coeff_lt_omega0 x) (coeff_lt_omega0 y))
  have h2 := norm_cnf_eval _ le_rfl hfx (coeff_lt_omega0 x)
  have h3 := norm_cnf_eval _ le_rfl hfy (coeff_lt_omega0 y)
  rw [CNF.eval_coeff] at h2 h3
  rw [nadd, h1, cnfNorm_add (coeff_lt_omega0 x) (coeff_lt_omega0 y), h2, h3]

theorem norm_nadd_le (x y : Ordinal.{0}) : norm (nadd x y) ≤ norm x + norm y := by
  by_cases hx : x = 0
  · subst hx; rw [zero_nadd, norm_zero]; omega
  · by_cases hy : y = 0
    · subst hy; rw [nadd_zero, norm_zero]; omega
    · exact (norm_nadd_eq hx hy).le

theorem norm_collapse_big_add_le {α : Ordinal.{0}} (hα : α < limitOrdinal) :
    norm (collapse (big + α)) ≤ norm α + 2 := by
  have hα_big : α < big := hα.trans top_lt_big
  have hbig_lt2 : big < big ^ 2 := by
    simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
  have hξ_lt2 : big + α < big ^ 2 :=
    (pow_principal goodOmega_omegaOne 2) hbig_lt2 (hα_big.trans hbig_lt2)
  have hξ_w : big + α < weight := hξ_lt2.trans (pow_lt_W goodOmega_omegaOne 2)
  have hξ_ep : big + α < endpoint := big_add_lt_endpoint hα_big
  have hm : (big + α) % weight < big ^ 2 := by rwa [mod_eq_of_lt hξ_w]
  rw [norm_collapse hξ_ep (checkpoint_lt_top hα) hm]
  have hsup : (Finset.range 2).sup (normDigFn (big + α)) ≤ norm α + 1 := by
    refine Finset.sup_le fun j hj => ?_
    have hj_lt : j < 2 := Finset.mem_range.1 hj
    have hle := normDigFn_le (big + α) j
    have hpos := norm_pos α
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [dig_add_small_zero (dvd_refl big) hα_big] at hle; omega
    · rw [dig_add_small_pos (dvd_refl big) hα_big (by omega)] at hle
      have hd1 : dig big 1 big = 1 := by
        simpa using dig_top goodOmega_omegaOne (k := 1) (one_lt_Omega goodOmega_omegaOne)
          (pow_pos' goodOmega_omegaOne 1)
      rw [hd1, norm_one] at hle; omega
  omega

private theorem dig_pack_zero_or_mem : ∀ {l : List Ordinal.{0}},
    (∀ x ∈ l, x < big) → ∀ j : ℕ, dig big j (pack l) = 0 ∨ dig big j (pack l) ∈ l
  | [], _, j => Or.inl (dig_zero_arg j)
  | a :: l, hl, j => by
    have ha : a < big := hl a (by simp)
    have hrest : ∀ x ∈ l, x < big := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [pack]
    rcases lt_trichotomy j l.length with hlt | rfl | hgt
    · rw [dig_mul_add hlt]
      rcases dig_pack_zero_or_mem hrest j with h0 | hm
      · exact Or.inl h0
      · exact Or.inr (List.mem_cons_of_mem _ hm)
    · rw [dig_top goodOmega_omegaOne ha (pack_bound hrest)]
      exact Or.inr (List.mem_cons_self ..)
    · have hlt_pow : big ^ l.length * a + pack l < big ^ (l.length + 1) :=
        lt_pow_succ_of ha (pack_bound hrest)
      rw [dig_eq_zero_of_lt goodOmega_omegaOne
        (hlt_pow.trans_le (pow_le_pow' goodOmega_omegaOne (by omega : l.length + 1 ≤ j)))]
      exact Or.inl rfl

theorem norm_oT_le (m : ℕ) {as : List Ordinal.{0}} {M : ℕ}
    (has : ∀ a ∈ as, a < limitOrdinal) (hω : ∀ a ∈ as, a = 0 ∨ ω ≤ a)
    (hM : ∀ a ∈ as, norm a ≤ M) :
    norm (oT m as) ≤ max as.length M + 3 := by
  let k := max 2 as.length
  have hbig : ∀ x ∈ as.reverse, x < big := fun x hx =>
    (has x (List.mem_reverse.1 hx)).trans top_lt_big
  let ξ := big + weight * (m : Ordinal.{0}) + pack as.reverse
  have hξ_ep : ξ < endpoint := oT_arg_lt m hbig
  have hpack_k : pack as.reverse < big ^ k := by
    have hb := pack_bound hbig; rw [List.length_reverse] at hb
    exact hb.trans_le (pow_le_pow' goodOmega_omegaOne (le_max_right 2 as.length))
  have hm_mod : ξ % weight < big ^ k := by
    cases m with
    | zero =>
      dsimp only [ξ]; simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [mod_eq_of_lt (big_add_pack_lt_weight hbig)]
      have hbig_k : big < big ^ k :=
        (by simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide) :
          big < big ^ 2).trans_le (pow_le_pow' goodOmega_omegaOne (le_max_left 2 as.length))
      exact (pow_principal goodOmega_omegaOne k) hbig_k hpack_k
    | succ q =>
      dsimp only [ξ]
      rw [big_add_weight_mul_succ q, mul_add_mod_self,
        mod_eq_of_lt (hpack_k.trans (pow_lt_W goodOmega_omegaOne k))]
      exact hpack_k
  rw [oT, norm_collapse hξ_ep (oT_lt_top m has) hm_mod]
  have hdig_pack : ∀ j', norm (dig big j' (pack as.reverse)) ≤ max M 1 := fun j' => by
    rcases dig_pack_zero_or_mem hbig j' with h0 | hmem
    · rw [h0, norm_zero]; omega
    · have := hM _ (List.mem_reverse.1 hmem); omega
  have hsup : (Finset.range k).sup (normDigFn ξ) ≤ max as.length M + 2 := by
    refine Finset.sup_le fun j hj => ?_
    have hj_lt : j < max 2 as.length := Finset.mem_range.1 hj
    have hfn := normDigFn_le ξ j
    have hdig_le : norm (dig big j ξ) ≤ max M 2 := by
      cases m with
      | succ q => dsimp only [ξ]; rw [big_add_weight_mul_succ q, dig_W_mul_add]; have := hdig_pack j; omega
      | zero =>
        dsimp only [ξ]; simp only [Nat.cast_zero, mul_zero, add_zero]
        set p := pack as.reverse
        by_cases hp2 : big ^ 2 ≤ p
        · have h12 : big < big ^ 2 := by
            simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
          rw [(pow_principal goodOmega_omegaOne 2).add_eq_right_of_le h12 hp2]
          have := hdig_pack j; omega
        · push Not at hp2
          set c1 := p / big; set c0 := p % big
          have hc0 : c0 < big := mod_lt p (Omega_pos goodOmega_omegaOne).ne'
          have hc1 : c1 < big := (lt_mul_iff_div_lt (Omega_pos goodOmega_omegaOne).ne').1
            (by simpa only [pow_two] using hp2)
          have hc1' : 1 + c1 < big :=
            eps_principal goodOmega_omegaOne.opow_eq (one_lt_Omega goodOmega_omegaOne) hc1
          have hv : p = big * c1 + c0 := (div_add_mod p big).symm
          have hv' : big + p = big * (1 + c1) + c0 := by rw [hv, ← add_assoc, mul_add, mul_one]
          match j with
          | 0 =>
            have hd0 : dig big 0 (big + p) = dig big 0 p := by
              rw [hv', hv, dig_zero, dig_zero, mul_add_mod_self, mul_add_mod_self]
            rw [hd0]; have := hdig_pack 0; omega
          | 1 =>
            have hd1_p : dig big 1 p = c1 := by
              rw [hv]; simpa only [pow_one] using dig_top goodOmega_omegaOne (k := 1) hc1
                (by simpa only [pow_one] using hc0)
            have hd1_bp : dig big 1 (big + p) = 1 + c1 := by
              rw [hv']; simpa only [pow_one] using dig_top goodOmega_omegaOne (k := 1) hc1'
                (by simpa only [pow_one] using hc0)
            rw [hd1_bp]
            rcases dig_pack_zero_or_mem hbig 1 with hc1_0 | hc1_mem
            · rw [hd1_p] at hc1_0; rw [hc1_0, add_zero, norm_one]; omega
            · rw [hd1_p] at hc1_mem
              rcases hω c1 (List.mem_reverse.1 hc1_mem) with hc1_0 | hω_c1
              · rw [hc1_0, add_zero, norm_one]; omega
              · rw [Ordinal.one_add_of_omega0_le hω_c1]
                have := hM c1 (List.mem_reverse.1 hc1_mem); omega
          | j' + 2 =>
            have hbp2 : big + p < big ^ 2 := (pow_principal goodOmega_omegaOne 2)
              (by simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)) hp2
            rw [dig_eq_zero_of_lt goodOmega_omegaOne
              (hbp2.trans_le (pow_le_pow' goodOmega_omegaOne (by omega : 2 ≤ j' + 2))), norm_zero]
            omega
    omega
  omega

theorem norm_ord_smartSum_le (A B : QO) :
    norm (ord (smartSum A B)) ≤ norm (ord A) + norm (ord B) := by
  rw [ord_smartSum]; exact norm_nadd_le _ _

theorem norm_ord_prod_le (A B : QO) :
    norm (ord (.prod A B)) ≤ norm (ord A) + norm (ord B) + 2 := by
  rw [ord]
  exact (norm_collapse_big_add_le (nadd_lt_fix top_epsilon (ord_lt_top A) (ord_lt_top B))).trans
    (Nat.add_le_add_right (norm_nadd_le _ _) 2)

theorem norm_ord_word_le {A : QO} (hA : WF A) :
    norm (ord (.word A)) ≤ norm (ord A) + 5 := by
  rw [ord]
  have h := norm_oT_le 0 (as := [0, ord A]) (M := norm (ord A))
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl; exact eps_pos top_epsilon; exact ord_lt_top A)
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · rcases ord_eq_zero_or_omega_le hA with ⟨_, h0⟩ | ⟨_, hω⟩
        · exact Or.inl h0
        · exact Or.inr hω)
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl; rw [norm_zero]; exact norm_pos _; exact le_rfl)
  simp only [List.length_cons, List.length_nil] at h; omega

theorem norm_ord_trimTree_le (v : ℕ) {Ys : List QO} {M : ℕ}
    (hWF : ∀ Y ∈ Ys, WF Y) (hM : ∀ Y ∈ Ys, norm (ord Y) ≤ M) :
    norm (ord (trimTree v Ys)) ≤ max Ys.length M + 3 := by
  rw [ord_trimTree, ord]
  have h := norm_oT_le v (as := Ys.map ord) (M := M)
    (fun a ha => by obtain ⟨Y, _, rfl⟩ := List.mem_map.1 ha; exact ord_lt_top Y)
    (fun a ha => by
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 ha
      rcases ord_eq_zero_or_omega_le (hWF Y hY) with ⟨_, h0⟩ | ⟨_, hω⟩
      · exact Or.inl h0
      · exact Or.inr hω)
    (fun a ha => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 ha; exact hM Y hY)
  simpa only [List.length_map] using h

theorem norm_ord_sumL_le : ∀ {Zs : List QO} {M : ℕ},
    (∀ Z ∈ Zs, norm (ord Z) ≤ M) → norm (ord (sumL Zs)) ≤ Zs.length * M + 1
  | [], _, _ => by simp [sumL, ord, norm_zero]
  | Z :: Zs, M, h => by
    have h1 := norm_ord_smartSum_le Z (sumL Zs)
    have h2 := norm_ord_sumL_le (Zs := Zs) (M := M) (fun X hX => h X (List.mem_cons_of_mem _ hX))
    have h0 := h Z (by simp)
    simp only [sumL, List.length_cons, Nat.succ_mul] at h1 h2 ⊢; omega

theorem norm_ord_wordsFrom_le {Z : ℕ → QO} {M : ℕ}
    (hWF : ∀ i, WF (Z i)) (hM : ∀ i, norm (ord (Z i)) ≤ M) :
    ∀ i k, norm (ord (wordsFrom Z i k)) ≤ (k + 1) * (M + 7)
  | i, 0 => (norm_ord_word_le (hWF i)).trans (by have := hM i; omega)
  | i, k + 1 => by
    have h1 := norm_ord_prod_le (.word (Z i)) (wordsFrom Z (i + 1) k)
    have h2 := norm_ord_word_le (hWF i)
    have h3 := norm_ord_wordsFrom_le hWF hM (i + 1) k
    have hi := hM i
    simp only [wordsFrom, Nat.succ_mul] at h1 h3 ⊢; omega

/-! ### Strict sub-QO norm extraction from `norm (ord Q)` -/

private theorem dig_pack_getElem : ∀ {l : List Ordinal.{0}}, (∀ x ∈ l, x < big) →
    ∀ {j : ℕ} (_hj : j < l.length),
    dig big j (pack l.reverse) = l[j] := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _ _ hj; simp at hj
  | append_singleton l a ih =>
    intro hl j hj
    have ha : a < big := hl a (by simp)
    have hl' : ∀ x ∈ l, x < big := fun x hx => hl x (List.mem_append_left _ hx)
    have hrev : (l ++ [a]).reverse = a :: l.reverse := by simp
    rw [hrev, pack, List.length_reverse]
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hjeq : j = l.length
    · subst hjeq
      have hpb : pack l.reverse < big ^ l.length := by
        simpa only [List.length_reverse] using pack_bound fun x hx => hl' x (List.mem_reverse.1 hx)
      rw [dig_top goodOmega_omegaOne ha hpb]; simp
    · have hjlt : j < l.length := by omega
      rw [dig_mul_add hjlt, ih hl' hjlt, List.getElem_append_left hjlt]

private theorem dig_oT_getElem {v : ℕ} {Ys : List QO} (hWF : ∀ Y ∈ Ys, WF Y)
    {j : ℕ} (hj : j < Ys.length) (hne : Ys[j] ≠ .empty) :
    dig big j (big + weight * (v : Ordinal.{0}) + pack (Ys.map ord).reverse) = ord Ys[j] := by
  have hbig : ∀ x ∈ Ys.map ord, x < big := fun x hx => by
    obtain ⟨Y, _, rfl⟩ := List.mem_map.1 hx; exact ord_lt_big Y
  have hdig_p : dig big j (pack (Ys.map ord).reverse) = ord Ys[j] := by
    have h := dig_pack_getElem hbig (j := j) (by simpa using hj)
    rw [List.getElem_map] at h; exact h
  cases v with
  | succ q => rw [big_add_weight_mul_succ q, dig_W_mul_add, hdig_p]
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero]
    set p := pack (Ys.map ord).reverse
    by_cases hp2 : big ^ 2 ≤ p
    · have h12 : big < big ^ 2 := by
        simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
      rw [(pow_principal goodOmega_omegaOne 2).add_eq_right_of_le h12 hp2, hdig_p]
    · push Not at hp2
      set c1 := p / big; set c0 := p % big
      have hc0 : c0 < big := mod_lt p (Omega_pos goodOmega_omegaOne).ne'
      have hc1 : c1 < big := (lt_mul_iff_div_lt (Omega_pos goodOmega_omegaOne).ne').1
        (by simpa only [pow_two] using hp2)
      have hc1' : 1 + c1 < big :=
        eps_principal goodOmega_omegaOne.opow_eq (one_lt_Omega goodOmega_omegaOne) hc1
      have hv : p = big * c1 + c0 := (div_add_mod p big).symm
      have hv' : big + p = big * (1 + c1) + c0 := by rw [hv, ← add_assoc, mul_add, mul_one]
      match j with
      | 0 =>
        have hd0 : dig big 0 (big + p) = dig big 0 p := by
          rw [hv', hv, dig_zero, dig_zero, mul_add_mod_self, mul_add_mod_self]
        rw [hd0, hdig_p]
      | 1 =>
        have hd1_p : dig big 1 p = c1 := by
          rw [hv]; simpa only [pow_one] using dig_top goodOmega_omegaOne (k := 1) hc1
            (by simpa only [pow_one] using hc0)
        have hd1_bp : dig big 1 (big + p) = 1 + c1 := by
          rw [hv']; simpa only [pow_one] using dig_top goodOmega_omegaOne (k := 1) hc1'
            (by simpa only [pow_one] using hc0)
        rw [hd1_bp, ← hd1_p, hdig_p]
        exact Ordinal.one_add_of_omega0_le (omega_le_ord (hWF _ (List.getElem_mem hj)) hne)
      | j' + 2 =>
        exfalso
        have hzero : dig big (j' + 2) p = 0 :=
          dig_eq_zero_of_lt goodOmega_omegaOne
            (hp2.trans_le (pow_le_pow' goodOmega_omegaOne (by omega : 2 ≤ j' + 2)))
        rw [hdig_p] at hzero
        exact ord_ne_zero_of_ne (hWF _ (List.getElem_mem hj)) hne hzero

theorem norm_ord_lt_sum {A B : QO} (h : WF (.sum A B)) :
    norm (ord A) < norm (ord (.sum A B)) ∧ norm (ord B) < norm (ord (.sum A B)) := by
  rw [WF] at h; rcases h with ⟨hA, hB, hAne, hBne⟩
  rw [ord, norm_nadd_eq (ord_ne_zero_of_ne hA hAne) (ord_ne_zero_of_ne hB hBne)]
  have := norm_pos (ord A); have := norm_pos (ord B); exact ⟨by omega, by omega⟩

theorem norm_ord_lt_prod {A B : QO} (h : WF (.prod A B)) (hAne : A ≠ .empty) (hBne : B ≠ .empty) :
    norm (ord A) < norm (ord (.prod A B)) ∧ norm (ord B) < norm (ord (.prod A B)) := by
  rw [WF] at h; rcases h with ⟨hA, hB⟩
  have hsum_big : nadd (ord A) (ord B) < big :=
    (nadd_lt_fix top_epsilon (ord_lt_top A) (ord_lt_top B)).trans top_lt_big
  have hξ_ep : big + nadd (ord A) (ord B) < endpoint := big_add_lt_endpoint hsum_big
  have hξ_w : big + nadd (ord A) (ord B) < weight := by
    have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
    exact weight_principal hbw (hsum_big.trans hbw)
  have hdig := norm_collapse_digit hξ_ep (by simpa [ord] using ord_lt_top (.prod A B)) 0
  rw [dig_add_small_zero (dvd_refl big) hsum_big] at hdig
  have hlt : norm (nadd (ord A) (ord B)) < norm (ord (.prod A B)) := by
    rw [ord]; exact hdig.resolve_right fun hc => hξ_w.not_ge hc.2
  rw [norm_nadd_eq (ord_ne_zero_of_ne hA hAne) (ord_ne_zero_of_ne hB hBne)] at hlt
  have := norm_pos (ord A); have := norm_pos (ord B); exact ⟨by omega, by omega⟩

theorem norm_ord_lt_word {A : QO} (hA : WF A) : norm (ord A) < norm (ord (.word A)) := by
  by_cases hAne : A = .empty
  · subst hAne; rw [ord, ord, oT, norm_zero]
    exact norm_collapse_ge_two (oT_arg_lt 0 fun x hx => by
      simp only [List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Omega_pos goodOmega_omegaOne
      · rw [ord]; exact Omega_pos goodOmega_omegaOne)
      (by simpa [ord, oT] using ord_lt_top (.word .empty))
  · have hdig := dig_oT_getElem (v := 0) (Ys := [.empty, A])
      (fun Y hY => by simp at hY; rcases hY with rfl | rfl <;> [rw [WF]; exact hA]; trivial)
      (j := 1) (by simp) hAne
    have hξ_ep : big + weight * (0 : ℕ) + pack ([.empty, A].map ord).reverse < endpoint :=
      oT_arg_lt 0 fun x hx => by
        simp only [List.mem_reverse, List.mem_map] at hx
        obtain ⟨Y, _, rfl⟩ := hx; exact ord_lt_big Y
    have hcd := norm_collapse_digit hξ_ep (by simpa [ord, oT] using ord_lt_top (.word A)) 1
    rw [hdig] at hcd
    simpa only [ord, oT, List.map_cons, List.map_nil, List.getElem_cons_succ, List.getElem_cons_zero] using
      hcd.resolve_right fun hc => ord_ne_one_of_ne hA hAne hc.1

theorem norm_ord_lt_tree_getD {v : ℕ} {Ys : List QO} (h : WF (.tree v Ys)) (j : ℕ) :
    norm (ord (Ys.getD j .empty)) < norm (ord (.tree v Ys)) := by
  rw [WF] at h
  have hξ_ep : big + weight * (v : Ordinal.{0}) + pack (Ys.map ord).reverse < endpoint :=
    oT_arg_lt v fun x hx => by
      obtain ⟨Y, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx); exact ord_lt_big Y
  have hξ_lt_top : collapse (big + weight * (v : Ordinal.{0}) + pack (Ys.map ord).reverse) < limitOrdinal :=
    by simpa [ord, oT] using ord_lt_top (.tree v Ys)
  by_cases hj : j < Ys.length
  · rw [List.getD_eq_getElem _ _ hj]
    by_cases hne : Ys[j] = .empty
    · rw [hne, ord, ord, oT, norm_zero]; exact norm_collapse_ge_two hξ_ep hξ_lt_top
    · have hdig := dig_oT_getElem (v := v) h.1 hj hne
      have hcd := norm_collapse_digit hξ_ep hξ_lt_top j
      rw [hdig] at hcd
      rw [ord, oT]
      exact hcd.resolve_right fun hc => ord_ne_one_of_ne (h.1 _ (List.getElem_mem hj)) hne hc.1
  · rw [List.getD_eq_default _ _ (not_lt.1 hj), ord, ord, oT, norm_zero]
    exact norm_collapse_ge_two hξ_ep hξ_lt_top

theorem length_le_norm_ord_tree {v : ℕ} {Ys : List QO} (h : WF (.tree v Ys)) :
    Ys.length ≤ norm (ord (.tree v Ys)) := by
  rw [WF] at h
  cases Ys with
  | nil => exact Nat.zero_le _
  | cons Y rest =>
    let Ys := Y :: rest
    have hne : Ys ≠ [] := List.cons_ne_nil Y rest
    let j := Ys.length - 1
    have hj : j < Ys.length := by simp [j, Ys]
    have hlast_ne : Ys[j] ≠ .empty := by
      have := h.2 hne; rwa [List.getLast_eq_getElem] at this
    have hξ_ep : big + weight * (v : Ordinal.{0}) + pack (Ys.map ord).reverse < endpoint :=
      oT_arg_lt v fun x hx => by
        obtain ⟨Z, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx); exact ord_lt_big Z
    have hdeg := norm_collapse_degree hξ_ep (by simpa [ord, oT] using ord_lt_top (.tree v Ys))
    have hdig := dig_oT_getElem (v := v) h.1 hj hlast_ne
    have hdig_ne : dig big j (big + weight * (v : Ordinal.{0}) + pack (Ys.map ord).reverse) ≠ 0 := by
      rw [hdig]; exact ord_ne_zero_of_ne (h.1 _ (List.getElem_mem hj)) hlast_ne
    by_contra! hgt
    have hgt' : norm (collapse (big + weight * (v : Ordinal.{0}) + pack (Ys.map ord).reverse)) < Ys.length := by
      simpa [ord, oT, Ys] using hgt
    have hle : norm (collapse (big + weight * (v : Ordinal.{0}) + pack (Ys.map ord).reverse)) ≤ j := by omega
    obtain ⟨q, r, hr, hξ_eq⟩ := exists_decomp goodOmega_omegaOne hξ_ep
    have hmod_eq : (big + weight * (v : Ordinal.{0}) + pack (Ys.map ord).reverse) % weight = r := by
      rw [hξ_eq, mul_add_mod_self, mod_eq_of_lt hr]
    have hr_lt : r < big ^ j := (hmod_eq ▸ hdeg).trans_le (pow_le_pow' goodOmega_omegaOne hle)
    have hdig0 : dig big j (big + weight * (v : Ordinal.{0}) + pack (Ys.map ord).reverse) = 0 := by
      rw [hξ_eq, dig_W_mul_add]
      exact dig_eq_zero_of_lt goodOmega_omegaOne hr_lt
    exact hdig_ne hdig0

/-! ## 4. Weight-nonincreasing residuals for all 5 QO constructors -/

/-- A weight-nonincreasing residual of `Q` at `z`. -/
structure Residual (Q : QO) (z : Val) where
  target : QO
  wf : WF target
  ord_lt : ord target < ord Q
  map : Val → Val
  mem : ∀ u, Mem Q u → ¬ le Q z u → Mem target (map u)
  wt_le : ∀ u, Mem Q u → ¬ le Q z u → (map u).wt ≤ u.wt
  reflect : ∀ u t, Mem Q u → ¬ le Q z u → Mem Q t → ¬ le Q z t →
    le target (map u) (map t) → le Q u t

/-! ### 4.1 Sum and product residuals -/

def residualSumLeft {A B : QO} (h : WF (.sum A B)) {a : Val} (rA : Residual A a) :
    Residual (.sum A B) (.inl a) where
  target := smartSum rA.target B
  wf := by rw [WF] at h; exact WF_smartSum rA.wf h.2.1
  ord_lt := by rw [ord_smartSum, ord]; exact nadd_lt_left rA.ord_lt
  map := fun u => match u with
    | .inl x => sInl B (rA.map x)
    | .inr y => sInr rA.target y
    | _ => u
  mem := fun u hu hnot => by
    cases u with
    | inl x => simp only [Mem] at hu; simp only [le] at hnot; exact Mem_sInl (rA.mem x hu hnot)
    | inr y => simp only [Mem] at hu; exact Mem_sInr hu
    | _ => simp [Mem] at hu
  wt_le := fun u hu hnot => by
    cases u with
    | inl x =>
      simp only [Mem] at hu; simp only [le] at hnot
      exact (wt_sInl B _).trans_le (rA.wt_le x hu hnot)
    | inr y => exact (wt_sInr rA.target y).le
    | _ => simp [Mem] at hu
  reflect := fun u t hu hnu ht hnt hle => by
    cases u with
    | inl x₁ =>
      cases t with
      | inl x₂ =>
        dsimp only at hle; simp only [Mem] at hu ht; simp only [le] at hnu hnt ⊢
        exact rA.reflect x₁ x₂ hu hnu ht hnt ((le_sInl_iff (rA.mem x₁ hu hnu)).1 hle)
      | inr y =>
        dsimp only at hle; simp only [Mem] at hu ht; simp only [le] at hnu
        exact absurd hle (not_le_sInl_sInr (rA.mem x₁ hu hnu) ht)
      | _ => simp [Mem] at ht
    | inr y₁ =>
      cases t with
      | inl x =>
        dsimp only at hle; simp only [Mem] at hu ht; simp only [le] at hnt
        exact absurd hle (not_le_sInr_sInl hu (rA.mem x ht hnt))
      | inr y₂ => dsimp only at hle; simp only [Mem] at hu ht; simp only [le]; exact (le_sInr_iff hu).1 hle
      | _ => simp [Mem] at ht
    | _ => simp [Mem] at hu

def residualSumRight {A B : QO} (h : WF (.sum A B)) {b : Val} (rB : Residual B b) :
    Residual (.sum A B) (.inr b) where
  target := smartSum A rB.target
  wf := by rw [WF] at h; exact WF_smartSum h.1 rB.wf
  ord_lt := by rw [ord_smartSum, ord]; exact nadd_lt_right rB.ord_lt
  map := fun u => match u with
    | .inl x => sInl rB.target x
    | .inr y => sInr A (rB.map y)
    | _ => u
  mem := fun u hu hnot => by
    cases u with
    | inl x => simp only [Mem] at hu; exact Mem_sInl hu
    | inr y => simp only [Mem] at hu; simp only [le] at hnot; exact Mem_sInr (rB.mem y hu hnot)
    | _ => simp [Mem] at hu
  wt_le := fun u hu hnot => by
    cases u with
    | inl x => exact (wt_sInl rB.target x).le
    | inr y =>
      simp only [Mem] at hu; simp only [le] at hnot
      exact (wt_sInr A _).trans_le (rB.wt_le y hu hnot)
    | _ => simp [Mem] at hu
  reflect := fun u t hu hnu ht hnt hle => by
    cases u with
    | inl x₁ =>
      cases t with
      | inl x₂ => dsimp only at hle; simp only [Mem] at hu ht; simp only [le]; exact (le_sInl_iff hu).1 hle
      | inr y =>
        dsimp only at hle; simp only [Mem] at hu ht; simp only [le] at hnt
        exact absurd hle (not_le_sInl_sInr hu (rB.mem y ht hnt))
      | _ => simp [Mem] at ht
    | inr y₁ =>
      cases t with
      | inl x =>
        dsimp only at hle; simp only [Mem] at hu ht; simp only [le] at hnu
        exact absurd hle (not_le_sInr_sInl (rB.mem y₁ hu hnu) ht)
      | inr y₂ =>
        dsimp only at hle; simp only [Mem] at hu ht; simp only [le] at hnu hnt ⊢
        exact rB.reflect y₁ y₂ hu hnu ht hnt ((le_sInr_iff (rB.mem y₁ hu hnu)).1 hle)
      | _ => simp [Mem] at ht
    | _ => simp [Mem] at hu

def residualProd {A B : QO} (h : WF (.prod A B)) {a b : Val}
    (rA : Residual A a) (rB : Residual B b) :
    Residual (.prod A B) (.pair a b) where
  target := smartSum (.prod rA.target B) (.prod A rB.target)
  wf := by rw [WF] at h; exact WF_smartSum (by rw [WF]; exact ⟨rA.wf, h.2⟩) (by rw [WF]; exact ⟨h.1, rB.wf⟩)
  ord_lt := by
    rw [ord_smartSum]
    have hsum_lt := nadd_lt_fix top_epsilon (ord_lt_top A) (ord_lt_top B)
    have hep : ω ^ ord (.prod A B) = ord (.prod A B) := by rw [ord]; exact checkpoint_eps hsum_lt
    have h1 : ord (.prod rA.target B) < ord (.prod A B) := by
      rw [ord, ord]; exact checkpoint_strictMono (nadd_lt_left rA.ord_lt) hsum_lt
    have h2 : ord (.prod A rB.target) < ord (.prod A B) := by
      rw [ord, ord]; exact checkpoint_strictMono (nadd_lt_right rB.ord_lt) hsum_lt
    exact nadd_lt_fix hep h1 h2
  map := fun u => match u with
    | .pair x y =>
        if le A a x then sInr (.prod rA.target B) (.pair x (rB.map y))
        else sInl (.prod A rB.target) (.pair (rA.map x) y)
    | _ => u
  mem := fun u hu hnot => by
    cases u with
    | pair x y =>
      rw [Mem] at hu; rw [le] at hnot; dsimp only
      split_ifs with hx
      · exact Mem_sInr (by rw [Mem]; exact ⟨hu.1, rB.mem y hu.2 fun hy => hnot ⟨hx, hy⟩⟩)
      · exact Mem_sInl (by rw [Mem]; exact ⟨rA.mem x hu.1 hx, hu.2⟩)
    | _ => simp [Mem] at hu
  wt_le := fun u hu hnot => by
    cases u with
    | pair x y =>
      rw [Mem] at hu; rw [le] at hnot; dsimp only
      split_ifs with hx
      · rw [wt_sInr, Val.wt, Val.wt]; have := rB.wt_le y hu.2 fun hy => hnot ⟨hx, hy⟩; omega
      · rw [wt_sInl, Val.wt, Val.wt]; have := rA.wt_le x hu.1 hx; omega
    | _ => simp [Mem] at hu
  reflect := fun u t hu hnu ht hnt hle => by
    cases u with
    | pair x₁ y₁ =>
      cases t with
      | pair x₂ y₂ =>
        rw [Mem] at hu ht; rw [le] at hnu hnt ⊢; dsimp only at hle
        split_ifs at hle with h1 h2 h2
        · have hm : Mem (.prod A rB.target) (.pair x₁ (rB.map y₁)) := by
            rw [Mem]; exact ⟨hu.1, rB.mem y₁ hu.2 fun hy => hnu ⟨h1, hy⟩⟩
          have hpair := (le_sInr_iff hm).1 hle; rw [le] at hpair
          exact ⟨hpair.1, rB.reflect y₁ y₂ hu.2 (fun hy => hnu ⟨h1, hy⟩) ht.2 (fun hy => hnt ⟨h2, hy⟩) hpair.2⟩
        · exact absurd hle (not_le_sInr_sInl
            (by rw [Mem]; exact ⟨hu.1, rB.mem y₁ hu.2 fun hy => hnu ⟨h1, hy⟩⟩)
            (by rw [Mem]; exact ⟨rA.mem x₂ ht.1 h2, ht.2⟩))
        · exact absurd hle (not_le_sInl_sInr
            (by rw [Mem]; exact ⟨rA.mem x₁ hu.1 h1, hu.2⟩)
            (by rw [Mem]; exact ⟨ht.1, rB.mem y₂ ht.2 fun hy => hnt ⟨h2, hy⟩⟩))
        · have hm : Mem (.prod rA.target B) (.pair (rA.map x₁) y₁) := by
            rw [Mem]; exact ⟨rA.mem x₁ hu.1 h1, hu.2⟩
          have hpair := (le_sInl_iff hm).1 hle; rw [le] at hpair
          exact ⟨rA.reflect x₁ x₂ hu.1 h1 ht.1 h2 hpair.1, hpair.2⟩
      | _ => simp [Mem] at ht
    | _ => simp [Mem] at hu

/-! ### 4.2 Word (Higman) residual -/

def residualWordNil (A : QO) (hA : WF A) : Residual (.word A) (.word []) where
  target := .empty
  wf := by rw [WF]; trivial
  ord_lt := by rw [ord]; exact ord_pos_of_ne (by rw [WF]; exact hA) (by simp)
  map := id
  mem := fun u hu hnot => by
    cases u with
    | word w => rw [le] at hnot; exact absurd (Hig.nil_left w) hnot
    | _ => simp [Mem] at hu
  wt_le := fun _ _ _ => le_rfl
  reflect := fun u _ hu hnot => by
    cases u with
    | word w => rw [le] at hnot; exact absurd (Hig.nil_left w) hnot
    | _ => simp [Mem] at hu

def residualWordCons {A : QO} (hA : WF A) {a : Val} (ha : Mem A a) {zs : List Val}
    (rA : Residual A a) (rZ : Residual (.word A) (.word zs)) :
    Residual (.word A) (.word (a :: zs)) where
  target := smartSum (.word rA.target) (.prod (.word rA.target) (.prod A rZ.target))
  wf := WF_smartSum (by rw [WF]; exact rA.wf)
    (by rw [WF]; exact ⟨by rw [WF]; exact rA.wf, by rw [WF]; exact ⟨hA, rZ.wf⟩⟩)
  ord_lt := by
    rw [ord_smartSum]
    have hbig : ∀ x ∈ ([0, ord A] : List Ordinal.{0}), x < big := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl; exact Omega_pos goodOmega_omegaOne; exact ord_lt_big A
    have hep : ω ^ ord (.word A) = ord (.word A) := by rw [ord]; exact oT_eps 0 hbig
    have hhi : 0 < 0 ∨ ∃ x ∈ ([0, ord A] : List Ordinal.{0}).drop 1, x ≠ 0 :=
      Or.inr ⟨ord A, by simp, ord_ne_zero_of_ne hA (ne_empty_of_mem ha)⟩
    have hA_lt : ord A < oT 0 [0, ord A] := lt_oT hbig (by simp)
    have hep' : ω ^ oT 0 [0, ord A] = oT 0 [0, ord A] := oT_eps 0 hbig
    have hW'_lt : ord (.word rA.target) < oT 0 [0, ord A] := by
      have hmid := oT_lt_mid 0 (A := [0]) (A' := [0]) (B := []) (a' := ord rA.target) (a := ord A)
        rfl (by simpa using hbig) rA.ord_lt (fun x hx => by
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact eps_pos hep'
          · exact rA.ord_lt.trans hA_lt)
      simpa [ord] using hmid
    have hZ_lt : ord rZ.target < oT 0 [0, ord A] := by simpa [ord] using rZ.ord_lt
    have hprod1 : ord (.prod A rZ.target) < oT 0 [0, ord A] := by
      rw [ord]; exact collapse_big_add_lt_oT hbig hhi (nadd_lt_fix hep' hA_lt hZ_lt)
    have hprod2 : ord (.prod (.word rA.target) (.prod A rZ.target)) < oT 0 [0, ord A] := by
      rw [ord]; exact collapse_big_add_lt_oT hbig hhi (nadd_lt_fix hep' hW'_lt hprod1)
    conv_rhs => rw [ord]
    exact nadd_lt_fix hep' hW'_lt hprod2
  map := fun u => match u with
    | .word w =>
        match splitFirst (le A a) w with
        | .inl _ => sInl (.prod (.word rA.target) (.prod A rZ.target)) (.word (w.map rA.map))
        | .inr ⟨⟨u', b, v⟩, _, _, _⟩ =>
            sInr (.word rA.target) (.pair (.word (u'.map rA.map)) (.pair b (rZ.map (.word v))))
    | _ => u
  mem := fun u hu hnot => by
    cases u with
    | word w =>
      rw [Mem] at hu; rw [le] at hnot; dsimp only
      cases hs : splitFirst (le A a) w with
      | inl hall =>
        refine Mem_sInl (by rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact rA.mem x (hu x hx) (hall x hx))
      | inr p =>
        rcases p with ⟨⟨u', b, v⟩, heq, hu', hb⟩
        have hv_not : ¬ le (.word A) (.word zs) (.word v) := fun hv => by
          rw [le] at hv; exact hnot (Hig.cons_left_iff.2 ⟨u', b, v, heq, hb, hv⟩)
        have hmem_u' : ∀ x ∈ u', Mem A x := fun x hx => hu x (heq ▸ List.mem_append_left _ hx)
        have hmem_b : Mem A b := hu b (heq ▸ by simp)
        have hmem_v : Mem (.word A) (.word v) := by
          rw [Mem]; exact fun x hx => hu x (heq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        refine Mem_sInr (by
          rw [Mem]; refine ⟨?_, ?_⟩
          · rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
            exact rA.mem x (hmem_u' x hx) (hu' x hx)
          · rw [Mem]; exact ⟨hmem_b, rZ.mem (.word v) hmem_v hv_not⟩)
    | _ => simp [Mem] at hu
  wt_le := fun u hu hnot => by
    cases u with
    | word w =>
      rw [Mem] at hu; rw [le] at hnot; dsimp only
      cases hs : splitFirst (le A a) w with
      | inl hall =>
        rw [wt_sInl, Val.wt, Val.wt]
        have := Val.wtL_map_le rA.map fun x hx => rA.wt_le x (hu x hx) (hall x hx)
        omega
      | inr p =>
        rcases p with ⟨⟨u', b, v⟩, heq, hu', hb⟩
        dsimp only at heq hu' hb
        rw [wt_sInr, Val.wt, Val.wt, Val.wt, Val.wt]
        have hmem_u' : ∀ x ∈ u', Mem A x := fun x hx => hu x (heq ▸ List.mem_append_left _ hx)
        have hmem_v : Mem (.word A) (.word v) := by
          rw [Mem]; exact fun x hx => hu x (heq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        have hv_not : ¬ le (.word A) (.word zs) (.word v) := fun hv => by
          rw [le] at hv; exact hnot (Hig.cons_left_iff.2 ⟨u', b, v, heq, hb, hv⟩)
        have h1 := Val.wtL_map_le rA.map fun x hx => rA.wt_le x (hmem_u' x hx) (hu' x hx)
        have h2 := rZ.wt_le (.word v) hmem_v hv_not
        rw [Val.wt] at h2
        rw [heq, Val.wtL_append, Val.wtL]
        omega
    | _ => simp [Mem] at hu
  reflect := fun u t hu hnu ht hnt hle => by
    cases u with
    | word w₁ =>
      cases t with
      | word w₂ =>
        rw [Mem] at hu ht; rw [le] at hnu hnt ⊢; dsimp only at hle
        cases hs₁ : splitFirst (le A a) w₁ <;> cases hs₂ : splitFirst (le A a) w₂
        · rename_i h₁ h₂
          rw [hs₁, hs₂] at hle
          have hm : Mem (.word rA.target) (.word (w₁.map rA.map)) := by
            rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
            exact rA.mem x (hu x hx) (h₁ x hx)
          have hl := (le_sInl_iff hm).1 hle; rw [le] at hl
          exact Hig.map_reflect (P₁ := fun x => Mem A x ∧ ¬ le A a x)
            (P₂ := fun y => Mem A y ∧ ¬ le A a y) rA.map
            (fun x y hx hy hxy => rA.reflect x y hx.1 hx.2 hy.1 hy.2 hxy)
            (fun x hx => ⟨hu x hx, h₁ x hx⟩) (fun y hy => ⟨ht y hy, h₂ y hy⟩) hl
        · rename_i h₁ p₂; rcases p₂ with ⟨⟨u₂, b₂, v₂⟩, heq₂, hu₂, hb₂⟩
          rw [hs₁, hs₂] at hle
          have hm₁ : Mem (.word rA.target) (.word (w₁.map rA.map)) := by
            rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
            exact rA.mem x (hu x hx) (h₁ x hx)
          have hm₂ : Mem (.prod (.word rA.target) (.prod A rZ.target))
              (.pair (.word (u₂.map rA.map)) (.pair b₂ (rZ.map (.word v₂)))) := by
            rw [Mem]; refine ⟨by rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact rA.mem x (ht x (heq₂ ▸ List.mem_append_left _ hx)) (hu₂ x hx), ?_⟩
            rw [Mem]; exact ⟨ht b₂ (heq₂ ▸ by simp), rZ.mem (.word v₂)
              (by rw [Mem]; exact fun x hx => ht x (heq₂ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
              (fun hv => by rw [le] at hv; exact hnt (Hig.cons_left_iff.2 ⟨u₂, b₂, v₂, heq₂, hb₂, hv⟩))⟩
          exact absurd hle (not_le_sInl_sInr hm₁ hm₂)
        · rename_i p₁ h₂; rcases p₁ with ⟨⟨u₁, b₁, v₁⟩, heq₁, hu₁, hb₁⟩
          rw [hs₁, hs₂] at hle
          have hm₁ : Mem (.prod (.word rA.target) (.prod A rZ.target))
              (.pair (.word (u₁.map rA.map)) (.pair b₁ (rZ.map (.word v₁)))) := by
            rw [Mem]; refine ⟨by rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact rA.mem x (hu x (heq₁ ▸ List.mem_append_left _ hx)) (hu₁ x hx), ?_⟩
            rw [Mem]; exact ⟨hu b₁ (heq₁ ▸ by simp), rZ.mem (.word v₁)
              (by rw [Mem]; exact fun x hx => hu x (heq₁ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
              (fun hv => by rw [le] at hv; exact hnu (Hig.cons_left_iff.2 ⟨u₁, b₁, v₁, heq₁, hb₁, hv⟩))⟩
          have hm₂ : Mem (.word rA.target) (.word (w₂.map rA.map)) := by
            rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
            exact rA.mem x (ht x hx) (h₂ x hx)
          exact absurd hle (not_le_sInr_sInl hm₁ hm₂)
        · rename_i p₁ p₂
          rcases p₁ with ⟨⟨u₁, b₁, v₁⟩, heq₁, hu₁, hb₁⟩
          rcases p₂ with ⟨⟨u₂, b₂, v₂⟩, heq₂, hu₂, hb₂⟩
          rw [hs₁, hs₂] at hle
          have hmv₁ : Mem (.word A) (.word v₁) := by
            rw [Mem]; exact fun x hx => hu x (heq₁ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
          have hmv₂ : Mem (.word A) (.word v₂) := by
            rw [Mem]; exact fun x hx => ht x (heq₂ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
          have hnv₁ : ¬ le (.word A) (.word zs) (.word v₁) := fun hv => by
            rw [le] at hv; exact hnu (Hig.cons_left_iff.2 ⟨u₁, b₁, v₁, heq₁, hb₁, hv⟩)
          have hnv₂ : ¬ le (.word A) (.word zs) (.word v₂) := fun hv => by
            rw [le] at hv; exact hnt (Hig.cons_left_iff.2 ⟨u₂, b₂, v₂, heq₂, hb₂, hv⟩)
          have hm₁ : Mem (.prod (.word rA.target) (.prod A rZ.target))
              (.pair (.word (u₁.map rA.map)) (.pair b₁ (rZ.map (.word v₁)))) := by
            rw [Mem]; refine ⟨by rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact rA.mem x (hu x (heq₁ ▸ List.mem_append_left _ hx)) (hu₁ x hx), ?_⟩
            rw [Mem]; exact ⟨hu b₁ (heq₁ ▸ by simp), rZ.mem (.word v₁) hmv₁ hnv₁⟩
          have hp := (le_sInr_iff hm₁).1 hle
          rw [le, le, le] at hp
          obtain ⟨hlu, hlb, hlv⟩ := hp
          have hu_hig : Hig (le A) u₁ u₂ :=
            Hig.map_reflect (P₁ := fun x => Mem A x ∧ ¬ le A a x)
              (P₂ := fun y => Mem A y ∧ ¬ le A a y) rA.map
              (fun x y hx hy hxy => rA.reflect x y hx.1 hx.2 hy.1 hy.2 hxy)
              (fun x hx => ⟨hu x (heq₁ ▸ List.mem_append_left _ hx), hu₁ x hx⟩)
              (fun y hy => ⟨ht y (heq₂ ▸ List.mem_append_left _ hy), hu₂ y hy⟩) hlu
          have hv_hig : Hig (le A) v₁ v₂ := by
            have := rZ.reflect (.word v₁) (.word v₂) hmv₁ hnv₁ hmv₂ hnv₂ hlv
            rwa [le] at this
          rw [heq₁, heq₂]
          exact hu_hig.append (.cons hlb hv_hig)
      | _ => simp [Mem] at ht
    | _ => simp [Mem] at hu

/-! ### 4.3 Unified fixed-arity tree residual -/

private theorem attach_map_const {α β : Type} (l : List α) (f : α → β) :
    (l.attach.map fun x => f x.1) = l.map f := by
  simp

/-- Recursive map for `fix j f cs` (handles both `j = 0` and `j = m + 1` uniformly). -/
def fixMap (Ys : List QO) (j : ℕ) (f : Val) (cs : List Val)
    (eF : Val → Val) (eC : ℕ → Val → Val) (Zs : List QO) : Val → Val
  | .var b ds => .var b (ds.map (fixMap Ys j f cs eF eC Zs))
  | .fix k g ds =>
      if k = j then
        if le (Ys.getD j .empty) f g then
          match j with
          | 0 => .fix 0 g ds
          | m + 1 =>
              if hex : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds.length),
                  ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds.getD i (.var 0 [])) then
                let i := Classical.choose hex
                .fix m (sInr (Ys.getD m .empty)
                    (.pair g (sumLIn i Zs (eC i (ds.getD i (.var 0 []))))))
                  ((ds.eraseIdx i).attach.map fun x => fixMap Ys (m + 1) f cs eF eC Zs x.1)
              else .fix k g ds
        else .fix j (eF g) (ds.map (fixMap Ys j f cs eF eC Zs))
      else
        match j with
        | 0 => .fix k g (ds.map (fixMap Ys 0 f cs eF eC Zs))
        | m + 1 =>
            if k = m then
              .fix m (sInl (.prod (Ys.getD (m + 1) .empty) (sumL Zs)) g)
                (ds.map (fixMap Ys (m + 1) f cs eF eC Zs))
            else .fix k g (ds.map (fixMap Ys (m + 1) f cs eF eC Zs))
  | u => u
termination_by u => sizeOf u
decreasing_by
  all_goals simp_wf
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem (List.mem_of_mem_eraseIdx x.2)) (by omega)
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)

private theorem fixMap_fix (Ys : List QO) (j : ℕ) (f : Val) (cs : List Val)
    (eF : Val → Val) (eC : ℕ → Val → Val) (Zs : List QO) (k : ℕ) (g : Val) (ds : List Val) :
    fixMap Ys j f cs eF eC Zs (.fix k g ds) =
      if k = j then
        if le (Ys.getD j .empty) f g then
          match j with
          | 0 => .fix 0 g ds
          | m + 1 =>
              if hex : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds.length),
                  ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds.getD i (.var 0 [])) then
                let i := Classical.choose hex
                .fix m (sInr (Ys.getD m .empty)
                    (.pair g (sumLIn i Zs (eC i (ds.getD i (.var 0 []))))))
                  ((ds.eraseIdx i).map (fixMap Ys (m + 1) f cs eF eC Zs))
              else .fix k g ds
        else .fix j (eF g) (ds.map (fixMap Ys j f cs eF eC Zs))
      else
        match j with
        | 0 => .fix k g (ds.map (fixMap Ys 0 f cs eF eC Zs))
        | m + 1 =>
            if k = m then
              .fix m (sInl (.prod (Ys.getD (m + 1) .empty) (sumL Zs)) g)
                (ds.map (fixMap Ys (m + 1) f cs eF eC Zs))
            else .fix k g (ds.map (fixMap Ys (m + 1) f cs eF eC Zs)) := by
  conv_lhs => unfold fixMap
  dsimp only
  by_cases hkj : k = j <;> simp only [hkj, ↓reduceIte]
  by_cases hfg : le (Ys.getD j .empty) f g <;> simp only [hfg, ↓reduceIte]
  cases j with
  | zero => rfl
  | succ m =>
    by_cases hex : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds.length),
        ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds.getD i (.var 0 []))
    · simp only [hex, ↓reduceDIte]
      congr 1
      exact attach_map_const (ds.eraseIdx (Classical.choose hex)) (fixMap Ys (m + 1) f cs eF eC Zs)
    · simp only [hex, ↓reduceDIte]

/-- Updated arity list for a fixed-arity residual at `fix j f cs`. -/
def fixRawYs (Ys : List QO) (j : ℕ) (Y' : QO) (Zs : List QO) : List QO :=
  match j with
  | 0 => Ys.set 0 Y'
  | m + 1 => (Ys.set (m + 1) Y').set m (smartSum (Ys.getD m .empty) (.prod (Ys.getD (m + 1) .empty) (sumL Zs)))

private theorem fixRawYs_length (Ys : List QO) (j : ℕ) (Y' : QO) (Zs : List QO) :
    (fixRawYs Ys j Y' Zs).length = Ys.length := by cases j <;> simp [fixRawYs]

private theorem fixRawYs_getD_eq {Ys : List QO} {j : ℕ} (hj : j < Ys.length) (Y' : QO) (Zs : List QO) :
    (fixRawYs Ys j Y' Zs).getD j .empty = Y' := by
  cases j with
  | zero => rw [fixRawYs, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_set_self]
  | succ m =>
    rw [fixRawYs, List.getD_eq_getElem _ _ (by simpa using hj),
      List.getElem_set_ne (by omega), List.getElem_set_self]

private theorem fixRawYs_getD_pred {Ys : List QO} {m : ℕ} (hj : m + 1 < Ys.length) (Y' : QO) (Zs : List QO) :
    (fixRawYs Ys (m + 1) Y' Zs).getD m .empty =
      smartSum (Ys.getD m .empty) (.prod (Ys.getD (m + 1) .empty) (sumL Zs)) := by
  rw [fixRawYs, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_self]

private theorem fixRawYs_getD_other (Ys : List QO) (j : ℕ) (Y' : QO) (Zs : List QO)
    {k : ℕ} (hk1 : k ≠ j) (hk2 : ∀ m, j = m + 1 → k ≠ m) :
    (fixRawYs Ys j Y' Zs).getD k .empty = Ys.getD k .empty := by
  cases j with
  | zero =>
    by_cases hk : k < Ys.length
    · rw [fixRawYs, List.getD_eq_getElem _ _ (by simpa using hk),
        List.getElem_set_ne (Ne.symm hk1), List.getD_eq_getElem _ _ hk]
    · rw [fixRawYs, List.getD_eq_default _ _ (by simp; omega),
        List.getD_eq_default _ _ (not_lt.1 hk)]
  | succ m =>
    have hkm := hk2 m rfl
    by_cases hk : k < Ys.length
    · rw [fixRawYs, List.getD_eq_getElem _ _ (by simpa using hk),
        List.getElem_set_ne (Ne.symm hkm), List.getElem_set_ne (Ne.symm hk1),
        List.getD_eq_getElem _ _ hk]
    · rw [fixRawYs, List.getD_eq_default _ _ (by simp; omega),
        List.getD_eq_default _ _ (not_lt.1 hk)]

private theorem not_le_child_of_not_le_var {v : ℕ} {Ys : List QO} {z : Val} {b : ℕ} {ds : List Val}
    (h : ¬ le (.tree v Ys) z (.var b ds)) {d : Val} (hd : d ∈ ds) : ¬ le (.tree v Ys) z d :=
  fun hle => h (le_tree_iff.2 (TLe_var_iff.2 (Or.inl ⟨d, hd, le_tree_iff.1 hle⟩)))

private theorem not_le_child_of_not_le_fix {v : ℕ} {Ys : List QO} {z : Val} {k : ℕ} {g : Val}
    {ds : List Val} (h : ¬ le (.tree v Ys) z (.fix k g ds)) {d : Val} (hd : d ∈ ds) :
    ¬ le (.tree v Ys) z d :=
  fun hle => h (le_tree_iff.2 (TLe_fix_iff.2 (Or.inl ⟨d, hd, le_tree_iff.1 hle⟩)))

private theorem le_tree_v_indep {v₁ v₂ : ℕ} {Ys : List QO} {u t : Val} :
    le (.tree v₁ Ys) u t ↔ le (.tree v₂ Ys) u t := by rw [le_tree_iff, le_tree_iff]

def residualFix {v : ℕ} {Ys : List QO} (hWF : WF (.tree v Ys)) {j : ℕ} {f : Val} {cs : List Val}
    (hz : Mem (.tree v Ys) (.fix j f cs))
    (rF : Residual (Ys.getD j .empty) f)
    (rC : ∀ i (hi : i < cs.length), Residual (.tree v Ys) cs[i]) :
    Residual (.tree v Ys) (.fix j f cs) := by
  have hz' := hz; rw [Mem] at hz'; rcases hz' with ⟨hj_len, hf_mem, hcs_len, hcs_mem⟩
  let Zs : List QO := List.ofFn fun i : Fin cs.length => (rC i.val i.isLt).target
  let eC : ℕ → Val → Val := fun i u => if hi : i < cs.length then (rC i hi).map u else u
  let raw := fixRawYs Ys j rF.target Zs
  let F := fixMap Ys j f cs rF.map eC Zs
  have hZs_len : Zs.length = cs.length := by simp [Zs]
  have hWF_Zs : ∀ Z ∈ Zs, WF Z := fun Z hZ => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hZ
    simp only [Zs, List.getElem_ofFn]; exact (rC i (by simpa [Zs] using hi)).wf
  have hmem_raw : ∀ u, Mem (.tree v Ys) u → ¬ le (.tree v Ys) (.fix j f cs) u →
      Mem (.tree v raw) (F u) := by
    intro u
    induction hn : sizeOf u using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      intro hu hnot
      cases u with
      | var b ds =>
        rw [Mem] at hu; rcases hu with ⟨hb, hds⟩
        rw [show F (.var b ds) = .var b (ds.map F) from by simp [F, fixMap], Mem]
        refine ⟨hb, fun d' hd' => ?_⟩
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
        exact ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.var.sizeOf_spec] at hn; omega)
          d rfl (hds d hd) (not_le_child_of_not_le_var hnot hd)
      | fix k g ds =>
        rw [Mem] at hu; rcases hu with ⟨hk_len, hg_mem, hds_len, hds⟩
        have hch : ∀ d ∈ ds, Mem (.tree v raw) (F d) := fun d hd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.fix.sizeOf_spec] at hn; omega)
            d rfl (hds d hd) (not_le_child_of_not_le_fix hnot hd)
        dsimp only [F]; rw [fixMap_fix]
        by_cases hkj : k = j
        · simp only [hkj, ↓reduceIte]
          rcases hkj with rfl
          by_cases hfg : le (Ys.getD k .empty) f g
          · simp only [hfg, ↓reduceIte]
            cases k with
            | zero =>
              exfalso; apply hnot; rw [le_tree_iff, TLe_fix_iff]; right
              refine ⟨f, cs, rfl, hfg, ?_⟩
              rw [List.eq_nil_of_length_eq_zero hcs_len,
                List.eq_nil_of_length_eq_zero hds_len]; exact .nil
            | succ m =>
              have hex : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds.length),
                  ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds.getD i (.var 0 [])) := by
                by_contra hall; push Not at hall
                apply hnot; rw [le_tree_iff, TLe_fix_iff]; right
                refine ⟨f, cs, rfl, hfg, forall₂_of_getElem (by omega) fun i hi1 hi2 => ?_⟩
                have h0 := hall i hi1 hi2
                rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at h0
                exact le_tree_iff.1 h0
              simp only [hex, ↓reduceDIte]; rw [Mem]
              set i := Classical.choose hex
              obtain ⟨hi1, hi2, hi3⟩ := Classical.choose_spec hex
              rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at hi3
              have hni : ¬ le (.tree v Ys) cs[i] ds[i] := fun h => hi3 (le_tree_v_indep.1 h)
              refine ⟨by rw [fixRawYs_length]; omega, ?_, by simp [List.length_eraseIdx]; split_ifs <;> omega, ?_⟩
              · rw [fixRawYs_getD_pred hj_len]
                refine Mem_sInr (by
                  rw [Mem]; refine ⟨hg_mem, ?_⟩
                  have hZi : Zs[i]'(by omega) = (rC i hi1).target := by simp [Zs]
                  have hm_ci : Mem (Zs[i]'(by omega)) (eC i (ds.getD i (.var 0 []))) := by
                    rw [hZi]; dsimp only [eC]; split_ifs
                    · rw [List.getD_eq_getElem _ _ hi2]
                      exact (rC i hi1).mem ds[i] (hds ds[i] (List.getElem_mem hi2)) hni
                    · exact absurd hi1 ‹_›
                  exact Mem_sumLIn (by omega) hm_ci)
              · intro d' hd'
                obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
                exact hch d (List.mem_of_mem_eraseIdx hd)
          · simp only [hfg, ↓reduceIte]; rw [Mem]
            refine ⟨by rw [fixRawYs_length]; exact hk_len, ?_, by simp [hds_len], fun d' hd' => ?_⟩
            · rw [fixRawYs_getD_eq hj_len]; exact rF.mem g hg_mem hfg
            · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'; exact hch d hd
        · simp only [hkj, ↓reduceIte]
          cases j with
          | zero =>
            rw [Mem]
            refine ⟨by rw [fixRawYs_length]; exact hk_len, ?_, by simp [hds_len], fun d' hd' => ?_⟩
            · rw [fixRawYs_getD_other Ys 0 rF.target Zs hkj (fun _ h => by omega)]; exact hg_mem
            · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'; exact hch d hd
          | succ m =>
            by_cases hkm : k = m
            · simp only [hkm, ↓reduceIte]; rcases hkm with rfl; rw [Mem]
              refine ⟨by rw [fixRawYs_length]; exact hk_len, ?_, by simp [hds_len], fun d' hd' => ?_⟩
              · rw [fixRawYs_getD_pred hj_len]; exact Mem_sInl hg_mem
              · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'; exact hch d hd
            · simp only [hkm, ↓reduceIte]; rw [Mem]
              refine ⟨by rw [fixRawYs_length]; exact hk_len, ?_, by simp [hds_len], fun d' hd' => ?_⟩
              · rw [fixRawYs_getD_other Ys (m + 1) rF.target Zs hkj (fun m' hm' => by omega)]; exact hg_mem
              · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'; exact hch d hd
      | _ => simp [Mem] at hu
  have hwt : ∀ u, Mem (.tree v Ys) u → ¬ le (.tree v Ys) (.fix j f cs) u → (F u).wt ≤ u.wt := by
    intro u
    induction hn : sizeOf u using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      intro hu hnot
      cases u with
      | var b ds =>
        rw [Mem] at hu
        rw [show F (.var b ds) = .var b (ds.map F) from by simp [F, fixMap], Val.wt, Val.wt]
        have := Val.wtL_map_le F fun d hd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.var.sizeOf_spec] at hn; omega)
            d rfl (hu.2 d hd) (not_le_child_of_not_le_var hnot hd)
        omega
      | fix k g ds =>
        rw [Mem] at hu; rcases hu with ⟨_, hg_mem, hds_len, hds⟩
        have hch : ∀ d ∈ ds, (fixMap Ys j f cs rF.map eC Zs d).wt ≤ d.wt := fun d hd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.fix.sizeOf_spec] at hn; omega)
            d rfl (hds d hd) (not_le_child_of_not_le_fix hnot hd)
        dsimp only [F]; rw [fixMap_fix]
        by_cases hkj : k = j
        · simp only [hkj, ↓reduceIte]
          rcases hkj with rfl
          by_cases hfg : le (Ys.getD k .empty) f g
          · simp only [hfg, ↓reduceIte]
            cases k with
            | zero => exact le_rfl
            | succ m =>
              split_ifs with hex
              · set i := Classical.choose hex
                obtain ⟨hi1, hi2, hi3⟩ := Classical.choose_spec hex
                rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at hi3
                have hni : ¬ le (.tree v Ys) cs[i] ds[i] := fun h => hi3 (le_tree_v_indep.1 h)
                rw [Val.wt, Val.wt, wt_sInr, Val.wt, wt_sumLIn]
                have h1 : (eC i (ds.getD i (.var 0 []))).wt ≤ ds[i].wt := by
                  dsimp only [eC]; split_ifs
                  · rw [List.getD_eq_getElem _ _ hi2]
                    exact (rC i hi1).wt_le ds[i] (hds ds[i] (List.getElem_mem hi2)) hni
                  · exact absurd hi1 ‹_›
                have h2 := Val.wtS_map_le (cs := ds.eraseIdx i) (fixMap Ys (m + 1) f cs rF.map eC Zs)
                  fun d hd => hch d (List.mem_of_mem_eraseIdx hd)
                have h3 := Val.wtS_eraseIdx hi2
                dsimp only [i] at h1 h2 h3 ⊢
                omega
              · exact le_rfl
          · simp only [hfg, ↓reduceIte]
            rw [Val.wt, Val.wt]
            have h1 := rF.wt_le g hg_mem hfg
            have h2 := Val.wtS_map_le (fixMap Ys k f cs rF.map eC Zs) hch
            omega
        · simp only [hkj, ↓reduceIte]
          cases j with
          | zero => rw [Val.wt, Val.wt]; have := Val.wtS_map_le (fixMap Ys 0 f cs rF.map eC Zs) hch; omega
          | succ m =>
            by_cases hkm : k = m
            · simp only [hkm, ↓reduceIte]; rw [Val.wt, Val.wt, wt_sInl]
              have := Val.wtS_map_le (fixMap Ys (m + 1) f cs rF.map eC Zs) hch; omega
            · simp only [hkm, ↓reduceIte]; rw [Val.wt, Val.wt]
              have := Val.wtS_map_le (fixMap Ys (m + 1) f cs rF.map eC Zs) hch; omega
      | _ => simp [Mem] at hu
  have hrefl : ∀ t u, Mem (.tree v Ys) u → ¬ le (.tree v Ys) (.fix j f cs) u →
      Mem (.tree v Ys) t → ¬ le (.tree v Ys) (.fix j f cs) t →
      le (.tree v raw) (F u) (F t) → le (.tree v Ys) u t := by
    intro t
    induction hn : sizeOf t using Nat.strong_induction_on generalizing t with
    | ind n ih =>
      intro u hu hnu ht hnt hle
      cases t with
      | var b ds =>
        rw [Mem] at ht
        rw [show F (.var b ds) = .var b (ds.map F) from by simp [F, fixMap], le_tree_iff, TLe_var_iff] at hle
        rcases hle with ⟨d', hd', hsub⟩ | ⟨cs', huf, hlist⟩
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
          rw [le_tree_iff, TLe_var_iff]; left
          exact ⟨d, hd, le_tree_iff.1 (ih (sizeOf d)
            (by have := List.sizeOf_lt_of_mem hd; simp only [Val.var.sizeOf_spec] at hn; omega)
            d rfl u hu hnu (ht.2 d hd) (not_le_child_of_not_le_var hnt hd) (le_tree_iff.2 hsub))⟩
        · cases u with
          | var a us =>
            rw [Mem] at hu
            rw [show F (.var a us) = .var a (us.map F) from by simp [F, fixMap]] at huf
            injection huf with hab hcs; subst hab; subst hcs
            rw [le_tree_iff, TLe_var_iff]; right; refine ⟨us, rfl, ?_⟩
            exact Hig.map_reflect
              (P₁ := fun x => Mem (.tree v Ys) x ∧ ¬ le (.tree v Ys) (.fix j f cs) x)
              (P₂ := fun y => Mem (.tree v Ys) y ∧ ¬ le (.tree v Ys) (.fix j f cs) y ∧ sizeOf y < n)
              F (fun x y hx hy hxy => le_tree_iff.1 (ih (sizeOf y) hy.2.2 y rfl x hx.1 hx.2 hy.1 hy.2.1 (le_tree_iff.2 hxy)))
              (fun x hx => ⟨hu.2 x hx, not_le_child_of_not_le_var hnu hx⟩)
              (fun y hy => ⟨ht.2 y hy, not_le_child_of_not_le_var hnt hy,
                by have := List.sizeOf_lt_of_mem hy; simp only [Val.var.sizeOf_spec] at hn; omega⟩)
              hlist
          | fix ku gu us =>
            dsimp only [F] at huf; rw [fixMap_fix] at huf
            by_cases hku : ku = j <;> simp only [hku, ↓reduceIte] at huf
            · by_cases hfu : le (Ys.getD j .empty) f gu <;> simp only [hfu, ↓reduceIte] at huf
              · cases j with
                | zero => cases huf
                | succ m => split_ifs at huf
              · cases huf
            · cases j with
              | zero => cases huf
              | succ m => by_cases hkum : ku = m <;> simp only [hkum, ↓reduceIte] at huf <;> cases huf
          | _ => simp [Mem] at hu
      | fix k g ds =>
        rw [Mem] at ht; rcases ht with ⟨hk_len, hg_mem, hds_len, hds⟩
        have ih_ds : ∀ d ∈ ds, ∀ x, Mem (.tree v Ys) x → ¬ le (.tree v Ys) (.fix j f cs) x →
            le (.tree v raw) (F x) (F d) → le (.tree v Ys) x d := fun d hd x hx hnx hxd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.fix.sizeOf_spec] at hn; omega)
            d rfl x hx hnx (hds d hd) (not_le_child_of_not_le_fix hnt hd) hxd
        have hch_all : ∀ {xs ys : List Val}, (∀ x ∈ xs, Mem (.tree v Ys) x ∧ ¬ le (.tree v Ys) (.fix j f cs) x) →
            (∀ y ∈ ys, y ∈ ds) →
            List.Forall₂ (TLe (fun j => le (raw.getD j .empty))) (xs.map F) (ys.map F) →
            List.Forall₂ (TLe (fun j => le (Ys.getD j .empty))) xs ys := fun hxs hys hA =>
          forall₂_map_reflect
            (P₁ := fun x => Mem (.tree v Ys) x ∧ ¬ le (.tree v Ys) (.fix j f cs) x)
            (P₂ := fun y => y ∈ ds) F
            (fun x y hx hy hxy => le_tree_iff.1 (ih_ds y hy x hx.1 hx.2 (le_tree_iff.2 hxy)))
            hxs hys hA
        dsimp only [F] at hle; rw [fixMap_fix] at hle
        by_cases hkj : k = j
        · simp only [hkj, ↓reduceIte] at hle
          rcases hkj with rfl
          by_cases hfg : le (Ys.getD k .empty) f g
          · simp only [hfg, ↓reduceIte] at hle
            cases k with
            | zero =>
              exfalso; apply hnt; rw [le_tree_iff, TLe_fix_iff]; right
              refine ⟨f, cs, rfl, hfg, ?_⟩
              rw [List.eq_nil_of_length_eq_zero hcs_len, List.eq_nil_of_length_eq_zero hds_len]; exact .nil
            | succ m =>
              have hex_t : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds.length),
                  ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds.getD i (.var 0 [])) := by
                by_contra hall; push Not at hall
                apply hnt; rw [le_tree_iff, TLe_fix_iff]; right
                refine ⟨f, cs, rfl, hfg, forall₂_of_getElem (by omega) fun i hi1 hi2 => ?_⟩
                have h0 := hall i hi1 hi2
                rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at h0
                exact le_tree_iff.1 h0
              simp only [hex_t, ↓reduceDIte] at hle; rw [le_tree_iff, TLe_fix_iff] at hle
              set it := Classical.choose hex_t
              obtain ⟨hit1, hit2, hit3⟩ := Classical.choose_spec hex_t
              rw [List.getD_eq_getElem _ _ hit1, List.getD_eq_getElem _ _ hit2] at hit3
              rcases hle with ⟨d', hd', hsub⟩ | ⟨f', cs', huf, hlbl, hsub⟩
              · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
                have hd_ds := List.mem_of_mem_eraseIdx hd
                rw [le_tree_iff, TLe_fix_iff]; left
                exact ⟨d, hd_ds, le_tree_iff.1 (ih_ds d hd_ds u hu hnu (le_tree_iff.2 hsub))⟩
              · cases u with
                | var _ _ => simp [fixMap] at huf
                | fix ku gu us =>
                  rw [Mem] at hu; rcases hu with ⟨_, hgu_mem, hus_len, hus⟩
                  rw [fixMap_fix] at huf
                  by_cases hku : ku = m + 1 <;> simp only [hku, ↓reduceIte] at huf
                  · rcases hku with rfl
                    by_cases hfu : le (Ys.getD (m + 1) .empty) f gu <;> simp only [hfu, ↓reduceIte] at huf
                    · split_ifs at huf with hex_u
                      · injection huf with _ hf' hcs'; subst hf'; subst hcs'
                        rw [fixRawYs_getD_pred hj_len] at hlbl
                        set iu := Classical.choose hex_u
                        obtain ⟨hiu1, hiu2, hiu3⟩ := Classical.choose_spec hex_u
                        rw [List.getD_eq_getElem _ _ hiu1, List.getD_eq_getElem _ _ hiu2] at hiu3
                        have hm_eu : Mem (Zs[iu]'(by omega)) (eC iu (us.getD iu (.var 0 []))) := by
                          have hZiu : Zs[iu]'(by omega) = (rC iu hiu1).target := by simp [Zs]
                          rw [hZiu]; dsimp only [eC]; split_ifs
                          · rw [List.getD_eq_getElem _ _ hiu2]
                            exact (rC iu hiu1).mem us[iu] (hus _ (List.getElem_mem hiu2))
                              (fun h => hiu3 (le_tree_v_indep.1 h))
                          · exact absurd hiu1 ‹_›
                        have hm_et : Mem (Zs[it]'(by omega)) (eC it (ds.getD it (.var 0 []))) := by
                          have hZit : Zs[it]'(by omega) = (rC it hit1).target := by simp [Zs]
                          rw [hZit]; dsimp only [eC]; split_ifs
                          · rw [List.getD_eq_getElem _ _ hit2]
                            exact (rC it hit1).mem ds[it] (hds _ (List.getElem_mem hit2))
                              (fun h => hit3 (le_tree_v_indep.1 h))
                          · exact absurd hit1 ‹_›
                        have hmp : Mem (.prod (Ys.getD (m + 1) .empty) (sumL Zs))
                            (.pair gu (sumLIn iu Zs (eC iu (us.getD iu (.var 0 []))))) := by
                          rw [Mem]; exact ⟨hgu_mem, Mem_sumLIn (by omega) hm_eu⟩
                        have hpair := (le_sInr_iff hmp).1 hlbl; rw [le] at hpair
                        obtain ⟨hi_eq, hci_le⟩ := le_sumLIn (by omega) (by omega) hm_eu hm_et hpair.2
                        have hci : TLe (fun j => le (Ys.getD j .empty)) us[it] ds[it] := by
                          have hZiu : Zs[iu]'(by omega) = (rC iu hiu1).target := by simp [Zs]
                          have he1 : eC iu (us.getD iu (.var 0 [])) = (rC iu hiu1).map us[iu] := by
                            dsimp only [eC]; split_ifs with h
                            · rw [List.getD_eq_getElem _ _ hiu2]
                            · exact absurd hiu1 h
                          have he2 : eC it (ds.getD it (.var 0 [])) = (rC iu hiu1).map ds[it] := by
                            dsimp only [eC]; split_ifs with h
                            · rw [List.getD_eq_getElem _ _ hit2]
                              have hp : (⟨it, h⟩ : {x // x < cs.length}) = ⟨iu, hiu1⟩ := Subtype.ext hi_eq.symm
                              exact congrArg (fun p : {x // x < cs.length} => (rC p.1 p.2).map ds[it]) hp
                            · exact absurd hit1 h
                          rw [hZiu, he1, he2] at hci_le
                          have hnot_ds : ¬ le (.tree v Ys) cs[iu] ds[it] := by
                            intro h; apply hit3
                            have h0 := le_tree_v_indep (v₁ := v) (v₂ := 0) |>.1 h
                            simpa only [hi_eq] using h0
                          have href := (rC iu hiu1).reflect us[iu] ds[it]
                            (hus _ (List.getElem_mem hiu2)) (fun h => hiu3 (le_tree_v_indep.1 h))
                            (hds _ (List.getElem_mem hit2)) hnot_ds hci_le
                          simpa only [hi_eq] using le_tree_iff.1 href
                        have her := hch_all
                          (fun x hx => ⟨hus x (List.mem_of_mem_eraseIdx hx),
                            not_le_child_of_not_le_fix hnu (List.mem_of_mem_eraseIdx hx)⟩)
                          (fun y hy => List.mem_of_mem_eraseIdx hy) hsub
                        rw [le_tree_iff, TLe_fix_iff]; right
                        refine ⟨gu, us, rfl, hpair.1, ?_⟩
                        have her' : List.Forall₂ (TLe fun j => le (Ys.getD j .empty))
                            (us.eraseIdx it) (ds.eraseIdx it) := by
                          simpa only [hi_eq, it, iu] using her
                        exact forall₂_of_eraseIdx (by omega) hit2 hci her'
                      · injection huf with h; omega
                    · injection huf with h; omega
                  · by_cases hkum : ku = m <;> simp only [hkum, ↓reduceIte] at huf
                    · rcases hkum with rfl; injection huf with _ hf' _; subst hf'
                      rw [fixRawYs_getD_pred hj_len] at hlbl
                      have hm_et : Mem (Zs[it]'(by omega)) (eC it (ds.getD it (.var 0 []))) := by
                        have hZit : Zs[it]'(by omega) = (rC it hit1).target := by simp [Zs]
                        rw [hZit]; dsimp only [eC]; split_ifs
                        · rw [List.getD_eq_getElem _ _ hit2]
                          exact (rC it hit1).mem ds[it] (hds _ (List.getElem_mem hit2))
                            (fun h => hit3 (le_tree_v_indep.1 h))
                        · exact absurd hit1 ‹_›
                      exact absurd hlbl (not_le_sInl_sInr hgu_mem
                        (by rw [Mem]; exact ⟨hg_mem, Mem_sumLIn (by omega) hm_et⟩))
                    · injection huf with h; exact absurd h hkum
                | _ => simp [Mem] at hu
          · simp only [hfg, ↓reduceIte] at hle
            rw [le_tree_iff, TLe_fix_iff] at hle
            rcases hle with ⟨d', hd', hsub⟩ | ⟨f', cs', huf, hlbl, hsub⟩
            · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
              rw [le_tree_iff, TLe_fix_iff]; left
              exact ⟨d, hd, le_tree_iff.1 (ih_ds d hd u hu hnu (le_tree_iff.2 hsub))⟩
            · cases u with
              | var _ _ => simp [fixMap] at huf
              | fix ku gu us =>
                rw [Mem] at hu; rcases hu with ⟨_, hgu_mem, hus_len, hus⟩
                rw [fixMap_fix] at huf
                by_cases hku : ku = k <;> simp only [hku, ↓reduceIte] at huf
                · by_cases hfu : le (Ys.getD k .empty) f gu <;> simp only [hfu, ↓reduceIte] at huf
                  · cases k with
                    | zero =>
                      exfalso; apply hnu; rw [le_tree_iff, TLe_fix_iff]; right
                      rcases hku with rfl; refine ⟨f, cs, rfl, hfu, ?_⟩
                      rw [List.eq_nil_of_length_eq_zero hcs_len,
                        List.eq_nil_of_length_eq_zero (by omega : us.length = 0)]; exact .nil
                    | succ m =>
                      split_ifs at huf with hex_u
                      · injection huf with h; omega
                      · exfalso; apply hnu; rw [le_tree_iff, TLe_fix_iff]; right
                        rcases hku with rfl
                        refine ⟨f, cs, rfl, hfu, forall₂_of_getElem (by omega) fun i hi1 hi2 => ?_⟩
                        by_contra hnle
                        apply hex_u; refine ⟨i, hi1, hi2, ?_⟩
                        rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2]
                        exact fun h => hnle (le_tree_iff.1 h)
                  · rcases hku with rfl; injection huf with _ hf' hcs'; subst hf'; subst hcs'
                    rw [fixRawYs_getD_eq hj_len] at hlbl
                    rw [le_tree_iff, TLe_fix_iff]; right
                    exact ⟨gu, us, rfl, rF.reflect gu g hgu_mem hfu hg_mem hfg hlbl,
                      hch_all (fun x hx => ⟨hus x hx, not_le_child_of_not_le_fix hnu hx⟩)
                        (fun _ h => h) hsub⟩
                · cases k with
                  | zero => injection huf with h; exact absurd h hku
                  | succ m =>
                    by_cases hkum : ku = m <;> simp only [hkum, ↓reduceIte] at huf <;>
                      (injection huf with h; omega)
              | _ => simp [Mem] at hu
        · simp only [hkj, ↓reduceIte] at hle
          cases j with
          | zero =>
            rw [le_tree_iff, TLe_fix_iff] at hle
            rcases hle with ⟨d', hd', hsub⟩ | ⟨f', cs', huf, hlbl, hsub⟩
            · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
              rw [le_tree_iff, TLe_fix_iff]; left
              exact ⟨d, hd, le_tree_iff.1 (ih_ds d hd u hu hnu (le_tree_iff.2 hsub))⟩
            · cases u with
              | var _ _ => simp [fixMap] at huf
              | fix ku gu us =>
                rw [Mem] at hu; rcases hu with ⟨_, _, _, hus⟩
                rw [fixMap_fix] at huf
                by_cases hku : ku = 0 <;> simp only [hku, ↓reduceIte] at huf
                · by_cases hfu : le (Ys.getD 0 .empty) f gu <;> simp only [hfu, ↓reduceIte] at huf
                  · injection huf with h; exact absurd h.symm hkj
                  · injection huf with h; exact absurd h.symm hkj
                · injection huf with hkk hf' hcs'; subst hkk; subst hf'; subst hcs'
                  rw [fixRawYs_getD_other Ys 0 rF.target Zs hkj (fun _ h => by omega)] at hlbl
                  rw [le_tree_iff, TLe_fix_iff]; right
                  exact ⟨gu, us, rfl, hlbl,
                    hch_all (fun x hx => ⟨hus x hx, not_le_child_of_not_le_fix hnu hx⟩) (fun _ h => h) hsub⟩
              | _ => simp [Mem] at hu
          | succ m =>
            by_cases hkm : k = m
            · simp only [hkm, ↓reduceIte] at hle; rcases hkm.symm with rfl
              rw [le_tree_iff, TLe_fix_iff] at hle
              rcases hle with ⟨d', hd', hsub⟩ | ⟨f', cs', huf, hlbl, hsub⟩
              · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
                rw [le_tree_iff, TLe_fix_iff]; left
                exact ⟨d, hd, le_tree_iff.1 (ih_ds d hd u hu hnu (le_tree_iff.2 hsub))⟩
              · cases u with
                | var _ _ => simp [fixMap] at huf
                | fix ku gu us =>
                  rw [Mem] at hu; rcases hu with ⟨_, hgu_mem, _, hus⟩
                  rw [fixMap_fix] at huf
                  by_cases hku : ku = m + 1 <;> simp only [hku, ↓reduceIte] at huf
                  · rcases hku with rfl
                    by_cases hfu : le (Ys.getD (m + 1) .empty) f gu <;> simp only [hfu, ↓reduceIte] at huf
                    · split_ifs at huf with hex_u
                      · injection huf with _ hf' _; subst hf'
                        rw [fixRawYs_getD_pred hj_len] at hlbl
                        set iu := Classical.choose hex_u
                        obtain ⟨hiu1, hiu2, hiu3⟩ := Classical.choose_spec hex_u
                        rw [List.getD_eq_getElem _ _ hiu1, List.getD_eq_getElem _ _ hiu2] at hiu3
                        have hm_eu : Mem (Zs[iu]'(by omega)) (eC iu (us.getD iu (.var 0 []))) := by
                          have hZiu : Zs[iu]'(by omega) = (rC iu hiu1).target := by simp [Zs]
                          rw [hZiu]; dsimp only [eC]; split_ifs
                          · rw [List.getD_eq_getElem _ _ hiu2]
                            exact (rC iu hiu1).mem us[iu] (hus _ (List.getElem_mem hiu2))
                              (fun h => hiu3 (le_tree_v_indep.1 h))
                          · exact absurd hiu1 ‹_›
                        exact absurd hlbl (not_le_sInr_sInl
                          (by rw [Mem]; exact ⟨hgu_mem, Mem_sumLIn (by omega) hm_eu⟩) hg_mem)
                      · injection huf with h; omega
                    · injection huf with h; omega
                  · by_cases hkum : ku = m <;> simp only [hkum, ↓reduceIte] at huf
                    · rcases hkum with rfl; injection huf with _ hf' hcs'; subst hf'; subst hcs'
                      rw [fixRawYs_getD_pred hj_len] at hlbl
                      rw [le_tree_iff, TLe_fix_iff]; right
                      exact ⟨gu, us, rfl, (le_sInl_iff hgu_mem).1 hlbl,
                        hch_all (fun x hx => ⟨hus x hx, not_le_child_of_not_le_fix hnu hx⟩) (fun _ h => h) hsub⟩
                    · injection huf with h; exact absurd h hkum
                | _ => simp [Mem] at hu
            · simp only [hkm, ↓reduceIte] at hle
              rw [le_tree_iff, TLe_fix_iff] at hle
              rcases hle with ⟨d', hd', hsub⟩ | ⟨f', cs', huf, hlbl, hsub⟩
              · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
                rw [le_tree_iff, TLe_fix_iff]; left
                exact ⟨d, hd, le_tree_iff.1 (ih_ds d hd u hu hnu (le_tree_iff.2 hsub))⟩
              · cases u with
                | var _ _ => simp [fixMap] at huf
                | fix ku gu us =>
                  rw [Mem] at hu; rcases hu with ⟨_, _, _, hus⟩
                  rw [fixMap_fix] at huf
                  by_cases hku : ku = m + 1 <;> simp only [hku, ↓reduceIte] at huf
                  · by_cases hfu : le (Ys.getD (m + 1) .empty) f gu <;> simp only [hfu, ↓reduceIte] at huf
                    · split_ifs at huf
                      · injection huf with h; exact absurd h.symm hkm
                      · injection huf with h; omega
                    · injection huf with h; exact absurd h.symm hkj
                  · by_cases hkum : ku = m <;> simp only [hkum, ↓reduceIte] at huf
                    · injection huf with h; exact absurd h.symm hkm
                    · injection huf with hkk hf' hcs'; subst hkk; subst hf'; subst hcs'
                      rw [fixRawYs_getD_other Ys (m + 1) rF.target Zs hkj (fun m' hm' => by omega)] at hlbl
                      rw [le_tree_iff, TLe_fix_iff]; right
                      exact ⟨gu, us, rfl, hlbl,
                        hch_all (fun x hx => ⟨hus x hx, not_le_child_of_not_le_fix hnu hx⟩) (fun _ h => h) hsub⟩
                | _ => simp [Mem] at hu
      | _ => simp [Mem] at ht
  exact
    { target := trimTree v raw
      wf := WF_trimTree fun Y hY => by
        rw [WF] at hWF
        cases j with
        | zero =>
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
          by_cases hk0 : k = 0
          · subst hk0; simpa [raw, fixRawYs] using rF.wf
          · simp only [raw, fixRawYs, List.getElem_set_ne (Ne.symm hk0)]
            exact hWF.1 _ (List.getElem_mem (by simpa [raw, fixRawYs] using hk))
        | succ m =>
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
          have hWF_m : WF (Ys.getD m .empty) := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact hWF.1 _ (List.getElem_mem (by omega))
          have hWF_m1 : WF (Ys.getD (m + 1) .empty) := by
            rw [List.getD_eq_getElem _ _ hj_len]; exact hWF.1 _ (List.getElem_mem hj_len)
          by_cases hkm : k = m
          · subst hkm
            simpa [raw, fixRawYs] using WF_smartSum hWF_m (by rw [WF]; exact ⟨hWF_m1, WF_sumL hWF_Zs⟩)
          · simp only [raw, fixRawYs, List.getElem_set_ne (Ne.symm hkm)]
            by_cases hkm1 : k = m + 1
            · subst hkm1; simpa using rF.wf
            · rw [List.getElem_set_ne (Ne.symm hkm1)]
              exact hWF.1 _ (List.getElem_mem (by simp [raw, fixRawYs] at hk; omega))
      ord_lt := by
        rw [ord_trimTree, ord, ord]
        have hbig : ∀ x ∈ Ys.map ord, x < big := fun x hx => by
          obtain ⟨Y, _, rfl⟩ := List.mem_map.1 hx; exact ord_lt_big Y
        have hep : ω ^ oT v (Ys.map ord) = oT v (Ys.map ord) := oT_eps v hbig
        have hord_rF : ord rF.target < ord Ys[j] := by
          have h1 := rF.ord_lt
          conv at h1 => rhs; rw [List.getD_eq_getElem _ _ hj_len]
          exact h1
        let A := (Ys.map ord).take j
        let B := (Ys.map ord).drop (j + 1)
        let A' := (raw.map ord).take j
        have hYs_split : Ys.map ord = A ++ ord Ys[j] :: B := by
          conv_lhs => rw [← List.take_append_drop j (Ys.map ord)]
          congr 1; rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_map]
        have hraw_len : raw.length = Ys.length := fixRawYs_length Ys j rF.target Zs
        have hraw_j : raw[j]'(by omega) = rF.target := by
          have h1 := fixRawYs_getD_eq hj_len rF.target Zs
          rw [show fixRawYs Ys j rF.target Zs = raw from rfl, List.getD_eq_getElem _ _ (by omega)] at h1
          exact h1
        have hraw_gt : ∀ k (hk : k < raw.length), j < k → raw[k] = Ys[k]'(by omega) := fun k hk hjk => by
          have h1 := fixRawYs_getD_other Ys j rF.target Zs (k := k) (by omega) (fun m hm => by omega)
          rw [show fixRawYs Ys j rF.target Zs = raw from rfl,
            List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by omega)] at h1
          exact h1
        have hraw_split : raw.map ord = A' ++ ord rF.target :: B := by
          conv_lhs => rw [← List.take_append_drop j (raw.map ord)]
          congr 1; rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_map, hraw_j]
          congr 1
          refine List.ext_getElem (by simp [B, hraw_len]) fun i h1 h2 => ?_
          simp only [List.getElem_drop, List.getElem_map, B]
          congr 1; exact hraw_gt (j + 1 + i) (by simp at h1; omega) (by omega)
        rw [hraw_split, hYs_split]
        refine oT_lt_mid v (by simp [A, A', hraw_len]) (hYs_split ▸ hbig) hord_rF fun x hx => ?_
        rw [← hraw_split] at hx; rw [← hYs_split]
        obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
        by_cases hkj : k = j
        · subst hkj; rw [hraw_j]
          exact hord_rF.trans (lt_oT hbig (List.mem_map_of_mem (List.getElem_mem hj_len)))
        · cases j with
          | zero =>
            have := fixRawYs_getD_other Ys 0 rF.target Zs hkj (fun _ h => by omega)
            rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by omega)] at this
            rw [this]; exact lt_oT hbig (List.mem_map_of_mem (List.getElem_mem (by omega)))
          | succ m =>
            by_cases hkm : k = m
            · subst k
              have hget := fixRawYs_getD_pred hj_len rF.target Zs
              rw [List.getD_eq_getElem _ _ hk] at hget; rw [hget, ord_smartSum]
              rw [WF] at hWF
              have hhi : 0 < v ∨ ∃ a ∈ (Ys.map ord).drop 1, a ≠ 0 := by
                right
                refine ⟨ord Ys[m + 1], ?_, ord_ne_zero_of_ne (hWF.1 _ (List.getElem_mem hj_len))
                  (by have hne := ne_empty_of_mem hf_mem; rwa [List.getD_eq_getElem _ _ hj_len] at hne)⟩
                rw [List.mem_iff_getElem]; exact ⟨m, by simp; omega, by simp⟩
              have hm_lt : ord (Ys.getD m .empty) < oT v (Ys.map ord) := by
                rw [List.getD_eq_getElem _ _ (by omega)]
                exact lt_oT hbig (List.mem_map_of_mem (List.getElem_mem (by omega)))
              have hm1_lt : ord (Ys.getD (m + 1) .empty) < oT v (Ys.map ord) := by
                rw [List.getD_eq_getElem _ _ hj_len]
                exact lt_oT hbig (List.mem_map_of_mem (List.getElem_mem hj_len))
              have hsum_lt : ord (sumL Zs) < oT v (Ys.map ord) :=
                ord_sumL_lt hep fun Z hZ => by
                  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hZ
                  simp only [Zs, List.getElem_ofFn]
                  simpa [ord] using (rC i (by simpa [Zs] using hi)).ord_lt
              have hprod_lt : ord (.prod (Ys.getD (m + 1) .empty) (sumL Zs)) < oT v (Ys.map ord) := by
                rw [ord]; exact collapse_big_add_lt_oT hbig hhi (nadd_lt_fix hep hm1_lt hsum_lt)
              exact nadd_lt_fix hep hm_lt hprod_lt
            · have := fixRawYs_getD_other Ys (m + 1) rF.target Zs hkj (fun _ hm => by omega)
              rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by omega)] at this
              rw [this]; exact lt_oT hbig (List.mem_map_of_mem (List.getElem_mem (by omega)))
      map := F
      mem := fun u hu hnot => (Mem_trimTree_iff _).2 (hmem_raw u hu hnot)
      wt_le := hwt
      reflect := fun u t hu hnu ht hnt hle => hrefl t u hu hnu ht hnt (le_trimTree_iff.1 hle) }

/-! ### 4.4 Variadic tree residual: greedy word decomposition with exact weight conservation -/

/-- Greedy decomposition of a child list `cs` against `zs` into `(k, label, pivots)`. -/
def splitGreedy (r : Val → Val → Prop) (eZ : ℕ → Val → Val) :
    ℕ → List Val → List Val → ℕ × Val × List Val
  | _, [], _ => (0, .var 0 [], [])
  | i, z₀ :: rest, cs =>
      match splitFirst (r z₀) cs with
      | .inl _ => (0, .word (cs.map (eZ i)), [])
      | .inr ⟨⟨u, b, tail⟩, _, _, _⟩ =>
          let res := splitGreedy r eZ (i + 1) rest tail
          (res.1 + 1, .pair (.word (u.map (eZ i))) res.2.1, b :: res.2.2)

private theorem splitGreedy_mem (r : Val → Val → Prop) (eZ : ℕ → Val → Val) :
    ∀ (i : ℕ) (zs cs : List Val),
      ∀ p ∈ (splitGreedy r eZ i zs cs).2.2, p ∈ cs
  | _, [], _, _, hp => by simp [splitGreedy] at hp
  | i, z₀ :: rest, cs, p, hp => by
    unfold splitGreedy at hp; dsimp only at hp
    cases hs : splitFirst (r z₀) cs with
    | inl _ => simp [hs] at hp
    | inr q =>
      rcases q with ⟨⟨u, b, tail⟩, heq, _, _⟩
      simp only [hs, List.mem_cons] at hp
      rw [heq]
      rcases hp with rfl | hp'
      · simp
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (splitGreedy_mem r eZ (i + 1) rest tail p hp'))

private theorem splitGreedy_spec {v : ℕ} {Ys : List QO} (Z : ℕ → QO) (eZ : ℕ → Val → Val) :
    ∀ (i : ℕ) (zs : List Val)
      (rZ : ∀ k (hk : k < zs.length), Residual (.tree v Ys) zs[k]),
      (∀ k (hk : k < zs.length), (rZ k hk).target = Z (i + k)) →
      (∀ k (hk : k < zs.length), eZ (i + k) = (rZ k hk).map) →
      ∀ (cs : List Val), (∀ c ∈ cs, Mem (.tree v Ys) c) →
      ¬ Hig (le (.tree v Ys)) zs cs →
      let res := splitGreedy (le (.tree v Ys)) eZ i zs cs
      res.1 < zs.length ∧
      res.2.2.length = res.1 ∧
      Mem (wordsFrom Z i res.1) res.2.1 ∧
      res.2.1.wt + Val.wtS res.2.2 ≤ 1 + Val.wtL cs
  | _, [], _, _, _, cs, _, hnot => absurd (Hig.nil_left cs) hnot
  | i, z₀ :: rest, rZ, hZ, heZ, cs, hmem, hnot => by
    unfold splitGreedy; dsimp only
    have hZ0 : (rZ 0 (Nat.succ_pos _)).target = Z i := by simpa using hZ 0 (Nat.succ_pos _)
    have heZ0 : eZ i = (rZ 0 (Nat.succ_pos _)).map := by simpa using heZ 0 (Nat.succ_pos _)
    cases hs : splitFirst (le (.tree v Ys) z₀) cs with
    | inl hall =>
      refine ⟨Nat.succ_pos _, rfl, ?_, ?_⟩
      · rw [wordsFrom, Mem, ← hZ0, heZ0]
        intro y hy; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
        exact (rZ 0 (Nat.succ_pos _)).mem c (hmem c hc) (hall c hc)
      · rw [Val.wt, Val.wtS, heZ0]
        have := Val.wtL_map_le (rZ 0 (Nat.succ_pos _)).map
          fun c hc => (rZ 0 (Nat.succ_pos _)).wt_le c (hmem c hc) (hall c hc)
        omega
    | inr q =>
      rcases q with ⟨⟨u, b, tail⟩, heq, hu, hb⟩
      dsimp only at heq hu hb
      have htail_not : ¬ Hig (le (.tree v Ys)) rest tail := fun ht =>
        hnot (Hig.cons_left_iff.2 ⟨u, b, tail, heq, hb, ht⟩)
      have htail_mem : ∀ c ∈ tail, Mem (.tree v Ys) c := fun c hc =>
        hmem c (heq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hc))
      have hu_mem : ∀ c ∈ u, Mem (.tree v Ys) c := fun c hc =>
        hmem c (heq ▸ List.mem_append_left _ hc)
      have ih := splitGreedy_spec Z eZ (i + 1) rest
        (fun k hk => rZ (k + 1) (Nat.succ_lt_succ hk))
        (fun k hk => by have := hZ (k + 1) (Nat.succ_lt_succ hk); rwa [show i + (k + 1) = (i + 1) + k by omega] at this)
        (fun k hk => by have := heZ (k + 1) (Nat.succ_lt_succ hk); rwa [show i + (k + 1) = (i + 1) + k by omega] at this)
        tail htail_mem htail_not
      rcases ih with ⟨hk_lt, hplen, hlbl_mem, hwt_tail⟩
      refine ⟨Nat.succ_lt_succ hk_lt, by simp [hplen], ?_, ?_⟩
      · rw [wordsFrom, Mem]; refine ⟨?_, hlbl_mem⟩
        rw [Mem, ← hZ0, heZ0]
        intro y hy; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
        exact (rZ 0 (Nat.succ_pos _)).mem c (hu_mem c hc) (hu c hc)
      · rw [Val.wt, Val.wt, Val.wtS, heq, Val.wtL_append, Val.wtL, heZ0]
        have := Val.wtL_map_le (rZ 0 (Nat.succ_pos _)).map
          fun c hc => (rZ 0 (Nat.succ_pos _)).wt_le c (hu_mem c hc) (hu c hc)
        omega

private theorem splitGreedy_reflect {v : ℕ} {Ys : List QO} (Z : ℕ → QO) (eZ : ℕ → Val → Val) :
    ∀ (i : ℕ) (zs : List Val)
      (rZ : ∀ k (hk : k < zs.length), Residual (.tree v Ys) zs[k]),
      (∀ k (hk : k < zs.length), (rZ k hk).target = Z (i + k)) →
      (∀ k (hk : k < zs.length), eZ (i + k) = (rZ k hk).map) →
      ∀ (cs₁ cs₂ : List Val),
      (∀ c ∈ cs₁, Mem (.tree v Ys) c) → (∀ c ∈ cs₂, Mem (.tree v Ys) c) →
      ¬ Hig (le (.tree v Ys)) zs cs₁ → ¬ Hig (le (.tree v Ys)) zs cs₂ →
      let g₁ := splitGreedy (le (.tree v Ys)) eZ i zs cs₁
      let g₂ := splitGreedy (le (.tree v Ys)) eZ i zs cs₂
      g₁.1 = g₂.1 → le (wordsFrom Z i g₂.1) g₁.2.1 g₂.2.1 →
      List.Forall₂ (le (.tree v Ys)) g₁.2.2 g₂.2.2 →
      Hig (le (.tree v Ys)) cs₁ cs₂
  | _, [], _, _, _, cs₁, _, _, _, hn₁, _, _, _, _ => absurd (Hig.nil_left cs₁) hn₁
  | i, z₀ :: rest, rZ, hZ, heZ, cs₁, cs₂, hm₁, hm₂, hn₁, hn₂, hk, hlbl, hpiv => by
    unfold splitGreedy at hk hlbl hpiv; dsimp only at hk hlbl hpiv
    have hZ0 : (rZ 0 (Nat.succ_pos _)).target = Z i := by simpa using hZ 0 (Nat.succ_pos _)
    have heZ0 : eZ i = (rZ 0 (Nat.succ_pos _)).map := by simpa using heZ 0 (Nat.succ_pos _)
    cases hs₁ : splitFirst (le (.tree v Ys) z₀) cs₁ <;>
    cases hs₂ : splitFirst (le (.tree v Ys) z₀) cs₂
    · rename_i h₁ h₂
      simp only [hs₁, hs₂, wordsFrom, le, ← hZ0, heZ0] at hlbl
      exact Hig.map_reflect (P₁ := fun c => Mem (.tree v Ys) c ∧ ¬ le (.tree v Ys) z₀ c)
        (P₂ := fun c => Mem (.tree v Ys) c ∧ ¬ le (.tree v Ys) z₀ c)
        (rZ 0 (Nat.succ_pos _)).map
        (fun x y hx hy hxy => (rZ 0 (Nat.succ_pos _)).reflect x y hx.1 hx.2 hy.1 hy.2 hxy)
        (fun c hc => ⟨hm₁ c hc, h₁ c hc⟩) (fun c hc => ⟨hm₂ c hc, h₂ c hc⟩) hlbl
    · rename_i h₁ q₂; rcases q₂ with ⟨⟨_, _, _⟩, _, _, _⟩; simp [hs₁, hs₂] at hk
    · rename_i q₁ h₂; rcases q₁ with ⟨⟨_, _, _⟩, _, _, _⟩; simp [hs₁, hs₂] at hk
    · rename_i q₁ q₂
      rcases q₁ with ⟨⟨u₁, b₁, t₁⟩, heq₁, hu₁, hb₁⟩
      rcases q₂ with ⟨⟨u₂, b₂, t₂⟩, heq₂, hu₂, hb₂⟩
      dsimp only at heq₁ hu₁ hb₁ heq₂ hu₂ hb₂
      simp only [hs₁, hs₂, wordsFrom, le] at hk hlbl hpiv
      cases hpiv with
      | cons hb_le hpiv' =>
        have hu_hig : Hig (le (.tree v Ys)) u₁ u₂ := by
          have h1 := hlbl.1; rw [← hZ0, heZ0] at h1
          exact Hig.map_reflect (P₁ := fun c => Mem (.tree v Ys) c ∧ ¬ le (.tree v Ys) z₀ c)
            (P₂ := fun c => Mem (.tree v Ys) c ∧ ¬ le (.tree v Ys) z₀ c)
            (rZ 0 (Nat.succ_pos _)).map
            (fun x y hx hy hxy => (rZ 0 (Nat.succ_pos _)).reflect x y hx.1 hx.2 hy.1 hy.2 hxy)
            (fun c hc => ⟨hm₁ c (heq₁ ▸ List.mem_append_left _ hc), hu₁ c hc⟩)
            (fun c hc => ⟨hm₂ c (heq₂ ▸ List.mem_append_left _ hc), hu₂ c hc⟩) h1
        have ht_hig := splitGreedy_reflect Z eZ (i + 1) rest
          (fun k hk => rZ (k + 1) (Nat.succ_lt_succ hk))
          (fun k hk => by have := hZ (k + 1) (Nat.succ_lt_succ hk); rwa [show i + (k + 1) = (i + 1) + k by omega] at this)
          (fun k hk => by have := heZ (k + 1) (Nat.succ_lt_succ hk); rwa [show i + (k + 1) = (i + 1) + k by omega] at this)
          t₁ t₂
          (fun c hc => hm₁ c (heq₁ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hc)))
          (fun c hc => hm₂ c (heq₂ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hc)))
          (fun ht => hn₁ (Hig.cons_left_iff.2 ⟨u₁, b₁, t₁, heq₁, hb₁, ht⟩))
          (fun ht => hn₂ (Hig.cons_left_iff.2 ⟨u₂, b₂, t₂, heq₂, hb₂, ht⟩))
          (by omega) hlbl.2 hpiv'
        rw [heq₁, heq₂]
        exact hu_hig.append (.cons hb_le ht_hig)

def varRawYs (Ys : List QO) (p : ℕ) (Z : ℕ → QO) : List QO :=
  List.ofFn fun k : Fin (max Ys.length p) =>
    if k.val < p then smartSum (Ys.getD k.val .empty) (wordsFrom Z 0 k.val)
    else Ys.getD k.val .empty

private theorem varRawYs_getD_lt (Ys : List QO) (p : ℕ) (Z : ℕ → QO) {k : ℕ} (hk : k < p) :
    (varRawYs Ys p Z).getD k .empty = smartSum (Ys.getD k .empty) (wordsFrom Z 0 k) := by
  have hlen : k < (varRawYs Ys p Z).length := by simp [varRawYs]; omega
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [varRawYs, List.getElem_ofFn, hk, ↓reduceIte]

private theorem varRawYs_getD_ge (Ys : List QO) (p : ℕ) (Z : ℕ → QO) {k : ℕ} (hk : p ≤ k) :
    (varRawYs Ys p Z).getD k .empty = Ys.getD k .empty := by
  by_cases hkl : k < Ys.length
  · have hlen : k < (varRawYs Ys p Z).length := by simp [varRawYs]; omega
    rw [List.getD_eq_getElem _ _ hlen]
    simp only [varRawYs, List.getElem_ofFn, show ¬ k < p by omega, ↓reduceIte]
  · rw [List.getD_eq_default _ _ (by simp [varRawYs]; omega), List.getD_eq_default _ _ (not_lt.1 hkl)]

/-- Recursive map for variadic residual at `var a zs`. -/
def varMap (Ys : List QO) (a : ℕ) (zs : List Val) (Z : ℕ → QO) (eZ : ℕ → Val → Val) : Val → Val
  | .var b ds =>
      if b = a then
        let res := splitGreedy (le (.tree 0 Ys)) eZ 0 zs ds
        .fix res.1 (sInr (Ys.getD res.1 .empty) res.2.1)
          (res.2.2.attach.map fun ⟨d, _⟩ => varMap Ys a zs Z eZ d)
      else
        .var (if b < a then b else b - 1) (ds.map (varMap Ys a zs Z eZ))
  | .fix k g ds =>
      .fix k (if k < zs.length then sInl (wordsFrom Z 0 k) g else g)
        (ds.map (varMap Ys a zs Z eZ))
  | u => u
termination_by u => sizeOf u
decreasing_by
  all_goals simp_wf
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem (splitGreedy_mem _ _ 0 zs ds _ ‹_›)) (by omega)
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)

private theorem varMap_var (Ys : List QO) (a : ℕ) (zs : List Val) (Z : ℕ → QO)
    (eZ : ℕ → Val → Val) (b : ℕ) (ds : List Val) :
    varMap Ys a zs Z eZ (.var b ds) =
      if b = a then
        let res := splitGreedy (le (.tree 0 Ys)) eZ 0 zs ds
        .fix res.1 (sInr (Ys.getD res.1 .empty) res.2.1) (res.2.2.map (varMap Ys a zs Z eZ))
      else
        .var (if b < a then b else b - 1) (ds.map (varMap Ys a zs Z eZ)) := by
  rw [varMap]
  simp only [attach_map_const]

def residualVar {v : ℕ} {Ys : List QO} (hWF : WF (.tree (v + 1) Ys))
    {a : ℕ} {zs : List Val} (hz : Mem (.tree (v + 1) Ys) (.var a zs))
    (rZ : ∀ k (hk : k < zs.length), Residual (.tree (v + 1) Ys) zs[k]) :
    Residual (.tree (v + 1) Ys) (.var a zs) := by
  have hz' := hz; rw [Mem] at hz'; rcases hz' with ⟨ha_lt, _⟩
  let Z : ℕ → QO := fun k => if hk : k < zs.length then (rZ k hk).target else .empty
  let eZ : ℕ → Val → Val := fun k u => if hk : k < zs.length then (rZ k hk).map u else u
  let raw := varRawYs Ys zs.length Z
  let F := varMap Ys a zs Z eZ
  have hZ_eq : ∀ k (hk : k < zs.length), (rZ k hk).target = Z (0 + k) := fun k hk => by simp [Z, hk]
  have heZ_eq : ∀ k (hk : k < zs.length), eZ (0 + k) = (rZ k hk).map := fun k hk => by simp [eZ, hk]
  have hsg_eq : ∀ cs, splitGreedy (le (.tree 0 Ys)) eZ 0 zs cs =
      splitGreedy (le (.tree (v + 1) Ys)) eZ 0 zs cs := fun cs => by
    have hre : le (.tree 0 Ys) = le (.tree (v + 1) Ys) := by
      funext x y; exact propext le_tree_v_indep
    rw [hre]
  have hmem_raw : ∀ u, Mem (.tree (v + 1) Ys) u → ¬ le (.tree (v + 1) Ys) (.var a zs) u →
      Mem (.tree v raw) (F u) := by
    intro u
    induction hn : sizeOf u using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      intro hu hnot
      cases u with
      | var b ds =>
        rw [Mem] at hu; rcases hu with ⟨hb_lt, hds⟩
        have hch : ∀ d ∈ ds, Mem (.tree v raw) (F d) := fun d hd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.var.sizeOf_spec] at hn; omega)
            d rfl (hds d hd) (not_le_child_of_not_le_var hnot hd)
        dsimp only [F]; rw [varMap_var]
        by_cases hba : b = a
        · subst hba
          simp only [↓reduceIte]
          have hnot_hig : ¬ Hig (le (.tree (v + 1) Ys)) zs ds := fun h => by
            apply hnot; rw [le_tree_iff, TLe_var_iff]; right
            exact ⟨zs, rfl, le_tree_eq_TLe (v := v + 1) (Ys := Ys) ▸ h⟩
          rw [hsg_eq ds]
          obtain ⟨hk_lt, hplen, hlbl, _⟩ := splitGreedy_spec Z eZ 0 zs rZ hZ_eq heZ_eq ds hds hnot_hig
          rw [Mem]
          refine ⟨by simp [raw, varRawYs]; omega, ?_, by simp [hplen], fun d' hd' => ?_⟩
          · rw [varRawYs_getD_lt Ys zs.length Z hk_lt]; exact Mem_sInr hlbl
          · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
            exact hch d (splitGreedy_mem _ _ 0 zs ds d hd)
        · simp only [hba, ↓reduceIte]; rw [Mem]
          refine ⟨by split_ifs <;> omega, fun d' hd' => ?_⟩
          obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'; exact hch d hd
      | fix k g ds =>
        rw [Mem] at hu; rcases hu with ⟨hk_len, hg_mem, hds_len, hds⟩
        have hch : ∀ d ∈ ds, Mem (.tree v raw) (F d) := fun d hd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.fix.sizeOf_spec] at hn; omega)
            d rfl (hds d hd) (not_le_child_of_not_le_fix hnot hd)
        dsimp only [F]; rw [varMap, Mem]
        refine ⟨by simp [raw, varRawYs]; omega, ?_, by simp [hds_len], fun d' hd' => ?_⟩
        · split_ifs with hk
          · rw [varRawYs_getD_lt Ys zs.length Z hk]; exact Mem_sInl hg_mem
          · rw [varRawYs_getD_ge Ys zs.length Z (not_lt.1 hk)]; exact hg_mem
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'; exact hch d hd
      | _ => simp [Mem] at hu
  have hwt : ∀ u, Mem (.tree (v + 1) Ys) u → ¬ le (.tree (v + 1) Ys) (.var a zs) u →
      (F u).wt ≤ u.wt := by
    intro u
    induction hn : sizeOf u using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      intro hu hnot
      cases u with
      | var b ds =>
        rw [Mem] at hu; rcases hu with ⟨_, hds⟩
        have hch : ∀ d ∈ ds, (varMap Ys a zs Z eZ d).wt ≤ d.wt := fun d hd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.var.sizeOf_spec] at hn; omega)
            d rfl (hds d hd) (not_le_child_of_not_le_var hnot hd)
        dsimp only [F]; rw [varMap_var]
        by_cases hba : b = a
        · subst hba
          simp only [↓reduceIte]
          have hnot_hig : ¬ Hig (le (.tree (v + 1) Ys)) zs ds := fun h => by
            apply hnot; rw [le_tree_iff, TLe_var_iff]; right
            exact ⟨zs, rfl, le_tree_eq_TLe (v := v + 1) (Ys := Ys) ▸ h⟩
          rw [hsg_eq ds, Val.wt, Val.wt, wt_sInr]
          obtain ⟨_, _, _, hsg_wt⟩ := splitGreedy_spec Z eZ 0 zs rZ hZ_eq heZ_eq ds hds hnot_hig
          have hmap := Val.wtS_map_le (varMap Ys b zs Z eZ)
            fun d hd => hch d (splitGreedy_mem (le (.tree (v + 1) Ys)) eZ 0 zs ds d hd)
          omega
        · simp only [hba, ↓reduceIte]; rw [Val.wt, Val.wt]; have := Val.wtL_map_le (varMap Ys a zs Z eZ) hch; omega
      | fix k g ds =>
        rw [Mem] at hu; rcases hu with ⟨_, _, _, hds⟩
        have hch : ∀ d ∈ ds, (varMap Ys a zs Z eZ d).wt ≤ d.wt := fun d hd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.fix.sizeOf_spec] at hn; omega)
            d rfl (hds d hd) (not_le_child_of_not_le_fix hnot hd)
        dsimp only [F]; rw [varMap, Val.wt, Val.wt]
        have hlbl : (if k < zs.length then sInl (wordsFrom Z 0 k) g else g).wt = g.wt := by
          split_ifs <;> simp
        have := Val.wtS_map_le (varMap Ys a zs Z eZ) hch; omega
      | _ => simp [Mem] at hu
  have hrefl : ∀ t u, Mem (.tree (v + 1) Ys) u → ¬ le (.tree (v + 1) Ys) (.var a zs) u →
      Mem (.tree (v + 1) Ys) t → ¬ le (.tree (v + 1) Ys) (.var a zs) t →
      le (.tree v raw) (F u) (F t) → le (.tree (v + 1) Ys) u t := by
    intro t
    induction hn : sizeOf t using Nat.strong_induction_on generalizing t with
    | ind n ih =>
      intro u hu hnu ht hnt hle
      cases t with
      | var b ds =>
        rw [Mem] at ht; rcases ht with ⟨hb_lt, hds⟩
        have ih_ds : ∀ d ∈ ds, ∀ x, Mem (.tree (v + 1) Ys) x → ¬ le (.tree (v + 1) Ys) (.var a zs) x →
            le (.tree v raw) (F x) (F d) → le (.tree (v + 1) Ys) x d := fun d hd x hx hnx hxd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.var.sizeOf_spec] at hn; omega)
            d rfl x hx hnx (hds d hd) (not_le_child_of_not_le_var hnt hd) hxd
        dsimp only [F] at hle; rw [varMap_var] at hle
        by_cases hba : b = a
        · subst hba
          simp only [↓reduceIte] at hle
          have hnot_t : ¬ Hig (le (.tree (v + 1) Ys)) zs ds := fun h => by
            apply hnt; rw [le_tree_iff, TLe_var_iff]; right
            exact ⟨zs, rfl, le_tree_eq_TLe (v := v + 1) (Ys := Ys) ▸ h⟩
          rw [hsg_eq ds, le_tree_iff, TLe_fix_iff] at hle
          obtain ⟨hkt, _, hlbl_t, _⟩ := splitGreedy_spec Z eZ 0 zs rZ hZ_eq heZ_eq ds hds hnot_t
          rcases hle with ⟨d', hd', hsub⟩ | ⟨f', cs', huf, hlbl_le, hpiv_le⟩
          · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
            have hd_ds := splitGreedy_mem _ _ 0 zs ds d hd
            rw [le_tree_iff, TLe_var_iff]; left
            exact ⟨d, hd_ds, le_tree_iff.1 (ih_ds d hd_ds u hu hnu (le_tree_iff.2 hsub))⟩
          · cases u with
            | var bu us =>
              rw [Mem] at hu; rcases hu with ⟨_, hus⟩
              rw [varMap_var] at huf
              by_cases hbua : bu = b
              · subst hbua
                simp only [↓reduceIte] at huf
                have hnot_u : ¬ Hig (le (.tree (v + 1) Ys)) zs us := fun h => by
                  apply hnu; rw [le_tree_iff, TLe_var_iff]; right
                  exact ⟨zs, rfl, le_tree_eq_TLe (v := v + 1) (Ys := Ys) ▸ h⟩
                rw [hsg_eq us] at huf
                injection huf with hk_eq hf' hcs'; subst hf'; subst hcs'
                obtain ⟨hku, _, hlbl_u, _⟩ := splitGreedy_spec Z eZ 0 zs rZ hZ_eq heZ_eq us hus hnot_u
                rw [varRawYs_getD_lt Ys zs.length Z hkt, hk_eq] at hlbl_le
                have hlbl_le' : le (wordsFrom Z 0 (splitGreedy (le (.tree (v + 1) Ys)) eZ 0 zs ds).1)
                    (splitGreedy (le (.tree (v + 1) Ys)) eZ 0 zs us).2.1
                    (splitGreedy (le (.tree (v + 1) Ys)) eZ 0 zs ds).2.1 :=
                  (le_sInr_iff (hk_eq ▸ hlbl_u)).1 hlbl_le
                have hpiv_all : List.Forall₂ (le (.tree (v + 1) Ys))
                    (splitGreedy (le (.tree (v + 1) Ys)) eZ 0 zs us).2.2
                    (splitGreedy (le (.tree (v + 1) Ys)) eZ 0 zs ds).2.2 :=
                  forall₂_map_reflect
                    (P₁ := fun x => Mem (.tree (v + 1) Ys) x ∧ ¬ le (.tree (v + 1) Ys) (.var bu zs) x)
                    (P₂ := fun y => y ∈ ds) F
                    (fun x y hx hy hxy => ih_ds y hy x hx.1 hx.2 (le_tree_iff.2 hxy))
                    (fun x hx => let xm := splitGreedy_mem _ _ 0 zs us x hx;
                      ⟨hus x xm, not_le_child_of_not_le_var hnu xm⟩)
                    (fun y hy => splitGreedy_mem _ _ 0 zs ds y hy)
                    hpiv_le
                have hhig := splitGreedy_reflect Z eZ 0 zs rZ hZ_eq heZ_eq us ds hus hds hnot_u hnot_t
                  hk_eq hlbl_le' hpiv_all
                rw [le_tree_iff, TLe_var_iff]; right
                exact ⟨us, rfl, le_tree_eq_TLe (v := v + 1) (Ys := Ys) ▸ hhig⟩
              · simp only [hbua, ↓reduceIte] at huf; cases huf
            | fix ku gu us =>
              rw [Mem] at hu; rcases hu with ⟨_, hgu_mem, _, _⟩
              rw [varMap] at huf
              injection huf with hk_eq hf' _; subst hk_eq; subst hf'
              simp only [raw, hkt, ↓reduceIte, varRawYs_getD_lt Ys zs.length Z hkt] at hlbl_le
              exact absurd hlbl_le (not_le_sInl_sInr hgu_mem hlbl_t)
            | _ => simp [Mem] at hu
        · simp only [hba, ↓reduceIte] at hle
          rw [le_tree_iff, TLe_var_iff] at hle
          rcases hle with ⟨d', hd', hsub⟩ | ⟨cs', huf, hlist⟩
          · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
            rw [le_tree_iff, TLe_var_iff]; left
            exact ⟨d, hd, le_tree_iff.1 (ih_ds d hd u hu hnu (le_tree_iff.2 hsub))⟩
          · cases u with
            | var bu us =>
              rw [Mem] at hu; rcases hu with ⟨hbu_lt, hus⟩
              rw [varMap_var] at huf
              by_cases hbua : bu = a
              · simp only [hbua, ↓reduceIte] at huf; cases huf
              · simp only [hbua, ↓reduceIte] at huf
                injection huf with hbe hcs'; subst hcs'
                have hbub : bu = b := by split_ifs at hbe <;> omega
                subst hbub
                rw [le_tree_iff, TLe_var_iff]; right; refine ⟨us, rfl, ?_⟩
                exact Hig.map_reflect
                  (P₁ := fun x => Mem (.tree (v + 1) Ys) x ∧ ¬ le (.tree (v + 1) Ys) (.var a zs) x)
                  (P₂ := fun y => y ∈ ds) F
                  (fun x y hx hy hxy => le_tree_iff.1 (ih_ds y hy x hx.1 hx.2 (le_tree_iff.2 hxy)))
                  (fun x hx => ⟨hus x hx, not_le_child_of_not_le_var hnu hx⟩)
                  (fun _ h => h) hlist
            | fix _ _ _ => simp [varMap] at huf
            | _ => simp [Mem] at hu
      | fix k g ds =>
        rw [Mem] at ht; rcases ht with ⟨_, hg_mem, _, hds⟩
        have ih_ds : ∀ d ∈ ds, ∀ x, Mem (.tree (v + 1) Ys) x → ¬ le (.tree (v + 1) Ys) (.var a zs) x →
            le (.tree v raw) (F x) (F d) → le (.tree (v + 1) Ys) x d := fun d hd x hx hnx hxd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.fix.sizeOf_spec] at hn; omega)
            d rfl x hx hnx (hds d hd) (not_le_child_of_not_le_fix hnt hd) hxd
        dsimp only [F] at hle; rw [varMap, le_tree_iff, TLe_fix_iff] at hle
        rcases hle with ⟨d', hd', hsub⟩ | ⟨f', cs', huf, hlbl_le, hsub⟩
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
          rw [le_tree_iff, TLe_fix_iff]; left
          exact ⟨d, hd, le_tree_iff.1 (ih_ds d hd u hu hnu (le_tree_iff.2 hsub))⟩
        · cases u with
          | var bu us =>
            rw [Mem] at hu; rcases hu with ⟨_, hus⟩
            rw [varMap_var] at huf
            by_cases hbua : bu = a
            · subst hbua
              simp only [↓reduceIte] at huf
              have hnot_u : ¬ Hig (le (.tree (v + 1) Ys)) zs us := fun h => by
                apply hnu; rw [le_tree_iff, TLe_var_iff]; right
                exact ⟨zs, rfl, le_tree_eq_TLe (v := v + 1) (Ys := Ys) ▸ h⟩
              rw [hsg_eq us] at huf
              injection huf with hk_eq hf' _; subst hf'
              obtain ⟨hku, _, hlbl_u, _⟩ := splitGreedy_spec Z eZ 0 zs rZ hZ_eq heZ_eq us hus hnot_u
              have hk_lt : k < zs.length := hk_eq ▸ hku
              simp only [raw, hk_lt, ↓reduceIte, varRawYs_getD_lt Ys zs.length Z hk_lt, hk_eq] at hlbl_le
              exact absurd hlbl_le (not_le_sInr_sInl (hk_eq ▸ hlbl_u) hg_mem)
            · simp only [hbua, ↓reduceIte] at huf; cases huf
          | fix ku gu us =>
            rw [Mem] at hu; rcases hu with ⟨_, hgu_mem, _, hus⟩
            rw [varMap] at huf
            injection huf with hk_eq hf' hcs'; subst hk_eq; subst hf'; subst hcs'
            have hlbl : le (Ys.getD ku .empty) gu g := by
              split_ifs at hlbl_le with hklt
              · rw [varRawYs_getD_lt Ys zs.length Z hklt] at hlbl_le
                exact (le_sInl_iff hgu_mem).1 hlbl_le
              · rwa [varRawYs_getD_ge Ys zs.length Z (not_lt.1 hklt)] at hlbl_le
            rw [le_tree_iff, TLe_fix_iff]; right
            exact ⟨gu, us, rfl, hlbl, forall₂_map_reflect
              (P₁ := fun x => Mem (.tree (v + 1) Ys) x ∧ ¬ le (.tree (v + 1) Ys) (.var a zs) x)
              (P₂ := fun y => y ∈ ds) F
              (fun x y hx hy hxy => le_tree_iff.1 (ih_ds y hy x hx.1 hx.2 (le_tree_iff.2 hxy)))
              (fun x hx => ⟨hus x hx, not_le_child_of_not_le_fix hnu hx⟩)
              (fun _ h => h) hsub⟩
          | _ => simp [Mem] at hu
      | _ => simp [Mem] at ht
  exact
    { target := trimTree v raw
      wf := WF_trimTree fun Y hY => by
        rw [WF] at hWF
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
        simp only [raw, varRawYs, List.getElem_ofFn]
        have hWF_Z : ∀ i, WF (Z i) := fun i => by
          dsimp only [Z]; split_ifs with hi; exact (rZ i hi).wf; rw [WF]; trivial
        have hYk : WF (Ys.getD k .empty) := by
          by_cases hkl : k < Ys.length
          · rw [List.getD_eq_getElem _ _ hkl]; exact hWF.1 _ (List.getElem_mem hkl)
          · rw [List.getD_eq_default _ _ (not_lt.1 hkl), WF]; trivial
        split_ifs
        · exact WF_smartSum hYk (WF_wordsFrom hWF_Z 0 k)
        · exact hYk
      ord_lt := by
        rw [ord_trimTree, ord, ord]
        have hbig : ∀ x ∈ Ys.map ord, x < big := fun x hx => by
          obtain ⟨Y, _, rfl⟩ := List.mem_map.1 hx; exact ord_lt_big Y
        have hep : ω ^ oT (v + 1) (Ys.map ord) = oT (v + 1) (Ys.map ord) := oT_eps (v + 1) hbig
        have hZ_lt : ∀ k, ord (Z k) < ord (.tree (v + 1) Ys) := fun k => by
          dsimp only [Z]; split_ifs with hk
          · exact (rZ k hk).ord_lt
          · rw [ord, ord]; exact eps_pos hep
        refine oT_lt_cross (Nat.lt_succ_self v) hbig fun x hx => ?_
        obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
        simp only [raw, varRawYs, List.getElem_ofFn]
        have hYk_lt : ord (Ys.getD k .empty) < oT (v + 1) (Ys.map ord) := by
          by_cases hkl : k < Ys.length
          · rw [List.getD_eq_getElem _ _ hkl]
            exact lt_oT hbig (List.mem_map_of_mem (List.getElem_mem hkl))
          · rw [List.getD_eq_default _ _ (not_lt.1 hkl), ord]; exact eps_pos hep
        split_ifs
        · rw [ord_smartSum]
          exact nadd_lt_fix hep hYk_lt (by simpa [ord] using ord_wordsFrom_lt_oT (Nat.succ_pos v) hZ_lt 0 k)
        · exact hYk_lt
      map := F
      mem := fun u hu hnot => (Mem_trimTree_iff _).2 (hmem_raw u hu hnot)
      wt_le := hwt
      reflect := fun u t hu hnu ht hnt hle => hrefl t u hu hnu ht hnt (le_trimTree_iff.1 hle) }

/-! ## 5. Single-variable quantitative residual bound `resBound` -/

/-- Single-variable norm recurrence indexed by `s = z.wt + norm (ord Q)`. -/
def resBound : ℕ → ℕ
  | 0 => 1
  | s + 1 => (s + 4) * resBound s + 10 * s + 25

theorem resBound_pos (s : ℕ) : 1 ≤ resBound s := by cases s <;> simp [resBound]

theorem resBound_le_pow : ∀ s : ℕ, resBound s ≤ (s + 6) ^ (2 * s)
  | 0 => by simp [resBound]
  | s + 1 => by
    have ih := resBound_le_pow s
    set B := s + 7
    have hprev : resBound s ≤ B ^ (2 * s) := ih.trans (Nat.pow_le_pow_left (by omega) _)
    have hlin : 10 * s + 25 ≤ B ^ 2 := by dsimp only [B]; nlinarith
    have htail : (s + 4) * resBound s + (10 * s + 25) ≤ B ^ 2 * B ^ (2 * s) := by
      cases s with
      | zero => simp only [resBound, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, B]; omega
      | succ s' =>
        have hBp : B ^ 2 ≤ B ^ (2 * (s' + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : (s' + 5) * resBound (s' + 1) + B ^ 2 ≤ (s' + 6) * B ^ (2 * (s' + 1)) := by
          have := Nat.mul_le_mul_left (s' + 5) hprev; nlinarith
        have h2 : s' + 6 ≤ B ^ 2 := by dsimp only [B]; nlinarith
        exact (Nat.add_le_add_left hlin _).trans (h1.trans (Nat.mul_le_mul_right (B ^ (2 * (s' + 1))) h2))
    calc resBound (s + 1) = (s + 4) * resBound s + (10 * s + 25) := by simp [resBound]; omega
      _ ≤ B ^ 2 * B ^ (2 * s) := htail
      _ = B ^ (2 * (s + 1)) := by rw [← pow_add]; congr 1; omega

/-- **Quantitative Residual Theorem**: every `z` with `Mem Q z` has a weight-nonincreasing
residual `r : Residual Q z` with `norm (ord r.target) ≤ resBound s` for any `s ≥ z.wt + norm (ord Q)`. -/
theorem exists_residual : ∀ (s : ℕ) (Q : QO) (_hQ : WF Q) (z : Val) (_hz : Mem Q z),
    z.wt + norm (ord Q) ≤ s →
    ∃ r : Residual Q z, norm (ord r.target) ≤ resBound s := by
  intro s
  induction s with
  | zero => intro _ _ z _ hs; have := z.wt_pos; omega
  | succ s ih =>
    intro Q hQ z hz hs
    have hmul4 : 4 * resBound s ≤ (s + 4) * resBound s := Nat.mul_le_mul_right _ (by omega)
    cases Q with
    | empty => rw [Mem] at hz; exact hz.elim
    | sum A B =>
      have hAB := norm_ord_lt_sum hQ
      have hWF := hQ; rw [WF] at hWF
      cases z with
      | inl a =>
        rw [Mem] at hz
        obtain ⟨rA, hrA⟩ := ih A hWF.1 a hz (by simp only [Val.wt] at hs; omega)
        refine ⟨residualSumLeft hQ rA, ?_⟩
        have h1 := norm_ord_smartSum_le rA.target B
        simp only [residualSumLeft, resBound] at h1 ⊢; omega
      | inr b =>
        rw [Mem] at hz
        obtain ⟨rB, hrB⟩ := ih B hWF.2.1 b hz (by simp only [Val.wt] at hs; omega)
        refine ⟨residualSumRight hQ rB, ?_⟩
        have h1 := norm_ord_smartSum_le A rB.target
        simp only [residualSumRight, resBound] at h1 ⊢; omega
      | _ => simp [Mem] at hz
    | prod A B =>
      cases z with
      | pair a b =>
        rw [Mem] at hz
        obtain ⟨hA_lt, hB_lt⟩ := norm_ord_lt_prod hQ (ne_empty_of_mem hz.1) (ne_empty_of_mem hz.2)
        have hWF := hQ; rw [WF] at hWF
        have ha_pos := a.wt_pos; have hb_pos := b.wt_pos
        obtain ⟨rA, hrA⟩ := ih A hWF.1 a hz.1 (by simp only [Val.wt] at hs; omega)
        obtain ⟨rB, hrB⟩ := ih B hWF.2 b hz.2 (by simp only [Val.wt] at hs; omega)
        refine ⟨residualProd hQ rA rB, ?_⟩
        have h1 := norm_ord_smartSum_le (.prod rA.target B) (.prod A rB.target)
        have h2 := norm_ord_prod_le rA.target B
        have h3 := norm_ord_prod_le A rB.target
        simp only [residualProd, resBound]; omega
      | _ => simp [Mem] at hz
    | word A =>
      have hWFA : WF A := by rw [WF] at hQ; exact hQ
      cases z with
      | word w =>
        cases w with
        | nil =>
          refine ⟨residualWordNil A hWFA, ?_⟩
          simp only [residualWordNil, ord, norm_zero, resBound]
          have := resBound_pos s; omega
        | cons a zs =>
          rw [Mem] at hz
          have ha_mem : Mem A a := hz a (by simp)
          have hzs_mem : Mem (.word A) (.word zs) := by
            rw [Mem]; exact fun x hx => hz x (List.mem_cons_of_mem _ hx)
          have hA_lt := norm_ord_lt_word hWFA
          have ha_wt : a.wt < (Val.word (a :: zs)).wt := by simp only [Val.wt, Val.wtL]; omega
          have hzs_wt : (Val.word zs).wt < (Val.word (a :: zs)).wt := by
            have := a.wt_pos; simp only [Val.wt, Val.wtL]; omega
          obtain ⟨rA, hrA⟩ := ih A hWFA a ha_mem (by omega)
          obtain ⟨rZ, hrZ⟩ := ih (.word A) hQ (.word zs) hzs_mem (by omega)
          refine ⟨residualWordCons hWFA ha_mem rA rZ, ?_⟩
          have h1 := norm_ord_smartSum_le (.word rA.target) (.prod (.word rA.target) (.prod A rZ.target))
          have h2 := norm_ord_word_le rA.wf
          have h3 := norm_ord_prod_le (.word rA.target) (.prod A rZ.target)
          have h4 := norm_ord_prod_le A rZ.target
          simp only [residualWordCons, resBound]; omega
      | _ => simp [Mem] at hz
    | tree v Ys =>
      have hlen_Ys := length_le_norm_ord_tree hQ
      have hWFT := hQ; rw [WF] at hWFT
      cases z with
      | fix j f cs =>
        have hz' := hz; rw [Mem] at hz'; rcases hz' with ⟨hj_len, hf_mem, hcs_len, hcs_mem⟩
        have hfl_lt := norm_ord_lt_tree_getD hQ j
        have hWF_j : WF (Ys.getD j .empty) := by
          rw [List.getD_eq_getElem _ _ hj_len]; exact hWFT.1 _ (List.getElem_mem hj_len)
        have hf_wt : f.wt < (Val.fix j f cs).wt := by simp only [Val.wt]; omega
        obtain ⟨rF, hrF⟩ := ih (Ys.getD j .empty) hWF_j f hf_mem (by omega)
        have hchild : ∀ i (hi : i < cs.length),
            ∃ r : Residual (.tree v Ys) cs[i], norm (ord r.target) ≤ resBound s := fun i hi =>
          ih (.tree v Ys) hQ cs[i] (hcs_mem cs[i] (List.getElem_mem hi))
            (by have := Val.wt_lt_fix (j := j) (ℓ := f) (List.getElem_mem hi); omega)
        choose rC hrC using hchild
        refine ⟨residualFix hQ hz rF rC, ?_⟩
        let Zs : List QO := List.ofFn fun i : Fin cs.length => (rC i.val i.isLt).target
        let raw := fixRawYs Ys j rF.target Zs
        have hWF_Zs : ∀ Z ∈ Zs, WF Z := fun Z hZ => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hZ
          simp only [Zs, List.getElem_ofFn]; exact (rC i (by simpa [Zs] using hi)).wf
        have hM_Zs : ∀ Z ∈ Zs, norm (ord Z) ≤ resBound s := fun Z hZ => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hZ
          simp only [Zs, List.getElem_ofFn]; exact hrC i (by simpa [Zs] using hi)
        have hj_le_s : j ≤ s := by
          have h1 := Val.length_le_wtS cs
          have h2 := norm_pos (ord (.tree v Ys))
          simp only [Val.wt] at hs; omega
        have hsumZ_norm : norm (ord (sumL Zs)) ≤ j * resBound s + 1 := by
          have := norm_ord_sumL_le hM_Zs; simpa [Zs, hcs_len] using this
        have hWF_raw : ∀ Y ∈ raw, WF Y := fun Y hY => by
          cases j with
          | zero =>
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
            by_cases hk0 : k = 0
            · subst hk0; simpa [raw, fixRawYs] using rF.wf
            · simp only [raw, fixRawYs, List.getElem_set_ne (Ne.symm hk0)]
              exact hWFT.1 _ (List.getElem_mem (by simpa [raw, fixRawYs] using hk))
          | succ m =>
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
            have hWF_m : WF (Ys.getD m .empty) := by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact hWFT.1 _ (List.getElem_mem (by omega))
            by_cases hkm : k = m
            · subst k; simpa [raw, fixRawYs] using
                WF_smartSum hWF_m (by rw [WF]; exact ⟨hWF_j, WF_sumL hWF_Zs⟩)
            · simp only [raw, fixRawYs, List.getElem_set_ne (Ne.symm hkm)]
              by_cases hkm1 : k = m + 1
              · subst k; simpa using rF.wf
              · rw [List.getElem_set_ne (Ne.symm hkm1)]
                exact hWFT.1 _ (List.getElem_mem (by simp [raw, fixRawYs] at hk; omega))
        have hnorm_le_s : norm (ord (.tree v Ys)) ≤ s := by
          have := Val.wt_pos (.fix j f cs); omega
        have hM_raw : ∀ Y ∈ raw, norm (ord Y) ≤ (j + 1) * resBound s + 2 * s + 6 := fun Y hY => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
          have hraw_len : raw.length = Ys.length := fixRawYs_length Ys j rF.target Zs
          by_cases hkj : k = j
          · subst k
            have hget := fixRawYs_getD_eq hj_len rF.target Zs
            rw [List.getD_eq_getElem _ _ hk] at hget; rw [hget]
            have := Nat.mul_le_mul_right (resBound s) (show 1 ≤ j + 1 by omega); omega
          · cases j with
            | zero =>
              have hget := fixRawYs_getD_other Ys 0 rF.target Zs hkj (fun _ h => by omega)
              rw [List.getD_eq_getElem _ _ hk] at hget; rw [hget]
              have := norm_ord_lt_tree_getD hQ k; omega
            | succ m =>
              by_cases hkm : k = m
              · subst k
                have hget := fixRawYs_getD_pred hj_len rF.target Zs
                rw [List.getD_eq_getElem _ _ hk] at hget; rw [hget]
                have h1 := norm_ord_smartSum_le (Ys.getD m .empty) (.prod (Ys.getD (m + 1) .empty) (sumL Zs))
                have h2 := norm_ord_prod_le (Ys.getD (m + 1) .empty) (sumL Zs)
                have h3 := norm_ord_lt_tree_getD hQ m
                have h4 := norm_ord_lt_tree_getD hQ (m + 1)
                have := Nat.mul_le_mul_right (resBound s) (show m + 1 ≤ m + 1 + 1 by omega)
                omega
              · have hget := fixRawYs_getD_other Ys (m + 1) rF.target Zs hkj (fun _ hm => by omega)
                rw [List.getD_eq_getElem _ _ hk] at hget; rw [hget]
                have := norm_ord_lt_tree_getD hQ k; omega
        have hnorm := norm_ord_trimTree_le v hWF_raw hM_raw
        have hlen_raw : raw.length = Ys.length := fixRawYs_length Ys j rF.target Zs
        have hmul : (j + 1) * resBound s ≤ (s + 4) * resBound s := Nat.mul_le_mul_right _ (by omega)
        change norm (ord (trimTree v raw)) ≤ resBound (s + 1)
        refine hnorm.trans ?_
        simp only [resBound]
        omega
      | var a zs =>
        have hz' := hz; rw [Mem] at hz'; rcases hz' with ⟨ha_lt, hzs_mem⟩
        obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
        have hp_le : zs.length ≤ s := by
          have h1 := Val.length_le_wtL zs
          have h2 := norm_pos (ord (.tree (v' + 1) Ys))
          simp only [Val.wt] at hs; omega
        have hchild : ∀ k (hk : k < zs.length),
            ∃ r : Residual (.tree (v' + 1) Ys) zs[k], norm (ord r.target) ≤ resBound s := fun k hk =>
          ih (.tree (v' + 1) Ys) hQ zs[k] (hzs_mem zs[k] (List.getElem_mem hk))
            (by have := Val.wt_lt_var (a := a) (List.getElem_mem hk); omega)
        choose rZ hrZ using hchild
        refine ⟨residualVar hQ hz rZ, ?_⟩
        let Z : ℕ → QO := fun k => if hk : k < zs.length then (rZ k hk).target else .empty
        let raw := varRawYs Ys zs.length Z
        have hWF_Z : ∀ k, WF (Z k) := fun k => by
          dsimp only [Z]; split_ifs with hk; exact (rZ k hk).wf; rw [WF]; trivial
        have hM_Z : ∀ k, norm (ord (Z k)) ≤ resBound s := fun k => by
          dsimp only [Z]; split_ifs with hk
          · exact hrZ k hk
          · rw [ord, norm_zero]; exact resBound_pos s
        have hWF_raw : ∀ Y ∈ raw, WF Y := fun Y hY => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
          simp only [raw, varRawYs, List.getElem_ofFn]
          have hYk : WF (Ys.getD k .empty) := by
            by_cases hkl : k < Ys.length
            · rw [List.getD_eq_getElem _ _ hkl]; exact hWFT.1 _ (List.getElem_mem hkl)
            · rw [List.getD_eq_default _ _ (not_lt.1 hkl), WF]; trivial
          split_ifs
          · exact WF_smartSum hYk (WF_wordsFrom hWF_Z 0 k)
          · exact hYk
        have hM_raw : ∀ Y ∈ raw, norm (ord Y) ≤ s + s * (resBound s + 7) := fun Y hY => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
          simp only [raw, varRawYs, List.getElem_ofFn]
          have hYk_lt := norm_ord_lt_tree_getD hQ k
          split_ifs with hkp
          · have h1 := norm_ord_smartSum_le (Ys.getD k .empty) (wordsFrom Z 0 k)
            have h2 := norm_ord_wordsFrom_le hWF_Z hM_Z 0 k
            have h3 : (k + 1) * (resBound s + 7) ≤ s * (resBound s + 7) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          · omega
        have hnorm := norm_ord_trimTree_le v' hWF_raw hM_raw
        have hlen_raw : raw.length = max Ys.length zs.length := by simp [raw, varRawYs]
        have hmul : s * (resBound s + 7) = s * resBound s + 7 * s := by rw [Nat.mul_add, Nat.mul_comm s 7]
        have hmul2 : s * resBound s ≤ (s + 4) * resBound s := Nat.mul_le_mul_right _ (by omega)
        simpa only [residualVar, resBound] using hnorm.trans (by omega)
      | _ => simp [Mem] at hz

/-! ## 6. Encoding `T (Fin k)` into `.tree k []` and constant-norm first-step residual -/

/-- Direct encoding of `T (Fin k)` into `Val`. -/
def encT {k : ℕ} : T (Fin k) → Val
  | .node a cs => .var a.val (cs.map encT)

theorem Mem_encT {k : ℕ} : ∀ t : T (Fin k), Mem (.tree k []) (encT t)
  | .node a cs => by
    rw [encT, Mem]
    exact ⟨a.isLt, fun c hc => by obtain ⟨s, _, rfl⟩ := List.mem_map.1 hc; exact Mem_encT s⟩

private theorem t_size_pos {L : Type} (t : T L) : 1 ≤ t.size := by
  cases t; simp [T.size]

private theorem t_mem_size_le {L : Type} : ∀ {ls : List (T L)} {d : T L}, d ∈ ls → d.size ≤ T.sizeL ls
  | [], _, h => by simp at h
  | x :: ls, d, h => by
    simp only [T.sizeL]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := t_mem_size_le h; omega

theorem wt_encT {k : ℕ} (t : T (Fin k)) : (encT t).wt = 3 * t.size - 1 := by
  induction hn : t.size using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    cases t with
    | node a cs =>
      have hL : ∀ ls : List (T (Fin k)), (∀ c ∈ ls, c.size < n) →
          Val.wtL (ls.map encT) = 3 * T.sizeL ls := by
        intro ls hls
        induction ls with
        | nil => rfl
        | cons c ls ihls =>
          have hc := ih c.size (hls c (by simp)) c rfl
          have hp := t_size_pos c
          have htail := ihls (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, Val.wtL, T.sizeL] at hc htail ⊢; omega
      have hcs := hL cs (fun c hc => by have := t_mem_size_le hc; simp only [T.size] at hn; omega)
      simp only [T.size] at hn
      simp only [encT, Val.wt, hcs]; omega

private theorem Hig.to_inj_map {α : Type} {r : α → α → Prop} :
    ∀ {xs ys : List α}, Hig r xs ys →
      ∃ f : Fin xs.length → Fin ys.length, Function.Injective f ∧ ∀ i, r (xs.get i) (ys.get (f i))
  | [], _, _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => by
    cases h with
    | skip _ h' =>
      obtain ⟨f, hfinj, hf⟩ := Hig.to_inj_map h'
      exact ⟨fun i => (f i).succ, fun _ _ hab => hfinj (Fin.succ_inj.1 hab), fun i => by simpa using hf i⟩
    | cons hxy h' =>
      obtain ⟨f, hfinj, hf⟩ := Hig.to_inj_map h'
      refine ⟨Fin.cases 0 (fun i => (f i).succ), ?_, ?_⟩
      · intro a b hab
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ _ => exact absurd hab (Fin.succ_ne_zero _).symm
        | succ a' =>
          cases b using Fin.cases with
          | zero => exact absurd hab (Fin.succ_ne_zero _)
          | succ b' => exact congrArg Fin.succ (hfinj (Fin.succ_inj.1 hab))
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hxy
        | succ i' => simpa using hf i'

theorem emb_of_le_encT {k : ℕ} : ∀ {s t : T (Fin k)},
    le (.tree k []) (encT s) (encT t) → T.Emb s t := by
  intro s t
  induction hn : t.size using Nat.strong_induction_on generalizing s t with
  | ind n ih =>
    cases t with
    | node b ds =>
      intro hle
      rw [encT, le_tree_iff, TLe_var_iff] at hle
      rcases hle with ⟨d', hd', hsub⟩ | ⟨cs', hsu, hlist⟩
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
        have := t_mem_size_le hd; simp only [T.size] at hn
        exact .sub hd (ih d.size (by omega) rfl (le_tree_iff.2 hsub))
      · cases s with
        | node a cs =>
          rw [encT] at hsu
          injection hsu with hab hcs'
          subst hcs'
          have hab' : a = b := Fin.ext hab
          subst hab'
          obtain ⟨f, hfinj, hf⟩ := Hig.to_inj_map hlist
          let f' : Fin cs.length → Fin ds.length :=
            fun i => (f (i.cast (List.length_map ..).symm)).cast (List.length_map ..)
          refine .root a cs ds f' ?_ ?_
          · intro i j hij
            have h1 : f (i.cast (List.length_map ..).symm) = f (j.cast (List.length_map ..).symm) :=
              Fin.ext (by simpa [f'] using congrArg Fin.val hij)
            exact Fin.ext (by simpa using congrArg Fin.val (hfinj h1))
          · intro i
            have hfi := hf (i.cast (List.length_map ..).symm)
            simp only [List.get_eq_getElem, List.getElem_map] at hfi
            have hd_sz : (ds.get (f' i)).size < n := by
              have := t_mem_size_le (List.get_mem ds (f' i)); simp only [T.size] at hn; omega
            exact ih _ hd_sz rfl (le_tree_iff.2 (by simpa [f', List.get_eq_getElem] using hfi))

theorem badR_encT {k : ℕ} {xs : List (T (Fin k))} (h : BadR T.Emb xs) :
    BadR (le (.tree k [])) (xs.map encT) := fun i j hij hj hle => by
  have hj' : j < xs.length := by simpa using hj
  simp only [List.getElem_map] at hle
  exact h i j hij hj' (emb_of_le_encT hle)

/-! ## 7. $\vartheta$-free fuel pad `ω^d · α + ω^d` and transfinite induction -/

private theorem two_mul_add_six_le_pow : ∀ w : ℕ, 5 ≤ w → 2 * w + 6 ≤ 2 ^ w
  | 0, h => by omega
  | w + 1, h => by
    by_cases hw : w = 4
    · subst hw; decide
    · have ih := two_mul_add_six_le_pow w (by omega); rw [pow_succ' 2 w]; omega

private theorem four_sq_add_four_le_fgh2 : ∀ w : ℕ, 6 ≤ w → 4 * w ^ 2 + 4 ≤ fgh 2 w := by
  intro w hw; rw [fgh_two]
  have hpow : 4 * w + 1 ≤ 2 ^ w := by
    induction w with
    | zero => omega
    | succ w ih =>
      by_cases h5 : w = 5
      · subst h5; decide
      · have := ih (by omega); rw [pow_succ' 2 w]; omega
  nlinarith

private theorem fgh3_dominates_resBound {w : ℕ} (hw : 40 ≤ w) :
    4 * resBound (2 * w) + 40 ≤ fgh 3 w := by
  have h1 : resBound (2 * w) ≤ (2 * w + 6) ^ (4 * w) := by
    simpa [show 2 * (2 * w) = 4 * w by omega] using resBound_le_pow (2 * w)
  have h2 : (2 * w + 6) ^ (4 * w) ≤ 2 ^ (4 * w ^ 2) := by
    calc (2 * w + 6) ^ (4 * w) ≤ (2 ^ w) ^ (4 * w) :=
          Nat.pow_le_pow_left (two_mul_add_six_le_pow w (by omega)) _
      _ = 2 ^ (w * (4 * w)) := (pow_mul 2 w (4 * w)).symm
      _ = 2 ^ (4 * w ^ 2) := by congr 1; ring
  have h3 : 4 * resBound (2 * w) + 40 ≤ 2 ^ (4 * w ^ 2 + 4) := by
    have h40 : 40 ≤ 12 * 2 ^ (4 * w ^ 2) := by
      have : 4 ≤ 2 ^ (4 * w ^ 2) :=
        (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
      omega
    have h16 : 16 * 2 ^ (4 * w ^ 2) = 2 ^ (4 * w ^ 2 + 4) := by rw [pow_add]; norm_num; ring
    omega
  have hexp := four_sq_add_four_le_fgh2 w (by omega)
  have hstep2 : 2 ^ (4 * w ^ 2 + 4) ≤ (fgh 2)^[2] w := by
    have hpos : 1 ≤ fgh 2 w := by have := fgh_two_infl (z := w) (by omega); omega
    calc 2 ^ (4 * w ^ 2 + 4) ≤ 2 ^ (fgh 2 w) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ 2 ^ (fgh 2 w) * fgh 2 w := Nat.le_mul_of_pos_right _ hpos
      _ = fgh 2 (fgh 2 w) := (fgh_two _).symm
      _ = (fgh 2)^[2] w := rfl
  exact h3.trans (hstep2.trans (iter_mono (fun _ hz => fgh_two_infl hz) (by omega) (by omega)))

/-- **Transfinite Induction for Controlled Bad Sequences in any `NQO`** (for any fundamental-sequence
system satisfying global regularity and additive `ω^d`-padding).
Bounds the length of any `3`-linearly controlled bad sequence directly by
`H_{ω^3 · ord Q + ω^3}(w)`. -/
theorem nqo_bad_length_le_of_step {fs : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy fs α x = hardy fs β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy fs (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy fs (ω ^ (d : Ordinal.{0}) * α) (fgh d x)) :
    ∀ (α : Ordinal.{0}) (Q : QO), WF Q → ord Q = α →
      ∀ (s : List Val) (w : ℕ),
        4 * norm α + 40 ≤ w →
        (∀ u ∈ s, Mem Q u) →
        (∀ i (hi : i < s.length), s[i].wt ≤ w + 3 * i) →
        BadR (le Q) s →
        w + s.length ≤ hardy fs (ω ^ (3 : Ordinal.{0}) * α + ω ^ (3 : Ordinal.{0})) w := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro Q hQ hord s w hw hmem hwt hbad
    cases s with
    | nil => simpa using le_hardy fs _ w
    | cons z tail =>
      have hz_mem : Mem Q z := hmem z (by simp)
      have hz_wt : z.wt ≤ w := by simpa using hwt 0 (Nat.succ_pos _)
      obtain ⟨r, hr_norm⟩ := exists_residual (2 * w) Q hQ z hz_mem (by rw [hord]; omega)
      have hnot : ∀ j (hj : j < tail.length), ¬ le Q z tail[j] := fun j hj =>
        (badR_cons.1 hbad).1 tail[j] (List.getElem_mem hj)
      let tail' : List Val := tail.map r.map
      have hmem' : ∀ u ∈ tail', Mem r.target u := fun u hu => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        exact r.mem tail[j] (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem hj))) (hnot j hj)
      have hbad' : BadR (le r.target) tail' := fun a b hab hb => by
        have hb' : b < tail.length := by simpa [tail'] using hb
        have ha' : a < tail.length := hab.trans hb'
        simp only [tail', List.getElem_map]
        intro hle
        exact hbad (a + 1) (b + 1) (Nat.add_lt_add_right hab 1) (by simpa using hb')
          (r.reflect _ _ (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem ha'))) (hnot a ha')
            (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem hb'))) (hnot b hb') hle)
      have hα_lt : α < limitOrdinal := hord ▸ ord_lt_top Q
      have hω3_lt : ω ^ (3 : Ordinal.{0}) < limitOrdinal := finite_power_lt_top 3
      have hmul_lt : ω ^ (3 : Ordinal.{0}) * α < limitOrdinal := by
        have hm := isPrincipal_mul_omega0_opow_opow limitOrdinal
        rw [top_epsilon, top_epsilon] at hm; exact hm hω3_lt hα_lt
      have hblock : hardy fs (ω ^ (3 : Ordinal.{0}) * α + ω ^ (3 : Ordinal.{0})) w =
          hardy fs (ω ^ (3 : Ordinal.{0}) * α) (fgh 3 w) := by
        simpa only [Nat.cast_ofNat] using hadd (d := 3) (α := α) (by simpa using hmul_lt) w
      set y := fgh 3 w
      have hy_ge : 4 * norm (ord r.target) + 40 ≤ y := by
        have := fgh3_dominates_resBound (w := w) (by omega); omega
      have hy_step : w + 3 ≤ y := by
        have h1 : fgh 2 w ≤ y :=
          iter_mono (fun _ hz => fgh_two_infl hz) (by omega) (show 1 ≤ w by omega)
        have h2 := four_sq_add_four_le_fgh2 w (by omega)
        nlinarith
      have hord_lt : ord r.target < α := hord ▸ r.ord_lt
      have hpad_le : ω ^ (3 : Ordinal.{0}) * ord r.target + ω ^ (3 : Ordinal.{0}) ≤
          ω ^ (3 : Ordinal.{0}) * α := by
        rw [show ω ^ (3 : Ordinal.{0}) * ord r.target + ω ^ (3 : Ordinal.{0}) =
          ω ^ (3 : Ordinal.{0}) * (ord r.target + 1) by rw [mul_add, mul_one]]
        exact mul_le_mul_right (Order.add_one_le_of_lt hord_lt) _
      obtain ⟨w', hw'_ge, hgo⟩ : ∃ w', y ≤ w' ∧
          hardy fs (ω ^ (3 : Ordinal.{0}) * α) y =
            hardy fs (ω ^ (3 : Ordinal.{0}) * ord r.target + ω ^ (3 : Ordinal.{0})) w' := by
        rcases hpad_le.eq_or_lt with heq | hlt
        · exact ⟨y, le_rfl, by rw [heq]⟩
        · have hnorm_pad : norm (ω ^ (3 : Ordinal.{0}) * ord r.target + ω ^ (3 : Ordinal.{0})) ≤ y := by
            have hn := norm_omega_pow_mul_add 3 (ord r.target)
            have h7 : norm (ω ^ (3 : Ordinal.{0})) = 7 := by simpa using norm_omega_pow 3
            simp only [Nat.cast_ofNat] at hn
            rw [h7] at hn; omega
          obtain ⟨w', hw', hhit_eq⟩ := hhit hmul_lt hlt hnorm_pad
          exact ⟨w', hw'.le, hhit_eq⟩
      have hwt' : ∀ i (hi : i < tail'.length), tail'[i].wt ≤ w' + 3 * i := fun i hi => by
        have hi' : i < tail.length := by simpa [tail'] using hi
        simp only [tail', List.getElem_map]
        have h1 := r.wt_le tail[i] (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem hi'))) (hnot i hi')
        have h2 := hwt (i + 1) (by simpa using hi')
        simp only [List.getElem_cons_succ] at h2
        omega
      have hrec := ih (ord r.target) hord_lt r.target r.wf rfl tail' w' (by omega) hmem' hwt' hbad'
      rw [hblock.trans hgo]
      simp only [List.length_cons, List.length_map, tail'] at hrec ⊢
      omega

theorem nqo_bad_length_le_of_goodFS {fs : LimitSteps} (hfs : GoodFS fs) :
    ∀ (α : Ordinal.{0}) (Q : QO), WF Q → ord Q = α →
      ∀ (s : List Val) (w : ℕ),
        4 * norm α + 40 ≤ w →
        (∀ u ∈ s, Mem Q u) →
        (∀ i (hi : i < s.length), s[i].wt ≤ w + 3 * i) →
        BadR (le Q) s →
        w + s.length ≤ hardy fs (ω ^ (3 : Ordinal.{0}) * α + ω ^ (3 : Ordinal.{0})) w :=
  nqo_bad_length_le_of_step hfs.hit_norm hfs.add_block

theorem nqo_bad_length_le :
    ∀ (α : Ordinal.{0}) (Q : QO), WF Q → ord Q = α →
      ∀ (s : List Val) (w : ℕ),
        4 * norm α + 40 ≤ w →
        (∀ u ∈ s, Mem Q u) →
        (∀ i (hi : i < s.length), s[i].wt ≤ w + 3 * i) →
        BadR (le Q) s →
        w + s.length ≤ hardy semSteps (ω ^ (3 : Ordinal.{0}) * α + ω ^ (3 : Ordinal.{0})) w :=
  nqo_bad_length_le_of_step sem_hit_hardy sem_add_block

end
end TreeLean.Semantic.NQO
