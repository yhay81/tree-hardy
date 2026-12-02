import TreeLean.Ordinal.PublishedCollapse
import TreeLean.Ordinal.HardyRun
import TreeLean.Proof.Invariants
import TreeLean.Check.Small
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Core syntactic definitions for hereditary `ϑ`-terms, written terms, and Hardy runs

This file defines:
* `BadR` (bad sequences for a relation) and basic bad-sequence combinators (`append_badWL`,
  `child_emb`, `wrap`, `wrap_reflect`);
* `VT`, the 3-constructor syntax tree for hereditary base-`Ω` polynomials (interpreted by
  `FDW.Codes.raw` as `ϑ(Ω^ω · q + ∑ Ω^j · α_j)`);
* `PublishedHardy.Term`, the written-term grammar of Definition 5.1 with its size `cost`;
* `FDW.Hits`, `FDW.LocalRegular`, `FDW.states`, `FDW.runBudget`, and `PublishedHardy.clock_blocks_of_pair`.
-/

namespace TreeLean

/-! ## Bad sequences for a general relation -/

def BadR {X : Type} (le : X → X → Prop) (l : List X) : Prop :=
  ∀ i j, (hij : i < j) → (hj : j < l.length) → ¬ le (l[i]'(Nat.lt_trans hij hj)) l[j]

theorem T.map_node {L L' : Type} (g : L → L') (a : L) (ts : List (T L)) :
    T.map g (T.node a ts) = T.node (g a) (ts.map (T.map g)) := by
  rw [T.map, T.mapL_eq]

theorem emb_map {L L' : Type} (g : L → L') {s t : T L} (e : T.Emb s t) :
    T.Emb (T.map g s) (T.map g t) := by
  induction e with
  | @sub s b ts t hm _ ih =>
    rw [T.map_node]
    exact T.Emb.sub (List.mem_map_of_mem hm) ih
  | root a ss ts f hf _ ih =>
    rw [T.map_node, T.map_node]
    refine T.Emb.root (g a) _ _ (fun i => Fin.cast (by simp) (f (Fin.cast (by simp) i)))
      (fun i j hij => ?_) (fun i => ?_)
    · have h1 : f (Fin.cast (by simp) i) = f (Fin.cast (by simp) j) := Fin.cast_injective _ hij
      exact Fin.cast_injective _ (hf h1)
    · simpa using ih (Fin.cast (by simp) i)

theorem map_map_eq {L L' : Type} (g : L → L') (h : L' → L) (hgh : ∀ x, h (g x) = x) :
    ∀ t : T L, T.map h (T.map g t) = t
  | .node a ts => by
    rw [T.map_node, T.map_node, hgh, List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id ts]
    exact List.map_congr_left (fun t _ => map_map_eq g h hgh t)

theorem not_emb_map {L L' : Type} (g : L → L') (h : L' → L) (hgh : ∀ x, h (g x) = x)
    {s t : T L} (hn : ¬ T.Emb s t) : ¬ T.Emb (T.map g s) (T.map g t) := fun e => by
  have := emb_map h e
  rw [map_map_eq g h hgh, map_map_eq g h hgh] at this
  exact hn this

theorem cnt_map_avoid {L L' : Type} [DecidableEq L'] (g : L → L') (ℓ : L') (hℓ : ∀ x, g x ≠ ℓ) :
    ∀ t : T L, cnt ℓ (T.map g t) = 0 := by
  intro t
  induction t using T.rec (motive_2 := fun ts => cntL ℓ (T.mapL g ts) = 0) with
  | node a ts ih => rw [T.map, cnt, ih]; simp [hℓ a]
  | nil => rfl
  | cons t ts ih1 ih2 => rw [T.mapL, cntL, ih1, ih2]

theorem badR_cons {X : Type} {le : X → X → Prop} {x : X} {xs : List X} :
    BadR le (x :: xs) ↔ (∀ y ∈ xs, ¬ le x y) ∧ BadR le xs := by
  constructor
  · intro h
    refine ⟨fun y hy => ?_, fun i j hij hj => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact h 0 (j + 1) (Nat.zero_lt_succ j) (by simp [hj])
    · exact h (i + 1) (j + 1) (Nat.succ_lt_succ hij) (by simp [hj])
  · rintro ⟨hx, ht⟩ i j hij hj
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j => exact hx _ (List.getElem_mem (by simpa using hj))
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact ht i j (Nat.lt_of_succ_lt_succ hij) (by simpa using hj)

/-! ## Tree-embedding utilities for bad sequences -/

namespace OrdinaryDiagonal

theorem append_badWL {L : Type} {n : ℕ} {xs ys : List (T L)}
    (hx : BadWL n xs) (hy : BadWL (n + xs.length) ys)
    (hcross : ∀ s ∈ xs, ∀ t ∈ ys, ¬ T.Emb s t) : BadWL n (xs ++ ys) := by
  constructor
  · intro i hi
    by_cases hi' : i < xs.length
    · rw [List.getElem_append_left hi']; exact hx.size_le i hi'
    · simp only [List.length_append] at hi
      rw [List.getElem_append_right (by omega)]
      have := hy.size_le (i - xs.length) (by omega)
      omega
  · intro i j hj hij
    simp only [List.length_append] at hj
    by_cases hj' : j < xs.length
    · rw [List.getElem_append_left (hij.trans hj'), List.getElem_append_left hj']
      exact hx.no_emb i j hj' hij
    · rw [List.getElem_append_right (by omega : xs.length ≤ j)]
      by_cases hi' : i < xs.length
      · rw [List.getElem_append_left hi']
        exact hcross _ (List.getElem_mem _) _ (List.getElem_mem _)
      · rw [List.getElem_append_right (by omega : xs.length ≤ i)]
        exact hy.no_emb _ _ (by omega) (by omega)

theorem child_emb {L : Type} {s t : T L} (h : T.Emb s t) :
    ∀ a cs, s = .node a cs → ∀ c ∈ cs, T.Emb c t := by
  induction h with
  | sub hm _ ih => exact fun a cs he c hc => .sub hm (ih a cs he c hc)
  | root a ss ts f _ he _ =>
    rintro _ _ heq c hc
    cases heq
    obtain ⟨i, rfl⟩ := List.get_of_mem hc
    exact .sub (List.get_mem _ _) (he i)

def wrap {L : Type} (a : L) (s : T L) : T L := .node a [s]

theorem wrap_reflect {L : Type} (a : L) {s t : T L}
    (h : T.Emb (wrap a s) (wrap a t)) : T.Emb s t := by
  cases h with
  | sub hm he =>
    obtain rfl := List.mem_singleton.mp hm
    exact child_emb he _ _ rfl _ (by simp)
  | root _ _ _ f _ he =>
    have h := he 0
    rw [Fin.eq_zero (f 0)] at h
    exact h

end OrdinaryDiagonal

/-! ## Hereditary base-`Ω` polynomial syntax trees -/

/-- Parse tree for a hereditary base-`Ω` polynomial: `phi q A g` stores the coefficient `q`
of `Ω^ω`, the positive-power digits `A` (most significant first), and the constant digit `g`. -/
inductive VT where
  | zero : VT
  | add : VT → VT → VT
  | phi : ℕ → List VT → VT → VT
  deriving Inhabited

namespace VT

def isPhi : VT → Bool
  | phi _ _ _ => true
  | _ => false

def lead : VT → VT
  | add p _ => p
  | t => t

def one : VT := phi 0 [] zero

def succ (t : VT) : VT := add t one

/-- Structural induction principle for `VT`. -/
theorem ind {P : VT → Prop}
    (hz : P zero)
    (ha : ∀ p r, P p → P r → P (add p r))
    (hp : ∀ ℓ args last, (∀ a ∈ args, P a) → P last → P (phi ℓ args last)) :
    ∀ t, P t
  | zero => hz
  | add p r => ha p r (ind hz ha hp p) (ind hz ha hp r)
  | phi ℓ args last =>
    hp ℓ args last (fun a h =>
      have : sizeOf a < sizeOf (phi ℓ args last) := by
        have := List.sizeOf_lt_of_mem h; simp only [phi.sizeOf_spec]; omega
      ind hz ha hp a) (ind hz ha hp last)
termination_by t => sizeOf t

def levOK (K : ℕ) : VT → Bool
  | zero => true
  | add p r => levOK K p && levOK K r
  | phi ℓ args last => decide (ℓ ≤ K) && (args.map (levOK K)).all id && levOK K last
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

end VT

theorem size_zero_lt (ℓ : ℕ) (args : List VT) (last : VT) :
    sizeOf VT.zero < sizeOf (VT.phi ℓ args last) := by
  have h : 1 ≤ sizeOf last := by cases last <;> simp <;> omega
  simp only [VT.zero.sizeOf_spec, VT.phi.sizeOf_spec]; omega

theorem size_arg_lt {ℓ : ℕ} {args : List VT} {γ x : VT} (hx : x ∈ args) :
    sizeOf x < sizeOf (VT.phi ℓ args γ) := by
  have := List.sizeOf_lt_of_mem hx
  simp only [VT.phi.sizeOf_spec]; omega

theorem size_last_lt (ℓ : ℕ) (args : List VT) (last : VT) :
    sizeOf last < sizeOf (VT.phi ℓ args last) := by
  simp only [VT.phi.sizeOf_spec]; omega

theorem mem_pad {p : ℕ} {A : List VT} {x : VT} (h : x ∈ List.replicate p VT.zero ++ A) :
    x = VT.zero ∨ x ∈ A := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl (List.eq_of_mem_replicate h)
  · exact Or.inr h

/-! ## Written terms and their costs (Definition 5.1) -/

namespace PublishedHardy

inductive Term (relative : Bool := false) where
  | zero
  | add (a b : Term relative)
  | theta (a : Term relative)
  | digit (exponent coefficient tail : Term relative)
  | marker (enabled : relative = true) (q : ℕ) (tail : Bool)
  | row (enabled : relative = true) (q d : ℕ) (repeatAtZero : Bool) (coefficient : Term relative)
  deriving Inhabited

def cost {relative : Bool} : Term relative → ℕ
  | .marker .. => 2
  | .row _ _ d _ c => max (d + 1) (cost c)
  | .zero => 1
  | .add a b => 1 + cost a + cost b
  | .theta a => 1 + cost a
  | .digit e c r => 1 + cost e + cost c + cost r

theorem cost_pos {relative : Bool} (t : Term relative) : 0 < cost t := by
  cases t with
  | marker _ _ _ => simp [cost]
  | row _ _ d _ _ => simp [cost]
  | zero => simp [cost]
  | add _ _ => simp [cost]
  | theta _ => simp [cost]
  | digit _ _ _ => simp [cost]

def numeral : ℕ → Term
  | 0 => .zero
  | n + 1 => .add (numeral n) (.theta .zero)

@[simp] theorem cost_numeral (n : ℕ) : cost (numeral n) = 3 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral, cost, ih]; omega

def poly : List Term → Term
  | [] => .zero
  | .zero :: xs => poly xs
  | a :: xs => .digit (numeral xs.length) a (poly xs)

/-- Any bad list with budget `g(i)` can be padded to a bad list with unit growth
when one-colour clocks can pay the next budget `A(i+1)`. -/
theorem clock_blocks_of_pair {L K : Type} (pair : T L → T Unit → T K)
    (size_pair : ∀ t c, (pair t c).size = 1 + t.size + c.size)
    (reflect_pair : ∀ {t u c d}, T.Emb (pair t c) (pair u d) → T.Emb t u ∧ T.Emb c d)
    (g A : ℕ → ℕ) (hA : Monotone A)
    (hroom : ∀ k, 4 * (g k + k + 10) ≤ A k) (n : ℕ)
    (hclock : ∀ M ≥ n, ∃ cs : List (T Unit), BadWL M cs ∧ A (M + 1) ≤ cs.length)
    (xs : List (T L)) (k b : ℕ) (hn : n ≤ k) (hb : A k ≤ b)
    (hsize : ∀ j (hj : j < xs.length), xs[j].size ≤ g (k + j))
    (hbad : ∀ i j (hj : j < xs.length) (hij : i < j),
      ¬ T.Emb (xs[i]'(hij.trans hj)) xs[j]) :
    ∃ ys, BadWL b ys ∧ xs.length ≤ ys.length ∧
      ∀ y ∈ ys, ∃ t ∈ xs, ∃ c, y = pair t c := by
  induction xs generalizing k b with
  | nil => exact ⟨[], ⟨by simp, by simp⟩, le_rfl, by simp⟩
  | cons t ts ih =>
    have ht : t.size ≤ g k := by
      have hh := hsize 0 (by simp)
      change t.size ≤ g (k + 0) at hh
      exact hh
    have hr := hroom k
    let M := b / 2
    have hkm : k ≤ M := by dsimp [M]; omega
    obtain ⟨cs, hcs, hc⟩ := hclock M (hn.trans hkm)
    let block := cs.map (pair t)
    have hlen : block.length = cs.length := by simp [block]
    have block_ok : BadWL b block := by
      constructor
      · intro j hj
        have h := hcs.size_le j (hlen ▸ hj)
        simp only [block, List.getElem_map, size_pair]
        dsimp [M] at *; omega
      · intro i j hj hij he
        simp only [block, List.getElem_map] at he
        exact hcs.no_emb i j (hlen ▸ hj) hij (reflect_pair he).2
    have hnext : A (k + 1) ≤ b + block.length :=
      (hA (Nat.add_le_add_right hkm 1)).trans (by omega)
    obtain ⟨tail, htail, htail_len, hkeys⟩ := ih (k + 1) (b + block.length)
      (by omega) hnext (fun j hj => by
        have hh := hsize (j + 1) (by simpa using hj)
        change ts[j].size ≤ g (k + (j + 1)) at hh
        rwa [show k + 1 + j = k + (j + 1) by omega])
      (fun i j hj hij => hbad (i + 1) (j + 1) (by simpa using hj) (by omega))
    have hcross : ∀ u ∈ block, ∀ v ∈ tail, ¬ T.Emb u v := by
      intro u hu v hv he
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hu
      obtain ⟨t', ht', c', rfl⟩ := hkeys v hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
      exact hbad 0 (j + 1) (by simpa using hj) (by omega) (reflect_pair he).1
    refine ⟨block ++ tail, OrdinaryDiagonal.append_badWL block_ok htail hcross, ?_, ?_⟩
    · have := hroom (M + 1)
      simp only [List.length_cons, List.length_append]; omega
    · intro y hy
      rcases List.mem_append.1 hy with h | h
      · obtain ⟨c, _, rfl⟩ := List.mem_map.1 h
        exact ⟨t, by simp, c, rfl⟩
      · obtain ⟨w, hw, c, rfl⟩ := hkeys y h
        exact ⟨w, List.mem_cons_of_mem _ hw, c, rfl⟩

end PublishedHardy

/-! ## Denotation, Hardy hits, traces, and primitive-recursive budgets -/

namespace FDW
open Ordinal Order Theta PublishedHardy OrdinaryDiagonal
noncomputable section

def denote : Term → Ordinal.{0}
  | .zero => 0
  | .add a b => denote a + denote b
  | .theta a => collapse (denote a)
  | .digit e c t => big ^ denote e * denote c + denote t

def argument (q : ℕ) (l : List Ordinal.{0}) := weight * (q + 1 : ℕ) + pack l

theorem argument_ge_big (q : ℕ) (l : List Ordinal.{0}) : big ≤ argument q l :=
  (big_le_weight_mul_succ q).trans le_self_add

@[simp] theorem denote_numeral (n : ℕ) : denote (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral, denote, ih, collapse_zero, Nat.cast_succ]

theorem denote_poly (l : List Term) : denote (poly l) = pack (l.map denote) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> try contradiction
    all_goals simp only [poly, List.map_cons, pack, List.length_map, denote, denote_numeral,
      opow_natCast, mul_zero, zero_add, ih]

def localTerm : Term → Prop
  | .zero => True
  | .add a b => localTerm a ∧ localTerm b
  | .theta a => localTerm a ∧ denote a ≤ endpoint
  | .digit e c t => localTerm e ∧ localTerm c ∧ localTerm t

theorem local_numeral (n : ℕ) : localTerm (numeral n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, trivial, zero_le⟩

/-- Lift an ordinary written term into the relative term grammar. -/
def liftTerm : Term false → Term true
  | .zero => .zero
  | .add a b => .add (liftTerm a) (liftTerm b)
  | .theta a => .theta (liftTerm a)
  | .digit e c t => .digit (liftTerm e) (liftTerm c) (liftTerm t)
  | .marker h _ _ => nomatch h
  | .row h _ _ _ _ => nomatch h

@[simp] theorem cost_liftTerm (t : Term false) : cost (liftTerm t) = cost t := by
  induction t with
  | zero => rfl
  | add _ _ ia ib => simp [liftTerm, cost, ia, ib]
  | theta _ ia => simp [liftTerm, cost, ia]
  | digit _ _ _ ie ic it => simp [liftTerm, cost, ie, ic, it]
  | marker h _ _ => nomatch h
  | row h _ _ _ _ => nomatch h

inductive Hits (s : LimitSteps) : Ordinal.{0} → ℕ → Ordinal.{0} → ℕ → Prop
  | refl (a n) : Hits s a n a n
  | succ {a b n m} : Hits s a (n + 1) b m → Hits s (a + 1) n b m
  | limit {a b n m} (ha : IsSuccLimit a) : Hits s (s.bracket a n) n b m → Hits s a n b m

theorem Hits.trans {s : LimitSteps} {a b c n m k}
    (h : Hits s a n b m) (h' : Hits s b m c k) : Hits s a n c k := by
  induction h with
  | refl => exact h'
  | succ _ ih => exact .succ (ih h')
  | limit ha _ ih => exact .limit ha (ih h')

theorem Hits.same_output {s : LimitSteps} {a b n m} (h : Hits s a n b m) :
    hardy s a n = hardy s b m := by
  induction h with
  | refl => rfl
  | succ _ ih => rw [hardy_succ, ih]
  | limit ha _ ih => rw [hardy_limit s ha, ih]

theorem hit_tail (s : LimitSteps) (a : Ordinal.{0}) (n k : ℕ) :
    Hits s (a + k) n a (n + k) := by
  induction k generalizing n with
  | zero => simp; exact .refl ..
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact .succ (by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using ih (n + 1))

def LocalRegular (s : LimitSteps) : Prop :=
  ∀ t, localTerm t → ∀ a ≤ limitOrdinal, IsSuccLimit a → denote t < a →
    ∀ n ≥ cost t, denote t ≤ s.bracket a n

theorem hits_term (s : LimitSteps) (reg : LocalRegular s) {t a n} (ht : localTerm t)
    (ha : a ≤ limitOrdinal) (hle : denote t ≤ a) (hn : cost t ≤ n) :
    ∃ m ≥ n, Hits s a n (denote t) m := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero =>
    rw [le_zero_iff.1 hle]; exact ⟨_, le_rfl, .refl ..⟩
  | add_one a ih =>
    rcases hle.lt_or_eq with h | he
    · obtain ⟨m, hm, hh⟩ := ih ((lt_add_one a).le.trans ha) (lt_succ_iff.1 h) (hn.trans (Nat.le_succ _))
      exact ⟨m, (Nat.le_succ _).trans hm, .succ hh⟩
    · rw [he]; exact ⟨_, le_rfl, .refl ..⟩
  | limit a hl ih =>
    rcases hle.lt_or_eq with h | he
    · obtain ⟨m, hm, hh⟩ := ih _ (s.lt a hl n) ((s.lt a hl n).le.trans ha) (reg t ht a ha hl h n hn) hn
      exact ⟨m, hm, .limit hl hh⟩
    · rw [he]; exact ⟨_, le_rfl, .refl ..⟩

/-- Nonterminal states along the Hardy computation from `(a, n)`. -/
def states (s : LimitSteps) (a : Ordinal.{0}) : ℕ → List Ordinal.{0} :=
  a.limitRecOn (motive := fun _ => ℕ → List Ordinal.{0}) (fun _ => [])
    (fun b f n => (b + 1) :: f (n + 1))
    (fun b hb ih n => b :: ih _ (s.lt b hb n) n)

theorem states_spec (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ) :
    hardy s a n ≤ n + (states s a n).length ∧ (states s a n).Pairwise (· > ·) ∧
    ∀ b ∈ states s a n, b ≤ a := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => simp [states]
  | add_one a ih =>
    obtain ⟨hh, hp, hb⟩ := ih (n + 1)
    simp only [states, limitRecOn_add_one] at *
    rw [hardy_succ]
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using hh,
      List.pairwise_cons.2 ⟨fun b h => (hb b h).trans_lt (lt_add_one a), hp⟩, ?_⟩
    intro b h; rcases List.mem_cons.1 h with rfl | h
    · exact le_rfl
    · exact (hb b h).trans (lt_add_one a).le
  | limit a hl ih =>
    obtain ⟨hh, hp, hb⟩ := ih _ (s.lt a hl n) n
    simp only [states, limitRecOn_limit _ _ _ _ hl] at *
    rw [hardy_limit s hl]
    refine ⟨hh.trans (Nat.add_le_add_left (Nat.le_succ _) _),
      List.pairwise_cons.2 ⟨fun b h => (hb b h).trans_lt (s.lt a hl n), hp⟩, ?_⟩
    intro b h; rcases List.mem_cons.1 h with rfl | h
    · exact le_rfl
    · exact (hb b h).trans (s.lt a hl n).le

theorem mapped_bad {L K : Type} (f : L → K) (g : K → L) (h : ∀ x, g (f x) = x)
    {m : ℕ} {xs : List (T L)} (hx : BadWL m xs) : BadWL m (xs.map (T.map f)) := by
  constructor
  · intro i hi; simpa only [List.getElem_map, size_map] using hx.size_le i (by simpa using hi)
  · intro i j hj hij
    simp only [List.getElem_map]
    exact not_emb_map f g h (hx.no_emb i j (by simpa using hj) hij)

theorem clock_prefix_with_labels {r : ℕ} (n : ℕ) (hr : n < r) {xs : List (T Unit)} (hx : BadWL n xs) :
    TREEge r (n + xs.length) := by
  let lab (i : Fin n) : Fin r := ⟨i.val, by omega⟩
  let clock : Unit → Fin r := fun _ => ⟨n, by omega⟩
  let pre := List.ofFn fun i : Fin n => T.leaf (lab i)
  have hp : BadWL 0 pre := by
    constructor
    · intro i hi; simp [pre, T.size, T.sizeL]
    · intro i j hj hij he
      have h := cnt_mono (lab ⟨i, by simpa [pre] using hij.trans hj⟩) he
      simp only [pre, List.getElem_ofFn, cnt, cntL, add_zero] at h
      have hne : lab ⟨i, by simpa [pre] using hij.trans hj⟩ ≠ lab ⟨j, by simpa [pre] using hj⟩ :=
        fun e => hij.ne (congrArg Fin.val e)
      simp [Ne.symm hne] at h
  have ht : BadWL (0 + pre.length) (xs.map (T.map clock)) := by
    simpa only [pre, List.length_ofFn, Nat.zero_add] using mapped_bad clock (fun _ => ()) (by simp) hx
  have hh := append_badWL hp ht (fun u hu v hv he => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hv
    have hc := cnt_mono (lab i) he
    rw [cnt_map_avoid clock (lab i) (by intro a h; exact i.isLt.ne' (congrArg Fin.val h)) x] at hc
    simp [cnt, cntL] at hc)
  exact ⟨_, ⟨fun i hi => by simpa using hh.size_le i hi, hh.no_emb⟩, by simp [pre]⟩

def runBudget (seed : ℕ → ℕ) (step : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (seed 0) (fun k u => max (seed (k + 1)) (max u (step u k)))

theorem runBudget_mono (seed : ℕ → ℕ) (step : ℕ → ℕ → ℕ) : Monotone (runBudget seed step) :=
  monotone_nat_of_le_succ (fun _ => (le_max_left ..).trans (le_max_right ..))

end
end FDW

end TreeLean
