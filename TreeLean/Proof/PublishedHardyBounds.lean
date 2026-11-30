import TreeLean.C.OrdinaryGrowth
import TreeLean.Proof.Code1Tree
import TreeLean.Proof.OrdinaryDiagonalLower

/-! # Size of a translation into the published Hardy syntax

The constructors below have the arities in Fernández-Duque–Weiermann §9.
A principal Veblen term translates to a collapse of a base-Ω polynomial.
Zero digits are omitted. The second lemma composes affordable Hardy steps
along a whole controlled descent; its hypotheses are stated explicitly.
-/

namespace TreeLean.PublishedHardy
open Ordinal

/-- Ordinary written terms have no level constants. Inside a finite endpoint
level a row can carry the same coefficient at a positive power and at zero.
A marker names the collapse of a positive level with unit digits. -/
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
  | .row _ _ d _ c => max (d+1) (cost c)
  | .zero => 1
  | .add a b => 1 + cost a + cost b
  | .theta a => 1 + cost a
  | .digit e c r => 1 + cost e + cost c + cost r

def numeral : ℕ → Term
  | 0 => .zero
  | n+1 => .add (numeral n) (.theta .zero)

@[simp] theorem cost_numeral (n : ℕ) : cost (numeral n) = 3*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral, cost, ih]; omega

def poly : List Term → Term
  | [] => .zero
  | .zero :: xs => poly xs
  | a :: xs => .digit (numeral xs.length) a (poly xs)

def translate : VT → Term
  | .zero => .zero
  | .add p r => .add (translate p) (translate r)
  | .phi q args last =>
    .theta (.digit (.theta (.theta .zero)) (numeral (q+1))
      (poly (args.map translate ++ [translate last])))
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

theorem poly_cost (translate : VT → Term) (hz : translate .zero = .zero) (l : List VT)
    (hc : ∀ t ∈ l, cost (translate t) + 1 ≤ 32 * ts t ∨ t = VT.zero)
    (hn : ∀ t ∈ l, t ≠ VT.zero → 1 ≤ ts t) :
    cost (poly (l.map translate)) ≤ 1 + (32 + 3*l.length + 3) * (l.map ts).sum := by
  induction l with
  | nil => simp [poly,cost]
  | cons t l ih =>
    have hi := ih (fun a ha => hc a (by simp [ha])) (fun a ha => hn a (by simp [ha]))
    have hh := hc t (by simp)
    have hfac : (32+3*l.length+3)*(l.map ts).sum ≤
        (32+3*(l.length+1)+3)*(l.map ts).sum := Nat.mul_le_mul_right _ (by omega)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add] at *
    by_cases ht : t = VT.zero
    · subst t
      simpa only [hz, poly, ts, Nat.mul_zero, Nat.zero_add] using hi.trans (by omega)
    · have hc' := hh.resolve_right ht
      have hp := hn t (by simp) ht
      have h1 := Nat.mul_le_mul_left (3*l.length+3) hp
      cases he : translate t with
      | marker _ _ _ => contradiction
      | row h _ _ _ _ => contradiction
      | zero => simp only [poly]; omega
      | add a b => simp only [poly, cost, cost_numeral, List.length_map]; simp only [he, cost] at hc'; nlinarith
      | theta a => simp only [poly, cost, cost_numeral, List.length_map]; simp only [he, cost] at hc'; nlinarith
      | digit a b c => simp only [poly, cost, cost_numeral, List.length_map]; simp only [he, cost] at hc'; nlinarith

theorem cost_translate (t : VT) (ht : NF t) :
    cost (translate t) + 1 ≤ 32 * ts t ∨ t = VT.zero := by
  induction t using VT.ind with
  | hz => exact Or.inr rfl
  | ha p r ihp ihr =>
    obtain ⟨hp,hpn,hrn,hr0,_⟩ := (NF_add_iff ..).1 ht
    have h1 := (ihp hpn).resolve_right (by intro e; subst p; cases hp)
    have h2 := (ihr hrn).resolve_right hr0
    left
    simp only [translate, cost, ts_add]
    omega
  | hp q args last iha ihz =>
    obtain ⟨ha,hl,_,_⟩ := (NF_phi_iff ..).1 ht
    let l := args ++ [last]
    have hc : ∀ t ∈ l, cost (translate t) + 1 ≤ 32 * ts t ∨ t = VT.zero := by
      intro t h
      rcases List.mem_append.mp h with h | h
      · exact iha t h (ha t h).1
      · obtain rfl := List.mem_singleton.mp h; exact ihz hl
    have h := poly_cost translate (by rw [translate]) l hc (fun t ht h0 => by
      have := (hc t ht).resolve_right h0
      omega)
    simp only [l, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      List.length_append, List.length_singleton] at h
    left
    simp only [translate, cost, cost_numeral, ts_phi]
    by_cases hd : args.length = 0
    · simp [hd] at h ⊢
      omega
    · nlinarith [Nat.zero_le (q*args.length)]

/-- Any bad list with budget g(i) can be padded to a bad list with
unit growth when one-colour clocks can pay the next budget A(i+1).
The last conclusion keeps track of the payload of every output tree. -/
theorem clock_blocks_of_pair {L K : Type} (pair : T L → T Unit → T K)
    (size_pair : ∀ t c, (pair t c).size = 1 + t.size + c.size)
    (reflect_pair : ∀ {t u c d}, T.Emb (pair t c) (pair u d) → T.Emb t u ∧ T.Emb c d)
    (g A : ℕ → ℕ) (hA : Monotone A)
    (hroom : ∀ k, 4*(g k+k+10) ≤ A k) (n : ℕ)
    (hclock : ∀ M ≥ n, ∃ cs : List (T Unit), BadWL M cs ∧ A (M+1) ≤ cs.length)
    (xs : List (T L)) (k b : ℕ) (hn : n ≤ k) (hb : A k ≤ b)
    (hsize : ∀ j (hj : j < xs.length), xs[j].size ≤ g (k+j))
    (hbad : ∀ i j (hj : j < xs.length) (hij : i < j),
      ¬ T.Emb (xs[i]'(hij.trans hj)) xs[j]) :
    ∃ ys, BadWL b ys ∧ xs.length ≤ ys.length ∧
      ∀ y ∈ ys, ∃ t ∈ xs, ∃ c, y = pair t c := by
  induction xs generalizing k b with
  | nil => exact ⟨[], ⟨by simp, by simp⟩, le_rfl, by simp⟩
  | cons t ts ih =>
    have ht : t.size ≤ g k := by
      have hh := hsize 0 (by simp)
      change t.size ≤ g (k+0) at hh
      exact hh
    have hr := hroom k
    let M := b/2
    have hkm : k ≤ M := by dsimp [M]; omega
    obtain ⟨cs,hcs,hc⟩ := hclock M (hn.trans hkm)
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
    have hnext : A (k+1) ≤ b+block.length :=
      (hA (Nat.add_le_add_right hkm 1)).trans (by omega)
    obtain ⟨tail, htail, htail_len, hkeys⟩ := ih (k+1) (b+block.length)
      (by omega) hnext (fun j hj => by
        have hh := hsize (j+1) (by simpa using hj)
        change ts[j].size ≤ g (k+(j+1)) at hh
        rwa [show k+1+j = k+(j+1) by omega])
      (fun i j hj hij => hbad (i+1) (j+1) (by simpa using hj) (by omega))
    have hcross : ∀ u ∈ block, ∀ v ∈ tail, ¬ T.Emb u v := by
      intro u hu v hv he
      obtain ⟨c,_,rfl⟩ := List.mem_map.1 hu
      obtain ⟨t',ht',c',rfl⟩ := hkeys v hv
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ht'
      exact hbad 0 (j+1) (by simpa using hj) (by omega) (reflect_pair he).1
    refine ⟨block ++ tail, OrdinaryDiagonal.append_badWL block_ok htail hcross, ?_, ?_⟩
    · have := hroom (M+1)
      simp only [List.length_cons, List.length_append]; omega
    · intro y hy
      rcases List.mem_append.1 hy with h | h
      · obtain ⟨c,_,rfl⟩ := List.mem_map.1 h
        exact ⟨t, by simp, c, rfl⟩
      · obtain ⟨w,hw,c,rfl⟩ := hkeys y h
        exact ⟨w, List.mem_cons_of_mem _ hw, c, rfl⟩

end TreeLean.PublishedHardy
