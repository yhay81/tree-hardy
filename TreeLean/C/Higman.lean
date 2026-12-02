import TreeLean.C.BoundTree

/-!
# M8-C3: Higman domination as an inductive relation, greedy splitting, words as unary trees
-/

namespace TreeLean.C

open TreeLean

/-- Higman domination, inductively. -/
inductive HigI {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil (ys : List β) : HigI R [] ys
  | keep {x : α} {y : β} {xs : List α} {ys : List β} : R x y → HigI R xs ys → HigI R (x :: xs) (y :: ys)
  | skip {xs : List α} {y : β} {ys : List β} : HigI R xs ys → HigI R xs (y :: ys)

namespace HigI

variable {α β : Type} {R : α → β → Prop}

theorem prefix_right {xs : List α} {ys : List β} (h : HigI R xs ys) : ∀ zs : List β, HigI R xs (zs ++ ys)
  | [] => h
  | _ :: zs => skip (prefix_right h zs)

theorem append {xs ys} (h : HigI R xs ys) {xs' ys'} (h' : HigI R xs' ys') :
    HigI R (xs ++ xs') (ys ++ ys') := by
  induction h with
  | nil ys => exact (h'.prefix_right ys)
  | keep hr _ ih => exact keep hr ih
  | skip _ ih => exact skip ih

theorem toHig {xs : List α} {ys : List β} (h : HigI R xs ys) :
    ∃ f : Fin xs.length → Fin ys.length, StrictMono f ∧ ∀ i, R (xs.get i) (ys.get (f i)) := by
  induction h with
  | nil ys => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | @keep x y xs ys hr _ ih =>
    obtain ⟨f, hf, hR⟩ := ih
    refine ⟨Fin.cons 0 fun i => (f i).succ, ?_, ?_⟩
    · intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => exact absurd hab (lt_irrefl _)
        | succ b => simp [Fin.succ_pos]
      | succ a =>
        induction b using Fin.cases with
        | zero => exact absurd hab (not_lt.2 (Fin.zero_le _))
        | succ b => simpa using hf (Fin.succ_lt_succ_iff.1 hab)
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hr
      | succ i => simpa using hR i
  | @skip xs y ys _ ih =>
    obtain ⟨f, hf, hR⟩ := ih
    exact ⟨fun i => (f i).succ, fun a b hab => by simpa using hf hab, fun i => by simpa using hR i⟩

theorem of_map {γ δ : Type} {R' : γ → δ → Prop} {g : α → γ} {h : β → δ} :
    ∀ {xs : List α} {ys : List β}, HigI R' (xs.map g) (ys.map h) →
      (∀ x ∈ xs, ∀ y ∈ ys, R' (g x) (h y) → R x y) → HigI R xs ys
  | [], ys, _, _ => nil ys
  | x :: xs, [], hh, _ => by cases hh
  | x :: xs, y :: ys, hh, hr => by
    cases hh with
    | keep h1 h2 =>
      exact keep (hr x (by simp) y (by simp) h1)
        (of_map h2 fun a ha b hb => hr a (by simp [ha]) b (by simp [hb]))
    | skip h2 =>
      exact skip (of_map (xs := x :: xs) h2 fun a ha b hb => hr a ha b (by simp [hb]))

theorem map_right {γ : Type} {g : γ → β} :
    ∀ {xs : List α} {ys : List γ}, HigI (fun x y => R x (g y)) xs ys → HigI R xs (ys.map g) := by
  intro xs ys h
  induction h with
  | nil ys => exact nil _
  | keep hr _ ih => exact keep hr ih
  | skip _ ih => exact skip ih

end HigI

/-! ## Greedy splitting -/

/-- Greedy split of `l` against the targets `P i, P (i+1), …`: the first word avoids `P i`, then
a pivot satisfying `P i`, a word avoiding `P (i+1)`, a pivot satisfying `P (i+1)`, … -/
noncomputable def sp {α : Type} (P : ℕ → α → Prop) : ℕ → List α → List α × List (α × List α)
  | _, [] => ([], [])
  | i, x :: l =>
    open Classical in
    if P i x then ([], (x, (sp P (i + 1) l).1) :: (sp P (i + 1) l).2)
    else (x :: (sp P i l).1, (sp P i l).2)

section Sp

variable {α : Type} (P : ℕ → α → Prop)

open Classical

theorem sp_recon : ∀ (i : ℕ) (l : List α),
    l = (sp P i l).1 ++ (sp P i l).2.flatMap fun q => q.1 :: q.2
  | _, [] => by simp [sp]
  | i, x :: l => by
    rw [sp]
    split_ifs
    · simp only [List.nil_append, List.flatMap_cons, List.cons_append]
      rw [← sp_recon (i + 1) l]
    · simp only [List.cons_append]
      rw [← sp_recon i l]

theorem sp_w0 : ∀ (i : ℕ) (l : List α), ∀ x ∈ (sp P i l).1, ¬ P i x
  | _, [] => by simp [sp]
  | i, y :: l => by
    rw [sp]
    split_ifs with h
    · simp
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact sp_w0 i l x hx

theorem sp_prs : ∀ (i : ℕ) (l : List α) (k : ℕ) (hk : k < (sp P i l).2.length),
    P (i + k) ((sp P i l).2[k]).1 ∧ ∀ x ∈ ((sp P i l).2[k]).2, ¬ P (i + k + 1) x
  | _, [], k, hk => by simp [sp] at hk
  | i, y :: l, k, hk => by
    simp only [sp] at hk ⊢
    split_ifs with h
    · simp only [h, ite_true] at hk
      rcases k with _ | k
      · exact ⟨by simpa using h, fun x hx => by simpa using sp_w0 P (i + 1) l x hx⟩
      · simp only [List.getElem_cons_succ]
        have := sp_prs (i + 1) l k (by simpa using hk)
        rw [show i + (k + 1) = i + 1 + k by omega]
        exact this
    · simp only [h, ite_false] at hk
      exact sp_prs i l k hk

/-- If there are enough pivots, the targets Higman-embed. -/
theorem sp_hig {β : Type} (R : β → α → Prop) (zs : List β) (d : β)
    (hP : ∀ k x, P k x → k < zs.length ∧ R (zs.getD k d) x) :
    ∀ (i : ℕ) (l : List α), zs.length ≤ i + (sp P i l).2.length → HigI R (zs.drop i) l
  | i, [], h => by
    simp [sp] at h
    rw [List.drop_eq_nil_of_le h]; exact HigI.nil _
  | i, x :: l, h => by
    rw [sp] at h
    split_ifs at h with hx
    · simp only [List.length_cons] at h
      obtain ⟨hi, hr⟩ := hP i x hx
      rw [List.drop_eq_getElem_cons hi]
      refine HigI.keep (by rwa [List.getD_eq_getElem _ _ hi] at hr) (sp_hig R zs d hP (i + 1) l
        (by omega))
    · exact HigI.skip (sp_hig R zs d hP i l h)

end Sp

/-! ## Words as unary trees -/

/-- A word as a unary tree: `[] ↦ node 1 [node 0 []]`, `x :: w ↦ node 2 [x, chain w]`. -/
def chain : List U → U
  | [] => T.node 1 [T.node 0 []]
  | x :: w => T.node 2 [x, chain w]

/-- Higman words over `A`. -/
def wordN (A : Nm) : Nm := .tree ∅ [.prodL [], A]

theorem mem_chain (A : Nm) : ∀ w : List U, (∀ x ∈ w, mem A x) → mem (wordN A) (chain w)
  | [], _ => by
    rw [wordN, mem_tree, chain]
    refine MemT.fix ?_ rfl (by simp)
    simp [memL, mem, memP]
  | x :: w, h => by
    rw [wordN, mem_tree, chain]
    refine MemT.fix ?_ rfl ?_
    · simp only [memL]; exact h x (by simp)
    · intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      have := mem_chain A w fun y hy => h y (by simp [hy])
      rwa [wordN, mem_tree] at this

/-- A tree embedding between chains induces a word embedding for the unary label relation. -/
theorem higI_of_chain {r : ℕ → U → U → Prop} :
    ∀ x y, LeT r x y → ∀ w w', chain w = x → chain w' = y → HigI (r 1) w w' := by
  intro x y h
  induction h with
  | @sub s b ℓ ds d hd _ ih =>
    intro w w' hw hw'
    rcases w' with _ | ⟨x', w''⟩
    · simp only [chain, T.node.injEq, List.cons.injEq] at hw'
      obtain ⟨-, -, rfl⟩ := hw'
      simp at hd
    · simp only [chain, T.node.injEq, List.cons.injEq] at hw'
      obtain ⟨-, -, rfl⟩ := hw'
      simp only [List.mem_singleton] at hd
      exact HigI.skip (ih w w'' hw hd.symm)
  | var => intro w w' hw hw'; rcases w with _ | _ <;> simp [chain] at hw
  | @fix j ℓ ℓ' cs ds hlen hlab _ ih =>
    intro w w' hw hw'
    rcases w with _ | ⟨x, w⟩
    · exact HigI.nil _
    · rcases w' with _ | ⟨x', w'⟩
      · simp only [chain, T.node.injEq, List.cons.injEq] at hw hw'
        obtain ⟨h1, -, rfl⟩ := hw
        obtain ⟨h2, -, rfl⟩ := hw'
        omega
      · simp only [chain, T.node.injEq, List.cons.injEq] at hw hw'
        obtain ⟨h1, rfl, rfl⟩ := hw
        obtain ⟨-, rfl, rfl⟩ := hw'
        obtain rfl : j = 1 := by omega
        refine HigI.keep hlab ?_
        exact ih ⟨0, by simp⟩ w w' rfl (by simp)

theorem higI_of_le_chain (A : Nm) :
    ∀ x y, LeT (leL [.prodL [], A]) x y → ∀ w w', chain w = x → chain w' = y → HigI (le A) w w' :=
  higI_of_chain

theorem o_wordN (A : Nm) : o (wordN A) = oT 0 [1, o A] := by
  rw [wordN, o_tree]
  simp [oL, o_prodL, naddL]

end TreeLean.C
