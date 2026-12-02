import TreeLean.Proof.PublishedHardyNames
import TreeLean.Ordinal.NatSum

/-! # Direct `ϑ`-only tree valuation and encoding

This module eliminates all intermediate Veblen hierarchies and duplicate tree coders
(`Code1`/`Code2`/`Guarded`) by valuing finite labelled trees directly via `ϑ` (`collapse`)
and encoding normal hereditary `ϑ`-terms (`Codes.VT`) directly into `T (Fin (k + 1))`:

* `valT` assigns each `t : T (Fin k)` an ordinal in `[1, Θ_k)` using ascending base-`Ω`
  packing `θ*_b(xs) = ϑ(Ω^ω · b + pack(sortAsc xs))` (with label `0` serving as leaf/sum
  at arity `≤ 2` and `θ*_0` at arity `≥ 3`, needing no `max` guard because every `θ*_0(xs)`
  is an epsilon number exceeding `naddL xs`).
* `valT_mono` proves `T.Emb s t → valT s ≤ valT t`.
* `encode k : VT → T (Fin (k + 1))` compiles normal hereditary `ϑ`-terms below `Θ_{k+1}`
  via left-to-right partial sums of their base-`Ω` digits, strictly preserving `raw`-order
  (`encode_order`) with size at most `sizeBound (sizeOf t)`.
* `tree_rank_lower` deduces the sharp lower bound `Θ_{k+1} ≤ ρ []` for every descending
  rank on bad sequences over `k + 1` labels.
-/

namespace TreeLean.FDW.ThetaCode
open Ordinal Order Theta Codes
noncomputable section

/-! ## Ascending sort and monotone base-`Ω` packing -/

def sortAsc (l : List Ordinal.{0}) : List Ordinal.{0} :=
  l.mergeSort (fun a b => decide (a ≤ b))

theorem sortAsc_perm (l : List Ordinal.{0}) : (sortAsc l).Perm l := List.mergeSort_perm _ _

theorem sortAsc_length (l : List Ordinal.{0}) : (sortAsc l).length = l.length :=
  (sortAsc_perm l).length_eq

theorem sortAsc_pairwise (l : List Ordinal.{0}) : (sortAsc l).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : Ordinal.{0} => decide (a ≤ b))
    (fun a b c hab hbc => by simp at *; exact le_trans hab hbc)
    (fun a b => by simpa using le_total a b) l
  exact h.imp (fun h => by simpa using h)

theorem sortAsc_eq_of_pairwise {l : List Ordinal.{0}} (h : l.Pairwise (· ≤ ·)) :
    sortAsc l = l :=
  List.Perm.eq_of_pairwise' (sortAsc_pairwise l) h (sortAsc_perm l)

theorem sortAsc_congr {l l' : List Ordinal.{0}} (h : l.Perm l') : sortAsc l = sortAsc l' :=
  List.Perm.eq_of_pairwise' (sortAsc_pairwise l) (sortAsc_pairwise l')
    ((sortAsc_perm l).trans (h.trans (sortAsc_perm l').symm))

private theorem pack_le_of_forall₂ : ∀ {xs ys : List Ordinal.{0}},
    List.Forall₂ (· ≤ ·) xs ys → (∀ x ∈ xs, x < big) → pack xs ≤ pack ys
  | [], [], .nil, _ => le_rfl
  | x :: xs, y :: ys, .cons hxy hrest, hlt => by
    rcases hxy.lt_or_eq with hlt' | rfl
    · have hl : xs.length = ys.length := hrest.length_eq
      exact (pack_prefix [] xs ys x y hlt' hl
        (fun a ha => hlt a (List.mem_cons_of_mem _ ha))).le
    · simp only [pack, hrest.length_eq]
      exact add_le_add_right (pack_le_of_forall₂ hrest fun a ha => hlt a (List.mem_cons_of_mem _ ha)) _

private theorem pack_pos_ge_pow {xs : List Ordinal.{0}} (hne : xs ≠ [])
    (h1 : ∀ x ∈ xs, 1 ≤ x) : big ^ (xs.length - 1) ≤ pack xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp only [pack, List.length_cons, Nat.add_sub_cancel]
    exact (le_mul_left _ (zero_lt_one.trans_le (h1 x (by simp)))).trans le_self_add

/-- Pointwise dominance of equal-length ascending lists under any bijection. -/
private theorem sorted_le_of_inj {xs ys : List Ordinal.{0}}
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·))
    (hlen : xs.length = ys.length)
    (f : Fin xs.length → Fin ys.length) (hf : Function.Injective f)
    (hdom : ∀ i, xs.get i ≤ ys.get (f i)) :
    List.Forall₂ (· ≤ ·) xs ys := by
  rw [List.forall₂_iff_get]
  refine ⟨hlen, fun i hi hi' => ?_⟩
  let S : Finset (Fin xs.length) := Finset.univ.filter fun j => i ≤ j.val
  let T : Finset (Fin ys.length) := Finset.univ.filter fun k => i < k.val
  have hS : S.card = xs.length - i := by
    have e : S ≃ Fin (xs.length - i) :=
      { toFun := fun ⟨j, hj⟩ => ⟨j.val - i, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩
        invFun := fun k => ⟨⟨i + k.val, by omega⟩, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
        left_inv := fun ⟨j, hj⟩ => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          ext; dsimp; omega
        right_inv := fun k => by ext; dsimp; omega }
    simpa using Fintype.card_congr e
  have hT : T.card = ys.length - (i + 1) := by
    have e : T ≃ Fin (ys.length - (i + 1)) :=
      { toFun := fun ⟨k, hk⟩ => ⟨k.val - (i + 1), by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩
        invFun := fun k => ⟨⟨i + 1 + k.val, by omega⟩, by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
        left_inv := fun ⟨k, hk⟩ => by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          ext; dsimp; omega
        right_inv := fun k => by ext; dsimp; omega }
    simpa using Fintype.card_congr e
  have hcard : T.card < (S.image f).card := by
    rw [Finset.card_image_of_injective S hf, hS, hT]; omega
  obtain ⟨k, hk_im, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.1 hk_im
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk_not
  have h1 : xs[i] ≤ xs[j.val] := by
    rcases hjS.lt_or_eq with hlt | heq
    · exact List.pairwise_iff_getElem.1 hx i j.val hi j.isLt hlt
    · simp [heq]
  have h2 : xs[j.val] ≤ ys[(f j).val] := by simpa using hdom j
  have h3 : ys[(f j).val] ≤ ys[i] := by
    rcases hk_not.lt_or_eq with hlt | heq
    · exact List.pairwise_iff_getElem.1 hy (f j).val i (f j).isLt hi' hlt
    · simp [heq]
  simpa only [List.get_eq_getElem] using h1.trans (h2.trans h3)

private theorem perm_exists_inj {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ f : Fin l₁.length → Fin l₂.length, Function.Injective f ∧ ∀ i, l₁[i.val] = l₂[(f i).val] := by
  induction h with
  | nil => exact ⟨id, Function.injective_id, fun i => i.elim0⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨f, hf, hfe⟩ := ih
    refine ⟨fun i => match i with
      | ⟨0, _⟩ => ⟨0, Nat.succ_pos _⟩
      | ⟨j + 1, hj⟩ => ⟨(f ⟨j, Nat.lt_of_succ_lt_succ hj⟩).val + 1,
          Nat.succ_lt_succ (f ⟨j, Nat.lt_of_succ_lt_succ hj⟩).isLt⟩, ?_, ?_⟩
    · rintro ⟨_ | i, hi⟩ ⟨_ | j, hj⟩ heq
      · rfl
      · simp at heq
      · simp at heq
      · simp only [Fin.mk.injEq, Nat.add_right_cancel_iff] at heq
        have := hf (Fin.ext heq)
        simp only [Fin.mk.injEq] at this
        exact Fin.ext (congrArg Nat.succ this)
    · rintro ⟨_ | j, hj⟩
      · rfl
      · exact hfe ⟨j, Nat.lt_of_succ_lt_succ hj⟩
  | @swap x y l =>
    refine ⟨fun i => match i with
      | ⟨0, _⟩ => ⟨1, by simp⟩
      | ⟨1, _⟩ => ⟨0, by simp⟩
      | ⟨j + 2, hj⟩ => ⟨j + 2, hj⟩, ?_, ?_⟩
    · rintro ⟨_ | _ | i, hi⟩ ⟨_ | _ | j, hj⟩ heq <;> simp_all [Fin.ext_iff]
    · rintro ⟨_ | _ | j, hj⟩ <;> rfl
  | trans _ _ ih1 ih2 =>
    obtain ⟨f1, hf1, hfe1⟩ := ih1
    obtain ⟨f2, hf2, hfe2⟩ := ih2
    exact ⟨f2 ∘ f1, hf2.comp hf1, fun i => (hfe1 i).trans (hfe2 (f1 i))⟩

/-- Ascending base-`Ω` packing is monotone under injective domination of positive lists. -/
theorem pack_sortAsc_mono {xs ys : List Ordinal.{0}}
    (hx_lt : ∀ x ∈ xs, x < big) (hy1 : ∀ y ∈ ys, 1 ≤ y)
    (f : Fin xs.length → Fin ys.length) (hf : Function.Injective f)
    (hdom : ∀ i, xs.get i ≤ ys.get (f i)) :
    pack (sortAsc xs) ≤ pack (sortAsc ys) := by
  have hlen : xs.length ≤ ys.length := by
    simpa using Fintype.card_le_of_injective f hf
  rcases hlen.lt_or_eq with hlt | heq
  · have hy_ne : sortAsc ys ≠ [] := by
      intro h0
      have := sortAsc_length ys
      rw [h0, List.length_nil] at this
      omega
    have h1 : pack (sortAsc xs) < big ^ xs.length := by
      rw [← sortAsc_length xs]
      exact pack_bound fun x hx => hx_lt x ((sortAsc_perm xs).subset hx)
    have h2 : big ^ xs.length ≤ big ^ ((sortAsc ys).length - 1) := by
      rw [sortAsc_length]; exact pow_le_pow' goodOmega_omegaOne (by omega)
    have h3 : big ^ ((sortAsc ys).length - 1) ≤ pack (sortAsc ys) :=
      pack_pos_ge_pow hy_ne fun y hy => hy1 y ((sortAsc_perm ys).subset hy)
    exact (h1.trans_le (h2.trans h3)).le
  · obtain ⟨px, hpx_inj, hpx⟩ := perm_exists_inj (sortAsc_perm xs)
    obtain ⟨py, hpy_inj, hpy⟩ := perm_exists_inj (sortAsc_perm ys).symm
    let g : Fin (sortAsc xs).length → Fin (sortAsc ys).length := fun i => py (f (px i))
    have hg : Function.Injective g := hpy_inj.comp (hf.comp hpx_inj)
    have hgdom : ∀ i, (sortAsc xs).get i ≤ (sortAsc ys).get (g i) := by
      intro i
      have h1 := hpx i
      have h2 := hpy (f (px i))
      dsimp only [g]
      rw [List.get_eq_getElem, List.get_eq_getElem, h1, ← h2]
      exact hdom (px i)
    exact pack_le_of_forall₂
      (sorted_le_of_inj (sortAsc_pairwise xs) (sortAsc_pairwise ys)
        (by rw [sortAsc_length, sortAsc_length, heq]) g hg hgdom)
      (fun x hx => hx_lt x ((sortAsc_perm xs).subset hx))

/-! ## The direct `ϑ` tree valuation `valT` -/

def thetaStar (b : ℕ) (xs : List Ordinal.{0}) : Ordinal.{0} :=
  collapse (weight * b + pack (sortAsc xs))

theorem thetaStar_arg_lt (b : ℕ) {xs : List Ordinal.{0}} (h : ∀ x ∈ xs, x < big) :
    weight * b + pack (sortAsc xs) < endpoint :=
  W_mul_add_lt_omega ((pack_bound fun x hx => h x ((sortAsc_perm xs).subset hx)).trans
    (pow_lt_W goodOmega_omegaOne _))

theorem thetaStar_ge_big {b : ℕ} {xs : List Ordinal.{0}}
    (hb : 1 ≤ b ∨ (3 ≤ xs.length ∧ ∀ x ∈ xs, 1 ≤ x)) :
    big ≤ weight * b + pack (sortAsc xs) := by
  rcases hb with hb | ⟨hlen, h1⟩
  · obtain ⟨q, rfl⟩ : ∃ q, b = q + 1 := ⟨b - 1, by omega⟩
    exact (big_le_weight_mul_succ q).trans le_self_add
  · have hne : sortAsc xs ≠ [] := by
      intro h0; have := sortAsc_length xs; rw [h0] at this; simp at this; omega
    have hpow : big ≤ big ^ ((sortAsc xs).length - 1) := by
      rw [sortAsc_length]
      simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (show 1 ≤ xs.length - 1 by omega)
    exact (hpow.trans (pack_pos_ge_pow hne fun x hx => h1 x ((sortAsc_perm xs).subset hx))).trans
      le_add_self

theorem thetaStar_eps {b : ℕ} {xs : List Ordinal.{0}}
    (h : ∀ x ∈ xs, x < big) (hb : 1 ≤ b ∨ (3 ≤ xs.length ∧ ∀ x ∈ xs, 1 ≤ x)) :
    ω ^ thetaStar b xs = thetaStar b xs :=
  high_candidate_epsilon (thetaStar_ge_big hb)
    (collapse_isLeast (thetaStar_arg_lt b h).le).1

theorem thetaStar_lt_level {b k : ℕ} (hbk : b < k) {xs : List Ordinal.{0}}
    (h : ∀ x ∈ xs, x < collapse (weight * (k : Ordinal.{0}))) :
    thetaStar b xs < collapse (weight * (k : Ordinal.{0})) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hlt_big : ∀ x ∈ xs, x < big := fun x hx =>
    (h x hx).trans ((collapse_level_lt_top (r + 1)).trans top_lt_big)
  have harg : weight * b + pack (sortAsc xs) < weight * ((r + 1 : ℕ) : Ordinal.{0}) :=
    W_mul_add_lt ((pack_bound fun x hx => hlt_big x ((sortAsc_perm xs).subset hx)).trans
      (pow_lt_W goodOmega_omegaOne _)) hbk
  have hle : weight * ((r + 1 : ℕ) : Ordinal.{0}) ≤ endpoint :=
    mul_le_mul_right (natCast_lt_omega0 _).le _
  have he := collapse_level_eps r
  refine (collapse_lt_iff harg hle).2 ?_
  apply affordable_poly b (fun x hx => h x ((sortAsc_perm xs).subset hx)) he
    ((collapse_level_lt_top (r + 1)).trans top_lt_big).le

theorem mem_lt_thetaStar {b : ℕ} {xs : List Ordinal.{0}}
    (h : ∀ x ∈ xs, x < big) {y : Ordinal.{0}} (hy : y ∈ xs) :
    y < thetaStar b xs := by
  have hy' : y ∈ sortAsc xs := (sortAsc_perm xs).symm.subset hy
  obtain ⟨j, _, hd⟩ := mem_digit (fun x hx => h x ((sortAsc_perm xs).subset hx)) hy'
  have hc := (collapse_isLeast (thetaStar_arg_lt b h).le).1.2.2.1
  simpa only [thetaStar, dig_W_mul_add, hd] using (hc.2.2.2 j).1

theorem naddL_lt_thetaStar {b : ℕ} {xs : List Ordinal.{0}}
    (h : ∀ x ∈ xs, x < big) (hb : 1 ≤ b ∨ (3 ≤ xs.length ∧ ∀ x ∈ xs, 1 ≤ x)) :
    naddL xs < thetaStar b xs :=
  naddL_lt_fix (thetaStar_eps h hb) fun _ hx => mem_lt_thetaStar h hx

theorem thetaStar_mono {b : ℕ} {xs ys : List Ordinal.{0}}
    (hx_lt : ∀ x ∈ xs, x < big) (hy_lt : ∀ y ∈ ys, y < big) (hy1 : ∀ y ∈ ys, 1 ≤ y)
    (hb : 1 ≤ b ∨ (3 ≤ ys.length ∧ ∀ y ∈ ys, 1 ≤ y))
    (f : Fin xs.length → Fin ys.length) (hf : Function.Injective f)
    (hdom : ∀ i, xs.get i ≤ ys.get (f i)) :
    thetaStar b xs ≤ thetaStar b ys := by
  have hpack := pack_sortAsc_mono hx_lt hy1 f hf hdom
  have harg : weight * b + pack (sortAsc xs) ≤ weight * b + pack (sortAsc ys) :=
    add_le_add_right hpack _
  rcases harg.lt_or_eq with hlt | heq
  · refine ((collapse_lt_iff hlt (thetaStar_arg_lt b hy_lt).le).2 ?_).le
    have he := thetaStar_eps hy_lt hb
    have hlt_ys : ∀ x ∈ sortAsc xs, x < thetaStar b ys := by
      intro x hx
      have hx' : x ∈ xs := (sortAsc_perm xs).subset hx
      obtain ⟨i, rfl⟩ := List.get_of_mem hx'
      exact (hdom i).trans_lt (mem_lt_thetaStar hy_lt (List.get_mem _ _))
    exact affordable_poly b hlt_ys he (collapse_isLeast (thetaStar_arg_lt b hy_lt).le).1.1.le
  · simp only [thetaStar, heq, le_rfl]

/-- Direct `ϑ`-only valuation on `T (Fin k)`. -/
def valT {k : ℕ} : T (Fin k) → Ordinal.{0}
  | .node a cs =>
    let xs := cs.attach.map fun ⟨c, _⟩ => valT c
    if a.val = 0 then
      match xs with
      | [] => 1
      | [x] => x
      | [x, y] => nadd x y
      | _ => thetaStar 0 xs
    else
      thetaStar a.val xs
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ cs›
  simp_wf; omega

theorem valT_node {k : ℕ} (a : Fin k) (cs : List (T (Fin k))) :
    valT (.node a cs) =
      let xs := cs.map valT
      if a.val = 0 then
        match xs with
        | [] => 1
        | [x] => x
        | [x, y] => nadd x y
        | _ => thetaStar 0 xs
      else
        thetaStar a.val xs := by
  rw [valT]
  have hm : (cs.attach.map fun ⟨c, _⟩ => valT c) = cs.map valT := by
    conv_rhs => rw [← List.attach_map_subtype_val cs]
    rw [List.map_map]; rfl
  simp only [hm]

theorem valT_bounds {k : ℕ} : ∀ t : T (Fin k),
    1 ≤ valT t ∧ valT t < collapse (weight * (k : Ordinal.{0}))
  | .node a cs => by
    have hk : 0 < k := Nat.zero_lt_of_lt a.isLt
    have hkeq : k = (k - 1) + 1 := by omega
    have he : ω ^ collapse (weight * (k : Ordinal.{0})) = collapse (weight * (k : Ordinal.{0})) := by
      rw [hkeq]; exact collapse_level_eps (k - 1)
    have ih : ∀ c ∈ cs, 1 ≤ valT c ∧ valT c < collapse (weight * (k : Ordinal.{0})) :=
      fun c hc =>
        have : sizeOf c < sizeOf (T.node a cs) := by
          have := List.sizeOf_lt_of_mem hc; simp only [T.node.sizeOf_spec]; omega
        valT_bounds c
    have hxs_lt : ∀ x ∈ cs.map valT, x < collapse (weight * (k : Ordinal.{0})) := by
      intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (ih c hc).2
    have hxs_big : ∀ x ∈ cs.map valT, x < big := fun x hx =>
      (hxs_lt x hx).trans ((collapse_level_lt_top k).trans top_lt_big)
    have hxs_one : ∀ x ∈ cs.map valT, 1 ≤ x := by
      intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (ih c hc).1
    rw [valT_node]
    dsimp only
    split_ifs with h0
    · cases hcs : cs.map valT with
      | nil => exact ⟨le_rfl, eps_one_lt he⟩
      | cons x xs =>
        cases xs with
        | nil =>
          have hx := hcs ▸ List.mem_cons_self (a := x) (l := [])
          exact ⟨hxs_one x hx, hxs_lt x hx⟩
        | cons y ys =>
          cases ys with
          | nil =>
            have hx : x ∈ cs.map valT := hcs ▸ by simp
            have hy : y ∈ cs.map valT := hcs ▸ by simp
            exact ⟨(hxs_one x hx).trans (le_nadd_left x y),
              by rw [← he]; exact nadd_lt_opow (he.symm ▸ hxs_lt x hx) (he.symm ▸ hxs_lt y hy)⟩
          | cons z zs =>
            have h3 : 3 ≤ (x :: y :: z :: zs).length := by simp
            have h1' : ∀ u ∈ x :: y :: z :: zs, 1 ≤ u := fun u hu => hxs_one u (hcs ▸ hu)
            have hlt' : ∀ u ∈ x :: y :: z :: zs, u < big := fun u hu => hxs_big u (hcs ▸ hu)
            refine ⟨(eps_one_lt (thetaStar_eps hlt' (Or.inr ⟨h3, h1'⟩))).le, ?_⟩
            exact thetaStar_lt_level (b := 0) hk (fun u hu => hxs_lt u (hcs ▸ hu))
    · have hpos : 1 ≤ a.val := by omega
      exact ⟨(eps_one_lt (thetaStar_eps hxs_big (Or.inl hpos))).le,
        thetaStar_lt_level a.isLt hxs_lt⟩
termination_by t => sizeOf t

theorem valT_one_le {k : ℕ} (t : T (Fin k)) : 1 ≤ valT t := (valT_bounds t).1

theorem valT_lt_level {k : ℕ} (t : T (Fin k)) : valT t < collapse (weight * (k : Ordinal.{0})) :=
  (valT_bounds t).2

theorem valT_lt_big {k : ℕ} (t : T (Fin k)) : valT t < big :=
  (valT_lt_level t).trans ((collapse_level_lt_top k).trans top_lt_big)

/-- Embedding monotonicity of the direct `ϑ` tree valuation. -/
theorem valT_mono {k : ℕ} {s t : T (Fin k)} (e : T.Emb s t) : valT s ≤ valT t := by
  induction e with
  | @sub s a cs c hc _ ih =>
    apply ih.trans
    have hmem : valT c ∈ cs.map valT := List.mem_map_of_mem hc
    have hbig : ∀ x ∈ cs.map valT, x < big := fun x hx => by
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx; exact valT_lt_big d
    rw [valT_node]
    dsimp only
    split_ifs with h0
    · cases hcs : cs.map valT with
      | nil => rw [hcs] at hmem; simp at hmem
      | cons x xs =>
        cases xs with
        | nil =>
          rw [hcs] at hmem; obtain rfl := List.mem_singleton.1 hmem; exact le_rfl
        | cons y ys =>
          cases ys with
          | nil =>
            rw [hcs, List.mem_cons, List.mem_singleton] at hmem
            rcases hmem with hx | hy
            · rw [hx]; exact le_nadd_left x y
            · rw [hy]; exact le_nadd_right x y
          | cons z zs =>
            exact (mem_lt_thetaStar (fun u hu => hbig u (hcs ▸ hu)) (hcs ▸ hmem)).le
    · exact (mem_lt_thetaStar hbig hmem).le
  | root a ss ts f hf _ ih =>
    have hxs_big : ∀ x ∈ ss.map valT, x < big := fun x hx => by
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx; exact valT_lt_big d
    have hys_big : ∀ y ∈ ts.map valT, y < big := fun y hy => by
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 hy; exact valT_lt_big d
    have hys_one : ∀ y ∈ ts.map valT, 1 ≤ y := fun y hy => by
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 hy; exact valT_one_le d
    let f' : Fin (ss.map valT).length → Fin (ts.map valT).length :=
      fun i => Fin.cast (by simp) (f (Fin.cast (by simp) i))
    have hf' : Function.Injective f' := fun i j hij =>
      Fin.cast_injective _ (hf (Fin.cast_injective _ hij))
    have hdom : ∀ i, (ss.map valT).get i ≤ (ts.map valT).get (f' i) := fun i => by
      simpa [f'] using ih (Fin.cast (by simp) i)
    have hlen : (ss.map valT).length ≤ (ts.map valT).length := by
      simpa using Fintype.card_le_of_injective f' hf'
    have hnadd_le : naddL (ss.map valT) ≤ naddL (ts.map valT) := naddL_le_of_inj f' hf' hdom
    rw [valT_node, valT_node]
    dsimp only
    split_ifs with h0
    · have hss_eq : ∀ L : List Ordinal.{0}, (match L with
        | [] => (1 : Ordinal.{0}) | [x] => x | [x, y] => nadd x y | _ => thetaStar 0 L) =
        if L.length = 0 then 1 else if L.length ≤ 2 then naddL L else thetaStar 0 L := by
        intro L
        rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp [naddL]
      rw [hss_eq, hss_eq]
      by_cases hs0 : (ss.map valT).length = 0
      · rw [ite_eq_left hs0]
        have := valT_one_le (.node a ts)
        rw [valT_node] at this; dsimp only at this; rw [ite_eq_left h0, hss_eq] at this
        exact this
      · rw [ite_eq_right hs0]
        have ht0 : (ts.map valT).length ≠ 0 := by omega
        rw [ite_eq_right ht0]
        by_cases hs2 : (ss.map valT).length ≤ 2
        · rw [ite_eq_left hs2]
          by_cases ht2 : (ts.map valT).length ≤ 2
          · rw [ite_eq_left ht2]; exact hnadd_le
          · rw [ite_eq_right ht2]
            exact hnadd_le.trans (naddL_lt_thetaStar hys_big (Or.inr ⟨by omega, hys_one⟩)).le
        · rw [ite_eq_right hs2, ite_eq_right (by omega : ¬ (ts.map valT).length ≤ 2)]
          exact thetaStar_mono hxs_big hys_big hys_one (Or.inr ⟨by omega, hys_one⟩) f' hf' hdom
    · exact thetaStar_mono hxs_big hys_big hys_one (Or.inl (by omega)) f' hf' hdom

theorem not_emb_of_valT_lt {k : ℕ} {s t : T (Fin k)} (h : valT t < valT s) : ¬ T.Emb s t :=
  fun e => h.not_ge (valT_mono e)

/-! ## Left-to-right partial-sum encoding of normal `ϑ`-terms -/

def stripZeros : List VT → List VT
  | .zero :: A => stripZeros A
  | A => A

theorem stripZeros_arg (q : ℕ) (A : List VT) (g : VT) :
    arg q (stripZeros A) g = arg q A g := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    cases a with
    | zero =>
      simp only [stripZeros, arg, List.cons_append, List.map_cons, pack, raw, mul_zero, zero_add]
      exact ih
    | add _ _ | phi _ _ _ => rfl

theorem stripZeros_mem {A : List VT} {x : VT} (h : x ∈ stripZeros A) : x ∈ A := by
  induction A with
  | nil => exact h
  | cons a A ih =>
    cases a with
    | zero => exact List.mem_cons_of_mem _ (ih h)
    | add _ _ | phi _ _ _ => exact h

theorem stripZeros_length_le (A : List VT) : (stripZeros A).length ≤ A.length := by
  induction A with
  | nil => exact le_rfl
  | cons a A ih =>
    cases a with
    | zero => exact ih.trans (Nat.le_succ _)
    | add _ _ | phi _ _ _ => exact le_rfl

theorem stripZeros_head_ne {A : List VT} {a : VT} {A' : List VT}
    (h : stripZeros A = a :: A') : a ≠ .zero := by
  induction A with
  | nil => simp [stripZeros] at h
  | cons x A ih =>
    cases x with
    | zero => exact ih h
    | add _ _ | phi _ _ _ =>
      simp only [stripZeros, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp

theorem stripZeros_sizeOf_le (A : List VT) : sizeOf (stripZeros A) ≤ sizeOf A := by
  induction A with
  | nil => exact le_rfl
  | cons a A ih =>
    cases a with
    | zero =>
      simp only [stripZeros, List.cons.sizeOf_spec]; omega
    | add _ _ | phi _ _ _ => exact le_rfl

def psums {k : ℕ} (acc : T (Fin (k + 1))) : List (T (Fin (k + 1))) → List (T (Fin (k + 1)))
  | [] => [acc]
  | t :: ts => acc :: psums (T.node 0 [acc, t]) ts

theorem psums_length {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    (psums acc ts).length = ts.length + 1 := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t ts ih => simp [psums, ih]

theorem valT_sum_node {k : ℕ} (s t : T (Fin (k + 1))) :
    valT (T.node (0 : Fin (k + 1)) [s, t]) = nadd (valT s) (valT t) := by
  rw [valT_node]; simp

theorem psums_valT {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    (psums acc ts).map valT =
      List.ofFn fun i : Fin (ts.length + 1) =>
        nadd (valT acc) (naddL ((ts.take i.val).map valT)) := by
  induction ts generalizing acc with
  | nil =>
    ext i
    cases i with
    | zero => simp [psums, naddL]
    | succ i => simp [psums]
  | cons t ts ih =>
    rw [psums, List.map_cons, ih (T.node 0 [acc, t])]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      cases i with
      | zero => simp [naddL]
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn, valT_sum_node,
          List.take_succ_cons, List.map_cons, naddL, nadd_assoc]

theorem psums_pairwise {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    ((psums acc ts).map valT).Pairwise (· ≤ ·) := by
  rw [psums_valT, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  have htake : (ts.take i).map valT <+: (ts.take j).map valT := by
    obtain ⟨r, hr⟩ : ∃ r, ts.take j = ts.take i ++ r := by
      have : ts.take i = (ts.take j).take i := by rw [List.take_take, Nat.min_eq_left hij.le]
      exact ⟨(ts.take j).drop i, by rw [this, List.take_append_drop]⟩
    exact ⟨r.map valT, by rw [hr, List.map_append]⟩
  obtain ⟨r, hr⟩ := htake
  rw [← hr, naddL_append]
  exact nadd_le_nadd le_rfl (le_nadd_left _ _)

theorem psums_mem_le {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1))))
    {x : Ordinal.{0}} (hx : x ∈ (psums acc ts).map valT) :
    x ≤ nadd (valT acc) (naddL (ts.map valT)) := by
  rw [psums_valT] at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  have htake : ts = ts.take i.val ++ ts.drop i.val := (List.take_append_drop i.val ts).symm
  conv_rhs => rw [htake, List.map_append, naddL_append]
  exact nadd_le_nadd le_rfl (le_nadd_left _ _)

theorem psums_head_mem {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    valT acc ∈ (psums acc ts).map valT := by
  cases ts <;> simp [psums]

theorem psums_elem_le {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1))))
    {t : T (Fin (k + 1))} (ht : t ∈ ts) :
    ∃ x ∈ (psums acc ts).map valT, valT t ≤ x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  rw [psums_valT]
  refine ⟨nadd (valT acc) (naddL ((ts.take (i + 1)).map valT)), ?_, ?_⟩
  · exact List.mem_ofFn.2 ⟨⟨i + 1, by omega⟩, rfl⟩
  · have hm : valT ts[i] ∈ (ts.take (i + 1)).map valT :=
      List.mem_map_of_mem (List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩)
    exact (le_naddL hm).trans (le_nadd_right _ _)

/-- Direct `ϑ`-term tree encoder into `T (Fin (k + 1))`. -/
def encode (k : ℕ) : VT → T (Fin (k + 1))
  | .zero => T.leaf 0
  | .add p r => T.node 0 [encode k p, encode k r]
  | .phi q A g =>
    let lbl : Fin (k + 1) := if h : q ≤ k then ⟨q, Nat.lt_succ_of_le h⟩ else 0
    match (stripZeros A).attach.map (fun ⟨a, _⟩ => encode k a) ++ [encode k g] with
    | [] => T.node lbl [T.leaf 0, T.leaf 0, T.leaf 0]
    | t0 :: ts => T.node lbl (T.leaf 0 :: T.leaf 0 :: psums t0 ts)
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem (stripZeros_mem ‹_ ∈ _›); omega)

theorem encode_zero (k : ℕ) : encode k .zero = T.leaf 0 := by rw [encode]
theorem encode_add (k : ℕ) (p r : VT) : encode k (.add p r) = T.node 0 [encode k p, encode k r] := by
  rw [encode]

theorem encode_phi_eq (k q : ℕ) (A : List VT) (g : VT) :
    encode k (.phi q A g) =
      let lbl : Fin (k + 1) := if h : q ≤ k then ⟨q, Nat.lt_succ_of_le h⟩ else 0
      match (stripZeros A).map (encode k) ++ [encode k g] with
      | [] => T.node lbl [T.leaf 0, T.leaf 0, T.leaf 0]
      | t0 :: ts => T.node lbl (T.leaf 0 :: T.leaf 0 :: psums t0 ts) := by
  rw [encode]
  have hm : ((stripZeros A).attach.map fun ⟨a, _⟩ => encode k a) = (stripZeros A).map (encode k) := by
    conv_rhs => rw [← List.attach_map_subtype_val (stripZeros A)]
    rw [List.map_map]; rfl
  simp only [hm]

abbrev eVal (k : ℕ) (t : VT) : Ordinal.{0} := valT (encode k t)

theorem eVal_zero (k : ℕ) : eVal k .zero = 1 := by
  rw [eVal, encode_zero, T.leaf, valT_node]; simp

theorem eVal_add (k : ℕ) (p r : VT) : eVal k (.add p r) = nadd (eVal k p) (eVal k r) := by
  rw [eVal, encode_add, valT_sum_node]

def digitPsums (k : ℕ) (A : List VT) (g : VT) : List Ordinal.{0} :=
  match (stripZeros A).map (encode k) ++ [encode k g] with
  | [] => [1]
  | t0 :: ts => (psums t0 ts).map valT

theorem digitPsums_length (k : ℕ) (A : List VT) (g : VT) :
    (digitPsums k A g).length = (stripZeros A).length + 1 := by
  unfold digitPsums
  cases h : (stripZeros A).map (encode k) ++ [encode k g] with
  | nil => simp at h
  | cons t0 ts =>
    rw [List.length_map, psums_length]
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hl
    omega

theorem digitPsums_pairwise (k : ℕ) (A : List VT) (g : VT) :
    (1 :: 1 :: digitPsums k A g).Pairwise (· ≤ ·) := by
  have h1 : ∀ x ∈ digitPsums k A g, 1 ≤ x := by
    unfold digitPsums
    cases h : (stripZeros A).map (encode k) ++ [encode k g] with
    | nil => simp at h
    | cons t0 ts =>
      intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; exact valT_one_le t
  have hpw : (digitPsums k A g).Pairwise (· ≤ ·) := by
    unfold digitPsums
    cases h : (stripZeros A).map (encode k) ++ [encode k g] with
    | nil => simp at h
    | cons t0 ts => exact psums_pairwise t0 ts
  exact List.pairwise_cons.2 ⟨fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_rfl
      · exact h1 x hx,
    List.pairwise_cons.2 ⟨h1, hpw⟩⟩

theorem eVal_phi {k q : ℕ} (hq : q ≤ k) (A : List VT) (g : VT) :
    eVal k (.phi q A g) = collapse (weight * q + pack (1 :: 1 :: digitPsums k A g)) := by
  rw [eVal, encode_phi_eq]
  dsimp only
  rw [dite_eq_left hq]
  unfold digitPsums
  cases h : (stripZeros A).map (encode k) ++ [encode k g] with
  | nil => simp at h
  | cons t0 ts =>
    rw [valT_node]
    have hleaf : valT (T.leaf (0 : Fin (k + 1))) = 1 := by rw [T.leaf, valT_node]; simp
    have hps_ne : (psums t0 ts).map valT ≠ [] := by cases ts <;> simp [psums]
    obtain ⟨x0, xs0, hxs0⟩ := List.exists_cons_of_ne_nil hps_ne
    have hsort : sortAsc (1 :: 1 :: (psums t0 ts).map valT) = 1 :: 1 :: (psums t0 ts).map valT := by
      apply sortAsc_eq_of_pairwise
      have := digitPsums_pairwise k A g
      unfold digitPsums at this; rw [h] at this; exact this
    dsimp only
    simp only [List.map_cons, hleaf]
    split_ifs with h0
    · rw [hxs0]; simp only [thetaStar, hxs0 ▸ hsort, h0, Nat.cast_zero, mul_zero, zero_add]
    · simp only [thetaStar, hsort]

theorem eVal_phi_eps {k q : ℕ} (hq : q ≤ k) (A : List VT) (g : VT) :
    ω ^ eVal k (.phi q A g) = eVal k (.phi q A g) := by
  rw [eVal_phi hq]
  have hlen : 3 ≤ (1 :: 1 :: digitPsums k A g).length := by
    simp [digitPsums_length]
  have h1 : ∀ x ∈ 1 :: 1 :: digitPsums k A g, 1 ≤ x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_rfl
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact le_rfl
      · unfold digitPsums at hx
        cases h : (stripZeros A).map (encode k) ++ [encode k g] with
        | nil => simp at h
        | cons t0 ts =>
          rw [h] at hx
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; exact valT_one_le t
  have hbig : ∀ x ∈ 1 :: 1 :: digitPsums k A g, x < big := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact one_lt_Omega goodOmega_omegaOne
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact one_lt_Omega goodOmega_omegaOne
      · unfold digitPsums at hx
        cases h : (stripZeros A).map (encode k) ++ [encode k g] with
        | nil => simp at h
        | cons t0 ts =>
          rw [h] at hx
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; exact valT_lt_big t
  have hsort := sortAsc_eq_of_pairwise (digitPsums_pairwise k A g)
  have hge : big ≤ weight * q + pack (1 :: 1 :: digitPsums k A g) := by
    simpa only [hsort] using thetaStar_ge_big (b := q) (xs := 1 :: 1 :: digitPsums k A g)
      (Or.inr ⟨hlen, h1⟩)
  have hlt : weight * q + pack (1 :: 1 :: digitPsums k A g) < endpoint :=
    W_mul_add_lt_omega ((pack_bound hbig).trans (pow_lt_W goodOmega_omegaOne _))
  exact high_candidate_epsilon hge (collapse_isLeast hlt.le).1

theorem eVal_phi_child_lt {k q : ℕ} (hq : q ≤ k) {A : List VT} {g x : VT}
    (hx : x ∈ stripZeros A ++ [g]) : eVal k x < eVal k (.phi q A g) := by
  rw [eVal_phi hq]
  have hsort := sortAsc_eq_of_pairwise (digitPsums_pairwise k A g)
  have hbig : ∀ u ∈ 1 :: 1 :: digitPsums k A g, u < big := by
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact one_lt_Omega goodOmega_omegaOne
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact one_lt_Omega goodOmega_omegaOne
      · unfold digitPsums at hu
        cases h : (stripZeros A).map (encode k) ++ [encode k g] with
        | nil => simp at h
        | cons t0 ts =>
          rw [h] at hu
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hu; exact valT_lt_big t
  have hmem_enc : encode k x ∈ (stripZeros A).map (encode k) ++ [encode k g] := by
    rcases List.mem_append.1 hx with h | h
    · exact List.mem_append_left _ (List.mem_map_of_mem h)
    · obtain rfl := List.mem_singleton.1 h; simp
  have hex : ∃ y ∈ digitPsums k A g, eVal k x ≤ y := by
    unfold digitPsums
    cases h : (stripZeros A).map (encode k) ++ [encode k g] with
    | nil => simp at h
    | cons t0 ts =>
      rw [h, List.mem_cons] at hmem_enc
      rcases hmem_enc with heq | hmem
      · exact ⟨valT t0, psums_head_mem t0 ts, by rw [eVal, heq]⟩
      · exact psums_elem_le t0 ts hmem
  obtain ⟨y, hy, hle⟩ := hex
  have hlt := mem_lt_thetaStar (b := q) (xs := 1 :: 1 :: digitPsums k A g) hbig
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
  rw [thetaStar, hsort] at hlt
  exact hle.trans_lt hlt

/-! ## Strict order preservation of `eVal k` on normal terms below `Θ_{k+1}` -/

private theorem levels_phi_inv {k q : ℕ} {A : List VT} {g : VT} (h : Levels k (.phi q A g)) :
    q ≤ k ∧ (∀ a ∈ A, Levels k a) ∧ Levels k g := by
  simp only [Levels, VT.levOK, Bool.and_eq_true, decide_eq_true_eq, List.all_map,
    List.all_eq_true, Function.comp_def, id] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem levels_add_inv {k : ℕ} {p r : VT} (h : Levels k (.add p r)) :
    Levels k p ∧ Levels k r := by
  simp only [Levels, VT.levOK, Bool.and_eq_true] at h
  exact h

private theorem eVal_phi_arg_lt {k q : ℕ} (A : List VT) (g : VT) :
    weight * q + pack (1 :: 1 :: digitPsums k A g) < endpoint := by
  apply W_mul_add_lt_omega ((pack_bound ?_).trans (pow_lt_W goodOmega_omegaOne _))
  intro u hu
  rcases List.mem_cons.1 hu with rfl | hu
  · exact one_lt_Omega goodOmega_omegaOne
  · rcases List.mem_cons.1 hu with rfl | hu
    · exact one_lt_Omega goodOmega_omegaOne
    · unfold digitPsums at hu
      cases h : (stripZeros A).map (encode k) ++ [encode k g] with
      | nil => simp at h
      | cons t0 ts =>
        rw [h] at hu
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hu; exact valT_lt_big t

private theorem eVal_digitPsums_lt {k : ℕ} {A : List VT} {g : VT} {R : Ordinal.{0}}
    (hR : ω ^ R = R) (h : ∀ x ∈ stripZeros A ++ [g], eVal k x < R) :
    ∀ u ∈ 1 :: 1 :: digitPsums k A g, u < R := by
  intro u hu
  rcases List.mem_cons.1 hu with rfl | hu
  · exact eps_one_lt hR
  · rcases List.mem_cons.1 hu with rfl | hu
    · exact eps_one_lt hR
    · unfold digitPsums at hu
      cases heq : (stripZeros A).map (encode k) ++ [encode k g] with
      | nil => simp at heq
      | cons t0 ts =>
        rw [heq] at hu
        have hle := psums_mem_le t0 ts hu
        have hsum_eq : nadd (valT t0) (naddL (ts.map valT)) =
            naddL ((stripZeros A ++ [g]).map (eVal k)) := by
          have : (t0 :: ts).map valT = (stripZeros A ++ [g]).map (eVal k) := by
            rw [← heq, List.map_append, List.map_map, List.map_append]; rfl
          simpa only [List.map_cons, naddL] using congrArg naddL this
        rw [hsum_eq] at hle
        exact hle.trans_lt (naddL_lt_fix hR fun v hv => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact h x hx)

private theorem digitPsums_eq_ofFn (k : ℕ) (A : List VT) (g : VT) :
    digitPsums k A g =
      List.ofFn fun i : Fin ((stripZeros A ++ [g]).length) =>
        naddL (((stripZeros A ++ [g]).take (i.val + 1)).map (eVal k)) := by
  unfold digitPsums
  cases heq : (stripZeros A).map (encode k) ++ [encode k g] with
  | nil => simp at heq
  | cons t0 ts =>
    dsimp only
    have hmap : (stripZeros A ++ [g]).map (encode k) = t0 :: ts := by
      simpa [List.map_append] using heq
    have hlen : (stripZeros A ++ [g]).length = ts.length + 1 := by
      have := congrArg List.length hmap; simpa using this
    rw [psums_valT]
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
      have htake : ((stripZeros A ++ [g]).take (i + 1)).map (eVal k) =
          valT t0 :: (ts.take i).map valT := by
        have h1 : ((stripZeros A ++ [g]).take (i + 1)).map (encode k) = t0 :: ts.take i := by
          rw [List.map_take, hmap, List.take_succ_cons]
        calc ((stripZeros A ++ [g]).take (i + 1)).map (eVal k)
            = (((stripZeros A ++ [g]).take (i + 1)).map (encode k)).map valT := by
                rw [List.map_map]; rfl
          _ = (t0 :: ts.take i).map valT := by rw [h1]
          _ = valT t0 :: (ts.take i).map valT := rfl
      rw [htake, naddL]

private theorem pack_raw_of_strip_ne {A : List VT} {g : VT} (hA : A ≠ [])
    (hhead : ∀ a A', A = a :: A' → 0 < raw a) :
    big ^ A.length ≤ pack ((A ++ [g]).map raw) := by
  cases A with
  | nil => contradiction
  | cons a A' =>
    have hpos := hhead a A' rfl
    simp only [List.cons_append, List.map_cons, pack, List.length_map, List.length_append,
      List.length_cons]
    exact (le_mul_left _ hpos).trans le_self_add

private def Agree (k : ℕ) (x y : VT) : Prop :=
  (raw x < raw y → eVal k x < eVal k y) ∧ (raw x = raw y → eVal k x = eVal k y)

private theorem psums_lex_order {k : ℕ} {L1 L2 : List VT}
    (hlen : L1.length = L2.length)
    (ih : ∀ x ∈ L1, ∀ y ∈ L2, Agree k x y)
    (hpack : pack (L1.map raw) ≤ pack (L2.map raw)) :
    let P1 := List.ofFn fun i : Fin L1.length => naddL ((L1.take (i.val + 1)).map (eVal k))
    let P2 := List.ofFn fun i : Fin L2.length => naddL ((L2.take (i.val + 1)).map (eVal k))
    (pack (L1.map raw) < pack (L2.map raw) → pack P1 < pack P2) ∧
    (pack (L1.map raw) = pack (L2.map raw) → P1 = P2) := by
  have hbig_eps : ω ^ big = big := goodOmega_omegaOne.opow_eq
  have aux : ∀ (acc : Ordinal.{0}), acc < big → ∀ (X Y : List VT), X.length = Y.length →
      (∀ x ∈ X, ∀ y ∈ Y, Agree k x y) →
      pack (X.map raw) ≤ pack (Y.map raw) →
      let QX := List.ofFn fun i : Fin X.length => nadd acc (naddL ((X.take (i.val + 1)).map (eVal k)))
      let QY := List.ofFn fun i : Fin Y.length => nadd acc (naddL ((Y.take (i.val + 1)).map (eVal k)))
      (pack (X.map raw) < pack (Y.map raw) → pack QX < pack QY) ∧
      (pack (X.map raw) = pack (Y.map raw) → QX = QY) := by
    intro acc hacc X
    induction X generalizing acc with
    | nil =>
      intro Y hlen _ _
      obtain rfl : Y = [] := List.length_eq_zero_iff.1 hlen.symm
      exact ⟨fun h => (lt_irrefl _ h).elim, fun _ => rfl⟩
    | cons a X ihX =>
      intro Y hlen ihY hle
      cases Y with
      | nil => simp at hlen
      | cons b Y =>
        have hlen' : X.length = Y.length := Nat.succ.inj hlen
        have hab := ihY a (by simp) b (by simp)
        dsimp only
        have hQX_eq : (List.ofFn fun i : Fin (a :: X).length =>
            nadd acc (naddL (((a :: X).take (i.val + 1)).map (eVal k)))) =
            nadd acc (eVal k a) ::
              List.ofFn fun i : Fin X.length =>
                nadd (nadd acc (eVal k a)) (naddL ((X.take (i.val + 1)).map (eVal k))) := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            cases i with
            | zero => simp [naddL]
            | succ i =>
              simp only [List.getElem_ofFn, List.getElem_cons_succ, List.take_succ_cons,
                List.map_cons, naddL, nadd_assoc]
        have hQY_eq : (List.ofFn fun i : Fin (b :: Y).length =>
            nadd acc (naddL (((b :: Y).take (i.val + 1)).map (eVal k)))) =
            nadd acc (eVal k b) ::
              List.ofFn fun i : Fin Y.length =>
                nadd (nadd acc (eVal k b)) (naddL ((Y.take (i.val + 1)).map (eVal k))) := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            cases i with
            | zero => simp [naddL]
            | succ i =>
              simp only [List.getElem_ofFn, List.getElem_cons_succ, List.take_succ_cons,
                List.map_cons, naddL, nadd_assoc]
        rw [hQX_eq, hQY_eq]
        have hacc' : nadd acc (eVal k a) < big := by
          rw [← hbig_eps]; exact nadd_lt_opow (hbig_eps.symm ▸ hacc) (hbig_eps.symm ▸ valT_lt_big _)
        rcases lt_trichotomy (raw a) (raw b) with hlt | heq | hgt
        · refine ⟨fun _ => ?_, fun he => (he.not_lt (pack_head_lt hlt hlen')).elim⟩
          have hev : nadd acc (eVal k a) < nadd acc (eVal k b) := nadd_lt_right (hab.1 hlt)
          apply pack_prefix [] _ _ _ _ hev (by simp [hlen'])
          intro u hu
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
          rw [← hbig_eps]
          refine nadd_lt_opow (hbig_eps.symm ▸ hacc') (naddL_lt_opow fun v hv => ?_)
          obtain ⟨z, _, rfl⟩ := List.mem_map.1 hv
          exact hbig_eps.symm ▸ valT_lt_big _
        · have hev : eVal k a = eVal k b := hab.2 heq
          rw [hev] at hacc' ⊢
          have hle' : pack (X.map raw) ≤ pack (Y.map raw) := by
            simpa only [List.map_cons, pack, List.length_map, hlen', heq, add_le_add_iff_left] using hle
          have hsub := ihX (nadd acc (eVal k b)) hacc' Y hlen'
            (fun x hx y hy => ihY x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hle'
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have hlt' : pack (X.map raw) < pack (Y.map raw) := by
              simpa only [List.map_cons, pack, List.length_map, hlen', heq, add_lt_add_iff_left] using h
            have hpow : big ^ X.length = big ^ Y.length := congrArg (big ^ ·) hlen'
            rw [pack, pack, List.length_ofFn, List.length_ofFn, hpow, add_lt_add_iff_left]
            exact hsub.1 hlt'
          · have heq' : pack (X.map raw) = pack (Y.map raw) := by
              simpa only [List.map_cons, pack, List.length_map, hlen', heq, add_right_inj] using h
            rw [hsub.2 heq']
        · exact (hle.not_gt (pack_head_lt hgt hlen'.symm)).elim
  simpa only [zero_nadd] using aux 0 (Omega_pos goodOmega_omegaOne) L1 L2 hlen ih hpack

private theorem eVal_gt_one_of_ne_zero {k : ℕ} {t : VT} (ht : Normal t) (hl : Levels k t)
    (hne : t ≠ .zero) : 1 < eVal k t := by
  cases t with
  | zero => contradiction
  | phi q A g => exact eps_one_lt (eVal_phi_eps (levels_phi_inv hl).1 A g)
  | add p r =>
    rw [Normal] at ht
    have hlp := (levels_add_inv hl).1
    cases p with
    | phi q A g =>
      rw [eVal_add]
      exact (eps_one_lt (eVal_phi_eps (levels_phi_inv hlp).1 A g)).trans_le (le_nadd_left _ _)
    | _ => cases ht.1

private theorem impossible {k : ℕ} {s t : VT} (h : raw t < raw s) : Agree k s t :=
  ⟨fun e => (h.not_gt e).elim, fun e => (h.ne e.symm).elim⟩

private theorem encode_order_aux (k : ℕ) {s t : VT}
    (hs : Normal s) (ht : Normal t) (hls : Levels k s) (hlt : Levels k t) :
    Agree k s t := by
  have ih : ∀ x y : VT, sizeOf x + sizeOf y < sizeOf s + sizeOf t →
      Normal x → Normal y → Levels k x → Levels k y → Agree k x y :=
    fun x y _ hx hy hlx hly => encode_order_aux k hx hy hlx hly
  cases t with
  | zero =>
    by_cases h : s = .zero
    · subst s; exact ⟨fun h => (lt_irrefl _ h).elim, fun _ => rfl⟩
    · apply impossible; rw [raw]; exact (positive hs h).1
  | phi m B d =>
    cases s with
    | zero =>
      have hp := (positive ht (by simp)).1
      have hgt := eVal_gt_one_of_ne_zero ht hlt (by simp)
      exact ⟨fun _ => eVal_zero k ▸ hgt, fun h => (hp.ne' (by simpa only [raw] using h.symm)).elim⟩
    | add p r =>
      have hs' := hs
      rw [Normal] at hs'
      have hlp := (levels_add_inv hls).1
      have hlr := (levels_add_inv hls).2
      have hup : raw p < raw (.add p r) := by
        rw [raw]; exact lt_add_of_pos_right _ (positive hs'.2.2.1 hs'.2.2.2.1).1
      rcases lt_or_ge (raw p) (raw (.phi m B d)) with h | h
      · have hsum := sum_below hs (t := .phi m B d) rfl h
        have hr : raw r < raw (.phi m B d) :=
          (show raw r ≤ raw (.add p r) by rw [raw]; exact le_add_self).trans_lt hsum
        have hp := (ih p _ (by simp only [VT.add.sizeOf_spec]; omega) hs'.2.1 ht hlp hlt).1 h
        have hh := (ih r _ (by simp only [VT.add.sizeOf_spec]; omega) hs'.2.2.1 ht hlr hlt).1 hr
        have he := eVal_phi_eps (levels_phi_inv hlt).1 B d
        exact ⟨fun _ => by
          rw [eVal_add, ← he]; exact nadd_lt_opow (he.symm ▸ hp) (he.symm ▸ hh),
          fun e => (hsum.ne e).elim⟩
      · exact impossible (h.trans_lt hup)
    | phi q A g =>
      obtain ⟨hq, hlA, hlg⟩ := levels_phi_inv hls
      obtain ⟨hm, hlB, hld⟩ := levels_phi_inv hlt
      have hsN := hs; rw [Normal] at hsN
      have htN := ht; rw [Normal] at htN
      have subL : ∀ x ∈ stripZeros A ++ [g], Normal x ∧ Levels k x ∧ sizeOf x < sizeOf (VT.phi q A g) := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have hx' := stripZeros_mem hx
          exact ⟨hsN.1 x hx', hlA x hx', size_arg_lt hx'⟩
        · obtain rfl := List.mem_singleton.1 hx
          exact ⟨hsN.2, hlg, size_last_lt ..⟩
      have subR : ∀ y ∈ stripZeros B ++ [d], Normal y ∧ Levels k y ∧ sizeOf y < sizeOf (VT.phi m B d) := by
        intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · have hy' := stripZeros_mem hy
          exact ⟨htN.1 y hy', hlB y hy', size_arg_lt hy'⟩
        · obtain rfl := List.mem_singleton.1 hy
          exact ⟨htN.2, hld, size_last_lt ..⟩
      have hargL : arg q (stripZeros A) g = arg q A g := stripZeros_arg q A g
      have hargR : arg m (stripZeros B) d = arg m B d := stripZeros_arg m B d
      have coeff : raw (.phi q A g) ≤ raw (.phi m B d) →
          ∀ x ∈ stripZeros A ++ [g], eVal k x < eVal k (.phi m B d) := by
        intro hle x hx
        obtain ⟨hn, hlv, hsz⟩ := subL x hx
        have hxr : raw x < raw (.phi m B d) := by
          have hmem : x ∈ A ++ [g] := by
            rcases List.mem_append.1 hx with hx | hx
            · exact List.mem_append_left _ (stripZeros_mem hx)
            · exact List.mem_append_right _ hx
          exact (coefficient_lt hmem).trans_le hle
        exact (ih x (.phi m B d) (by omega) hn ht hlv hlt).1 hxr
      have same_level : q = m → arg q (stripZeros A) g ≤ arg m (stripZeros B) d →
          raw (.phi q A g) ≤ raw (.phi m B d) →
          (arg q (stripZeros A) g < arg m (stripZeros B) d →
            eVal k (.phi q A g) < eVal k (.phi m B d)) ∧
          (arg q (stripZeros A) g = arg m (stripZeros B) d →
            eVal k (.phi q A g) = eVal k (.phi m B d)) := by
        rintro rfl ha hle
        have hcoeff := coeff hle
        have hpack_le : pack ((stripZeros A ++ [g]).map raw) ≤ pack ((stripZeros B ++ [d]).map raw) :=
          (add_le_add_iff_left _).1 ha
        have hlen_le : (stripZeros A).length ≤ (stripZeros B).length := by
          by_contra! hgt
          have hAne : stripZeros A ≠ [] := by
            intro h0; rw [h0] at hgt; simp at hgt
          have hhead : ∀ a A', stripZeros A = a :: A' → 0 < raw a := fun a A' hAA' => by
            have ha_mem : a ∈ stripZeros A ++ [g] := by rw [hAA']; simp
            exact (positive (subL a ha_mem).1 (stripZeros_head_ne hAA')).1
          have hlo := pack_raw_of_strip_ne (g := g) hAne hhead
          have hhi : pack ((stripZeros B ++ [d]).map raw) < big ^ (stripZeros B).length.succ := by
            have := pack_bound (l := (stripZeros B ++ [d]).map raw) small
            simpa only [List.length_map, List.length_append, List.length_singleton] using this
          have hpow : big ^ (stripZeros B).length.succ ≤ big ^ (stripZeros A).length :=
            pow_le_pow' goodOmega_omegaOne (by omega)
          exact hpack_le.not_gt (hhi.trans_le (hpow.trans hlo))
        have hval_lt_of_pack : pack (1 :: 1 :: digitPsums k A g) < pack (1 :: 1 :: digitPsums k B d) →
            eVal k (.phi q A g) < eVal k (.phi q B d) := by
          intro hp
          rw [eVal_phi hq, eVal_phi hm]
          have hlt_arg : weight * q + pack (1 :: 1 :: digitPsums k A g) <
              weight * q + pack (1 :: 1 :: digitPsums k B d) := (add_lt_add_iff_left _).2 hp
          refine (collapse_lt_iff hlt_arg (eVal_phi_arg_lt B d).le).2 ?_
          rw [← eVal_phi hm]
          exact affordable_poly q (eVal_digitPsums_lt (eVal_phi_eps hm B d) hcoeff)
            (eVal_phi_eps hm B d) (valT_lt_big _).le
        rcases hlen_le.lt_or_eq with hlen_lt | hlen_eq
        · have hBne : stripZeros B ≠ [] := by
            intro h0; rw [h0] at hlen_lt; simp at hlen_lt
          have hhead : ∀ b B', stripZeros B = b :: B' → 0 < raw b := fun b B' hBB' => by
            have hb_mem : b ∈ stripZeros B ++ [d] := by rw [hBB']; simp
            exact (positive (subR b hb_mem).1 (stripZeros_head_ne hBB')).1
          have harg_lt : arg q (stripZeros A) g < arg q (stripZeros B) d := by
            apply (add_lt_add_iff_left _).2
            have h1 : pack ((stripZeros A ++ [g]).map raw) < big ^ ((stripZeros A).length + 1) := by
              simpa [List.length_map, List.length_append] using
                pack_bound (l := (stripZeros A ++ [g]).map raw) small
            exact h1.trans_le ((pow_le_pow' goodOmega_omegaOne (by omega)).trans
              (pack_raw_of_strip_ne (g := d) hBne hhead))
          refine ⟨fun _ => hval_lt_of_pack ?_, fun he => (harg_lt.ne he).elim⟩
          have hbigL : ∀ u ∈ 1 :: 1 :: digitPsums k A g, u < big := fun u hu =>
            (eVal_digitPsums_lt (eVal_phi_eps hm B d) hcoeff u hu).trans (valT_lt_big _)
          have h1R : ∀ u ∈ 1 :: 1 :: digitPsums k B d, 1 ≤ u := by
            intro u hu
            rcases List.mem_cons.1 hu with rfl | hu
            · exact le_rfl
            · rcases List.mem_cons.1 hu with rfl | hu
              · exact le_rfl
              · unfold digitPsums at hu
                cases heq : (stripZeros B).map (encode k) ++ [encode k d] with
                | nil => simp at heq
                | cons t0 ts =>
                  rw [heq] at hu; obtain ⟨t, _, rfl⟩ := List.mem_map.1 hu; exact valT_one_le t
          have h1 : pack (1 :: 1 :: digitPsums k A g) < big ^ (1 :: 1 :: digitPsums k A g).length :=
            pack_bound hbigL
          have h2 : big ^ (1 :: 1 :: digitPsums k A g).length ≤
              big ^ ((1 :: 1 :: digitPsums k B d).length - 1) := by
            apply pow_le_pow' goodOmega_omegaOne
            simp only [List.length_cons, digitPsums_length]; omega
          exact h1.trans_le (h2.trans (pack_pos_ge_pow (by simp) h1R))
        · have hlex := psums_lex_order (k := k)
            (L1 := stripZeros A ++ [g]) (L2 := stripZeros B ++ [d])
            (by simp [hlen_eq])
            (fun x hx y hy => by
              obtain ⟨hnx, hlvx, hszx⟩ := subL x hx
              obtain ⟨hny, hlvy, hszy⟩ := subR y hy
              exact ih x y (by omega) hnx hny hlvx hlvy)
            hpack_le
          dsimp only at hlex
          rw [← digitPsums_eq_ofFn, ← digitPsums_eq_ofFn] at hlex
          refine ⟨fun hlt_arg => hval_lt_of_pack ?_, fun heq_arg => ?_⟩
          · have hlt_p : pack ((stripZeros A ++ [g]).map raw) < pack ((stripZeros B ++ [d]).map raw) :=
              (add_lt_add_iff_left _).1 hlt_arg
            have hp := hlex.1 hlt_p
            simp only [pack, List.length_cons, digitPsums_length, hlen_eq, add_lt_add_iff_left]
            exact hp
          · have heq_p : pack ((stripZeros A ++ [g]).map raw) = pack ((stripZeros B ++ [d]).map raw) :=
              add_left_cancel heq_arg
            rw [eVal_phi hq, eVal_phi hm, hlex.2 heq_p]
      constructor
      · intro h
        by_cases hr : ∀ y ∈ stripZeros B ++ [d], raw y < raw (.phi q A g)
        · rcases lt_trichotomy (arg q A g) (arg m B d) with harg | harg | harg
          · rcases lt_trichotomy q m with hl | rfl | hl
            · rw [eVal_phi hq, eVal_phi hm]
              have harg_lt : weight * q + pack (1 :: 1 :: digitPsums k A g) <
                  weight * m + pack (1 :: 1 :: digitPsums k B d) := by
                have hbigL : ∀ u ∈ 1 :: 1 :: digitPsums k A g, u < big := fun u hu =>
                  (eVal_digitPsums_lt (eVal_phi_eps hm B d) (coeff h.le) u hu).trans (valT_lt_big _)
                exact (W_mul_add_lt ((pack_bound hbigL).trans (pow_lt_W goodOmega_omegaOne _)) hl).trans_le
                  le_self_add
              refine (collapse_lt_iff harg_lt (eVal_phi_arg_lt B d).le).2 ?_
              rw [← eVal_phi hm]
              exact affordable_poly q (eVal_digitPsums_lt (eVal_phi_eps hm B d) (coeff h.le))
                (eVal_phi_eps hm B d) (valT_lt_big _).le
            · exact (same_level rfl (by rw [hargL, hargR]; exact harg.le) h.le).1 (by rwa [hargL, hargR])
            · have hrev : arg m B d < arg q A g :=
                (W_mul_add_lt ((pack_bound small).trans (pow_lt_W goodOmega_omegaOne _)) hl).trans_le le_self_add
              exact (hrev.not_gt harg).elim
          · rw [raw_phi, raw_phi, harg] at h; exact (lt_irrefl _ h).elim
          · have hbigR : ∀ y ∈ B ++ [d], raw y < raw (.phi q A g) := by
              intro y hy
              by_cases h0 : y = .zero
              · subst h0; rw [raw]; exact (positive hs (by simp)).1
              · have hy' : y ∈ stripZeros B ++ [d] := by
                  rcases List.mem_append.1 hy with hy | hy
                  · have hstrip : ∀ L : List VT, y ∈ L → y ≠ .zero → y ∈ stripZeros L := by
                      intro L; induction L with
                      | nil => intro hm; simp at hm
                      | cons z L ihL =>
                        intro hm hne
                        cases z with
                        | zero =>
                          rcases List.mem_cons.1 hm with rfl | hm
                          · exact (hne rfl).elim
                          · exact ihL hm hne
                        | add _ _ | phi _ _ _ => exact hm
                    exact List.mem_append_left _ (hstrip B hy h0)
                  · exact List.mem_append_right _ hy
                exact hr y hy'
            exact (h.not_gt (smaller_arg harg hbigR)).elim
        · push Not at hr
          obtain ⟨y, hy, hyv⟩ := hr
          obtain ⟨hny, hlvy, hszy⟩ := subR y hy
          have hcomp := ih (.phi q A g) y (by omega) hs hny hls hlvy
          rcases hyv.lt_or_eq with h' | h'
          · exact (hcomp.1 h').trans (eVal_phi_child_lt hm hy)
          · exact (hcomp.2 h').trans_lt (eVal_phi_child_lt hm hy)
      · intro h
        have he : arg q A g = arg m B d := collapse_injective_on
          (below q small).le (below m small).le ((raw_phi ..).symm.trans (h.trans (raw_phi ..)))
        rcases lt_trichotomy q m with hl | rfl | hl
        · have hlt' : arg q A g < arg m B d :=
            (W_mul_add_lt ((pack_bound small).trans (pow_lt_W goodOmega_omegaOne _)) hl).trans_le le_self_add
          exact (hlt'.ne he).elim
        · exact (same_level rfl (by rw [hargL, hargR, he]) h.le).2 (by rw [hargL, hargR, he])
        · have hlt' : arg m B d < arg q A g :=
            (W_mul_add_lt ((pack_bound small).trans (pow_lt_W goodOmega_omegaOne _)) hl).trans_le le_self_add
          exact (hlt'.ne he.symm).elim
  | add p r =>
    have ht' := ht
    rw [Normal] at ht'
    have hlp := (levels_add_inv hlt).1
    have hlr := (levels_add_inv hlt).2
    have hr := (positive ht'.2.2.1 ht'.2.2.2.1).1
    have hraw : raw p < raw (.add p r) := by rw [raw]; exact lt_add_of_pos_right _ hr
    have hval : eVal k p < eVal k (.add p r) := by
      rw [eVal_add]; exact lt_nadd_left (zero_lt_one.trans_le (valT_one_le _))
    have ihp := ih s p (by simp only [VT.add.sizeOf_spec]; omega) hs ht'.2.1 hls hlp
    rcases lt_trichotomy (raw s) (raw p) with h | h | h
    · exact ⟨fun _ => (ihp.1 h).trans hval, fun e => ((h.trans hraw).ne e).elim⟩
    · exact ⟨fun _ => (ihp.2 h).trans_lt hval, fun e => (hraw.ne (h.symm.trans e)).elim⟩
    · cases s with
      | zero => rw [raw] at h; exact (not_lt_of_ge zero_le h).elim
      | phi => exact impossible (sum_below ht rfl h)
      | add q u =>
        have hs' := hs
        rw [Normal] at hs'
        have hlq := (levels_add_inv hls).1
        have hlu := (levels_add_inv hls).2
        rcases lt_trichotomy (raw q) (raw p) with hqp | hqp | hpq
        · exact (h.not_gt (sum_below hs ht'.1 hqp)).elim
        · have hq := (ih q p (by simp only [VT.add.sizeOf_spec]; omega) hs'.2.1 ht'.2.1 hlq hlp).2 hqp
          have htail := ih u r (by simp only [VT.add.sizeOf_spec]; omega) hs'.2.2.1 ht'.2.2.1 hlu hlr
          constructor
          · intro e
            rw [raw, raw, hqp, add_lt_add_iff_left] at e
            rw [eVal_add, eVal_add, hq]
            exact nadd_lt_right (htail.1 e)
          · intro e
            rw [raw, raw, hqp, add_right_inj] at e
            rw [eVal_add, eVal_add, hq, htail.2 e]
        · apply impossible
          apply (sum_below ht hs'.1 hpq).trans_le
          rw [raw]; exact le_self_add
termination_by sizeOf s + sizeOf t

theorem encode_strict {k : ℕ} {s t : VT} (hs : Normal s) (ht : Normal t)
    (hls : Levels k s) (hlt : Levels k t) (h : raw s < raw t) :
    valT (encode k s) < valT (encode k t) :=
  (encode_order_aux k hs ht hls hlt).1 h

/-! ## Strict level containment and size bound for `encode` -/

theorem strict_levels {k : ℕ} (t : VT) (ht : raw t < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0}))) :
    Levels k t := by
  induction t using VT.ind with
  | hz => simp [Levels, VT.levOK]
  | ha p r ip ir =>
    rw [raw] at ht
    rw [Levels, VT.levOK]
    exact Bool.and_eq_true_iff.2 ⟨ip (le_self_add.trans_lt ht), ir (le_add_self.trans_lt ht)⟩
  | hp q A g ih hg =>
    have hq : q ≤ k := by
      by_contra! hq
      let a := arg q A g
      have high : big ≤ a := by
        have e : q = (q - 1) + 1 := by omega
        simpa only [a, arg, argument, ← e] using argument_ge_big (q - 1) ((A ++ [g]).map raw)
      have he := high_candidate_epsilon high (raw_candidate q A g)
      have le : weight * ((k + 1 : ℕ) : Ordinal.{0}) ≤ a :=
        (mul_le_mul_right (by exact_mod_cast hq : ((k + 1 : ℕ) : Ordinal.{0}) ≤ q) _).trans le_self_add
      rcases le.lt_or_eq with lt | eq
      · have aff := affordable_poly (k + 1) (l := []) (by simp) he (raw_candidate q A g).1.le
        rw [raw_phi] at ht aff
        exact ht.asymm ((collapse_lt_iff lt (below q small).le).2 (by simpa only [pack, add_zero] using aff))
      · rw [raw_phi] at ht
        exact ht.ne (congrArg collapse eq.symm)
    have child {x} (hx : x ∈ A ++ [g]) := (coefficient_lt (q := q) hx).trans ht
    simpa only [Levels, VT.levOK, Bool.and_eq_true, decide_eq_true_eq, List.all_map,
      List.all_eq_true, Function.comp_def, id] using
      And.intro (And.intro hq (fun x hx => ih x hx (child (List.mem_append_left _ hx)))) (hg (child (by simp)))

theorem encode_reflect (k : ℕ) {u v : VT} (hu : Normal u) (hv : Normal v)
    (hcap : raw u < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})))
    (hlt : raw v < raw u) : ¬ T.Emb (encode k u) (encode k v) :=
  not_emb_of_valT_lt (encode_strict hv hu (strict_levels v (hlt.trans hcap)) (strict_levels u hcap) hlt)

private theorem psums_size {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    T.sizeL (psums acc ts) ≤ (ts.length + 1) * (acc.size + T.sizeL ts + ts.length) := by
  induction ts generalizing acc with
  | nil => simp [psums, T.sizeL]
  | cons t ts ih =>
    have hacc : (T.node (0 : Fin (k + 1)) [acc, t]).size = 1 + acc.size + t.size := by
      simp [T.size, T.sizeL]; omega
    have hstep := ih (T.node 0 [acc, t])
    rw [hacc] at hstep
    simp only [psums, T.sizeL, List.length_cons] at hstep ⊢
    nlinarith

private theorem sizeL_map_le {α : Type*} {L : Type} (f : α → T L) (l : List α) (M : ℕ)
    (h : ∀ x ∈ l, (f x).size ≤ M) : T.sizeL (l.map f) ≤ l.length * M := by
  induction l with
  | nil => simp [T.sizeL]
  | cons x l ih =>
    have hx := h x (by simp)
    have hl := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, T.sizeL, List.length_cons, Nat.succ_mul]
    omega

theorem encode_size_le (k : ℕ) : ∀ (n : ℕ) (t : VT), sizeOf t ≤ n → (encode k t).size ≤ sizeBound n
  | 0, t, h => by cases t <;> simp at h
  | n + 1, t, h => by
    cases t with
    | zero =>
      rw [encode_zero]
      have h1 : 1 ≤ sizeBound (n + 1) := sizeBound_mono (Nat.zero_le _)
      simpa [T.leaf, T.size, T.sizeL] using h1
    | add p r =>
      simp only [VT.add.sizeOf_spec] at h
      have hp := encode_size_le k n p (by omega)
      have hr := encode_size_le k n r (by omega)
      rw [encode_add]
      change 1 + ((encode k p).size + ((encode k r).size + 0)) ≤ grow n (sizeBound n)
      unfold grow
      have hfac : 2 ≤ (n + 4) * (n + 4) * (n + 4) := by nlinarith
      have hmul : 2 * (sizeBound n + 2) ≤ (n + 4) * (n + 4) * (n + 4) * (sizeBound n + 2) :=
        Nat.mul_le_mul_right _ hfac
      omega
    | phi q A g =>
      simp only [VT.phi.sizeOf_spec] at h
      have hlenA : (stripZeros A).length ≤ n := by
        have h1 := stripZeros_length_le A
        have h2 := len_le A
        omega
      have hmem : ∀ a ∈ stripZeros A, (encode k a).size ≤ sizeBound n := fun a ha =>
        encode_size_le k n a (by have := List.sizeOf_lt_of_mem (stripZeros_mem ha); omega)
      have hg : (encode k g).size ≤ sizeBound n := encode_size_le k n g (by omega)
      rw [encode_phi_eq]
      dsimp only
      cases heq : (stripZeros A).map (encode k) ++ [encode k g] with
      | nil => simp at heq
      | cons t0 ts =>
        have htot_len : ts.length = (stripZeros A).length := by
          have := congrArg List.length heq
          simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at this
          omega
        have htot_sz : t0.size + T.sizeL ts ≤ (ts.length + 1) * sizeBound n := by
          have h1 : T.sizeL (t0 :: ts) = T.sizeL ((stripZeros A).map (encode k) ++ [encode k g]) :=
            congrArg T.sizeL heq.symm
          have h2 : T.sizeL ((stripZeros A).map (encode k) ++ [encode k g]) =
              T.sizeL ((stripZeros A).map (encode k)) + (encode k g).size := by
            clear heq h1
            induction (stripZeros A).map (encode k) with
            | nil => simp [T.sizeL]
            | cons x l ih => simp [T.sizeL, ih]; omega
          have h3 := sizeL_map_le (encode k) (stripZeros A) (sizeBound n) hmem
          simp only [T.sizeL] at h1
          rw [h1, h2, htot_len, Nat.succ_mul]
          omega
        have hps := psums_size t0 ts
        change 1 + (1 + (1 + T.sizeL (psums t0 ts))) ≤ grow n (sizeBound n)
        unfold grow
        have htsn : ts.length ≤ n := htot_len ▸ hlenA
        have hinner : t0.size + T.sizeL ts + ts.length ≤ (n + 1) * (sizeBound n + 1) := by
          have h1 : (ts.length + 1) * sizeBound n ≤ (n + 1) * sizeBound n :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith
        have houter : (ts.length + 1) * (t0.size + T.sizeL ts + ts.length) ≤
            (n + 1) * ((n + 1) * (sizeBound n + 1)) :=
          Nat.mul_le_mul (by omega) hinner
        have hcube : (n + 1) * (n + 1) ≤ (n + 4) * (n + 4) := by nlinarith
        have hbig : (n + 1) * ((n + 1) * (sizeBound n + 1)) + 3 ≤
            (n + 4) * (n + 4) * (n + 4) * (sizeBound n + 2) := by
          have h2 : (n + 1) * ((n + 1) * (sizeBound n + 1)) ≤
              (n + 4) * (n + 4) * (sizeBound n + 1) := by
            rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hcube
          have h3 : (n + 4) * (n + 4) * (sizeBound n + 1) * 4 ≤
              (n + 4) * (n + 4) * (n + 4) * (sizeBound n + 2) := by
            have : (n + 4) * (n + 4) * 4 ≤ (n + 4) * (n + 4) * (n + 4) :=
              Nat.mul_le_mul_left _ (by omega)
            have h4 := Nat.mul_le_mul this (show sizeBound n + 1 ≤ sizeBound n + 2 by omega)
            nlinarith
          nlinarith
        omega

theorem encode_size (k : ℕ) (t : VT) : (encode k t).size ≤ sizeBound (sizeOf t) + 1 :=
  (encode_size_le k (sizeOf t) t le_rfl).trans (Nat.le_succ _)

/-! ## Exact rank lower bound `Θ_{k+1} ≤ ρ []` -/

/-- For every ordinal rank `ρ` that strictly decreases along bad extensions of `(k+1)`-labelled
trees, `ρ [] ≥ Θ_{k+1} = ϑ(Ω^ω · (k + 1))`. -/
theorem tree_rank_lower (k : ℕ) (ρ : List (T (Fin (k + 1))) → Ordinal.{0})
    (hρ : ∀ s x, BadR T.Emb (s ++ [x]) → ρ (s ++ [x]) < ρ s) :
    collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})) ≤ ρ [] := by
  let θ := collapse (weight * ((k + 1 : ℕ) : Ordinal.{0}))
  have hθ_lt : θ < limitOrdinal := collapse_level_lt_top (k + 1)
  let name (α : Ordinal.{0}) : VT :=
    if h : α < θ then (exists_normal_name (h.trans hθ_lt)).choose else .zero
  have hname : ∀ α < θ, Normal (name α) ∧ raw (name α) = α := fun α hα => by
    simpa only [name, dite_eq_left hα] using (exists_normal_name (hα.trans hθ_lt)).choose_spec
  let ψ (α : Ordinal.{0}) : T (Fin (k + 1)) := encode k (name α)
  have hψ : ∀ {β α}, β < α → α < θ → ¬ T.Emb (ψ α) (ψ β) := by
    intro β α hβα hα
    have h1 := hname α hα
    have h2 := hname β (hβα.trans hα)
    exact encode_reflect k h1.1 h2.1 (h1.2.trans_lt hα) (h2.2.trans_lt (hβα.trans_eq h1.2.symm))
  have main : ∀ α ≤ θ, ∀ s : List (T (Fin (k + 1))),
      BadR T.Emb s → (∀ x ∈ s, ∀ γ < α, ¬ T.Emb x (ψ γ)) → α ≤ ρ s := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro hα s hs hav
      refine le_of_forall_lt fun β hβα => ?_
      have hβθ : β < θ := hβα.trans_le hα
      have hbad : BadR T.Emb (s ++ [ψ β]) := by
        intro i j hij hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hj' : j < s.length
        · rw [List.getElem_append_left (hij.trans hj'), List.getElem_append_left hj']
          exact hs i j hij hj'
        · have hjeq : j = s.length := by omega
          subst hjeq
          rw [List.getElem_append_left hij, List.getElem_append_right le_rfl]
          simpa using hav s[i] (List.getElem_mem hij) β hβα
      have hav' : ∀ x ∈ s ++ [ψ β], ∀ γ < β, ¬ T.Emb x (ψ γ) := by
        intro x hx γ hγβ
        rcases List.mem_append.1 hx with hx | hx
        · exact hav x hx γ (hγβ.trans hβα)
        · obtain rfl := List.mem_singleton.1 hx
          exact hψ hγβ hβθ
      exact (ih β hβα hβθ.le (s ++ [ψ β]) hbad hav').trans_lt (hρ s (ψ β) hbad)
  exact main θ le_rfl [] (by intro i j hij hj; simp at hj) (by simp)

end
end TreeLean.FDW.ThetaCode
