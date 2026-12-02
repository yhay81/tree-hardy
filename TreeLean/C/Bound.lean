import TreeLean.C.Ord
import Mathlib.Data.List.GetD

/-!
# M8-C3: the bounding lemma (after Weiermann 1994, Lemma 5.1) — sums and products

`Good Y z Y' e`: the name `Y'` and the map `e` witness that the *residual*
`Y(z) = {u ∈ Y : z ≰ u}` quasi-embeds into `Y'`, and `o Y' < o Y`.
-/

open Ordinal Classical

namespace TreeLean.C

open TreeLean

noncomputable section

/-- **The bounding property** of a residual. -/
structure Good (Y : Nm) (z : U) (Y' : Nm) (e : U → U) : Prop where
  lt : o Y' < o Y
  mem : ∀ u, mem Y u → ¬ le Y z u → C.mem Y' (e u)
  refl : ∀ u u', C.mem Y u → ¬ le Y z u → C.mem Y u' → ¬ le Y z u' → le Y' (e u) (e u') →
    le Y u u'

/-! ## List access -/

theorem memL_iff : ∀ (Bs : List Nm) (k : ℕ) (x : U), memL Bs k x ↔ ∃ h : k < Bs.length, mem Bs[k] x
  | [], k, x => by simp [memL]
  | B :: Bs, 0, x => by simp [memL]
  | B :: Bs, k + 1, x => by simp [memL, memL_iff Bs k x]

theorem leL_iff : ∀ (Bs : List Nm) (k : ℕ) (x y : U),
    leL Bs k x y ↔ ∃ h : k < Bs.length, le Bs[k] x y
  | [], k, x, y => by simp [leL]
  | B :: Bs, 0, x, y => by simp [leL]
  | B :: Bs, k + 1, x, y => by simp [leL, leL_iff Bs k x y]

theorem memP_iff : ∀ (Bs : List Nm) (xs : List U),
    memP Bs xs ↔ ∃ h : xs.length = Bs.length, ∀ k (hk : k < Bs.length), mem Bs[k] (xs[k]'(h ▸ hk))
  | [], [] => by simp [memP]
  | [], x :: xs => by simp [memP]
  | B :: Bs, [] => by simp [memP]
  | B :: Bs, x :: xs => by
    rw [memP, memP_iff Bs xs]
    constructor
    · rintro ⟨h0, h, hk⟩
      refine ⟨by simp [h], fun k hk' => ?_⟩
      rcases k with _ | k
      · exact h0
      · exact hk k (by simpa using hk')
    · rintro ⟨h, hk⟩
      exact ⟨hk 0 (by simp), by simpa using h, fun k hk' => hk (k + 1) (by simpa using hk')⟩

theorem leP_iff : ∀ (Bs : List Nm) (xs ys : List U),
    leP Bs xs ys ↔ ∃ (h : xs.length = Bs.length) (h' : ys.length = Bs.length),
      ∀ k (hk : k < Bs.length), le Bs[k] (xs[k]'(h ▸ hk)) (ys[k]'(h' ▸ hk))
  | [], [], [] => by simp [leP]
  | [], x :: xs, _ => by simp [leP]
  | [], [], y :: ys => by simp [leP]
  | B :: Bs, [], _ => by simp [leP]
  | B :: Bs, _ :: _, [] => by simp [leP]
  | B :: Bs, x :: xs, y :: ys => by
    rw [leP, leP_iff Bs xs ys]
    constructor
    · rintro ⟨h0, h, h', hk⟩
      refine ⟨by simp [h], by simp [h'], fun k hk' => ?_⟩
      rcases k with _ | k
      · exact h0
      · exact hk k (by simpa using hk')
    · rintro ⟨h, h', hk⟩
      exact ⟨hk 0 (by simp), by simpa using h, by simpa using h',
        fun k hk' => hk (k + 1) (by simpa using hk')⟩

theorem mem_sumL (Bs : List Nm) (i : ℕ) (x : U) :
    mem (.sumL Bs) (T.node i [x]) ↔ memL Bs i x := by
  simp [mem]

theorem le_sumL (Bs : List Nm) (i i' : ℕ) (x x' : U) :
    le (.sumL Bs) (T.node i [x]) (T.node i' [x']) ↔ i = i' ∧ leL Bs i x x' := by
  rw [le]

theorem mem_sumL_inv {Bs : List Nm} {u : U} (h : mem (.sumL Bs) u) :
    ∃ i x, u = T.node i [x] ∧ memL Bs i x := by
  obtain ⟨i, cs⟩ := u
  rw [mem] at h
  obtain ⟨x, rfl, hx⟩ := h
  exact ⟨i, x, rfl, hx⟩

theorem oL_set (Bs : List Nm) (i : ℕ) (B : Nm) : oL (Bs.set i B) = (oL Bs).set i (o B) := by
  rw [oL_eq, oL_eq, List.map_set]

/-! ## Sums -/

/-- The residual map of a sum. -/
def eSum (i : ℕ) (e : U → U) : U → U
  | T.node k [y] => if k = i then T.node i [e y] else T.node k [y]
  | u => u

theorem good_sumL {Bs : List Nm} {i : ℕ} {x : U} (hi : i < Bs.length) {B' : Nm} {e : U → U}
    (hg : Good Bs[i] x B' e) : Good (.sumL Bs) (T.node i [x]) (.sumL (Bs.set i B')) (eSum i e) where
  lt := by
    simp only [o, oL_set]
    exact naddL_set_lt _ i (by simpa [oL_eq] using hi) (by simpa [oL_eq] using hg.lt)
  mem := by
    intro u hu hz
    obtain ⟨k, y, rfl, hy⟩ := mem_sumL_inv hu
    rw [eSum]
    rw [memL_iff] at hy
    obtain ⟨hk, hy⟩ := hy
    split_ifs with hki
    · subst hki
      rw [mem_sumL, memL_iff]
      refine ⟨by simpa using hk, ?_⟩
      simp only [List.getElem_set_self]
      refine hg.mem y hy fun hle => hz ?_
      rw [le_sumL, leL_iff]; exact ⟨rfl, hk, hle⟩
    · rw [mem_sumL, memL_iff]
      refine ⟨by simpa using hk, ?_⟩
      rwa [List.getElem_set_ne (Ne.symm hki)]
  refl := by
    intro u u' hu hz hu' hz' hle
    obtain ⟨k, y, rfl, hy⟩ := mem_sumL_inv hu
    obtain ⟨k', y', rfl, hy'⟩ := mem_sumL_inv hu'
    rw [memL_iff] at hy hy'
    obtain ⟨hk, hy⟩ := hy
    obtain ⟨hk', hy'⟩ := hy'
    simp only [eSum] at hle
    rw [le_sumL, leL_iff]
    by_cases hki : k = i
    · subst hki
      rw [ite_eq_left rfl] at hle
      by_cases hki' : k' = k
      · subst hki'
        rw [ite_eq_left rfl, le_sumL, leL_iff] at hle
        obtain ⟨_, hk2, hle⟩ := hle
        simp only [List.getElem_set_self] at hle
        refine ⟨rfl, hk, hg.refl y y' hy ?_ hy' ?_ hle⟩
        · exact fun h => hz (by rw [le_sumL, leL_iff]; exact ⟨rfl, hk, h⟩)
        · exact fun h => hz' (by rw [le_sumL, leL_iff]; exact ⟨rfl, hk', h⟩)
      · rw [ite_eq_right hki', le_sumL] at hle
        exact absurd hle.1.symm hki'
    · rw [ite_eq_right hki] at hle
      by_cases hki' : k' = i
      · rw [ite_eq_left hki', le_sumL] at hle
        exact absurd hle.1 hki
      · rw [ite_eq_right hki', le_sumL, leL_iff] at hle
        obtain ⟨rfl, hk2, hle⟩ := hle
        rw [List.getElem_set_ne (Ne.symm hki)] at hle
        exact ⟨rfl, hk, hle⟩

/-! ## Products -/

instance : Inhabited Nm := ⟨.sumL []⟩
instance : Inhabited U := ⟨T.node 0 []⟩

theorem oL_ofFn {n : ℕ} (f : Fin n → Nm) : oL (List.ofFn f) = List.ofFn (fun i => o (f i)) := by
  rw [oL_eq, List.map_ofFn]; rfl

theorem mem_prodL_inv {Bs : List Nm} {u : U} (h : mem (.prodL Bs) u) :
    ∃ ys, u = T.node 0 ys ∧ memP Bs ys := by
  obtain ⟨a, ys⟩ := u
  rw [mem] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨ys, rfl, h⟩

/-- The residual map of a product: tag by the first failing coordinate and residualise it. -/
def eProd (n : ℕ) (P : ℕ → U → Prop) (e : ℕ → U → U) : U → U
  | T.node a ys =>
    if h : ∃ i, i < n ∧ ¬ P i (ys.getD i default) then
      T.node (Nat.find h) [T.node 0 (ys.set (Nat.find h) (e (Nat.find h) (ys.getD (Nat.find h) default)))]
    else T.node a ys

theorem good_prodL {Bs : List Nm} {xs : List U} (hxs : memP Bs xs) (B' : ℕ → Nm) (e : ℕ → U → U)
    (hg : ∀ i (hi : i < Bs.length), Good Bs[i] (xs.getD i default) (B' i) (e i)) :
    Good (.prodL Bs) (T.node 0 xs)
      (.sumL (List.ofFn fun i : Fin Bs.length => .prodL (Bs.set i (B' i))))
      (eProd Bs.length (fun i y => le (Bs.getD i default) (xs.getD i default) y) e) where
  lt := by
    simp only [o, oL_ofFn]
    refine naddL_lt_fix (o_prodL_eps Bs) fun a ha => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    simp only [oL_set]
    have hsum : naddL (oL Bs) < FDW.big := by
      rw [oL_eq]
      exact naddL_lt_fix Theta.goodOmega_omegaOne.opow_eq fun x hx => by
        obtain ⟨B, _, rfl⟩ := List.mem_map.1 hx; exact o_lt_big B
    exact collapse_big_add_lt
      (naddL_set_lt _ i (by simp [oL_eq]) (by simpa [oL_eq] using (hg i i.2).lt)) hsum
  mem := by
    intro u hu hz
    obtain ⟨ys, rfl, hys⟩ := mem_prodL_inv hu
    obtain ⟨hl, hk⟩ := (memP_iff _ _).1 hys
    have hex : ∃ i, i < Bs.length ∧ ¬ le (Bs.getD i default) (xs.getD i default) (ys.getD i default) := by
      by_contra hne
      push Not at hne
      apply hz
      obtain ⟨hlx, -⟩ := (memP_iff _ _).1 hxs
      rw [le, leP_iff]
      refine ⟨hlx, hl, fun k hk' => ?_⟩
      have := hne k hk'
      rwa [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ (hlx ▸ hk'),
        List.getD_eq_getElem _ _ (hl ▸ hk')] at this
    rw [eProd, dite_eq_left hex]
    set i := Nat.find hex
    have hi : i < Bs.length := (Nat.find_spec hex).1
    rw [mem_sumL, memL_iff]
    refine ⟨by simpa using hi, ?_⟩
    simp only [List.getElem_ofFn]
    rw [mem]
    refine ⟨rfl, (memP_iff _ _).2 ⟨by simpa using hl, fun k hk' => ?_⟩⟩
    have hk'' : k < Bs.length := by simpa using hk'
    rcases eq_or_ne k i with rfl | hki
    · simp only [List.getElem_set_self]
      refine (hg _ hi).mem _ ?_ ?_
      · rw [List.getD_eq_getElem _ _ (hl ▸ hi)]; exact hk _ hi
      · have := (Nat.find_spec hex).2
        rwa [List.getD_eq_getElem _ _ hi] at this
    · simp only [List.getElem_set_ne (Ne.symm hki)]
      exact hk k hk''
  refl := by
    intro u u' hu hz hu' hz' hle
    obtain ⟨ys, rfl, hys⟩ := mem_prodL_inv hu
    obtain ⟨ys', rfl, hys'⟩ := mem_prodL_inv hu'
    obtain ⟨hl, hk⟩ := (memP_iff _ _).1 hys
    obtain ⟨hl', hk'⟩ := (memP_iff _ _).1 hys'
    obtain ⟨hlx, -⟩ := (memP_iff _ _).1 hxs
    have key : ∀ (zs : List U), zs.length = Bs.length → ¬ le (.prodL Bs) (T.node 0 xs) (T.node 0 zs) →
        ∃ i, i < Bs.length ∧ ¬ le (Bs.getD i default) (xs.getD i default) (zs.getD i default) := by
      intro zs hzs hz
      by_contra hne
      push Not at hne
      apply hz
      rw [le, leP_iff]
      refine ⟨hlx, hzs, fun k hk' => ?_⟩
      have := hne k hk'
      rwa [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ (hlx ▸ hk'),
        List.getD_eq_getElem _ _ (hzs ▸ hk')] at this
    have hex := key ys hl hz
    have hex' := key ys' hl' hz'
    rw [eProd, dite_eq_left hex, eProd, dite_eq_left hex', le_sumL, leL_iff] at hle
    have hs := Nat.find_spec hex
    have hs' := Nat.find_spec hex'
    obtain ⟨hii, _, hle⟩ := hle
    simp only [List.getElem_ofFn] at hle
    rw [← hii] at hle hs'
    generalize Nat.find hex = i at hle hs hs'
    rw [le, leP_iff] at hle
    obtain ⟨_, _, hc⟩ := hle
    rw [le, leP_iff]
    refine ⟨hl, hl', fun k hk2 => ?_⟩
    have hk3 : k < (Bs.set i (B' i)).length := by simpa using hk2
    have := hc k hk3
    by_cases hki : k = i
    · subst hki
      simp only [List.getElem_set_self] at this
      rw [List.getD_eq_getElem _ _ (hl ▸ hk2), List.getD_eq_getElem _ _ (hl' ▸ hk2)] at this
      refine (hg _ hk2).refl _ _ (hk _ hk2) ?_ (hk' _ hk2) ?_ this
      · have := hs.2
        rwa [List.getD_eq_getElem Bs _ hk2, List.getD_eq_getElem ys _ (hl ▸ hk2)] at this
      · have := hs'.2
        rwa [List.getD_eq_getElem Bs _ hk2, List.getD_eq_getElem ys' _ (hl' ▸ hk2)] at this
    · simp only [List.getElem_set_ne (Ne.symm hki)] at this
      exact this

end

end TreeLean.C
