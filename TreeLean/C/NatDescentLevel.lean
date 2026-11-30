import TreeLean.C.NatCodeSevenNinths

/-!
# B2: the lower bound at slope `2`, from the levels of the descent

The code `NatCodeQ.EQ` of `C/NatCodeSevenNinths.lean` spends `7/9` of a weight unit per norm
unit in the worst case, and the worst case is a term without high levels. A term at level `m`
or above pays for it: `9 · weight + #summands + 5(m-1) ≤ 7 · norm` (`inv_gain`, where the gain
`5m` is collected when some level exceeds `m`).

The greedy descent below `Λ` from input `x` keeps high levels for a long time. Its `j`-th term
is at least `levelBase (x/2 - 1 - j) 0` (`greedy_levels`): the level term one level down has
norm `2(m+1) ≤ x` and lies below the current bound, so the greedy choice is at least as large.
So the `j`-th term pays a gain `5(x/2 - 2 - j)`. With `x = 2N - 4` the weights fit the budget
`j + 1 + N` at every position, and `D(2N - 4) ≤ W_ω(N)` (`nat_lower_two`).
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

namespace C.NatRes

/-- The level ordinal `levelBase k 0` as a term: no arguments, norm `2(k+1)`. -/
def levelTerm (k : ℕ) : VT := VT.phi k [] VT.zero

theorem levelTerm_repr (k : ℕ) : (levelTerm k).repr = levelBase k 0 := by
  simp [levelTerm, repr_phi, repr_zero, Phi]

theorem levelTerm_nf (k : ℕ) : NF (levelTerm k) :=
  (NF_phi_iff ..).2 ⟨by simp, NF_zero, by rw [repr_zero]; exact repr_phi_pos .., by simp⟩

theorem levelTerm_norm (k : ℕ) : ts (levelTerm k) = 2 * (k + 1) := by
  simp [levelTerm, ts_phi, show ts VT.zero = 0 by rw [ts]]
  ring

theorem levelBase_lt_succ (m : ℕ) : levelBase m 0 < levelBase (m + 1) 0 := by
  have := OrdinaryDiagonal.repr_lt_level_of_small (m + 1) (levelTerm_nf m)
    (by rw [levelTerm_norm]; omega)
  rwa [levelTerm_repr] at this

/-- **The levels of the greedy descent.** Below a bound at least `levelBase (m+1) 0`, with
`2(m+1) ≤ x`, the `j`-th greedy term is at least `levelBase (m - j) 0` for `j ≤ m`. -/
theorem greedy_levels (c x : ℕ) : ∀ (β : Ordinal.{0}) (i m : ℕ), levelBase (m + 1) 0 ≤ β →
    2 * (m + 1) ≤ x → ∀ j u, (greedyC c x i β)[j]? = some u → j ≤ m →
      levelBase (m - j) 0 ≤ u.repr := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β IH =>
    intro i m hβ hx j u hu hjm
    have hβ0 : β ≠ 0 := ((nf_levelBase (m + 1)).2.trans_le hβ).ne'
    have hs := predTm_spec (pos_iff_ne_zero.2 hβ0) (x + i / c)
    have hhead : levelBase m 0 ≤ (predTm (x + i / c) β).repr := by
      have := hs.2.2.2 (levelTerm m) (levelTerm_nf m)
        (by rw [levelTerm_norm]; exact hx.trans (Nat.le_add_right _ _))
        (by rw [levelTerm_repr]; exact (levelBase_lt_succ m).trans_le hβ)
      rwa [levelTerm_repr] at this
    rw [greedyC_pos hβ0] at hu
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
      subst hu; simpa using hhead
    | succ j =>
      simp only [List.getElem?_cons_succ] at hu
      have := IH _ hs.2.2.1 (i + 1) (m - 1) (by rw [show m - 1 + 1 = m by omega]; exact hhead)
        (by omega) j u hu (by omega)
      rwa [show m - 1 - j = m - (j + 1) by omega] at this

end C.NatRes

namespace NatCodeQ

open NatCode (wrap wL wL_append wL_flatten weight_node wL_single)

/-! ## The level gain -/

/-- The gain: `5m` once some level of `t` exceeds `m`. -/
def gain (m : ℕ) (t : VT) : ℕ := if levOK m t = true then 0 else 5 * m

theorem gain_add (m : ℕ) (p r : VT) : gain m (VT.add p r) ≤ gain m p + gain m r := by
  by_cases hp : levOK m p = true <;> by_cases hr : levOK m r = true <;>
    simp [gain, levOK, hp, hr]

theorem gain_phi (m ℓ : ℕ) (args : List VT) (γ : VT) :
    gain m (VT.phi ℓ args γ) ≤ 5 * (ℓ - 1) + (args.map (gain m)).sum + gain m γ := by
  by_cases h : levOK m (VT.phi ℓ args γ) = true
  · have : gain m (VT.phi ℓ args γ) = 0 := by simp [gain, h]
    omega
  have hg : gain m (VT.phi ℓ args γ) = 5 * m := by simp only [gain, h]; rfl
  rw [hg]
  simp only [levOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map,
    id_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
  by_cases hℓ : ℓ ≤ m
  · by_cases hA : ∀ a ∈ args, levOK m a = true
    · have hγ : ¬ levOK m γ = true := fun hγ => h ⟨⟨hℓ, hA⟩, hγ⟩
      have : gain m γ = 5 * m := by simp [gain, hγ]
      omega
    · push Not at hA
      obtain ⟨a, ha, hna⟩ := hA
      have h1 : gain m a ≤ (args.map (gain m)).sum := List.le_sum_of_mem (List.mem_map_of_mem ha)
      have h2 : gain m a = 5 * m := by simp [gain, hna]
      omega
  · omega

/-- A wrapped list under the invariant with a gain. -/
theorem wrap_bound_gain {L : List (T ℕ)} {s g : ℕ} (h : 9 * wL L + L.length + g ≤ 7 * s) :
    9 * wL (wrap L) + g ≤ 7 * s + 7 := by
  rw [wL_wrap]
  split_ifs with h1 <;> omega

theorem args_bound (m : ℕ) : ∀ args : List VT,
    (∀ a ∈ args, 9 * wL (smQ a) + (smQ a).length + gain m a ≤ 7 * ts a) →
    9 * wL (args.map smQ).flatten + (args.map smQ).flatten.length + (args.map (gain m)).sum ≤
      7 * (args.map ts).sum
  | [], _ => by simp [wL]
  | a :: rest, h => by
    have h1 := h a (by simp)
    have h2 := args_bound m rest (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.flatten_cons, List.sum_cons, List.length_append, wL_append]
    omega

/-- **The invariant with the level gain**: `9 · weight + #summands + gain ≤ 7 · norm`. -/
theorem inv_gain (m : ℕ) : ∀ t : VT, NF t →
    9 * wL (smQ t) + (smQ t).length + gain m t ≤ 7 * ts t := by
  intro t
  induction t using VT.ind with
  | hz => intro _; simp [smQ_zero, wL, ts, gain, levOK]
  | ha p r ihp ihr =>
    intro hnf
    obtain ⟨-, hp, hr, -⟩ := (NF_add_iff p r).1 hnf
    have := ihp hp; have := ihr hr; have := gain_add m p r
    rw [smQ_add, wL_append, List.length_append, ts_add]; omega
  | hp ℓ args γ iha ihγ =>
    intro hnf
    have hnf' := (NF_phi_iff ℓ args γ).1 hnf
    have ihγ' := ihγ hnf'.2.1
    have hG := gain_phi m ℓ args γ
    have hA := args_bound m args (fun a ha => iha a ha (hnf'.1 a ha).1)
    set k := args.length with hk
    set S0 := (args.map ts).sum with hS0
    set GA := (args.map (gain m)).sum with hGA
    have hts : ts (VT.phi ℓ args γ) = (k + 2) * (1 + ℓ + S0 + ts γ) := ts_phi ℓ args γ
    have hγlen := length_le_wL (smQ γ)
    have hfl := length_le_wL (args.map smQ).flatten
    have e : (k + 2) * (1 + ℓ + S0 + ts γ) =
        k + k * ℓ + k * S0 + k * ts γ + 2 + 2 * ℓ + 2 * S0 + 2 * ts γ := by ring
    rw [smQ_phi, hts, e]
    split_ifs with hc hγ
    · -- the leaf `1`
      simp only [List.length_singleton, wL_single, weight_node, show wL [] = 0 from rfl]
      omega
    · -- `ω^γ`
      have hne : smQ γ ≠ [] := by simpa [List.isEmpty_iff] using hγ
      have hl1 : 1 ≤ (smQ γ).length := List.length_pos_of_ne_nil hne
      have hw := wrap_bound_gain ihγ'
      simp only [List.length_singleton, wL_single, weight_node]
      omega
    · -- a Veblen vertex
      simp only [List.length_singleton, wL_single, weight_node, wL_append]
      have hpn := wL_pnQ [] (args.map smQ) S0 (by simp only [List.nil_append]; omega)
      rw [List.length_map, ← hk] at hpn
      have e2 : k * (7 * S0 + 7) = 7 * (k * S0) + 7 * k := by ring
      rw [e2] at hpn
      set F := (args.map smQ).flatten ++ smQ γ with hF
      have hFinv : 9 * wL F + F.length + (GA + gain m γ) ≤ 7 * (S0 + ts γ) := by
        rw [hF, wL_append, List.length_append]; omega
      by_cases hFe : F = []
      · have hargs : args = [] := by
          rcases args with _ | ⟨a, args⟩
          · rfl
          · have ha0 : a ≠ VT.zero := fun h => hnf'.2.2.2 (by simp [h])
            have := smQ_ne_nil a (hnf'.1 a (by simp)).1 ha0
            have h1 := (List.append_eq_nil_iff.1 hFe).1
            exact absurd (List.flatten_eq_nil_iff.1 h1 (smQ a) (by simp)) this
        have hℓ : 1 ≤ ℓ := by
          by_contra h0
          exact hc ⟨by omega, by simp [hargs]⟩
        have hk0 : k = 0 := by simp [hk, hargs]
        rw [hFe, show wrap ([] : List (T ℕ)) = [] from rfl,
          show wL ([] : List (T ℕ)) = 0 from rfl]
        rw [hFe] at hFinv
        simp only [hk0, zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hpn ⊢
        simp only [show wL ([] : List (T ℕ)) = 0 from rfl, List.length_nil] at hFinv
        omega
      · have hwF := wrap_bound_gain hFinv
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · -- no arguments: the level is positive and `γ` is not zero
          have hargs : args = [] := List.length_eq_zero_iff.1 hk0
          have hℓ : 1 ≤ ℓ := by
            by_contra h0
            exact hc ⟨by omega, by simp [hargs]⟩
          have hγne : smQ γ ≠ [] := by simpa [hF, hargs] using hFe
          have : 1 ≤ (smQ γ).length := List.length_pos_of_ne_nil hγne
          simp only [hk0, zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hpn ⊢
          omega
        · -- the head argument is not zero, so `S0 ≥ 2`
          obtain ⟨a, rest, hargs⟩ : ∃ a rest, args = a :: rest := by
            rcases args with _ | ⟨a, rest⟩
            · simp [hk] at hkpos
            · exact ⟨a, rest, rfl⟩
          have ha0 : a ≠ VT.zero := fun h => hnf'.2.2.2 (by simp [hargs, h])
          have hanf : NF a := (hnf'.1 a (by simp [hargs])).1
          have hane := smQ_ne_nil a hanf ha0
          have hinva := inv_smQ a hanf
          have hla := length_le_wL (smQ a)
          have hla1 : 1 ≤ (smQ a).length := List.length_pos_of_ne_nil hane
          have hS0a : ts a ≤ S0 := by rw [hS0, hargs]; simp
          have hS02 : 2 ≤ S0 := by omega
          have e3 : k * S0 ≥ S0 := Nat.le_mul_of_pos_left S0 hkpos
          omega

/-- A term at least `levelBase (m+1) 0` is coded with weight saving `5m / 9`. -/
theorem wL_smQ_level {t : VT} (hnf : NF t) {m : ℕ} (h : levelBase (m + 1) 0 ≤ t.repr) :
    9 * wL (smQ t) + 5 * m ≤ 7 * ts t := by
  have hlev : levOK m t = false := by
    by_contra hc
    exact absurd h (not_le.2 (repr_lt_of_levOK m t hnf (Bool.not_eq_false _ ▸ hc)))
  have := inv_gain m t hnf
  simp only [gain, hlev, Bool.false_eq_true, ↓reduceIte] at this
  omega

end NatCodeQ

/-! ## The lower bound -/

namespace C

open NatRes

/-- **Lower bound at slope `2`.** There is a bad sequence of trees with natural-number labels,
the `i`-th of weight at most `i + 1 + N`, as long as the controlled descent below `Λ` from
input `2N - 4`. -/
theorem nat_lower_two (N : ℕ) :
    ∃ xs : List (T ℕ), BadNat N xs ∧
      xs.length = OrdinaryDiagonal.limitLength (2 * N - 4) := by
  set x := 2 * N - 4 with hx
  set K := x / 2 with hK
  set l := greedyC 7 x 0 (levelBase K 0) with hl
  obtain ⟨hlen, -, hctrl⟩ := greedyC_props 7 x (levelBase K 0) 0
  rw [← hl] at hlen hctrl
  -- each term is coded within the budget
  have hterm : ∀ j (hj : j < l.length), 9 * NatCode.wL (NatCodeQ.smQ l[j]) + 5 * (K - 2 - j) ≤
      7 * (x + j / 7) := by
    intro j hj
    obtain ⟨hnf, hts⟩ := hctrl.1 j hj
    rw [Nat.zero_add] at hts
    by_cases hjK : j + 2 ≤ K
    · have hlev := greedy_levels 7 x (levelBase K 0) 0 (K - 1)
        (by rw [show K - 1 + 1 = K by omega]) (by omega) j l[j]
        (List.getElem?_eq_getElem hj) (by omega)
      have := NatCodeQ.wL_smQ_level hnf (m := K - 2 - j)
        (by rw [show K - 2 - j + 1 = K - 1 - j by omega]; exact hlev)
      omega
    · have := NatCodeQ.wL_smQ_le hnf
      omega
  refine ⟨l.map NatCodeQ.EQ, ⟨fun i hi => ?_, fun i j hj hij => ?_⟩, ?_⟩
  · have hi' : i < l.length := by simpa using hi
    rw [List.getElem_map, NatCodeQ.EQ, NatCode.weight_node]
    have := hterm i hi'
    omega
  · have hj' : j < l.length := by simpa using hj
    simp only [List.getElem_map]
    intro he
    have hle := NatCodeQ.EQ_reflect (hctrl.1 i (hij.trans hj')).1 (hctrl.1 j hj').1 he
    exact absurd hle (not_le.2 (hctrl.2 i j hij hj'))
  · rw [List.length_map, hlen, OrdinaryDiagonal.limitLength_eq_level]

end C

end

end TreeLean
