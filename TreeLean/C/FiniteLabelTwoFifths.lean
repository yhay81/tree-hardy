import TreeLean.C.FiniteLabelSharpness

/-!
# The ordinal code costs five vertices per two norm units

The code `E1` of `Proof/Code1.lean` was bounded by `7·ts + 1` vertices. The exact worst case is
smaller. The term `1 = ω^0` has norm `2`, and its code in a sum costs one comb vertex plus the
four-vertex gadget `W1 leaf`. A natural number `n` therefore needs `5n + 1` vertices for norm
`2n`. Every other constructor is cheaper per norm unit. A level-`ℓ` Veblen vertex with `k`
arguments has norm factor `k + 2`, which pays for the `k` partial-sum vertices and the padding.

So `2·|E1 t| ≤ 5·ts t + 2` (`size_E1_le_five_halves`). With the same yardstick `Gc 7`, the lower
bound for `k + 1` labels improves from `H(⌊N/7⌋)` to `H(⌊2N/5⌋)`
(`hardy_two_fifths_le_maximum`), and every sufficient Hardy input is at least `⌊2N/5⌋ − 1`
(`maximum_input_lower_two_fifths`).
-/

namespace TreeLean.C.FiniteLabel

open TreeLean VT

theorem sum_map_cmul {α : Type} (c : ℕ) (f : α → ℕ) (l : List α) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem one_le_sum_of_not_all {args : List VT} (h : args.all VT.isZ = false) :
    1 ≤ (args.map ts).sum := by
  obtain ⟨a, ha, hz⟩ : ∃ a ∈ args, a.isZ = false := by
    simpa using h
  have h2 := two_le_ts a hz
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := ts) ha)
  omega

/-- **Five vertices per two norm units.** -/
theorem wsz_cl1_le_five_halves (K : ℕ) : ∀ t : VT, 2 * wsz K (cl1 K t) ≤ 5 * ts t := by
  intro t
  induction t using VT.ind with
  | hz => rw [cl1_zero]; simp [wsz, T.sizeL]
  | ha p r ihp ihr => rw [cl1_add, wsz_append, ts_add]; omega
  | hp ℓ args γ iha ihγ =>
    have hsum : 2 * wsz K (args.map (cl1 K)).flatten ≤ 5 * (args.map ts).sum := by
      rw [wsz_flatten, List.map_map, ← sum_map_cmul, ← sum_map_cmul]
      exact sum_map_le (fun a ha => by simpa using iha a ha)
    rw [cl1_phi, ts_phi]
    split_ifs with hcase
    · simp only [wsz, T.sizeL, List.length_singleton] at ihγ ⊢
      rw [size_SW]
      simp only [wsz] at ihγ ⊢
      nlinarith
    · have hp := sizeL_pn1 K [] (args.map (cl1 K))
      have hfull := size_SW K ((args.map (cl1 K)).flatten ++ cl1 K γ)
      rw [wsz_append] at hfull
      have hw0 : wsz K ([] : List (T (Fin (K + 1)))) = 0 := by simp [wsz, T.sizeL]
      rw [hw0] at hp
      simp only [List.length_map] at hp
      have hroot : wsz K [T.node (lab1 K ℓ) (pad1 K ℓ ++ pn1 K [] (args.map (cl1 K)) ++
          [SW K ((args.map (cl1 K)).flatten ++ cl1 K γ)])] =
          1 + T.sizeL (pad1 K ℓ) + T.sizeL (pn1 K [] (args.map (cl1 K))) +
            (1 + wsz K (args.map (cl1 K)).flatten + wsz K (cl1 K γ)) + 4 := by
        have e : ∀ x : T (Fin (K + 1)), wsz K [x] = x.size + 4 := fun x => by
          simp [wsz, T.sizeL]
        rw [e, T.size, sizeL_append, sizeL_append, T.sizeL, T.sizeL, hfull]
        ring
      rw [hroot]
      set k := args.length
      set A := wsz K (args.map (cl1 K)).flatten
      set G := wsz K (cl1 K γ)
      set S0 := (args.map ts).sum
      set P := T.sizeL (pn1 K [] (args.map (cl1 K)))
      by_cases hℓ : ℓ = 0
      · subst hℓ
        have hpad : T.sizeL (pad1 K 0) = 2 := by simp [pad1, T.sizeL, leaf1, T.size]
        have hnz : args.all VT.isZ = false := by simpa using hcase
        have h1 := one_le_sum_of_not_all hnz
        have hk : 1 ≤ k := by
          rcases args with _ | ⟨a, args⟩
          · simp at hnz
          · simp [k]
        rw [hpad]
        nlinarith
      · have hpad : T.sizeL (pad1 K ℓ) = 0 := by simp [pad1, hℓ, T.sizeL]
        rw [hpad]
        have : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.2 hℓ
        nlinarith

/-- **Size of the code** at five vertices per two norm units. -/
theorem size_E1_le_five_halves (K : ℕ) (t : VT) : 2 * (E1 K t).size ≤ 5 * ts t + 2 := by
  rw [E1, size_SW]; have := wsz_cl1_le_five_halves K t; omega

/-- The constant `5/2` is attained by the code of `1 = ω^0`: six vertices for norm two. -/
theorem size_E1_one (K : ℕ) : (E1 K (VT.phi 0 [] VT.zero)).size = 6 ∧
    ts (VT.phi 0 [] VT.zero) = 2 := by
  refine ⟨?_, by simp [ts]⟩
  rw [E1, cl1_phi, cl1_zero]
  simp [SW, sumC, W1, leaf1, T.size, T.sizeL]

/-- The same order-reflecting code with the sharper cost `⌊5n/2⌋ + 1`. -/
def ordinalCodingFiveHalves (r : ℕ) :
    OrdinalCoding (X := T (Fin (r+1))) T.Emb T.size (levelBase (r+1) 0)
      (fun n => 5*n/2+1) where
  encode := E1 r
  size_le t _ _ := by have := size_E1_le_five_halves r t; omega
  reflect := (ordinalCoding r).reflect

/-- **Lower bound at slope two-fifths.** The maximum length for `k+1` labels and offset `N` is
at least `H(⌊2N/5⌋)`, with the same slope-one-seventh yardstick as before. -/
theorem hardy_two_fifths_le_maximum {k N m : ℕ} (hm : IsMaximum k N m) :
    hardy k (2*N/5) ≤ m := by
  obtain ⟨xs, hxs, hlen⟩ := (ordinalCodingFiveHalves k).realize
    (limit := OneLabel.vertexLimit N) (fun j => 2*N/5 + j/7) (by
      intro i n hn
      unfold OneLabel.vertexLimit
      omega)
  rw [Gf_slope_eq_Gc] at hlen
  rw [hardy, ← hlen]
  exact hm.2 ⟨xs, ⟨hxs.bounded, fun i j hj hij => hxs.bad i j hij hj⟩, rfl⟩

/-- **Every sufficient Hardy input is at least `⌊2N/5⌋ − 1`**, pointwise in `N`. -/
theorem maximum_input_lower_two_fifths {k N m y : ℕ} (hm : IsMaximum k N m)
    (h : m ≤ hardy k y) : 2*N/5 ≤ y+1 := by
  have hlo := hardy_two_fifths_le_maximum hm
  by_contra! hy
  have h1 := hardy_add_two k y
  have h2 := hardy_mono (k := k) (show y+2 ≤ 2*N/5 by omega)
  omega

end TreeLean.C.FiniteLabel
