import TreeLean.C.FiniteLabelTwoFifths
import TreeLean.Proof.Code2

/-!
# Lower slope one for `k` labels

The code `E2` of `Proof/Code2.lean` has at most `ts t + 1` vertices (`size_E2_le`) and
reflects the order. A descent of norm at most `N + ⌊i/7⌋` at step `i` therefore gives trees
within the allowance `N + i + 1`. So the maximum for `k + 1` labels and offset `N` is at least
`H(N)` (`hardy_le_maximum`), and every sufficient Hardy input is at least `N − 1`
(`maximum_input_lower_one`).
-/

namespace TreeLean.C.FiniteLabel

open TreeLean VT

/-- The order-reflecting code at one vertex per norm unit. -/
def ordinalCodingOne (r : ℕ) :
    OrdinalCoding (X := T (Fin (r+1))) T.Emb T.size (levelBase (r+1) 0) (fun n => n+1) where
  encode := E2 r
  size_le t _ _ := size_E2_le r t
  reflect ha hb hα hβ he := E2_reflect r ha hb hα hβ he

/-- **Lower bound at slope one.** The maximum length for `k+1` labels and offset `N` is at least
`H(N)`. -/
theorem hardy_le_maximum {k N m : ℕ} (hm : IsMaximum k N m) : hardy k N ≤ m := by
  obtain ⟨xs, hxs, hlen⟩ := (ordinalCodingOne k).realize
    (limit := OneLabel.vertexLimit N) (fun j => N + j/7) (by
      intro i n hn
      unfold OneLabel.vertexLimit
      have := Nat.div_le_self i 7
      omega)
  rw [Gf_slope_eq_Gc] at hlen
  rw [hardy, ← hlen]
  exact hm.2 ⟨xs, ⟨hxs.bounded, fun i j hj hij => hxs.bad i j hij hj⟩, rfl⟩

/-- **Every sufficient Hardy input is at least `N − 1`**, pointwise in `N`. -/
theorem maximum_input_lower_one {k N m y : ℕ} (hm : IsMaximum k N m)
    (h : m ≤ hardy k y) : N ≤ y+1 := by
  have hlo := hardy_le_maximum hm
  by_contra! hy
  have h1 := hardy_add_two k y
  have h2 := hardy_mono (k := k) (show y+2 ≤ N by omega)
  omega

end TreeLean.C.FiniteLabel
