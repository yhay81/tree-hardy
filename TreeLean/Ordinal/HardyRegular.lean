import TreeLean.Ordinal.HardyRun

/-! Hardy comparison below a cap. The hypotheses are the local increasing,
Bachmann, and regularity properties of the fundamental sequences (FDW §§5, 9).
The two conclusions are pointwise versions of Theorem 10.2. -/

namespace TreeLean.FDW
open Ordinal Order
noncomputable section

structure BachmannBelow (s : LimitSteps) (cap : Ordinal.{0}) : Prop where
  mono : ∀ a ≤ cap, IsSuccLimit a → Monotone (s.bracket a)
  between : ∀ b ≤ cap, ∀ n > 0, ∀ a, IsSuccLimit b → IsSuccLimit a →
    s.bracket b n < a → a < b → s.bracket b n ≤ s.bracket a 1

theorem hardy_succ_mono_of_bachmann (s : LimitSteps) {cap : Ordinal.{0}} (B : BachmannBelow s cap)
    (b : Ordinal.{0}) (hc : b ≤ cap) (n : ℕ) (hn : 0 < n) : hardy s b n ≤ hardy s b (n+1) := by
  induction b using WellFoundedLT.induction generalizing n with
  | ind b ih =>
    induction b using Ordinal.limitRecOn with
    | zero => simp
    | add_one a _ =>
      rw [hardy_succ,hardy_succ]
      exact ih a (lt_add_one a) ((lt_add_one a).le.trans hc) (n+1) (Nat.zero_lt_succ _)
    | limit b hb _ =>
      rw [hardy_limit s hb,hardy_limit s hb]
      let v := s.bracket b n
      have hv : v < b := s.lt _ hb _
      have bridge : ∀ a, a < b → v ≤ a → hardy s v (n+1) ≤ hardy s a (n+1) := by
        intro a
        induction a using Ordinal.limitRecOn with
        | zero => intro _ h; simpa using Eq.le (congrArg (fun z => hardy s z (n+1)) (le_zero_iff.1 h))
        | add_one a inner =>
          intro hab h
          rcases h.lt_or_eq with h | h
          · have ha := (lt_add_one a).trans hab
            exact (inner ha (lt_succ_iff.1 h)).trans (by
              rw [hardy_succ]
              exact ih _ ha (ha.le.trans hc) (n+1) (Nat.zero_lt_succ _))
          · rw [h]
        | limit a ha inner =>
          intro hab h
          rcases h.lt_or_eq with h | h
          · rw [hardy_limit s ha]
            exact inner _ (s.lt a ha _) ((s.lt a ha _).trans hab)
              ((B.between b hc n hn a hb ha h hab).trans
                (B.mono a (hab.le.trans hc) ha (Nat.succ_le_succ (Nat.zero_le n))))
          · rw [h]
      exact (ih _ hv (hv.le.trans hc) n hn).trans
        (bridge _ (s.lt b hb _) (B.mono b hc hb (Nat.le_succ n)))

theorem hardy_mono_positive (s : LimitSteps) {cap : Ordinal.{0}} (B : BachmannBelow s cap)
    {a : Ordinal.{0}} (ha : a ≤ cap) : MonotoneOn (hardy s a) (Set.Ici 1) := by
  intro x hx y _ hxy
  induction y, hxy using Nat.le_induction with
  | base => exact le_rfl
  | succ y hxy ih => exact (ih (hx.trans hxy)).trans (hardy_succ_mono_of_bachmann s B a ha y
      (show 1 ≤ y from hx.trans hxy))

/-- Regularity only needs to hold locally at limit states. The recursion propagates
it to arbitrary depths, visiting successor and limit states at their actual clocks. -/
theorem hardy_compare_of_regular (s : LimitSteps) (N : Ordinal.{0} → ℕ)
    {cap : Ordinal.{0}} (B : BachmannBelow s cap)
    (reg : ∀ b ≤ cap, IsSuccLimit b → ∀ a < b, ∀ n, N a ≤ n → a ≤ s.bracket b n)
    (a b : Ordinal.{0}) (n : ℕ) (hab : a < b) (hc : b ≤ cap) (hn : N a ≤ n) (hpos : 0 < n) :
    hardy s a n ≤ hardy s b n := by
  induction b using Ordinal.limitRecOn with
  | zero => exact (not_lt_of_ge zero_le hab).elim
  | add_one b ih =>
    have hb := (lt_add_one b).le.trans hc
    have h : hardy s a n ≤ hardy s b n := by
      rcases (lt_succ_iff.1 hab).lt_or_eq with h | rfl
      · exact ih h hb
      · exact le_rfl
    rw [hardy_succ]
    exact h.trans (hardy_succ_mono_of_bachmann s B b hb n hpos)
  | limit b hb ih =>
    rw [hardy_limit s hb]
    rcases (reg b hc hb a hab n hn).lt_or_eq with h | he
    · exact ih _ (s.lt _ hb _) h ((s.lt _ hb _).le.trans hc)
    · rw [he]

end
end TreeLean.FDW
