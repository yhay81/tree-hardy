import TreeLean.C.ChainLayers

namespace TreeLean.GapOne.Layers
open C OrdinaryDiagonal

theorem word_cases (A : Nm) {u : C.U} (hm : mem (wordN A) u) :
    ∃ w, u = chain w ∧ ∀ x ∈ w, mem A x := by
  change MemT _ _ _ at hm
  induction hm with
  | var ha _ _ => simp at ha
  | @fix k g cs hp hl _ ih =>
    cases k with
    | zero =>
      cases cs with
      | nil =>
        obtain ⟨a,ds⟩ := g
        change a = 0 ∧ memP [] ds at hp
        obtain ⟨rfl,h⟩ := hp
        cases ds with
        | nil => exact ⟨[],rfl,by simp⟩
        | cons => exact False.elim h
      | cons => simp at hl
    | succ k =>
      cases k with
      | succ => exact False.elim hp
      | zero =>
        rcases cs with _ | ⟨c,cs⟩
        · simp at hl
        obtain rfl : cs = [] := by simpa using hl
        obtain ⟨w,rfl,h⟩ := ih c (by simp)
        change mem A g at hp
        exact ⟨g::w,rfl,by simpa using And.intro hp h⟩

theorem word_le (A : Nm) {w v : List C.U} (h : HigI (le A) w v) :
    le (wordN A) (chain w) (chain v) := by
  induction h with
  | nil l =>
    induction l with
    | nil => exact .fix rfl (by trivial) fun i => i.elim0
    | cons _ _ ih => exact .sub (by simp) ih
  | keep hr _ ih =>
    exact .fix rfl hr fun i => by obtain rfl : i = 0 := Fin.eq_zero i; exact ih
  | skip _ ih => exact .sub (by simp) ih

end TreeLean.GapOne.Layers
