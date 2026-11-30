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

private def unpack : C.U → List C.U
  | .node 2 [x,t] => x :: unpack t
  | _ => []

private theorem unpack_chain (w : List C.U) : unpack (chain w) = w := by
  induction w <;> simp_all [chain,unpack]

private theorem singleton_avoid {A : Nm} {x : C.U} {w : List C.U}
    (ha : ¬ le (wordN A) (chain [x]) (chain w)) : ∀ y ∈ w, ¬ le A x y := by
  intro y hy h
  apply ha
  apply word_le
  induction w with
  | nil => simp at hy
  | cons z w ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact .keep h (.nil _)
    · exact .skip (by
        apply ih _ hy
        exact fun he => ha (.sub (by simp) he))

private noncomputable def wordMap (e : C.U → C.U) (u : C.U) : C.U :=
  open Classical in if u = chain (unpack u) then chain ((unpack u).map e) else u

private theorem wordMap_chain (e : C.U → C.U) (w : List C.U) :
    wordMap e (chain w) = chain (w.map e) := by simp [wordMap,unpack_chain]

private theorem small_wordMap {e : C.U → C.U} (he : SmallImage e) : SmallImage (wordMap e) := by
  intro u
  unfold wordMap
  split
  · rename_i hu
    conv_rhs => rw [hu]
    rw [NatRes.size_chain,NatRes.size_chain]
    have bound (w : List C.U) :
        ((w.map e).map fun x => x.size+1).sum ≤ 8*(w.map fun x => x.size+1).sum := by
      induction w with
      | nil => simp
      | cons x xs ih =>
        have := he x
        simp only [List.map_cons,List.sum_cons]; omega
    have := bound (unpack u); omega
  · exact small_id u

theorem word_singleton_good {A F : Nm} {x : C.U} {e : C.U → C.U} (h : C.Good A x F e)
    (hs : SmallImage e) (hlt : o (wordN F) < o (wordN A)) :
    ∃ f, C.Good (wordN A) (chain [x]) (wordN F) f ∧ SmallImage f := by
  refine ⟨wordMap e,⟨hlt,?_,?_⟩,small_wordMap hs⟩
  · intro u hm ha
    obtain ⟨w,rfl,hw⟩ := word_cases A hm
    rw [wordMap_chain]
    apply mem_chain
    rintro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.1 hy
    exact h.mem _ (hw z hz) (singleton_avoid ha z hz)
  · intro u v hu ha hv hb hle
    obtain ⟨w,rfl,hw⟩ := word_cases A hu
    obtain ⟨v,rfl,hvLetters⟩ := word_cases A hv
    rw [wordMap_chain,wordMap_chain] at hle
    apply word_le
    exact HigI.of_map (higI_of_le_chain F _ _ hle _ _ rfl rfl) fun p hp q hq hh =>
      h.refl _ _ (hw _ hp) (singleton_avoid ha _ hp) (hvLetters _ hq) (singleton_avoid hb _ hq) hh

theorem word_empty_good (A : Nm) (hlt : 0 < o (wordN A)) :
    C.Good (wordN A) (chain []) (.sumL []) id := by
  refine ⟨hlt,?_,?_⟩ <;> intro u
  · intro hm ha
    obtain ⟨w,rfl,_⟩ := word_cases A hm
    exact (ha (word_le A (.nil w))).elim
  · intro v hm ha
    obtain ⟨w,rfl,_⟩ := word_cases A hm
    exact (ha (word_le A (.nil w))).elim

end TreeLean.GapOne.Layers
