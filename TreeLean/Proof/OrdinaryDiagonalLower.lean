import TreeLean.C.OrdinaryLeaf
import TreeLean.Proof.HardyP
import TreeLean.Proof.PathOrder
import TreeLean.Proof.TREE3

/-!
# Ordinary TREE with a growing diagonal and only two reserved labels

After the first leaf, wrap a whole ordinary bad sequence in unary nodes with
one marker label. That label may already occur in the wrapped sequence. Its
leaf can follow all wrappers, and trees omitting the marker can follow that
leaf. Thus a prefix for `k+2` labels can fund a weak `k`-label descent with
initial budget `TREE(k+1)+2`.
-/

namespace TreeLean.OrdinaryDiagonal

theorem append_badWL {L : Type} {n : ℕ} {xs ys : List (T L)}
    (hx : BadWL n xs) (hy : BadWL (n + xs.length) ys)
    (hcross : ∀ s ∈ xs, ∀ t ∈ ys, ¬ T.Emb s t) : BadWL n (xs ++ ys) := by
  constructor
  · intro i hi
    by_cases hi' : i < xs.length
    · rw [List.getElem_append_left hi']; exact hx.size_le i hi'
    · simp only [List.length_append] at hi
      rw [List.getElem_append_right (by omega)]
      have := hy.size_le (i-xs.length) (by omega)
      omega
  · intro i j hj hij
    simp only [List.length_append] at hj
    by_cases hj' : j < xs.length
    · rw [List.getElem_append_left (hij.trans hj'), List.getElem_append_left hj']
      exact hx.no_emb i j hj' hij
    · rw [List.getElem_append_right (by omega : xs.length ≤ j)]
      by_cases hi' : i < xs.length
      · rw [List.getElem_append_left hi']
        exact hcross _ (List.getElem_mem _) _ (List.getElem_mem _)
      · rw [List.getElem_append_right (by omega : xs.length ≤ i)]
        exact hy.no_emb _ _ (by omega) (by omega)

/-- Each child of an embedded root embeds into the receiving tree. -/
theorem child_emb {L : Type} {s t : T L} (h : T.Emb s t) :
    ∀ a cs, s = .node a cs → ∀ c ∈ cs, T.Emb c t := by
  induction h with
  | sub hm _ ih => exact fun a cs he c hc => .sub hm (ih a cs he c hc)
  | root a ss ts f _ he _ =>
    rintro _ _ heq c hc
    cases heq
    obtain ⟨i, rfl⟩ := List.get_of_mem hc
    exact .sub (List.get_mem _ _) (he i)

def wrap {L : Type} (a : L) (s : T L) : T L := .node a [s]

theorem wrap_reflect {L : Type} (a : L) {s t : T L}
    (h : T.Emb (wrap a s) (wrap a t)) : T.Emb s t := by
  cases h with
  | sub hm he =>
    obtain rfl := List.mem_singleton.mp hm
    exact child_emb he _ _ rfl _ (by simp)
  | root _ _ _ f _ he =>
    have h := he 0
    rw [Fin.eq_zero (f 0)] at h
    exact h

/-- Transfer any attained ordinary prefix length. The weak tail can spend two
more vertices than this length, and the constructed ordinary sequence keeps
every position of both blocks. -/
theorem marker_prefix {k p n : ℕ} (hp : TREEge (k+1) p) {ys : List (T (Fin k))}
    (hy : BadWL n ys) (hbudget : n ≤ p+2) : TREEge (k+2) (p+2+ys.length) := by
  obtain ⟨xs, hx, rfl⟩ := hp
  let mark := Fin.last k
  let ws := xs.map (wrap mark)
  let tail := ys.map (T.map mark.succAbove)
  have hws : BadWL 1 ws := by
    constructor
    · intro i hi
      have := hx.size_le i (by simpa [ws] using hi)
      simp only [ws, List.getElem_map, wrap, T.size, T.sizeL, Nat.add_zero]
      omega
    · intro i j hj hij h
      simp only [ws, List.getElem_map] at h
      exact hx.no_emb i j (by simpa [ws] using hj) hij (wrap_reflect mark h)
  have htail : BadWL (1 + ws.length + 1) tail := by
    constructor
    · intro i hi
      have := hy.size_le i (by simpa [tail] using hi)
      simp only [tail, List.getElem_map, size_map, ws, List.length_map]
      omega
    · intro i j hj hij
      have hj' : j < ys.length := by simpa [tail] using hj
      have hn := hy.no_emb i j hj' hij
      simp only [tail, List.getElem_map]
      let a := match ys[i] with | .node label _ => label
      exact not_emb_map mark.succAbove (mark.insertNth a id) (by simp) hn
  have absent : ∀ t ∈ tail, cnt mark t = 0 := by
    intro t ht
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
    exact cnt_map_avoid _ _ (Fin.succAbove_ne mark) s
  have hsingle : BadWL (1 + ws.length) [T.leaf mark] := by
    constructor
    · rintro (_ | i) hi
      · simp [T.size, T.sizeL]
      · simp at hi
    · intro i j hj hij
      simp at hj
      omega
  have hrem : BadWL (1 + ws.length) (T.leaf mark :: tail) := by
    apply append_badWL (ys := tail) hsingle htail
    intro s hs t ht he
    obtain rfl := List.mem_singleton.mp hs
    have hm := cnt_mono mark he
    rw [absent t ht] at hm
    simp [cnt, cntL] at hm
  have hbody : BadWL 1 (ws ++ T.leaf mark :: tail) := by
    apply append_badWL hws hrem
    intro s hs t ht he
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hs
    rcases List.mem_cons.mp ht with rfl | ht
    · cases he with
      | sub hm _ => simp at hm
      | root _ _ _ f _ _ => exact Fin.elim0 (f 0)
    · have hm := cnt_mono mark he
      rw [absent t ht] at hm
      simp [wrap, cnt, cntL] at hm
  have h := (C.treege_succ_iff (k+1) _).2 ⟨_, hbody, rfl⟩
  simp only [List.length_append, List.length_cons, ws, tail, List.length_map] at h
  convert h using 1
  omega

/-- The decreasing monochromatic paths attain a weak tail of length `n+1`
with initial size bound `n+1`. -/
private theorem paths (k n : ℕ) :
    ∃ xs : List (T (Fin (k+1))), BadWL n xs ∧ xs.length = n+1 := by
  let word := fun i : Fin (n+1) => List.replicate (n-i.val) (0 : Fin (k+1))
  let xs := List.ofFn fun i : Fin (n+1) => PathOrder.path 0 (word i)
  refine ⟨xs, ⟨?_, ?_⟩, by simp [xs]⟩
  · intro i hi
    simp only [xs, List.getElem_ofFn, word, PathOrder.size_path, List.length_replicate]
    omega
  · intro i j hj hij he
    have hj' : j < n+1 := by simpa [xs] using hj
    simp only [xs, List.getElem_ofFn] at he
    have hh := (PathOrder.emb_path_iff_sublist 0 _ _).mp he
    have hlen := hh.length_le
    simp [word] at hlen
    omega

/-- Exponential bootstrap for the next input, using just a monochromatic tail. -/
theorem double_length {k p : ℕ} (hp : TREEge (k+2) p) : TREEge (k+3) (2*p+5) := by
  obtain ⟨xs, hx, hlen⟩ := paths k (p+2)
  have h := marker_prefix hp hx (by omega)
  rwa [hlen, show p+2+(p+2+1) = 2*p+5 by omega] at h

/-- Every positive input admits at least `2^k-1` positions. -/
theorem power_lower (k : ℕ) : ∃ p, TREEge (k+1) p ∧ 2^(k+1) ≤ p+1 := by
  cases k with
  | zero => exact ⟨1, TREE_one.1, by decide⟩
  | succ k =>
    induction k with
    | zero => exact ⟨3, TREE_two.1, by decide⟩
    | succ k ih =>
      obtain ⟨p, hp, hpow⟩ := ih
      refine ⟨_, double_length hp, ?_⟩
      calc 2^((k+1+1)+1) = 2^(k+1+1)*2 := pow_succ ..
           _ ≤ (p+1)*2 := Nat.mul_le_mul_right _ hpow
           _ ≤ _ := by omega

/-- A fixed overhead of two labels retains level `k+1`. Its Hardy argument
may use the entire previous ordinary TREE length as its vertex budget. -/
theorem hardy_of_prefix (k p x : ℕ) (hp : TREEge (k+2) p) (hx : x ≤ p+2) :
    TREEge (k+3) (p+2+HPc 7 x 0 (levelBase (k+1) 0)) := by
  obtain ⟨ys, hy, hlen⟩ := TREEk_ge_HPc k x (β := levelBase (k+1) 0) le_rfl
  simpa only [← hlen] using marker_prefix hp hy hx

private theorem linear_budget : ∀ j : ℕ, ∃ p, TREEge (j+3) p ∧ 14*(j+2) ≤ p+2
  | 0 => by
    obtain ⟨xs, hx, hlen⟩ := TREE3_gt_graham
    have hg : 27 ≤ graham := by
      change 27 ≤ a (grahamSeq 63) 3
      calc 27 = a 1 3 := by rw [a_one]; decide
           _ ≤ _ := a_level_mono (by have := four_le_grahamSeq 63; omega) (by decide)
    exact ⟨xs.length, ⟨xs, hx, rfl⟩, by omega⟩
  | j+1 => by
    obtain ⟨p, hp, h⟩ := linear_budget j
    exact ⟨2*p+5, double_length hp, by omega⟩

/-- At every `k ≥ 2`, the prefix funds a level-`k` Hardy descent evaluated
at `2k` and contributes additional positions of its own. -/
theorem hardy_diagonal_lt (k m : ℕ) (hk : 2 ≤ k) (hm : IsTREE (k+2) m) :
    HPc 7 (2*k) 0 (levelBase k 0) < m := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨p, hp, h⟩ := linear_budget j
  obtain ⟨xs, hx, hlen⟩ := hardy_of_prefix (j+1) p (2*(j+2)) hp (by omega)
  have hu := hm.2 xs hx
  rw [hlen] at hu
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (by omega : 0 < p+2)) hu

theorem hardy_diagonal (k m : ℕ) (hk : 6 ≤ k) (hm : IsTREE (k+2) m) :
    HPc 7 (2*k) 0 (levelBase k 0) ≤ m := (hardy_diagonal_lt k m (by omega) hm).le

end TreeLean.OrdinaryDiagonal
