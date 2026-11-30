import TreeLean.C.CapWindow
import TreeLean.C.NatWindow

/-! # The stable length above a one-label cap

At initial norm `3*d+9`, the layer with principal term `cap (d-j)`
leaves exactly `3*j` units of initial norm for its remainder. Its clock
continues from the end of the preceding layer. -/

namespace TreeLean.C.OneLabel
open Ordinal VT
noncomputable section

/-- End position after the first `j` layers, counting from the largest cap. -/
def capEnd : ℕ → ℕ
  | 0 => 0
  | j+1 => capEnd j + Gc 7 (3*j) (capEnd j) (levelBase 1 0)

theorem capEnd_mono : Monotone capEnd := monotone_nat_of_le_succ (fun j => by rw [capEnd]; omega)

private theorem cap_mono : StrictMono (fun k => (cap k).repr) :=
  strictMono_nat_of_lt_succ cap_lt_next

/-- In a single layer only the remainder descends. -/
private theorem layer_remainder {v : VT} {k : ℕ} (hn : NF v) (hs : v.repr < levelBase 1 0)
    (hlo : (cap k).repr ≤ v.repr) (hhi : v.repr < (cap (k+1)).repr)
    (hw : ts v < 4*(k+2)) :
    ∃ r, NF r ∧ r.repr < levelBase 1 0 ∧ v.repr = (cap k).repr+r.repr ∧
      ts v = 3*k+9+ts r := by
  obtain ⟨e,r,hr,hlt,hv,ht⟩ := cap_window k v hn hs hlo hw
  have he : e = 0 := by
    by_contra! h
    have hle := cap_mono.monotone (show k+1 ≤ k+e by omega)
    rw [hv] at hhi
    exact hhi.not_ge (hle.trans (le_add_right le_rfl))
  simpa only [he,Nat.add_zero] using
    (show ∃ r, NF r ∧ r.repr < levelBase 1 0 ∧ v.repr = (cap (k+e)).repr+r.repr ∧
      ts v = 3*(k+e)+9+ts r from ⟨r,hr,hlt.trans (cap_lt_svo _),hv,ht⟩)

/-- Beyond the layer endpoint every controlled descent is strictly below the cap. -/
theorem below_at_capEnd {k s : ℕ} (hk : 3*s+capEnd (s+1)+12 ≤ k)
    {l : List VT} (hc : CtrlFrom 7 (3*(k+s)+9) 0 l) (hs : ∀ t ∈ l, t.repr < levelBase 1 0)
    (i : ℕ) (hi : i < l.length) (hend : capEnd (s+1) ≤ i) : l[i].repr < (cap k).repr := by
  have levels (j : ℕ) (hj : j ≤ s+1) : ∀ a (ha : a < l.length), capEnd j ≤ a →
      l[a].repr < (cap (k+s+1-j)).repr := by
    induction j with
    | zero =>
      intro a ha _
      have h0 : 0 < l.length := by omega
      obtain ⟨hn,ht⟩ := hc.1 0 h0
      have h := below_cap_of_norm_lt (k+s+1) l[0] hn (hs _ (List.getElem_mem _)) (by omega)
      cases a with
      | zero => exact h
      | succ a => exact (hc.2 0 _ (by omega) ha).trans h
    | succ j ih =>
      intro a ha hA
      let K := k+s-j
      let A := capEnd j
      let L := Gc 7 (3*j) A (levelBase 1 0)
      have hstep : capEnd (j+1) = A+L := rfl
      have hend' := capEnd_mono hj
      have hlast : A+L < l.length := by omega
      have htop := ih (by omega)
      change l[a].repr < (cap (k+s+1-(j+1))).repr
      rw [show k+s+1-(j+1)=K by dsimp [K]; omega]
      by_contra! hhigh
      have bounds (n : Fin (L+1)) : A+n.val < l.length := by have := n.isLt; omega
      let t (n : Fin (L+1)) := l[A+n.val]'(bounds n)
      have spec (n : Fin (L+1)) := layer_remainder (k := K) (v := t n)
        (hc.1 _ (bounds n)).1 (hs _ (List.getElem_mem _)) (by
          have hn : A+n.val ≤ a := by have := n.isLt; omega
          rcases hn.eq_or_lt with he | h
          · simpa only [t,he] using hhigh
          · exact hhigh.trans (hc.2 _ _ h ha).le)
        (by simpa only [show K+1=k+s+1-j by dsimp [K]; omega] using
              htop (A+n.val) (bounds n) (by dsimp [A]; omega))
        (by
          have ht := (hc.1 _ (bounds n)).2
          change ts (t n) ≤ 3*(k+s)+9+(0+(A+n.val))/7 at ht
          have := n.isLt
          dsimp [K]
          omega)
      choose r hn hr hv ht using spec
      have ctrl : CtrlFrom 7 (3*j) A (List.ofFn r) := by
        constructor
        · intro n h
          let u : Fin (L+1) := ⟨n,by simpa using h⟩
          simp only [List.getElem_ofFn]
          refine ⟨hn u,?_⟩
          have hts := (hc.1 _ (bounds u)).2
          change ts (t u) ≤ 3*(k+s)+9+(0+(A+n))/7 at hts
          rw [ht u] at hts
          change ts (r u) ≤ _
          dsimp [K] at hts
          omega
        · intro n m hnm hm
          let u : Fin (L+1) := ⟨n,by simpa using hnm.trans hm⟩
          let v : Fin (L+1) := ⟨m,by simpa using hm⟩
          have hd := hc.2 (A+n) (A+m) (by omega) (bounds v)
          change (t v).repr < (t u).repr at hd
          rw [hv v,hv u] at hd
          simp only [List.getElem_ofFn]
          exact (add_lt_add_iff_left _).mp hd
      have hlen := ctrlFrom_le_Gc _ _ _ _ _ ctrl (fun w hw => by
        obtain ⟨n,rfl⟩ := List.mem_ofFn.mp hw
        exact hr n)
      change (List.ofFn r).length ≤ L at hlen
      simp at hlen
  simpa only [show k+s+1-(s+1)=k by omega] using levels (s+1) le_rfl i hi hend

/-- A layer of that full length can be realized at each cap by adding the
cap as leading summand to a greedy descent of remainders. -/
theorem realize_cap_layers {k s T : ℕ} (hk : 3*s+T+12 ≤ k) :
    ∀ j ≤ s+1, ∃ l, l.length = min T (capEnd j) ∧ CtrlFrom 7 (3*(k+s)+9) 0 l ∧
      ∀ u ∈ l, (cap (k+s+1-j)).repr ≤ u.repr ∧ u.repr < levelBase 1 0 := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨[],by simp [capEnd],⟨by simp,by simp⟩,by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨l,hl,hc,hrange⟩ := ih (by omega)
    let K := k+s-j
    have prev : ∀ u ∈ l, (cap K).repr ≤ u.repr ∧ u.repr < levelBase 1 0 := fun u hu =>
      ⟨(cap_mono.monotone (by dsimp [K]; omega)).trans (hrange u hu).1,(hrange u hu).2⟩
    rw [show k+s+1-(j+1)=K by dsimp [K]; omega]
    by_cases hdone : T ≤ capEnd j
    · have hnext : capEnd j ≤ capEnd (j+1) := capEnd_mono (Nat.le_succ j)
      exact ⟨l,by rw [hl,min_eq_left hdone,min_eq_left (hdone.trans hnext)],hc,prev⟩
    rw [min_eq_right (by omega : capEnd j ≤ T)] at hl
    let g := greedyC 7 (3*j) (capEnd j) (levelBase 1 0)
    let R := g.take (T-capEnd j)
    obtain ⟨hlen,hS,hg⟩ := greedyC_props 7 (3*j) (levelBase 1 0) (capEnd j)
    have hR : CtrlFrom 7 (3*j) (capEnd j) R := NatRes.ctrlFrom_take hg _
    have hlen' : capEnd (j+1) = capEnd j + g.length := by rw [capEnd]; dsimp [g]; rw [hlen]
    have hlenR : R.length = min (T-capEnd j) g.length := List.length_take
    have hsmall (r) (hr : r ∈ R) : r.repr < (cap K).repr := by
      obtain ⟨a,ha,rfl⟩ := List.getElem_of_mem hr
      obtain ⟨hn,ht⟩ := hR.1 a ha
      apply below_cap_of_norm_lt K _ hn (hS _ (List.mem_of_mem_take (List.getElem_mem ha)))
      change ts R[a] ≤ 3*j+(capEnd j+a)/7 at ht
      dsimp [K]
      omega
    let P := R.map (pre (cap K))
    have upper (v) (hv : v ∈ P) : v.repr < (cap (K+1)).repr := by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
      rw [repr_pre]
      have h := cap_lt_next K
      have h' := (hsmall r hr).trans h
      rw [← cap_fix (K+1)] at h h' ⊢
      exact isPrincipal_add_omega0_opow _ h h'
    have hctrl := ctrlFrom_pre (cap_nf K) (by rfl) hR (fun r hr => (lead_le r).trans (hsmall r hr).le)
    rw [cap_norm,show 3*j+(3*K+9) = 3*(k+s)+9 by dsimp [K]; omega] at hctrl
    have hjoin := ctrlFrom_append hc (l₂ := P) (by simpa only [Nat.zero_add,hl] using hctrl)
      (fun u hu v hv => (upper v hv).trans_le (by
        simpa only [show K+1=k+s+1-j by dsimp [K]; omega] using (hrange u hu).1))
    refine ⟨l++P,by simp only [P,List.length_append,List.length_map,hl]; omega,hjoin,?_⟩
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact prev u h
    · refine ⟨?_,(upper u h).trans (cap_lt_svo _)⟩
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      rw [repr_pre]; exact le_add_right le_rfl

/-- Greedy choice dominates every controlled list at each common position. -/
private theorem dominated_by_greedy {c x : ℕ} : ∀ (l : List VT) (i : ℕ) (β : Ordinal.{0}),
    CtrlFrom c x i l → (∀ u ∈ l, u.repr < β) → ∀ j (hj : j < l.length),
    ∃ h : j < (greedyC c x i β).length, l[j].repr ≤ ((greedyC c x i β)[j]'h).repr := by
  intro l
  induction l with
  | nil => simp
  | cons u l ih =>
    intro i β hc hs j hj
    have hβ := hs u (List.mem_cons_self ..)
    have hp : 0 < β := zero_le.trans_lt hβ
    have hh := hc.1 0 (by simp)
    simp only [List.getElem_cons_zero,Nat.add_zero] at hh
    have hle := (predTm_spec hp _).2.2.2 u hh.1 hh.2 hβ
    cases j with
    | zero => simpa only [greedyC_pos hp.ne',List.getElem_cons_zero,List.length_cons] using
                (show ∃ _ : 0 < (greedyC c x (i+1) (predTm (x+i/c) β).repr).length+1,
                  u.repr ≤ (predTm (x+i/c) β).repr from ⟨by omega,hle⟩)
    | succ j =>
      obtain ⟨ht,hlt⟩ := ctrlFrom_tail hc
      obtain ⟨h,hg⟩ := ih (i+1) _ ht (fun t hm => (hlt t hm).trans_le hle) j (by simpa using hj)
      simp only [greedyC_pos hp.ne',List.length_cons,List.getElem_cons_succ]
      exact ⟨by omega,hg⟩

/-- The number of high terms in the greedy descent is exactly `capEnd (s+1)`
throughout the stated stable range. The endpoint itself is the first low
position if it belongs to the descent. -/
theorem greedy_cap_cutoff_exact {k s : ℕ} (hk : 3*s+capEnd (s+1)+12 ≤ k) :
    let g := greedyC 7 (3*(k+s)+9) 0 (levelBase 1 0)
    capEnd (s+1) ≤ g.length ∧
      ∀ i (hi : i < g.length), (cap k).repr ≤ g[i].repr ↔ i < capEnd (s+1) := by
  dsimp only
  obtain ⟨l,hl,hc,hs⟩ := realize_cap_layers hk (s+1) le_rfl
  rw [min_self] at hl
  have att (i) (hi : i < capEnd (s+1)) := dominated_by_greedy l 0 _ hc (fun u hu => (hs u hu).2)
    i (hl ▸ hi)
  obtain ⟨_,hS,hg⟩ := greedyC_props 7 (3*(k+s)+9) (levelBase 1 0) 0
  constructor
  · by_contra! h
    obtain ⟨hb,_⟩ := att _ h
    exact (Nat.lt_irrefl _ hb)
  · intro i hi
    constructor
    · intro high
      by_contra! h
      exact high.not_gt (below_at_capEnd hk hg hS i hi h)
    · intro h
      obtain ⟨_,hd⟩ := att i h
      have hlower := (hs _ (List.getElem_mem (l := l) (n := i) (hl ▸ h))).1
      exact (by simpa only [show k+s+1-(s+1)=k by omega] using hlower : (cap k).repr ≤ _).trans hd

end
end TreeLean.C.OneLabel
