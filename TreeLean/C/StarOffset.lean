import TreeLean.C.StarHardy
import TreeLean.C.StarCutoff
import TreeLean.C.FixedLabelInput

/-! # An unbounded additive correction for the actual one-colour game

At a fixed gap, split every term above the cap into its excess arity and
its small ordinal remainder. A unary stem records the first coordinate. A
single distinguished child at a wide vertex records the second. -/

namespace TreeLean.C.OneLabel
open VT Ordinal

private theorem arity_weaken {a b : ℕ} {t : T Unit} (h : ArityLE a t) (hab : a ≤ b) :
    ArityLE b t := by
  induction h with
  | node x cs hw _ ih => exact .node x cs (hw.trans hab) ih

private theorem leaf_arity (n : ℕ) : ArityLE n (T.leaf ()) := .node _ _ (by simp) (by simp)
theorem star_arity (n : ℕ) : ArityLE n (star n) :=
  .node _ _ (by simp) (fun _ h => List.eq_of_mem_replicate h ▸ leaf_arity n)

private def marked (w : ℕ) (t : T Unit) : ℕ → T Unit
  | 0 => .node () (t :: List.replicate w (T.leaf ()))
  | s+1 => .node () [marked w t s]

private theorem marked_size (w : ℕ) (t : T Unit) (s : ℕ) :
    (marked w t s).size = s+w+1+t.size := by
  have hs := size_star w
  change 1+T.sizeL (List.replicate w (T.leaf ())) = w+1 at hs
  induction s with
  | zero => simp only [marked,T.size,T.sizeL]; omega
  | succ s ih => simp only [marked,T.size,T.sizeL]; omega

private theorem marked_high (w : ℕ) (t : T Unit) (s : ℕ) : ¬ ArityLE w (marked w t s) := by
  induction s with
  | zero => rintro ⟨_,_,hw,_⟩; simp at hw
  | succ s ih => rintro ⟨_,_,_,hc⟩; exact ih (hc _ (by simp))

private theorem marked_arity {w : ℕ} {t : T Unit} (ht : ArityLE (w+1) t) (s : ℕ) :
    ArityLE (w+1) (marked w t s) := by
  induction s with
  | zero =>
    apply ArityLE.node _ _ (by simp)
    intro c hc
    rcases List.mem_cons.mp hc with rfl | h
    · exact ht
    · exact List.eq_of_mem_replicate h ▸ leaf_arity _
  | succ s ih => exact .node _ _ (by simp) (by simpa using ih)

private theorem emb_of_leaf_target {t v : T Unit} (h : T.Emb t (T.leaf ())) : T.Emb t v := by
  cases h with
  | sub hm _ => simp at hm
  | root _ ss _ f _ _ =>
    cases ss with
    | nil => cases v; exact T.emb_leaf_root _ _
    | cons x xs => exact (f ⟨0,by simp⟩).elim0

/-- An embedding must match the wide vertices. It can only lengthen the
stem, and must send the distinguished subtree into the target subtree,
unless the source subtree is itself a leaf. -/
private theorem marked_reflect {w : ℕ} (hw : 0 < w) {t v : T Unit} (hv : ArityLE w v) :
    ∀ a b, T.Emb (marked w t a) (marked w v b) → a ≤ b ∧ T.Emb t v := by
  intro a b
  induction b generalizing a with
  | zero =>
    have small (c) (hc : c ∈ v :: List.replicate w (T.leaf ())) : ArityLE w c := by
      rcases List.mem_cons.mp hc with rfl | h
      · exact hv
      · exact List.eq_of_mem_replicate h ▸ leaf_arity _
    cases a with
    | zero =>
      intro he
      cases he with
      | sub hm e => exact (marked_high w t 0 (arity_source e (small _ hm))).elim
      | root _ _ _ f _ e =>
        refine ⟨le_rfl,?_⟩
        let i : Fin (t :: List.replicate w (T.leaf ())).length := ⟨0,by simp⟩
        have h : T.Emb t ((v :: List.replicate w (T.leaf ())).get (f i)) := e i
        rcases List.mem_cons.mp (List.get_mem _ (f i)) with h' | h'
        · rwa [h'] at h
        · rw [List.eq_of_mem_replicate h'] at h
          exact emb_of_leaf_target h
    | succ a =>
      intro he
      cases he with
      | sub hm e => exact (marked_high w t (a+1) (arity_source e (small _ hm))).elim
      | root _ _ _ f _ e =>
        let i : Fin [marked w t a].length := ⟨0,by simp⟩
        exact (marked_high w t a (arity_source (e i) (small _ (List.get_mem _ _)))).elim
  | succ b ih =>
    intro he
    cases a with
    | zero =>
      cases he with
      | sub hm e => simp only [List.mem_singleton] at hm; subst_vars; exact ⟨by omega,(ih _ e).2⟩
      | root _ _ _ f hf _ => have h := Fintype.card_le_of_injective f hf; simp at h; omega
    | succ a =>
      cases he with
      | sub hm e =>
        simp only [List.mem_singleton] at hm
        subst_vars
        obtain ⟨h1,h2⟩ := ih _ e
        exact ⟨by omega,h2⟩
      | root _ _ _ f _ e =>
        let i : Fin [marked w t a].length := ⟨0,by simp⟩
        have h := e i
        have hm := List.mem_singleton.mp (List.get_mem _ (f i))
        rw [hm] at h
        obtain ⟨h1,h2⟩ := ih _ h
        exact ⟨by omega,h2⟩

private theorem append_bad {N : ℕ} {p l : List (T Unit)} (hp : BadW N p)
    (hl : BadW (N+p.length) l) (hc : ∀ s ∈ p, ∀ t ∈ l, ¬ T.Emb s t) : BadW N (p++l) := by
  have h := OrdinaryDiagonal.append_badWL (xs := p) ⟨hp.1,hp.2⟩ ⟨hl.1,hl.2⟩ hc
  exact ⟨h.1,h.2⟩

private theorem max_arity_after_star {N : ℕ} {xs : List (T Unit)} (h : BadW (N+1) (star (N+1)::xs)) :
    ∀ t ∈ star (N+1)::xs, ArityLE (N+1) t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact star_arity _
  · exact arity_weaken ((avoids_star_iff N t).mp (((badW_cons_iff ..).mp h).2.2 t ht)) (by omega)

/-- A whole star-first game fits in one branch of a wide root. This buys
a prescribed opening length at the inverse of the ordinary Hardy length. -/
theorem opening_from_child {N p m : ℕ} (hp : 8 ≤ p) (hN : 2*p+1 ≤ N)
    (hm : m ≤ svoLength (3*p+3)+25) :
    ∃ l : List (T Unit), BadW N l ∧ l.length=m ∧ ∀ t ∈ l, ¬ ArityLE (N-(p+1)) t := by
  obtain ⟨ys,hy,hlen⟩ := full_star_above_three hp
  let Y := star p :: ys
  let w := N-(p+1)
  have hsize : m ≤ Y.length := by change m ≤ ys.length+1; omega
  have small : ∀ t ∈ Y, ArityLE w t := by
    obtain ⟨j,hj⟩ : ∃ j, p=j+1 := ⟨p-1,by omega⟩
    have h := hy
    rw [hj] at h
    intro t ht
    apply arity_weaken (max_arity_after_star h t (by simpa only [← hj] using ht))
    dsimp [w]; omega
  let f (i : Fin m) := marked w (Y[i.val]'(i.isLt.trans_le hsize)) 0
  refine ⟨List.ofFn f,⟨?_,?_⟩,List.length_ofFn,?_⟩
  · intro i hi
    have hi' : i < m := by simpa using hi
    have h := hy.size_le i (hi'.trans_le hsize)
    change (Y[i]'(hi'.trans_le hsize)).size ≤ _ at h
    simp only [List.getElem_ofFn,f,marked_size]; dsimp [w]; omega
  · intro i j hj hij he
    have hj' : j < m := by simpa using hj
    simp only [List.getElem_ofFn,f] at he
    exact hy.no_emb _ _ (hj'.trans_le hsize) hij ((marked_reflect (by dsimp [w]; omega)
      (small _ (List.getElem_mem (hj'.trans_le hsize))) _ _ he).2)
  · intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact marked_high _ _ _

/-- Stack the 28-move openings in descending pairs of degrees. -/
private theorem seed (k h : ℕ) (hk : 2 ≤ k) :
    ∃ xs, let N := k+2+2*(h+1)
          BadW N (star N :: xs) ∧ (star N :: xs).length = 28*(h+1) ∧
            ∀ t ∈ star N :: xs, ¬ ArityLE (k+2) t := by
  induction h with
  | zero => simpa [Nat.add_assoc] using StarPrefix.exists_opening k
  | succ h ih =>
    obtain ⟨ys,hy,hlen,hdeg⟩ := ih
    dsimp only at hy hlen hdeg ⊢
    let n := k+2+2*(h+1)
    have hn : k+2+2*(h+1+1) = n+2 := by dsimp [n]; omega
    rw [hn]
    obtain ⟨xs,hx,hxl,hxd⟩ := StarPrefix.exists_opening (n-2)
    rw [show n-2+4 = n+2 by dsimp [n]; omega] at hx hxd
    rw [show n-2+2 = n by dsimp [n]; omega] at hxd
    let P := star (n+2) :: xs
    have hh : BadW n (star n :: ys) := hy
    have ha : ∀ t ∈ star n :: ys, ArityLE n t := by
      obtain ⟨m,hm⟩ : ∃ m, n=m+1 := ⟨n-1,by dsimp [n]; omega⟩
      rw [hm] at hh ⊢
      exact max_arity_after_star hh
    have ht : BadW (n+2+P.length) (star n :: ys) :=
      ⟨fun i hi => (hh.size_le i hi).trans (by omega),hh.no_emb⟩
    refine ⟨xs ++ (star n :: ys),append_bad (p := P) hx ht
      (fun s hs t ht e => hxd s hs (arity_source e (ha t ht))),?_,?_⟩
    · simp only [List.length_cons,List.length_append] at *; dsimp [n] at *; omega
    · intro t hm
      change t ∈ P ++ (star n :: ys) at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact fun a => hxd t hm (arity_weaken a (by dsimp [n]; omega))
      · exact hdeg t hm

private abbrev payload (r : VT) := T.map (fun _ => ()) (E4 0 r)

private theorem payload_size {r : VT} (hn : NF r) : (payload r).size ≤ ts r+1 := by
  rw [payload,size_map]
  have := size_E4_le 0 r hn
  omega

/-- The initial segment has a representation using exactly one wide vertex
per term. Its root degree is fixed while its stem length may vary. -/
private theorem recode_high {k D b : ℕ} {l : List VT}
    (hk : D+b+12 ≤ k) (hc : CtrlFrom 7 (3*k+9+D) 0 l)
    (hs : ∀ t ∈ l, t.repr < levelBase 1 0) (hb : b ≤ l.length)
    (hh : ∀ i : Fin b, (cap k).repr ≤ (l[i.val]'(i.isLt.trans_le hb)).repr) :
    ∃ P : List (T Unit), P.length = b ∧ BadW (k+D+2) P ∧
      ∀ t ∈ P, ArityLE (k+2) t ∧ ¬ ArityLE (k+1) t := by
  let u (i : Fin b) := l[i.val]'(i.isLt.trans_le hb)
  have spec (i : Fin b) := cap_window k (u i) (hc.1 _ (i.isLt.trans_le hb)).1
    (hs _ (List.getElem_mem _)) (hh i) (by
      have ht := (hc.1 i.val (i.isLt.trans_le hb)).2
      change ts (u i) ≤ 3*k+9+D+(0+i.val)/7 at ht
      have := i.isLt
      omega)
  choose e r hn hr hv ht using spec
  have room (i : Fin b) : 3*e i + ts (r i) ≤ D + i.val/7 := by
    have hn' := (hc.1 i.val (i.isLt.trans_le hb)).2
    change ts (u i) ≤ 3*k+9+D+(0+i.val)/7 at hn'
    rw [ht i] at hn'
    omega
  have small (i : Fin b) : ArityLE (k+1) (payload (r i)) := by
    apply arity_of_size
    have := room i
    have := payload_size (hn i)
    have := i.isLt
    omega
  let t (i : Fin b) := marked (k+1) (payload (r i)) (e i)
  refine ⟨List.ofFn t, List.length_ofFn, ⟨?_,?_⟩,?_⟩
  · intro j hj
    let i : Fin b := ⟨j,by simpa using hj⟩
    change (List.ofFn t)[j].size ≤ _
    rw [List.getElem_ofFn]
    change (marked (k+1) (payload (r i)) (e i)).size ≤ _
    rw [marked_size]
    have hs' := room i
    have hp := payload_size (hn i)
    change 3*e i + ts (r i) ≤ D+j/7 at hs'
    omega
  · intro i j hj hij he
    let a : Fin b := ⟨i,by simpa using hij.trans hj⟩
    let z : Fin b := ⟨j,by simpa using hj⟩
    simp only [List.getElem_ofFn] at he
    change T.Emb (t a) (t z) at he
    obtain ⟨hle,hemb⟩ := marked_reflect (Nat.zero_lt_succ k) (small z) _ _ he
    have hord : (r a).repr ≤ (r z).repr := by
      by_contra! hlt
      apply not_emb_map _ (fun _ => (0 : Fin 1)) (fun x => (Fin.fin_one_eq_zero x).symm) _ hemb
      exact fun h => hlt.not_ge (E4_reflect 0 (hn a) (hn z) ((hr a).trans (cap_lt_svo _))
        ((hr z).trans (cap_lt_svo _)) h)
    have hm : StrictMono (fun n => (cap n).repr) := strictMono_nat_of_lt_succ cap_lt_next
    have hd := hc.2 i j hij (z.isLt.trans_le hb)
    change (u z).repr < (u a).repr at hd
    rw [hv z,hv a] at hd
    exact hd.not_ge (add_le_add (hm.monotone (Nat.add_le_add_left hle k)) hord)
  · intro v h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨marked_arity (arity_weaken (small i) (by omega)) _,marked_high (k+1) _ _⟩

/-- Recode all high terms and retain the complete low tail, given an
opening that pays both the high-code and low-code vertex budgets. -/
theorem splice_opening {k s N : ℕ} {pre : List (T Unit)}
    (hk : 3*s+capEnd (s+1)+12 ≤ k) (hpre : BadW N pre)
    (ha : ∀ t ∈ pre, ¬ ArityLE (k+2) t)
    (hne : 0 < pre.length) (hhighBudget : k+3*s+2 ≤ N+pre.length)
    (hlowBudget : k+s+18 ≤ N+pre.length) :
    ∃ xs, BadW N (pre ++ xs) ∧ svoLength (3*(k+s+3)) < (pre ++ xs).length := by
  let d := k+s
  let D := 3*s
  let b := capEnd (s+1)
  have hnorm : 3*(d+3) = 3*k+9+D := by dsimp [D,d]; omega
  let l := FiniteLabel.gdesc 0 d
  have hc : CtrlFrom 7 (3*k+9+D) 0 l := hnorm ▸ FiniteLabel.gdesc_ctrl 0 d
  have hs : ∀ u ∈ l, u.repr < levelBase 1 0 := (greedyC_props 7 (3*(d+3)) _ 0).2.1
  have hex := greedy_cap_cutoff_exact hk
  rw [show 3*(k+s)+9 = 3*(d+3) by dsimp [d]; omega] at hex
  change b ≤ l.length ∧ ∀ j (hj : j < l.length), (cap k).repr ≤ l[j].repr ↔ j < b at hex
  have hcut (j : ℕ) (hj : j < l.length) (hbj : b ≤ j) : l[j].repr < (cap k).repr :=
    lt_of_not_ge (fun h => hbj.not_gt ((hex.2 j hj).mp h))
  obtain ⟨mid,hm,hmid,hdeg⟩ := recode_high hk hc hs hex.1 (fun i => (hex.2 _ _).mpr i.isLt)
  let S := pre
  have budget : k+D+2 ≤ N+S.length := hhighBudget
  have hm' : BadW (N+S.length) mid :=
    ⟨fun i hi => (hmid.size_le i hi).trans (by omega), hmid.no_emb⟩
  have hjoin := append_bad (p := S) hpre hm'
    (fun s ht t hu e => ha _ ht (arity_source e (hdeg _ hu).1))
  obtain ⟨ys,hys,hy⟩ := extend_high_degree_prefix (k := k) (d := d) (b := b) (by omega) hjoin
    (by
      intro t ht har
      rcases List.mem_append.mp ht with ht | ht
      · exact ha _ ht (arity_weaken har (by omega))
      · exact (hdeg _ ht).2 har)
    (by rw [List.length_append,hm]; change d+18 ≤ N+S.length at hlowBudget; omega) hcut
  refine ⟨mid ++ ys,by simpa only [List.append_assoc, S] using hys,?_⟩
  simp only [List.length_append]
  change ys.length = svoLength (3*(k+s+3))-b at hy
  omega

private theorem splice_capEnd {k s N : ℕ} {pre : List (T Unit)}
    (hk : 3*s+capEnd (s+1)+12 ≤ k) (hpre : BadW N (star N :: pre))
    (ha : ∀ t ∈ star N :: pre, ¬ ArityLE (k+2) t)
    (hhighBudget : k+3*s+2 ≤ N+(star N :: pre).length)
    (hlowBudget : k+s+18 ≤ N+(star N :: pre).length) :
    ∃ xs, BadW N (star N :: xs) ∧ svoLength (3*(k+s+3)) < (star N :: xs).length := by
  obtain ⟨xs,hb,hl⟩ := splice_opening hk hpre ha (by simp) hhighBudget hlowBudget
  exact ⟨pre++xs,hb,hl⟩

/-- With `p` opening blocks the full star exceeds the comparison at
`3*N+24*p+3` from an explicit layer threshold onwards. -/
theorem full_star_at_capEnd {p N : ℕ} (hp₀ : 1 ≤ p)
    (hN : capEnd (10*p+1)+32*p+14 ≤ N) :
    ∃ xs, BadW N (star N :: xs) ∧ svoLength (3*N+24*p+3) < (star N :: xs).length := by
  let k := N-(2+2*p)
  have hNk : N = k+2+2*p := by dsimp [k]; omega
  obtain ⟨pre,hpre,hp,ha⟩ := seed k (p-1) (by omega)
  rw [show p-1+1=p by omega] at hpre hp ha
  rw [← hNk] at hpre hp ha
  rw [show 3*N+24*p+3 = 3*(k+10*p+3) by omega]
  exact splice_capEnd (by omega) hpre ha (by omega) (by omega)

/-- A single degree can double the number of opening moves already played:
lengthen a unary stem and then shorten it one vertex per move. -/
private theorem doubling_seed (q : ℕ) : ∀ k,
    ∃ pre, let N := k+2+(q+1)
           BadW N (star N :: pre) ∧ (star N :: pre).length+1 = 2^(q+1) ∧
             ∀ t ∈ star N :: pre, ¬ ArityLE (k+2) t := by
  induction q with
  | zero =>
    intro k
    let N := k+2+1
    refine ⟨[],(badW_cons_iff ..).mpr ⟨by rw [size_star],⟨by simp,by simp⟩,by simp⟩,rfl,?_⟩
    intro t ht h
    obtain rfl := List.mem_singleton.mp ht
    obtain ⟨_,_,hw,_⟩ := h
    simp at hw
  | succ q ih =>
    intro k
    let N := k+2+(q+1+1)
    obtain ⟨pre,hpre,hlen,ha⟩ := ih (k+1)
    rw [show k+1+2+(q+1)=N by dsimp [N]; omega] at hpre hlen ha
    let S := star N :: pre
    let L := S.length
    let f (i : Fin (L+1)) := marked (k+2) (T.leaf ()) (L-i.val)
    let B := List.ofFn f
    have hB : B.length=L+1 := List.length_ofFn
    have hb : BadW (N+L) B := by
      constructor
      · intro i hi
        simp only [B,List.getElem_ofFn,f,marked_size]
        change L-i+(k+2)+1+1 ≤ _
        dsimp [N]; omega
      · intro i j hj hij he
        simp only [B,List.getElem_ofFn,f] at he
        have h := (marked_reflect (by omega : 0 < k+2) (leaf_arity (k+2)) _ _ he).1
        change j < B.length at hj
        omega
    have haB (t) (ht : t ∈ B) : ArityLE (k+2+1) t ∧ ¬ ArityLE (k+2) t := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      exact ⟨marked_arity (leaf_arity _) _,marked_high _ _ _⟩
    have hcat := append_bad (p := S) hpre hb (fun u hu t ht e => ha _ hu
      (arity_source e (by simpa only [show k+1+2=k+2+1 by omega] using (haB t ht).1)))
    refine ⟨pre++B,hcat,?_,?_⟩
    · change (S++B).length+1 = 2^(q+1+1)
      change L+1 = 2^(q+1) at hlen
      rw [List.length_append,hB,pow_succ]
      change L+(L+1)+1 = _
      omega
    · intro t ht har
      change t ∈ S++B at ht
      rcases List.mem_append.mp ht with ht | ht
      · exact ha _ ht (arity_weaken har (by omega))
      · exact (haB _ ht).2 har

/-- Exponentially many opening moves cost only logarithmically many degrees. -/
theorem full_star_log_loss {k s q : ℕ} (hq : 0 < q)
    (hk : 3*s+capEnd (s+1)+12 ≤ k) (hlen : 3*s+19 ≤ 2^q) :
    let N := k+2+q
    ∃ xs, BadW N (star N :: xs) ∧ svoLength (3*(k+s+3)) < (star N :: xs).length := by
  obtain ⟨pre,hp,hl,ha⟩ := doubling_seed (q-1) k
  rw [show q-1+1=q by omega] at hp hl ha
  exact splice_capEnd hk hp ha (by omega) (by omega)

/-- Each extra degree can host a whole doubling opening in a distinguished
child. Stop measuring progress at `T` so every child fits under the new
wide vertex, even when the opening length greatly exceeds its target. -/
private theorem tower_seed (T h : ℕ) : ∀ k, T+3 ≤ k+2 →
    ∃ pre, let N := k+2+(h+3)
           BadW N (star N :: pre) ∧
             min T ((fun a : ℕ => 2^a)^[h] 1) ≤ (star N :: pre).length ∧
             ∀ t ∈ star N :: pre, ¬ ArityLE (k+2) t := by
  induction h with
  | zero =>
    intro k _
    obtain ⟨pre,hp,hl,ha⟩ := doubling_seed 2 k
    exact ⟨pre,hp,(min_le_right T 1).trans (by simp),ha⟩
  | succ h ih =>
    intro k hk
    let N := k+2+(h+1+3)
    obtain ⟨pre,hp,hl,ha⟩ := ih (k+1) (by omega)
    rw [show k+1+2+(h+3) = N by dsimp [N]; omega] at hp hl ha
    let S := star N :: pre
    let p := min T ((fun a : ℕ => 2^a)^[h] 1)
    have hL : p ≤ S.length := hl
    have hsmall : 2+(p+1) ≤ k+2 := by have := min_le_left T ((fun a : ℕ => 2^a)^[h] 1); dsimp [p]; omega
    obtain ⟨ys,hb,hy,_⟩ := doubling_seed p 0
    let Y := star (2+(p+1)) :: ys
    have hY : BadW (2+(p+1)) Y := hb
    have hylen : Y.length+1 = 2^(p+1) := hy
    have hdeg : ∀ t ∈ Y, ArityLE (k+2) t := fun t ht =>
      arity_weaken (max_arity_after_star (N := 2+p) (by exact hY) t ht) hsmall
    let B := Y.map (fun t => marked (k+2) t 0)
    have hB : BadW (N+S.length) B := by
      constructor
      · intro i hi
        have hsize := hY.size_le i (by simpa [B] using hi)
        simp only [B,List.getElem_map,marked_size]
        dsimp [N]; omega
      · intro i j hj hij he
        have hj' : j < Y.length := by simpa [B] using hj
        simp only [B,List.getElem_map] at he
        exact hY.no_emb _ _ hj' hij ((marked_reflect (by omega) (hdeg _ (List.getElem_mem hj')) _ _ he).2)
    have haB (t) (ht : t ∈ B) : ArityLE (k+2+1) t ∧ ¬ ArityLE (k+2) t := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      exact ⟨marked_arity (arity_weaken (hdeg _ hv) (by omega)) _,marked_high _ _ _⟩
    have hcat := append_bad (p := S) hp hB (fun u hu t ht e =>
      ha _ hu (arity_source e (by simpa only [show k+1+2=k+2+1 by omega] using (haB t ht).1)))
    refine ⟨pre++B,hcat,?_,?_⟩
    · change min T _ ≤ (S++B).length
      rw [List.length_append,Function.iterate_succ_apply']
      have hlen : B.length = Y.length := List.length_map _
      rw [pow_succ] at hylen
      by_cases hT : T ≤ (fun a : ℕ => 2^a)^[h] 1
      · have hpT : p = T := min_eq_left hT
        exact (min_le_left ..).trans (by omega)
      · have hpT : p = (fun a : ℕ => 2^a)^[h] 1 := min_eq_right (by omega)
        rw [← hpT]
        exact (min_le_right ..).trans (by have := Nat.one_le_two_pow (n := p); omega)
    · intro t ht har
      change t ∈ S++B at ht
      rcases List.mem_append.mp ht with ht | ht
      · exact ha _ ht (arity_weaken har (by omega))
      · exact (haB _ ht).2 har

/-- A full-star opening reaches the splice budget with only the iterated
binary logarithm of the target length in additional degrees. -/
theorem full_star_logStar_loss {k s : ℕ}
    (hk : 3*s+capEnd (s+1)+12 ≤ k) (hdeg : 3*s+20 ≤ k) :
    let N := k+2+(logStar (3*s+19)+3)
    ∃ xs, BadW N (star N :: xs) ∧ svoLength (3*(k+s+3)) < (star N :: xs).length := by
  let T := 3*s+19
  obtain ⟨pre,hp,hl,ha⟩ := tower_seed T (logStar T) k (by dsimp [T]; omega)
  rw [min_eq_left ((logStar_le_iff T _).mp le_rfl)] at hl
  change 3*s+19 ≤ (star (k+2+(logStar (3*s+19)+3)) :: pre).length at hl
  exact splice_capEnd hk hp ha (by omega) (by omega)

/-- Every fixed correction is eventually exceeded with the full star prescribed. -/
theorem full_star_fixed_offset (C : ℕ) : ∃ M, ∀ N ≥ M,
    ∃ xs, BadW N (star N :: xs) ∧ svoLength (3*N+C) < (star N :: xs).length := by
  let p := C/24+1
  refine ⟨capEnd (10*p+1)+32*p+14,fun N hN => ?_⟩
  obtain ⟨xs,hb,hl⟩ := full_star_at_capEnd (p := p) (by dsimp [p]; omega) hN
  exact ⟨xs,hb,(Gc_mono_x 7 0 (by dsimp [p]; omega) _).trans_lt hl⟩

/-- Every input reaching the one-colour maximum has divergent excess over
three times the offset, along the entire sequence of offsets. -/
theorem actual_input_excess_diverges (C : ℕ) : ∃ M, ∀ N ≥ M, ∀ m y,
    IsWeakTree N m → m ≤ svoLength y → 3*N+C < y := by
  obtain ⟨M,hM⟩ := full_star_fixed_offset C
  refine ⟨M,fun N hN m y hm hy => ?_⟩
  obtain ⟨xs,hb,hl⟩ := hM N hN
  have h := hl.trans_le (hm.2 _ hb)
  by_contra! hle
  exact h.not_ge (hy.trans (Gc_mono_x 7 0 hle _))

/-- In the input notation of the fixed-label theorem, the excess tends to
infinity even though its ratio to the offset tends to zero. -/
theorem least_input_excess_tendsto :
    Filter.Tendsto (fun N => FiniteLabel.leastMaxInput 1 N - 3*N) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro C
  obtain ⟨M,hM⟩ := actual_input_excess_diverges C
  apply Filter.eventually_atTop.2
  refine ⟨M,fun N hN => ?_⟩
  have h := hM N hN _ _ (FiniteLabel.isWeakTree_maxLength_one N)
    ((FiniteLabel.leastMaxInput_le_iff (q := 1) (N := N) (by decide)).mp le_rfl)
  omega

end TreeLean.C.OneLabel
