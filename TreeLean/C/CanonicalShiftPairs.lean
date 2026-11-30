import TreeLean.C.CanonicalShiftSmall
import TreeLean.Proof.TextbookHardy

/-! # Coding a descent below an ordinal square with three labels

Divide a normal form below the square into two smaller normal forms. Their total
norm fits the original norm. A two-leaf fork marks one component of the pair.
It cannot embed in either component since their top-labelled vertices are unary.
-/
open Ordinal
namespace TreeLean.GapOne.Three
open OrdinaryDiagonal C C.FiniteLabel

private theorem split_above_base {p u : VT} (hp : NF p) (hfix : ω ^ p.repr = p.repr)
    (hu : NF u) (hlo : p.repr ≤ u.repr) (hhi : u.repr < p.repr*2) :
    ∃ b, NF b ∧ b.repr < p.repr ∧ u.repr = p.repr+b.repr ∧ ts b ≤ ts u := by
  have hpos := (opow_pos _ omega0_pos).trans_eq hfix
  have hl := lead_le_of_lt_cpy (p := p) (m := 2) hfix.symm hu (by simpa using hhi)
  have hu0 : u ≠ VT.zero := by rintro rfl; rw [repr_zero] at hlo; exact hpos.not_ge hlo
  have he : u.lead = p := by
    have hlo' : p.repr ≤ u.lead.repr := by
      by_contra! h; apply hlo.not_gt
      rw [← hfix] at h ⊢
      exact repr_lt_of_lead hu hu0 h
    cases u with
    | zero => contradiction
    | phi l A g => exact NF_unique hu hp (le_antisymm hl hlo')
    | add s r => exact NF_unique ((NF_add_iff ..).1 hu).2.1 hp (le_antisymm hl hlo')
  cases u with
  | zero => contradiction
  | phi l A g =>
    change VT.phi l A g = p at he
    exact ⟨_, NF_zero, by simpa only [repr_zero] using hpos,
      by simp [he,repr_zero], by rw [ts_zero']; omega⟩
  | add s r =>
    change s = p at he
    subst s
    rw [repr_add,Ordinal.mul_two] at hhi
    exact ⟨r, ((NF_add_iff ..).1 hu).2.2.1, (add_lt_add_iff_left _).1 hhi,
      repr_add .., by rw [ts_add]; omega⟩

/-- Two normal forms below an epsilon number encode, with no extra norm,
any single normal form below its ordinal square. -/
theorem split_square {p : VT} (hp : NF p) (hfix : ω ^ p.repr = p.repr) :
    ∀ u, NF u → u.repr < p.repr*p.repr →
      ∃ a b, NF a ∧ NF b ∧ a.repr < p.repr ∧ b.repr < p.repr ∧
        u.repr = p.repr*a.repr+b.repr ∧ ts a+ts b ≤ ts u := by
  let P := p.repr
  have hpos : 0 < P := (opow_pos _ omega0_pos).trans_eq hfix
  have h1 : 1 < P := one_lt_of_fix hfix
  intro u
  induction u using VT.ind with
  | hz => intro _ _; exact ⟨_,_,NF_zero,NF_zero,by simpa [repr_zero] using hpos,by simpa [repr_zero] using hpos,by simp [repr_zero],by simp [ts_zero']⟩
  | ha s r ihs ihr =>
    intro hu hlt
    obtain ⟨_,hns,hnr,_,_⟩ := (NF_add_iff ..).1 hu
    rw [repr_add] at hlt ⊢
    obtain ⟨a,b,ha,hb,hal,hbl,hv,hw⟩ := ihs hns ((le_add_right le_rfl).trans_lt hlt)
    obtain ⟨c,d,hc,hd,hcl,hdl,hv',hw'⟩ := ihr hnr ((le_add_left le_rfl).trans_lt hlt)
    rw [ts_add]
    by_cases hz : c = VT.zero
    · subst c; simp only [repr_zero,mul_zero,zero_add] at hv'
      obtain ⟨v,hn,he,hs⟩ := nf_add b hb d hd
      refine ⟨a,v,ha,hn,hal,?_,by rw [hv,hv',he,add_assoc],by omega⟩
      rw [he,← hfix] at *; exact isPrincipal_add_omega0_opow _ hbl hdl
    · have hcp := NF_repr_pos hc hz
      have absorb : b.repr + p.repr*c.repr = p.repr*c.repr := by
        obtain ⟨e,he⟩ := exists_add_of_le (Order.one_le_iff_pos.2 hcp)
        rw [he,mul_add,mul_one,←add_assoc]
        congr 1
        exact (hfix ▸ add_omega0_opow (hfix.symm ▸ hbl))
      obtain ⟨v,hn,he,hs⟩ := nf_add a ha c hc
      refine ⟨v,d,hn,hd,?_,hdl,?_,by omega⟩
      · rw [he,←hfix] at *; exact isPrincipal_add_omega0_opow _ hal hcl
      · rw [hv,hv',he,mul_add,add_assoc,←add_assoc b.repr,absorb,add_assoc]
  | hp l A γ _ _ =>
    intro hn hlt
    let t := VT.phi l A γ
    by_cases hh : t.repr < P
    · exact ⟨VT.zero,t,NF_zero,hn,by simpa [repr_zero] using hpos,hh,by simp [repr_zero,t],by simp [ts_zero',t]⟩
    by_cases he : t.repr = P
    · have ht2 := two_le_ts hn (by simp)
      exact ⟨VT.one,VT.zero,NF_one1,NF_zero,repr_one1 ▸ h1,repr_zero ▸ hpos,
        by simpa [repr_one1,repr_zero] using he,by rw [ts_one,ts_zero']; omega⟩
    have hgt : P < t.repr := lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm he)
    have hnfix : ¬ FixP 0 t := by
      intro hf
      have hω : ω^t.repr = t.repr := repr_fix_of_FixP hn hf
      have hadd : P+P < t.repr := by
        rw [←hω] at hgt ⊢; exact isPrincipal_add_omega0_opow _ hgt hgt
      have hs := opow_lt_fix hω hadd
      rw [opow_add,hfix] at hs
      exact hlt.not_ge hs.le
    have hcase : l = 0 ∧ A = [] := by
      change ¬ (0 < l ∨ (l = 0 ∧ A ≠ [])) at hnfix
      push Not at hnfix; exact ⟨by omega,hnfix.2 (by omega)⟩
    obtain ⟨rfl,rfl⟩ := hcase
    have hv : t.repr = ω ^ γ.repr := by rw [repr_ph]; rfl
    have hglo : p.repr ≤ γ.repr := by
      change p.repr < t.repr at hgt
      rw [hv,←hfix] at hgt
      exact ((opow_lt_opow_iff_right one_lt_omega0).1 hgt).le
    have hghi : γ.repr < p.repr*2 := by
      apply (opow_lt_opow_iff_right one_lt_omega0).1
      rw [Ordinal.mul_two,opow_add,hfix,←hv]; exact hlt
    obtain ⟨v,hv',hvb,heq,hvsz⟩ := split_above_base hp hfix ((NF_phi_iff ..).1 hn).2.1 hglo hghi
    obtain ⟨a,ha,heA,hsA⟩ := exists_NF (ph 0 v)
    have hay : a.repr = ω^v.repr := heA.trans (by rw [repr_ph]; rfl)
    refine ⟨a,VT.zero,ha,NF_zero,hay ▸ opow_lt_fix hfix hvb,repr_zero ▸ hpos,?_,?_⟩
    · change t.repr = _; rw [hv,heq,opow_add,hfix,hay,repr_zero,add_zero]
    · simp only [ph,ts_phi,List.length_nil,List.map_nil,List.sum_nil,ts_zero'] at hsA ⊢
      omega

abbrev Tr := T (Fin 3)

private inductive UnaryTop : Tr → Prop where
  | node (a : Fin 3) (cs : List Tr) (arity : a = 2 → cs.length ≤ 1)
      (children : ∀ c ∈ cs, UnaryTop c) : UnaryTop (.node a cs)

private theorem low_node {a : Fin 3} (h : a ≠ 2) {cs : List Tr} (hc : ∀ c ∈ cs, UnaryTop c) :
    UnaryTop (.node a cs) := .node _ _ (fun e => False.elim (h e)) hc
private theorem zero_leaf : UnaryTop (leaf1 2) := low_node (by decide) (by simp)

private def All (L : List (Option Tr)) := ∀ u, some u ∈ L → UnaryTop u

private theorem combUnary : ∀ cs : List Tr, (∀ c ∈ cs, UnaryTop c) → UnaryTop (comb2 2 cs)
  | [], _ => zero_leaf
  | [u], hu => by simpa only [comb2] using hu u (by simp)
  | u :: v :: vs, hu => low_node (by decide) (by
      simpa using And.intro (hu u (by simp)) (combUnary (v::vs) (fun c hc => hu c (by simp [hc]))))

private theorem sw {L : List (Option Tr)} (h : All L) : UnaryTop (SW2 2 L) := by
  have path (n : ℕ) (c : Tr) (hc : UnaryTop c) : UnaryTop (path2 2 n c) := by
    induction n with
    | zero => exact hc
    | succ n ih => exact low_node (by decide) (by simpa using ih)
  apply path
  apply combUnary
  intro c hc
  obtain ⟨o,ho,he⟩ := List.mem_filterMap.mp hc
  exact h c (he ▸ ho)

private theorem appAll {A B} (ha : All A) (hb : All B) : All (A++B) := by
  intro t ht; exact (List.mem_append.mp ht).elim (ha t) (hb t)

private theorem partials {Cs : List (List (Option Tr))} (h : ∀ C ∈ Cs, All C) {acc} (ha : All acc) :
    ∀ u ∈ pn2 2 acc Cs, UnaryTop u := by
  induction Cs generalizing acc with
  | nil => simp [pn2]
  | cons C Cs ih =>
    have ha' := appAll ha (h C (by simp))
    simpa [pn2] using And.intro (sw ha') (ih (fun c hc => h c (by simp [hc])) ha')

private theorem unary_code {u : VT} (hn : NF u) (hb : u.repr < (cap 2 0).repr) : UnaryTop (E2 2 u) := by
  apply sw
  induction u using VT.ind with
  | hz => simp [All,cl2]
  | ha a b ia ib =>
    obtain ⟨_,ha,hb',_,_⟩ := (NF_add_iff ..).1 hn
    rw [repr_add] at hb
    rw [cl2_add]; exact appAll (ia ha ((le_add_right le_rfl).trans_lt hb)) (ib hb' ((le_add_left le_rfl).trans_lt hb))
  | hp l A g iha ihg =>
    obtain ⟨ha,hg,hgt,hhead⟩ := (NF_phi_iff ..).1 hn
    have hcs : ∀ C ∈ A.map (cl2 2), All C := by
      intro C hc
      obtain ⟨a,hm,rfl⟩ := List.mem_map.mp hc
      exact iha a hm (ha a hm).1 ((ha a hm).2.trans hb)
    have hflat : All (A.map (cl2 2)).flatten := by
      intro z hz; obtain ⟨C,hm,hu⟩ := List.mem_flatten.mp hz; exact hcs C hm z hu
    have hg' := ihg hg (hgt.trans hb)
    rw [cl2_phi]; split
    · split
      · simp [All]
      · intro u hu; obtain rfl : u = W1 2 (SW2 2 (cl2 2 g)) := by simpa using hu
        apply low_node (by decide); simpa using And.intro zero_leaf (And.intro zero_leaf (sw hg'))
    · intro u hu
      simp only [List.mem_singleton,Option.some.injEq] at hu
      subst u
      refine .node _ _ ?_ ?_
      · intro htop
        have hle := ((levOK_phi_iff 2 l A g).1 (levOK_of_repr_lt 2 _ hn (hb.trans (cap_lt_level ..)))).1
        have hl : l = 2 := by have := congrArg Fin.val htop; rw [lab1_val _ hle] at this; exact this
        subst l
        cases A with
        | nil => simp [pad1,pn2]
        | cons a A => exact False.elim (hb.not_ge (first_cap_le_phi 2
            (NF_repr_pos (ha a (by simp)).1 (by simpa using hhead)) A g))
      · intro c hc
        rcases List.mem_append.1 hc with hm | hm
        · rcases List.mem_append.1 hm with hp | hp
          · unfold pad1 at hp; split at hp <;> simp_all [zero_leaf]
          · exact partials hcs (by simp [All]) c hp
        · obtain rfl := List.mem_singleton.mp hm
          exact sw (appAll hflat hg')

private theorem no_fork {a : List Tr} (hw : 2 ≤ a.length) {t : Tr} (ht : UnaryTop t) :
    ¬ T.Emb (.node 2 a) t := by
  intro he
  generalize hs : T.node 2 a = s at he
  induction he with
  | sub hm h ih =>
    cases ht with | node _ _ _ ht => exact ih (ht _ hm) hs
  | root b ss ts f hf _ _ =>
    cases hs; cases ht with
    | node _ _ ht _ =>
      have := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_fin] at this
      have := ht rfl; omega
abbrev z : Tr := T.leaf 0
abbrev top (cs : List Tr) := T.node 2 cs
abbrev initial : Tr := top [T.leaf 2]
abbrev q := w0 2

private abbrev marker : Tr := top [z,z]
private abbrev tag (u : Tr) : Tr := T.node 1 [marker,u]
private abbrev pack (u v : Tr) : Tr := T.node 0 [tag u,v]

private theorem child_left {a : Fin 3} {p q t : Tr} (h : T.Emb (.node a [p,q]) t) : T.Emb p t :=
  child_emb h _ _ rfl _ (by simp)

private theorem no_tag_body {u v : Tr} (hv : UnaryTop v) : ¬ T.Emb (tag u) v := fun he =>
  no_fork (a := [z,z]) (by decide) hv (child_left he)

private theorem no_tag_mark (u : Tr) : ¬ T.Emb (tag u) marker := by
  intro he; have hc := cnt_mono 1 he; simp [cnt,cntL] at hc

private theorem binary_order {w x y z : Tr} (f : Fin 2 → Fin 2) (hf : Function.Injective f)
    (hh : ∀ i : Fin 2, T.Emb ([w,x].get i) ([y,z].get (f i)))
    (hn : ¬ T.Emb w z) : T.Emb w y ∧ T.Emb x z := by
  have h0 := hh 0
  have h1 := hh 1
  have ne : f 0 ≠ f 1 := fun e => (by decide : (0 : Fin 2) ≠ 1) (hf e)
  generalize hz : f 0 = i at h0 ne
  generalize ho : f 1 = j at h1 ne
  fin_cases i <;> fin_cases j <;> simp_all

private theorem tag_reflect {u v : Tr} (hv : UnaryTop v) (he : T.Emb (tag u) (tag v)) : T.Emb u v := by
  cases he with
  | sub hm h =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact False.elim (no_tag_mark _ h)
    · obtain rfl := List.mem_singleton.mp hm; exact False.elim (no_tag_body hv h)
  | root _ _ _ f hf hh =>
    exact (binary_order f hf hh (no_fork (a := [z,z]) (by decide) hv)).2

private theorem pack_reflect {u v u' v' : Tr} (hu : UnaryTop u') (hv : UnaryTop v')
    (he : T.Emb (pack u v) (pack u' v')) : T.Emb u u' ∧ T.Emb v v' := by
  cases he with
  | sub hm h =>
    rcases List.mem_cons.mp hm with rfl | hm
    · cases h with
      | sub hm h =>
        rcases List.mem_cons.mp hm with rfl | hm
        · exact False.elim (no_tag_mark _ (child_left h))
        · obtain rfl := List.mem_singleton.mp hm; exact False.elim (no_tag_body hu (child_left h))
    · obtain rfl := List.mem_singleton.mp hm; exact False.elim (no_tag_body hv (child_left h))
  | root _ _ _ f hf hh =>
    obtain ⟨h1,h2⟩ := binary_order f hf hh (no_tag_body hv)
    exact ⟨tag_reflect hu h1,h2⟩

private theorem avoids_pack {cs : List Tr} {u v : Tr}
    (hm : ¬ T.Emb (top cs) marker) (hu : ¬ T.Emb (top cs) u) (hv : ¬ T.Emb (top cs) v) :
    ¬ T.Emb (top cs) (pack u v) := by
  intro he
  cases he with
  | sub ha h =>
    rcases List.mem_cons.mp ha with rfl | ha
    · cases h with
      | sub hb h =>
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hm h
        · obtain rfl := List.mem_singleton.mp hb; exact hu h
    · obtain rfl := List.mem_singleton.mp ha; exact hv h

/-- The two components of a descent below the ordinal square fit in the original linear size limit. -/
theorem pair_descent (P : List Tr) (hP : 2000000 ≤ P.length)
    (hinit : BadWL 1 (initial :: P))
    (hshape : ∀ s ∈ P, ∃ cs, s = top cs ∧ 2 ≤ cs.length ∧ 1 ≤ cnt 1 s) {X : ℕ} (hX : X+7 ≤ 2000000) {l : List VT}
    (hl : CtrlDescC 7 X l) (hb : ∀ u ∈ l, u.repr < q.repr*q.repr) :
    ∃ tail, BadWL 1 (initial :: tail) ∧ l.length ≤ tail.length := by
  classical
  have hfix : ω ^ q.repr = q.repr := by rw [repr_ph]; exact levelBase_eps 1 _
  have hLevel : q.repr < levelBase 3 0 := by rw [repr_ph,repr_th]; exact lb_cross (by decide) (lb_cross (by decide) (lb_pos _ _))
  have hcap : q.repr < (cap 2 0).repr := by
    rw [repr_ph]; apply phi_lt_cap ([] : List Ordinal.{0}) (by simp) (by simp)
    rw [repr_th]; exact phi_lt_cap ([] : List Ordinal.{0}) (by simp) (by simp) (cap_pos ..)
  choose a b ha hb' hqa hqb he hcost using fun i : Fin l.length =>
    split_square (NF_w0 2) hfix l[i.val] (hl.1 i.val i.isLt).1 (hb _ (List.getElem_mem i.isLt))
  let ys := List.ofFn (fun i => pack (E2 2 (a i)) (E2 2 (b i)))
  have hlow {u} (hn : NF u) (hh : u.repr < q.repr) : v2 2 (E2 2 u) < wv q := by
    rw [v2_E2 2 u hn (levOK_of_repr_lt 2 _ hn (hh.trans hLevel))]
    exact wv_strictMono_NF hn (NF_w0 2) hh
  have hys : BadWL (1+(initial :: P).length) ys := by
    constructor
    · intro i hi
      have hi' : i < l.length := by simpa [ys] using hi
      let k : Fin l.length := ⟨i,hi'⟩
      have hc := hcost k
      have h1 := size_E2_le 2 (a k)
      have h2 := size_E2_le 2 (b k)
      have hs := (hl.1 i hi').2
      have := Nat.div_le_self i 7
      change ts (a k) + ts (b k) ≤ ts l[i] at hc
      change (ys[i]).size ≤ _
      simp only [ys,List.getElem_ofFn,pack,tag,marker,T.size,T.sizeL,List.length_cons]
      dsimp only [k] at h1 h2 hc; omega
    · intro i j hj hij hh
      have hj' : j < l.length := by simpa [ys] using hj
      let I : Fin l.length := ⟨i,hij.trans hj'⟩
      let J : Fin l.length := ⟨j,hj'⟩
      simp only [ys,List.getElem_ofFn] at hh
      change T.Emb (pack (E2 2 (a I)) (E2 2 (b I))) (pack (E2 2 (a J)) (E2 2 (b J))) at hh
      obtain ⟨h1,h2⟩ := pack_reflect (unary_code (ha J) ((hqa J).trans hcap))
        (unary_code (hb' J) ((hqb J).trans hcap)) hh
      have hA := E2_reflect 2 (ha I) (ha J) ((hqa I).trans hLevel) ((hqa J).trans hLevel) h1
      have hB := E2_reflect 2 (hb' I) (hb' J) ((hqb I).trans hLevel) ((hqb J).trans hLevel) h2
      apply (hl.2 i j hij hj').not_ge
      rw [he I,he J]
      gcongr
  refine ⟨P++ys,append_badWL hinit hys ?_,by simp [ys]⟩
  intro s hs t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  rcases List.mem_cons.mp hs with rfl | hs
  · apply avoids_pack
    · intro hm; have := cnt_mono 2 hm; norm_num [initial,marker,cnt,cntL] at this
    · apply not_emb_of_v2_lt 2
      change v2 2 _ < v2 2 (cc 2 (w0 2))
      rw [v2_cc_w0 2 (by decide)]; exact hlow (ha i) (hqa i)
    · apply not_emb_of_v2_lt 2
      change v2 2 _ < v2 2 (cc 2 (w0 2))
      rw [v2_cc_w0 2 (by decide)]; exact hlow (hb' i) (hqb i)
  · obtain ⟨cs,rfl,hw,h1⟩ := hshape _ hs
    apply avoids_pack
    · intro hm; have hc := cnt_mono 1 hm; rw [show cnt 1 marker = 0 by decide] at hc; omega
    · exact no_fork hw (unary_code (ha i) ((hqa i).trans hcap))
    · exact no_fork hw (unary_code (hb' i) ((hqb i).trans hcap))

end TreeLean.GapOne.Three
