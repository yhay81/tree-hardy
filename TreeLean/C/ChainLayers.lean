import TreeLean.C.CanonicalShiftTwo
import TreeLean.C.NatResidual

/-! # The two layers below a forbidden two-colour chain

Cut at the first occurrence of the root colour. Each child there has only the
colour allowed below the cut. At a mixed chain the whole cut subtree is
monochromatic, so one ordinary tree suffices as its terminal label.
-/

namespace TreeLean.GapOne.Layers
open C OrdinaryDiagonal
abbrev Tree := T (Fin 2)
abbrev Mono := T (Fin 1)
abbrev pureName := Nm.tree (Finset.range 1) []
abbrev outer (A : Nm) := Nm.tree {0} [A]
def erase (t : Tree) : Mono := T.map (fun _ => 0) t
def edge (a b : Fin 2) : Tree := .node a [T.leaf b]

theorem edge_root {a b : Fin 2} {cs : List Tree} :
    T.Emb (edge a b) (.node a cs) ↔ ∃ c ∈ cs, T.Emb (T.leaf b) c := by
  constructor
  · intro he
    cases he with
    | sub hm h => exact ⟨_,hm,child_emb h _ _ rfl _ (by simp)⟩
    | root _ _ _ f _ hh => exact ⟨_,List.get_mem _ _,hh 0⟩
  · rintro ⟨c,hc,he⟩
    obtain ⟨i,rfl⟩ := List.get_of_mem hc
    exact .root _ _ _ (fun _ => i) (by intro x y _; apply Fin.ext; have := x.isLt; have := y.isLt; simp at *) (by intro j; obtain rfl : j = 0 := Fin.eq_zero j; exact he)

theorem restore (b : Fin 2) : ∀ t : Tree, ¬ T.Emb (T.leaf b) t →
    T.map (fun _ : Fin 1 => b.rev) (erase t) = t
  | .node d cs, h => by
    simp only [erase,T.map_node,List.map_map]
    congr 1
    · have := T.ne_root h
      exact (show ∀ b d : Fin 2, d ≠ b → b.rev = d by decide) b d this
    · conv_rhs => rw [← List.map_id cs]
      exact List.map_congr_left fun c hc => restore b c (T.ne_child h hc)
termination_by t _ => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hc; simp_wf; omega

private theorem reflect_mono {b : Fin 2} {s t : Tree} (hs : ¬ T.Emb (T.leaf b) s)
    (ht : ¬ T.Emb (T.leaf b) t) (h : le pureName (enc (erase s)) (enc (erase t))) : T.Emb s t := by
  have he := emb_map (fun _ : Fin 1 => b.rev) (emb_of_leT_enc h (erase s) (erase t) rfl rfl)
  rwa [restore b s hs,restore b t ht] at he

/-- A terminal records a forest in the same-colour case and one ordinary tree in the mixed case. -/
def label (a b : Fin 2) (cs : List Tree) : C.U :=
  if a = b then chain (cs.map fun c => enc (erase c)) else enc (erase (.node a cs))

def labelName (a b : Fin 2) := if a = b then wordN pureName else pureName

theorem label_mem (a b : Fin 2) (cs : List Tree) : mem (labelName a b) (label a b cs) := by
  unfold labelName label
  split
  · apply mem_chain
    rintro u hu
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hu
    exact mem_enc _
  · exact mem_enc _

private theorem label_reflect {a b : Fin 2} {cs ds : List Tree}
    (hs : ¬ T.Emb (edge a b) (.node a cs)) (ht : ¬ T.Emb (edge a b) (.node a ds))
    (hle : le (labelName a b) (label a b cs) (label a b ds)) : T.Emb (.node a cs) (.node a ds) := by
  unfold labelName label at hle
  split at hle
  · rename_i heq
    have hh := higI_of_le_chain pureName _ _ hle _ _ rfl rfl
    have hi := HigI.of_map (R := T.Emb) hh fun c hc d hd h =>
      reflect_mono (b := b) (fun he => hs (edge_root.2 ⟨_,hc,he⟩))
        (fun he => ht (edge_root.2 ⟨_,hd,he⟩)) h
    obtain ⟨f,hf,h⟩ := hi.toHig
    exact .root _ _ _ f hf.injective h
  · rename_i hab
    have no {cs : List Tree} (h : ¬ T.Emb (edge a b) (.node a cs)) :
        ¬ T.Emb (T.leaf b) (.node a cs) := by
      intro he
      cases he with
      | sub hc h' => exact h (edge_root.2 ⟨_,hc,h'⟩)
      | root => exact hab rfl
    exact reflect_mono (no hs) (no ht) hle

def paint (a : Fin 2) (L : List Tree → C.U) : Tree → C.U
  | .node d cs => if d = a then .node 1 [L cs]
    else .node 0 (T.leaf 0 :: cs.attach.map fun c => paint a L c.val)

termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem c.property; simp_wf; omega

theorem paint_node (a : Fin 2) (L : List Tree → C.U) (d : Fin 2) (cs : List Tree) :
    paint a L (.node d cs) = if d = a then .node 1 [L cs] else
      .node 0 (T.leaf 0 :: cs.map (paint a L)) := by simp [paint]

theorem paint_mem (a : Fin 2) (L : List Tree → C.U) (A : Nm) (hm : ∀ cs, mem A (L cs)) : ∀ t, mem (outer (A)) (paint a L t)
  | .node d cs => by
    rw [paint_node,mem_tree]; split
    · exact .fix (hm cs) rfl (by simp)
    · apply MemT.var (by simp)
      intro c hc
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
      exact paint_mem a L A hm v
termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hv; simp_wf; omega

theorem paint_reflect_of (a : Fin 2) (L : List Tree → C.U) (A : Nm) (P : Tree → Prop)
    (down : ∀ {d cs c}, P (.node d cs) → c ∈ cs → P c)
    (cut : ∀ {cs ds}, P (.node a cs) → P (.node a ds) →
      le (A) (L cs) (L ds) → T.Emb (.node a cs) (.node a ds))
    {x y : C.U} (h : LeT (leL [A]) x y) :
    ∀ s t, P s → P t →
      x = paint a L s → y = paint a L t → T.Emb s t := by
  induction h with
  | @sub x k l ds d hd _ ih =>
    rintro s ⟨e,ts⟩ hs ht hx hy
    rw [paint_node] at hy; split at hy
    · simp only [T.node.injEq,List.cons.injEq] at hy
      obtain ⟨_,_,rfl⟩ := hy; simp at hd
    · simp only [T.node.injEq,List.cons.injEq] at hy
      obtain ⟨_,_,rfl⟩ := hy
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
      exact .sub hu (ih s u hs (down ht hu) hx rfl)
  | @var l cs ds f hf _ ih =>
    rintro ⟨d,ss⟩ ⟨e,ts⟩ hs ht hx hy
    rw [paint_node] at hx hy
    split at hx <;> simp only [T.node.injEq,List.cons.injEq,Nat.zero_ne_one,false_and] at hx
    rename_i hd
    split at hy <;> simp only [T.node.injEq,List.cons.injEq,Nat.zero_ne_one,false_and] at hy
    rename_i he
    obtain rfl : d = e := fin2_eq a d e hd he
    obtain ⟨_,_,rfl⟩ := hx
    obtain ⟨_,_,rfl⟩ := hy
    refine .root _ _ _ (fun i => Fin.cast (by simp) (f (Fin.cast (by simp) i)))
      (fun i j hij => Fin.cast_injective _ (hf.injective (Fin.cast_injective _ hij))) ?_
    intro i
    exact ih (Fin.cast (by simp) i) _ _ (down hs (List.get_mem _ _))
      (down ht (List.get_mem _ _)) (by simp) (by simp)
  | @fix j l l' cs ds hlen hlabel _ _ =>
    rintro ⟨d,ss⟩ ⟨e,ts⟩ hs ht hx hy
    rw [paint_node] at hx hy
    split at hx <;> simp only [T.node.injEq,List.cons.injEq,Nat.succ_ne_zero,false_and] at hx
    rename_i hd
    split at hy <;> simp only [T.node.injEq,List.cons.injEq,Nat.succ_ne_zero,false_and] at hy
    rename_i he
    subst d e
    obtain ⟨hj,rfl,_⟩ := hx
    obtain ⟨_,rfl,_⟩ := hy
    obtain rfl : j = 0 := by omega
    exact cut hs ht hlabel

abbrev code (a b : Fin 2) := paint a (label a b)

theorem code_node (a b d : Fin 2) (cs : List Tree) :
    code a b (.node d cs) = if d = a then .node 1 [label a b cs] else .node 0 (T.leaf 0 :: cs.map (code a b)) := paint_node a (label a b) d cs

theorem code_mem (a b : Fin 2) (t : Tree) : mem (outer (labelName a b)) (code a b t) := paint_mem a (label a b) (labelName a b) (label_mem a b) t

abbrev code_reflect_of (a b : Fin 2) := paint_reflect_of a (label a b) (labelName a b)

theorem code_reflect (a b : Fin 2) {s t : Tree} (hs : ¬ T.Emb (edge a b) s)
    (ht : ¬ T.Emb (edge a b) t)
    (h : le (outer (labelName a b)) (code a b s) (code a b t)) : T.Emb s t :=
  code_reflect_of a b (fun u => ¬ T.Emb (edge a b) u) (fun ht hc he => ht (.sub hc he)) (fun hs ht => label_reflect hs ht)
    h s t hs ht rfl rfl

theorem forest_size {L : Type} (xs : List (T L)) :
    xs.length ≤ T.sizeL xs ∧ ∀ x ∈ xs, x.size ≤ T.sizeL xs := by
  induction xs with
  | nil => simp [T.sizeL]
  | cons x xs ih =>
    have := T.size_pos x
    simp only [T.sizeL,List.length_cons,List.mem_cons,forall_eq_or_imp]
    exact ⟨by omega, by omega, fun y hy => by have := ih.2 y hy; omega⟩

theorem code_size (a b : Fin 2) : ∀ t, (code a b t).size ≤ 4*t.size
  | .node d cs => by
    rw [code_node]; split
    · unfold label; split
      · rw [T.size,T.sizeL,T.sizeL,NatRes.size_chain]
        have aux (l : List Tree) : ((l.map (fun c => enc (erase c))).map fun u => u.size+1).sum ≤ 3*T.sizeL l := by
          induction l with
          | nil => simp [T.sizeL]
          | cons c cs ih =>
            have := T.size_pos c
            simp only [List.map_cons,List.sum_cons,OneLabel.size_enc,erase,size_map,T.sizeL] at ih ⊢; omega
        have := aux cs; rw [T.size]; omega
      · simp only [T.size,T.sizeL,OneLabel.size_enc,erase,size_map]; simp [T.size]; omega
    · have aux (l : List Tree) (hl : ∀ c ∈ l, (code a b c).size ≤ 4*c.size) :
          T.sizeL (l.map (code a b)) ≤ 4*T.sizeL l := by
        induction l with
        | nil => simp [T.sizeL]
        | cons c cs ih =>
          have := hl c (by simp)
          have := ih (fun u hu => hl u (by simp [hu]))
          simp only [List.map_cons,T.sizeL]; omega
      have := aux cs fun c hc => code_size a b c
      simp only [T.size,T.leaf,T.sizeL]; omega
termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hc; simp_wf; omega

theorem paint_size (a : Fin 2) (L : List Tree → C.U)
    (small : ∀ cs, (L cs).size+1 ≤ 16*(T.node a cs).size) : ∀ t, (paint a L t).size ≤ 16*t.size
  | .node d cs => by
    rw [paint_node]; split
    · have := small cs; simp [T.size,T.sizeL] at this ⊢; omega
    · have aux (l : List Tree) (hl : ∀ c ∈ l, (paint a L c).size ≤ 16*c.size) :
          T.sizeL (l.map (paint a L)) ≤ 16*T.sizeL l := by
        induction l with
        | nil => simp [T.sizeL]
        | cons c cs ih =>
          have := hl c (by simp)
          have := ih (fun u hu => hl u (by simp [hu]))
          simp only [List.map_cons,T.sizeL]; omega
      have := aux cs fun c hc => paint_size a L small c
      simp only [T.size,T.leaf,T.sizeL]; omega
termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hc; simp_wf; omega

end TreeLean.GapOne.Layers
