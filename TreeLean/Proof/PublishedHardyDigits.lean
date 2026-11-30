import TreeLean.Proof.PublishedHardyConstruction

/-! Uniqueness of the positional data used by the collapse rule, allowing
arbitrary leading zero digits in normal names. -/

namespace TreeLean.FDW.Codes
open Ordinal Order Theta OrdinaryDiagonal
noncomputable section

def Padded (A B : List Ordinal.{0}) : Prop :=
  ∃ i j : ℕ, List.replicate i 0 ++ A = List.replicate j 0 ++ B

private theorem pack_pad (n : ℕ) (l : List Ordinal.{0}) : pack (List.replicate n 0 ++ l) = pack l := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [List.replicate_succ,List.cons_append,pack,mul_zero,zero_add] using ih

theorem Padded.pack_suffix {A B} (h : Padded A B) (S : List Ordinal.{0}) : pack (A++S) = pack (B++S) := by
  obtain ⟨i,j,e⟩ := h
  simpa only [List.append_assoc,pack_pad] using congrArg (fun l => pack (l++S)) e

theorem Padded.poly {A B} (h : Padded A B) (q : ℕ) (S : List Ordinal.{0}) (g : Ordinal.{0}) :
    polyValue q (A++S) g = polyValue q (B++S) g := by
  simp only [polyValue,List.append_assoc,h.pack_suffix]

private theorem pack_inj {l r : List Ordinal.{0}} (hl : l.length = r.length)
    (hs : ∀ v ∈ l, v < big) (ht : ∀ v ∈ r, v < big) (he : pack l = pack r) : l = r := by
  induction l generalizing r with
  | nil => simpa using hl.symm
  | cons a l ih =>
    cases r with
    | nil => simp at hl
    | cons b r =>
      have hn := Nat.succ.inj hl
      have hs' := fun v hv => hs v (List.mem_cons_of_mem _ hv)
      have ht' := fun v hv => ht v (List.mem_cons_of_mem _ hv)
      rcases lt_trichotomy a b with hh | rfl | hh
      · exact ((pack_prefix [] l r a b hh hn hs').ne he).elim
      · simp only [pack,hn,add_right_inj] at he
        rw [ih hn hs' ht' he]
      · exact ((pack_prefix [] r l b a hh hn.symm ht').ne he.symm).elim

theorem arg_unique {q k A B g f} (he : arg q A g = arg k B f) :
    q=k ∧ Padded (A.map raw) (B.map raw) ∧ raw g=raw f := by
  have less {m n : ℕ} (U V : List VT) (v w : VT) (h : m<n) : arg m U v < arg n V w :=
    (W_mul_add_lt ((pack_bound small).trans (pow_lt_W goodOmega_omegaOne _)) h).trans_le le_self_add
  obtain rfl : q=k := by
    rcases lt_trichotomy q k with h|e|h
    · exact ((less A B g f h).ne he).elim
    · exact e
    · exact ((less B A f g h).ne he.symm).elim
  refine ⟨rfl,?_⟩
  simp only [arg,add_right_inj] at he
  let U := List.replicate B.length 0 ++ (A++[g]).map raw
  let V := List.replicate A.length 0 ++ (B++[f]).map raw
  have bounded (n : ℕ) (t : List VT) : ∀ v ∈ List.replicate n 0 ++ t.map raw, v < big := by
    intro v hv
    rcases List.mem_append.1 hv with hz | hm
    · obtain rfl := (List.mem_replicate.1 hz).2
      exact Omega_pos goodOmega_omegaOne
    · exact small v hm
  have hh : U = V := pack_inj (by simp [U,V]; omega) (bounded B.length (A++[g])) (bounded A.length (B++[f])) (by simpa [U,V,pack_pad] using he)
  have eq : (List.replicate B.length 0 ++ A.map raw) ++ [raw g] =
      (List.replicate A.length 0 ++ B.map raw) ++ [raw f] := by simpa [U,V,List.append_assoc] using hh
  have last := congrArg List.getLast? eq
  have ev : raw g=raw f := by simpa using last
  rw [ev] at eq
  exact ⟨⟨_,_,List.append_cancel_right eq⟩,ev⟩

theorem Padded.empty_digit {d P c e} (h : Padded (List.replicate d 0) (P++c::List.replicate e 0)) : c=0 := by
  obtain ⟨i,j,he⟩ := h
  have hm : c ∈ List.replicate i 0 ++ List.replicate d 0 := by rw [he]; simp
  rw [List.replicate_append_replicate] at hm
  exact (List.mem_replicate.1 hm).2

private theorem zero_run {d e : ℕ} {P Q : List Ordinal.{0}} {a b : Ordinal.{0}} (ha : a≠0) (hb : b≠0)
    (h : List.replicate d 0 ++ a::P = List.replicate e 0 ++ b::Q) : d=e ∧ a=b ∧ P=Q := by
  induction d generalizing e with
  | zero => cases e <;> simp_all [List.replicate_succ]
  | succ d ih =>
    cases e with
    | zero => simp_all [List.replicate_succ]
    | succ e =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at h
      obtain ⟨rfl,rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl,rfl⟩

theorem Padded.digit_unique {d e P Q a b} (h : Padded (P++a::List.replicate d 0) (Q++b::List.replicate e 0))
    (ha : a≠0) (hb : b≠0) : d=e ∧ a=b ∧ Padded P Q := by
  obtain ⟨i,j,h⟩ := h
  have hr := congrArg List.reverse h
  simp only [List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc,List.cons_append,List.nil_append] at hr
  obtain ⟨h1,h2,h3⟩ := zero_run ha hb hr
  refine ⟨h1,h2,i,j,?_⟩
  simpa using congrArg List.reverse h3

end
end TreeLean.FDW.Codes
