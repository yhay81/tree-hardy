import TreeLean.Proof.PublishedHardyEndpoint

/-! Countable iterations in Definition 6.2(5) with an arbitrary high-order
polynomial prefix, successor coefficient and countable correction. -/

namespace TreeLean.FDW.Codes
open Ordinal Theta OrdinaryDiagonal
noncomputable section

/-- In the parent, c+1 is the coefficient at the distinguished position d+1.
Digits to its right in the positive-power part are zero. The final digit b
can be nonzero, as it can be removed by the published check operation. -/
def parent (q d : ℕ) (P : List VT) (c b : VT) := VT.phi q (P++c::List.replicate d VT.zero) b

/-- The raw substitution replaces one copy of Ω^(d+1) with Ω^d u.
The argument c is already the predecessor of the parent's coefficient. -/
def plug (q : ℕ) (P : List VT) (c u : VT) : ℕ → VT
  | 0 => .phi q (P++[c]) u
  | d+1 => .phi q (P++c::u::List.replicate d VT.zero) .zero

def block (q d : ℕ) (P : List VT) (c seed : VT) (i : ℕ) :=
  (fun u => plug q P c u d)^[i] seed

private theorem list_append_size (P R : List VT) :
    sizeOf (P++R)+1 = sizeOf P+sizeOf R := by
  induction P with
  | nil => simp; omega
  | cons a P ih => simp only [List.cons_append,List.cons.sizeOf_spec]; omega

private theorem plug_size (q d : ℕ) (P : List VT) (c u : VT) :
    sizeOf (plug q P c u d) ≤ sizeOf (plug q P c .zero d)+sizeOf u := by
  cases d with
  | zero => simp only [plug,VT.phi.sizeOf_spec]; omega
  | succ d =>
    have h1 := list_append_size P (c::u::List.replicate d VT.zero)
    have h2 := list_append_size P (c::VT.zero::List.replicate d VT.zero)
    simp only [plug,VT.phi.sizeOf_spec,List.cons.sizeOf_spec] at *; omega

/-- The whole raw-bracket iteration is linear in its iteration count, even
with a nonempty prefix and a nonzero initial correction. -/
theorem block_size (q d : ℕ) (P : List VT) (c seed : VT) (i : ℕ) :
    sizeOf (block q d P c seed i) ≤ sizeOf seed+i*sizeOf (plug q P c .zero d) := by
  induction i with
  | zero => simp [block]
  | succ i ih =>
    rw [block,Function.iterate_succ_apply',Nat.succ_mul]
    exact (plug_size ..).trans (by change _ + sizeOf (block q d P c seed i) ≤ _; omega)

private theorem plug_below {q d : ℕ} {P : List VT} {c c' b u : VT}
    (hc : raw c' < raw c) (hu : raw u < raw (parent q d P c b)) :
    raw (plug q P c' u d) < raw (parent q d P c b) := by
  let p := parent q d P c b
  have hcoef : raw c < raw p := coefficient_lt (by simp : c ∈ (P++c::List.replicate d VT.zero)++[b])
  have hpos : 0 < raw c := zero_le.trans_lt hc
  have hbig : big ≤ arg q (P++c::List.replicate d VT.zero) b := by
    have hdig : dig big (d+1) (pack (((c::List.replicate d VT.zero)++[b]).map raw)) = raw c := by
      simp only [List.cons_append,List.map_cons,pack,List.length_map,List.length_append,
        List.length_replicate,List.length_singleton]
      apply dig_top goodOmega_omegaOne ((raw_below _).trans top_lt_big)
      simpa only [List.length_map,List.length_append,List.length_replicate,List.length_singleton] using
        pack_bound (l := ((List.replicate d VT.zero++[b]).map raw)) small
    have hlo : big^(d+1) ≤ pack (((c::List.replicate d VT.zero)++[b]).map raw) := by
      by_contra! h; exact hpos.ne' (hdig.symm.trans (dig_eq_zero_of_lt goodOmega_omegaOne h))
    have pre (l z : List Ordinal.{0}) : pack z ≤ pack (l++z) := by
      induction l with
      | nil => simp
      | cons a l ih => exact ih.trans le_add_self
    have hd : big ≤ big^(d+1) := by
      simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (show 1 ≤ d+1 by omega)
    apply (hd.trans (hlo.trans (pre (P.map raw) _))).trans
    unfold arg
    simp only [List.append_assoc,List.map_append,List.cons_append,List.map_cons]
    exact le_add_self
  have he := high_candidate_epsilon hbig (raw_candidate q (P++c::List.replicate d VT.zero) b)
  have hP (z) (hz : z ∈ P) : raw z < raw p :=
    coefficient_lt (List.mem_append_left _ (List.mem_append_left _ hz))
  have hzero : (0 : Ordinal.{0}) < raw p := eps_pos he
  have htail {l r : List VT} (hl : l.length = r.length) :
      pack ((P++c'::l).map raw) < pack ((P++c::r).map raw) := by
    simp only [List.map_append,List.map_cons]
    apply pack_prefix _ _ _ _ _ hc (by simp [hl]) small
  cases d with
  | zero =>
    rw [plug,parent,raw_phi,raw_phi]
    refine (collapse_lt_iff ?_ (below q small).le).2 ?_
    · apply (add_lt_add_iff_left _).2
      simpa only [List.append_assoc,List.replicate_zero,List.cons_append,List.nil_append] using
        (htail (l := [u]) (r := [b]) rfl)
    change affordable _ (collapse (arg q (P++c::List.replicate 0 VT.zero) b))
    rw [← raw_phi]
    apply affordable_poly _ _ he (raw_candidate ..).1.le
    intro v hv; obtain ⟨z,hz,rfl⟩ := List.mem_map.1 hv
    simp only [List.mem_append,List.mem_singleton] at hz
    rcases hz with (hz|rfl)|rfl
    · exact hP _ hz
    · exact hc.trans hcoef
    · exact hu
  | succ d =>
    rw [plug,parent,raw_phi,raw_phi]
    refine (collapse_lt_iff ?_ (below q small).le).2 ?_
    · apply (add_lt_add_iff_left _).2
      simpa only [List.append_assoc,List.cons_append,List.replicate_succ] using
        (htail (l := u::(List.replicate d VT.zero++[VT.zero])) (r := List.replicate (d+1) VT.zero++[b]) (by simp))
    change affordable _ (collapse (arg q (P++c::List.replicate (d+1) VT.zero) b))
    rw [← raw_phi]
    apply affordable_poly _ _ he (raw_candidate ..).1.le
    intro v hv; obtain ⟨z,hz,rfl⟩ := List.mem_map.1 hv
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with (hz|rfl|rfl|hz)|rfl
    · exact hP _ hz
    · exact hc.trans hcoef
    · exact hu
    · obtain rfl := List.eq_of_mem_replicate hz; rw [show raw VT.zero = 0 by rw [raw]]; exact hzero
    · rw [show raw VT.zero = 0 by rw [raw]]; exact hzero

theorem block_below {q d : ℕ} {P : List VT} {c c' b seed : VT} (hc : raw c' < raw c)
    (hs : raw seed < raw (parent q d P c b)) (i : ℕ) :
    raw (block q d P c' seed i) < raw (parent q d P c b) := by
  induction i with
  | zero => exact hs
  | succ i ih => rw [block,Function.iterate_succ_apply']; exact plug_below hc ih

theorem block_increasing (q d : ℕ) (P : List VT) (c seed : VT) (i : ℕ) :
    raw (block q d P c seed i) < raw (block q d P c seed (i+1)) := by
  simp only [block,Function.iterate_succ_apply']
  cases d <;> apply coefficient_lt <;> simp

theorem block_normal {q d : ℕ} {P : List VT} {c seed : VT} (hP : ∀ x ∈ P, Normal x)
    (hc : Normal c) (hs : Normal seed) (i : ℕ) : Normal (block q d P c seed i) := by
  induction i with
  | zero => exact hs
  | succ i ih =>
    rw [block,Function.iterate_succ_apply']
    cases d with
    | zero =>
      rw [plug,Normal]
      exact ⟨fun x hx => by
        rcases List.mem_append.1 hx with h | h
        · exact hP _ h
        · exact List.mem_singleton.1 h ▸ hc,ih⟩
    | succ d =>
      rw [plug,Normal]
      refine ⟨fun x hx => ?_,by rw [Normal]; trivial⟩
      rcases List.mem_append.1 hx with h | h
      · exact hP _ h
      · rcases List.mem_cons.1 h with rfl | h
        · exact hc
        · rcases List.mem_cons.1 h with rfl | h
          · exact ih
          · obtain rfl := List.eq_of_mem_replicate h; rw [Normal]; trivial

end
end TreeLean.FDW.Codes
