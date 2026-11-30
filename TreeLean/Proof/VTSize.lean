import TreeLean.Proof.VTFacts
import TreeLean.Spec.FinVeblenNF

/-!
# M4b: sizes along fundamental sequences

The measure `ts` (each Veblen term costs `(arity + 2) · (1 + sizes of its arguments)`) bounds the
size of the code (`sizeL_cl_le`), drops by at least two at successors (`ts_succ`), and grows at
most exponentially along limits: `ts (t[n]) ≤ 2^((n+2)(ts t + 1))` (`ts_inr`). The point is
that the argument `β` and its replacement `β[n]` carry the same weight `μ = arity + 2`, so
nested limits compose (`Gs_nest`), and the iteration `X ↦ φ(s, β', X, z)` multiplies by at
most `μ + 1` per step.
-/

open Ordinal

namespace TreeLean

open VT

/-- The growth bound. -/
def Gs (x n : ℕ) : ℕ := 2 ^ ((n + 2) * (x + 1))

/-! ## Arithmetic of the bound -/

theorem Gs_mono {x y : ℕ} (h : x ≤ y) (n : ℕ) : Gs x n ≤ Gs y n :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))

theorem one_le_Gs (x n : ℕ) : 1 ≤ Gs x n := Nat.one_le_two_pow

theorem Gs_mul {c : ℕ} (b d n : ℕ) (h : c ≤ 4 ^ d) : c * Gs b n ≤ Gs (b + d) n := by
  have e : Gs (b + d) n = Gs b n * 2 ^ ((n + 2) * d) := by
    unfold Gs; rw [← pow_add]; congr 1; ring
  rw [e, mul_comm]
  apply Nat.mul_le_mul_left
  calc c ≤ 4 ^ d := h
    _ = 2 ^ (2 * d) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ ((n + 2) * d) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))

theorem le_four_pow (d : ℕ) : 2 * d + 1 ≤ 4 ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ]; omega

theorem Gs_add (A y n : ℕ) : A + Gs y n ≤ Gs (y + A) n := by
  have h1 := Gs_mul (c := A + 1) y A n (by have := le_four_pow A; omega)
  have h2 := one_le_Gs y n
  nlinarith

theorem Gs_nest {A μ : ℕ} (y n : ℕ) (hμ1 : 1 ≤ μ) (hμ : μ ≤ A) :
    A + μ * Gs y n ≤ Gs (A + μ * y) n := by
  have h1 := Gs_mul (c := A + μ) y A n (by have := le_four_pow A; omega)
  have h2 := one_le_Gs y n
  have h3 : Gs (y + A) n ≤ Gs (A + μ * y) n := Gs_mono (by nlinarith) n
  nlinarith

theorem pow_le_Gs (x n : ℕ) : x ^ (n + 1) ≤ Gs x n := by
  calc x ^ (n + 1) ≤ (2 ^ x) ^ (n + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (x * (n + 1)) := by rw [← pow_mul]
    _ ≤ Gs x n := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem lin_le_Gs {x : ℕ} (n : ℕ) (hx : 2 ≤ x) : (n + 3) * (3 * x + 3) ≤ Gs x n := by
  have h1 : n + 3 ≤ 2 ^ (n + 2) := by
    have := Nat.lt_two_pow_self (n := n + 2); omega
  have h2 : 3 * x + 3 ≤ 2 ^ (x + 2) := by
    have := Nat.lt_two_pow_self (n := x)
    rw [pow_add]; omega
  calc (n + 3) * (3 * x + 3) ≤ 2 ^ (n + 2) * 2 ^ (x + 2) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (n + 2 + (x + 2)) := (pow_add 2 (n + 2) (x + 2)).symm
    _ ≤ Gs x n := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-! ## The measure -/

theorem ts_add (p r : VT) : ts (VT.add p r) = ts p + ts r := by rw [ts]

theorem ts_phi (ℓ : ℕ) (args : List VT) (γ : VT) :
    ts (VT.phi ℓ args γ) = (args.length + 2) * (1 + ℓ + (args.map ts).sum + ts γ) := by rw [ts]

theorem ts_of_isZ : ∀ t : VT, t.isZ = true → ts t = 0
  | VT.zero, _ => by rw [ts]
  | VT.add p r, h => by
    simp only [isZ, Bool.and_eq_true] at h
    rw [ts_add, ts_of_isZ p h.1, ts_of_isZ r h.2]
  | VT.phi _ _ _, h => by simp [isZ] at h

theorem two_le_ts : ∀ t : VT, t.isZ = false → 2 ≤ ts t
  | VT.zero, h => by simp [isZ] at h
  | VT.add p r, h => by
    rw [ts_add]
    simp only [isZ, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · have := two_le_ts p h; omega
    · have := two_le_ts r h; omega
  | VT.phi _ args γ, _ => by rw [ts_phi]; nlinarith

theorem sum_ts_zeros : ∀ {z : List VT}, (∀ x ∈ z, x.isZ = true) → (z.map ts).sum = 0
  | [], _ => rfl
  | a :: z, hz => by
    rw [List.map_cons, List.sum_cons, ts_of_isZ a (hz a (by simp)),
      sum_ts_zeros (fun x hx => hz x (List.mem_cons_of_mem _ hx))]

theorem sum_map_le {α : Type} {f g : α → ℕ} : ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | a :: l, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (sum_map_le (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem ts_phi_split (ℓ : ℕ) (s : List VT) (β : VT) {z : List VT} (hz : ∀ x ∈ z, x.isZ = true)
    (γ : VT) : ts (VT.phi ℓ (s ++ β :: z) γ) =
      (s.length + z.length + 3) * (1 + (ℓ + (s.map ts).sum) + ts β + ts γ) := by
  rw [ts_phi, List.map_append, List.sum_append, List.map_cons, List.sum_cons, sum_ts_zeros hz]
  simp only [List.length_append, List.length_cons]
  ring

theorem ts_stepT (ℓ : ℕ) (s : List VT) (β' : VT) (m : ℕ) (X : VT) :
    ts (stepT ℓ s β' m X) = (s.length + m + 3) * (1 + (ℓ + (s.map ts).sum) + ts β' + ts X) := by
  rcases m with _ | m
  · rw [stepT, ts_phi]
    simp only [List.length_append, List.length_singleton, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  · rw [stepT, ts_phi]
    have hz := sum_ts_zeros (z := List.replicate m VT.zero) (fun x hx => by
      rw [List.eq_of_mem_replicate hx]; rfl)
    simp only [List.length_append, List.length_cons, List.length_replicate, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, hz]
    rw [show ts VT.zero = 0 by rw [ts]]
    ring

theorem ts_rep (p : VT) : ∀ k, ts (VT.rep p k) = k * ts p
  | 0 => by rw [VT.rep, ts]; ring
  | k + 1 => by rw [VT.rep, ts_add, ts_rep p k]; ring

theorem ts_one : ts VT.one = 2 := by simp [VT.one, ts_phi, ts]

theorem ts_succ_eq (x : VT) : ts (VT.succ x) = ts x + 2 := by rw [VT.succ, ts_add, ts_one]

/-! ## Successors -/

theorem ts_succ : ∀ t t' : VT, vfs t = .inl (some t') → ts t' + 2 ≤ ts t := by
  intro t
  induction t using VT.ind with
  | hz => intro t' h; rw [vfs_zero] at h; simp at h
  | ha p r ihp ihr =>
    intro t' h
    rw [vfs_add] at h
    rcases hr : vfs r with (_ | r') | f <;> rw [hr] at h <;> simp only [vfsAdd] at h
    · have := ihp t' h; rw [ts_add]; omega
    · simp only [Sum.inl.injEq, Option.some.injEq] at h
      subst h
      have := ihr r' hr; rw [ts_add, ts_add]; omega
    · simp at h
  | hp ℓ args γ iha ihγ =>
    intro t' h
    rw [vfs_phi] at h
    rcases hs : splitLast args with _ | ⟨s, β, m⟩ <;> rw [hs] at h <;> simp only [Option.map] at h
    · rcases ℓ with _ | ℓ <;> rcases hFγ : vfs γ with (_ | γ') | g <;> simp [vfsPhi, hFγ] at h
      subst h
      rw [ts_phi, show ts VT.zero = 0 by rw [ts]]; nlinarith
    · rcases hFγ : vfs γ with (_ | γ') | g <;> rcases hFβ : vfs β with (_ | β') | f <;>
        simp [vfsPhi, hFγ, hFβ] at h

/-! ## Code sizes -/

theorem sizeL_flatten {L : Type} : ∀ Cs : List (List (T L)),
    T.sizeL Cs.flatten = (Cs.map T.sizeL).sum
  | [] => rfl
  | C :: Cs => by rw [List.flatten_cons, sizeL_append, sizeL_flatten Cs, List.map_cons,
      List.sum_cons]

theorem sizeL_pnodes (K : ℕ) : ∀ (acc : List (T (Fin (K + 2)))) (Cs : List (List (T (Fin (K + 2))))),
    T.sizeL (pnodes K acc Cs) ≤ Cs.length * (1 + T.sizeL acc + T.sizeL Cs.flatten)
  | _, [] => by simp [pnodes, T.sizeL]
  | acc, C :: rest => by
    have ih := sizeL_pnodes K (acc ++ C) rest
    rw [sizeL_append] at ih
    have e1 : T.sizeL (pnodes K acc (C :: rest)) =
        1 + (T.sizeL acc + T.sizeL C) + T.sizeL (pnodes K (acc ++ C) rest) := by
      rw [pnodes, T.sizeL, T.size, sizeL_append]
    have e2 : T.sizeL (C :: rest).flatten = T.sizeL C + T.sizeL rest.flatten := by
      rw [List.flatten_cons, sizeL_append]
    rw [e1, e2, List.length_cons]
    nlinarith

theorem sizeL_cl_le (K : ℕ) : ∀ t : VT, T.sizeL (cl K t) ≤ ts t := by
  intro t
  induction t using VT.ind with
  | hz => rw [cl_zero]; exact Nat.zero_le _
  | ha p r ihp ihr => rw [cl_add, sizeL_append, ts_add]; omega
  | hp ℓ args γ iha ihγ =>
    have hsum : T.sizeL (args.map (cl K)).flatten ≤ (args.map ts).sum := by
      rw [sizeL_flatten, List.map_map]
      exact sum_map_le (fun a ha => iha a ha)
    rw [cl_phi, ts_phi]
    split_ifs
    · simp only [T.sizeL, T.size]
      nlinarith
    · have hp := sizeL_pnodes K [] (args.map (cl K))
      simp only [T.sizeL, T.size, sizeL_append, List.length_map] at hp ⊢
      nlinarith

/-! ## Growth along limits -/

theorem four_sq_le (d : ℕ) : 4 * d ^ 2 ≤ 4 ^ d := by
  rcases d with _ | d
  · simp
  · induction d with
    | zero => norm_num
    | succ d ih =>
      rw [pow_succ 4 (d + 1)]
      have : 8 * (d + 1) + 4 ≤ 3 * 4 ^ (d + 1) := by
        have := le_four_pow (d + 1); nlinarith
      nlinarith

theorem iter_bound (step : VT → VT) (x μ : ℕ) (hstep : ∀ X, ts (step X) ≤ x + μ * ts X)
    {X₀ : VT} (h₀ : ts X₀ ≤ x) : ∀ j, ts (step^[j] X₀) ≤ x * (μ + 1) ^ j
  | 0 => by simpa using h₀
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := iter_bound step x μ hstep h₀ j
    have h1 : x ≤ x * (μ + 1) ^ j := Nat.le_mul_of_pos_right _ (by positivity)
    calc ts (step (step^[j] X₀)) ≤ x + μ * (x * (μ + 1) ^ j) :=
          (hstep _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _)
      _ ≤ x * (μ + 1) ^ (j + 1) := by rw [pow_succ]; nlinarith

theorem ts_inr : ∀ (t : VT) (f : ℕ → VT), vfs t = .inr f → ∀ n, ts (f n) ≤ Gs (ts t) n := by
  intro t
  induction t using VT.ind with
  | hz => intro f h; rw [vfs_zero] at h; simp at h
  | ha p r ihp ihr =>
    intro f h n
    rw [vfs_add] at h
    rcases hr : vfs r with (_ | r') | g <;> rw [hr] at h <;> simp only [vfsAdd] at h
    · rw [ts_add, ts_of_isZ r (vfs_none r hr), Nat.add_zero]; exact ihp f h n
    · simp at h
    · simp only [Sum.inr.injEq] at h
      subst h
      rw [ts_add, ts_add]
      have h1 := ihr g hr n
      have h2 := Gs_add (ts p) (ts r) n
      rw [Nat.add_comm (ts r)] at h2
      omega
  | hp ℓ args γ iha ihγ =>
    intro f h n
    rw [vfs_phi] at h
    have hx2 : 2 ≤ ts (VT.phi ℓ args γ) := by rw [ts_phi]; nlinarith
    rcases hs : splitLast args with _ | ⟨s, β, m⟩ <;> rw [hs] at h <;> simp only [Option.map] at h
    · ------------------------------------------------ all arguments zero
      have hall := splitLast_none hs
      have hx : ts (VT.phi ℓ args γ) = (args.length + 2) * (1 + ℓ + ts γ) := by
        rw [ts_phi, sum_ts_zeros hall]; ring
      have hxγ : 2 * (1 + ℓ + ts γ) ≤ ts (VT.phi ℓ args γ) := by rw [hx]; nlinarith
      set x := ts (VT.phi ℓ args γ)
      have hz0 : ∀ n, ((List.replicate n VT.zero).map ts).sum = 0 := fun n =>
        sum_ts_zeros (fun x hx => by rw [List.eq_of_mem_replicate hx]; rfl)
      have hts0 : ts VT.zero = 0 := by rw [ts]
      rcases ℓ with _ | ℓ <;> rcases hFγ : vfs γ with (_ | γ') | g <;>
        simp [vfsPhi, hFγ] at h <;> subst h
      · have hγ' := ts_succ γ γ' hFγ
        rw [ts_rep, ts_phi]
        simp only [List.length_nil, List.map_nil, List.sum_nil]
        calc _ ≤ (n + 3) * (3 * x + 3) := by nlinarith
          _ ≤ Gs x n := lin_le_Gs n hx2
      · rw [ts_phi]
        simp only [List.length_nil, List.map_nil, List.sum_nil]
        have := ihγ g hFγ n
        calc _ = 2 + 2 * ts (g n) := by ring
          _ ≤ 2 + 2 * Gs (ts γ) n := by omega
          _ ≤ Gs (2 + 2 * ts γ) n := Gs_nest _ n (by omega) le_rfl
          _ ≤ Gs x n := Gs_mono (by omega) n
      · rw [ts_phi]
        simp only [List.length_cons, List.length_replicate, List.map_cons, List.sum_cons, ts_one,
          hz0, hts0]
        calc _ ≤ (n + 3) * (3 * x + 3) := by nlinarith
          _ ≤ Gs x n := lin_le_Gs n hx2
      · have hγ' := ts_succ γ γ' hFγ
        rw [ts_phi]
        simp only [List.length_cons, List.length_replicate, List.map_cons, List.sum_cons,
          ts_succ_eq, hz0, hts0]
        rw [ts_phi]
        simp only [List.length_nil, List.map_nil, List.sum_nil]
        calc _ ≤ (n + 3) * (3 * x + 3) := by nlinarith
          _ ≤ Gs x n := lin_le_Gs n hx2
      · rw [ts_phi]
        simp only [List.length_nil, List.map_nil, List.sum_nil]
        have := ihγ g hFγ n
        calc _ = 2 * (ℓ + 2) + 2 * ts (g n) := by ring
          _ ≤ 2 * (ℓ + 2) + 2 * Gs (ts γ) n := by omega
          _ ≤ Gs (2 * (ℓ + 2) + 2 * ts γ) n := Gs_nest _ n (by omega) (by omega)
          _ ≤ Gs x n := Gs_mono (by omega) n
    · ------------------------------------------------ a last nonzero argument `β`
      obtain ⟨z, rfl, hzm, hz, hβ⟩ := splitLast_some hs
      subst hzm
      have hmem : β ∈ s ++ β :: z := by simp
      have ihβ := iha β hmem
      have hb2 := two_le_ts β hβ
      obtain ⟨μ, hμ⟩ : ∃ μ, μ = s.length + z.length + 3 := ⟨_, rfl⟩
      obtain ⟨σs, hσs⟩ : ∃ σs, σs = ℓ + (s.map ts).sum := ⟨_, rfl⟩
      have hμ3 : 3 ≤ μ := by omega
      have hx := ts_phi_split ℓ s β hz γ
      rw [← hμ, ← hσs] at hx
      set x := ts (VT.phi ℓ (s ++ β :: z) γ)
      have hstepT : ∀ β'' X, ts (stepT ℓ s β'' z.length X) = μ * (1 + σs + ts β'' + ts X) :=
        fun β'' X => by rw [ts_stepT, hμ, hσs]
      have hphi : ∀ γ'', ts (VT.phi ℓ (s ++ β :: z) γ'') = μ * (1 + σs + ts β + ts γ'') :=
        fun γ'' => by rw [ts_phi_split ℓ s β hz γ'', hμ, hσs]
      have hxe : x = μ + μ * σs + μ * ts β + μ * ts γ := by rw [hx]; ring
      have hμb : 3 * μ ≤ μ * (ts β + 1) := by
        have := Nat.mul_le_mul_left μ (show 3 ≤ ts β + 1 by omega); linarith
      have hμx : μ + 1 ≤ x := by
        have : μ * (ts β + 1) = μ * ts β + μ := by ring
        nlinarith
      have hlim : ∀ g : ℕ → VT, vfs γ = .inr g → ts (VT.phi ℓ (s ++ β :: z) (g n)) ≤ Gs x n := by
        intro g hFγ
        rw [hphi (g n)]
        have hgn := Nat.mul_le_mul_left μ (ihγ g hFγ n)
        have hA : μ ≤ μ * (1 + σs + ts β) := Nat.le_mul_of_pos_right _ (by omega)
        calc μ * (1 + σs + ts β + ts (g n)) = μ * (1 + σs + ts β) + μ * ts (g n) := by ring
          _ ≤ μ * (1 + σs + ts β) + μ * Gs (ts γ) n := Nat.add_le_add_left hgn _
          _ ≤ Gs (μ * (1 + σs + ts β) + μ * ts γ) n := Gs_nest _ n (by omega) hA
          _ = Gs x n := by congr 1; rw [hx]; ring
      -- one step of the iteration, for a predecessor `β'`
      have hstep : ∀ β' : VT, ts β' + 2 ≤ ts β → ∀ X, ts (stepT ℓ s β' z.length X) ≤ x + μ * ts X := by
        intro β' hβ' X
        rw [hstepT]
        have := Nat.mul_le_mul_left μ (show ts β' ≤ ts β by omega)
        have e : μ * (1 + σs + ts β' + ts X) = μ + μ * σs + μ * ts β' + μ * ts X := by ring
        rw [e, hxe]
        have : 0 ≤ μ * ts γ := Nat.zero_le _
        linarith
      have hfinish : ∀ X₀ : VT, ts X₀ ≤ x → ∀ β' : VT, ts β' + 2 ≤ ts β →
          ts ((stepT ℓ s β' z.length)^[n] X₀) ≤ Gs x n := by
        intro X₀ h0 β' hβ'
        calc ts ((stepT ℓ s β' z.length)^[n] X₀) ≤ x * (μ + 1) ^ n :=
              iter_bound _ x μ (hstep β' hβ') h0 n
          _ ≤ x * x ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hμx _)
          _ = x ^ (n + 1) := by ring
          _ ≤ Gs x n := pow_le_Gs x n
      -- the start `φ(…, γ') + 1` of the iteration when `γ = γ' + 1`
      have hstart : ∀ γ' : VT, ts γ' + 2 ≤ ts γ → ts (VT.succ (VT.phi ℓ (s ++ β :: z) γ')) ≤ x := by
        intro γ' hγ'
        rw [ts_succ_eq, hphi]
        have := Nat.mul_le_mul_left μ hγ'
        have e : μ * (1 + σs + ts β + ts γ') + 2 = μ + μ * σs + μ * ts β + μ * ts γ' + 2 := by ring
        rw [e, hxe]
        nlinarith
      rcases hFγ : vfs γ with (_ | γ') | g <;> rcases hFβ : vfs β with (_ | β') | f' <;>
        simp [vfsPhi, hFγ, hFβ] at h <;> subst h
      · -- `γ = 0`, `β = β' + 1`: iterate from `0`
        exact hfinish VT.zero (by rw [ts]; omega) β' (ts_succ β β' hFβ)
      · -- `γ = 0`, `β` limit
        have hγ0 : ts γ = 0 := ts_of_isZ γ (vfs_none γ hFγ)
        rw [ts_phi_split ℓ s (f' n) (z := List.replicate z.length VT.zero)
          (fun x hx => by rw [List.eq_of_mem_replicate hx]; rfl), List.length_replicate,
          show ts VT.zero = 0 by rw [ts], ← hμ, ← hσs]
        have hfn := Nat.mul_le_mul_left μ (ihβ f' hFβ n)
        have hA : μ ≤ μ * (1 + σs) := Nat.le_mul_of_pos_right _ (by omega)
        calc μ * (1 + σs + ts (f' n) + 0) = μ * (1 + σs) + μ * ts (f' n) := by ring
          _ ≤ μ * (1 + σs) + μ * Gs (ts β) n := Nat.add_le_add_left hfn _
          _ ≤ Gs (μ * (1 + σs) + μ * ts β) n := Gs_nest _ n (by omega) hA
          _ = Gs x n := by congr 1; rw [hx, hγ0]; ring
      · -- `γ = γ' + 1`, `β = β' + 1`: iterate from `φ(…, γ') + 1`
        exact hfinish _ (hstart γ' (ts_succ γ γ' hFγ)) β' (ts_succ β β' hFβ)
      · -- `γ = γ' + 1`, `β` limit: one step with `β[n]`
        have hγ' := ts_succ γ γ' hFγ
        have h0 := hstart γ' hγ'
        have hfn := ihβ f' hFβ n
        have hG1 := one_le_Gs (ts β) n
        have hxlow : μ * (ts β + 3) ≤ x := by
          have := Nat.mul_le_mul_left μ (show 2 ≤ ts γ by omega)
          have e : μ * (ts β + 3) = μ * ts β + 3 * μ := by ring
          rw [e, hxe]; nlinarith
        have hbμ : ts β ≤ μ * ts β := Nat.le_mul_of_pos_left _ (by omega)
        have h3μ : 3 * ts β ≤ μ * ts β := Nat.mul_le_mul_right _ hμ3
        have hbx : ts β ≤ x := by
          have e : μ * (ts β + 3) = μ * ts β + 3 * μ := by ring
          rw [e] at hxlow; omega
        obtain ⟨d, hd⟩ : ∃ d, x = ts β + d := ⟨x - ts β, by omega⟩
        have e3 : μ * (ts β + 3) = μ * ts β + 3 * μ := by ring
        have hd1 : 2 * ts β ≤ d := by rw [e3] at hxlow; omega
        have hd2 : 3 * μ ≤ d := by rw [e3] at hxlow; omega
        have hx2d : x ≤ 2 * d := by omega
        have hc : 2 * μ * x ≤ 4 ^ d := by
          have h4 := four_sq_le d
          have h5 : (3 * μ) * x ≤ d * (2 * d) := Nat.mul_le_mul hd2 hx2d
          calc 2 * μ * x ≤ 3 * (2 * μ * x) := Nat.le_mul_of_pos_left _ (by norm_num)
            _ = 2 * ((3 * μ) * x) := by ring
            _ ≤ 2 * (d * (2 * d)) := Nat.mul_le_mul_left _ h5
            _ = 4 * d ^ 2 := by ring
            _ ≤ 4 ^ d := h4
        have hσ : σs + 2 ≤ x := by
          have := Nat.le_mul_of_pos_left σs (show 0 < μ by omega)
          rw [hxe]; nlinarith
        rw [hstepT]
        have e1 : μ * (1 + σs + ts (f' n) + ts (VT.succ (VT.phi ℓ (s ++ β :: z) γ')))
            ≤ μ * (1 + σs + x) + μ * Gs (ts β) n := by
          calc μ * (1 + σs + ts (f' n) + ts (VT.succ (VT.phi ℓ (s ++ β :: z) γ')))
              = μ * (1 + σs) + μ * ts (f' n) + μ * ts (VT.succ (VT.phi ℓ (s ++ β :: z) γ')) := by
                ring
            _ ≤ μ * (1 + σs) + μ * Gs (ts β) n + μ * x :=
                Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left μ hfn) _)
                  (Nat.mul_le_mul_left μ h0)
            _ = μ * (1 + σs + x) + μ * Gs (ts β) n := by ring
        have e2 : μ * (1 + σs + x) + μ * Gs (ts β) n ≤ (2 * μ * x) * Gs (ts β) n := by
          calc μ * (1 + σs + x) + μ * Gs (ts β) n
              ≤ μ * (1 + σs + x) * Gs (ts β) n + μ * Gs (ts β) n :=
                Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hG1) _
            _ = μ * (2 + σs + x) * Gs (ts β) n := by ring
            _ ≤ (2 * μ * x) * Gs (ts β) n := by
                apply Nat.mul_le_mul_right
                calc μ * (2 + σs + x) ≤ μ * (2 * x) := Nat.mul_le_mul_left _ (by omega)
                  _ = 2 * μ * x := by ring
        calc _ ≤ _ := e1
          _ ≤ _ := e2
          _ ≤ Gs (ts β + d) n := Gs_mul _ _ n hc
          _ = Gs x n := by rw [hd]
      all_goals exact hlim g hFγ

end TreeLean
