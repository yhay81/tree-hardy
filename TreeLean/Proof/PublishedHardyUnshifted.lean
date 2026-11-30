import TreeLean.Proof.PublishedHardyTREE
import TreeLean.C.FiniteLabelCap

/-! A single Ω added on the left forces epsilon values at level zero and
is absorbed at every positive level. Thus the image preserves the level. -/
namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section
namespace Unshifted

private def one : Term := .theta .zero
private def omegaBig : Term := .digit one one .zero
private def omegaSmall : Term := .theta one

def write : VT → Term
  | .zero => .zero
  | .add p r => .add (write p) (write r)
  | .phi q A g => .theta (.add omegaBig (.digit omegaSmall (numeral q)
      (poly (A.map write ++ [write g]))))
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

abbrev value (t : VT) := denote (write t)

private theorem denBig : denote omegaBig = big := by simp [omegaBig,one,denote,collapse_zero]
private theorem denSmall : denote omegaSmall = ω := by
  simp only [omegaSmall,one,denote,collapse_zero]
  simpa using collapse_nat 1

def argV (q : ℕ) (A : List VT) (g : VT) := weight*q+pack ((A++[g]).map value)

theorem value_phi (q A g) : value (.phi q A g) = collapse (big+argV q A g) := by
  simp only [value,write,denote,denBig,denSmall,denote_poly,argV,weight,denote_numeral,
    List.map_append,List.map_singleton,List.map_map,Function.comp_def]

theorem valZero : value .zero=0 := by simp [value,write,denote]
private theorem valAdd (p r) : value (.add p r)=value p+value r := by simp [value,write,denote]

private theorem argBound {a : Ordinal.{0}} (h : a < endpoint) : big+a < endpoint :=
  ((add_lt_add_iff_left big).2 h).trans_eq shift_endpoint

theorem affordableV (q : ℕ) {l : List Ordinal.{0}} {b : Ordinal.{0}} (h : ∀ v ∈ l, v < b)
    (he : ω^b=b) (hb : b ≤ big) : affordable (big+(weight*q+pack l)) b :=
  (affordable_shift (below q (fun v hv => (h v hv).trans_le hb)).le he).2
    (dig_lt_of_DD goodOmega_omegaOne he hb (.add (DD.W_mul goodOmega_omegaOne _) (pack_dd h)))

theorem value_below (t : VT) : value t < limitOrdinal := by
  induction t using VT.ind with
  | hz => rw [valZero]; exact eps_pos top_epsilon
  | ha p r hp hr => rw [valAdd]; exact eps_principal top_epsilon hp hr
  | hp q A g ih hg =>
    have h : ∀ v ∈ (A++[g]).map value, v < limitOrdinal := by
      intro v hv; obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hv
      rcases List.mem_append.1 hx with hh|hh
      · exact ih x hh
      · exact List.mem_singleton.1 hh ▸ hg
    rw [value_phi,← collapse_endpoint]
    apply (collapse_lt_iff (argBound (below q (fun v hv => (h v hv).trans top_lt_big))) le_rfl).2
    rw [collapse_endpoint]
    exact affordableV _ h top_epsilon top_lt_big.le

private theorem smallV {l : List VT} : ∀ v ∈ l.map value, v < big := by
  intro v h; obtain ⟨x,_,rfl⟩ := List.mem_map.1 h; exact (value_below x).trans top_lt_big

theorem model : DescentModel value := by
  have cand (q A g) : value (.phi q A g) ∈ candidates collapse (big+argV q A g) := by
    rw [value_phi]; exact (collapse_isLeast (argBound (below q smallV)).le).1
  have ep (q A g) := high_candidate_epsilon (le_self_add : big ≤ big+argV q A g) (cand q A g)
  refine ⟨valZero,valAdd,value_below,ep,?_,?_⟩
  · intro q A g x hx
    obtain ⟨j,_,hj⟩ := mem_digit smallV (List.mem_map_of_mem (f := value) hx)
    have h := (affordable_shift (below q smallV).le (ep q A g)).1 (cand q A g).2.2.1 j
    simpa only [dig_W_mul_add,hj] using h
  · intro q m A B g d comp hc
    have harg : argV q A g < argV m B d := by
      rcases comp with h|⟨rfl,h⟩
      · exact (W_mul_add_lt ((pack_bound smallV).trans (pow_lt_W goodOmega_omegaOne _)) h).trans_le le_self_add
      · exact (add_lt_add_iff_left _).2 h
    rw [value_phi,value_phi]
    apply (collapse_lt_iff ((add_lt_add_iff_left _).2 harg) (argBound (below m smallV)).le).2
    rw [← value_phi]
    apply affordableV _ _ (ep ..) ((value_below _).trans top_lt_big).le
    intro v hv; obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hv; exact hc x hx

theorem local_write (t : VT) : localTerm (write t) := by
  have ho : localTerm one := ⟨trivial,zero_le⟩
  have hs : localTerm omegaSmall := ⟨ho,by
    rw [show denote one=1 by simp [one,denote,collapse_zero]]
    exact (one_lt_Omega goodOmega_omegaOne).le.trans (le_self_add.trans_eq shift_endpoint)⟩
  induction t using VT.ind with
  | hz => simp [write,localTerm]
  | ha p r hp hr => simpa only [write,localTerm] using And.intro hp hr
  | hp q A g ih hg =>
    rw [write]
    refine ⟨⟨⟨ho,ho,trivial⟩,hs,local_numeral _,local_poly ?_⟩,?_⟩
    · intro a ha
      rcases List.mem_append.1 ha with h|h
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.1 h; exact ih x hx
      · exact List.mem_singleton.1 h ▸ hg
    · simp only [denote,denBig,denSmall,denote_numeral,denote_poly,List.map_append,List.map_singleton,List.map_map]
      simpa only [List.map_append,List.map_singleton,value,Function.comp_def] using (argBound (below q (l := (A++[g]).map value) smallV)).le

theorem write_cost (t : VT) (ht : NF t) :
    PublishedHardy.cost (write t) + 1 ≤ 32 * ts t ∨ t = VT.zero := by
  induction t using VT.ind with
  | hz => exact Or.inr rfl
  | ha p r ihp ihr =>
    obtain ⟨hp,hpn,hrn,hr0,_⟩ := (NF_add_iff ..).1 ht
    have h1 := (ihp hpn).resolve_right (by intro e; subst p; cases hp)
    have h2 := (ihr hrn).resolve_right hr0
    left
    simp only [write, PublishedHardy.cost, ts_add]
    omega
  | hp q args last iha ihz =>
    obtain ⟨ha,hl,_,_⟩ := (NF_phi_iff ..).1 ht
    let l := args ++ [last]
    have hc : ∀ t ∈ l, PublishedHardy.cost (write t) + 1 ≤ 32 * ts t ∨ t = VT.zero := by
      intro t h
      rcases List.mem_append.mp h with h | h
      · exact iha t h (ha t h).1
      · obtain rfl := List.mem_singleton.mp h; exact ihz hl
    have h := poly_cost write (by rw [write]) l hc (fun t ht h0 => by
      have := (hc t ht).resolve_right h0
      omega)
    simp only [l, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      List.length_append, List.length_singleton] at h
    left
    simp only [write, PublishedHardy.cost, omegaBig, omegaSmall, one, cost_numeral, ts_phi]
    by_cases hd : args.length = 0
    · simp [hd] at h ⊢
      omega
    · nlinarith [Nat.zero_le (q*args.length)]


theorem cap_checkpoint_cost (k : ℕ) :
    PublishedHardy.cost (.add (write (C.FiniteLabel.cap k 0)) (.theta (numeral 3))) ≤ 3*k+60 := by
  simp [C.FiniteLabel.cap,VT.one,write,poly,PublishedHardy.cost,numeral,omegaBig,omegaSmall,one]
  omega

/-- Simulation at an arbitrary initial clock that covers the first name. -/
theorem length_bound {x i : ℕ} {l : List VT} (h : CtrlFrom 7 x i l)
    (a : Ordinal.{0}) (ha : a ≤ limitOrdinal) (cap : ∀ t ∈ l, value t+32 < a)
    (n : ℕ) (budget : 32*x+100+32*i ≤ n) :
    n+32*l.length ≤ hardy buchholzSteps a n := by
  induction l generalizing i a n with
  | nil => simpa using le_hardy buchholzSteps a n
  | cons t l ih =>
    obtain ⟨nf,sz⟩ := h.1 0 (by simp)
    simp only [List.getElem_cons_zero,Nat.add_zero] at nf sz
    let w := Term.add (write t) (numeral 32)
    have den : denote w = value t+32 := by simp [w,value,denote]
    have costW : PublishedHardy.cost w ≤ n := by
      simp only [w,PublishedHardy.cost,cost_numeral]
      have := Nat.div_le_self i 7
      rcases write_cost t nf with cheap | rfl
      · omega
      · simp [write,PublishedHardy.cost]; omega
    obtain ⟨m,hm,visit⟩ := hits_term _ buchholz_local_regular
      (show localTerm w from ⟨local_write t,local_numeral 32⟩) ha
      (den ▸ (cap t (by simp)).le) costW
    rw [den] at visit
    obtain ⟨tail,low⟩ := ctrlFrom_tail h
    have rest := ih tail (value t) (value_below t).le (fun u hu => by
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hu
      exact model.image_gap (tail.1 j hj).1 nf (low _ hu) 32) (m+32) (by omega)
    rw [(visit.trans (hit_tail _ _ _ 32)).same_output]
    simp only [List.length_cons,Nat.mul_succ]
    omega

end Unshifted
end
end TreeLean.FDW
