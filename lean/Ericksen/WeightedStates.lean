import Ericksen.FrameRank
import Mathlib.Topology.Algebra.MvPolynomial

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Local Compatibility MvPolynomial Metric

/-- The real points of the complex fixed-spectrum compatibility locus. -/
def realStates (d : Vec 3) : Set (Vec 17) :=
  {s | ∀ Q ∈ paperIdeal d, eval (fun j => (s j : ℂ)) Q = 0}

/-- Test every positive weighted dilation. Actual frame readings satisfy all these tests. -/
def scaledStates (d : Vec 3) : Set (Vec 17) :=
  {s | ∀ t : ℝ, 0<t → dilation t s ∈ realStates d}

def brackets (s : Vec 17) : Vec 9 := fun i => s (into17 (into15 i))
def secondBlock (s : Vec 17) : Vec 6 := fun i => s (into17 (qIndex i))
def thirdBlock (s : Vec 17) : Vec 2 := fun i => s (tIndex i)

/-- Real isolated fibre required from G.S1. -/
def IsolatedBrackets (d : Vec 3) : Prop := ∀ s ∈ realStates d, brackets s = 0 → s = 0

theorem realStates_closed (d : Vec 3) : IsClosed (realStates d) := by
  change IsClosed {s : Vec 17 | ∀ Q, ∀ _ : Q ∈ paperIdeal d, _}
  simp only [setOf_forall]
  apply isClosed_iInter; intro Q; apply isClosed_iInter; intro _
  apply isClosed_eq _ continuous_const
  exact (Q.continuous_eval).comp (continuous_pi (fun j => Complex.continuous_ofReal.comp (continuous_apply j)))

theorem dilation_mul (a b : ℝ) (s : Vec 17) : dilation a (dilation b s) = dilation (a*b) s := by
  funext i; simp [dilation,mul_pow,mul_assoc]

theorem scaledStates_closed (d : Vec 3) : IsClosed (scaledStates d) := by
  change IsClosed {s : Vec 17 | ∀ t, ∀ _ : 0<t, _}
  simp only [setOf_forall]
  apply isClosed_iInter; intro t; apply isClosed_iInter; intro _
  exact (realStates_closed d).preimage (continuous_pi (fun j => continuous_const.mul (continuous_apply j)))

theorem scaledStates_subset (d : Vec 3) : scaledStates d ⊆ realStates d := by
  intro s h; have one : dilation 1 s=s := by funext j; simp [dilation]
  simpa only [one] using h 1 one_pos

theorem scaledStates_dilate {d s} (h : s∈scaledStates d) {a : ℝ} (ha : 0<a) :
    dilation a s ∈ scaledStates d := by
  intro t ht; rw [dilation_mul]; exact h _ (mul_pos ht ha)

theorem block_dilation (a : ℝ) (s : Vec 17) :
    brackets (dilation a s)=a • brackets s ∧ secondBlock (dilation a s)=a^2 • secondBlock s ∧
      thirdBlock (dilation a s)=a^3 • thirdBlock s := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> simp [brackets,secondBlock,thirdBlock,dilation,weight,into17,into15,qIndex,tIndex]

private lemma block_norm_le (s : Vec 17) :
    ‖brackets s‖≤‖s‖ ∧ ‖secondBlock s‖≤‖s‖ ∧ ‖thirdBlock s‖≤‖s‖ := by
  refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg s)).2 (fun i => norm_le_pi_norm s _),
    (pi_norm_le_iff_of_nonneg (norm_nonneg s)).2 (fun i => norm_le_pi_norm s _),
    (pi_norm_le_iff_of_nonneg (norm_nonneg s)).2 (fun i => norm_le_pi_norm s _)⟩

private lemma norm_le_of_blocks {s : Vec 17} {C : ℝ} (pos : 0≤C)
    (a : ‖brackets s‖≤C) (b : ‖secondBlock s‖≤C) (c : ‖thirdBlock s‖≤C) : ‖s‖≤C := by
  apply (pi_norm_le_iff_of_nonneg pos).2; intro j
  induction j using @Fin.addCases 15 2
  · rename_i j; induction j using @Fin.addCases 9 6
    · exact (norm_le_pi_norm (brackets s) _).trans a
    · exact (norm_le_pi_norm (secondBlock s) _).trans b
  · exact (norm_le_pi_norm (thirdBlock s) _).trans c

private lemma weight_pos (j : Fin 17) : 0<weight j := by
  induction j using @Fin.addCases 15 2
  · rename_i i; induction i using @Fin.addCases 9 6 <;> simp [weight]
  · simp [weight]

/-- Each nonzero state has a positive weighted rescaling on the ordinary unit sphere. -/
theorem exists_dilation_unit {s : Vec 17} (hs : s≠0) : ∃ t : ℝ, 0<t ∧ ‖dilation t s‖=1 := by
  obtain ⟨j,hj⟩ : ∃ j, s j≠0 := by simpa [funext_iff] using hs
  let A := max 1 |s j|⁻¹
  have ha : 1≤A := le_max_left _ _
  have hf : Continuous (fun t : ℝ => ‖dilation t s‖) :=
    (continuous_pi (fun j => (continuous_id.pow (weight j)).mul continuous_const)).norm
  have z : dilation 0 s=0 := by funext i; simp [dilation,(weight_pos i).ne']
  have big : 1≤‖dilation A s‖ := by
    have mono : A≤A^(weight j) := by
      simpa using pow_le_pow_right₀ ha (show 1≤weight j from weight_pos j)
    have bound := norm_le_pi_norm (dilation A s) j
    rw [Real.norm_eq_abs,dilation,abs_mul,abs_pow,abs_of_nonneg (zero_le_one.trans ha)] at bound
    calc
      1 = |s j|⁻¹*|s j| := (inv_mul_cancel₀ (abs_ne_zero.mpr hj)).symm
      _ ≤ A^(weight j)*|s j| := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans mono) (abs_nonneg _)
      _ ≤ _ := bound
  have range := intermediate_value_Icc (zero_le_one.trans ha) hf.continuousOn
  obtain ⟨t,ht,eq⟩ := range (show 1∈Icc ‖dilation 0 s‖ ‖dilation A s‖ by simp [z,big])
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,eq⟩
  rintro rfl; simp [z] at eq

private lemma brackets_ct : Continuous brackets := continuous_pi (fun j => continuous_apply (into17 (into15 j)))

/-- One positive lower bound on the bracket norm over the unit state shell at fixed spectrum. -/
theorem shell_bracket_floor (d : Vec 3) (iso : IsolatedBrackets d) :
    ∃ a : ℝ, 0<a ∧ ∀ s∈scaledStates d, ‖s‖=1 → a≤‖brackets s‖ := by
  let K := sphere (0 : Vec 17) 1 ∩ scaledStates d
  have comp : IsCompact K := (isCompact_sphere _ _).inter_right (scaledStates_closed d)
  by_cases ne : K.Nonempty
  · obtain ⟨s,hs,minimal⟩ := comp.exists_isMinOn ne brackets_ct.norm.continuousOn
    refine ⟨_,norm_pos_iff.mpr (fun h => ?_),fun z hz n => minimal ⟨by simpa using n,hz⟩⟩
    have eq := iso s (scaledStates_subset d hs.2) h
    have n : ‖s‖=1 := by simpa using hs.1
    simp [eq] at n
  · exact ⟨1,one_pos,fun z hz n => (ne ⟨z,by simpa [K,hz] using n⟩).elim⟩

/-- Cartesian sup-norm form of the fixed-spectrum weight-two and weight-three estimates. -/
theorem weighted_state_bounds (d : Vec 3) (iso : IsolatedBrackets d) :
    ∃ C : ℝ, 0<C ∧ ∀ s∈scaledStates d,
      ‖secondBlock s‖≤(C*‖brackets s‖)^2 ∧ ‖thirdBlock s‖≤(C*‖brackets s‖)^3 := by
  obtain ⟨a,pa,floor⟩ := shell_bracket_floor d iso
  refine ⟨a⁻¹,inv_pos.mpr pa,?_⟩
  intro s hs
  by_cases zero : s=0
  · subst s; change ‖(0:Vec 6)‖≤(a⁻¹*‖(0:Vec 9)‖)^2 ∧ ‖(0:Vec 2)‖≤(a⁻¹*‖(0:Vec 9)‖)^3; simp
  obtain ⟨t,pt,n⟩ := exists_dilation_unit zero
  obtain ⟨x,q,v⟩ := block_dilation t s
  have h := floor _ (scaledStates_dilate hs pt) n
  rw [x,norm_smul,Real.norm_of_nonneg pt.le] at h
  have it : t⁻¹≤a⁻¹*‖brackets s‖ := by
    rw [← div_eq_inv_mul,inv_eq_one_div,div_le_div_iff₀ pt pa]; simpa [mul_comm] using h
  obtain ⟨_,sq,st⟩ := block_norm_le (dilation t s)
  rw [q,norm_smul,Real.norm_of_nonneg (pow_pos pt 2).le,n] at sq
  rw [v,norm_smul,Real.norm_of_nonneg (pow_pos pt 3).le,n] at st
  constructor
  · calc ‖secondBlock s‖ ≤ (t⁻¹)^2 := by rw [inv_pow,← one_div]; exact (le_div_iff₀ (pow_pos pt 2)).mpr (by simpa [mul_comm] using sq)
         _ ≤ _ := pow_le_pow_left₀ (inv_pos.mpr pt).le it 2
  · calc ‖thirdBlock s‖ ≤ (t⁻¹)^3 := by rw [inv_pow,← one_div]; exact (le_div_iff₀ (pow_pos pt 3)).mpr (by simpa [mul_comm] using st)
         _ ≤ _ := pow_le_pow_left₀ (inv_pos.mpr pt).le it 3

/-- Bounded scaled bracket data have a compact set of complete states, including zero brackets. -/
theorem compact_bracket_band (d : Vec 3) (iso : IsolatedBrackets d) (B : ℝ) (b : 0≤B) :
    IsCompact {s∈scaledStates d | ‖brackets s‖≤B} := by
  obtain ⟨C,pc,h⟩ := weighted_state_bounds d iso
  let K := max B (max ((C*B)^2) ((C*B)^3))
  apply (isCompact_closedBall (0:Vec 17) K).of_isClosed_subset
    ((scaledStates_closed d).inter (isClosed_le brackets_ct.norm continuous_const))
  rintro s ⟨mem,bnd⟩; rw [mem_closedBall,dist_zero_right]
  have a := h s mem
  have le := mul_le_mul_of_nonneg_left bnd pc.le
  have pos := mul_nonneg pc.le (norm_nonneg (brackets s))
  apply norm_le_of_blocks (b.trans (le_max_left _ _)) (bnd.trans (le_max_left _ _))
  · exact (a.1.trans (pow_le_pow_left₀ pos le 2)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (a.2.trans (pow_le_pow_left₀ pos le 3)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem SmoothSystem.state_mem_scaled {P e x d} (h : SmoothSystem P e x d) {y : V} (hy : y∈P) :
    state17 e x y ∈ scaledStates d := fun t _ Q hQ => scaled_compatibility h hy t Q hQ

end
end Ericksen.Frame
