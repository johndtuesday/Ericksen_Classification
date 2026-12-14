import Ericksen.ProperDevelopmentShell
import Ericksen.GlobalCutoffFlow
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation Ericksen.Phase.KillingFlow
open scoped ContDiff
noncomputable section
open Metric
open scoped NNReal

/-- A globally bounded smooth field on finite-dimensional space has a
solution throughout the closed unit time interval from any initial state.
A spatial cutoff with radius larger than the maximum travel distance
preserves the original differential equation up to both endpoints. -/
theorem bounded_unit_solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] (F : E → E) (reg : ContDiff ℝ ∞ F)
    {M : ℝ} (bound : ∀ x,‖F x‖≤M) (x : E) :
    ∃ f : ℝ → E,f 0=x ∧ ∀ t∈Icc (0:ℝ) 1,HasDerivAt f (F (f t)) t := by
  have hm:=(norm_nonneg (F x)).trans (bound x)
  let b : ContDiffBump x:=⟨M+1,M+2,by linarith,by linarith⟩
  let W:=fun z=>b z • F z
  have sw : ContDiff ℝ ∞ W:=b.contDiff.smul reg
  have cw : HasCompactSupport W:=b.hasCompactSupport.smul_right
  obtain ⟨L,lip⟩:=ContDiff.lipschitzWith_of_hasCompactSupport cw sw (by simp)
  have bd (z) : ‖W z‖≤M:=by
    rw [show W z=b z • F z from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (bound z)
  let cut : CompactFieldCutoff (∅ : Set E) W :=
    ⟨W,sw,cw,by simp,⟨M,hm⟩,bd,L,lip⟩
  obtain ⟨f,start,de⟩:=cutoff_complete_solution cut x
  have der (t) : HasDerivAt f (W (f t)) t:=de t
  refine ⟨f,start,fun t ht=>?_⟩
  have dis:=norm_image_sub_le_of_norm_deriv_le_segment' (a:=(0:ℝ)) (b:=1)
    (fun r _=>(der r).hasDerivWithinAt) (fun r _=>bd (f r)) t ht
  rw [start,sub_zero] at dis
  have inside : f t∈closedBall x b.rIn:=by
    rw [mem_closedBall,dist_eq_norm]
    exact dis.trans ((mul_le_of_le_one_right hm ht.2).trans (by dsimp [b];linarith))
  simpa only [W,b.one_of_mem_closedBall inside,one_smul] using der t

/-- The square of each coordinate, and therefore the coordinate supremum
norm squared, is bounded by the measured Cartesian energy. -/
theorem sup_norm_sq_le_energy (v : V) : ‖v‖^2≤dot v v := by
  have p:=cartesian_energy_nonneg v
  have h : ‖v‖≤Real.sqrt (dot v v) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i=>by
    rw [Real.norm_eq_abs,←Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    simpa only [pow_two] using
      (Finset.single_le_sum (f:=fun j=>v j*v j) (fun j _=>mul_self_nonneg _) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt p)

/-- Wherever an analytic map has an invertible derivative, its inverse
derivative field depends analytically on the base point. -/
theorem development_inverse_derivative {G : V → V} (an : ∀ z,AnalyticAt ℝ G z)
    (rank : ∀ z,Function.Bijective (fderiv ℝ G z)) :
    (∀ z,AnalyticAt ℝ (fun x=>Ring.inverse (fderiv ℝ G x)) z) ∧
    ∀ z v,fderiv ℝ G z (Ring.inverse (fderiv ℝ G z) v)=v := by
  have unit (z) : IsUnit (fderiv ℝ G z) := by
    let e:=(LinearEquiv.ofBijective (fderiv ℝ G z).toLinearMap (rank z)).toContinuousLinearEquiv
    exact ⟨⟨e,e.symm,by ext1 v;exact e.apply_symm_apply v,by ext1 v;exact e.symm_apply_apply v⟩,rfl⟩
  constructor
  · intro z;obtain ⟨u,hu⟩:=unit z
    have h : AnalyticAt ℝ Ring.inverse (fderiv ℝ G z):=hu ▸ analyticAt_inverse (𝕜:=ℝ) (A:=V →L[ℝ] V) u
    exact h.comp (an z).fderiv
  · intro z v
    rw [← ContinuousLinearMap.mul_apply,Ring.mul_inverse_cancel _ (unit z),ContinuousLinearMap.one_apply]

/-- Every smooth compactly supported target field away from the center lifts
to a globally bounded smooth Cartesian field via the true inverse derivative. -/
theorem annular_lifted_field {G : V → V} (an : ∀ z,AnalyticAt ℝ G z) (q : V)
    (rank : ∀ z,Function.Bijective (fderiv ℝ G z)) {c : ℝ} (hc : 0<c)
    (bound : ∀ z h,c*dot (G z-q) (G z-q)*dot h h≤dot (fderiv ℝ G z h) (fderiv ℝ G z h))
    (B : V → V) (smooth : ContDiff ℝ ∞ B) (compact : HasCompactSupport B) (miss : q∉tsupport B) :
    let W:=fun z=>Ring.inverse (fderiv ℝ G z) (B (G z))
    ContDiff ℝ ∞ W ∧ (∃ M : ℝ,∀ z,‖W z‖≤M) ∧ ∀ z,fderiv ℝ G z (W z)=B (G z) := by
  let W:=fun z=>Ring.inverse (fderiv ℝ G z) (B (G z))
  obtain ⟨reg,inv⟩:=development_inverse_derivative an rank
  have sw : ContDiff ℝ ∞ W:=(contDiff_iff_contDiffAt.mpr fun z=>(reg z).contDiffAt).clm_apply
    (smooth.comp (contDiff_iff_contDiffAt.mpr fun z=>(an z).contDiffAt))
  refine ⟨sw,?_,fun z=>inv z _⟩
  by_cases empty : tsupport B=∅
  · refine ⟨0,fun z=>?_⟩
    have zero : B (G z)=0:=(not_mem_tsupport_iff_eventuallyEq.mp (show G z∉tsupport B by simp [empty])).self_of_nhds
    simp [W,zero]
  have rad : Continuous (fun x : V=>dot (x-q) (x-q)):=by unfold dot;fun_prop
  obtain ⟨y,hy,minimal⟩:=compact.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr empty) rad.continuousOn
  have pos : 0<dot (y-q) (y-q):=lt_of_le_of_ne (cartesian_energy_nonneg _) (fun h=>miss
    ((sub_eq_zero.mp (dotProduct_self_eq_zero.mp h.symm)) ▸ hy))
  have cb : Continuous (fun x=>dot (B x) (B x)):=by
    unfold dot
    exact continuous_finset_sum _ fun i _=>(((continuous_apply i).comp smooth.continuous).mul ((continuous_apply i).comp smooth.continuous))
  obtain ⟨u,hu,maximal⟩:=compact.exists_isMaxOn (Set.nonempty_iff_ne_empty.mpr empty) cb.continuousOn
  refine ⟨Real.sqrt (dot (B u) (B u)/(c*dot (y-q) (y-q))),fun z=>?_⟩
  by_cases mem : G z∈tsupport B
  · have hh:=bound z (W z)
    change _≤dot (fderiv ℝ G z (Ring.inverse (fderiv ℝ G z) (B (G z)))) _ at hh
    rw [inv] at hh
    have e:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (minimal mem) hc.le)
      (cartesian_energy_nonneg (W z))).trans (hh.trans (maximal mem))
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (mul_pos hc pos)).mpr
    exact (mul_le_mul_of_nonneg_right (sup_norm_sq_le_energy _) (mul_pos hc pos).le).trans
      ((mul_comm ..).le.trans e)
  · have zero : B (G z)=0:=(not_mem_tsupport_iff_eventuallyEq.mp mem).self_of_nhds
    simpa [W,zero] using Real.sqrt_nonneg (dot (B u) (B u)/(c*dot (y-q) (y-q)))
end
end Ericksen.OneTwist
