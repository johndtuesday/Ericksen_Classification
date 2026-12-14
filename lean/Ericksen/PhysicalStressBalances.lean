import Ericksen.CartesianStressFrame
import Ericksen.CartesianForceReadings
import Ericksen.AdaptedTranslation

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

/-- Cartesian coordinate expansion of a vector against any scalar differential. -/
theorem differential_basis_sum (L : V →L[ℝ] ℝ) (v : V) :
    L v=∑ i,L (basisVector i)*v i := by
  have ex : ∑ i,v i • basisVector i=v := by
    funext j; simp [Finset.sum_apply,basisVector,Pi.smul_apply]
  conv_lhs => rw [←ex]
  simp [map_sum,mul_comm]

/-- Entrywise smoothness of the original material Gram throughout the open source. -/
theorem material_gram_smooth (c : Chart) {x : V} (hx : x∈c.source) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => pullMetric (placed c) y i j) x := by
  have reg : ContDiffAt ℝ ∞ (placed c) x := c.smooth.contDiffAt (c.openSource.mem_nhds hx)
  have en (a b : Fin 3) : ContDiffAt ℝ ∞ (fun y => chartJac (placed c) y a b) x :=
    ((contDiffAt_pi.mp reg a).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  change ContDiffAt ℝ ∞ (fun y => ∑ a,chartJac (placed c) y a i*chartJac (placed c) y a j) x
  exact ContDiffAt.sum fun a _ => (en a i).mul (en a j)

/-- Both original stresses have differentiable entries wherever the chart is smooth. -/
theorem material_stresses_regular (c : Chart) (b : Bool) {x : V} (hx : x∈c.source) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => jetStress b (pullMetric (placed c) y) i j) x := by
  apply (jet_stress_analytic b i j _).differentiableAt.comp
  exact differentiableAt_pi.mpr fun a => differentiableAt_pi.mpr fun n =>
    (material_gram_smooth c hx a n).differentiableAt (by simp)

/-- The measured Gram in normalized coordinates is smooth near the origin. -/
theorem normalized_gram_smooth {d : V} (f : BasedFrame d) {r : ℝ} (hr : r≠0) (D : Mat) :
    ∀ᶠ z in 𝓝 (0:V),ContDiffAt ℝ ∞ (placementStrain (cartesianPlacement f r D)) z := by
  let X := rulerPoint f.chart.base.coords r D
  have dx : ContDiff ℝ ∞ X := contDiff_const.add ((Cartesian.linear D.transpose).contDiff.const_smul _)
  have near := dx.continuous.continuousAt (x:=(0:V)) |>.tendsto
  rw [show X 0=f.chart.base.coords from ruler_point_zero ..] at near
  filter_upwards [near.eventually (f.chart.openSource.mem_nhds f.chart.hasBase),
      (placement_stress_germ f hr D).eventuallyEq_nhds] with z hz eq
  apply ContDiffAt.congr_of_eventuallyEq _ eq
  apply contDiffAt_pi.mpr; intro i
  apply contDiffAt_pi.mpr; intro j
  change ContDiffAt ℝ ∞ (fun q => ∑ k,(∑ n,D i n*pullMetric (placed f.chart) (X q) n k)*D j k) z
  exact ContDiffAt.sum fun k _ => (ContDiffAt.sum fun n _ =>
    (contDiffAt_const.mul ((material_gram_smooth _ hz n k).comp z dx.contDiffAt))).mul contDiffAt_const

/-- The adjugate as well as the forward strain transforms by orthogonal conjugation. -/
theorem normalized_stress_germ {d : V} (f : BasedFrame d) (b : Bool) {r : ℝ} (hr : r≠0) (D : Mat)
    (ort : D.transpose*D=1) :
    jetStress b ∘ placementStrain (cartesianPlacement f r D) =ᶠ[𝓝 (0:V)]
      rulerStress (jetStress b ∘ pullMetric (placed f.chart)) f.chart.base.coords r D := by
  filter_upwards [placement_stress_germ f hr D] with z eq
  cases b
  · exact eq
  · change Matrix.adjugate _=_
    rw [eq]; exact BlockStress.adjugate_conj _ _ ort

/-- The force at every nearby fixed-basis Cartesian point is the rotated
original stress divergence with the same length scale in both bodies. -/
theorem normalized_force_germ {d : V} (f : BasedFrame d) (b : Bool) {r : ℝ} (hr : r≠0) (D : Mat)
    (ort : D.transpose*D=1) :
    ∀ᶠ z in 𝓝 (0:V),∀ i,divergence (jetStress b ∘ placementStrain (cartesianPlacement f r D)) z i =
      r*dot (divergence (jetStress b ∘ pullMetric (placed f.chart)) (rulerPoint f.chart.base.coords r D z)) (D i) := by
  have near := (ruler_point_derivative f.chart.base.coords r D 0).continuousAt.tendsto
  rw [ruler_point_zero] at near
  filter_upwards [near.eventually (f.chart.openSource.mem_nhds f.chart.hasBase),
    stress_div_germ (normalized_stress_germ f b hr D ort)] with z hz eq
  intro i; rw [eq]
  exact ruler_stress_div _ _ _ _ ort _ (material_stresses_regular _ b hz) i

/-- A forward pressure supplied by incompressibility pulls back to a pressure
for the normalized Cartesian strain; no extra regularity of that pressure is assumed. -/
theorem normalized_forward_pressure {d : V} (f : BasedFrame d) {r : ℝ} (hr : r≠0) (D : Mat)
    (ort : D.transpose*D=1) :
    ∃ p,pressureBalances (placementStrain (cartesianPlacement f r D)) p 0 := by
  obtain ⟨p,_,bal,_⟩ := metric_pressures_of_incompressible f.chart f.inc
  let X := rulerPoint f.chart.base.coords r D
  have near := (ruler_point_derivative f.chart.base.coords r D 0).continuousAt.tendsto
  rw [ruler_point_zero] at near
  refine ⟨p ∘ X,?_⟩
  filter_upwards [near.eventually bal,normalized_force_germ f false hr D ort] with z data force
  have inner := ruler_point_derivative f.chart.base.coords r D z
  refine ⟨data.1.comp _ inner.differentiableAt,fun i => ?_⟩
  change divergence (jetStress false ∘ placementStrain (cartesianPlacement f r D)) z i=_
  rw [force,fderiv_comp _ data.1 inner.differentiableAt,inner.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,map_smul]
  have col : Cartesian.linear D.transpose (basisVector i)=D i := by
    ext k; simp [Cartesian.linear_apply,mulVec,dotProduct,basisVector]
  rw [col,differential_basis_sum]
  simp only [smul_eq_mul]; congr 1
  apply Finset.sum_congr rfl; intro a _
  rw [←data.2]; rfl

/-- The angular unit vector is precisely the marked physical orbit velocity in units rω. -/
theorem spin_times_angular {d : V} (f : BasedFrame d) (s : Generator 0) {r : ℝ} (hr : r≠0)
    (ns : s.spin≠0) :
    (Real.sqrt (dot s.spin s.spin)*r) • physicalDirections f s r 1=s.field f.chart.base.coords := by
  have pos : 0<dot s.spin s.spin := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
  change _ • ((Real.sqrt _)⁻¹ • r⁻¹ • _)=_
  simp [smul_smul,hr,(Real.sqrt_pos.mpr pos).ne',mul_assoc,mul_left_comm,mul_comm]

/-- Each pressure slope is the angular component of the appropriate original
material stress divergence contracted against the actual matched source rotation. -/
theorem original_stress_slopes {d : V} (f : BasedFrame d) (s t : Generator 0) (push : forwardMatch f s t) (b : Bool) :
    dot (divergence (jetStress b ∘ pullMetric (placed f.chart)) f.chart.base.coords) (s.field f.chart.base.coords)=
    (if b then forceSlope (inverseCoord f.chart) t f.point else forceSlope (placed f.chart) s f.chart.base.coords) := by
  cases b
  · rfl
  · let T := jetStress true ∘ pullMetric (placed f.chart)
    have sym (x : V) : (T x).transpose=T x := by
      change (Matrix.adjugate _).transpose=_
      have hs : (pullMetric (placed f.chart) x).transpose=pullMetric (placed f.chart) x := by
        ext i j; exact pullMetric_symmetric _ _ _ _
      rw [Matrix.adjugate_transpose,hs]; rfl
    have h := killing_flux_div T s (material_stresses_regular _ true f.chart.hasBase)
      (Eventually.of_forall fun x i j => congrArg (fun M : Mat => M j i) (sym x))
    exact h.symm.trans (inverse_slope_as_material_current _ f.inc.1 s t push)

end
end Ericksen.Plane.CylinderModes
