import Ericksen.CriticalRadiusGerm
import Ericksen.MarkedKillingClassification
import Ericksen.MeridianRebasing

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- At nearby rebased points a pair of matched rotations forces all three
original spatial principal twists to vanish there, using the Appendix H
angular classification and its fixed-spectrum dimension hypothesis. -/
theorem rebased_rotation_zero_twists {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (bound : DimensionBound d) :
    ∀ᶠ x in 𝓝 f.chart.base.coords,∀ p q A C : V,A≠0 →
      (∀ᶠ y in 𝓝 x,fderiv ℝ (placed f.chart) y ((sphereRotation p A).field y)=(sphereRotation q C).field (placed f.chart y)) →
      ∀ i,principalTwist f.axes i (placed f.chart x)=0 := by
  filter_upwards [based_meridian_rebase f] with x h
  obtain ⟨hx,b,chart,axes⟩:=h
  intro p q A C na push
  have spin : (sphereRotation p A).spin≠0:=by simpa only [sphereRotation,killingData_spin] using na
  have pm : forwardMatch b (sphereRotation p A) (sphereRotation q C):=by rw [forwardMatch,chart];exact push
  have tw:=(marked_angular_killing_classification b pos inj bound _ _ spin pm).2.self_of_nhds
  simpa only [BasedFrame.point,axes,chart] using tw

/-- If even one spatial principal twist is nonzero at the mark, paired pure
dilations and the fixed-spectrum bound force zero angular speed at every
nearby positive-radius ray. Both centers are those of the given generators. -/
theorem paired_dilations_force_critical {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (bound : DimensionBound d) {k : ℝ} (nk : k≠0)
    (D J : Generator k) (sd : D.spin=0) (sj : J.spin=0)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=J.field (placed f.chart y))
    (tw : ∃ i,principalTwist f.axes i f.point≠0) :
    ∃ p q,D.field p=0 ∧ J.field q=0 ∧ ∀ᶠ y in 𝓝 f.chart.base.coords,0<coneRadius p y → coneSpeed (pullMetric (placed f.chart)) p y=0 := by
  obtain ⟨p,q,dp,jq,common⟩:=twisting_dilations_common_rotation f pos inj nk D J sd sj push tw
  obtain ⟨i,ni⟩:=tw
  have nz:=(principalTwist_continuousAt f.frame.self_of_nhds.2.2.2 i).eventually_ne ni
  have cf : Tendsto (placed f.chart) (𝓝 f.chart.base.coords) (𝓝 f.point):=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).continuousAt.tendsto
  refine ⟨p,q,dp,jq,?_⟩
  filter_upwards [common,rebased_rotation_zero_twists f pos inj bound,cf.eventually nz] with y existsR zero notZero
  intro r
  by_contra v
  obtain ⟨A,C,na,_,_,pm⟩:=existsR r (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm v))
  exact notZero (zero p q A C na pm i)

/-- Matched pure dilations of any common nonzero rate at a simple positive
spectrum force a principal twist to vanish at the original mark under the
fixed-spectrum dimension bound, including critical rays and centers. -/
theorem matched_pure_dilation_exclusion {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (bound : DimensionBound d) {k : ℝ} (nk : k≠0)
    (D J : Generator k) (sd : D.spin=0) (sj : J.spin=0)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=J.field (placed f.chart y)) :
    ∃ i,principalTwist f.axes i f.point=0 := by
  by_contra! full
  obtain ⟨p,q,dp,jq,crit⟩:=paired_dilations_force_critical f pos inj bound nk D J sd sj push ⟨0,full 0⟩
  obtain ⟨a,b,da,jb,eu⟩:=pure_dilation_euler_germ f nk D J sd sj push
  obtain ⟨_,_,ud,_⟩:=D.unique_center nk
  obtain ⟨_,_,uj,_⟩:=J.unique_center nk
  have ap:a=p:=(ud _ da).trans (ud _ dp).symm
  have bq:b=q:=(uj _ jb).trans (uj _ jq).symm
  subst a;subst b
  obtain ⟨off,_,vary⟩:=fully_twisting_dilation_varies f inj p q eu full
  have hr : 0<coneRadius p f.chart.base.coords:=by
    apply Real.sqrt_pos.mpr
    exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun z=>off (sub_eq_zero.mp (dotProduct_self_eq_zero.mp z.symm)))
  have hit:=varying_radius_frequently_noncritical f pos p q hr eu vary
  obtain ⟨y,vy,ry,cy⟩:=(hit.and_eventually (((cone_radial_regular p _ hr).1.continuousAt.tendsto.eventually (eventually_gt_nhds hr)).and crit)).exists
  exact vy.ne' (cy ry)

end
end Ericksen.Plane.Dilation
