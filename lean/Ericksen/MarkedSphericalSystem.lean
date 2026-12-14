import Ericksen.PhysicalAdaptedSystem

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- Both equations of (B) for two matched pure dilations of the same nonzero
rate on the original incompressible based frame. One pair of Poisson constants
works over the entire germ. The target equation and its transported flux
are included. The adapted equations apply where the signed shear is nonzero. -/
theorem matched_pure_dilation_system_B {d : V} (f : BasedFrame d) {k : ℝ} (nk : k≠0)
    (D J : Generator k) (sd : D.spin=0) (sj : J.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=J.field (placed f.chart x)) :
    ∃ p q S U,D.field p=0 ∧ J.field q=0 ∧
      (∀ᶠ y in 𝓝 f.point,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → y=q+r • E 0 →
        sphereRadiusLaplacian (inverseCoord f.chart) q p r E+6*radiusRatio (inverseCoord f.chart) q p r E 0 0=U) ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
        let T:=pullMetric (placed f.chart)
        sphereRadiusLaplacian (placed f.chart) p q r E+6*radiusRatio (placed f.chart) p q r E 0 0=S ∧
        inverseConeFlux T p r E=U ∧
        regularFrameSystem T p r E (diagonal d).trace (diagonal d).adjugate.trace S U := by
  obtain ⟨p,q,p0,q0,euler⟩:=pure_dilation_euler_germ f nk D J sd sj push
  obtain ⟨p',q',hp,hq,A⟩:=matched_pure_dilation_equation_A f nk D J sd sj push
  obtain ⟨_,_,ud,_⟩:=D.unique_center nk
  obtain ⟨_,_,uj,_⟩:=J.unique_center nk
  have pe:p'=p:=(ud _ hp).trans (ud _ p0).symm
  have qe:q'=q:=(uj _ hq).trans (uj _ q0).symm
  subst p';subst q'
  let F:=placed f.chart
  let L:=(diagonal d).trace
  let K:=(diagonal d).adjugate.trace
  obtain ⟨P,_,bal,_⟩:=metric_pressures_of_incompressible f.chart f.inc
  have traces:=based_material_trace_pair f
  have tr : ∀ᶠ z in 𝓝 f.chart.base.coords,(pullMetric F z).trace=L:=
    traces.mono fun z h=>congrArg (fun v : Pair=>v 0) h
  obtain ⟨S,po⟩:=chart_sphere_poisson f.chart p q euler bal tr
  obtain ⟨U,target,flux⟩:=physical_inverse_spherical_flux f p q euler
  obtain ⟨N,op,mem,sub,vol⟩:=f.inc.1
  have data : ∀ᶠ z in 𝓝 f.chart.base.coords,(chartJac F z).det=1 ∧ (pullMetric F z).trace=L ∧
      (pullMetric F z).adjugate.trace=K := by
    filter_upwards [op.mem_nhds mem,traces] with z hz t
    rw [chartJac_eq (F:=F) ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds (sub hz))).differentiableAt (by simp))]
    exact ⟨vol z hz,congrArg (fun v : Pair=>v 0) t,congrArg (fun v : Pair=>v 1) t⟩
  refine ⟨p,q,S,U,p0,q0,target,?_⟩
  filter_upwards [f.chart.openSource.mem_nhds f.chart.hasBase,eventually_eventually_nhds.mpr data,
    eventually_eventually_nhds.mpr euler,po,flux,A] with x hx m e s u a
  rintro r hr E ort rfl
  exact ⟨s r hr E ort rfl,u r hr E ort rfl,physical_adapted_system p q r hr E ort L K S U
    ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds hx)).of_le (by decide))
    e m (s r hr E ort rfl) (u r hr E ort rfl) (a r hr E ort rfl)⟩

end
end Ericksen.Plane.Dilation
