import Ericksen.RadialConeFlux

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- The centered inverse Poisson equation, both on the actual target sphere and
as the material angular adjugate flux. The same real number U occurs throughout
both neighborhoods. There is no angular alignment or nonzero gradient assumption. -/
theorem physical_inverse_spherical_flux {d : V} (f : BasedFrame d) (p q : V)
    (law : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (x-p)=placed f.chart x-q) :
    ∃ U : ℝ,(∀ᶠ y in 𝓝 f.point,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → y=q+r • E 0 →
      sphereRadiusLaplacian (inverseCoord f.chart) q p r E+6*radiusRatio (inverseCoord f.chart) q p r E 0 0=U) ∧
    ∀ᶠ x in 𝓝 f.chart.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
      inverseConeFlux (pullMetric (placed f.chart)) p r E=U := by
  let F:=placed f.chart
  let T:=pullMetric F
  let K:=(diagonal d).adjugate.trace
  obtain ⟨k,target,source⟩:=inverse_common_radial_constant f p q law
  refine ⟨2*(k+K),?_,?_⟩
  · have rev:=inverse_centered_euler f.chart p q law
    filter_upwards [target,inverse_fixed_trace f,eventually_eventually_nhds.mpr rev,
      f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase)] with y work tr e hy
    rintro r hr E ort rfl
    rw [sphere_poisson_identity (F:=inverseCoord f.chart) _ _ _ hr.ne' _ ort ((f.chart.smoothInverse.contDiffAt
      (f.chart.openTarget.mem_nhds hy)).of_le (by decide)) e,tr]
    rw [show q+r • E 0-q=r • E 0 by abel] at work
    rw [work]
  · filter_upwards [source,based_material_trace_pair f,eventually_eventually_nhds.mpr law,
      f.chart.openSource.mem_nhds f.chart.hasBase] with x work tr e hx
    rintro r hr E ort rfl
    let x:=p+r • E 0
    have sm : ContDiffAt ℝ 2 F x := (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds hx)).of_le (by decide)
    have radial:=centered_gram_radial sm e
    have rd : tensorDirection T x (E 0)=0 := by
      ext i j
      have v:=congrArg (fun M : Mat=>M i j) radial
      change fderiv ℝ (fun z=>T z i j) x (p+r • E 0-p)=0 at v
      simpa [tensorDirection,map_smul,hr.ne'] using v
    have tr' : (T x).adjugate.trace=K:=congrArg (fun v : Pair=>v 1) tr
    rw [inverse_cone_flux_value _ _ _ _ ort (pullMetric_diff F sm) rd,tr']
    simpa only [show p+r • E 0-p=r • E 0 by abel] using congrArg (fun v : ℝ=>2*(v+K)) work

/-- The radial entry is positive on a regular ray of an isochoric placement. -/
theorem positive_spherical_gram {F : V → V} (p : V) (r : ℝ) (E : Mat) (ort : E.transpose*E=1)
    (df : DifferentiableAt ℝ F (p+r • E 0)) (vol : (chartJac F (p+r • E 0)).det=1) :
    0<sphereGram (pullMetric F) p r E 0 0 := by
  have v:=read_pull_metric df (E 0) (E 0)
  have eq:= (conjugate_reading (pullMetric F (p+r • E 0)) E 0 0).trans v
  apply lt_of_le_of_ne _ (radial_gram_ne_zero df vol ort).symm
  rw [eq];exact Finset.sum_nonneg fun i _=>mul_self_nonneg _

end
end Ericksen.Plane.Dilation
