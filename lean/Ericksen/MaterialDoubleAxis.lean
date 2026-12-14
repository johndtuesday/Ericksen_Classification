import Ericksen.PlanarPhysicalAxis
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes
open scoped ContDiff
noncomputable section

/-- Every sufficiently close nonplanar material point has a fixed-axis
seed. The same projector pressure works for all these material marks. -/
theorem material_rank_one_axis_seeds (c : Chart) (inc : incompressible c) {m s : ℝ} (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ q in 𝓝 c.base.coords,∃ U : Mat,U.transpose*U=1 ∧ pullMetric (placed c) q=BlockStress.conjugate U (diagonal ![m,m,s])) :
    ∀ᶠ y in 𝓝 c.base.coords,nonplanarProjector (pullMetric (placed c)) m s y →
      ∃ d : V,dot d d=1 ∧ ∀ᶠ q in 𝓝 y,(pullMetric (placed c) q).mulVec d=m • d := by
  obtain ⟨p,bal⟩:=(paired_simple_line_pressures c inc m s).2
  filter_upwards [spec.eventually_nhds,eventually_eventually_nhds.mpr bal,c.openSource.mem_nhds c.hasBase] with y sp b mem act
  have reg:=c.smooth.contDiffAt (c.openSource.mem_nhds mem)
  obtain ⟨d,unit,seed⟩:=rank_one_axis_of_development ds pm ps ds (reg.of_le (by decide))
    (fun i j=>(material_gram_smooth c mem i j).of_le (by decide)) sp (Filter.Eventually.of_forall fun z=>reconstruct_line_strain m s ds _) b act
  exact ⟨d,unit,seed.mono fun _ h=>(projector_kernel_iff m s ds _ _).mp h⟩

/-- Analyticity of the forward placement gives analytic Gram entries
in the original material chart, without differentiating any eigenframe. -/
theorem material_gram_analytic {F : V→V} {x : V} (an : AnalyticAt ℝ F x) (i j : Fin 3) :
    AnalyticAt ℝ (fun y=>pullMetric F y i j) x := by
  have col (k h : Fin 3) : AnalyticAt ℝ (fun y=>fderiv ℝ F y (basisVector h) k) x:=
    ((ContinuousLinearMap.proj k : V→L[ℝ]ℝ).analyticAt _).comp (((ContinuousLinearMap.apply ℝ V (basisVector h)).analyticAt _).comp an.fderiv)
  have r:=Finset.univ.analyticAt_sum fun k _=>(col k i).mul (col k j)
  apply r.congr
  filter_upwards [an.eventually_analyticAt] with y h
  simp [pullMetric,chartJac_eq h.differentiableAt,Matrix.mul_apply,jac]

/-- C.5 in the material chart from a single fixed spatial spectrum
and analyticity at the mark. The open planar and accumulating rank-one
cases use the same measured material strain. -/
theorem physical_material_double_axis (c : Chart) (inc : incompressible c) {m s : ℝ} (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ q in 𝓝 (placed c c.base.coords),∃ R : Mat,R.transpose*R=1 ∧ spatialB c q=BlockStress.conjugate R (diagonal ![m,m,s]))
    (an : AnalyticAt ℝ (placed c) c.base.coords) :
    ∃ d : V,dot d d=1 ∧ ∀ᶠ q in 𝓝 c.base.coords,(pullMetric (placed c) q).mulVec d=m • d := by
  have pos (i : Fin 3) : 0<(![m,m,s] : V) i:=by fin_cases i <;> first | exact pm | exact ps
  have mat:=material_spectrum_of_current c _ pos spec
  by_cases active : ∃ᶠ q in 𝓝 c.base.coords,nonplanarProjector (pullMetric (placed c)) m s q
  · obtain ⟨r,pr,good⟩:=Metric.mem_nhds_iff.mp an.eventually_analyticAt
    have ball:=Metric.ball_mem_nhds c.base.coords pr
    obtain ⟨z,h,seed,mem⟩:=(active.and_eventually ((material_rank_one_axis_seeds c inc pm ps ds mat).and ball)).exists
    obtain ⟨d,u,g⟩:=seed h
    have all:=repeated_plane_continuation d m (convex_ball c.base.coords r).isPreconnected mem (fun i j q hq=>material_gram_analytic (good hq) i j) g
    exact ⟨d,u,Filter.mem_of_superset ball all⟩
  · exact planar_axis_of_spacing ds (physical_material_double_spacing c inc pm ps ds mat) (not_frequently.mp active)

end
end Ericksen.Repeated
