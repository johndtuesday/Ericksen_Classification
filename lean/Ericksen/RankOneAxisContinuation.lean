import Ericksen.PhysicalRankOneAxis
import Ericksen.RepeatedPlaneContinuation
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase
  Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.OneTwist
open scoped ContDiff
noncomputable section

/-- A fixed unit axis at a nonplanar mark follows from the one measured
projector pressure and flat uniaxial development. This form can be used at
nearby marks without assuming simultaneous equilibrium for all trial laws. -/
theorem rank_one_axis_of_development {A : V→Mat} {Φ : V→V} {m s a b : ℝ} {x : V} {p : V→ℝ}
    (ds : m≠s) (pa : 0<a) (pb : 0<b) (ab : a≠b) (reg : ContDiffAt ℝ 3 Φ x)
    (sm : ∀ i j,ContDiffAt ℝ 4 (fun y=>A y i j) x)
    (spec : ∀ᶠ q in 𝓝 x,∃ U : Mat,U.transpose*U=1 ∧ A q=BlockStress.conjugate U (diagonal ![m,m,s]))
    (metric : ∀ᶠ q in 𝓝 x,pullMetric Φ q=a • (1:Mat)+(b-a) • simpleLineProjector m s (A q))
    (bal : pressureBalances (fun q=>simpleLineProjector m s (A q)) p x) (active : nonplanarProjector A m s x) :
    ∃ d : V,dot d d=1 ∧ ∀ᶠ q in 𝓝 x,(simpleLineProjector m s (A q)).mulVec d=0 := by
  have h:=double_rulings_from_development ds pa pb ab reg (fun i j=>(sm i j).of_le (by decide)) spec metric bal active
  exact physical_parallel_of_cone sm (physical_cone_of_ruling pa pb ab reg metric
    (physical_ruling_alternative_of_chart (physical_ruled_chart_of_germ h)))

/-- A single projector-pressure germ and one spectral germ at the original
mark supply a fixed-axis seed at every sufficiently close nonplanar point. -/
theorem current_rank_one_axis_seeds (c : Chart) (inc : incompressible c) {m s : ℝ} (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ q in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧ spatialB c q=BlockStress.conjugate U (diagonal ![m,m,s])) :
    ∀ᶠ y in 𝓝 (placed c c.base.coords),nonplanarProjector (spatialB c) m s y →
      ∃ d : V,dot d d=1 ∧ ∀ᶠ q in 𝓝 y,(simpleLineProjector m s (spatialB c q)).mulVec d=0 := by
  have hy:=c.mapsTo _ c.hasBase
  obtain ⟨p,bal⟩:=(paired_simple_line_pressures c inc m s).1
  have met : ∀ᶠ q in 𝓝 (placed c c.base.coords),pullMetric (inverseCoord c) q=(m*s) • (1:Mat)+(m^2-m*s) • simpleLineProjector m s (spatialB c q):=by
    filter_upwards [spec,inverse_gram_strain_germ c inc.1] with q ⟨U,g,h⟩ b
    exact b.trans (adjugate_double_strain ds g h)
  filter_upwards [spec.eventually_nhds,met.eventually_nhds,eventually_eventually_nhds.mpr bal,c.openTarget.mem_nhds hy] with y sp g b mem
  have reg : ContDiffAt ℝ ∞ (inverseCoord c) y:=c.smoothInverse.contDiffAt (c.openTarget.mem_nhds mem)
  apply rank_one_axis_of_development ds (mul_pos pm ps) (sq_pos_of_pos pm) _ (reg.of_le (by decide)) (fun i j=>(strain_entries_smooth c y mem i j).1.of_le (by decide)) sp g b
  intro eq;apply ds;apply mul_left_cancel₀ pm.ne';nlinarith only [eq]

/-- The rank-changing case of Proposition C.5 when nonplanar points
accumulate at the physical mark. Only the analytic-return step uses the
stated analyticity of the placement on the connected inverse chart. -/
theorem current_axis_of_frequent_rank_one (c : Chart) (inc : incompressible c) {m s : ℝ} (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ q in 𝓝 (placed c c.base.coords),∃ R : Mat,R.transpose*R=1 ∧ spatialB c q=BlockStress.conjugate R (diagonal ![m,m,s]))
    {U : Set V} (sub : U⊆c.target) (connected : IsPreconnected U) (base : U∈𝓝 (placed c c.base.coords))
    (analytic : ∀ y∈U,AnalyticAt ℝ (placed c) (inverseCoord c y))
    (active : ∃ᶠ q in 𝓝 (placed c c.base.coords),nonplanarProjector (spatialB c) m s q) :
    ∃ d : V,dot d d=1 ∧ ∀ q∈U,(spatialB c q).mulVec d=m • d := by
  have seeds:=current_rank_one_axis_seeds c inc pm ps ds spec
  obtain ⟨q,h,good,mem⟩:=(active.and_eventually (seeds.and base)).exists
  obtain ⟨d,unit,loc⟩:=good h
  exact ⟨d,unit,repeated_plane_continuation d m connected mem (spatial_strain_analytic c sub analytic) (loc.mono fun _ z=>(projector_kernel_iff m s ds _ _).mp z)⟩

end
end Ericksen.Repeated
