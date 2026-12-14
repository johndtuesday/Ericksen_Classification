import Ericksen.FullyTwistingPhysicalExclusion
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Metric Local Cartesian Phase Frame Compatibility Matrix CylinderModes

/-- If two real analytic scalar germs have zero product, one factor vanishes
on a full neighborhood of the mark. -/
theorem pole_analytic_zero_factor {A B : V→ℝ} {x : V} (a : AnalyticAt ℝ A x) (b : AnalyticAt ℝ B x)
    (zero : ∀ᶠ z in 𝓝 x,A z*B z=0) : (∀ᶠ z in 𝓝 x,A z=0) ∨ (∀ᶠ z in 𝓝 x,B z=0) := by
  by_cases az : ∀ᶠ z in 𝓝 x,A z=0
  · exact Or.inl az
  right
  obtain ⟨r,pr,all⟩:=Metric.mem_nhds_iff.mp (a.eventually_analyticAt.and (b.eventually_analyticAt.and zero))
  obtain ⟨y,hy,nz⟩ : ∃ y∈ball x r,A y≠0:=by
    by_contra! none
    exact az (mem_of_superset (ball_mem_nhds x pr) (fun z hz=>none z hz))
  have germ : B =ᶠ[𝓝 y] fun _=>0:=by
    filter_upwards [isOpen_ball.mem_nhds hy,(all hy).1.continuousAt.eventually_ne nz] with z hz hn
    exact (mul_eq_zero.mp (all hz).2.2).resolve_left hn
  have van:=(show AnalyticOnNhd ℝ B (ball x r) from fun _ hz=>(all hz).2.1).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v:=(0:ℝ))) (convex_ball x r).isPreconnected hy germ
  exact mem_of_superset (ball_mem_nhds x pr) fun _ hz=>van hz

/-- Analytic principal columns give analytic signed twist, with the frame
orientation and both differentiated bracket directions retained. -/
theorem pole_signed_twist_analytic {A : V→Mat} {x : V}
    (reg : ∀ i,AnalyticAt ℝ (principalColumn A i) x) (j : Fin 3) : AnalyticAt ℝ (principalTwist A j) x := by
  let e:=principalColumn A
  have dir (i k : Fin 3) : AnalyticAt ℝ (fun y=>fderiv ℝ (e i) y (e k y)) x :=
    ((ContinuousLinearMap.id ℝ (V →L[ℝ] V)).analyticAt_bilinear _).comp ((reg i).fderiv.prod (reg k))
  have br : AnalyticAt ℝ (bracket (e (Spectrum.nextIndex j)) (e (Spectrum.lastIndex j))) x :=
    (dir _ _).sub (dir _ _)
  exact Finset.univ.analyticAt_sum fun k _=>(analyticAt_pi_iff.mp (reg j) k).mul (analyticAt_pi_iff.mp br k)

/-- Under the fixed-spectrum dimension bound a single original principal label
has zero signed twist on an entire spatial neighborhood of the mark. -/
theorem dimension_bound_fixed_twist_germ {d : V} (f : BasedFrame d) (pos : ∀ j,0<d j)
    (inj : Function.Injective d) (bound : DimensionBound d) : ∃ j,∀ᶠ z in 𝓝 f.point,principalTwist f.axes j z=0 := by
  let T:=principalTwist f.axes
  have an (j) : AnalyticAt ℝ (T j) f.point:=pole_signed_twist_analytic
    (physical_column_analytic f (isolated_both_rulers pos inj).1 pos inj) j
  have prod : ∀ᶠ z in 𝓝 f.point,T 0 z*(T 1 z*T 2 z)=0:=by
    filter_upwards [dimension_bound_twist_germ f pos inj bound] with z hz
    obtain ⟨i,h⟩:=hz
    change T i z=0 at h
    fin_cases i <;> simp_all
  rcases pole_analytic_zero_factor (an 0) ((an 1).mul (an 2)) prod with h|h
  · exact ⟨0,h⟩
  rcases pole_analytic_zero_factor (an 1) (an 2) h with h|h
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
end
end Ericksen.Plane.Dilation
