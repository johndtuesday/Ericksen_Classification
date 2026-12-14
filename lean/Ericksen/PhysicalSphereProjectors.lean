import Ericksen.UnsignedSphereExclusion
import Ericksen.ExteriorPrincipalLines
import Ericksen.PhysicalInverseGerms

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix Phase Frame Cartesian Compatibility ScrewExterior
open private Ericksen.Frame.balance_congr from Ericksen.PhysicalTranslationTangent

/-- The signed measured principal columns of an actual frame are analytic
at its mark under the bounded-state inverse-patch theorem. -/
theorem physical_column_analytic {d : V} (f : BasedFrame d) (iso : IsolatedBrackets d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (i : Fin 3) :
    AnalyticAt ℝ (principalColumn f.axes i) f.point := by
  obtain ⟨r,pr,patch⟩:=uniform_inverse_frame_patch d iso pos inj ‖brackets f.state‖ (norm_nonneg _)
  obtain ⟨p⟩:=patch f le_rfl
  apply analyticAt_pi_iff.mpr
  intro j
  simpa only [principalColumn_apply] using
    (p.axes_analytic j i f.point (Metric.mem_ball_self pr)).congr (p.axes_agree.fun_comp (fun M : Mat=>M j i))

/-- The interpolation polynomial extracts the dyad of the measured line
from the germ of the physical Cartesian strain. -/
theorem physical_projector_matches {d : V} (f : BasedFrame d) (inj : Function.Injective d)
    {B : V → Mat} (agree : B =ᶠ[𝓝 f.point] spatialB f.chart) (i : Fin 3) :
    (fun y=>principalProjector d (B y) i) =ᶠ[𝓝 f.point] Tilt.tensor (principalColumn f.axes i) (principalColumn f.axes i) := by
  filter_upwards [agree,f.frame] with y h hy
  rw [h,principalProjector_chart,Spectrum.projector_eq _ _ inj _ _ _ hy.2.1 hy.2.2.1]
  ext a b
  simp [BlockStress.conjugate,mul_apply,diagonal_apply,basisVector,Tilt.tensor,principalColumn_apply]

/-- Every mark on the regular sphere has an actual based deformation with
the given strain germ and the same pair of matched proper generators. -/
def sphereStrainAtlas (d : V) (D Y : Generator 1) (B : V → Mat) : Prop :=
  ∀ x,dot x x=1 → ∃ f : BasedFrame d,f.point=x ∧
    (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) ∧
    B =ᶠ[𝓝 x] spatialB f.chart

/-- An actual matched strain atlas supplies the analytic lines, partition,
pressures and projector commutator. A single twist label vanishes at every
mark in every physical chart realizing the strain germ. -/
theorem physical_sphere_atlas_exclusion {d : V} (iso : IsolatedBrackets d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (D Y : Generator 1) (center : Y.field 0=0)
    (B : V → Mat) (atlas : sphereStrainAtlas d D Y B) :
    ∃ i : Fin 3,∀ f : BasedFrame d,dot f.point f.point=1 → B =ᶠ[𝓝 f.point] spatialB f.chart →
      principalTwist f.axes i f.point=0 := by
  let P (i : Fin 3) (y : V):=principalProjector d (B y) i
  have lines (i) : sphereProjectorGerms (P i):=by
    intro x hx
    obtain ⟨f,rfl,_,eq⟩:=atlas x hx
    exact ⟨_,physical_column_analytic f iso pos inj i,
      (physical_director_pressure_data f inj i).2.1.and (physical_projector_matches f inj eq i)⟩
  have part (x : V) (hx : dot x x=1) : ∀ᶠ y in 𝓝 x,∑ i,P i y=1:=by
    obtain ⟨f,rfl,_,eq⟩:=atlas x hx
    filter_upwards [eventually_all.mpr (physical_projector_matches f inj eq),f.frame] with y h hy
    ext a b
    have orth:=congrArg (fun M : Mat=>M a b) (mul_eq_one_comm.mp hy.2.1)
    simpa only [P,Matrix.sum_apply,h,Tilt.tensor,principalColumn_apply,mul_apply,transpose_apply] using orth
  have bal (i) (x : V) (hx : dot x x=1) : ∃ p,pressureBalances (P i) p x:=by
    obtain ⟨f,rfl,_,eq⟩:=atlas x hx
    obtain ⟨p,b⟩:=(physical_director_pressure_data f inj i).2.2
    exact ⟨p,Ericksen.Frame.balance_congr (physical_projector_matches f inj eq i) b⟩
  have move (i) (x : V) (hx : dot x x=1) : ∀ᶠ y in 𝓝 x,projectorCorotatesAt Y (P i) y:=by
    obtain ⟨f,rfl,push,eq⟩:=atlas x hx
    obtain ⟨reg,unit,_⟩:=physical_director_pressure_data f inj i
    filter_upwards [reg.eventually (by decide),eventually_eventually_nhds.mpr unit,
      eventually_eventually_nhds.mpr (physical_projector_matches f inj eq i),
      physical_director_corotation f D Y pos inj push i] with y hy hu he hc
    exact (projector_corotation_iff_director Y _ _ y (hy.differentiableAt (by decide)) hu he).mpr hc
  obtain ⟨i,h⟩:=unsigned_sphere_twist_exclusion P Y center lines part bal move
  exact ⟨i,fun f hx eq=>h f.point hx f.axes (f.frame.mono fun _ h=>h.2.1)
    (fun j=>(physical_column_analytic f iso pos inj j).differentiableAt) (physical_projector_matches f inj eq i)⟩

end
end Ericksen.Plane.Dilation
