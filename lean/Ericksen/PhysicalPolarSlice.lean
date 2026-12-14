import Ericksen.MatchedRotationPoses
import Ericksen.PhysicalForwardMeridian
import Ericksen.HalfPlanePolarLift

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix OrbitPair Meridian ScrewExterior

/-- A physical normalized chart determines an analytic radius, height and
real angular phase on the whole positive meridian, with exact agreement of
the zero-longitude slice on a neighborhood of its specified mark. -/
theorem physical_global_polar_slice {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) {w v r : ℝ} (pw : 0<w) (nv : v≠0) (pr : 0<r)
    (mark : f.chart.base.coords=meridianEmbedding ![r,0])
    (push : forwardMatch f (axisRotation w) (axisRotation v)) :
    ∃ R Z ψ : P → ℝ,AnalyticOnNhd ℝ R {y | 0<y 0} ∧ AnalyticOnNhd ℝ Z {y | 0<y 0} ∧
      AnalyticOnNhd ℝ ψ {y | 0<y 0} ∧ (∀ y : P,0<y 0 → 0<R y) ∧
      (placed f.chart ∘ meridianEmbedding =ᶠ[𝓝 (![r,0]:P)] fun y => cyl (R y) (v*ψ y) (Z y)) := by
  obtain ⟨F,an,off,home⟩ := physical_forward_meridian_slice f pos inj pw pr mark push
  obtain ⟨R,θ,Z,aR,aθ,aZ,polar⟩ := half_plane_cartesian_polar an (fun y hy => by
    by_contra! h
    simpa [h.1,h.2] using off y hy)
  refine ⟨R,Z,fun y=>θ y/v,aR,aZ,fun y hy => (aθ y hy).div analyticAt_const nv,fun y hy => (polar y hy).1,?_⟩
  have near : ∀ᶠ y in 𝓝 (![r,0]:P),0<y 0 := (continuousAt_apply (x:=(![r,0]:P)) (i:=(0:Fin 2))).eventually (lt_mem_nhds pr)
  filter_upwards [home,near] with y eq hy
  rw [←eq,(polar y hy).2]; congr 1
  field_simp

end
end Ericksen.Plane.CylinderModes
