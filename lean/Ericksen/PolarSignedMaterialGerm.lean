import Ericksen.MarkedPolarPressureTrace

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- A locally signed principal material director as a vector field in the
physical Cartesian source coordinates of the based chart. -/
def poleDirector {d} (f : BasedFrame d) (i : Fin 3) (x : V) : V :=
  materialColumns f (placed f.chart x) i

/-- The measured signed material directors are differentiable in physical
Cartesian coordinates at the mark of the actual chart. -/
theorem pole_director_differentiable {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (i : Fin 3) : DifferentiableAt ℝ (poleDirector f i) f.chart.base.coords := by
  obtain ⟨P,mark,sub,_,h⟩:=f.system pos inj
  have two : ContDiffAt ℝ 2 (inverseCoord f.chart) f.point:=
    (f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds (sub mark))).of_le (by decide)
  have sm : DifferentiableAt ℝ (fun z=>materialColumns f z i) f.point:=
    ((two.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl).clm_apply ((h.he _ mark i).differentiableAt (by simp))
  change DifferentiableAt ℝ (fun z=>materialColumns f z i) (placed f.chart f.chart.base.coords) at sm
  exact sm.comp f.chart.base.coords ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by simp))

/-- In one neighborhood the very same signed fields are orthonormal and
their dyads agree with all the actual material projectors. -/
theorem pole_director_germ {d} (pos : ∀ i,0<d i) (inj : Function.Injective d) (f : BasedFrame d) :
    ∀ᶠ x in 𝓝 f.chart.base.coords,
      gram (fun i=>poleDirector f i x) (fun _=>1) ∧ ∀ i,
        materialProjectorStress d (placed f.chart) i x=vecMulVec (poleDirector f i x) (poleDirector f i x) := by
  filter_upwards [based_meridian_rebase f] with x h
  obtain ⟨hx,g,ch,axes⟩:=h
  have id (i) : materialColumns g g.point i=poleDirector f i x:=by
    simp only [poleDirector,materialColumns,BasedFrame.point,ch,axes];rfl
  have atg:= (marked_director_grams g pos inj).1
  refine ⟨by simpa only [←id] using atg,fun i=>?_⟩
  rw [←id]
  have eq:=material_projector_at_mark g pos inj i
  simpa only [ch] using eq

/-- Differentiating constant pairings of the signed directors makes their
connection skew in the director indices, including repeated labels. -/
theorem pole_director_connection_skew {d} (pos : ∀ i,0<d i) (inj : Function.Injective d) (f : BasedFrame d)
    (i j : Fin 3) (v : V) :
    let p:=f.chart.base.coords
    dot (fderiv ℝ (poleDirector f i) p v) (poleDirector f j p)+
      dot (poleDirector f i p) (fderiv ℝ (poleDirector f j) p v)=0 := by
  intro p
  have eq : (fun x=>dot (poleDirector f i x) (poleDirector f j x)) =ᶠ[𝓝 p]
      fun _=>if i=j then (1:ℝ) else 0:=(pole_director_germ pos inj f).mono fun x h=>h.1 i j
  have h:=Tilt.dot_derivative (fun _=>v) _ _ (pole_director_differentiable pos inj f i) (pole_director_differentiable pos inj f j)
  change fderiv ℝ _ p v=_ at h
  rw [eq.fderiv_eq,fderiv_const] at h
  exact h.symm

end
end Ericksen.Plane.Dilation
