import Ericksen.PolarFinitePhaseVector

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The original Cartesian coordinate of a developed unit-shell point is the
marked material point used by the shell section, at its precise lifted label. -/
theorem pole_unit_material_point (c : MaterialCircleBand) (sc : c.sourceCenter=0)
    (U : Mat) (ort : U.transpose*U=1) (det : U.det=1) (ω : ℝ)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2)) (z : shellStrip) :
    U.mulVec (tubeLogPosition (poleUnitLabel z))=materialShellMark c.sourceCenter U 1 z := by
  have p:=(tube_shell_parametrization c sc U ort det ω spin).2 (poleUnitLabel z)
  rw [pole_unit_polar,pole_unit_shell] at p
  simpa [properRay,rotation_zero] using p.symm

/-- Equal ambient placement germs yield the same relative connection on a plane. -/
theorem pole_phase_germ_congr (F H : V→V) (Y D : Generator 1) (x : V) (eq : F =ᶠ[𝓝 x] H) :
    poleCartesianPhase F Y D x=poleCartesianPhase H Y D x := by
  simp only [poleCartesianPhase,eq.self_of_nhds,eq.fderiv_eq (𝕜:=ℝ)]

/-- At a shell label any physical representative of the section gives the
same two vector components as the actual developed chart. -/
theorem pole_unit_phase_components {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (ort : U.transpose*U=1) (z : shellStrip) (f : BasedFrame d)
    (base : U.mulVec (tubeLogPosition (poleUnitLabel z))=f.chart.base.coords)
    (mark : (S z).base=f.chart.base.coords) (gr : S z∈graph (placed f.chart) univ) :
    poleDevelopedCartesian g (poleUnitLabel z)=polePlaneComponents U (poleRelativeVector
      (placed f.chart) c.material c.spatial f.chart.base.coords) := by
  let x:=tubeLogPosition (poleUnitLabel z)
  obtain ⟨h,member,rep⟩:=pole_unit_development g z
  have same : placed h.chart =ᶠ[𝓝 f.chart.base.coords] placed f.chart:=by
    simpa only [id,mark] using Germ.coe_eq.mp (member.2.symm.trans gr.2)
  have eq : placed (g.frame (poleUnitLabel z)).chart =ᶠ[𝓝 x] (placed f.chart ∘ U.mulVec):=by
    rw [rep];apply same.comp_tendsto
    rw [←base];exact (Cartesian.linear U).continuous.continuousAt.tendsto
  have df : DifferentiableAt ℝ (placed f.chart) (U.mulVec x):=by
    rw [show U.mulVec x=_ from base]
    exact (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by decide)
  funext i
  change poleCartesianPhase _ _ _ x (basisVector i)=_
  rw [pole_phase_germ_congr _ _ _ _ _ eq,pole_posed_phase_read _ _ _ _ ort _ df]
  rw [show U.mulVec x=_ from base];rfl

/-- On every lifted label, one actual shell vector gives both the shell
reading and the developed Cartesian phase, including its full rotation and
the inverse exponential length factor. -/
theorem pole_developed_vector_transport {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (sc : c.sourceCenter=0)
    (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (track : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z) (y : V) :
    let z:=tubeShellLabel ω y
    let t:=tubeLogPolar y 1
    ∃ v : V,poleDevelopedCartesian g (poleUnitLabel z)=polePlaneComponents U v ∧
      poleDevelopedCartesian g y=polePlaneComponents U ((Real.exp t)⁻¹ •
        (rotationMatrix (sphereRotation 0 c.material.spin) t).mulVec v) := by
  intro z t
  obtain ⟨f,base,gr,rep⟩:=g.shell y
  have hit : properRay c.material 0 f.chart.base.coords t=U.mulVec (tubeLogPosition y):=by
    rw [base];exact (tube_shell_parametrization c sc U ort det ω spin).2 y
  obtain ⟨h,mh,ph⟩:=finite_similarity_chart f pos inj c.material c.spatial 0 q t
  have peq : placed h.chart=polarTransport c.material c.spatial q t (placed f.chart):=ph
  have hc : h.chart.base.coords=U.mulVec (tubeLogPosition y):=mh.trans hit
  have df : DifferentiableAt ℝ (placed h.chart) (U.mulVec (tubeLogPosition y)):=by
    rw [←hc];exact (h.chart.smooth.contDiffAt (h.chart.openSource.mem_nhds h.chart.hasBase)).differentiableAt (by decide)
  refine ⟨poleRelativeVector (placed f.chart) c.material c.spatial f.chart.base.coords,?_,?_⟩
  · exact pole_unit_phase_components g ort z f ((pole_unit_material_point c sc U ort det ω spin z).trans base.symm)
      ((track z).trans base.symm) gr
  · have v:=pole_chart_relative_transport f h c.material c.spatial q t (sc ▸ c.source_zero) cd mh (.of_eq peq)
    rw [←v]
    funext i
    change poleCartesianPhase (placed (g.frame y).chart) _ _ _ (basisVector i)=_
    rw [rep,←peq,pole_posed_phase_read _ _ _ _ ort _ df,←hc];rfl

/-- Exact finite shell transport of the measured transverse amplitude for
every developed point, every real time and every original winding. -/
theorem pole_developed_shell_amplitude {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (sc : c.sourceCenter=0)
    (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (track : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z) : PoleShellAmplitudeLaw g := by
  intro y
  obtain ⟨v,atShell,atPoint⟩:=pole_developed_vector_transport pos inj g sc cd ort det spin track y
  rw [atShell,atPoint,pole_plane_amplitude_smul _ _ _ (inv_nonneg.mpr (Real.exp_pos _).le),
    pole_fixed_axis_amplitude U _ ort (orthogonal ..) (pole_spin_fixed_ruler _ U ω spin _) v]
  field_simp

end
end Ericksen.Plane.Dilation
