import Ericksen.EscapingSourceRadii

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix Compatibility ScrewExterior AmbientGerm
open scoped ContDiff

/-- The Cartesian derivative of the forward placement at its material mark
is the adjugate of the measured inverse derivative at its spatial mark. -/
theorem physical_forward_adjugate_at_mark {d : V} (h : BasedFrame d) :
    (jac (inverseCoord h.chart) h.point).adjugate=jac (placed h.chart) h.chart.base.coords := by
  have J := chart_forward_inverse_matrix h.chart (h.chart.mapsTo _ h.chart.hasBase)
  have det := ((inverse_strain_germ h.chart h.inc.1).self_of_nhds).1
  have base : inverseCoord h.chart h.point=h.chart.base.coords := congrArg Material.coords (h.chart.leftInv _ h.chart.hasBase)
  change jac (placed h.chart) (inverseCoord h.chart h.point)*jac (inverseCoord h.chart) h.point=1 at J
  rw [base] at J
  exact (forward_eq_adjugate J det).symm

/-- One continuous material position and forward deformation gradient
on the continued target meridian agree at every label with every physical
representative of its inverse germ. No global forward inverse is assumed. -/
theorem section_material_jacobian {d : V} {r : ℝ} (g : BasedFrame d)
    (s t : Generator 0) {q : V} (m : PhysicalMeridian t q g.point)
    (S : C(Domain r,AmbientGerm (meridianMark m (r:=r)))) (sec_ : ∀ u,(S u).base=u)
    (phys : ∀ u,PhysicallyRepresented g s t m (S u)) :
    ∃ D : C(Domain r,V × Mat),∀ u (h : BasedFrame d),ExteriorWitness g s t m S u h →
      D u=(h.chart.base.coords,jac (placed h.chart) h.chart.base.coords) := by
  let read (F : V → V) (y : V) : V × Mat := (F y,(jac F y).adjugate)
  obtain ⟨D,near⟩ := local_reading_of_section S sec_ read (by
    intro F G x same
    change (F x,(jac F x).adjugate)=(G x,(jac G x).adjugate)
    have jeq : jac F x=jac G x := by unfold jac; rw [same.fderiv_eq]
    rw [same.self_of_nhds,jeq])
  have reg (h : BasedFrame d) : ContinuousAt (read (inverseCoord h.chart)) h.point := by
    let F := inverseCoord h.chart
    have sm : ContDiffAt ℝ ∞ F h.point :=
      h.chart.smoothInverse.contDiffAt (h.chart.openTarget.mem_nhds (h.chart.mapsTo _ h.chart.hasBase))
    have J : ContinuousAt (jac F) h.point := by
      apply continuousAt_pi.mpr; intro i; apply continuousAt_pi.mpr; intro j
      change ContinuousAt (fun x => fderiv ℝ F x (basisVector j) i) _
      exact (continuous_apply i).continuousAt.comp (g:=fun z : V => z i)
        (((sm.fderiv_right (m:=0) (by simp)).clm_apply contDiffAt_const).continuousAt)
    exact sm.continuousAt.prodMk ((continuous_id.matrix_adjugate.continuousAt).comp J)
  have cont : Continuous D := continuous_iff_continuousAt.mpr fun u => by
    obtain ⟨h,wit⟩ := exterior_witness_exists g s t m S sec_ phys u
    have local_ := reg h
    rw [wit.1] at local_
    exact (local_.comp (meridianMark_continuous m r).continuousAt).congr (near u _ wit.2.2.2.2).symm
  refine ⟨⟨D,cont⟩,fun u h wit => ?_⟩
  change D u=_
  rw [(near u _ wit.2.2.2.2).self_of_nhds]
  change (inverseCoord h.chart (meridianMark m u),(jac (inverseCoord h.chart) (meridianMark m u)).adjugate)=_
  rw [←wit.1,physical_forward_adjugate_at_mark h]
  exact Prod.ext (congrArg Material.coords (h.chart.leftInv _ h.chart.hasBase)) rfl

end
end Ericksen.Plane.CylinderModes
