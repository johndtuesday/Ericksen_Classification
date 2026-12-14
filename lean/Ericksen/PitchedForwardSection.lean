import Ericksen.ScrewForwardOverlap

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility AmbientGerm

/-- A full Cartesian forward section on a specified source meridian, based on
the original placement and represented pointwise by forward matched frames
of the original spectrum with both original pressure readings. -/
def screwForwardSection {d : V} (f : BasedFrame d) (s t : Generator 0) {c x : V}
    (m : PhysicalMeridian s c x) (S : C(Domain 0,AmbientGerm (meridianMark m (r:=0)))) : Prop :=
  S (meridianBase m m.positive)∈graph (placed f.chart) univ ∧ (∀ u,(S u).base=u) ∧
  ∀ u,∃ h : BasedFrame d,h.chart.base.coords=meridianMark m u ∧ forwardMatch h s t ∧
    forceSlope (placed h.chart) s h.chart.base.coords=forceSlope (placed f.chart) s f.chart.base.coords ∧
    forceSlope (inverseCoord h.chart) t h.point=forceSlope (inverseCoord f.chart) t f.point ∧
    S u∈graph (placed h.chart) univ

/-- Returning from a reciprocal physical representative gives the original
labelled spectrum and interchanges the roles of the two actual generators. -/
theorem reciprocal_return_screw_frame {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : BasedFrame (fun i=>(d i)⁻¹)) (s t : Generator 0) (back : forwardMatch g t s) :
    ∃ h : BasedFrame d,h.chart=reciprocalChart g.chart ∧ forwardMatch h s t := by
  have h := reciprocal_matched_frame g (fun i=>inv_pos.mpr (pos i))
    (fun _ _ e=>inj (inv_injective e)) t s back
  have eq : (fun i=>(d i)⁻¹⁻¹)=d := funext fun i=>inv_inv _
  change ∃ h : BasedFrame (fun i=>(d i)⁻¹⁻¹),h.chart=reciprocalChart g.chart ∧ forwardMatch h s t at h
  rwa [eq] at h

/-- Continue the forward placement as full three-dimensional analytic germs
over every positive radius and every axial height of an actual source meridian.
The two screws may both have drift. -/
theorem physical_forward_screw_section {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) {c : V} (axis : s.rotation (s.field c)=0)
    (push : forwardMatch f s t) (m : PhysicalMeridian s c f.chart.base.coords) :
    ∃ S,screwForwardSection f s t m S := by
  let D := fun i=>(d i)⁻¹
  have pd : ∀ i,0<D i := fun i=>inv_pos.mpr (pos i)
  have ij : Function.Injective D := fun _ _ e=>inj (inv_injective e)
  have spectrum : Spectrum D := ⟨(pd 0).ne',(pd 1).ne',(pd 2).ne',sub_ne_zero.mpr (ij.ne (by decide)),
    sub_ne_zero.mpr (ij.ne (by decide)),sub_ne_zero.mpr (ij.ne (by decide))⟩
  obtain ⟨g,chart,back⟩ := reciprocal_matched_frame f pos inj s t push
  have gpt : g.point=f.chart.base.coords := by
    change placed g.chart g.chart.base.coords=_
    rw [chart,(reciprocal_mark_volume _ f.inc.1).1]
  have out (m' : PhysicalMeridian s c g.point) : ∃ S,screwForwardSection f s t m' S := by
    obtain ⟨S,base,sec_,reps,_⟩ := physical_inverse_section (fixed_spectrum_isolated_brackets D spectrum)
      pd ij g t s ss axis back m' (r:=0) le_rfl m'.positive
    have an := inverse_analytic_at_mark (fixed_spectrum_isolated_brackets D spectrum) pd ij g
    have germ : S (meridianBase m' m'.positive)∈graph (inverseCoord g.chart) univ := by
      rw [base]
      exact (sheet_graph _ (by rwa [meridianMark_base]) _ univ).mpr ⟨mem_univ _,EventuallyEq.rfl⟩
    refine ⟨S,?_,sec_,?_⟩
    · simpa only [chart] using germ
    · intro u
      obtain ⟨b,point,motion,forw,inv,graph_⟩ := reps u
      rw [sec_] at point
      obtain ⟨h,eq,hm⟩ := reciprocal_return_screw_frame pos inj b s t motion
      have hpt : h.point=b.chart.base.coords := by
        change placed h.chart h.chart.base.coords=_
        rw [eq,(reciprocal_mark_volume _ b.inc.1).1]
      refine ⟨h,?_,hm,?_,?_,?_⟩
      · rw [eq]; exact point
      · rw [gpt] at inv
        simpa only [eq,chart] using inv
      · rw [hpt,eq]
        simpa only [chart] using forw
      · simpa only [eq] using graph_
  revert m
  rw [←gpt]
  exact out

end
end Ericksen.Plane.CylinderModes
