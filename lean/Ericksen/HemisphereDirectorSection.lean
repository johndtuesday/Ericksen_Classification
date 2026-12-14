import Ericksen.LineProjectorCalculus
import Ericksen.RadialProjectorTransport

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix Phase Frame Cartesian Compatibility Metric

/-- Closed physical hemisphere for the chosen stereographic parametrization. -/
def physicalHemisphere (s : Bool) : Set V := {x | dot x x=1 ∧ 0≤stereoHeight s x}

/-- The two closed hemispheres cover the unit sphere. -/
theorem physical_hemisphere_cover :
    physicalHemisphere false ∪ physicalHemisphere true={x : V | dot x x=1} := by
  ext x
  change (_ ∧ 0≤stereoHeight false x) ∨ (_ ∧ 0≤stereoHeight true x) ↔ _
  simp [stereoHeight,poleTurn,←and_or_left,le_total]

/-- Each physical hemisphere is closed in the ambient Cartesian space. -/
theorem physical_hemisphere_closed (s : Bool) : IsClosed (physicalHemisphere s) := by
  apply (isClosed_eq (show Continuous (fun x : V=>dot x x) by unfold dot;fun_prop) continuous_const).inter
  exact isClosed_le continuous_const ((continuous_apply 2).comp (stereo_turn_smooth s).continuous)

/-- The stereographic coordinate of the matching closed hemisphere always
lies in the closed unit disk, including points on its rim. -/
theorem closed_hemisphere_disk_bound (s : Bool) (x : V) (hx : x∈physicalHemisphere s) :
    ‖stereoCoord s x‖≤1 := by
  rcases eq_or_lt_of_le hx.2 with h|h
  · apply le_of_eq;apply (stereo_height_sign s _).2.mp
    rw [stereo_mark_coordinate s x hx.1 hx.2,h.symm]
  · exact (stereo_coord_interior s x hx.1 h).le

/-- A globally specified line projector with local analytic representatives
has a continuous unit fixed vector on either closed physical hemisphere. -/
theorem hemisphere_unit_director (P : V → Mat) (g : sphereProjectorGerms P) (s : Bool) :
    ∃ u : V → V,ContinuousOn u (physicalHemisphere s) ∧
      ∀ x∈physicalHemisphere s,dot (u x) (u x)=1 ∧ (P x).mulVec (u x)=u x := by
  let F:=fun z=>Cartesian.linear (P (stereoMark s z))
  have reg : Continuous F:=continuous_iff_continuousAt.mpr fun z=>
    (sphere_projector_operator_regular P g _ (stereo_mark_unit s z)).comp (stereo_mark_continuous s).continuousAt
  have idem (z : ℂ) (_ : ‖z‖≤1) (v : V) : F z (F z v)=F z v:=by
    simpa only [F,Cartesian.linear_apply] using (sphere_projector_image P g _ (stereo_mark_unit s z)).1 v
  obtain ⟨v,one,fixed⟩:=(sphere_projector_image P g _ (stereo_mark_unit s 0)).2
  have nv : v≠0:=by rintro rfl;simp [dot] at one
  obtain ⟨W,cw,points⟩:=disk_projector_section F reg.continuousOn idem v nv (by simpa only [F,Cartesian.linear_apply] using fixed)
  let T:=W ∘ stereoCoord s
  have cv : ContinuousOn T (physicalHemisphere s):=cw.comp (fun x hx=>
    (stereo_coord_smooth_at s x (by linarith only [hx.2])).continuousAt.continuousWithinAt)
    (fun x hx=>by simpa using closed_hemisphere_disk_bound s x hx)
  have data (x : V) (hx : x∈physicalHemisphere s) :
      T x≠0 ∧ (P x).mulVec (T x)=T x:=by
    obtain ⟨n,h⟩:=points _ (closed_hemisphere_disk_bound s x hx)
    exact ⟨n,by simpa only [F,Cartesian.linear_apply,stereo_mark_coordinate s x hx.1 hx.2] using h⟩
  refine ⟨fun x=>(normRadius (T x))⁻¹ • T x,?_,fun x hx=>⟨(radial_projection_unit (data x hx).1).2,?_⟩⟩
  · intro x hx
    have pos:=(radial_projection_unit (data x hx).1).1
    exact (((director_radius_regular pos 1).continuousAt.comp_continuousWithinAt (cv x hx)).inv₀ pos.ne').smul (cv x hx)
  · rw [mulVec_smul,(data x hx).2]

end
end Ericksen.Plane.Dilation
