import Ericksen.UnframedSphereAtlas
import Ericksen.PuncturedCartesianTopology
import Ericksen.PuncturedCoveringMap

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Every covering of the physical unit sphere admits a continuous section
through a prescribed point in its total space. Lift radial normalization
from punctured Cartesian space, then restrict the lift to the unit sphere. -/
theorem marked_sphere_cover_section {M : Type*} [TopologicalSpace M] (q : M → {x : V // dot x x=1})
    (cover : IsCoveringMap q) (a : M) : ∃ s : {x : V // dot x x=1} → M,
      Continuous s ∧ Function.RightInverse s q ∧ s (q a)=a := by
  let U:= {x : V // x≠0}
  let S:= {x : V // dot x x=1}
  let inc (u : S) : U:=⟨u.1,fun eq=>by have h:=u.2;rw [eq] at h;simp [dot] at h⟩
  let N : C(U,S):=⟨fun x=>⟨(normRadius x.1)⁻¹ • x.1,(radial_projection_unit x.2).2⟩,by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (((director_radius_regular (radial_projection_unit x.2).1 1).continuousAt.inv₀
      (radial_projection_unit x.2).1.ne').smul continuousAt_id).comp continuous_subtype_val.continuousAt⟩
  have left (x : S) : N (inc x)=x:=by apply Subtype.ext;simp [N,inc,normRadius,x.2]
  have ci : Continuous inc:=continuous_subtype_val.subtype_mk _
  letI : SimplyConnectedSpace U:=punctured_cartesian_simply_connected 0
  letI : LocPathConnectedSpace U:=(show IsOpen {x : V | x≠0} from isOpen_ne).locPathConnectedSpace
  obtain ⟨lift,⟨start,tracks⟩,_⟩:=cover.existsUnique_continuousMap_lifts N (inc (q a)) a (left (q a)).symm
  exact ⟨lift ∘ inc,lift.continuous.comp ci,fun x=>(congrFun tracks (inc x)).trans (left x),start⟩

/-- On a complete covering, choose the section through the prescribed
sheet point. Every realizing frame at that point has the same vanishing
principal twist label. The covering may be disconnected. -/
theorem marked_cover_twist_zero {M : Type*} [TopologicalSpace M] {d : V}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (q : M → {x : V // dot x x=1})
    (cov : IsCoveringMap q) (T : M → Mat) (D Y : Generator 1) (center : Y.field 0=0)
    (reps : ∀ b,∃ f : BasedFrame d,physicalSphereSheetAt q T D Y b f) (a : M) :
    ∃ i : Fin 3,∀ f : BasedFrame d,physicalSphereSheetAt q T D Y a f → principalTwist f.axes i f.point=0 := by
  obtain ⟨s,cs,right,start⟩:=marked_sphere_cover_section q cov a
  obtain ⟨i,h⟩:=section_physical_twist_exclusion (isolated_both_rulers pos inj).1 pos inj q T D Y center s cs right
    (fun u=>reps (s u))
  exact ⟨i,by simpa only [start] using h (q a)⟩

/-- On a nonempty preconnected covering sheet the same label works at
every point in the total space. Uniqueness of lifts makes the section
through the marked point a left inverse as well. -/
theorem connected_cover_twist_exclusion {M : Type*} [TopologicalSpace M] [PreconnectedSpace M] {d : V}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (q : M → {x : V // dot x x=1})
    (cov : IsCoveringMap q) (T : M → Mat) (D Y : Generator 1) (center : Y.field 0=0)
    (a : M) (reps : ∀ b,∃ f : BasedFrame d,physicalSphereSheetAt q T D Y b f) :
    ∃ i : Fin 3,∀ b,∀ f : BasedFrame d,physicalSphereSheetAt q T D Y b f → principalTwist f.axes i f.point=0 := by
  obtain ⟨s,cs,right,start⟩:=marked_sphere_cover_section q cov a
  have left : s ∘ q=id:=cov.eq_of_comp_eq (cs.comp cov.continuous) continuous_id
    (by funext v;exact right (q v)) a start
  obtain ⟨i,h⟩:=section_physical_twist_exclusion (isolated_both_rulers pos inj).1 pos inj q T D Y center s cs right
    (fun u=>reps (s u))
  refine ⟨i,fun b=>?_⟩
  simpa only [show s (q b)=b from congrFun left b] using h (q b)
end
end Ericksen.Plane.Dilation
