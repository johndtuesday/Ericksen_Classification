import Ericksen.UnitSphereDevelopment

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The forward local laws on the punctured source imply global bijectivity
between punctured spaces. The physical inverse requires no marked fiber
or topological hypothesis. -/
theorem single_sheet_punctured_placement (F : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (data : puncturedLocalPlacement F Y D q) : puncturedVolumePlacement F Y D q p :=
  punctured_volume_of_simple_connectivity F Y D q p U T g c cy cd ou du ot dt sg sc data (punctured_cartesian_simply_connected p)

/-- The radial extension of the unit-section germs is a bijective
volume-preserving placement with the matched differential everywhere
away from the centers. It agrees with the supplied Cartesian germs. -/
theorem single_sheet_unit_development (F : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (data : unitSpherePlacement F Y D q) :
    let A:=unitSphereDevelopment F Y D q p
    puncturedVolumePlacement A Y D q p ∧ ∀ a,a≠q → centeredLogRadius q a=0 → A =ᶠ[𝓝 a] F := by
  refine ⟨single_sheet_punctured_placement _ Y D q p U T g c cy cd ou du ot dt sg sc (unit_development_local_placement F Y D q p cy cd data),?_⟩
  intro a na ua;obtain ⟨reg,_,law⟩:=data a na ua
  exact unit_development_agrees F Y D q p a cy cd na ua (((reg.eventually (by norm_num)).mono fun _ h=>h.differentiableAt (by decide)).and law)

/-- A globally matched physical development is determined throughout the
punctured space by its values on the whole unit section. -/
theorem unit_development_unique (F A : V→V) (Y D : Generator 1) (q p : V)
    (cy : Y.field q=0) (cd : D.field p=0) (data : puncturedLocalPlacement A Y D q)
    (agree : ∀ a,a≠q → centeredLogRadius q a=0 → A a=F a) :
    ∀ x,x≠q → A x=unitSphereDevelopment F Y D q p x := by
  intro x nx
  let a:=unitOrbitFoot Y q x;let t:=centeredLogRadius q x
  obtain ⟨na,ua,hit⟩:=unit_orbit_foot_data Y q x cy nx
  change properRay Y q a t=x at hit
  have ray (s : ℝ) := proper_ray_time Y q a cy s
  have pair : Set.EqOn (fun s=>A (properRay Y q a s)) (properRay D p (A a)) univ:=by
    apply proper_trajectory_unique D p cd isOpen_univ isPreconnected_univ (mem_univ 0)
    · intro s _;have pt:=data _ (orbit_centered_time Y q a s na).1
      exact pt.2.2 ▸ (pt.1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (ray s).2
    · exact fun s _=>(proper_ray_time D p _ cd s).2
    · dsimp only;rw [(ray 0).1,(proper_ray_time D p _ cd 0).1]
  have eq:=pair (mem_univ t)
  change A (properRay Y q a t)=properRay D p (A a) t at eq
  rwa [hit,agree a na ua] at eq

end
end Ericksen.Plane.Dilation
