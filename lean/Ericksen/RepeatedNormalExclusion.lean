import Ericksen.CylinderAreaTrace
import Ericksen.CylinderGramPrimitive
import Ericksen.RegularDirectorVolume
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- At a nonaxis mark the physical squared radius has a nonzero
directional derivative, including for a cylinder with negative signed radius. -/
theorem cylinder_radius_regular {Z C z : V} (pos : 0<dot (cylinderTurn Z C z) (cylinderTurn Z C z)) :
    fderiv ℝ (fun y=>dot (cylinderTurn Z C y) (cylinderTurn Z C y)) z (z-C)≠0 := by
  let W:=cylinderTurn Z C
  have h:=Ericksen.Tilt.dot_derivative (fun _=>z-C) W W (cylinderTurn_jet Z C z).differentiableAt (cylinderTurn_jet Z C z).differentiableAt
  change fderiv ℝ (fun y=>dot (W y) (W y)) z (z-C)=dot (fderiv ℝ W z (z-C)) (W z)+dot (W z) (fderiv ℝ W z (z-C)) at h
  rw [(cylinderTurn_jet Z C z).fderiv] at h
  change _=dot (W z) (W z)+dot (W z) (W z) at h
  change 0<dot (W z) (W z) at pos
  rw [h];positivity

/-- Proposition B.16 on the original regular physical patch. The two
commuting reference generators, determinant, Gram determinant, and
tangential trace are all derived from the strain and its force profile. -/
theorem physical_repeated_normal_exclusion {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) : False := by
  obtain ⟨Z,C,A,B,zz,comm,cols⟩:=physical_commuting_cylinder_pair patch
  let f:=inverseCoord c;let W:=cylinderTurn Z C;let r:=fun x=>dot (W x) (W x)
  let E:=fun x=>dot (A.field (f x)) (A.field (f x))
  let F:=fun x=>dot (A.field (f x)) (B.field (f x))
  let H:=fun x=>dot (B.field (f x)) (B.field (f x))
  have flow : ∀ᶠ x in 𝓝 z,DifferentiableAt ℝ f x ∧ (jac f x).det=1 ∧
      fderiv ℝ f x Z=A.field (f x) ∧ fderiv ℝ f x (W x)=B.field (f x):=by
    filter_upwards [cols,repeated_patch_inverse_volume patch,c.openTarget.mem_nhds patch.1] with x col det hx
    exact ⟨(c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hx)).differentiableAt (by decide),det,col.2.2⟩
  have spec : ∀ᶠ x in 𝓝 z,0<r x ∧ 0<u x ∧ E x*H x-(F x)^2=r x*u x ∧ E x+H x/r x=(u x)⁻¹+(u x)^2:=by
    filter_upwards [cols,patch.2.2.2.2,c.openTarget.mem_nhds patch.1] with x col ph hx
    have zw : dot Z (W x)=0:=dot_self_cross Z (x-C)
    have mtr:=physical_inverse_director_metric c hx ph.1.ne' ph.2.2.1 ph.2.2.2.2.1
    have read:=cylinder_tangential_spectrum ph.1.ne' zz zw col.1.ne' ph.2.2.1 col.2.1 (fderiv ℝ f x) mtr
    exact ⟨col.1,ph.1,by simpa only [col.2.2.1,col.2.2.2,f,W,r,E,F,H] using read⟩
  have ind : crossProduct (A.field (f z)) (B.field (f z))≠0:=by
    intro fail
    have h:=cross_dot_cross (A.field (f z)) (B.field (f z)) (A.field (f z)) (B.field (f z))
    rw [fail,zero_dotProduct,dotProduct_comm (B.field (f z)) (A.field (f z))] at h
    change 0=E z*H z-F z*F z at h
    obtain ⟨pr,pu,e,_⟩:=spec.self_of_nhds
    rw [←sq,e] at h;exact (mul_pos pr pu).ne' h.symm
  obtain ⟨L,M,N,rank,slopes⟩:=commuting_gram_slopes comm ind
  obtain ⟨a,aa⟩:=orbit_gram_primitive flow (fun y=>(slopes y).1) (fun y=>(slopes y).1)
  obtain ⟨b,bb⟩:=orbit_gram_primitive flow (fun y=>(slopes y).2.2.1) (fun y=>(slopes y).2.1)
  obtain ⟨h,hh⟩:=orbit_gram_primitive flow (fun y=>(slopes y).2.2.2) (fun y=>(slopes y).2.2.2)
  have dw:=(cylinderTurn_jet Z C z).differentiableAt
  have ct : ContinuousAt r z:=((lower.differentiableAt.comp z dw).clm_apply dw).continuousAt
  have flat:=affine_orbit_gram_return (u:=u) (a:=a) (b:=b) (c:=h) ct (cylinder_radius_regular cols.self_of_nhds.1) rank (by
    filter_upwards [spec,aa,bb,hh] with x sp a' b' h'
    change E x=a-L*r x at a';change F x=b-M*r x at b';change H x=h-N*r x at h'
    simpa only [←a',←b',←h'] using sp)
  have eq : u =ᶠ[𝓝 z] fun _=>u z:=flat
  apply patch.2.2.2.1
  ext i;change fderiv ℝ u z (basisVector i)=0
  rw [eq.fderiv_eq,fderiv_const];rfl
end
end Ericksen.Variable
