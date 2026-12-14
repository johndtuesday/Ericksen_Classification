import Ericksen.PhysicalOrbitModels

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- A nonzero Euclidean column has a positive length and a unit direction. -/
theorem split_unit_column {v : V} (nz : v≠0) : ∃ (s : ℝ) (Z : V),0<s ∧ dot Z Z=1 ∧ v=s • Z := by
  let s:=normRadius v
  have pos : 0<s:=(radial_length_square v).2.2 nz
  refine ⟨s,s⁻¹ • v,pos,?_,by rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]⟩
  change dotProduct (s⁻¹ • v) (s⁻¹ • v)=1
  rw [smul_dotProduct,dotProduct_smul,show dotProduct v v=s^2 from (radial_length_square _).2.1.symm]
  simp only [smul_eq_mul];field_simp [pos.ne'];ring

/-- Euclidean triangularization of the angular and axial columns of a plane.
The prescribed normal column and positive unit volume fix the reciprocal axial
scale of Families 1 and 2. -/
theorem mixed_orbit_frame {M U V' : V} (mu : dot M U=0) (mv : dot M V'=0)
    (vol : dot M (crossProduct U V')=1) :
    ∃ (S : Mat) (α β γ : ℝ),S.transpose*S=1 ∧ S.det=1 ∧ α*β≠0 ∧
      M=α • S.mulVec (basisVector 0) ∧ U=β • S.mulVec (basisVector 1)+γ • S.mulVec (basisVector 2) ∧
      V'=(α*β)⁻¹ • S.mulVec (basisVector 2) := by
  have nz : crossProduct U V'≠0:=fun h=>by simpa [h,dot] using vol
  have nv : V'≠0:=fun h=>nz (by rw [h,map_zero])
  obtain ⟨v,Z,pv,zz,vz⟩:=split_unit_column nv
  let γ:=dot U Z;let W:=U-γ • Z
  have wz : dot W Z=0:=by
    change dotProduct (U-γ • Z) Z=0
    rw [sub_dotProduct,smul_dotProduct,show dotProduct Z Z=1 from zz,smul_eq_mul,mul_one];exact sub_self _
  have nw : W≠0:=by
    intro h
    have hu : U=γ • Z:=sub_eq_zero.mp h
    exact nz (by rw [hu,vz,map_smul,LinearMap.map_smul₂,cross_self,smul_zero,smul_zero])
  obtain ⟨β,Y,pb,yy,wy⟩:=split_unit_column nw
  have yz : dot Y Z=0:=by
    change dotProduct W Z=0 at wz
    rw [wy,smul_dotProduct,smul_eq_mul] at wz
    exact (mul_eq_zero.mp wz).resolve_left pb.ne'
  obtain ⟨S,orth,det,sy,sz⟩:=rotation_frame_of_pair Y Z yy zz yz
  let X:=crossProduct Y Z
  have xx : dot X X=1:=by
    change dotProduct (crossProduct Y Z) (crossProduct Y Z)=1
    rw [cross_dot_cross,show dotProduct Z Z=1 from zz,show dotProduct Y Y=1 from yy,show dotProduct Y Z=0 from yz];ring
  have sx : S.mulVec (basisVector 0)=X:=by rw [←basis_cyclic_products.1,←proper_cross_image S orth det,sy,sz]
  have uy : U=β • Y+γ • Z:=(sub_eq_iff_eq_add.mp wy)
  have ux : crossProduct U V'=(β*v) • X:=by
    rw [uy,vz,map_smul,LinearMap.map_add₂,LinearMap.map_smul₂,LinearMap.map_smul₂,cross_self,smul_zero,add_zero,smul_smul,mul_comm]
  let α:=(β*v)⁻¹
  have nzα : α*β≠0:=mul_ne_zero (inv_ne_zero (mul_ne_zero pb.ne' pv.ne')) pb.ne'
  have ax : (α*β)⁻¹=v:=by dsimp [α];field_simp [pv.ne',pb.ne']
  refine ⟨S,α,β,γ,orth,det,nzα,?_,by rw [sy,sz,uy],by rw [ax,sz,vz]⟩
  have proj:=orbit_normal_projection nz mu mv
  have sq : dot ((β*v) • X) ((β*v) • X)=(β*v)^2:=by
    change dotProduct _ _=_;rw [smul_dotProduct,dotProduct_smul,show dotProduct X X=1 from xx];simp only [smul_eq_mul];ring
  rw [vol,ux,sq,smul_smul] at proj
  rw [sx,proj];congr 1
  dsimp [α];field_simp [pb.ne',pv.ne'];ring
end
end Ericksen.Variable
