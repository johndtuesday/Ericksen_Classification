import Ericksen.CommonInverseBall

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix OrbitPair

/-- The characteristic determinant of a strain in an orthogonal physical
eigenframe factors into its three fixed spectral entries. -/
theorem frame_pencil_det (U : Mat) (d : Vec 3) (orth : U.transpose*U=1) (μ : ℝ) :
    (BlockStress.conjugate U (diagonal d)-μ • (1:Mat)).det=∏ i,(d i-μ) := by
  have prod : U*U.transpose=1:=mul_eq_one_comm.mp orth
  have e : BlockStress.conjugate U (diagonal d)-μ • (1:Mat)=U*(diagonal d-μ • 1)*U.transpose := by
    simp [BlockStress.conjugate,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,prod]
  have sub : diagonal d-μ • (1:Mat)=diagonal (fun i => d i-μ) := by
    ext i j; by_cases h : i=j <;> simp [Matrix.diagonal,Matrix.one_apply,h]
  rw [e,sub,det_mul,det_mul,det_diagonal]
  have dd:=congrArg Matrix.det prod
  rw [det_mul,det_one] at dd
  linear_combination (∏ i,(d i-μ))*dd

/-- Every chosen physical eigenvalue is a spectral root as a germ at the
actual finite spatial mark of an original based frame. -/
theorem based_frame_root {d} (g : BasedFrame d) (i : Fin 3) :
    ∀ᶠ y in 𝓝 g.point,(spatialB g.chart y-(d i) • (1:Mat)).det=0 := by
  filter_upwards [g.frame] with y hy
  rw [hy.2.2.1,frame_pencil_det _ _ hy.2.1]
  exact Finset.prod_eq_zero (f:=fun j => d j-d i) (Finset.mem_univ i) (sub_self _)

/-- The squared axial stretch of the actual aligned F5 tangent belongs to
the fixed spectrum of the original finite frames. -/
theorem aligned_axial_index {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    {c} (m : AlignedCylinder c q.u q.v) : ∃ i,d i=m.E^2 := by
  let B:=stateStrain d (rayEndpoint box.flow q.base 0)
  have zero : (0:V)∈box.domain:=mem_ball_self box.flow.time_pos
  obtain ⟨_,orth,str⟩:=q.spectrum pos inj nz 0 zero
  have eig:=tangent_box_principal q pos inj nz 0 zero
  have mass : dot q.u q.u≠0:=fun h => q.material_nonzero (dotProduct_self_eq_zero.mp h)
  rw [show dot q.v q.v /dot q.u q.u=m.E^2 from (div_eq_iff mass).mpr (aligned_speed_ratio m)] at eig
  have ker : (B-m.E^2 • (1:Mat)).mulVec q.v=0 := by
    rw [sub_mulVec,smul_mulVec_assoc,one_mulVec]; exact sub_eq_zero.mpr eig
  have det : (B-m.E^2 • (1:Mat)).det=0 := by
    by_contra h
    have unit:= (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
    exact q.spatial_nonzero ((mulVec_injective_iff_isUnit.mpr unit) (ker.trans (mulVec_zero _).symm))
  dsimp only [B] at det
  rw [str,frame_pencil_det _ _ orth] at det
  obtain ⟨i,_,h⟩:=Finset.prod_eq_zero_iff.mp det
  exact ⟨i,sub_eq_zero.mp h⟩

end
end Ericksen.Plane
