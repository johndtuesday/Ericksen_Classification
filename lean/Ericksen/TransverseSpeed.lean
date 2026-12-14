import Ericksen.AngularSpeed

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Cartesian Phase Frame

private theorem frame_reading (m : Motion) (w : V) (i : Fin 3) :
    dot w (m.Q.mulVec (basisVector i))=m.Q.transpose.mulVec w i := by
  change dotProduct w (m.Q.mulVec _)=_
  rw [dotProduct_mulVec,←mulVec_transpose]
  simp [dotProduct,basisVector]

private theorem frame_square (m : Motion) (w : V) :
    dot (m.Q.transpose.mulVec w) (m.Q.transpose.mulVec w)=dot w w := by
  change dotProduct _ _=_
  rw [dotProduct_mulVec,←mulVec_transpose,transpose_transpose,mulVec_mulVec,mul_eq_one_comm.mp m.orthogonal,one_mulVec]
  rfl

/-- The sum of the two squared speed coefficients in the actual F5 plane is
four times its squared scale times the squared centripetal speed at the limit. -/
theorem transverse_speed_square (g : Generator 0) (m : Motion) (Y : V) (σ r : ℝ)
    (nz : σ≠0) (axis : Y=σ • m.Q.mulVec (basisVector 2)) :
    let G:=gradientCoeffs Y g.rotation (cylinderPlane m r)
    G 0^2+G 1^2=4*r^2*dot (g.rotation Y) (g.rotation Y) := by
  let w:=g.rotation Y; let q:=m.Q.transpose.mulVec w
  have axial : q 2=0 := by
    have eq : dot w Y=0 := by
      have sk:=g.skew Y Y
      rw [show dot Y (g.rotation Y)=dot (g.rotation Y) Y from dotProduct_comm _ _] at sk
      change dot (g.rotation Y) Y=0; linarith
    rw [axis] at eq
    change dotProduct w (σ • _)=0 at eq
    rw [dotProduct_smul,smul_eq_mul] at eq
    exact (frame_reading m w 2).symm.trans ((mul_eq_zero.mp eq).resolve_left nz)
  have column (i : Fin 2) : cylinderPlane m r (basisVector i)=r • m.Q.mulVec (basisVector (i.castLE (by decide) : Fin 3)) := by
    simp only [cylinderPlane,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,Cartesian.linear_apply]
    apply congrArg (fun v : V => r • m.Q.mulVec v)
    funext j; fin_cases i <;> fin_cases j <;> simp [horizontalInclusion_apply,basisVector]
  have coeff (i : Fin 2) : gradientCoeffs Y g.rotation (cylinderPlane m r) i= -2*r*q (i.castLE (by decide)) := by
    have sk:=g.skew Y (cylinderPlane m r (basisVector i))
    change dot w (cylinderPlane m r (basisVector i))+_=0 at sk
    rw [column] at sk
    change dotProduct w (r • _) + _=0 at sk
    rw [dotProduct_smul,smul_eq_mul] at sk
    have read:=frame_reading m w (i.castLE (by decide))
    change dotProduct w _=q _ at read
    rw [read] at sk
    change 2*dot Y (g.rotation (cylinderPlane m r (basisVector i)))=_
    rw [column]
    linarith only [sk]
  have square:=frame_square m w
  dsimp only; rw [coeff,coeff]
  change (-2*r*q 0)^2+(-2*r*q 1)^2=4*r^2*dot w w
  change dot q q=dot w w at square
  rw [←square]; simp [dot,Fin.sum_univ_three,axial]; ring

/-- The radial band of the unscaled generator gives an eventual positive
lower bound in the product norm used by the phase theorem. -/
theorem AngularBand.transverse_floor {g p} (band : AngularBand g p) {Y : V}
    (limit : Tendsto (fun n => g.field (p n)) atTop (𝓝 Y)) (m : Motion) (σ r : ℝ)
    (nz : σ≠0) (axis : Y=σ • m.Q.mulVec (basisVector 2)) (pr : 0<r) :
    ∀ᶠ n in atTop,r*dot g.spin g.spin*band.inner/2 <
      ‖gradientCoeffs (g.field (p n)) g.rotation (cylinderPlane m r)‖ := by
  let C:=gradientCoeffs Y g.rotation (cylinderPlane m r)
  let f:=r*(dot g.spin g.spin*band.inner)
  have spin : 0<dot g.spin g.spin:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun eq => band.spin_ne (dotProduct_self_eq_zero.mp eq.symm))
  have pf : 0<f:=mul_pos pr (mul_pos spin band.positive)
  have bound : 4*f^2≤C 0^2+C 1^2 := by
    rw [show C 0^2+C 1^2=_ from transverse_speed_square g m Y σ r nz axis]
    have h:=mul_le_mul_of_nonneg_left (band.limit_square limit) (show 0≤4*r^2 by positivity)
    simpa only [f,mul_pow,mul_assoc] using h
  have col (i : Fin 2) : C i^2≤‖C‖^2 := by
    have le:=norm_le_pi_norm C i
    rw [Real.norm_eq_abs] at le
    exact (sq_le_sq' (abs_le.mp le).1 (abs_le.mp le).2)
  have low : f/2<‖C‖ := by nlinarith only [pf,bound,col 0,col 1,norm_nonneg C,sq_nonneg f]
  have cv : Tendsto (fun n => gradientCoeffs (g.field (p n)) g.rotation (cylinderPlane m r)) atTop (𝓝 C) := by
    apply tendsto_pi_nhds.mpr; intro i
    exact (tendsto_finset_sum _ (fun j _ => (tendsto_pi_nhds.mp limit j).mul_const _)).const_mul 2
  simpa only [f,mul_assoc] using cv.norm.eventually (lt_mem_nhds low)

end
end Ericksen.Plane
