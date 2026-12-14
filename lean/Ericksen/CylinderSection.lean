import Ericksen.AlignedTangent
import Ericksen.DevelopedTangent

namespace Ericksen.Plane
noncomputable section
open Filter Set Topology Matrix Local Cartesian Phase Frame

/-- Include a Cartesian transverse displacement in the horizontal coordinate plane. -/
def horizontalInclusion : P →L[ℝ] V :=
  ContinuousLinearMap.pi (![ContinuousLinearMap.proj 0,ContinuousLinearMap.proj 1,0] : Fin 3 → P →L[ℝ] ℝ)

theorem horizontalInclusion_apply (w : P) : horizontalInclusion w=![w 0,w 1,0] := by
  funext i; fin_cases i <;> rfl

/-- The scaled transverse Cartesian embedding in the specified rigid motion. -/
def cylinderPlane (g : Motion) (r : ℝ) : P →L[ℝ] V :=
  r • (Cartesian.linear g.Q).comp horizontalInclusion

theorem cylinderPlane_inner (g : Motion) (r : ℝ) (v w : P) :
    dot (cylinderPlane g r v) (cylinderPlane g r w)=r^2*(v 0*w 0+v 1*w 1) := by
  change dotProduct (r • g.Q.mulVec (horizontalInclusion v)) (r • g.Q.mulVec (horizontalInclusion w))=_
  rw [smul_dotProduct,dotProduct_smul,dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,g.orthogonal,one_mulVec]
  simp [horizontalInclusion_apply,dotProduct,Fin.sum_univ_three,smul_eq_mul]; ring

/-- Both columns of this plane are normal to any multiple of the framed model axis. -/
theorem cylinderPlane_normal (g : Motion) (σ r : ℝ) (w : P) :
    dot (σ • g.Q.mulVec (basisVector 2)) (cylinderPlane g r w)=0 := by
  change dotProduct (σ • g.Q.mulVec (basisVector 2)) (r • g.Q.mulVec (horizontalInclusion w))=_
  rw [smul_dotProduct,dotProduct_smul,dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,g.orthogonal,one_mulVec]
  simp [horizontalInclusion_apply,basisVector,dotProduct,Fin.sum_univ_three]

/-- The unwrapped log-radius and material angle of the actual regular mark. -/
def MarkedCylinder.label {c : Chart} (m : MarkedCylinder c) : P := ![Real.log (m.o 0/m.R),m.o 1]

private theorem cylinder_difference (g : Motion) (r M K H : ℝ) (z p : P) :
    g.act (cyl (r*Real.exp (z 0)) (M*z 1+K*z 0) H)-
      g.act (cyl (r*Real.exp (p 0)) (M*p 1+K*p 0) H)=
      cylinderPlane g r (planar M K z-planar M K p) := by
  rw [Motion.act,Motion.act,add_sub_add_right_eq_sub,←mulVec_sub]
  simp only [cylinderPlane,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,Cartesian.linear_apply]
  rw [←mulVec_smul, horizontalInclusion_apply]
  apply congrArg (fun v : V => g.Q.mulVec v)
  funext i; fin_cases i <;> simp [cyl,planar,Pi.smul_apply,smul_eq_mul] <;> ring

/-- On one actual open parameter germ, the matched transverse placements are
the two based log-polar maps in the fixed material and spatial embeddings. -/
theorem MarkedCylinder.log_slice {c : Chart} (m : MarkedCylinder c) :
    ∀ᶠ z in 𝓝 m.label,placed c (c.base.coords+cylinderPlane m.g m.R (planar 1 0 z-planar 1 0 m.label))=
      placed c c.base.coords+cylinderPlane m.h (m.A*m.R) (planar m.M m.K z-planar m.M m.K m.label) := by
  let t (z : P) : V:=![m.R*Real.exp (z 0),z 1,m.o 2]
  have tmark : t m.label=m.o := by
    funext i; fin_cases i
    · change m.R*Real.exp (Real.log (m.o 0/m.R))=m.o 0
      rw [Real.exp_log (div_pos m.regular m.radius)]; field_simp [m.radius.ne']
    · rfl
    · rfl
  have tend : Tendsto t (𝓝 m.label) (𝓝 m.o) := by
    have ct : Continuous t:=continuous_pi fun i => by
      fin_cases i; exact continuous_const.mul (Real.continuous_exp.comp (continuous_apply 0)); exact continuous_apply 1; exact continuous_const
    simpa only [tmark] using ct.continuousAt (x:=m.label) |>.tendsto
  let S (z : P):=m.g.act (cyl (m.R*Real.exp (z 0)) (1*z 1+0*z 0) (m.o 2))
  let T (z : P):=m.h.act (cyl ((m.A*m.R)*Real.exp (z 0)) (m.M*z 1+m.K*z 0) (m.E*m.o 2))
  have eq : ∀ᶠ z in 𝓝 m.label,placed c (S z)=T z := by
    filter_upwards [tend.eventually m.row] with z h
    have log : Real.log (m.R*Real.exp (z 0)/m.R)=z 0 := by rw [mul_div_cancel_left₀ _ m.radius.ne',Real.log_exp]
    simpa [S,T,t,log,mul_assoc] using h
  have base : S m.label=c.base.coords := by
    have e:=congrFun tmark 0
    change m.R*Real.exp (m.label 0)=m.o 0 at e
    simpa [S,e,MarkedCylinder.label] using (show m.g.act (cyl (m.R*Real.exp (m.label 0)) (m.label 1) (m.o 2))=c.base.coords from e ▸ m.mark)
  have target : T m.label=placed c c.base.coords:=eq.self_of_nhds.symm.trans (congrArg (placed c) base)
  filter_upwards [eq] with z law
  have a:=cylinder_difference m.g m.R 1 0 (m.o 2) z m.label
  have b:=cylinder_difference m.h (m.A*m.R) m.M m.K (m.E*m.o 2) z m.label
  change S z-S m.label=_ at a; change T z-T m.label=_ at b
  rw [base] at a; rw [target] at b
  rwa [show c.base.coords+_=S z from by rw [←a]; abel,show placed c c.base.coords+_=T z from by rw [←b]; abel]

end
end Ericksen.Plane
