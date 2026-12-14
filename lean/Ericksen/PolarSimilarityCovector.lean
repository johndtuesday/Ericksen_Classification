import Ericksen.PolarTransverseNorm

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The signed Cartesian vector of the relative connection, in the original source ruler. -/
def poleRelativeVector (F : V→V) (Y D : Generator 1) (x : V) : V :=
  -properRelativeTime (chartJac F x) (Y.field x) (D.field (F x))

/-- A velocity covector is represented by the Euclidean time vector on every displacement. -/
theorem pole_time_pairing (v u : V) : poleVelocityForm v u=dot (properTimeVector v) u := by
  rw [pole_velocity_form_apply]
  change dot v u/dot v v=dotProduct ((dot v v)⁻¹ • v) u
  rw [smul_dotProduct];simp [div_eq_mul_inv,dot,dotProduct,mul_comm]

/-- Orthogonal changes of the Cartesian ruler preserve the velocity covector pairing. -/
theorem pole_velocity_pose (U : Mat) (ort : U.transpose*U=1) (v w : V) :
    poleVelocityForm (U.mulVec v) (U.mulVec w)=poleVelocityForm v w := by
  have pair (a b : V) : dot (U.mulVec a) (U.mulVec b)=dot a b:=by
    change dotProduct _ _=_;rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,ort,one_mulVec];rfl
  simp only [pole_velocity_form_apply,pair]

/-- The Euclidean pairing with the relative vector gives the full differential
reading for an arbitrary displacement, before restriction to the section. -/
theorem pole_relative_vector_apply (F : V→V) (Y D : Generator 1) (x u : V)
    (df : DifferentiableAt ℝ F x) :
    dot (poleRelativeVector F Y D x) u=
      poleVelocityForm (D.field (F x)) (fderiv ℝ F x u)-poleVelocityForm (Y.field x) u := by
  rw [pole_time_pairing,pole_time_pairing]
  change dotProduct (-(properTimeVector _- (chartJac F x).transpose.mulVec _)) u=_
  rw [neg_dotProduct,sub_dotProduct,neg_sub]
  congr 1
  change dotProduct ((chartJac F x).transpose.mulVec _) u=dotProduct _ _
  rw [dotProduct_comm,dotProduct_mulVec,←mulVec_transpose,transpose_transpose,chartJac_eq df,mat_action,dotProduct_comm]

/-- Differentiating an actually posed placement expresses its two Cartesian
phase readings as the plane components of the unposed vector in the posed ruler. -/
theorem pole_posed_phase_read (F : V→V) (Y D : Generator 1) (U : Mat) (ort : U.transpose*U=1)
    (x : V) (df : DifferentiableAt ℝ F (U.mulVec x)) (i : Fin 2) :
    poleCartesianPhase (F ∘ U.mulVec) (polarRulerGenerator Y U) D x (basisVector i)=
      U.transpose.mulVec (poleRelativeVector F Y D (U.mulVec x)) i.castSucc := by
  let w:=sliceMap (basisVector i)
  have chain:=df.hasFDerivAt.comp x (Cartesian.linear U).hasFDerivAt
  have deriv : fderiv ℝ (F ∘ U.mulVec) x w=fderiv ℝ F (U.mulVec x) (U.mulVec w):=
    DFunLike.congr_fun chain.fderiv w
  change poleVelocityForm _ (fderiv ℝ (F ∘ U.mulVec) x w)-poleVelocityForm _ w=_
  rw [deriv,←pole_velocity_pose U ort ((polarRulerGenerator Y U).field x) w,polar_ruler_generator_field Y U ort x]
  simp only [Function.comp_apply]
  rw [←pole_relative_vector_apply F Y D (U.mulVec x) (U.mulVec w) df]
  change dotProduct _ (U.mulVec w)=_
  rw [dotProduct_mulVec,←mulVec_transpose]
  have h : w=basisVector i.castSucc:=by ext j;fin_cases i <;> fin_cases j <;> rfl
  simp [h,basisVector,dotProduct]

end
end Ericksen.Plane.Dilation
