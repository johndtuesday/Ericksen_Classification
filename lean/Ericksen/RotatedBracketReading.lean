import Ericksen.DevelopedPoleSpiralTangent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open Compatibility

/-- Pulling a vector field into an orthogonal Cartesian ruler. -/
def rotorField (U : Mat) (F : V → V) (x : V) := U.transpose.mulVec (F (U.mulVec x))

/-- Both differentiated fields and both direction arguments rotate in the Lie bracket. -/
theorem rotor_field_bracket (U : Mat) (ort : U.transpose*U=1) (E F : V→V) (x : V)
    (de : DifferentiableAt ℝ E (U.mulVec x)) (df : DifferentiableAt ℝ F (U.mulVec x)) :
    bracket (rotorField U E) (rotorField U F) x=U.transpose.mulVec (bracket E F (U.mulVec x)) := by
  have der (G : V→V) (dg : DifferentiableAt ℝ G (U.mulVec x)) (v : V) :
      fderiv ℝ (rotorField U G) x v=U.transpose.mulVec (fderiv ℝ G (U.mulVec x) (U.mulVec v)) :=
    DFunLike.congr_fun (((Cartesian.linear U.transpose).hasFDerivAt).comp x
      (dg.hasFDerivAt.comp x (Cartesian.linear U).hasFDerivAt)).fderiv v
  simp only [bracket,der E de,der F df,rotorField,mulVec_mulVec,mul_eq_one_comm.mp ort,one_mulVec,mulVec_sub]

/-- All nine signed bracket components in a transported frame are preserved. -/
theorem rotor_measured (d : V) (U : Mat) (ort : U.transpose*U=1) (E : Fin 3→V→V) (x : V)
    (reg : ∀ i,DifferentiableAt ℝ (E i) (U.mulVec x)) :
    measured (fun i=>rotorField U (E i)) d x=measured E d (U.mulVec x) := by
  funext j
  dsimp only [measured]
  rw [rotor_field_bracket U ort _ _ _ (reg _) (reg _)]
  have pair (v w : V) : dot (U.transpose.mulVec v) (U.transpose.mulVec w)=dot v w:=by
    change dotProduct _ _=_
    rw [dotProduct_mulVec,←mulVec_transpose,transpose_transpose,mulVec_mulVec,mul_eq_one_comm.mp ort,one_mulVec];rfl
  rw [rotorField,pair]

/-- The ordered eigenframe of the rotated axes is the pullback of the original fields. -/
theorem rotor_eigenframe (d : V) (U : Mat) (A : V→Mat) (i : Fin 3) :
    eigenFrame d (fun x=>U.transpose*A (U.mulVec x)) i=rotorField U (eigenFrame d A i) := by
  funext x j;simp [eigenFrame,rotorField,Matrix.mul_apply,Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]

end
end Ericksen.Plane.Dilation
