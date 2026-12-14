import Ericksen.WorkFlowJets
namespace Ericksen.OneTwist
open Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- The two outgoing velocity readings at the first speed axis. -/
theorem first_axis_velocities (q γ : ℝ) (u : Vec 6) :
    (workJetVelocity q γ 0 (u,basisVector 0)).2 1=u 0 ∧
    (workJetVelocity q γ 0 (u,basisVector 0)).2 2=u 1 := by
  simp [workJetThird,workJetAcceleration,workJetTangent,workJetVelocity,workQuadraticForm,workRatePart,basisVector]

/-- After the outgoing works vanish,
the first potentially decisive cubic row at the first axis has the displayed coefficient. -/
theorem first_axis_initial_contact (q γ : ℝ) (u : Vec 6) (h0 : u 0=0) (h1 : u 1=0) :
    (workJetAcceleration q γ 1 (u,basisVector 0)).2 2=0 ∧
    (workJetThird q γ 1 (u,basisVector 0)).2 2=u 3*(q/(1-q))*u 4*u 5 := by
  constructor <;> simp [workJetThird,workJetAcceleration,workJetTangent,workJetVelocity,workQuadraticForm,workRatePart,basisVector,h0,h1]
  ring

/-- After the outgoing works vanish, and the first cubic test kills an additional work,
the second potentially decisive cubic row at the first axis has the displayed coefficient. -/
theorem first_axis_remaining_contact (q γ : ℝ) (u : Vec 6) (h0 : u 0=0) (h1 : u 1=0) (h4 : u 4=0) :
    (workJetAcceleration q γ 1 (u,basisVector 0)).2 1=0 ∧
    (workJetThird q γ 1 (u,basisVector 0)).2 1=(q/(1-q))*u 2*(u 5)^2 := by
  constructor <;> simp [workJetThird,workJetAcceleration,workJetTangent,workJetVelocity,workQuadraticForm,workRatePart,basisVector,h0,h1,h4]
  ring
end
end Ericksen.OneTwist
