import Ericksen.WorkFlowJets
namespace Ericksen.OneTwist
open Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- The two outgoing velocity readings at the third speed axis. -/
theorem third_axis_velocities (q γ : ℝ) (u : Vec 6) :
    (workJetVelocity q γ 0 (u,basisVector 2)).2 0=-u 4 ∧
    (workJetVelocity q γ 1 (u,basisVector 2)).2 1=-u 5 := by
  simp [workJetThird,workJetAcceleration,workJetTangent,workJetVelocity,workQuadraticForm,workRatePart,basisVector]

/-- After the outgoing works vanish,
the first potentially decisive cubic row at the third axis has the displayed coefficient. -/
theorem third_axis_initial_contact (q γ : ℝ) (u : Vec 6) (h4 : u 4=0) (h5 : u 5=0) :
    (workJetAcceleration q γ 0 (u,basisVector 2)).2 1=0 ∧
    (workJetThird q γ 0 (u,basisVector 2)).2 1=-u 0*(1-q)*u 2*u 3 := by
  constructor <;> simp [workJetThird,workJetAcceleration,workJetTangent,workJetVelocity,workQuadraticForm,workRatePart,basisVector,h4,h5]
  ring

/-- After the outgoing works vanish, and the first cubic test kills an additional work,
the second potentially decisive cubic row at the third axis has the displayed coefficient. -/
theorem third_axis_remaining_contact (q γ : ℝ) (u : Vec 6) (h4 : u 4=0) (h5 : u 5=0) (h3 : u 3=0) :
    (workJetAcceleration q γ 0 (u,basisVector 2)).2 0=0 ∧
    (workJetThird q γ 0 (u,basisVector 2)).2 0=-(1-q)*u 1*(u 2)^2 := by
  constructor <;> simp [workJetThird,workJetAcceleration,workJetTangent,workJetVelocity,workQuadraticForm,workRatePart,basisVector,h4,h5,h3]
  ring
end
end Ericksen.OneTwist
