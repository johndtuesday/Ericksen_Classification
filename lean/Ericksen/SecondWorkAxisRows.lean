import Ericksen.WorkFlowJets
namespace Ericksen.OneTwist
open Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- The two outgoing velocity readings at the second speed axis. -/
theorem second_axis_velocities (q γ : ℝ) (u : Vec 6) :
    (workJetVelocity q γ 1 (u,basisVector 1)).2 0=u 2 ∧
    (workJetVelocity q γ 1 (u,basisVector 1)).2 2=u 3 := by
  simp [workJetThird,workJetAcceleration,workJetTangent,workJetVelocity,workQuadraticForm,workRatePart,basisVector]

/-- After the outgoing works vanish,
the first potentially decisive cubic row at the second axis has the displayed coefficient. -/
theorem second_axis_initial_contact (q γ : ℝ) (u : Vec 6) (h2 : u 2=0) (h3 : u 3=0) :
    (workJetAcceleration q γ 0 (u,basisVector 1)).2 2=0 ∧
    (workJetThird q γ 0 (u,basisVector 1)).2 2=-u 1*u 4*u 5/(1-q) := by
  constructor <;> simp [workJetThird,workJetAcceleration,workJetTangent,workJetVelocity,workQuadraticForm,workRatePart,basisVector,h2,h3]
  ring

/-- After the outgoing works vanish, and the first cubic test kills an additional work,
the second potentially decisive cubic row at the second axis has the displayed coefficient. -/
theorem second_axis_remaining_contact (q γ : ℝ) (u : Vec 6) (h2 : u 2=0) (h3 : u 3=0) (h5 : u 5=0) :
    (workJetAcceleration q γ 0 (u,basisVector 1)).2 0=0 ∧
    (workJetThird q γ 0 (u,basisVector 1)).2 0=-u 0*(u 4)^2/(1-q) := by
  constructor <;> simp [workJetThird,workJetAcceleration,workJetTangent,workJetVelocity,workQuadraticForm,workRatePart,basisVector,h2,h3,h5]
  ring
end
end Ericksen.OneTwist
