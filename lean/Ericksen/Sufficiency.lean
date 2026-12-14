import Ericksen.PlaneCylinder
import Ericksen.F3Dense
import Ericksen.SphereEquilibrium
import Ericksen.TwistEquilibrium

namespace Ericksen.Local
noncomputable section

/-- Exact residual obligations in the existing six-row statement. -/
theorem sufficiency_iff_sphere_and_log : sufficiency ↔
    (∀ (c : Chart) (Q : Mat) (C : ℝ) (orth : Q.transpose * Q = 1),
      listedFamily c (.sphereSphere Q C orth) → incompressible c) ∧
    (∀ (c : Chart) (A M K E R₀ : ℝ) (hA : 0 < A) (hR : 0 < R₀) (vol : A^2*M*E = 1),
      listedFamily c (.logCylinder A M K E R₀ hA hR vol) → incompressible c) := by
  constructor
  · intro h
    exact ⟨fun c Q C orth hw => h c ((listed_iff_exists_family c).mpr ⟨_,hw⟩),
      fun c A M K E R₀ hA hR vol hw => h c ((listed_iff_exists_family c).mpr ⟨_,hw⟩)⟩
  · rintro ⟨sphere,twist⟩ c w
    obtain ⟨f,h⟩ := (listed_iff_exists_family c).mp w
    cases f with
    | affine L b vol => exact incompressible_of_listed_affine c L b vol h
    | planeCylinder α β γ d nz => exact incompressible_of_listed_F1 c α β γ d nz h
    | cylinderPlane α β γ nz => exact incompressible_of_listed_F2 c α β γ nz h
    | cylinderCylinder A C k δ a b vol => exact incompressible_of_listed_F3 c A C k δ a b vol h
    | sphereSphere Q C orth => exact sphere c Q C orth h
    | logCylinder A M K E R₀ hA hR vol => exact twist c A M K E R₀ hA hR vol h

/-- The complete six-family list-to-equilibrium implication of Theorem 10.1. -/
theorem sufficiency_proved : sufficiency :=
  sufficiency_iff_sphere_and_log.mpr ⟨incompressible_of_listed_F4,incompressible_of_listed_F5⟩

end
end Ericksen.Local
