import AppendixJ.FlashAxes

open Ericksen.AppendixJ MvPolynomial Jet
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

section
variable {s u : ℝ} {a : ℂ}

example (spec : Angle.Simple s u) (h : 0 < u) (eq : s = u^2) (ua : (u:ℂ)*a^2 = -1) :
    ∃ H : Axial.PivotGraph s u a, H.tangent = Pivot.tangent s u a ∧
      (∃ f ∈ Plus.quartics (Axial.extend H), ∀ x t : ℂ,
        eval (collisionPlane a x t) f = 768*a^6*(a^2-1)*(x^2*t^2)) ∧
      ∀ x t : ℂ, (∀ f ∈ Plus.quartics (Axial.extend H),
        eval (collisionPlane a x t) f = 0) → x*t = 0 :=
  Collision.mixed_ambient spec h eq ua

example (spec : Angle.Simple s u) (h : 0 < u) (eq : s = u^2) (ua : (u:ℂ)*a^2 = -1)
    (r : Collision.Residual s u a) : Plus.BinaryTest s u a :=
  Collision.binary_test spec h eq ua r

end

#print axioms Ericksen.AppendixJ.Collision.equation_eq
#print axioms Ericksen.AppendixJ.Collision.ready
#print axioms Ericksen.AppendixJ.Collision.shared
#print axioms Ericksen.AppendixJ.Collision.quadratic298
#print axioms Ericksen.AppendixJ.Collision.four
#print axioms Ericksen.AppendixJ.Collision.mixed_ambient
#print axioms Ericksen.AppendixJ.Collision.compare
#print axioms Ericksen.AppendixJ.Collision.bound
#print axioms Ericksen.AppendixJ.Collision.all_multiplied
#print axioms Ericksen.AppendixJ.Collision.remaining_indices
#print axioms Ericksen.AppendixJ.Collision.collision_bound
