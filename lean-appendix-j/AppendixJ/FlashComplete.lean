import AppendixJ.FlashRestricted
import AppendixJ.FlashIdentity
import AppendixJ.FlashRead01
import AppendixJ.FlashRead02
import AppendixJ.FlashRead12
import AppendixJ.FlashTestPart01
import AppendixJ.FlashTestPart02
import AppendixJ.FlashTestPart12
import AppendixJ.FlashTest298_2

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

open Axial (source298 PivotGraph pull extend)
variable {s u : ℝ} {a : ℂ}

theorem quadratic298 (b : Place s u a) (H : PivotGraph s u a) (y : Axial.Y) :
    Polar.sample 2 y (polynomial H) = expected a y := by
  apply recover_all expected rebuild_target
  · exact fun z => slice_value b H shared z _ _ _ (read01 a z) (target01 a z) part01
  · exact fun z => slice_value b H shared z _ _ _ (read02 a z) (target02 a z) part02
  · exact fun z => slice_value b H shared z _ _ _ (read12 a z) (target12 a z) part12

theorem onThree298 : onThree source298 = true := by
  have e := expanded2
  rw [shared] at e
  exact e

theorem four (b : Place s u a) (H : PivotGraph s u a) : Four H := by
  apply rows b H
  refine ⟨noLinear298,quadratic298 b H,?_⟩
  intro x t
  have hi := order_two b source298 noLinear298
  obtain ⟨c,d,e⟩ := lifted_cuts a x t
  rw [pull,Polar.sample_scale,Axial.coefficient H (by decide) (plane_works b ready x t) hi,
    ← plane_value a x t]
  exact comparison b.toRegular (plane_ok a x t) c d e source298 3 _ onThree298

/-- The first quartic is a member of the ambient reduction, at either
root. The coframe comparison is no longer a premise. -/
theorem mixed_ambient (spec : Angle.Simple s u) (hu : 0 < u)
    (eq : s = u^2) (ua : (u:ℂ)*a^2 = -1) :
    ∃ H : PivotGraph s u a, H.tangent = Pivot.tangent s u a ∧
      (∃ f ∈ Plus.quartics (extend H), ∀ x t : ℂ,
        eval (collisionPlane a x t) f = 768*a^6*(a^2-1)*(x^2*t^2)) ∧
      ∀ x t : ℂ, (∀ f ∈ Plus.quartics (extend H), eval (collisionPlane a x t) f = 0) →
        x*t = 0 := by
  obtain ⟨c,loss⟩ := Plus.at_collision spec eq ua
  obtain ⟨H,hH⟩ := Axial.pivot_graph c loss
  have b := position spec hu eq ua
  exact ⟨H,hH,mixed_value b H (four b H),mixed_zero hu ua b H (four b H)⟩

end
end Ericksen.AppendixJ.Collision
