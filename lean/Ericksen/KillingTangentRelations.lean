import Ericksen.PhysicalNetCubic
namespace Ericksen.OneTwist
open Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The quadratic relation forced by a Killing field tangent to leaf n. -/
def tangentFirst (n : Fin 3) (B : Vec 6) : ℝ :=
  ![B 0*B 2+B 1*B 4,
    B 0*B 2-B 3*B 5,
    B 1*B 4+B 3*B 5] n

/-- The cubic relation obtained by differentiating the quadratic in the normal direction. -/
def tangentSecond (n : Fin 3) (B : Vec 6) : ℝ :=
  ![B 2*B 2*B 5-B 4*B 4*B 3,
    B 0*B 0*B 4+B 5*B 5*B 1,
    B 1*B 1*B 2-B 3*B 3*B 0] n

/-- Directional product rule for the quadratic in the six bend rates D. -/
def tangentFirstRate (n : Fin 3) (B D : Vec 6) : ℝ :=
  ![D 0*B 2+B 0*D 2+(D 1*B 4+B 1*D 4),
    D 0*B 2+B 0*D 2-(D 3*B 5+B 3*D 5),
    D 1*B 4+B 1*D 4+(D 3*B 5+B 3*D 5)] n

/-- Directional product rule for the cubic in the six bend rates D. -/
def tangentSecondRate (n : Fin 3) (B D : Vec 6) : ℝ :=
  ![(D 2*B 2+B 2*D 2)*B 5+B 2*B 2*D 5-((D 4*B 4+B 4*D 4)*B 3+B 4*B 4*D 3),
    (D 0*B 0+B 0*D 0)*B 4+B 0*B 0*D 4+((D 5*B 5+B 5*D 5)*B 1+B 5*B 5*D 1),
    (D 1*B 1+B 1*D 1)*B 2+B 1*B 1*D 2-((D 3*B 3+B 3*D 3)*B 0+B 3*B 3*D 0)] n

/-- The two nonzero tangential components fixed up to scale by the lapse equation. -/
def tangentKernelVector (n : Fin 3) (B : Vec 6) : V :=
  ![![0,B 2,B 4],![B 0,0,B 5],![B 1,B 3,0]] n

/-- Every row of the measured evolution table annihilates the indicated tangent. -/
def tangentKillingRows (n : Fin 3) (B : Vec 6) (Z : V) : Prop :=
  ∀ k, ∑ i, tangentKernelVector n B i * netNormalizedTable B Z k i = 0

end
end Ericksen.OneTwist
