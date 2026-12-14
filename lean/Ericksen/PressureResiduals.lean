import Ericksen.PressureExpression

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Polynomial PressureExpr

local instance : Coe ℝ (PressureExpr ℝ) := ⟨PressureExpr.const⟩

/-- The monic spectral cubic evaluated at u. -/
def pressureB (L K : ℝ) : PressureExpr ℝ :=
  let u : PressureExpr ℝ:=.radial
  u*u*u-(↑L : PressureExpr ℝ)*u*u+(↑K : PressureExpr ℝ)*u-1

/-- Polynomial h = 4u²z M², regular at z=0. -/
def pressureH (L K : ℝ) : PressureExpr ℝ :=
  let u : PressureExpr ℝ:=.radial
  let z : PressureExpr ℝ:=.reciprocal
  (-1)-4*((↑K : PressureExpr ℝ)-2*(↑L : PressureExpr ℝ)*u+3*u*u)*z-16*(3*u-(↑L : PressureExpr ℝ))*(pressureB L K)*z*z-64*(pressureB L K)*(pressureB L K)*z*z*z

/-- Numerator of the s derivative of the shear square. -/
def pressureT (L K : ℝ) : PressureExpr ℝ :=
  let z : PressureExpr ℝ:=.reciprocal
  (pressureH L K)-z*(formalD false (pressureH L K))

/-- The lower right Cramer entry in reciprocal coordinates. -/
def pressureG (L K : ℝ) : PressureExpr ℝ :=
  let u : PressureExpr ℝ:=.radial
  let z : PressureExpr ℝ:=.reciprocal
  3*u-(↑L : PressureExpr ℝ)+12*(pressureB L K)*z

/-- Common cleared Cramer denominator with constant term three. -/
def pressureDen (L K : ℝ) : PressureExpr ℝ :=
  let z : PressureExpr ℝ:=.reciprocal
  (pressureT L K)*(4*(pressureH L K)-(pressureT L K))-64*(pressureB L K)*z*z*(pressureH L K)*(pressureG L K)

/-- First pressure-row deviation after multiplication by minus u. -/
def pressureV (L K p q : ℝ) : PressureExpr ℝ :=
  let u : PressureExpr ℝ:=.radial
  let z : PressureExpr ℝ:=.reciprocal
  (↑q : PressureExpr ℝ)+(↑p : PressureExpr ℝ)*(u+4*(pressureB L K)*z)

/-- Numerator of the longitudinal pressure slope. -/
def pressureA (L K p q : ℝ) : PressureExpr ℝ :=
  let u : PressureExpr ℝ:=.radial
  let z : PressureExpr ℝ:=.reciprocal
  (2*(↑L : PressureExpr ℝ)-6*u-8*(pressureB L K)*z)*(pressureDen L K)-8*z*(pressureH L K)*(pressureV L K p q)*(pressureG L K)+3*(↑p : PressureExpr ℝ)*(pressureH L K)*(pressureT L K)

/-- Numerator of the signed transverse pressure slope b/M. -/
def pressureK (L K p q : ℝ) : PressureExpr ℝ :=
  let u : PressureExpr ℝ:=.radial
  let z : PressureExpr ℝ:=.reciprocal
  2*u*(pressureDen L K)-96*u*z*z*(pressureH L K)*(pressureB L K)*(↑p : PressureExpr ℝ)+4*u*z*(pressureV L K p q)*(4*(pressureH L K)-(pressureT L K))

/-- Numerator of a partial derivative of a quotient N/D. -/
def pressureQuotientD (b : Bool) (N D : PressureExpr ℝ) := formalD b N*D-N*formalD b D

/-- Cleared commutator after the change of variable z=1/s. -/
def pressureComm (L K p q : ℝ) : PressureExpr ℝ :=
  let u : PressureExpr ℝ:=.radial; let z : PressureExpr ℝ:=.reciprocal
  let h:=pressureH L K;let D:=pressureDen L K;let A:=pressureA L K p q;let N:=pressureK L K p q
  let P:=PressureExpr.const (2*L+p)-6*u
  2*u*h*D*pressureQuotientD true N D + (u*formalD true h-2*h)*N*D*D -
    4*u*h*A*z*z*pressureQuotientD false N D + 2*u*A*(z*h-z*z*formalD false h)*N*D +
    4*u*h*z*z*N*pressureQuotientD false A D + 2*u*h*z*P*N*D*D

/-- Cleared spherical Bochner residual in reciprocal coordinates. -/
def pressureBochner (L K p q : ℝ) : PressureExpr ℝ :=
  let u : PressureExpr ℝ:=.radial;let z : PressureExpr ℝ:=.reciprocal
  let h:=pressureH L K;let D:=pressureDen L K;let A:=pressureA L K p q;let N:=pressureK L K p q
  let P:=PressureExpr.const (2*L+p)-6*u
  4*u*u*D*pressureQuotientD true A D - 8*u*u*z*z*A*pressureQuotientD false A D -
    N*N*h*D-z*(2*N*pressureQuotientD false N D*h+N*N*formalD false h*D) -
    4*u*u*z*P*P*D*D*D + 12*u*u*z*P*A*D*D-8*u*u*z*A*A*D+20*u*u*D*D*D

end
end Ericksen.Plane.Dilation
