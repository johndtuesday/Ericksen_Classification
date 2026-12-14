import AppendixJ.ArcsData
import AppendixJ.FlashAxes

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

/-- Quadratic lift of a general free direction. -/
def curvePath (a : ℂ) (y : Axial.Y) := arc a y linear curve

def xPath (a x : ℂ) (i : Fin 17) : U :=
  Polynomial.C ((xDir i).read a (freeVars (pt x 0))) * Polynomial.X +
    Polynomial.C ((third i).read a (freeVars (pt x 0))) * Polynomial.X^3

def tPath (a t : ℂ) (i : Fin 17) : U :=
  Polynomial.C ((tDir i).read a (freeVars (pt 0 t))) * Polynomial.X

theorem curve_ok (a : ℂ) (y : Axial.Y) (i : Fin 17) :
    Represents a (freeVars y) (onCurve i) (shift a (curvePath a y) i) := by
  intro d _
  match d with
  | 0 => simp [onCurve,shift,curvePath,arc,Polar.arc,center_read]
  | 1 => simp [onCurve,shift,curvePath,arc,Polar.arc]
  | 2 => simp [onCurve,shift,curvePath,arc,Polar.arc]
  | n+3 => simp [onCurve,shift,curvePath,arc,Polar.arc,Bag.empty,Bag.read,val,
      Polynomial.coeff_C,Polynomial.coeff_C_mul_X_pow]

theorem x_ok (a x : ℂ) (i : Fin 17) :
    Represents a (freeVars (pt x 0)) (alongX i) (shift a (xPath a x) i) := by
  intro d _
  match d with
  | 0 => simp [alongX,shift,xPath,center_read]
  | 1 => simp [alongX,shift,xPath,Polynomial.coeff_C_mul_X_pow]
  | 2 => simp [alongX,shift,xPath,Bag.empty,Bag.read,val,Polynomial.coeff_C_mul_X_pow]
  | 3 => simp [alongX,shift,xPath,Polynomial.coeff_C_mul_X_pow]
  | n+4 => simp [alongX,shift,xPath,Bag.empty,Bag.read,val,
      Polynomial.coeff_C,Polynomial.coeff_C_mul_X_pow]

theorem t_ok (a t : ℂ) (i : Fin 17) :
    Represents a (freeVars (pt 0 t)) (alongT i) (shift a (tPath a t) i) := by
  intro d _
  match d with
  | 0 => simp [alongT,shift,tPath,center_read]
  | 1 => simp [alongT,shift,tPath]
  | n+2 => simp [alongT,shift,tPath,Bag.empty,Bag.read,val,Polynomial.coeff_C]

theorem curve_cuts (a : ℂ) (y : Axial.Y) :
    curvePath a y 0 = 0 ∧ curvePath a y 1 = 0 ∧ curvePath a y 4 = 0 := by
  simp [curvePath,arc,Polar.arc,Bag.read,linear,curve,Bag.empty,val]

theorem x_cuts (a x : ℂ) :
    xPath a x 0 = 0 ∧ xPath a x 1 = 0 ∧ xPath a x 4 = 0 := by
  simp [xPath,Bag.read,xDir,third,Bag.empty,val]

theorem t_cuts (a t : ℂ) :
    tPath a t 0 = 0 ∧ tPath a t 1 = 0 ∧ tPath a t 4 = 0 := by
  simp [tPath,Bag.read,tDir,Bag.empty,val]

theorem curve_free (a : ℂ) (y : Axial.Y) (i : Fin 7) :
    curvePath a y (collisionSlots.free i) = Polynomial.C (y i)*Polynomial.X := by
  have z : curve (collisionSlots.free i) = Bag.empty := by fin_cases i <;> rfl
  rw [← line_free a y i]
  simp only [line,curvePath,arc,Polar.arc,z]

theorem x_free (a x : ℂ) (i : Fin 7) :
    xPath a x (collisionSlots.free i) = Polynomial.C (collisionPlane a x 0 i)*Polynomial.X := by
  fin_cases i <;> norm_num [xPath,collisionSlots,xDir,third,Bag.empty,Bag.read,val,
    Ratio.read,Form.read,Minus.Sparse.mon,freeVars,Fin.ofNat',pt,collisionPlane]

theorem t_free (h : Regular a) (t : ℂ) (i : Fin 7) :
    tPath a t (collisionSlots.free i) = Polynomial.C (collisionPlane a 0 t i)*Polynomial.X := by
  rw [← lifted_free h 0 t i]
  have z : bend (collisionSlots.free i) = Bag.empty := by fin_cases i <;> rfl
  have eq : (tDir (collisionSlots.free i)).read a (freeVars (pt 0 t)) =
      (plane (collisionSlots.free i)).read a (freeVars (pt 0 t)) := by
    fin_cases i <;> first | rfl | norm_num [collisionSlots,tDir,plane,Bag.read,Bag.empty,val,
      Minus.Sparse.mon,freeVars,Fin.ofNat',pt]
  simp only [tPath,lifted,arc,Polar.arc,z,eq]
  simp [Bag.empty,Bag.read,val]

end
end Ericksen.AppendixJ.ArcJet
