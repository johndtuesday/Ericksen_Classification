import AppendixJ.MinusProfile
import AppendixJ.MinusGraph

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
local notation "V" => Fin 17 → ℂ

/-- The nine coordinates still arbitrary after solving the six pivots.
Only these entries of y are used. -/
def plane (a m p : ℂ) (y : V) : V :=
  let z10 := 3*a*y 11+y 14+y 15
  ![0,0,y 2,-(p*(a*y 6+a*z10+m*(y 7+y 11+a*y 4))),y 4,p*a*y 8,y 6,y 7,
    y 8,y 9,z10,y 11,p*a*y 14,0,y 14,y 15,0]

def restrict (on : Bool) (x : Fin 7 → ℂ) (i : Fin 17) : ℂ :=
  (sign on i : ℂ) * x (slot on i)

theorem plane_cuts (on : Bool) (a m p : ℂ) (x : Fin 7 → ℂ) :
    plane a m p (restrict on x) = graph on a m p x := by
  funext i
  cases on <;> fin_cases i <;> simp [plane,graph,restrict,sign,slot]

def value (a r : ℂ) (y : V) : List Term → ℂ
  | [] => 0
  | t :: ts => (t.weight : ℂ)*a^t.alpha*r^t.rho*y t.i*y t.j + value a r y ts

theorem evaluate_cuts (on : Bool) (a r : ℂ) (prog : on = true → r = 1)
    (x : Fin 7 → ℂ) (ts : List Term) :
    value a r (restrict on x) ts = eval x (polynomial on a r ts) := by
  induction ts with
  | nil => simp [value,polynomial]
  | cons t ts ih =>
    rw [value,ih,polynomial,map_add,map_mul,map_mul,eval_X,eval_X,eval_C]
    have e : r^exponent on t = r^t.rho := by
      cases on
      · rfl
      · simp [exponent,prog rfl]
    rw [e]
    simp only [coefficient,restrict,Int.cast_mul]
    ring

end
end Ericksen.AppendixJ.Minus
