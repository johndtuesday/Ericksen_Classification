import AppendixJ.BalanceTable

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

local notation "F" => Fin 7 → ℂ

/-- Coordinates of the two pivot solutions used in the first two rows.
The tilt variables and the derivative remain free. -/
def third (m a : ℂ) (y : F) :=
  -((a^2)⁻¹*(a*y 1+a*(3*a*y 4+y 6)+m*(y 2+y 4)))

def eighth (m p a : ℂ) (y : F) :=
  -((2*(p*a^2-1))⁻¹*((m+1)/m)*y 5)

variable {m p a : ℂ}

/-- Polarization of the two lower rows after one axial derivative. -/
def readA (m p a : ℂ) (z : Fin 17 → ℂ) :=
  let v := a*(p+1)*z 8
  8*a*z 3*v + 4*(z 10*v+(-a^2*(p+1)*z 8-z 13)*z 3) -
    4*(z 6*(-a*z 13/m+v) + z 13*z 11)

def readB (m p a : ℂ) (z : Fin 17 → ℂ) :=
  let v := a*(p+1)*z 8
  (m+1)/m*(-4*m*(z 11*(-v)+(-a*z 13/m+v)*z 7)+4*m*(z 13/m)*z 10-
    8*m*z 7*(-v)+8*z 6*z 13)

theorem firstA (hm : m ≠ 0) (ha : a ≠ 0) (hn : a^2*p-1 ≠ 0)
    (y : F) (z : Fin 17 → ℂ)
    (eq : z 3 = third m a y) (et : z 8 = eighth m p a y)
    (q : z 10 = 3*a*y 4+y 6) (u : z 6 = y 1) (l : z 11 = y 4) (f : z 13 = y 5) :
    readA m p a z = predicted m p a y 0 := by
  simp [readA,eq,et,q,u,l,f,third,eighth,predicted,products,chartTable,
    column0,column1,column2,column3,column4,Fin.sum_univ_succ,smul_eq_mul,
    show p*a^2 = a^2*p by ring]
  field_simp (config := {maxDischargeDepth := 36}) [hm,ha,hn]
  ring

theorem firstB (hm : m ≠ 0) (hn : a^2*p-1 ≠ 0)
    (y : F) (z : Fin 17 → ℂ) (et : z 8 = eighth m p a y)
    (q : z 10 = 3*a*y 4+y 6) (u : z 6 = y 1) (k : z 7 = y 2)
    (l : z 11 = y 4) (f : z 13 = y 5) :
    readB m p a z = predicted m p a y 1 := by
  simp [readB,et,q,u,k,l,f,eighth,predicted,products,chartTable,
    column0,column1,column2,column3,column4,Fin.sum_univ_succ,smul_eq_mul,
    show p*a^2 = a^2*p by ring]
  field_simp (config := {maxDischargeDepth := 36}) [hm,hn]
  ring

end
end Ericksen.AppendixJ.Balance
