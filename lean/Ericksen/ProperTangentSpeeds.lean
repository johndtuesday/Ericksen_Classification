import Ericksen.KillingTangentRelations
namespace Ericksen.OneTwist
open Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- Normalized transverse velocities multiplied by the measured bend minor,
for a unit-rate field tangent to the specified principal foliation. -/
def properTangentNumerator (n : Fin 3) (B : Vec 6) : V :=
  ![![0,-B 1,B 0],![-B 3,0,-B 2],![-B 5,B 4,0]] n

/-- The normal logarithmic length derivative, expressed in the transverse
velocity components when the normal component vanishes. -/
def tangentLogReading (n : Fin 3) (B : Vec 6) (c : V) : ℝ :=
  ![B 4*c 1-B 2*c 2,-B 5*c 0+B 0*c 2,B 3*c 0-B 1*c 1] n

/-- Two rows of the measured bend evolution and the lapse reading recover
all three normalized velocities up to the single measured minor. -/
theorem proper_tangent_speed_identity {n : Fin 3} {B : Vec 6} {Z c : V}
    (normal : c n=0) (lapse : tangentLogReading n B c= -1)
    (work : ∀ k,∑ i,c i*netNormalizedTable B Z k i=B k) :
    ∀ j,tangentFirst n B*c j=properTangentNumerator n B j := by
  let p:=B 0;let r:=B 1;let q:=B 2;let u:=B 3;let s:=B 4;let v:=B 5
  have row (k) : c 0*netNormalizedTable B Z k 0+c 1*netNormalizedTable B Z k 1+
      c 2*netNormalizedTable B Z k 2=B k := by simpa only [Fin.sum_univ_three] using work k
  fin_cases n
  · change c 0=0 at normal
    change s*c 1-q*c 2= -1 at lapse
    have eq2 := row 2
    rw [normal,zero_mul,zero_add] at eq2
    change c 1*(-s*(p + q)) + c 2*(q^2 - r*s)=q at eq2
    have eq4 := row 4
    rw [normal,zero_mul,zero_add] at eq4
    change c 1*(-s^2+p*q) + c 2*(q*(r + s))=s at eq4
    intro j;fin_cases j
    · change (p*q + r*s)*c 0=0
      rw [normal,mul_zero]
    · change (p*q + r*s)*c 1=-r
      linear_combination eq4 + (r + s)*lapse
    · change (p*q + r*s)*c 2=p
      linear_combination -eq2 + (-p - q)*lapse
  · change c 1=0 at normal
    change -v*c 0+p*c 2= -1 at lapse
    have eq0 := row 0
    rw [normal,zero_mul,add_zero] at eq0
    change c 0*(v*(p + q)) + c 2*(-p^2 - u*v)=p at eq0
    have eq5 := row 5
    rw [normal,zero_mul,add_zero] at eq5
    change c 0*(v^2+p*q) + c 2*(-p*(u + v))=v at eq5
    intro j;fin_cases j
    · change (p*q - u*v)*c 0=-u
      linear_combination eq5 + (u + v)*lapse
    · change (p*q - u*v)*c 1=0
      rw [normal,mul_zero]
    · change (p*q - u*v)*c 2=-q
      linear_combination eq0 + (p + q)*lapse
  · change c 2=0 at normal
    change u*c 0-r*c 1= -1 at lapse
    have eq1 := row 1
    rw [normal,zero_mul,add_zero] at eq1
    change c 0*(-u*(r + s)) + c 1*(r^2 - u*v)=r at eq1
    have eq3 := row 3
    rw [normal,zero_mul,add_zero] at eq3
    change c 0*(-u^2+r*s) + c 1*(r*(u + v))=u at eq3
    intro j;fin_cases j
    · change (r*s + u*v)*c 0=-v
      linear_combination eq3 + (u + v)*lapse
    · change (r*s + u*v)*c 1=s
      linear_combination -eq1 + (-r - s)*lapse
    · change (r*s + u*v)*c 2=0
      rw [normal,mul_zero]

/-- With six live bends the minor is nonzero and both transverse velocity
components are nonzero, including at the original tangency mark. -/
theorem proper_tangent_velocity_live {n : Fin 3} {B : Vec 6} {c : V}
    (coupled : ∀ k,B k≠0) (eq : ∀ j,tangentFirst n B*c j=properTangentNumerator n B j) :
    tangentFirst n B≠0 ∧ ∀ j,j≠n → c j≠0 := by
  have num (j : Fin 3) (ne : j≠n) : properTangentNumerator n B j≠0 := by
    fin_cases n <;> fin_cases j <;>
      first | exact False.elim (ne rfl) | exact coupled 0 | exact coupled 4 |
        exact neg_ne_zero.mpr (coupled 1) | exact neg_ne_zero.mpr (coupled 2) |
        exact neg_ne_zero.mpr (coupled 3) | exact neg_ne_zero.mpr (coupled 5)
  have ne (j) (jn : j≠n) : tangentFirst n B*c j≠0 := (eq j).symm ▸ num j jn
  refine ⟨?_,fun j jn=>right_ne_zero_of_mul (ne j jn)⟩
  by_cases h : n=0
  · exact left_ne_zero_of_mul (ne 1 (by rw [h];decide))
  · exact left_ne_zero_of_mul (ne 0 (Ne.symm h))
end
end Ericksen.OneTwist
