import AppendixJ.PlusRows
import AppendixJ.PlusScalars

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ} {a : ℂ}

/-- The three modifications of raw equations used at G₊. -/
def side (s u : ℝ) (a : ℂ) := F s u a 51 - C (1/ratio s u)*F s u a 44

def endRow (s u : ℝ) (a : ℂ) :=
  let m := gap s u
  let p := ratio s u
  C (weightB m p a)*F s u a 55 - C (m*(p+1)*(p*a^2-1)^2)*F s u a 40 -
    C (m*numerator (p*a^2))*F s u a 44

def ninthRow (s u : ℝ) (a : ℂ) :=
  let m := gap s u
  let p := ratio s u
  C (ell m p a)*F s u a 178 - C (mu m p a)*F s u a 55 -
    C (-4*m*(p+1)*(p*a^2-1))*F s u a 40 -
    C (-2*m*((p*a^2)^2+6*(p*a^2)+1))*F s u a 44

theorem side_row (s u : ℝ) (a : ℂ) : Row s u a (side s u) :=
  (basic s u a 51).sub ((basic s u a 44).scale (Sweep.constant _ _) continuousAt_const)

theorem end_row (s u : ℝ) (a : ℂ) : Row s u a (endRow s u) := by
  unfold endRow weightB k numerator
  repeat' first | apply Row.sub | apply Row.scale | exact basic _ _ _ _ | exact Sweep.constant _ _ | exact parameter _ | apply Extends.mul | apply Extends.add | apply Extends.sub | apply Extends.pow | fun_prop

theorem ninth_row (s u : ℝ) (a : ℂ) : Row s u a (ninthRow s u) := by
  unfold ninthRow ell mu
  repeat' first | apply Row.sub | apply Row.scale | exact basic _ _ _ _ | exact Sweep.constant _ _ | exact parameter _ | apply Extends.mul | apply Extends.add | apply Extends.sub | apply Extends.pow | fun_prop

/-- The equation lost at first order can be tested before dividing
by the vanishing factor. -/
def deficit (p a : ℂ) : P := X 5 - C (a*p)*X 8

def repair (s u : ℝ) (a : ℂ) : P :=
  let m := gap s u
  let p := ratio s u
  C (p*k m p a)*F s u a 55 -
    C (p*m*(p+1)*(6*(p*a^2)+2))*F s u a 40 -
    C (4*m*(p+1)*numerator (p*a^2))*deficit p a

theorem repair_family (s u : ℝ) (a : ℂ) : Family a (repair s u) := by
  unfold repair deficit numerator k
  repeat' first | exact Family.fixed _ | exact (basic _ _ _ _).family | apply Family.sub | apply Family.mul | apply Family.scalar; fun_prop

end
end Ericksen.AppendixJ.Plus
