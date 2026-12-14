import AppendixJ.SweepFractions
import AppendixJ.PencilForms

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Pencil
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {m p a : ℂ}

/-- The four nonconstant weights used to remove the first variations
of rows 55 and 178. Only the plus divisor is needed in these weights. -/
theorem weight55b (ha : a ≠ 0) (hp : p ≠ 0) (hm : m+1 ≠ 0) (unit : p*a^2+1 ≠ 0) :
    Admissible a (b55 m p) := by
  have b := parameter a
  have sq := (constant a p).mul (b.pow 2)
  have z := constant a 1
  have n := (constant a (m*(p+1))).mul ((sq.sub z).pow 2)
  have d := ((((constant a 2).mul b).mul (constant a p)).mul (constant a (m+1))).mul (sq.add z)
  exact fraction n d (by fun_prop) (by simp [ha,hp,hm,unit])

theorem weight55c (ha : a ≠ 0) (hp : p ≠ 0) (hm : m+1 ≠ 0) (unit : p*a^2+1 ≠ 0) :
    Admissible a (c55 m p) := by
  have b := parameter a
  have sq := (constant a p).mul (b.pow 2)
  have z := constant a 1
  have n := (constant a m).mul ((((constant a 5).mul (sq.pow 2)).add
    ((constant a (10*p)).mul (b.pow 2))).add z)
  have d := ((((constant a 2).mul b).mul (constant a p)).mul (constant a (m+1))).mul (sq.add z)
  exact fraction n d (by fun_prop) (by simp [ha,hp,hm,unit])

theorem weight178b (unit : p*a^2+1 ≠ 0) :
    Admissible a (b178 p) := by
  have b := parameter a
  have sq := (constant a p).mul (b.pow 2)
  have n := (((sq.pow 2).neg).add ((constant a (6*p)).mul (b.pow 2))).add (constant a 11)
  have d := (constant a 4).mul (sq.add (constant a 1))
  exact fraction n d (by fun_prop) (by simp [unit])

theorem weight178c (hp : p+1 ≠ 0) (unit : p*a^2+1 ≠ 0) :
    Admissible a (c178 p) := by
  have sq := (constant a p).mul ((parameter a).pow 2)
  have n := ((sq.sub (constant a 1)).pow 2).neg
  have d := (constant a (4*(p+1))).mul (sq.add (constant a 1))
  exact fraction n d (by fun_prop) (by simp [hp,unit])

end
end Ericksen.AppendixJ.Sweep
