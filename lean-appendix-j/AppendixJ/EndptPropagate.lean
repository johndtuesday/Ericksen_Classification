import AppendixJ.EndptSeeds

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ

variable {s u a : ℂ} (spec : Angle.Simple s u)
include spec

theorem starts88 (a : ℂ) : Starts a (Minus.source s u 88)
    (Quadratic.next s u a 0 4 (Quadratic.next s u a 0 3 (qa a (gap s u) (Pivot.scale s u)))) :=
  propagate spec (gradeRow10 _ _) (starts10 spec a) 0

theorem starts89 (a : ℂ) : Starts a (Minus.source s u 89)
    (Quadratic.next s u a 1 4 (Quadratic.next s u a 0 3 (qa a (gap s u) (Pivot.scale s u)))) :=
  propagate spec (gradeRow10 _ _) (starts10 spec a) 1

theorem starts99 (a : ℂ) : Starts a (Minus.source s u 99)
    (Quadratic.next s u a 2 4 (Quadratic.next s u a 0 3 (fun z => Pivot.scale s u * qb (gap s u) (Pivot.scale s u) z))) :=
  propagate spec (gradeRow13 _ _) (starts13 spec a) 2

theorem starts109 (a : ℂ) : Starts a (Minus.source s u 109)
    (Quadratic.next s u a 0 4 (Quadratic.next s u a 0 3 (qb (gap s u) (Pivot.scale s u)))) :=
  propagate spec (gradeRow17 _ _) (starts17 spec a) 0

theorem starts111 (a : ℂ) : Starts a (Minus.source s u 111)
    (Quadratic.next s u a 2 4 (Quadratic.next s u a 0 3 (qb (gap s u) (Pivot.scale s u)))) :=
  propagate spec (gradeRow17 _ _) (starts17 spec a) 2

theorem starts121 (a : ℂ) : Starts a (Minus.source s u 121)
    (Quadratic.next s u a 0 4 (Quadratic.next s u a 1 3 (qa a (gap s u) (Pivot.scale s u)))) :=
  propagate spec (gradeRow21 _ _) (starts21 spec a) 0

theorem starts123 (a : ℂ) : Starts a (Minus.source s u 123)
    (Quadratic.next s u a 2 4 (Quadratic.next s u a 1 3 (qa a (gap s u) (Pivot.scale s u)))) :=
  propagate spec (gradeRow21 _ _) (starts21 spec a) 2

theorem starts131 (a : ℂ) : Starts a (Minus.source s u 131)
    (Quadratic.next s u a 1 4 (Quadratic.next s u a 1 3 (fun z => Pivot.scale s u * qb (gap s u) (Pivot.scale s u) z))) :=
  propagate spec (gradeRow24 _ _) (starts24 spec a) 1

theorem starts143 (a : ℂ) : Starts a (Minus.source s u 143)
    (Quadratic.next s u a 1 4 (Quadratic.next s u a 1 3 (qb (gap s u) (Pivot.scale s u)))) :=
  propagate spec (gradeRow28 _ _) (starts28 spec a) 1

theorem starts156 (a : ℂ) : Starts a (Minus.source s u 156)
    (Quadratic.next s u a 2 4 (Quadratic.next s u a 2 3 (qa a (gap s u) (Pivot.scale s u)))) :=
  propagate spec (gradeRow32 _ _) (starts32 spec a) 2

theorem starts165 (a : ℂ) : Starts a (Minus.source s u 165)
    (Quadratic.next s u a 2 4 (Quadratic.next s u a 2 3 (fun z => Pivot.scale s u * qb (gap s u) (Pivot.scale s u) z))) :=
  propagate spec (gradeRow35 _ _) (starts35 spec a) 2

theorem starts177 (a : ℂ) : Starts a (Minus.source s u 177)
    (Quadratic.next s u a 2 4 (Quadratic.next s u a 2 3 (qb (gap s u) (Pivot.scale s u)))) :=
  propagate spec (gradeRow39 _ _) (starts39 spec a) 2

end
end Ericksen.AppendixJ.Ends
