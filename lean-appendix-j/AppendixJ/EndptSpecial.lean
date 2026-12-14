import AppendixJ.EndptSeeds
import AppendixJ.MinusRadial
import AppendixJ.PencilLinear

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

theorem raw51 (a : ℂ) :
    atC a (Minus.source s u 51) = 0 ∧
    ∀ z, varC a z (Minus.source s u 51) = Pencil.v51 (gap s u) (ratio s u) a z := by
  refine ⟨?_,Pencil.read_v51 (Minus.coordinates spec) a⟩
  have f := Normal.forcing spec a
  change atC a (condition s u 44) = 0
  simp [condition,Jet.residual,top_base f,trans_base f,rate,forceBase]

theorem raw113 (a : ℂ) :
    atC a (Minus.source s u 113) = 0 ∧
    ∀ z, varC a z (Minus.source s u 113) =
      rate a 1 * 4 * Minus.diff s u a z 18 + Minus.diff s u a (move s u a z 1) 18 := by
  have f := Normal.forcing spec a
  have b : atC a (condition s u 11) = 0 := (Minus.seed18 spec a).1
  have r (z : V) : varC a z (condition s u 11) = Minus.diff s u a z 18 := (Minus.seed18 spec a).2 z
  constructor
  · change atC a (spatial (metric s u) 1 (condition s u 11)) = 0
    rw [(split_radial a 0 (along f 1) (gradeRow18 _ _)).1,b,mul_zero]
  intro z
  change varC a z (spatial (metric s u) 1 (condition s u 11)) = _
  rw [differentiate spec f z (gradeRow18 _ _) 1 (by simp),r,r]

theorem raw190 (a : ℂ) :
    atC a (Minus.source s u 190) = 0 ∧
    ∀ z, varC a z (Minus.source s u 190) =
      rate a 0 * 4 * Minus.diff s u a z 44 + Minus.diff s u a (move s u a z 0) 44 := by
  have f := Normal.forcing spec a
  have b : atC a (condition s u 37) = 0 := (Minus.seed44 spec a).1
  have r (z : V) : varC a z (condition s u 37) = Minus.diff s u a z 44 := (Minus.seed44 spec a).2 z
  constructor
  · change atC a (spatial (metric s u) 0 (condition s u 37)) = 0
    rw [(split_radial a 0 (along f 0) (Minus.grade37 _ _)).1,b,mul_zero]
  intro z
  change varC a z (spatial (metric s u) 0 (condition s u 37)) = _
  rw [differentiate spec f z (Minus.grade37 _ _) 0 (by simp),r,r]

theorem raw212 (a : ℂ) :
    atC a (Minus.source s u 212) = 0 ∧
    ∀ z, varC a z (Minus.source s u 212) =
      rate a 1 * 4 * Pencil.v51 (gap s u) (ratio s u) a z + Pencil.v51 (gap s u) (ratio s u) a (move s u a z 1) := by
  have f := Normal.forcing spec a
  have b : atC a (condition s u 44) = 0 := (raw51 spec a).1
  have r (z : V) : varC a z (condition s u 44) = Pencil.v51 (gap s u) (ratio s u) a z := (raw51 spec a).2 z
  constructor
  · change atC a (spatial (metric s u) 1 (condition s u 44)) = 0
    rw [(split_radial a 0 (along f 1) (Minus.grade44 _ _)).1,b,mul_zero]
  intro z
  change varC a z (spatial (metric s u) 1 (condition s u 44)) = _
  rw [differentiate spec f z (Minus.grade44 _ _) 1 (by simp),r,r]

end
end Ericksen.AppendixJ.Ends
