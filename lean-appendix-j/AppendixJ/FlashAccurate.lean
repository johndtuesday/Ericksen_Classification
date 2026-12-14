import AppendixJ.FlashCoordinates
import AppendixJ.FlashResiduals

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

/-! Apply all seven pivot checks in the same coordinates. -/
variable {s u : ℝ} {a : ℂ} (b : Place s u a)
include b

theorem field_zero {x : Fin 17 → Coeffs} {v : Vars} {z : Axial.Path}
    (hz : ∀ i, Represents a v (x i) (shift a z i)) (i : Fin 7) (d : ℕ)
    (ok : (extract x (field i) d).check = true) :
    (aeval z (Pivot.raw s u a (Plus.seven i))).coeff d = 0 := by
  rw [← field_eq b,shifted]
  exact Bag.Gives.zero b.toRegular (extract_eq b.toRegular hz _ _) ok

def Ready := ∀ i : Fin 7, (linePivot i && planePivot i) = true

theorem line_works (p : Ready) (y : Axial.Y) :
    Axial.Approx s u a 2 y (line a y) := by
  obtain ⟨z0,z1,z4⟩ := line_cuts a y
  refine Axial.along z0 z1 z4 (centered _ _ _ _) (line_free a y) ?_
  intro i j hj
  have e := (Bool.and_eq_true _ _).mp (p i) |>.1
  simp only [linePivot,Bool.and_eq_true] at e
  apply field_zero b (line_ok a y)
  interval_cases j
  · exact e.1
  · exact e.2

theorem plane_works (p : Ready) (x t : ℂ) :
    Axial.Approx s u a 3 (collisionPlane a x t) (lifted a x t) := by
  obtain ⟨z0,z1,z4⟩ := lifted_cuts a x t
  refine Axial.along z0 z1 z4 (centered _ _ _ _) (lifted_free b.toRegular x t) ?_
  intro i j hj
  have e := (Bool.and_eq_true _ _).mp (p i) |>.2
  simp only [planePivot,Bool.and_eq_true] at e
  apply field_zero b (plane_ok a x t)
  interval_cases j
  · exact e.1.1
  · exact e.1.2
  · exact e.2

end
end Ericksen.AppendixJ.Collision
