import Ericksen.ReciprocalShapeColumns

namespace Ericksen.Plane.Dilation
noncomputable section
open Polynomial PressureExpr
open scoped Polynomial
set_option maxHeartbeats 800000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

@[pressure_columns] private theorem colV0 (L K p q : ℝ) :
    pressureColumn (pressureV L K p q) 0=
      (C p)*X + (C q) := by
  unfold pressureV;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colV1 (L K p q : ℝ) :
    pressureColumn (pressureV L K p q) 1=
      4*(C p)*((C K)*X - (C L)*X^2 + X^3 - 1) := by
  unfold pressureV;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colV2 (L K p q : ℝ) :
    pressureColumn (pressureV L K p q) 2=
      0 := by
  unfold pressureV;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colV3 (L K p q : ℝ) :
    pressureColumn (pressureV L K p q) 3=
      0 := by
  unfold pressureV;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colV4 (L K p q : ℝ) :
    pressureColumn (pressureV L K p q) 4=
      0 := by
  unfold pressureV;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colA0 (L K p q : ℝ) :
    pressureColumn (pressureA L K p q) 0=
      3*(2*(C L) + (C p) - 6*X) := by
  unfold pressureA;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colA1 (L K p q : ℝ) :
    pressureColumn (pressureA L K p q) 1=
      4*(8*(C K)*(C L) + 3*(C K)*(C p) - 30*(C K)*X - 16*(C L)^2*X - 8*(C L)*(C p)*X - 2*(C L)*(C q) + 78*(C L)*X^2 + 15*(C p)*X^2 + 6*(C q)*X - 78*X^3 + 6) := by
  unfold pressureA;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colA2 (L K p q : ℝ) :
    pressureColumn (pressureA L K p q) 2=
      32*(-4*(C K)^2*X - 6*(C K)*(C L)^2*X - 2*(C K)*(C L)*(C p)*X - (C K)*(C L)*(C q) + 48*(C K)*(C L)*X^2 + 9*(C K)*(C p)*X^2 + 6*(C K)*(C q)*X - 70*(C K)*X^3 + 4*(C K) + 6*(C L)^3*X^2 + 3*(C L)^2*(C p)*X^2 + 2*(C L)^2*(C q)*X - 50*(C L)^2*X^3 + 6*(C L)^2 - 16*(C L)*(C p)*X^3 + (C L)*(C p) - 12*(C L)*(C q)*X^2 + 110*(C L)*X^4 - 44*(C L)*X + 15*(C p)*X^4 - 6*(C p)*X + 12*(C q)*X^3 - 3*(C q) - 66*X^5 + 66*X^2) := by
  unfold pressureA;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colA3 (L K p q : ℝ) :
    pressureColumn (pressureA L K p q) 3=
      64*((C K)*X - (C L)*X^2 + X^3 - 1)*((C K)*(C L)*(C p) + 36*(C K)*(C L)*X + 6*(C K)*(C p)*X + 6*(C K)*(C q) - 108*(C K)*X^2 + 2*(C L)^2*(C q) - 36*(C L)^2*X^2 - 18*(C L)*(C p)*X^2 - 24*(C L)*(C q)*X + 144*(C L)*X^3 - 36*(C L) + 30*(C p)*X^3 - 3*(C p) + 36*(C q)*X^2 - 108*X^4 + 108*X) := by
  unfold pressureA;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colA4 (L K p q : ℝ) :
    pressureColumn (pressureA L K p q) 4=
      256*((C K)*X - (C L)*X^2 + X^3 - 1)^2*(8*(C K)*(C L) - 48*(C K)*X - 2*(C L)^3 - (C L)^2*(C p) + 2*(C L)^2*X - 2*(C L)*(C p)*X - 8*(C L)*(C q) + 42*(C L)*X^2 + 15*(C p)*X^2 + 24*(C q)*X - 42*X^3 + 24) := by
  unfold pressureA;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colK0 (L K p q : ℝ) :
    pressureColumn (pressureK L K p q) 0=
      6*X := by
  unfold pressureK;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colK1 (L K p q : ℝ) :
    pressureColumn (pressureK L K p q) 1=
      -4*X*(-8*(C K) + 16*(C L)*X + 3*(C p)*X + 3*(C q) - 24*X^2) := by
  unfold pressureK;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colK2 (L K p q : ℝ) :
    pressureColumn (pressureK L K p q) 2=
      -16*X*(12*(C K)*(C L)*X + (C K)*(C p)*X + 4*(C K)*(C q) - 36*(C K)*X^2 - 12*(C L)^2*X^2 - 5*(C L)*(C p)*X^2 - 8*(C L)*(C q)*X + 48*(C L)*X^3 - 12*(C L) + 9*(C p)*X^3 + 3*(C p) + 12*(C q)*X^2 - 36*X^4 + 36*X) := by
  unfold pressureK;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colK3 (L K p q : ℝ) :
    pressureColumn (pressureK L K p q) 3=
      -64*X*((C K)*X - (C L)*X^2 + X^3 - 1)*(-2*(C K)*(C p) - 24*(C K)*X - (C L)*(C p)*X - 5*(C L)*(C q) + 24*(C L)*X^2 + 9*(C p)*X^2 + 15*(C q)*X - 24*X^3 + 24) := by
  unfold pressureK;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colK4 (L K p q : ℝ) :
    pressureColumn (pressureK L K p q) 4=
      -256*X*((C K)*X - (C L)*X^2 + X^3 - 1)^2*(-8*(C K) + 2*(C L)^2 + (C L)*(C p) + 4*(C L)*X + 3*(C p)*X + 6*(C q) - 6*X^2) := by
  unfold pressureK;expand_pressure_columns <;> ring

/-- Leading terms of both Cramer numerators at reciprocal infinity. -/
theorem pressure_numerator_constant_columns (L K p q : ℝ) :
    pressureColumn (pressureA L K p q) 0=3*(2*C L+C p-6*X) ∧
    pressureColumn (pressureK L K p q) 0=6*X :=
  ⟨colA0 L K p q,colK0 L K p q⟩

end
end Ericksen.Plane.Dilation
