import Ericksen.PressureColumnArithmetic

namespace Ericksen.Plane.Dilation
noncomputable section
open Polynomial PressureExpr
open scoped Polynomial
set_option maxHeartbeats 800000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

@[pressure_columns] private theorem colB0 (L K : ℝ) :
    pressureColumn (pressureB L K) 0=
      (C K)*X - (C L)*X^2 + X^3 - 1 := by
  unfold pressureB;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colB1 (L K : ℝ) :
    pressureColumn (pressureB L K) 1=
      0 := by
  unfold pressureB;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colB2 (L K : ℝ) :
    pressureColumn (pressureB L K) 2=
      0 := by
  unfold pressureB;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colB3 (L K : ℝ) :
    pressureColumn (pressureB L K) 3=
      0 := by
  unfold pressureB;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colB4 (L K : ℝ) :
    pressureColumn (pressureB L K) 4=
      0 := by
  unfold pressureB;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colH0 (L K : ℝ) :
    pressureColumn (pressureH L K) 0=
      -1 := by
  unfold pressureH;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colH1 (L K : ℝ) :
    pressureColumn (pressureH L K) 1=
      -4*((C K) - 2*(C L)*X + 3*X^2) := by
  unfold pressureH;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colH2 (L K : ℝ) :
    pressureColumn (pressureH L K) 2=
      -16*(-(C L) + 3*X)*((C K)*X - (C L)*X^2 + X^3 - 1) := by
  unfold pressureH;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colH3 (L K : ℝ) :
    pressureColumn (pressureH L K) 3=
      -64*((C K)*X - (C L)*X^2 + X^3 - 1)^2 := by
  unfold pressureH;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colH4 (L K : ℝ) :
    pressureColumn (pressureH L K) 4=
      0 := by
  unfold pressureH;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colH5 (L K : ℝ) : pressureColumn (pressureH L K) 5=0 := by
  unfold pressureH;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colT0 (L K : ℝ) :
    pressureColumn (pressureT L K) 0=
      -1 := by
  unfold pressureT;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colT1 (L K : ℝ) :
    pressureColumn (pressureT L K) 1=
      0 := by
  unfold pressureT;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colT2 (L K : ℝ) :
    pressureColumn (pressureT L K) 2=
      16*(-(C L) + 3*X)*((C K)*X - (C L)*X^2 + X^3 - 1) := by
  unfold pressureT;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colT3 (L K : ℝ) :
    pressureColumn (pressureT L K) 3=
      128*((C K)*X - (C L)*X^2 + X^3 - 1)^2 := by
  unfold pressureT;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colT4 (L K : ℝ) :
    pressureColumn (pressureT L K) 4=
      0 := by
  unfold pressureT;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colG0 (L K : ℝ) :
    pressureColumn (pressureG L K) 0=
      -(C L) + 3*X := by
  unfold pressureG;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colG1 (L K : ℝ) :
    pressureColumn (pressureG L K) 1=
      12*((C K)*X - (C L)*X^2 + X^3 - 1) := by
  unfold pressureG;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colG2 (L K : ℝ) :
    pressureColumn (pressureG L K) 2=
      0 := by
  unfold pressureG;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colG3 (L K : ℝ) :
    pressureColumn (pressureG L K) 3=
      0 := by
  unfold pressureG;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colG4 (L K : ℝ) :
    pressureColumn (pressureG L K) 4=
      0 := by
  unfold pressureG;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colDen0 (L K : ℝ) :
    pressureColumn (pressureDen L K) 0=
      3 := by
  unfold pressureDen;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colDen1 (L K : ℝ) :
    pressureColumn (pressureDen L K) 1=
      16*((C K) - 2*(C L)*X + 3*X^2) := by
  unfold pressureDen;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colDen2 (L K : ℝ) :
    pressureColumn (pressureDen L K) 2=
      96*(-(C L) + 3*X)*((C K)*X - (C L)*X^2 + X^3 - 1) := by
  unfold pressureDen;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colDen3 (L K : ℝ) :
    pressureColumn (pressureDen L K) 3=
      768*((C K)*X - (C L)*X^2 + X^3 - 1)^2 := by
  unfold pressureDen;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colDen4 (L K : ℝ) :
    pressureColumn (pressureDen L K) 4=
      256*(4*(C K) - (C L)^2 - 2*(C L)*X + 3*X^2)*((C K)*X - (C L)*X^2 + X^3 - 1)^2 := by
  unfold pressureDen;expand_pressure_columns <;> ring

/-- Leading shear and the first two terms of the common denominator. -/
theorem pressure_leading_columns (L K : ℝ) :
    pressureColumn (pressureH L K) 0= -1 ∧ pressureColumn (pressureDen L K) 0=3 ∧
    pressureColumn (pressureDen L K) 1=16*(C K-2*C L*X+3*X^2) :=
  ⟨colH0 L K,colDen0 L K,colDen1 L K⟩

end
end Ericksen.Plane.Dilation
