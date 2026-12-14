import Ericksen.CramerNumeratorColumns

namespace Ericksen.Plane.Dilation
noncomputable section
open Polynomial PressureExpr
open scoped Polynomial
set_option maxHeartbeats 800000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

@[pressure_columns] private theorem colAtrue0 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD true (pressureA L K p q) (pressureDen L K)) 0=
      -54 := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colAtrue1 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD true (pressureA L K p q) (pressureDen L K)) 1=
      72*(-9*(C K) + 18*(C L)*X + (C p)*X + (C q) - 27*X^2) := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colAtrue2 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD true (pressureA L K p q) (pressureDen L K)) 2=
      32*(-72*(C K)^2 - (C K)*(C L)*(C p) + 396*(C K)*(C L)*X + 24*(C K)*(C p)*X + 30*(C K)*(C q) - 756*(C K)*X^2 - 2*(C L)^2*(C q) - 396*(C L)^2*X^2 - 48*(C L)*(C p)*X^2 - 48*(C L)*(C q)*X + 1296*(C L)*X^3 - 108*(C L) + 72*(C p)*X^3 + 9*(C p) + 72*(C q)*X^2 - 972*X^4 + 324*X) := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colAtrue3 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD true (pressureA L K p q) (pressureDen L K)) 3=
      64*(-32*(C K)^3 + 5*(C K)^2*(C L)*(C p) + 552*(C K)^2*(C L)*X + 66*(C K)^2*(C q) - 1800*(C K)^2*X^2 + 6*(C K)*(C L)^2*(C p)*X - 6*(C K)*(C L)^2*(C q) - 1464*(C K)*(C L)^2*X^2 - 201*(C K)*(C L)*(C p)*X^2 - 252*(C K)*(C L)*(C q)*X + 6696*(C K)*(C L)*X^3 - 360*(C K)*(C L) + 408*(C K)*(C p)*X^3 + 51*(C K)*(C p) + 414*(C K)*(C q)*X^2 - 6048*(C K)*X^4 + 1944*(C K)*X + 12*(C L)^3*(C q)*X + 976*(C L)^3*X^3 + 200*(C L)^2*(C p)*X^3 - 32*(C L)^2*(C p) + 198*(C L)^2*(C q)*X^2 - 5544*(C L)^2*X^4 + 720*(C L)^2*X - 672*(C L)*(C p)*X^4 + 114*(C L)*(C p)*X - 672*(C L)*(C q)*X^3 + 24*(C L)*(C q) + 9072*(C L)*X^5 - 4104*(C L)*X^2 + 504*(C p)*X^5 - 207*(C p)*X^2 + 504*(C q)*X^4 - 72*(C q)*X - 4536*X^6 + 4104*X^3 - 432) := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colAfalse0 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD false (pressureA L K p q) (pressureDen L K)) 0=
      12*(-(C K)*(C p) - 6*(C K)*X - 2*(C L)*(C q) + 6*(C L)*X^2 + 3*(C p)*X^2 + 6*(C q)*X - 6*X^3 + 6) := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colAfalse1 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD false (pressureA L K p q) (pressureDen L K)) 1=
      192*(-4*(C K)^2*X + (C K)*(C L)*(C p)*X - (C K)*(C L)*(C q) + 12*(C K)*(C L)*X^2 + 6*(C K)*(C q)*X - 16*(C K)*X^3 + 4*(C K) + 2*(C L)^2*(C q)*X - 8*(C L)^2*X^3 - 4*(C L)*(C p)*X^3 - 2*(C L)*(C p) - 12*(C L)*(C q)*X^2 + 20*(C L)*X^4 - 8*(C L)*X + 6*(C p)*X^4 + 3*(C p)*X + 12*(C q)*X^3 - 3*(C q) - 12*X^5 + 12*X^2) := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colAfalse2 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD false (pressureA L K p q) (pressureDen L K)) 2=
      64*(-32*(C K)^3*X + 11*(C K)^2*(C L)*(C p)*X - 8*(C K)^2*(C L)*(C q) + 232*(C K)^2*(C L)*X^2 - 36*(C K)^2*(C p)*X^2 + 102*(C K)^2*(C q)*X - 440*(C K)^2*X^3 + 32*(C K)^2 - 19*(C K)*(C L)^2*(C p)*X^2 + 38*(C K)*(C L)^2*(C q)*X - 400*(C K)*(C L)^2*X^3 - 5*(C K)*(C L)*(C p)*X^3 - 19*(C K)*(C L)*(C p) - 414*(C K)*(C L)*(C q)*X^2 + 1280*(C K)*(C L)*X^4 - 272*(C K)*(C L)*X + 120*(C K)*(C p)*X^4 + 141*(C K)*(C p)*X + 510*(C K)*(C q)*X^3 - 78*(C K)*(C q) - 912*(C K)*X^5 + 624*(C K)*X^2 - 38*(C L)^3*(C q)*X^2 + 200*(C L)^3*X^4 + 100*(C L)^2*(C p)*X^4 + 32*(C L)^2*(C p)*X + 390*(C L)^2*(C q)*X^3 - 6*(C L)^2*(C q) - 872*(C L)^2*X^5 + 272*(C L)^2*X^2 - 336*(C L)*(C p)*X^5 - 141*(C L)*(C p)*X^2 - 840*(C L)*(C q)*X^4 + 192*(C L)*(C q)*X + 1176*(C L)*X^6 - 960*(C L)*X^3 + 72*(C L) + 252*(C p)*X^6 + 45*(C p)*X^3 - 81*(C p) + 504*(C q)*X^5 - 288*(C q)*X^2 - 504*X^7 + 720*X^4 - 216*X) := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colAfalse3 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD false (pressureA L K p q) (pressureDen L K)) 3=
      2048*((C K)*X - (C L)*X^2 + X^3 - 1)*((C K)^2*(C L)*(C p) + 12*(C K)^2*(C L)*X - 9*(C K)^2*(C p)*X + 6*(C K)^2*(C q) - 54*(C K)^2*X^2 - 2*(C K)*(C L)^2*(C p)*X + 2*(C K)*(C L)^2*(C q) - 36*(C K)*(C L)^2*X^2 + 12*(C K)*(C L)*(C p)*X^2 - 42*(C K)*(C L)*(C q)*X + 192*(C K)*(C L)*X^3 - 12*(C K)*(C L) + 6*(C K)*(C p)*X^3 + 12*(C K)*(C p) + 72*(C K)*(C q)*X^2 - 180*(C K)*X^4 + 72*(C K)*X - 4*(C L)^3*(C q)*X + 24*(C L)^3*X^3 + 12*(C L)^2*(C p)*X^3 + 60*(C L)^2*(C q)*X^2 - 150*(C L)^2*X^4 + 24*(C L)^2*X - 63*(C L)*(C p)*X^4 - 18*(C L)*(C p)*X - 168*(C L)*(C q)*X^3 + 6*(C L)*(C q) + 252*(C L)*X^5 - 144*(C L)*X^2 + 63*(C p)*X^5 + 18*(C p)*X^2 + 126*(C q)*X^4 - 18*(C q)*X - 126*X^6 + 144*X^3 - 18) := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colKtrue0 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD true (pressureK L K p q) (pressureDen L K)) 0=
      18 := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colKtrue1 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD true (pressureK L K p q) (pressureDen L K)) 1=
      -12*(-16*(C K) + 32*(C L)*X + 6*(C p)*X + 3*(C q) - 48*X^2) := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colKtrue2 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD true (pressureK L K p q) (pressureDen L K)) 2=
      -16*(-32*(C K)^2 + 200*(C K)*(C L)*X + 30*(C K)*(C p)*X + 24*(C K)*(C q) - 408*(C K)*X^2 - 200*(C L)^2*X^2 - 69*(C L)*(C p)*X^2 - 48*(C L)*(C q)*X + 672*(C L)*X^3 - 72*(C L) + 108*(C p)*X^3 + 9*(C p) + 72*(C q)*X^2 - 504*X^4 + 216*X) := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colKtrue3 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD true (pressureK L K p q) (pressureDen L K)) 3=
      -64*(96*(C K)^2*(C L)*X - 4*(C K)^2*(C p)*X + 16*(C K)^2*(C q) - 432*(C K)^2*X^2 - 288*(C K)*(C L)^2*X^2 - 77*(C K)*(C L)*(C p)*X^2 - 94*(C K)*(C L)*(C q)*X + 1536*(C K)*(C L)*X^3 - 96*(C K)*(C L) + 228*(C K)*(C p)*X^3 + 18*(C K)*(C p) + 177*(C K)*(C q)*X^2 - 1440*(C K)*X^4 + 576*(C K)*X + 192*(C L)^3*X^3 + 92*(C L)^2*(C p)*X^3 + 91*(C L)^2*(C q)*X^2 - 1200*(C L)^2*X^4 + 192*(C L)^2*X - 354*(C L)*(C p)*X^4 + 42*(C L)*(C p)*X - 288*(C L)*(C q)*X^3 + 33*(C L)*(C q) + 2016*(C L)*X^5 - 1152*(C L)*X^2 + 270*(C p)*X^5 - 171*(C p)*X^2 + 207*(C q)*X^4 - 90*(C q)*X - 1008*X^6 + 1152*X^3 - 144) := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colKfalse0 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD false (pressureK L K p q) (pressureDen L K)) 0=
      -36*X*((C p)*X + (C q)) := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colKfalse1 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD false (pressureK L K p q) (pressureDen L K)) 1=
      -96*X*((C K)*(C p)*X + 4*(C K)*(C q) - 5*(C L)*(C p)*X^2 - 8*(C L)*(C q)*X + 9*(C p)*X^3 + 3*(C p) + 12*(C q)*X^2) := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colKfalse2 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD false (pressureK L K p q) (pressureDen L K)) 2=
      -64*X*(-14*(C K)^2*(C p)*X + 16*(C K)^2*(C q) - (C K)*(C L)*(C p)*X^2 - 91*(C K)*(C L)*(C q)*X + 57*(C K)*(C p)*X^3 + 30*(C K)*(C p) + 177*(C K)*(C q)*X^2 + 31*(C L)^2*(C p)*X^3 + 91*(C L)^2*(C q)*X^2 - 150*(C L)*(C p)*X^4 - 33*(C L)*(C p)*X - 300*(C L)*(C q)*X^3 + 27*(C L)*(C q) + 135*(C p)*X^5 + 9*(C p)*X^2 + 225*(C q)*X^4 - 81*(C q)*X) := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

@[pressure_columns] private theorem colKfalse3 (L K p q : ℝ) :
    pressureColumn (pressureQuotientD false (pressureK L K p q) (pressureDen L K)) 3=
      -1024*X*((C K)*X - (C L)*X^2 + X^3 - 1)*(-4*(C K)^2*(C p) + 9*(C K)*(C L)*(C p)*X - 10*(C K)*(C L)*(C q) - 3*(C K)*(C p)*X^2 + 30*(C K)*(C q)*X + (C L)^2*(C p)*X^2 + 20*(C L)^2*(C q)*X - 30*(C L)*(C p)*X^3 - 3*(C L)*(C p) - 90*(C L)*(C q)*X^2 + 45*(C p)*X^4 + 9*(C p)*X + 90*(C q)*X^3) := by
  unfold pressureQuotientD;expand_pressure_columns <;> ring

/-- Leading terms of the two u-derivative numerators. -/
theorem pressure_derivative_constant_columns (L K p q : ℝ) :
    pressureColumn (pressureQuotientD true (pressureA L K p q) (pressureDen L K)) 0= -54 ∧
    pressureColumn (pressureQuotientD true (pressureK L K p q) (pressureDen L K)) 0=18 :=
  ⟨colAtrue0 L K p q,colKtrue0 L K p q⟩

end
end Ericksen.Plane.Dilation
