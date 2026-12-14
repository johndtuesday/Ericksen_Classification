import CylinderRows
import ScaleJetWitness
import AppendixJ.CylinderDensity

namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Compatibility MvPolynomial

/-- The six q coordinates have exactly weight two along the polynomial test fields. -/
theorem cylinder_real_q (m : Fin 3) (a b : ℝ) (y : V) (j : Fin 6) :
    qValue (scaleTestField (cylinderRates m a b)) (scaleTestBrackets (cylinderBrackets m a b)) y j =
      cylinderFirst m a b j * (y 0)^2 := by
  unfold qValue
  rw [scale_test_jet, ← cylinder_q_selection m a b j]
  ring

/-- The two cubic slots in the full paper state both vanish. -/
theorem cylinder_real_tau (m : Fin 3) (a b : ℝ) (y : V) (j : Fin 2) :
    tauValue (scaleTestField (cylinderRates m a b)) (scaleTestBrackets (cylinderBrackets m a b)) y j = 0 := by
  unfold tauValue jet
  simp only [cylinder_real_q,scale_test_quadratic]
  rw [show 2 * cylinderRates m a b (unpack (m := 3) (n := 6) (tSlot j)).1 *
    cylinderFirst m a b (unpack (m := 3) (n := 6) (tSlot j)).2 = 0 by
      rw [mul_assoc,cylinder_tau_selection,mul_zero],zero_mul]

/-- The real polynomial test at scale one agrees with all seventeen coordinates. -/
theorem cylinder_real_state (m : Fin 3) (a b : ℝ) :
    state17 (scaleTestField (cylinderRates m a b)) (scaleTestBrackets (cylinderBrackets m a b)) (fun _ => 1) =
      cylinderState m a b := by
  funext j
  induction j using @Fin.addCases 15 2 with
  | left j => induction j using @Fin.addCases 9 6 with
    | left j => simp [state17,state15,cylinderState,scaleTestBrackets]
    | right j => simp [state17,state15,cylinderState,cylinder_real_q]
  | right j => simp [state17,cylinderState,cylinder_real_tau]

/-- Real points of every labeled cylinder cone annihilate the actual
radical differential ideal at any simple spectrum. -/
theorem real_cylinder_in_cone (d : V) (spec : Spectrum d) (m : Fin 3) (a b : ℝ) :
    cylinderState m (a : ℂ) (b : ℂ) ∈ zeroLocus (paperIdeal d) := by
  have compat := scale_test_in_paper_cone d spec (cylinderRates m a b) (cylinderBrackets m a b)
    (cylinder_rate_bracket m a b) (fun y => ?_) (fun _ => 1)
  · rw [cylinder_real_state] at compat
    have coords : (fun j => ((cylinderState m a b j : ℝ) : ℂ)) = cylinderState m (a : ℂ) (b : ℂ) :=
      funext (cylinderState_map Complex.ofRealHom m a b)
    rwa [coords] at compat
  · have jetEq : jet (scaleTestField (cylinderRates m a b)) (scaleTestBrackets (cylinderBrackets m a b)) y =
        cylinderJet m a b (y 0) := by
      funext j
      rw [scale_test_jet,cylinderJet]
      ring
    rw [jetEq]
    exact cylinder_raw_rows m a b (y 0) d spec

/-- Every complex mixing parameter, including both unmixed directions and
the vertex, gives a point of the original seventeen-coordinate paper cone. -/
theorem complex_cylinder_in_cone (d : V) (spec : Spectrum d) (m : Fin 3) (a b : ℂ) :
    cylinderState m a b ∈ zeroLocus (paperIdeal d) :=
  cylinder_complexification m (paperIdeal d) (real_cylinder_in_cone d spec m) a b

end Ericksen.AppendixJ.Integration
