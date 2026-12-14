import CoframeGeometry
import Ericksen.ZeroTwistFibre

namespace Ericksen.AppendixJ.Examples
open Ericksen Plane Ericksen.Frame Ericksen.AppendixJ Ericksen.AppendixJ.Integration MvPolynomial

/-- Only the final derivative slot is nonzero. -/
def testState (j : Fin 17) : ℂ := if j.val = 16 then Complex.I else 0
noncomputable def testMetric : Vec 3 := ![4,1,1/4]

theorem testSpectrum : Spectrum testMetric := by
  constructor <;> norm_num [testMetric,Matrix.cons_val_two]

example : SpatialCoframe 4 (1/4) testState
    ((circuitColumns testMetric).map (eval testState)) := by
  simpa [testMetric,Matrix.cons_val_two] using circuit_spatial_coframe _ testSpectrum testState

example :
    ((circuitColumns testMetric).map (eval testState)) 13 2 = Complex.I := by
  exact (circuit_selected _ testSpectrum testState).2.2.2.2.2.2.2.symm

/-- The circuit identities apply here even though this state lies
outside the full compatibility locus. -/
example : testState ∉ zeroLocus (paperIdeal testMetric) := by
  intro hit
  have eq := compatible_zero_brackets testSpectrum hit (by
    funext j
    fin_cases j <;> rfl)
  exact Complex.I_ne_zero (congrFun eq 16)

end Ericksen.AppendixJ.Examples
