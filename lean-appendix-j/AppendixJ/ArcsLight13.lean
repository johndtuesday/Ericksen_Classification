import AppendixJ.ArcsVerify

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem noLinear13 : noLinear Axial.source13 = true := by
  simp only [noLinear,← Fast.run_eq]
  decide +kernel

theorem onTwo13 : onTwo Axial.source13 = true := by
  simp only [onTwo,quadratic,← Fast.run_eq]
  decide +kernel

theorem onThree13 : onThree Axial.source13 = true := by
  simp only [onThree,restricted,← Fast.run_eq]
  decide +kernel

theorem left13 : left Axial.source13 = true := by decide +kernel

theorem right13 : right Axial.source13 = true := by decide +kernel


end
end Ericksen.AppendixJ.ArcJet
