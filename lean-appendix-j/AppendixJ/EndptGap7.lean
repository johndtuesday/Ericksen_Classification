import AppendixJ.EndptCover

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Radix
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000

/-! Coordinate 16 in the original numbering. -/
def gap7Den : Form := Gap.polynomial [[4]]

def gap7Factors : List Factor :=
  [⟨5,0,Gap.polynomial [[-1]]⟩]

theorem gap7Check : checkPower .gap 7 2 gap7Den gap7Factors = true := by
  decide +kernel

theorem gap7Unit : zeroTest (.sub (.mul gap7Den (Gap.polynomial [[0],[4688],[-26823],[34894]]))
    (.mul (.c 4) (gate .gap))) = true := by
  decide +kernel

theorem gap7Power {h u : ℝ} (nz : (gate .gap).read h u ≠ 0) :
    X (7 : Fin 8) ^ 2 ∈ stage .gap h u 7 :=
  member _ _ _ _ (by decide) gap7Check (denominator_ne _ _ _ nz (by decide) gap7Unit)

end
end Ericksen.AppendixJ.Ends
