import AppendixJ.EndptCover

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Radix
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000

/-! Coordinate 15 in the original numbering. -/
def gap6Den : Form := Gap.polynomial [[4]]

def gap6Factors : List Factor :=
  [⟨8,0,Gap.polynomial [[-1]]⟩]

theorem gap6Check : checkPower .gap 6 2 gap6Den gap6Factors = true := by
  decide +kernel

theorem gap6Unit : zeroTest (.sub (.mul gap6Den (Gap.polynomial [[0],[4688],[-26823],[34894]]))
    (.mul (.c 4) (gate .gap))) = true := by
  decide +kernel

theorem gap6Power {h u : ℝ} (nz : (gate .gap).read h u ≠ 0) :
    X (6 : Fin 8) ^ 2 ∈ stage .gap h u 6 :=
  member _ _ _ _ (by decide) gap6Check (denominator_ne _ _ _ nz (by decide) gap6Unit)

end
end Ericksen.AppendixJ.Ends
