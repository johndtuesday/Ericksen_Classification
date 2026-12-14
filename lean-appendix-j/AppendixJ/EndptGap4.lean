import AppendixJ.EndptCover

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Radix
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000

/-! Coordinate 13 in the original numbering. -/
def gap4Den : Form := Gap.polynomial [[8]]

def gap4Factors : List Factor :=
  [⟨1,0,Gap.polynomial [[-1]]⟩,
   ⟨5,0,Gap.polynomial [[1]]⟩,
   ⟨8,0,Gap.polynomial [[-4]]⟩,
   ⟨27,0,Gap.polynomial [[1]]⟩]

theorem gap4Check : checkPower .gap 4 2 gap4Den gap4Factors = true := by
  decide +kernel

theorem gap4Unit : zeroTest (.sub (.mul gap4Den (Gap.polynomial [[0],[4688],[-26823],[34894]]))
    (.mul (.c 8) (gate .gap))) = true := by
  decide +kernel

theorem gap4Power {h u : ℝ} (nz : (gate .gap).read h u ≠ 0) :
    X (4 : Fin 8) ^ 2 ∈ stage .gap h u 4 :=
  member _ _ _ _ (by decide) gap4Check (denominator_ne _ _ _ nz (by decide) gap4Unit)

end
end Ericksen.AppendixJ.Ends
