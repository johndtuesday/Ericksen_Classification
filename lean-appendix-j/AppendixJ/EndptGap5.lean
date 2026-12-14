import AppendixJ.EndptCover

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Radix
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000

/-! Coordinate 14 in the original numbering. -/
def gap5Den : Form := Gap.polynomial [[-64],[128]]

def gap5Factors : List Factor :=
  [⟨1,0,Gap.polynomial [[21],[-42]]⟩,
   ⟨8,0,Gap.polynomial [[4],[-8]]⟩,
   ⟨13,0,Gap.polynomial [[-20],[40]]⟩,
   ⟨27,0,Gap.polynomial [[5],[-22]]⟩,
   ⟨31,0,Gap.polynomial [[6]]⟩,
   ⟨38,0,Gap.polynomial [[4],[-8]]⟩]

theorem gap5Check : checkPower .gap 5 2 gap5Den gap5Factors = true := by
  decide +kernel

theorem gap5Unit : zeroTest (.sub (.mul gap5Den (Gap.polynomial [[0],[-4688],[17447]]))
    (.mul (.c 64) (gate .gap))) = true := by
  decide +kernel

theorem gap5Power {h u : ℝ} (nz : (gate .gap).read h u ≠ 0) :
    X (5 : Fin 8) ^ 2 ∈ stage .gap h u 5 :=
  member _ _ _ _ (by decide) gap5Check (denominator_ne _ _ _ nz (by decide) gap5Unit)

end
end Ericksen.AppendixJ.Ends
