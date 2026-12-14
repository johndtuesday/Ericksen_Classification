import AppendixJ.EndptCover

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Radix
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000

/-! Coordinate 11 in the original numbering. -/
def gap3Den : Form := Gap.polynomial [[-64],[128]]

def gap3Factors : List Factor :=
  [⟨1,0,Gap.polynomial [[-49],[488],[-780]]⟩,
   ⟨5,0,Gap.polynomial [[231],[904],[-2732]]⟩,
   ⟨8,0,Gap.polynomial [[-644],[-3200],[8976]]⟩,
   ⟨12,0,Gap.polynomial [[52],[224],[-656]]⟩,
   ⟨27,0,Gap.polynomial [[97],[464],[-2692]]⟩,
   ⟨31,0,Gap.polynomial [[68],[552]]⟩,
   ⟨33,0,Gap.polynomial [[16],[-32]]⟩,
   ⟨35,0,Gap.polynomial [[4],[16],[-48]]⟩]

theorem gap3Check : checkPower .gap 3 2 gap3Den gap3Factors = true := by
  decide +kernel

theorem gap3Unit : zeroTest (.sub (.mul gap3Den (Gap.polynomial [[0],[-4688],[17447]]))
    (.mul (.c 64) (gate .gap))) = true := by
  decide +kernel

theorem gap3Power {h u : ℝ} (nz : (gate .gap).read h u ≠ 0) :
    X (3 : Fin 8) ^ 2 ∈ stage .gap h u 3 :=
  member _ _ _ _ (by decide) gap3Check (denominator_ne _ _ _ nz (by decide) gap3Unit)

end
end Ericksen.AppendixJ.Ends
