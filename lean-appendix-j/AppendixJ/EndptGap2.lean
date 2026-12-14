import AppendixJ.EndptCover

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Radix
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000

/-! Coordinate 9 in the original numbering. -/
def gap2Den : Form := Gap.polynomial [[0],[-3840],[7680]]

def gap2Factors : List Factor :=
  [⟨1,0,Gap.polynomial [[114],[-1614],[2772]]⟩,
   ⟨5,0,Gap.polynomial [[466],[-542],[-780]]⟩,
   ⟨8,0,Gap.polynomial [[-1608],[3576],[-720]]⟩,
   ⟨12,0,Gap.polynomial [[36],[96],[-336]]⟩,
   ⟨18,0,Gap.polynomial [[12],[-24]]⟩,
   ⟨20,0,Gap.polynomial [[176],[-112],[-480]]⟩,
   ⟨27,0,Gap.polynomial [[394],[-1618],[1356]]⟩,
   ⟨31,0,Gap.polynomial [[184],[-216]]⟩,
   ⟨33,0,Gap.polynomial [[-24],[48]]⟩,
   ⟨35,0,Gap.polynomial [[-12],[0],[48]]⟩]

theorem gap2Check : checkPower .gap 2 2 gap2Den gap2Factors = true := by
  decide +kernel

theorem gap2Unit : zeroTest (.sub (.mul gap2Den (Gap.polynomial [[-4688],[17447]]))
    (.mul (.c 3840) (gate .gap))) = true := by
  decide +kernel

theorem gap2Power {h u : ℝ} (nz : (gate .gap).read h u ≠ 0) :
    X (2 : Fin 8) ^ 2 ∈ stage .gap h u 2 :=
  member _ _ _ _ (by decide) gap2Check (denominator_ne _ _ _ nz (by decide) gap2Unit)

end
end Ericksen.AppendixJ.Ends
