import AppendixJ.EndptCover

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Radix
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000

/-! Coordinate 11 in the original numbering. -/
def second3Den : Form := Gap.polynomial [[0,48,-144,144,-48],[0,0,48,-96,48]]

def second3Factors : List Factor :=
  [⟨0,0,Gap.polynomial [[72,-216,246,-162,90,-30],[0,72,-144,132,-120,60],[0,0,0,0,30,-30]]⟩,
   ⟨3,0,Gap.polynomial [[36,-84,60,-12],[0,60,-72,12],[0,0,24]]⟩,
   ⟨4,0,Gap.polynomial [[-180,540,-540,180],[0,-180,360,-180]]⟩,
   ⟨7,0,Gap.polynomial [[78,-240,252,-96,6],[0,150,-276,102,24],[0,0,72,-42,-30]]⟩,
   ⟨12,0,Gap.polynomial [[-24,72,-72,24],[0,-48,90,-36,-6],[0,0,-24,18,6]]⟩,
   ⟨16,0,Gap.polynomial [[-6,12,-6],[0,-6,6]]⟩,
   ⟨19,0,Gap.polynomial [[44,-132,132,-44],[0,44,-88,44]]⟩,
   ⟨30,0,Gap.polynomial [[0,12,-36,36,-12],[0,0,12,-24,12]]⟩,
   ⟨32,0,Gap.polynomial [[12,-12,3,-3],[0,0,0,3]]⟩,
   ⟨34,0,Gap.polynomial [[16,-32,16],[0,16,-16]]⟩,
   ⟨35,0,Gap.polynomial [[-6,18,-18,6],[0,-12,24,-12],[0,0,-6,6]]⟩]

theorem second3Check : checkPower .second 3 2 second3Den second3Factors = true := by
  decide +kernel

theorem second3Unit : zeroTest (.sub (.mul second3Den (Gap.polynomial [[0],[0,0,-186480,704124,-525472,-1238989,2444004,-931947,-1295382,1673754,-811964,184288,-15936],[0,0,0,-209790,648027,-286686,-1025166,1347007,-238174,-529254,383476,-97312,7872]]))
    (.mul (.c 48) (gate .second))) = true := by
  decide +kernel

theorem second3Power {h u : ℝ} (nz : (gate .second).read h u ≠ 0) :
    X (3 : Fin 8) ^ 2 ∈ stage .second h u 3 :=
  member _ _ _ _ (by decide) second3Check (denominator_ne _ _ _ nz (by decide) second3Unit)

end
end Ericksen.AppendixJ.Ends
