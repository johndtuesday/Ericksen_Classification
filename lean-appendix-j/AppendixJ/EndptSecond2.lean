import AppendixJ.EndptCover

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Radix
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000

/-! Coordinate 9 in the original numbering. -/
def second2Den : Form := Gap.polynomial [[0],[0,0,-192,384,-192],[0,0,0,-192,192]]

def second2Factors : List Factor :=
  [⟨0,0,Gap.polynomial [[288,-864,834,-202,-78,18,4],[0,288,-576,224,120,-48,-8],[0,0,0,0,-34,30,4]]⟩,
   ⟨3,0,Gap.polynomial [[72,-144,72],[0,144,-144],[0,0,72]]⟩,
   ⟨4,0,Gap.polynomial [[-720,2160,-2160,720],[0,-720,1440,-720]]⟩,
   ⟨7,0,Gap.polynomial [[-294,846,-774,186,36],[0,-624,1260,-648,12],[0,0,-330,378,-48]]⟩,
   ⟨12,0,Gap.polynomial [[108,-324,324,-108],[0,216,-438,228,-6],[0,0,108,-114,6]]⟩,
   ⟨14,0,Gap.polynomial [[0,6,-12,6],[0,0,6,-6]]⟩,
   ⟨16,0,Gap.polynomial [[-18,36,-18],[0,-18,18]]⟩,
   ⟨19,0,Gap.polynomial [[176,-528,528,-176],[0,176,-352,176]]⟩,
   ⟨25,0,Gap.polynomial [[60,-178,174,-54,-2],[0,122,-240,114,4],[0,0,62,-60,-2]]⟩,
   ⟨32,0,Gap.polynomial [[48,-48,9,-9],[0,0,0,9]]⟩,
   ⟨34,0,Gap.polynomial [[64,-128,64],[0,64,-64]]⟩,
   ⟨35,0,Gap.polynomial [[-18,54,-54,18],[0,-36,72,-36],[0,0,-18,18]]⟩]

theorem second2Check : checkPower .second 2 2 second2Den second2Factors = true := by
  decide +kernel

theorem second2Unit : zeroTest (.sub (.mul second2Den (Gap.polynomial [[0,186480,-890604,1229596,713517,-3682993,3375951,363435,-2969136,2485718,-996252,200224,-15936],[0,0,209790,-857817,934713,738480,-2372173,1585181,291080,-912730,480788,-105184,7872]]))
    (.mul (.c 192) (gate .second))) = true := by
  decide +kernel

theorem second2Power {h u : ℝ} (nz : (gate .second).read h u ≠ 0) :
    X (2 : Fin 8) ^ 2 ∈ stage .second h u 2 :=
  member _ _ _ _ (by decide) second2Check (denominator_ne _ _ _ nz (by decide) second2Unit)

end
end Ericksen.AppendixJ.Ends
