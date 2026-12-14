import AppendixJ.EndptCover

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Radix
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000

/-! Coordinate 14 in the original numbering. -/
def second5Den : Form := Gap.polynomial [[0,-32,64,-32],[0,0,-32,32]]

def second5Factors : List Factor :=
  [⟨6,0,Gap.polynomial [[0,2,-3,1],[0,0,1,3]]⟩,
   ⟨15,0,Gap.polynomial [[2,-2],[0,2,2]]⟩,
   ⟨16,0,Gap.polynomial [[-2,2]]⟩,
   ⟨30,0,Gap.polynomial [[0,4,-8,4]]⟩]

theorem second5Check : checkPower .second 5 2 second5Den second5Factors = true := by
  decide +kernel

theorem second5Unit : zeroTest (.sub (.mul second5Den (Gap.polynomial [[0],[0,0,186480,-890604,1229596,713517,-3682993,3375951,363435,-2969136,2485718,-996252,200224,-15936],[0,0,0,209790,-857817,934713,738480,-2372173,1585181,291080,-912730,480788,-105184,7872]]))
    (.mul (.c 32) (gate .second))) = true := by
  decide +kernel

theorem second5Power {h u : ℝ} (nz : (gate .second).read h u ≠ 0) :
    X (5 : Fin 8) ^ 2 ∈ stage .second h u 5 :=
  member _ _ _ _ (by decide) second5Check (denominator_ne _ _ _ nz (by decide) second5Unit)

end
end Ericksen.AppendixJ.Ends
