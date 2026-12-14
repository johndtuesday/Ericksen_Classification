import AppendixJ.EndptCover

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Radix
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000

/-! Coordinate 6 in the original numbering. -/
def gap1Den : Form := Gap.polynomial [[76808192],[-439468032],[571703296]]

def gap1Factors : List Factor :=
  [⟨0,0,Gap.polynomial [[252112896],[-1145249792],[1282048000]]⟩,
   ⟨1,0,Gap.polynomial [[70818816],[-253107200],[222939136]]⟩,
   ⟨4,0,Gap.polynomial [[-163745792],[735412224],[-815841280]]⟩,
   ⟨5,0,Gap.polynomial [[2874368],[-53959680],[96421888]]⟩,
   ⟨8,0,Gap.polynomial [[-124078080],[620597248],[-744882176]]⟩,
   ⟨12,0,Gap.polynomial [[-4832256],[13471744],[-7614464]]⟩,
   ⟨16,0,Gap.polynomial [[-732160],[1464320]]⟩,
   ⟨18,0,Gap.polynomial [[-1610752],[3221504]]⟩,
   ⟨19,0,Gap.polynomial [[17362944],[-76546048],[83640320]]⟩,
   ⟨25,0,Gap.polynomial [[2673152],[-19211264],[27729920]]⟩,
   ⟨27,0,Gap.polynomial [[9865728],[-66762752],[107677696]]⟩,
   ⟨29,0,Gap.polynomial [[14746624],[-64874496],[70762496]]⟩,
   ⟨30,0,Gap.polynomial [[-7913472],[37423104],[-43192320]]⟩,
   ⟨31,0,Gap.polynomial [[12639232],[-32086016]]⟩,
   ⟨33,0,Gap.polynomial [[292864],[-585728]]⟩,
   ⟨34,0,Gap.polynomial [[-26595328],[120206336],[-134031360]]⟩,
   ⟨35,0,Gap.polynomial [[1610752],[-5857280],[5271552]]⟩,
   ⟨39,0,Gap.polynomial [[-31870976],[145155072],[-162826240]]⟩]

theorem gap1Check : checkPower .gap 1 2 gap1Den gap1Factors = true := by
  decide +kernel

theorem gap1Unit : zeroTest (.sub (.mul gap1Den (Gap.polynomial [[0],[1]]))
    (.mul (.c 16384) (gate .gap))) = true := by
  decide +kernel

theorem gap1Power {h u : ℝ} (nz : (gate .gap).read h u ≠ 0) :
    X (1 : Fin 8) ^ 2 ∈ stage .gap h u 1 :=
  member _ _ _ _ (by decide) gap1Check (denominator_ne _ _ _ nz (by decide) gap1Unit)

end
end Ericksen.AppendixJ.Ends
