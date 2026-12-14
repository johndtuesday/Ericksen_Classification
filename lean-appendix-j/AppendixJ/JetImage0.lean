import AppendixJ.JetResidual

namespace Ericksen.AppendixJ.Jet
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

theorem residual_image_0 {r : ℂ} (nr : r ≠ 0) (ng : r+1 ≠ 0)
    (W : Fin 3 → Fin 3 → Fin 6 → M) (j : Fin 15) :
    residual r (fun i => curlRows r (W i)) (skew W) (finProdFinEquiv ((0 : Fin 3),j)) = 0 := by
  have nd : -r-1 ≠ 0 := by rw [show -r-1 = -(r+1) by ring]; exact neg_ne_zero.mpr ng
  fin_cases j <;>
    dsimp [residual,curlRows,pairAt,left,right,skew,symbolCurl,labelIndex,labelSymbol,finProdFinEquiv]
  all_goals match_scalars <;> field_simp [nr,ng,nd] <;> ring

end
end Ericksen.AppendixJ.Jet
