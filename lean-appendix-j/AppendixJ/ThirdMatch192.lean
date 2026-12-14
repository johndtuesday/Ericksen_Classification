import AppendixJ.ThirdScalar1920
import AppendixJ.ThirdScalar1921
import AppendixJ.ThirdScalar1922
import AppendixJ.ThirdScalar1923

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {m p a : ℂ}

theorem match192 (d : Factors m p a) (x t : ℂ) :
    residual192 m p a x t (fifth m p a x t) (eighth m p a x t) =
      (Balance.binary m p a 5).value x (2*a*t) := by
  rw [collect192]
  exact substitute d _ _ _ _ _ _ _ _ _ (value192_0 d) (value192_1 d)
    (value192_2 d) (value192_3 d) x t

end
end Ericksen.AppendixJ.Third
