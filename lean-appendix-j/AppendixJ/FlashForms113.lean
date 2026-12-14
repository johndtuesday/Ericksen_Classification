import AppendixJ.FlashProbe113
import AppendixJ.FlashTest113_0
import AppendixJ.FlashRestricted

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

open Axial (Y source113 PivotGraph pull extend)
variable {s u : ℝ} {a : ℂ}

abbrev expected113 (a : ℂ) (y : Y) := Axial.read a (Axial.monomial y) Axial.source113.quadratic
theorem decompose113 (a : ℂ) (y : Y) :
    expected113 a y = expected113 a (block0 y + block1 y) + expected113 a (block0 y + block2 y) +
      expected113 a (block1 y + block2 y) - expected113 a (block0 y) - expected113 a (block1 y) -
      expected113 a (block2 y) := by
  norm_num [expected113,Axial.source113,Axial.read,Axial.monomial,Minus.Sparse.mon,Fin.ofNat',
    block0,block1,block2]
  ring!


theorem face113_01 (a : ℂ) (y : Y) :
    Axial.read a (Axial.monomial y) terms113_01 = expected113 a (block0 y + block1 y) := by
  norm_num [expected113,terms113_01,Axial.source113,Axial.read,Axial.monomial,Minus.Sparse.mon,
    Fin.ofNat',block0,block1]
  rfl

theorem face113_02 (a : ℂ) (y : Y) :
    Axial.read a (Axial.monomial y) terms113_02 = expected113 a (block0 y + block2 y) := by
  norm_num [expected113,terms113_02,Axial.source113,Axial.read,Axial.monomial,Minus.Sparse.mon,
    Fin.ofNat',block0,block2]
  rfl

theorem face113_12 (a : ℂ) (y : Y) :
    Axial.read a (Axial.monomial y) terms113_12 = expected113 a (block1 y + block2 y) := by
  norm_num [expected113,terms113_12,Axial.source113,Axial.read,Axial.monomial,Minus.Sparse.mon,
    Fin.ofNat',block1,block2]
  rfl

def form113 (H : PivotGraph s u a) :=
  pull (extend H) source113 (difference a source113.index)

theorem sliced113 (b : Place s u a) (H : PivotGraph s u a)
    (e : tree113 = equation 113) (y z : Axial.Y)
    (x : Fin 17 → Coeffs) (v : Axial.Terms)
    (hz : ∀ i, Represents a (freeVars y) (x i) (shift a (line a z) i))
    (hv : Axial.read a (Axial.monomial y) v = expected113 a z) (ok : probe113 x v = true) :
    Polar.sample 2 z (form113 H) = expected113 a z := by
  obtain ⟨c,d,f⟩ := line_cuts a z
  have hi := order_two b source113 noLinear113
  rw [form113,pull,Polar.sample_scale,Axial.coefficient H (by decide) (line_works b ready z) hi,
    ← hv]
  apply comparison b.toRegular hz c d f
  unfold probe113 at ok
  rw [e] at ok
  exact ok

end
end Ericksen.AppendixJ.Collision
