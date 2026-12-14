import AppendixJ.FlashComplete

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

/-! Only the direct rows require cubic data away from the plane and
fourth-order data on the axes. The same pivot graph is used throughout. -/
open Axial
variable {s u : ℝ} {a : ℂ}
def Upper (H : PivotGraph s u a) (i : Fin 21) :=
  let r := source i
  let f := pull (extend H) r (difference a r.index)
  (∀ y, Polar.sample 3 y f = Axial.read a (Axial.monomial y) r.cubic) ∧
    (∀ x t, x*t = 0 →
      Polar.sample 4 (collisionPlane a x t) f = Axial.read a (binary x t) r.axesValues)

structure Remaining (H : PivotGraph s u a) : Prop where
  row3 : Upper H 0
  row156 : Upper H 13
  other : ∀ i, ¬ core i → Entry (extend H) i

theorem entry (b : Place s u a) (H : PivotGraph s u a) (i : Fin 21)
    (h : core i) (up : (source i).direct = true → Upper H i) :
    Entry (extend H) i := by
  obtain ⟨z,t,c⟩ := four b H i h
  exact ⟨difference a (source i).index,order_two b (source i) z,differs b (source i).index,t,fun e => (up e).1,c,fun e => (up e).2⟩

theorem compare (b : Place s u a) (H : PivotGraph s u a)
    (e : H.tangent = Pivot.tangent s u a) (r : Remaining H) : Comparison s u a := by
  refine ⟨extend H,e,?_⟩
  intro i
  by_cases h : core i
  · apply entry b H i h
    intro use
    rcases h with rfl | rfl | rfl | rfl
    · exact r.row3
    · change false = true at use
      contradiction
    · exact r.row156
    · change false = true at use
      contradiction
  · exact r.other i h

def Residual (s u : ℝ) (a : ℂ) :=
  ∃ H : PivotGraph s u a, H.tangent = Pivot.tangent s u a ∧ Remaining H

theorem binary_test (spec : Angle.Simple s u) (hu : 0 < u) (eq : s = u^2)
    (ua : (u:ℂ)*a^2 = -1) (r : Residual s u a) : Plus.BinaryTest s u a := by
  obtain ⟨H,e,h⟩ := r
  exact Axial.binary_test hu ua (compare (position spec hu eq ua) H e h)

theorem bound (spec : Angle.Simple s u) (hu : 0 < u) (eq : s = u^2)
    (ua : (u:ℂ)*a^2 = -1) (r : Residual s u a)
    {I : Ideal (Poly 17)} [I.IsPrime]
    (inc : finiteIdeal (ascending s u) ≤ I) (hit : cylinderPoint a ∈ zeroLocus I) :
    Algebra.trdeg ℂ (Poly 17 ⧸ I) ≤ 3 := by
  obtain ⟨c,loss⟩ := Plus.at_collision spec eq ua
  exact Plus.binary_bound c loss (binary_test spec hu eq ua r) inc hit

end
end Ericksen.AppendixJ.Collision

/- End of the comparison with the pivot graph. -/
