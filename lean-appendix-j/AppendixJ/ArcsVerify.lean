import AppendixJ.ArcsApply

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem compare_test {z : Axial.Path} {x : Fin 17 → Coeffs} {y : Axial.Y}
    (h : Regular a) (hz : ∀ i, Represents a (freeVars y) (x i) (shift a z i))
    (h0 : z 0 = 0) (h1 : z 1 = 0) (h4 : z 4 = 0)
    (r : Axial.Source) (n : ℕ) (v : Axial.Terms)
    (ok : test x n (corrected r.index) r v = true) :
    r.scale.read a 0 * (aeval z (difference a r.index)).coeff n =
      Axial.read a (Axial.monomial y) v := by
  have startEq := Short.sound h hz (corrected r.index) n
  have endEq : Bag.Gives a (freeVars y) (target v) (-Axial.read a (Axial.monomial y) v) :=
    fun _ => target_read a y v
  have e := Bag.Gives.zero h ((startEq.scale ⟨r.scale,0⟩).add endEq) ok
  rw [at_cut a z h0 h1 h4]
  simpa only [Ratio.read,pow_zero,div_one,← sub_eq_add_neg,sub_eq_zero] using e

open Axial (PivotGraph Source pull extend)
def cubed (r : Source) := test onCurve 3 (corrected r.index) r r.cubic
def left (r : Source) := test alongX 4 (corrected r.index) r (edge true r.axesValues)
def right (r : Source) := test alongT 4 (corrected r.index) r (edge false r.axesValues)

theorem degree_three (b : Place s u a) (p : PivotChecks) (H : PivotGraph s u a)
    (r : Source) (z : noLinear r = true) (ok : cubed r = true) (y : Axial.Y) :
    Polar.sample 3 y (row H r) = Axial.read a (Axial.monomial y) r.cubic := by
  obtain ⟨c,d,e⟩ := curve_cuts a y
  rw [row,pull,Polar.sample_scale,Axial.coefficient H (by decide) (curve_works b p y)
    (order_two b r z)]
  exact compare_test b.toRegular (curve_ok a y) c d e r 3 _ ok

theorem degree_four (b : Place s u a) (p : PivotChecks) (H : PivotGraph s u a)
    (r : Source) (z : noLinear r = true) (ends : extreme r.axesValues = true)
    (okX : left r = true) (okT : right r = true) (x t : ℂ) (ht : x*t = 0) :
    Polar.sample 4 (collisionPlane a x t) (row H r) = Axial.read a (Axial.binary x t) r.axesValues := by
  have hz := order_two b r z
  obtain ⟨u,v⟩ := edge_values ends a x t
  rcases mul_eq_zero.mp ht with rfl | rfl
  · obtain ⟨c,d,e⟩ := t_cuts a t
    rw [row,pull,Polar.sample_scale,Axial.coefficient H (by decide) (t_works b p t) hz,← v]
    exact compare_test b.toRegular (t_ok a t) c d e r 4 _ okT
  · obtain ⟨c,d,e⟩ := x_cuts a x
    rw [row,pull,Polar.sample_scale,Axial.coefficient H (by decide) (x_works b p x) hz,← u]
    exact compare_test b.toRegular (x_ok a x) c d e r 4 _ okX


def Verified (r : Source) :=
  noLinear r = true ∧ onTwo r = true ∧ onThree r = true ∧
    cubed r = true ∧ left r = true ∧ right r = true

theorem resolved (b : Place s u a) (p : PivotChecks) (H : PivotGraph s u a)
    (i : Fin 21) (h : Verified (Axial.source i)) : Axial.Entry (extend H) i := by
  let r := Axial.source i
  obtain ⟨z,t,c,l,x,y⟩ := h
  obtain ⟨q,d⟩ := sampled b ready H r ⟨z,t,c⟩
  exact ⟨difference a r.index, order_two b r z, differs b r.index, q,
    fun _ => degree_three b p H r z l, d, fun _ => degree_four b p H r z (ends_only i) x y⟩

end
end Ericksen.AppendixJ.ArcJet
