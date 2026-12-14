import AppendixJ.ArcsTargets
import AppendixJ.ArcsApprox

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

open Axial (PivotGraph Source pull extend)
def High (r : Axial.Source) := cube r = true ∧ xTest r = true ∧ tTest r = true

def row (H : PivotGraph s u a) (r : Source) :=
  pull (extend H) r (difference a r.index)

theorem cubic (b : Place s u a) (p : PivotChecks) (H : PivotGraph s u a)
    (r : Source) (z : noLinear r = true) (ok : cube r = true) (y : Axial.Y) :
    Polar.sample 3 y (row H r) = Axial.read a (Axial.monomial y) r.cubic := by
  obtain ⟨c,d,e⟩ := curve_cuts a y
  rw [row,pull,Polar.sample_scale,Axial.coefficient H (by decide) (curve_works b p y)
    (order_two b r z)]
  exact comparison b.toRegular (curve_ok a y) c d e r 3 _ ok

theorem fourth (b : Place s u a) (p : PivotChecks) (H : PivotGraph s u a)
    (r : Source) (z : noLinear r = true) (ends : extreme r.axesValues = true)
    (okX : xTest r = true) (okT : tTest r = true) (x t : ℂ) (ht : x*t = 0) :
    Polar.sample 4 (collisionPlane a x t) (row H r) = Axial.read a (Axial.binary x t) r.axesValues := by
  have hz := order_two b r z
  obtain ⟨u,v⟩ := edge_values ends a x t
  rcases mul_eq_zero.mp ht with rfl | rfl
  · obtain ⟨c,d,e⟩ := t_cuts a t
    rw [row,pull,Polar.sample_scale,Axial.coefficient H (by decide) (t_works b p t) hz,← v]
    exact comparison b.toRegular (t_ok a t) c d e r 4 _ okT
  · obtain ⟨c,d,e⟩ := x_cuts a x
    rw [row,pull,Polar.sample_scale,Axial.coefficient H (by decide) (x_works b p x) hz,← u]
    exact comparison b.toRegular (x_ok a x) c d e r 4 _ okX

theorem upper (b : Place s u a) (p : PivotChecks) (H : PivotGraph s u a)
    (i : Fin 21) (z : noLinear (Axial.source i) = true)
    (data : High (Axial.source i)) : Upper H i :=
  ⟨cubic b p H _ z data.1, fourth b p H _ z (ends_only i) data.2.1 data.2.2⟩

theorem direct (b : Place s u a) (p : PivotChecks) (H : PivotGraph s u a)
    (i : Fin 21) (low : Sound (Axial.source i)) (data : High (Axial.source i)) :
    Axial.Entry (extend H) i := by
  let r := Axial.source i
  obtain ⟨q,c⟩ := sampled b ready H r low
  obtain ⟨full,axes⟩ := upper b p H i low.1 data
  exact ⟨difference a r.index, order_two b r low.1, differs b r.index,
    q, fun _ => full, c, fun _ => axes⟩

end
end Ericksen.AppendixJ.ArcJet
