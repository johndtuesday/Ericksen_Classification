import AppendixJ.ArcsPaths
import AppendixJ.ArcsShort

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def Pass (w : Fin 17 → Coeffs) (i : Fin 7) (d : ℕ) : Prop :=
  through w i d = true ∨ (List.range d).all (check w (field i)) = true

def PivotChecks : Prop :=
  ∀ i : Fin 7, Pass onCurve i 3 ∧ Pass alongX i 4 ∧ Pass alongT i 4

theorem on_path (b : Place s u a) {z : Axial.Path} {w : Fin 17 → Coeffs}
    {v : Vars} {y : Axial.Y} {n : ℕ}
    (hz : ∀ i, Represents a v (w i) (shift a z i))
    (cuts : z 0 = 0 ∧ z 1 = 0 ∧ z 4 = 0)
    (zero : ∀ i, (z i).coeff 0 = 0)
    (free : ∀ i, z (collisionSlots.free i) = Polynomial.C (y i) * Polynomial.X)
    (p : ∀ i, Pass w i n) : Axial.Approx s u a n y z := by
  refine Axial.along cuts.1 cuts.2.1 cuts.2.2 zero free ?_
  intro i j hj
  rcases p i with u | u
  · exact field_zero b hz i j (List.all_eq_true.mp u j (List.mem_range.mpr hj))
  · rw [← field_eq b,Collision.shifted]
    exact Bag.Gives.zero b.toRegular (Short.sound b.toRegular hz _ _)
      (List.all_eq_true.mp u j (List.mem_range.mpr hj))

theorem curve_works (b : Place s u a) (p : PivotChecks) (y : Axial.Y) :
    Axial.Approx s u a 3 y (curvePath a y) :=
  on_path b (curve_ok a y) (curve_cuts a y) (centered _ _ _ _) (curve_free a y)
    (fun i => (p i).1)

theorem x_works (b : Place s u a) (p : PivotChecks) (x : ℂ) :
    Axial.Approx s u a 4 (collisionPlane a x 0) (xPath a x) :=
  on_path b (x_ok a x) (x_cuts a x) (by intro i; simp [xPath]) (x_free a x)
    (fun i => (p i).2.1)

theorem t_works (b : Place s u a) (p : PivotChecks) (t : ℂ) :
    Axial.Approx s u a 4 (collisionPlane a 0 t) (tPath a t) :=
  on_path b (t_ok a t) (t_cuts a t) (by intro i; simp [tPath]) (t_free b.toRegular t)
    (fun i => (p i).2.2)

end
end Ericksen.AppendixJ.ArcJet
