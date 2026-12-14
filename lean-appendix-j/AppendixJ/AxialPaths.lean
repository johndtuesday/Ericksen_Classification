import AppendixJ.AxialCorrection
import AppendixJ.AxialApproximation
import AppendixJ.AxialBound

/-! A route to the comparison using only scalar readings. The order
needed for the seven pivots is one less than for the corrected row. -/
namespace Ericksen.AppendixJ.Axial
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 240000

variable {s u : ℝ} {a : ℂ}

def reading (s u : ℝ) (a : ℂ) (r : Source) (d : ℕ) (z : Path) :=
  r.scale.read a 0 * (aeval z (residual s u a r.index)).coeff d

/-- The path can depend on the row, direction and order. Its free
coordinates and residual in the seven pivot equations are prescribed. -/
def At (s u : ℝ) (a : ℂ) (r : Source) (d : ℕ) (y : Y) (v : ℂ) :=
  ∃ z : Path, Approx s u a d y z ∧ reading s u a r d z = v

structure Readings (s u : ℝ) (a : ℂ) (r : Source) : Prop where
  constant : eval 0 (residual s u a r.index) = 0
  linear : ∀ y, Polar.sample 1 y (residual s u a r.index) = 0
  two : ∀ y, At s u a r 2 y (read a (monomial y) r.quadratic)
  three : r.direct = true → ∀ y, At s u a r 3 y (read a (monomial y) r.cubic)
  plane : ∀ x t, At s u a r 3 (collisionPlane a x t) (2*a*r.planeCoeff.read a 0*(x^2*t))
  four : r.direct = true → ∀ x t, x*t = 0 →
    At s u a r 4 (collisionPlane a x t) (read a (binary x t) r.axesValues)

theorem high {r : Source} (d : Readings s u a r) : residual s u a r.index ∈ vars 17^2 := by
  have z := Polar.at_origin (residual s u a r.index)
  rw [d.constant,map_zero,sub_zero] at z
  have l : residual s u a r.index ∈ vars 17^1 := by simpa using z
  exact (Polar.advance l).mpr d.linear

theorem from_path (H : PivotGraph s u a) {r : Source} (d : Readings s u a r)
    {k : ℕ} (hk : k ≤ 4) {y : Y} {v : ℂ} (p : At s u a r k y v) :
    Polar.sample k y (pull (extend H) r (residual s u a r.index)) = v := by
  obtain ⟨z,hz,e⟩ := p
  rw [pull,Polar.sample_scale,coefficient H hk hz (high d)]
  exact e

theorem entry (H : PivotGraph s u a) {i : Fin 21} (d : Readings s u a (source i)) :
    Entry (extend H) i := by
  refine ⟨_,high d,residual_diff _,?_,?_,?_,?_⟩
  · exact fun y => from_path H d (by decide) (d.two y)
  · exact fun b y => from_path H d (by decide) (d.three b y)
  · exact fun x t => from_path H d (by decide) (d.plane x t)
  · exact fun b x t h => from_path H d (by decide) (d.four b x t h)

theorem compare (spec : Angle.Simple s u) (eq : s = u^2) (ua : (u:ℂ)*a^2 = -1)
    (data : ∀ i, Readings s u a (source i)) : Comparison s u a := by
  obtain ⟨c,h⟩ := Plus.at_collision spec eq ua
  obtain ⟨H,e⟩ := pivot_graph c h
  exact ⟨extend H,e,fun i => entry H (data i)⟩

theorem from_readings (spec : Angle.Simple s u) (hu : 0 < u) (eq : s = u^2)
    (ua : (u:ℂ)*a^2 = -1) (data : ∀ i, Readings s u a (source i)) :
    Plus.BinaryTest s u a := binary_test hu ua (compare spec eq ua data)

theorem four_readings (spec : Angle.Simple s u) (eq : s = u^2)
    (ua : (u:ℂ)*a^2 = -1) (data : ∀ i, core i → Readings s u a (source i)) :
    ∃ G : Graph s u a, G.tangent = Pivot.tangent s u a ∧
      ∃ f ∈ Plus.quartics G, ∀ x t : ℂ,
        eval (collisionPlane a x t) f = mixedFactor.read a 0 * (x^2*t^2) := by
  obtain ⟨c,h⟩ := Plus.at_collision spec eq ua
  obtain ⟨H,e⟩ := pivot_graph c h
  exact ⟨extend H,e,mixed_of_four _ (parameter ua) (fun i hi => entry H (data i hi))⟩

end
end Ericksen.AppendixJ.Axial
