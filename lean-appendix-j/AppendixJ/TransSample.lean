import AppendixJ.QuadMatch
import AppendixJ.PolarReadings

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

/-- The degree-two reading of the translated polynomial agrees with its
second variation on every tangent vector of the seven-dimensional cut. -/
theorem translation (s u a : ℂ) (y : F) (p : P) :
    Polar.sample 2 (direction s u a y) (translated a p) =
      quad a (direction s u a y) p := by
  obtain ⟨l,q,h⟩ := Quadratic.expand a (centered s u a) (tangent_hom s u a) p
  have zero := Polar.invisible (d:=2) h.error y
  rw [Polar.sample_sub,Polar.sample_sub,Polar.sample_sub,Polar.first_only h.first,
    Polar.read_homogeneous h.second,h.square,pull,Polar.tangent_sample (tangent_hom s u a),
    eval_tangent] at zero
  have eq : Polar.sample 2 y (C (atC a p)) = 0 := by simp [Polar.sample,Polar.ray]
  rw [eq,sub_zero,sub_zero,sub_eq_zero] at zero
  exact zero

theorem corrected_value {s u : ℝ} (c : Chart s u a) (y : F) (j : Fin 6) :
    (Polar.readings c).square y j =
    let Q := fun i => quad a (direction s u a y) (firstList (metric s u) i)
    Q (cubicIndices j) -
      ∑ k, Polar.w s u a (cubicIndices j) k * Q (selected k) := by
  change Polar.sample 2 (direction s u a y)
    (corrected s u a (Polar.w s u a) (cubicIndices j)) = _
  unfold corrected
  rw [← eval_tangent,← Polar.tangent_sample (tangent_hom s u a),cut_pull,
    Polar.tangent_sample (tangent_hom s u a),eval_tangent,Polar.sample_sub,Polar.sample_sum]
  simp only [Polar.sample_scale,raw,show ascending s u = metric s u from rfl,translation]

end
end Ericksen.AppendixJ.Transverse
