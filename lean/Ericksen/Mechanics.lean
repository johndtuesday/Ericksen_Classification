import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace Ericksen

noncomputable def f3Matrix (R r A k δ a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![A * R / r, 0, 0; 0, r * k / R, r * δ; 0, a / R, b]

theorem f3Radial (A C R : ℝ) (h : 0 < A * R ^ 2 + C) :
    HasDerivAt (fun t : ℝ => Real.sqrt (A * t ^ 2 + C))
      (A * R / Real.sqrt (A * R ^ 2 + C)) R := by
  convert ((((hasDerivAt_pow 2 R).const_mul A).add_const C).sqrt h.ne') using 1
  ring

theorem f3Volume (R r A k δ a b : ℝ) (hR : 0 < R) (hr : 0 < r) :
    (f3Matrix R r A k δ a b).det = A * (k * b - δ * a) := by
  simp [f3Matrix, Matrix.det_fin_three]
  field_simp [hR.ne', hr.ne']
  ring

theorem f3Isochoric (R r A k δ a b : ℝ) (hR : 0 < R) (hr : 0 < r)
    (h : A * (k * b - δ * a) = 1) : (f3Matrix R r A k δ a b).det = 1 :=
  (f3Volume R r A k δ a b hR hr).trans h

theorem f3ZeroK (R : ℝ) (hR : 0 < R) : (f3Matrix R R 1 0 1 (-1) 0).det = 1 := by
  apply f3Isochoric <;> first | assumption | norm_num

def f5Matrix (A M K E : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![A, 0, 0; A * K, A * M, 0; 0, 0, E]

theorem f5Volume (A M K E : ℝ) : (f5Matrix A M K E).det = A^2 * M * E := by
  rw [Matrix.det_fin_three]
  change A * (A*M) * E - A*0*0 - 0*(A*K)*E + 0*0*0 + 0*(A*K)*0 - 0*(A*M)*0 = _
  ring

noncomputable def f5Pressure (rr tt rt r₀ r θ : ℝ) :=
  (rr - tt) * Real.log (r / r₀) + 2 * rt * θ

theorem f5RadialPressure (rr tt rt r₀ r θ : ℝ) (hr : 0 < r) (h₀ : 0 < r₀) :
    HasDerivAt (fun x => f5Pressure rr tt rt r₀ x θ) ((rr - tt) / r) r := by
  have h := (((hasDerivAt_id r).div_const r₀).log (div_ne_zero hr.ne' h₀.ne'))
  convert ((h.const_mul (rr - tt)).add_const (2 * rt * θ)) using 1
  simp [f5Pressure, id]
  field_simp

theorem f5AngularPressure (rr tt rt r₀ r θ : ℝ) :
    HasDerivAt (f5Pressure rr tt rt r₀ r) (2 * rt) θ := by
  unfold f5Pressure
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id θ).const_mul (2 * rt)).const_add ((rr-tt) * Real.log (r/r₀)))

theorem f5Period (rr tt rt r₀ r θ : ℝ) :
    f5Pressure rr tt rt r₀ r (θ + 2 * Real.pi) - f5Pressure rr tt rt r₀ r θ =
      4 * Real.pi * rt := by
  unfold f5Pressure
  ring

/-- The angular Cartesian column of R(t) Σ R(t)ᵀ in the frame fixed at t = 0.
The evaluation point can be any azimuth by rigidly rotating the fixed frame. -/
theorem f5TurningColumn (rr tt rt : ℝ) :
    HasDerivAt (fun t : ℝ => (rr-tt)*Real.sin t*Real.cos t +
      rt*(Real.cos t^2-Real.sin t^2)) (rr-tt) 0 ∧
    HasDerivAt (fun t : ℝ => rr*Real.sin t^2 + 2*rt*Real.sin t*Real.cos t +
      tt*Real.cos t^2) (2*rt) 0 := by
  have s := Real.hasDerivAt_sin 0
  have c := Real.hasDerivAt_cos 0
  constructor
  · convert (((s.const_mul (rr-tt)).mul c).add (((c.pow 2).sub (s.pow 2)).const_mul rt)) using 1
    simp
  · convert ((((s.pow 2).const_mul rr).add ((s.const_mul (2*rt)).mul c)).add
      ((c.pow 2).const_mul tt)) using 1
    simp

end Ericksen
