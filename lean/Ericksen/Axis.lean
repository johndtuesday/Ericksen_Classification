import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Ericksen

open Filter Topology

/-- At a simultaneous F3 axis, existence of a Cartesian linear derivative gives
this first-component ray identity after rotating the angular base to zero and
dividing out sqrt A. Equality on an open interval already forces |k| = 1. -/
theorem f3AxisFrequency (a b k : ℝ)
    (h : (fun t : ℝ => a * Real.cos t + b * Real.sin t) =ᶠ[𝓝 0]
      (fun t => Real.cos (k*t))) : k = 1 ∨ k = -1 := by
  have h₀ := h.eq_of_nhds
  simp at h₀
  have left (t : ℝ) : HasDerivAt (fun s => a * Real.cos s + b * Real.sin s)
      (a * -Real.sin t + b * Real.cos t) t :=
    ((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)
  have right (t : ℝ) : HasDerivAt (fun s : ℝ => Real.cos (k*s))
      (-Real.sin (k*t) * k) t := by
    simpa using (Real.hasDerivAt_cos (k*t)).comp t ((hasDerivAt_id t).const_mul k)
  have h' : (fun t : ℝ => a * -Real.sin t + b * Real.cos t) =ᶠ[𝓝 0]
      (fun t => -Real.sin (k*t) * k) := by
    filter_upwards [h.eventuallyEq_nhds] with t ht
    exact (left t).deriv.symm.trans (ht.deriv_eq.trans (right t).deriv)
  have l := (((Real.hasDerivAt_sin 0).neg.const_mul a).add
    ((Real.hasDerivAt_cos 0).const_mul b)).deriv
  have r := ((((Real.hasDerivAt_sin (k*0)).comp 0 ((hasDerivAt_id 0).const_mul k)).neg).mul_const k).deriv
  have eq := h'.deriv_eq
  simp only [id_eq, Function.comp_apply] at r
  rw [l, r] at eq
  simp at eq
  have hz : (k-1)*(k+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h1 | h1
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

end Ericksen
