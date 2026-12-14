import Ericksen.PitchedControlEquilibrium

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix

/-- A differentiable eigenvalue branch of the actual strain pencil has zero
velocity at a simple unperturbed root. Simplicity is the nonzero derivative
of the unperturbed characteristic polynomial at that root. -/
theorem pitch_simple_eigenvalue_stationary (X Y Z b m r : ℝ) (e : ℝ → ℝ)
    (de : DifferentiableAt ℝ e 0) {slope : ℝ} (simple : slope≠0)
    (poly : HasDerivAt (fun μ : ℝ=>(pitchGram X Y Z b 0-μ • (1:Mat)).det) slope (e 0))
    (root : ∀ᶠ ε in 𝓝 (0:ℝ),(pitchGram X Y Z b (ε*(m/r))-e ε • (1:Mat)).det=0) :
    deriv e 0=0 := by
  have P := poly.comp 0 de.hasDerivAt
  have v := ((hasDerivAt_id' (0:ℝ)).mul_const (m/r)).pow 2
  have U := (de.hasDerivAt.mul (de.hasDerivAt.const_sub X)).mul v
  have eq : (fun t : ℝ => (pitchGram X Y Z b 0-e t • (1:Mat)).det-
      e t*(X-e t)*(t*(m/r))^2) =ᶠ[𝓝 0] fun _=>0 := root.mono fun t h => by
    change (pitchGram X Y Z b 0-e t • (1:Mat)).det-e t*(X-e t)*(t*(m/r))^2=0
    rw [←pitch_characteristic_correction]; exact h
  have d := (P.sub U).unique ((hasDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq eq)
  simp only [zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    mul_one,add_zero,zero_add,sub_zero] at d
  exact (mul_eq_zero.mp (by simpa using d : slope*deriv e 0=0)).resolve_left simple

/-- A normalized physical pitch has radial weight minus one at every
positive radius and zero axial derivative at every height. -/
theorem normalized_pitch_transport (p y : ℝ) {r : ℝ} (pos : 0<r) :
    HasDerivAt (fun s : ℝ=>p/s) (r⁻¹*(-(p/r))) r ∧
    HasDerivAt (fun _ : ℝ=>p/r) 0 y := by
  refine ⟨?_,hasDerivAt_const _ _⟩
  convert (hasDerivAt_const r p).div (hasDerivAt_id' r) pos.ne' using 1
  field_simp [pos.ne'] <;> ring <;> simp

/-- The exact Cartesian force correction does zero work along every centered
screw with arbitrary signed angular rate and axial drift. -/
theorem pitch_stress_work_rate (R T H Z w p : ℝ) {x : V} (hr : radiusSq x≠0) :
    dot (divergence (pitchStressCorrection R T H Z) x) ![-w*x 1,w*x 0,p]=0 := by
  rw [pitch_stress_correction_divergence _ _ _ _ hr]
  simp [dot,dotProduct,Fin.sum_univ_three,smul_eq_mul]
  ring

end
end Ericksen.Plane.CylinderModes
