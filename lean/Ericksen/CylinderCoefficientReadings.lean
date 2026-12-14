import Ericksen.CylinderIdealTangent

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Matrix

/-- Decode the five coefficients from the radius value, axial radius and phase
derivatives, and first two radial height derivatives at a single mark. -/
def readModes (K r z f fz ez gr grr : ℝ) : Modes :=
  let v := r*fz
  let E := (grr+gr/r)/2
  ![r*f-v*z,v,ez-K*v/r^2,r*(gr-E*r),E]

/-- First and second radial derivatives remove the axial origin. -/
theorem height_derivatives (b : Box) {g : Field} {m : Modes} {h : ℝ}
    (eq : Agrees b g (fun r _ => h+heightMode m r)) :
    Agrees b (dr g) (fun r _ => m 3/r+m 4*r) ∧
    Agrees b (dr (dr g)) (fun r _ => -(m 3)/r^2+m 4) := by
  have first : Agrees b (dr g) (fun r _ => m 3/r+m 4*r) := by
    intro r hr z hz; rw [agrees_dr eq r hr z hz]
    exact (height_mode_jet m h (b.positive r hr).ne').deriv
  refine ⟨first,?_⟩
  intro r hr z hz
  rw [agrees_dr first r hr z hz]
  have nr := (b.positive r hr).ne'
  have jet := ((hasDerivAt_const r (m 3)).div (hasDerivAt_id' r) nr).add ((hasDerivAt_id' r).const_mul (m 4))
  simpa [dr] using jet.deriv

/-- Two-jets of the three quotient perturbations recover the entire physical
mode at every point of the rectangle, independent of angular and axial origins. -/
theorem recover_modes {b : Box} {K : ℝ} {f g η : Field} {m : Modes}
    (rep : Represents b K f g η m) (r : ℝ) (hr : r∈b.R) (z : ℝ) (hz : z∈b.Z) :
    readModes K r z (f r z) (dz f r z) (dz η r z) (dr g r z) (dr (dr g) r z)=m := by
  obtain ⟨c,h,hf,hg,he⟩ := rep
  obtain ⟨gr,grr⟩ := height_derivatives b hg
  have jf := ((hasDerivAt_id' z).const_mul (m 1)).const_add (m 0)
  have je := ((((jf.const_mul K).div_const (r^2)).add ((hasDerivAt_id' z).const_mul (m 2))).add_const c)
  rw [hf r hr z hz,agrees_dz hf r hr z hz,agrees_dz he r hr z hz,gr r hr z hz,grr r hr z hz]
  unfold radiusMode angleMode dz
  rw [(jf.div_const r).deriv,je.deriv]
  funext i
  fin_cases i <;> simp [readModes] <;> field_simp [(b.positive r hr).ne'] <;> ring
  field_simp [(b.positive r hr).ne']

/-- The recovered coefficients transform under radial dilation exactly as the
physical perturbation fields do on every smaller admissible rectangle. -/
theorem rescaled_representation {b : Box} {K : ℝ} {f g η : Field} {m : Modes}
    (rep : Represents b K f g η m) (small : Box) {ρ : ℝ} (pos : 0<ρ)
    (rad : ∀ r∈small.R, ρ*r∈b.R) (ax : ∀ z∈small.Z, ρ*z∈b.Z) :
    Represents small K (fun r z => f (ρ*r) (ρ*z)/ρ) (fun r z => g (ρ*r) (ρ*z)/ρ)
      (fun r z => η (ρ*r) (ρ*z)) (scaleModes ρ m) := by
  obtain ⟨c,h,hf,hg,he⟩ := rep
  refine ⟨c,h/ρ+m 3*Real.log ρ/ρ,?_,?_,?_⟩ <;> intro r hr z hz
  · change f (ρ*r) (ρ*z)/ρ=_
    rw [hf _ (rad r hr) _ (ax z hz)]; exact (fields_under_dilation K m pos (small.positive r hr) z).1
  · change g (ρ*r) (ρ*z)/ρ=_
    rw [hg _ (rad r hr) _ (ax z hz)]
    dsimp only
    rw [add_div,(fields_under_dilation K m pos (small.positive r hr) z).2.2]; ring
  · change η (ρ*r) (ρ*z)=_
    rw [he _ (rad r hr) _ (ax z hz)]
    dsimp only; rw [(fields_under_dilation K m pos (small.positive r hr) z).2.1]

end
end Ericksen.Plane.CylinderModes
