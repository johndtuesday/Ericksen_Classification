import Ericksen.CylinderVariationProfiles

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology

/-- First variation of the forward radial current with the common constant removed. -/
def forwardRadial (p : ℝ) (f η : Field) : Field :=
  fun r z => r^3*(dr η r z+2*p*f r z/r^2)

/-- First variation of the inverse radial current with its axial-independent scale removed. -/
def inverseRadial (p : ℝ) (f η : Field) : Field :=
  fun r z => r^3*(dr η r z-2*p*dr f r z/r)

/-- Axial inverse-metric phase variation after multiplication by d. -/
def inverseAxial (α d p : ℝ) (f g η : Field) : Field :=
  fun r z => dz η r z-p/r*(dz f r z+d/α*dr g r z)

/-- Ratio of the reciprocal metric entries at the unperturbed cylinder is retained
in the second divergence equation. Slopes are fixed in the variation. -/
structure FixedCurrents (b : Box) (α d p : ℝ) (f g η : Field) : Prop where
  forward : ∀ r ∈ b.R, ∀ z ∈ b.Z, dr (forwardRadial p f η) r z + r^3*dz (dz η) r z = 0
  inverse : ∀ r ∈ b.R, ∀ z ∈ b.Z,
    dr (inverseRadial p f η) r z / α + r^3/d*dz (inverseAxial α d p f g η) r z = 0

/-- Both weighted radial currents are independent of radius after trace separation. -/
theorem radial_currents (b : Box) (K p : ℝ) (f η : Field) (A B : ℝ → ℝ)
    (hf : Agrees b f (fun r z => A z/r))
    (he : Agrees b η (fun r z => K*A z/r^2+B z)) :
    Agrees b (forwardRadial p f η) (fun _ z => 2*(p-K)*A z) ∧
    Agrees b (inverseRadial p f η) (fun _ z => 2*(p-K)*A z) := by
  have data (r : ℝ) (hr : r∈b.R) (z : ℝ) (hz : z∈b.Z) :
      dr f r z = -A z/r^2 ∧ dr η r z = -2*(K*A z)/r^3 := by
    have nr := (b.positive r hr).ne'
    have rf := agrees_dr hf r hr z hz
    have re := agrees_dr he r hr z hz
    unfold dr at rf re
    rw [((hasDerivAt_const r (A z)).div (hasDerivAt_id' r) nr).deriv] at rf
    rw [((inverse_square_jet (K*A z) nr).add_const (B z)).deriv] at re
    exact ⟨by simpa using rf,re⟩
  constructor <;> intro r hr z hz
  · unfold forwardRadial
    rw [(data r hr z hz).2,hf r hr z hz]; field_simp [(b.positive r hr).ne']; ring
  · unfold inverseRadial
    rw [(data r hr z hz).1,(data r hr z hz).2]; field_simp [(b.positive r hr).ne']; ring

/-- Evaluate the two axial divergence readings from the separated profiles.
The radial derivative of the axial displacement contributes zero axial derivative. -/
theorem axial_currents (b : Box) (α d K p : ℝ) (f g η : Field) (A B G : ℝ → ℝ)
    (hf : Agrees b f (fun r z => A z/r)) (hg : Agrees b g (fun r _ => G r))
    (he : Agrees b η (fun r z => K*A z/r^2+B z))
    (dA : ∀ z ∈ b.Z, DifferentiableAt ℝ A z ∧ DifferentiableAt ℝ (deriv A) z)
    (dB : ∀ z ∈ b.Z, DifferentiableAt ℝ B z ∧ DifferentiableAt ℝ (deriv B) z) :
    Agrees b (dz (dz η)) (fun r z => K*deriv (deriv A) z/r^2+deriv (deriv B) z) ∧
    Agrees b (dz (inverseAxial α d p f g η))
      (fun r z => (K-p)*deriv (deriv A) z/r^2+deriv (deriv B) z) := by
  have pe : Agrees b (dz η) (fun r z => K*deriv A z/r^2+deriv B z) := by
    intro r hr z hz; rw [agrees_dz he r hr z hz]
    exact (((((dA z hz).1.hasDerivAt.const_mul K).div_const (r^2)).add (dB z hz).1.hasDerivAt)).deriv
  have pf : Agrees b (dz f) (fun r z => deriv A z/r) := by
    intro r hr z hz; rw [agrees_dz hf r hr z hz]
    exact ((dA z hz).1.hasDerivAt.div_const r).deriv
  have pi : Agrees b (inverseAxial α d p f g η) (fun r z =>
      (K-p)*deriv A z/r^2+deriv B z-p/r*(d/α*deriv G r)) := by
    intro r hr z hz
    unfold inverseAxial
    rw [pe r hr z hz,pf r hr z hz,agrees_dr hg r hr z hz]
    change _ - p/r*(deriv A z/r+d/α*deriv G r)=_
    dsimp only
    generalize d/α*deriv G r = q
    field_simp [(b.positive r hr).ne']; ring
  constructor <;> intro r hr z hz
  · rw [agrees_dz pe r hr z hz]
    exact (((((dA z hz).2.hasDerivAt.const_mul K).div_const (r^2)).add (dB z hz).2.hasDerivAt)).deriv
  · rw [agrees_dz pi r hr z hz]
    have jet := (((dA z hz).2.hasDerivAt.const_mul (K-p)).div_const (r^2)).add (dB z hz).2.hasDerivAt
    exact (jet.sub_const _).deriv

/-- The two fixed pressure slopes force both axial profiles to be affine on the
original height interval. A single positive radius suffices to eliminate the two curvatures. -/
theorem affine_axial_profiles (b : Box) {α d K p : ℝ} (nd : d≠0) (mix : p≠0)
    (f g η : Field) (A B G : ℝ → ℝ) (eqn : FixedCurrents b α d p f g η)
    (hf : Agrees b f (fun r z => A z/r)) (hg : Agrees b g (fun r _ => G r))
    (he : Agrees b η (fun r z => K*A z/r^2+B z))
    (dA : ∀ z ∈ b.Z, DifferentiableAt ℝ A z ∧ DifferentiableAt ℝ (deriv A) z)
    (dB : ∀ z ∈ b.Z, DifferentiableAt ℝ B z ∧ DifferentiableAt ℝ (deriv B) z) :
    ∃ a v c w : ℝ, ∀ z ∈ b.Z, A z=a+v*z ∧ B z=c+w*z := by
  obtain ⟨rf,ri⟩ := radial_currents b K p f η A B hf he
  obtain ⟨af,ai⟩ := axial_currents b α d K p f g η A B G hf hg he dA dB
  have nr := (b.positive b.r₀ b.radialMark).ne'
  have flat (z : ℝ) (hz : z∈b.Z) : deriv (deriv A) z=0 ∧ deriv (deriv B) z=0 := by
    have h₁ := eqn.forward b.r₀ b.radialMark z hz
    have h₂ := eqn.inverse b.r₀ b.radialMark z hz
    rw [agrees_dr rf _ b.radialMark _ hz,af _ b.radialMark _ hz] at h₁
    rw [agrees_dr ri _ b.radialMark _ hz,ai _ b.radialMark _ hz] at h₂
    simp only [dr,deriv_const,zero_div,zero_add] at h₁ h₂
    replace h₁ := (mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ nr)
    replace h₂ := (mul_eq_zero.mp h₂).resolve_left (div_ne_zero (pow_ne_zero _ nr) nd)
    field_simp [nr] at h₁ h₂
    have zero : p*deriv (deriv A) z=0 := by linear_combination h₁-h₂
    have za := (mul_eq_zero.mp zero).resolve_left mix
    rw [za] at h₁
    exact ⟨za,by simpa [nr] using h₁⟩
  refine ⟨A b.z₀-deriv A b.z₀*b.z₀,deriv A b.z₀,B b.z₀-deriv B b.z₀*b.z₀,deriv B b.z₀,fun z hz => ⟨?_,?_⟩⟩
  · exact affine_slice b.axialOpen b.axialConnected b.axialMark A (fun t ht => (dA t ht).1)
      (fun t ht => (flat t ht).1 ▸ (dA t ht).2.hasDerivAt) z hz
  · exact affine_slice b.axialOpen b.axialConnected b.axialMark B (fun t ht => (dB t ht).1)
      (fun t ht => (flat t ht).2 ▸ (dB t ht).2.hasDerivAt) z hz

end
end Ericksen.Plane.CylinderModes
