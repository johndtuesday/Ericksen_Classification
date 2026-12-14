import Ericksen.CylinderLongitudinalModes

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology

/-- First-order physical rr, θθ, zz and rz strain readings in the cylindrical frame. -/
structure StressJet where
  rr : Field
  tt : Field
  zz : Field
  rz : Field

/-- Entries of the differentiated Gram tensor that contribute to transverse closedness. -/
def transverse (α β d p : ℝ) (f g η : Field) : StressJet where
  rr := fun r z => 2*(α*dr f r z + β*(p^2*f r z/r+p*r*dr η r z))
  tt := fun r z => 2*β*f r z/r
  zz := fun r z => 2*d*dz g r z
  rz := fun r z => α*dz f r z + d*dr g r z + β*p*r*dz η r z

/-- Radial component of cylindrical divergence in the physical orthonormal frame. -/
def radialForce (S : StressJet) : Field :=
  fun r z => dr S.rr r z+(S.rr r z-S.tt r z)/r+dz S.rz r z

/-- Axial component of cylindrical divergence in the physical orthonormal frame. -/
def axialForce (S : StressJet) : Field :=
  fun r z => dr S.rz r z+S.rz r z/r+dz S.zz r z

/-- The remaining radial operator on the axial displacement. -/
def radialLap (G : ℝ → ℝ) (r : ℝ) := deriv (deriv G) r+deriv G r/r

/-- Stress readings after the two fixed longitudinal laws have made A and B affine. -/
theorem stress_profiles (b : Box) {α β d p a v c w : ℝ} (angular : β≠0) (mix : p≠0)
    (f g η : Field) (G : ℝ → ℝ)
    (hf : Agrees b f (fun r z => (a+v*z)/r)) (hg : Agrees b g (fun r _ => G r))
    (he : Agrees b η (fun r z => phaseFactor α β p*(a+v*z)/r^2+(c+w*z))) :
    let K := phaseFactor α β p
    let S := transverse α β d p f g η
    Agrees b S.rr (fun r z => -2*β*(a+v*z)/r^2) ∧
    Agrees b S.tt (fun r z => 2*β*(a+v*z)/r^2) ∧
    Agrees b S.zz (fun _ _ => 0) ∧
    Agrees b S.rz (fun r _ => (α+β*p*K)*v/r+d*deriv G r+β*p*w*r) := by
  intro K S
  refine ⟨?_,?_,?_,?_⟩ <;> intro r hr z hz
  · have nr := (b.positive r hr).ne'
    change 2*(_ + _)=_
    rw [agrees_dr hf r hr z hz,agrees_dr he r hr z hz,hf r hr z hz]
    unfold dr
    rw [((hasDerivAt_const r (a+v*z)).div (hasDerivAt_id' r) nr).deriv,
      ((inverse_square_jet (phaseFactor α β p*(a+v*z)) nr).add_const _).deriv]
    unfold phaseFactor; field_simp [nr,angular,mix]; ring
  · change 2*β*f r z/r=_
    rw [hf r hr z hz]; ring
  · change 2*d*dz g r z=_
    rw [agrees_dz hg r hr z hz]; simp [dz]
  · have dp := ((hasDerivAt_id' z).const_mul v).const_add a
    have ep := (((dp.const_mul K).div_const (r^2)).add (((hasDerivAt_id' z).const_mul w).const_add c))
    change α*dz f r z+d*dr g r z+β*p*r*dz η r z=_
    rw [agrees_dz hf r hr z hz,agrees_dr hg r hr z hz,agrees_dz he r hr z hz]
    change α*deriv (fun t => (a+v*t)/r) z + d*deriv G r +
      β*p*r*deriv (fun t => K*(a+v*t)/r^2+(c+w*t)) z=_
    rw [(dp.div_const r).deriv,ep.deriv]
    field_simp [(b.positive r hr).ne']; ring

/-- Cylindrical divergence cancels in the radial component. Only the radial
Laplacian of G and the constant axial phase term survive in the axial force. -/
theorem force_profiles (b : Box) (β d p K α a v w : ℝ) (G : ℝ → ℝ) (S : StressJet)
    (rr : Agrees b S.rr (fun r z => -2*β*(a+v*z)/r^2))
    (tt : Agrees b S.tt (fun r z => 2*β*(a+v*z)/r^2))
    (zz : Agrees b S.zz (fun _ _ => 0))
    (rz : Agrees b S.rz (fun r _ => (α+β*p*K)*v/r+d*deriv G r+β*p*w*r))
    (smooth : ∀ r∈b.R, DifferentiableAt ℝ (deriv G) r) :
    Agrees b (radialForce S) (fun _ _ => 0) ∧
    Agrees b (axialForce S) (fun r _ => d*radialLap G r+2*β*p*w) := by
  constructor <;> intro r hr z hz <;> have nr := (b.positive r hr).ne'
  · unfold radialForce
    rw [agrees_dr rr r hr z hz,rr r hr z hz,tt r hr z hz,agrees_dz rz r hr z hz]
    simp only [dr,dz,deriv_const,add_zero,(inverse_square_jet (-2*β*(a+v*z)) nr).deriv]
    field_simp [nr]; ring
  · have dp := (((hasDerivAt_const r ((α+β*p*K)*v)).div (hasDerivAt_id' r) nr).add
      ((smooth r hr).hasDerivAt.const_mul d)).add ((hasDerivAt_id' r).const_mul (β*p*w))
    unfold axialForce
    rw [agrees_dr rz r hr z hz,rz r hr z hz,agrees_dz zz r hr z hz]
    simp only [dr,dz,deriv_const,add_zero,dp.deriv,radialLap]
    field_simp [nr]; ring

/-- Integrate the radial Laplacian on a connected positive interval, including
the additive axial origin. Neither endpoint nor the physical axis is used. -/
theorem integrate_radial_lap (b : Box) (G : ℝ → ℝ) (q : ℝ)
    (smooth : ∀ r∈b.R, DifferentiableAt ℝ G r ∧ DifferentiableAt ℝ (deriv G) r)
    (lap : ∀ r∈b.R, radialLap G r=q) :
    ∃ L E h : ℝ, ∀ r∈b.R, G r = h+L*Real.log r+E*r^2/2 := by
  let E := q/2
  let L := b.r₀*deriv G b.r₀-E*b.r₀^2
  have flux (r : ℝ) (hr : r∈b.R) : HasDerivAt (fun s => s*deriv G s-E*s^2) 0 r := by
    convert ((hasDerivAt_id' r).mul (smooth r hr).2.hasDerivAt).sub
      (((hasDerivAt_id' r).pow 2).const_mul E) using 1
    have eq := lap r hr
    unfold radialLap at eq
    field_simp [(b.positive r hr).ne'] at eq
    dsimp [E]; linarith
  have primitive (r : ℝ) (hr : r∈b.R) :
      HasDerivAt (fun s => G s-L*Real.log s-E*s^2/2) 0 r := by
    have nr := (b.positive r hr).ne'
    convert (((smooth r hr).1.hasDerivAt.sub ((Real.hasDerivAt_log nr).const_mul L)).sub
      ((((hasDerivAt_id' r).pow 2).const_mul E).div_const 2)) using 1
    have eq := constant_slice b.radialOpen b.radialConnected hr b.radialMark flux
    change r*deriv G r-E*r^2=L at eq
    field_simp [nr]; linarith
  refine ⟨L,E,G b.r₀-L*Real.log b.r₀-E*b.r₀^2/2,fun r hr => ?_⟩
  have eq := constant_slice b.radialOpen b.radialConnected hr b.radialMark primitive
  change G r-L*Real.log r-E*r^2/2 = G b.r₀-L*Real.log b.r₀-E*b.r₀^2/2 at eq
  linarith

/-- Closedness of the original forward transverse force fixes the last two mode
coefficients. The conclusion includes the target height origin. -/
theorem closed_force_profile (b : Box) (S : StressJet) (d q : ℝ) (nd : d≠0) (G : ℝ → ℝ)
    (fr : Agrees b (radialForce S) (fun _ _ => 0))
    (fz : Agrees b (axialForce S) (fun r _ => d*radialLap G r+q))
    (closed : Agrees b (dr (axialForce S)) (dz (radialForce S)))
    (smooth : ∀ r∈b.R, DifferentiableAt ℝ G r ∧ DifferentiableAt ℝ (deriv G) r ∧
      DifferentiableAt ℝ (deriv (deriv G)) r) :
    ∃ L E h : ℝ, ∀ r∈b.R, G r = h+L*Real.log r+E*r^2/2 := by
  have flat (r : ℝ) (hr : r∈b.R) : HasDerivAt (radialLap G) 0 r := by
    have nr := (b.positive r hr).ne'
    have dif := (smooth r hr).2.2.add ((smooth r hr).2.1.div differentiableAt_id nr)
    have eq := closed r hr b.z₀ b.axialMark
    rw [agrees_dr fz r hr b.z₀ b.axialMark,agrees_dz fr r hr b.z₀ b.axialMark] at eq
    change deriv (fun t => d*radialLap G t+q) r=deriv (fun _ : ℝ => (0:ℝ)) b.z₀ at eq
    have dl : DifferentiableAt ℝ (radialLap G) r := dif
    rw [((dl.hasDerivAt.const_mul d).add_const q).deriv,deriv_const] at eq
    exact (mul_eq_zero.mp eq).resolve_left nd ▸ dl.hasDerivAt
  exact integrate_radial_lap b G (radialLap G b.r₀) (fun r hr => ⟨(smooth r hr).1,(smooth r hr).2.1⟩)
    (fun _ hr => constant_slice b.radialOpen b.radialConnected hr b.radialMark flat)

end
end Ericksen.Plane.CylinderModes
