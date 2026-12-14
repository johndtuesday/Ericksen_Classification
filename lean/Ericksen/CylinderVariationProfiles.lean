import Ericksen.MixedCylinderInvariants

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology

/-- A based off-axis rectangle. The radial and axial intervals may be arbitrarily small. -/
structure Box where
  R : Set ℝ
  Z : Set ℝ
  radialOpen : IsOpen R
  axialOpen : IsOpen Z
  radialConnected : IsPreconnected R
  axialConnected : IsPreconnected Z
  positive : ∀ r ∈ R, 0 < r
  r₀ : ℝ
  z₀ : ℝ
  radialMark : r₀ ∈ R
  axialMark : z₀ ∈ Z

/-- A scalar perturbation in physical meridian coordinates. -/
abbrev Field := ℝ → ℝ → ℝ

/-- Radial derivative at fixed physical height. -/
def dr (f : Field) (r z : ℝ) := deriv (fun s => f s z) r

/-- Axial derivative at fixed physical radius. -/
def dz (f : Field) (r z : ℝ) := deriv (f r) z

/-- Pointwise agreement on the physical rectangle. -/
def Agrees (b : Box) (f g : Field) := ∀ r ∈ b.R, ∀ z ∈ b.Z, f r z = g r z

/-- Open-box agreement may be differentiated radially even under totalized deriv. -/
theorem agrees_dr {b : Box} {f g : Field} (h : Agrees b f g) : Agrees b (dr f) (dr g) := by
  intro r hr z hz
  exact Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (b.radialOpen.mem_nhds hr)
    (fun s hs => h s hs z hz) : (fun s => f s z) =ᶠ[𝓝 r] fun s => g s z)

/-- Open-box agreement may be differentiated axially at fixed radius. -/
theorem agrees_dz {b : Box} {f g : Field} (h : Agrees b f g) : Agrees b (dz f) (dz g) := by
  intro r hr z hz
  exact Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (b.axialOpen.mem_nhds hz)
    (fun t ht => h r hr t ht) : f r =ᶠ[𝓝 z] g r)

/-- A local integration constant on any connected open interval with a specified base point. -/
theorem constant_slice {I : Set ℝ} (op : IsOpen I) (conn : IsPreconnected I)
    {x y : ℝ} (hx : x∈I) (hy : y∈I) {f : ℝ → ℝ}
    (flat : ∀ t ∈ I, HasDerivAt f 0 t) : f x=f y :=
  op.is_const_of_deriv_eq_zero conn (fun t ht => (flat t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (flat t ht).deriv) hx hy

/-- Along every radial slice, f_r = -f/r fixes the full inverse-radius profile. -/
theorem inverse_radius_profile (b : Box) (f : Field)
    (eqn : ∀ r ∈ b.R, ∀ z ∈ b.Z, HasDerivAt (fun s => f s z) (-(f r z/r)) r) :
    Agrees b f (fun r z => (b.r₀*f b.r₀ z)/r) := by
  intro r hr z hz
  have flat (s : ℝ) (hs : s∈b.R) : HasDerivAt (fun v => v*f v z) 0 s := by
    convert (hasDerivAt_id' s).mul (eqn s hs z hz) using 1
    field_simp [(b.positive s hs).ne']; ring
  have eq := constant_slice b.radialOpen b.radialConnected hr b.radialMark flat
  exact (eq_div_iff (b.positive r hr).ne').2 (by simpa [mul_comm] using eq)

/-- The radial derivative of an inverse-square coefficient at positive radius. -/
theorem inverse_square_jet (a : ℝ) {r : ℝ} (hr : r≠0) :
    HasDerivAt (fun s => a/s^2) (-2*a/r^3) r := by
  convert (hasDerivAt_const r a).div ((hasDerivAt_id' r).pow 2) (pow_ne_zero _ hr) using 1
  field_simp; ring

/-- Integration of the three trace consequences. The integration functions are
specified by the fields on the two marked slices. No global continuation enters. -/
theorem separated_profiles (b : Box) (K : ℝ) (f g η : Field)
    (radial : ∀ r ∈ b.R, ∀ z ∈ b.Z, HasDerivAt (fun s => f s z) (-(f r z/r)) r)
    (height : ∀ r ∈ b.R, ∀ z ∈ b.Z, HasDerivAt (g r) 0 z)
    (phase : ∀ r ∈ b.R, ∀ z ∈ b.Z, HasDerivAt (fun s => η s z) (-2*K*f r z/r^2) r) :
    let A := fun z => b.r₀*f b.r₀ z
    let B := fun z => η b.r₀ z-K*A z/b.r₀^2
    Agrees b f (fun r z => A z/r) ∧ Agrees b g (fun r _ => g r b.z₀) ∧
    Agrees b η (fun r z => K*A z/r^2+B z) := by
  intro A B
  have first := inverse_radius_profile b f radial
  refine ⟨first,fun r hr z hz => constant_slice b.axialOpen b.axialConnected hz b.axialMark (height r hr),?_⟩
  intro r hr z hz
  have flat (s : ℝ) (hs : s∈b.R) : HasDerivAt (fun v => η v z - K*A z/v^2) 0 s := by
    convert (phase s hs z hz).sub (inverse_square_jet (K*A z) (b.positive s hs).ne') using 1
    rw [first s hs z hz]; change 0 = -2*K*(A z/s)/s^2 - -2*(K*A z)/s^3
    field_simp; ring
  have eq := constant_slice b.radialOpen b.radialConnected hr b.radialMark flat
  change η r z - K*A z/r^2 = B z at eq
  linarith

/-- A function with zero second derivative on the axial interval is affine there. -/
theorem affine_slice {I : Set ℝ} (op : IsOpen I) (conn : IsPreconnected I)
    {z₀ : ℝ} (base : z₀∈I) (f : ℝ → ℝ)
    (first : ∀ z∈I, DifferentiableAt ℝ f z)
    (second : ∀ z∈I, HasDerivAt (deriv f) 0 z) :
    ∀ z ∈ I, f z = (f z₀-deriv f z₀*z₀)+deriv f z₀*z := by
  intro z hz
  have flat (t : ℝ) (ht : t∈I) : HasDerivAt (fun s => f s - deriv f z₀*s) 0 t := by
    convert (first t ht).hasDerivAt.sub ((hasDerivAt_id' t).const_mul (deriv f z₀)) using 1
    rw [constant_slice op conn ht base second]; ring
  have eq := constant_slice op conn hz base flat
  change f z-deriv f z₀*z=f z₀-deriv f z₀*z₀ at eq
  linarith

end
end Ericksen.Plane.CylinderModes
