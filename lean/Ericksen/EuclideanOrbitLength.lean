import Ericksen.PhaseSystem

namespace Ericksen.OneTwist
noncomputable section

/-- Euclidean length of ω ∂θ + τ ∂z on a cylinder of radius r. -/
def screwLength (ω τ r : ℝ) := Real.sqrt (ω^2*r^2+τ^2)

/-- Squared transverse length in the invariant axial label ζ = z − τθ/ω.
The radial coefficient is one and the mixed coefficient vanishes. -/
def screwTransverse (ω τ r : ℝ) := ω^2*r^2/(ω^2*r^2+τ^2)

/-- Orthogonal projection of a lift with arbitrary generator component
has the same squared norm in screw coordinates. -/
theorem screw_horizontal_length {ω τ r : ℝ} (ho : ω≠0) (hr : 0<r) (dr dz a : ℝ) :
    dr^2 + r^2*(ω*a)^2 + (dz+τ*a)^2 -
      (r^2*(ω*a)*ω+(dz+τ*a)*τ)^2/(ω^2*r^2+τ^2) =
    dr^2 + screwTransverse ω τ r*dz^2 := by
  have pos : 0<ω^2*r^2+τ^2 := add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero ho) (by positivity)) (sq_nonneg _)
  unfold screwTransverse; field_simp [pos.ne']; ring

/-- In adapted leaf coordinates the shift cancels from the horizontal norm,
also after any positive diagonal rescaling of the three coordinate squares. -/
theorem leaf_horizontal_length {B : ℝ} (hb : B≠0) (N A Q t x y : ℝ) :
    N^2*t^2 + A^2*x^2 + B^2*(y+Q*t)^2 - (B^2*(y+Q*t))^2/B^2 =
    N^2*t^2 + A^2*x^2 := by field_simp [hb]; ring

/-- Radial derivative of the actual Euclidean screw length at positive radius. -/
theorem screw_length_derivative {ω τ r : ℝ} (ho : ω≠0) (hr : 0<r) :
    HasDerivAt (screwLength ω τ) (ω^2*r/screwLength ω τ r) r := by
  have pos : 0<ω^2*r^2+τ^2 := add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero ho) (by positivity)) (sq_nonneg _)
  have D := (((hasDerivAt_pow 2 r).const_mul (ω^2)).add_const (τ^2)).sqrt pos.ne'
  convert D using 1
  unfold screwLength; field_simp; ring

/-- The radial and angular covariant Hessian entries of the screw length
have the same normalized factor, including the pure rotation τ = 0. -/
theorem screw_length_hessian {ω τ r : ℝ} (ho : ω≠0) (hr : 0<r) :
    deriv (deriv (screwLength ω τ)) r = (2*ω*τ)^2/(4*screwLength ω τ r^3) ∧
    deriv (screwTransverse ω τ) r / 2 * deriv (screwLength ω τ) r =
      (2*ω*τ)^2/(4*screwLength ω τ r^3)*screwTransverse ω τ r := by
  have pos : 0<ω^2*r^2+τ^2 := add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero ho) (by positivity)) (sq_nonneg _)
  have bpos : 0<screwLength ω τ r := Real.sqrt_pos.2 pos
  have bs : screwLength ω τ r ^ 2 = ω^2*r^2+τ^2 := Real.sq_sqrt pos.le
  have near : deriv (screwLength ω τ) =ᶠ[nhds r] fun x => ω^2*x/screwLength ω τ x :=
    (lt_mem_nhds hr).mono fun x hx => (screw_length_derivative ho hx).deriv
  have rad := (((hasDerivAt_id r).const_mul (ω^2)).div (screw_length_derivative (τ:=τ) ho hr) bpos.ne').deriv
  have n := (hasDerivAt_pow 2 r).const_mul (ω^2)
  have ang := (n.div (n.add_const (τ^2)) pos.ne').deriv
  simp only [id_eq, mul_one] at rad
  constructor
  · rw [near.deriv_eq,rad]
    field_simp [bpos.ne']; linear_combination (4*ω^2*screwLength ω τ r^3)*bs
  · rw [(screw_length_derivative ho hr).deriv]
    change deriv (fun x => ω^2*x^2/(ω^2*x^2+τ^2)) r / 2 * _ = _
    rw [ang]
    simp only [Nat.cast_ofNat, pow_one]
    unfold screwTransverse
    rw [←bs]
    field_simp [bpos.ne']
    linear_combination (8*ω^4*r^2*screwLength ω τ r^5)*bs

end
end Ericksen.OneTwist
