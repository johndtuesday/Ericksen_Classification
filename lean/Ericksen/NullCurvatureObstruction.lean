import Ericksen.NullCurvatureSections
namespace Ericksen.OneTwist
noncomputable section
open Set

/-- After integrating the horizontal profile, (N3) equates U squared times
the shifted profile to a fixed nonzero curvature multiple of radius squared. -/
theorem null_reduced_square {x ν K F g U : ℝ} (pos : 0<x)
    (law : U^2*(3*F/(4*(Real.sqrt x)^5)+g/(Real.sqrt x)^5)=ν*(K/Real.sqrt x)) :
    U^2*(3*F+4*g)=4*ν*K*x^2 := by
  have sq := Real.sq_sqrt pos.le
  have nz := (Real.sqrt_pos.mpr pos).ne'
  generalize Real.sqrt x = r at *
  rw [← sq]
  field_simp [nz] at law
  apply mul_left_cancel₀ (pow_ne_zero 6 nz)
  linear_combination law

/-- The affine horizontal term cancels in (N5). The time derivative of the
residual translation is allowed any value and contributes only to 1/x. -/
theorem null_reduced_expansion {x : ℝ} (pos : 0<x) (e Λ z F P K T g A B : ℝ) :
    let r := Real.sqrt x
    nullSourceReading x 0 Λ (0*z/x+F/r+(A*x+B+(4*g/3)/r))
      (-0*z/x^2-F/(2*x*r)+(A-(2*g/3)/r^3)) (0/x+P/r)
      (-0/x^2-P/(2*x*r)) (K/r) (e/x+T/r) =
      Λ+(2*T-2*B*K)/r+(2*e-3*F*K-2*P^2-4*g*K)/x := by
  have sq := Real.sq_sqrt pos.le
  have nz := (Real.sqrt_pos.mpr pos).ne'
  dsimp only
  generalize Real.sqrt x = r at *
  rw [← sq]
  unfold nullSourceReading
  field_simp [nz]; ring

/-- No fixed-time positive radial rectangle satisfies the (N2) jet forms of
(N3) and (N5) with nonzero profile curvature and nonzero eigenvalue gap.
Neither a finite separated expansion nor the terminal radial identity is assumed. -/
theorem null_curvature_data_impossible {a b u v d e Λ ν : ℝ}
    (pa : 0≤a) (ab : a<b) (uv : u<v) (nu : ν≠0)
    (F P T G H D : ℝ → ℝ) (U : ℝ → ℝ → ℝ)
    (curv : ∀ z∈Ioo u v, deriv (deriv F) z≠0)
    (cg : ContinuousOn D (Ioo a b)) (cu : ∀ x∈Ioo a b,ContinuousOn (U x) (Ioo u v))
    (g₁ : ∀ x∈Ioo a b,HasDerivAt G (H x) x) (g₂ : ∀ x∈Ioo a b,HasDerivAt H (D x) x)
    (n3 : ∀ x∈Ioo a b,∀ z∈Ioo u v,
      (U x z)^2*(2*d*z/x^3+3*F z/(4*(Real.sqrt x)^5)+D x)=ν*(deriv (deriv F) z/Real.sqrt x))
    (n5 : ∀ x∈Ioo a b,∀ z∈Ioo u v,
      let r := Real.sqrt x
      U x z=nullSourceReading x d Λ (d*z/x+F z/r+G x) (-d*z/x^2-F z/(2*x*r)+H x)
        (d/x+P z/r) (-d/x^2-P z/(2*x*r)) (deriv (deriv F) z/r) (e/x+T z/r)) :
    False := by
  obtain ⟨hd,g,A,B,forms⟩ := null_curvature_profile_reduction pa ab uv nu F P T G H D U
    curv cg cu g₁ g₂ n3 n5
  subst d
  obtain ⟨z,hz⟩ := exists_between uv
  let K := deriv (deriv F) z
  have square (x : ℝ) (hx : x∈Ioo a b) : (U x z)^2*(3*F z+4*g)=4*ν*K*x^2 := by
    apply null_reduced_square (pa.trans_lt hx.1)
    simpa [(forms x hx).1] using n3 x hx z hz
  obtain ⟨p,hp⟩ := exists_between ab
  have nonzero : 3*F z+4*g ≠ 0 := by
    intro e₀
    have zero := square p hp
    rw [e₀,mul_zero] at zero
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nu) (curv z hz))
      (pow_ne_zero 2 (pa.trans_lt hp.1).ne')) zero.symm
  let C₀ := 4*ν*K/(3*F z+4*g)
  have nc : C₀ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nu) (curv z hz)) nonzero
  apply nc
  apply null_radial_power_obstruction (Λ:=Λ) (h:=2*T z-2*B*K)
    (k:=2*e-3*F z*K-2*(P z)^2-4*g*K) pa ab
  intro x hx
  have exp := n5 x hx z hz
  dsimp only at exp
  rw [(forms x hx).2.1,(forms x hx).2.2] at exp
  have reduced := exp.trans (null_reduced_expansion (pa.trans_lt hx.1) e Λ z (F z) (P z) K (T z) g A B)
  rw [← reduced]
  dsimp only [C₀]; field_simp [nonzero]; linear_combination square x hx

end
end Ericksen.OneTwist
