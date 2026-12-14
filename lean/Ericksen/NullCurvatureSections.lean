import Ericksen.NullLapseShiftReduction
import Ericksen.NullCurvaturePrimitive
import Ericksen.NullRadialObstruction
namespace Ericksen.OneTwist
noncomputable section
open Set
open scoped BigOperators

/-- The right side of (N5) after expanding the vertical derivative of chi.
The inputs are w, its indicated derivatives, the residual translation, and
the fixed-time integration constant. -/
def nullSourceReading (x d Λ w wx wz wxz wzz wtz : ℝ) : ℝ :=
  Λ+2*wtz+2*x*wxz*wz-wz^2+2*(x*wx-w)*wzz+2*d*wxz

/-- The six horizontal coefficients of the time-source reading, evaluated at
positive square-root radius. Here e is the time derivative of d. -/
def nullHorizontalFactors (r d e Λ G H : ℝ) : Fin 6 → ℝ :=
  ![Λ+2*e/r^2-5*d^2/r^4, 2/r, -6*d/r^3, -4*d/r^3, 2*H*r-2*G/r, -1/r^2]

/-- The six height functions of the time-source reading. P, K, and T denote
the first height, second height, and mixed time-height profile derivatives. -/
def nullVerticalFactors (z F P K T : ℝ) : Fin 6 → ℝ :=
  ![1, T, P, z*K, K, 3*F*K+2*P^2]

/-- Substitution of the (N2) jets into the differentiated time source gives
a six-term separated formula for U. No finite-dimensionality hypothesis. -/
theorem null_six_section_identity {x : ℝ} (pos : 0<x) (d e Λ z F P K T G H : ℝ) :
    let r := Real.sqrt x
    nullSourceReading x d Λ (d*z/x+F/r+G) (-d*z/x^2-F/(2*x*r)+H) (d/x+P/r)
      (-d/x^2-P/(2*x*r)) (K/r) (e/x+T/r) =
    ∑ i, nullHorizontalFactors r d e Λ G H i * nullVerticalFactors z F P K T i := by
  have sq := Real.sq_sqrt pos.le
  have nz := (Real.sqrt_pos.mpr pos).ne'
  dsimp only
  generalize Real.sqrt x = r at *
  rw [← sq]
  simp [nullSourceReading,nullHorizontalFactors,nullVerticalFactors,Fin.sum_univ_succ]
  field_simp [nz]; ring

/-- At a single time, (N3) and (N5) evaluated on the (N2) jets force d to
vanish and give the full affine-plus-inverse-root horizontal potential on the
rectangle. Separation and the hypotheses of the affine-shift test are derived
from those equations. No time derivative of d is set to zero. -/
theorem null_curvature_profile_reduction {a b u v d e Λ ν : ℝ}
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
    d=0 ∧ ∃ g A B : ℝ,∀ x∈Ioo a b,
      D x=g/(Real.sqrt x)^5 ∧ G x=A*x+B+(4*g/3)/Real.sqrt x ∧
      H x=A-(2*g/3)/(Real.sqrt x)^3 := by
  obtain ⟨hd,g,hg⟩ := null_shift_coefficients pa ab uv nu F D U curv cg cu
    (fun i x => nullHorizontalFactors (Real.sqrt x) d e Λ (G x) (H x) i)
    (fun i z => nullVerticalFactors z (F z) (P z) (deriv (deriv F) z) (T z) i)
    (fun x hx z hz => (n5 x hx z hz).trans (null_six_section_identity (pa.trans_lt hx.1) _ _ _ _ _ _ _ _ _ _))
    (fun x hx z hz => null_shift_identity (pa.trans_lt hx.1) (n3 x hx z hz))
  obtain ⟨A,B,form⟩ := null_integrated_horizontal_profile pa ab G H g₁
    (fun x hx => (hg x hx) ▸ g₂ x hx)
  exact ⟨hd,g,A,B,fun x hx => ⟨hg x hx,form x hx⟩⟩

end
end Ericksen.OneTwist
