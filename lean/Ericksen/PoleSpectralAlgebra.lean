import Ericksen.ProperTangencyTransport
namespace Ericksen.OneTwist
open Matrix
noncomputable section

/-- A diagonal principal bilinear form in a pair of Cartesian coframe rows. -/
def poleDyad (a b : Fin 2 → ℝ) (c d : ℝ) (k m : Fin 2) : ℝ :=
  c*a k*a m+d*b k*b m

/-- The determinant of a diagonal form after an arbitrary change of coframe. -/
theorem pole_dyad_det (a b : Fin 2 → ℝ) (c d : ℝ) :
    poleDyad a b c d 0 0*poleDyad a b c d 1 1-(poleDyad a b c d 0 1)^2 =
      c*d*(a 0*b 1-a 1*b 0)^2 := by unfold poleDyad;ring

/-- Signed orthogonality and squared lengths of the two rows of the inverse
principal coframe. The pole and Cartesian metrics may be indefinite. -/
theorem pole_inverse_gram {s t e f g u v : ℝ} (se : e^2=1)
    (prod : s*t=e*f*g^2) (norm : s*u^2+t*v^2=e) :
    let a : Fin 2 → ℝ := ![s*u,-g*v]
    let b : Fin 2 → ℝ := ![t*v,g*u]
    e*a 0^2+f*a 1^2=s ∧ e*b 0^2+f*b 1^2=t ∧ e*a 0*b 0+f*a 1*b 1=0 := by
  dsimp
  have eq : f*g^2=e*s*t := by linear_combination -e*prod-f*g^2*se
  refine ⟨?_,?_,?_⟩
  · linear_combination e*s*norm+s*se+v^2*eq
  · linear_combination e*t*norm+t*se+u^2*eq
  · linear_combination -u*v*eq

/-- A shape and pencil diagonal in the same signed principal frame commute
as raised operators. The raised trace and determinant are the sum and
product of the pencil eigenvalues. The shape determinant is also computed. -/
theorem pole_dyad_spectrum {e f s t : ℝ} (a b : Fin 2 → ℝ)
    (ns : s≠0) (nt : t≠0) (asq : e*a 0^2+f*a 1^2=s) (bsq : e*b 0^2+f*b 1^2=t)
    (cross : e*a 0*b 0+f*a 1*b 1=0) (h j m q : ℝ) :
    let B:=poleDyad a b (h/s) (j/t)
    let M:=poleDyad a b (m/s) (q/t)
    e*M 0 0+f*M 1 1=m+q ∧ e*f*(M 0 0*M 1 1-(M 0 1)^2)=m*q ∧
    (e*B 0 0-f*B 1 1)*M 0 1=B 0 1*(e*M 0 0-f*M 1 1) ∧
    e*f*(B 0 0*B 1 1-(B 0 1)^2)=h*j := by
  have gram : e*f*(a 0*b 1-a 1*b 0)^2=s*t := by
    rw [←asq,←bsq]
    linear_combination -(e*a 0*b 0+f*a 1*b 1)*cross
  have det (u v : ℝ) : e*f*(poleDyad a b (u/s) (v/t) 0 0*poleDyad a b (u/s) (v/t) 1 1-
      (poleDyad a b (u/s) (v/t) 0 1)^2)=u*v := by
    rw [pole_dyad_det];field_simp [ns,nt];linear_combination u*v*gram
  refine ⟨?_,det m q,?_,det h j⟩
  · dsimp [poleDyad];field_simp [ns,nt];linear_combination m*t*asq+q*s*bsq
  · dsimp only [poleDyad]
    linear_combination ((h/s)*(q/t)-(j/t)*(m/s))*(a 0*b 1-a 1*b 0)*cross

/-- Ordered distinct principal gaps give a strictly positive discriminant
for the two negative reciprocal eigenvalues of the first pencil variation. -/
theorem pole_reciprocal_discriminant {s t : ℝ} (st : s≠t) :
    0<(-s⁻¹ + -t⁻¹)^2-4*((-s⁻¹)*(-t⁻¹)) := by
  have ne : s⁻¹-t⁻¹≠0 := sub_ne_zero.mpr (inv_injective.ne st)
  nlinarith [sq_pos_of_ne_zero ne]
end
end Ericksen.OneTwist
