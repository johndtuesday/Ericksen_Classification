import Ericksen.ClosedProjectorLeafEquations
import Ericksen.FrozenLeafLengthODE
namespace Ericksen.OneTwist
open Filter Topology Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The Gauss and two diagonal normal rows when (log A)ₓ=(log B)ᵧ=0
locally. The arguments s,l,S,L are (log A)ᵧ,(log B)ₓ and their pure
second derivatives. The signed weights f,g are evaluated at the mark. -/
def separatedRulerRows (d₁ d₂ d₃ A B f g s l S L : ℝ) : Prop :=
  (d₃/d₁-1)*(-(L+l^2)/A^2)+(d₃/d₂-1)*(-(S+s^2)/B^2)=
    -(d₁-d₂)/4*(f^2/A^4/d₂-g^2/B^4/d₁) ∧
  (d₃-d₁)*(-L+l^2)-(d₃*d₁/d₂-d₁)*(A^2/B^2)*s^2=
    (d₁-d₂)/4*(d₁/d₂*f^2/A^2+3*A^2*g^2/B^4) ∧
  (d₃-d₂)*(-S+s^2)-(d₃*d₂/d₁-d₂)*(B^2/A^2)*l^2=
    (d₂-d₁)/4*(d₂/d₁*g^2/B^2+3*B^2*f^2/A^4)

/-- Exchanging the tangential labels swaps the diagonal equations and
preserves the Gauss equation, including the signs of its shear terms. -/
theorem exchange_separated_rows {a b h A B f g s l S L : ℝ}
    (rows : separatedRulerRows a b h A B f g s l S L) :
    separatedRulerRows b a h B A g f l s L S := by
  refine ⟨?_,rows.2.2,rows.2.1⟩
  linear_combination rows.1

/-- The printed speed and acceleration equations on a leaf with
constant first length. The same coefficient multiplies both right
sides, and the factor three appears only in the speed equation. -/
theorem frozen_horizontal_rows {a b h A B f g l L : ℝ}
    (ha : a≠0) (hb : b≠0) (hh : h≠a) (hA : A≠0) (hB : B≠0)
    (rows : separatedRulerRows a b h A B f g 0 l 0 L) :
    let c:=(a-b)*a/(4*b*(h-a))
    (B*l)^2=c*(3*(f^2/A^2)*B^2+(b/a*A^2*g^2)/B^2) ∧
      B*(L+l^2)=c*((f^2/A^2)*B-(b/a*A^2*g^2)/B^3) := by
  intro c;dsimp only [c];constructor
  · linear_combination (norm := (field_simp [ha,hb,hA,hB,sub_ne_zero.mpr hh];ring))
      -(a*A^2/(b*(h-a)))*rows.2.2
  · linear_combination (norm := (field_simp [ha,hb,hA,hB,sub_ne_zero.mpr hh];ring))
      -(B*a*A^2/(h-a))*rows.1
end
end Ericksen.OneTwist
