import Ericksen.FramePatch
namespace Ericksen.Repeated
open Ericksen.Local Ericksen.Frame Ericksen.Compatibility
noncomputable section
set_option maxHeartbeats 1700000

/-- The two flat moving-frame curvature tensors at squared normal scale q. -/
def uniaxialFlat (q : ℝ) (x : Vec 9) (v : Vec 27) : Prop :=
  ∀ i j k l, curvature (fun _=>1) x v i j k l=0 ∧ curvature ![1,1,q] x v i j k l=0

private lemma cancel_scale {q z : ℝ} (distinct : q≠1) (h : (q-1)*z=0) : z=0 :=
  (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr distinct)



/-- The two mixed Codazzi differences give both horizontal derivatives of
the actual normal bracket coefficient, in the same unit frame. -/
theorem uniaxial_horizontal_rows {q : ℝ} {x : Vec 9} {v : Vec 27}
    (distinct : q≠1) (flat : uniaxialFlat q x v) :
    v 2=2*x 2*x 5 ∧ v 11=2*x 2*x 8 := by
  constructor
  · apply sub_eq_zero.mp;apply cancel_scale distinct
    obtain ⟨g,h⟩:=flat 0 1 2 0
    clear flat
    norm_num [curvature,gamma,coeff,idx,finProdFinEquiv,Fin.sum_univ_three,smul_eq_mul] at g h
    linear_combination (norm := ring!) 2*(h-g)
  · apply sub_eq_zero.mp;apply cancel_scale distinct
    obtain ⟨g,h⟩:=flat 0 1 2 1
    clear flat
    norm_num [curvature,gamma,coeff,idx,finProdFinEquiv,Fin.sum_univ_three,smul_eq_mul] at g h
    linear_combination (norm := ring!) 2*(h-g)

/-- Subtracting the two normal Ricci traces gives the signed divergence
derivative and three nonnegative symmetric-shape terms. -/
theorem uniaxial_normal_trace {q : ℝ} {x : Vec 9} {v : Vec 27}
    (nz : q≠0) (distinct : q≠1) (flat : uniaxialFlat q x v) :
    2*(v 21+v 25)+2*(x 3)^2+(x 4+x 6)^2+2*(x 7)^2+q*(x 2)^2=0 := by
  apply cancel_scale distinct
  obtain ⟨g,h⟩:=flat 0 2 2 0
  obtain ⟨g',h'⟩:=flat 1 2 2 1
  clear flat
  norm_num [curvature,gamma,coeff,idx,finProdFinEquiv,Fin.sum_univ_three,smul_eq_mul] at g h
  norm_num [curvature,gamma,coeff,idx,finProdFinEquiv,Fin.sum_univ_three,smul_eq_mul] at g' h'
  linear_combination (norm := (field_simp [nz];ring!)) 2*(h+h'-q*(g+g'))

/-- The common horizontal section determines the symmetric shape determinant
even before the normal twist has been shown to vanish. -/
theorem uniaxial_horizontal_gauss {q : ℝ} {x : Vec 9} {v : Vec 27}
    (nz : q≠0) (distinct : q≠1) (flat : uniaxialFlat q x v) :
    4*x 3*x 7-(x 4+x 6)^2=3*q*(x 2)^2 := by
  apply sub_eq_zero.mp;apply cancel_scale distinct
  obtain ⟨g,h⟩:=flat 0 1 1 0
  clear flat
  norm_num [curvature,gamma,coeff,idx,finProdFinEquiv,Fin.sum_univ_three,smul_eq_mul] at g h
  linear_combination (norm := (field_simp [nz];ring!)) 4*q*(h-g)

/-- The normal Jacobi equation in the ordered bracket slots. -/
theorem uniaxial_normal_jacobi {q : ℝ} {x : Vec 9} {v : Vec 27}
    (flat : uniaxialFlat q x v) :
    v 8-v 14+v 20-x 0*x 5-x 1*x 8+x 2*(x 3+x 7)=0 := by
  have g:=(flat 0 1 2 2).1
  have h:=(flat 1 2 0 2).1
  have k:=(flat 2 0 1 2).1
  clear flat
  norm_num [curvature,gamma,coeff,idx,finProdFinEquiv,Fin.sum_univ_three,smul_eq_mul] at g h
  norm_num [curvature,gamma,coeff,idx,finProdFinEquiv,Fin.sum_univ_three,smul_eq_mul] at k
  linear_combination (norm := ring!) g+h+k

end
end Ericksen.Repeated
