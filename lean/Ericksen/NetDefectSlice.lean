import Ericksen.NetConeCubic
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- The five scalar vanishing equations from (F.3) after setting p=q=X=Y=0,
with the nonzero prefactors of the last three rows divided out. -/
def netSliceEquations (r v a b c : ℂ) : Prop :=
  2*a*c-b*r^2-6*c*r*v=0 ∧ 2*a*b+c*v^2=0 ∧
  4*a^2-12*a*r*v+11*r^2*v^2=0 ∧
  -2*a*r*v-4*b^2+3*r^2*v^2-2*v^4=0 ∧
  -2*a*r*v-4*c^2+3*r^2*v^2+2*r^4=0

/-- Over the complex numbers, the five restricted residual equations exclude
two surviving pairs. Cross multiplication keeps both nonzero hypotheses visible. -/
theorem net_slice_one_pair {r v a b c : ℂ} (eqs : netSliceEquations r v a b c) : r=0 ∨ v=0 := by
  obtain ⟨d₁,d₂,ra,rb,rc⟩ := eqs
  by_contra! both
  obtain ⟨hr,hv⟩ := both
  have kill : (10*r^2*v^2)*c=0 := by linear_combination c*ra-2*a*d₁-r^2*d₂
  have hc : c=0 := (mul_eq_zero.mp kill).resolve_left (by exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hr)) (pow_ne_zero _ hv))
  subst c
  have hb : b=0 := (mul_eq_zero.mp (show b*r^2=0 by linear_combination -d₁)).resolve_right (pow_ne_zero _ hr)
  subst b
  let q := 3*r*v-2*a
  have L : q*r=2*v^3 := mul_right_cancel₀ hv (by dsimp [q]; linear_combination rb)
  have R : q*v= -2*r^3 := mul_right_cancel₀ hr (by dsimp [q]; linear_combination rc)
  have square : q^2+2*r^2*v^2=0 := by dsimp [q]; linear_combination ra
  have bad : (2 : ℂ)*r^3*v^3=0 := by
    linear_combination q*v*L + 2*v^3*R - r*v*square
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hr)) (pow_ne_zero _ hv)) bad

/-- The same five equations force a=0, and determine the squares of b and c
in each sparse case, including the vertex. -/
theorem net_slice_sparse_values {r v a b c : ℂ} (eqs : netSliceEquations r v a b c) :
    a=0 ∧ 2*b^2= -v^4 ∧ 2*c^2=r^4 := by
  have pair := net_slice_one_pair eqs
  obtain ⟨_,_,ra,rb,rc⟩ := eqs
  rcases pair with hr | hv
  · subst r
    have h : a^2=0 := by linear_combination ra/4
    exact ⟨pow_eq_zero h,by linear_combination -rb/2,by linear_combination -rc/2⟩
  · subst v
    have h : a^2=0 := by linear_combination ra/4
    exact ⟨pow_eq_zero h,by linear_combination -rb/2,by linear_combination -rc/2⟩
end
end Ericksen.OneTwist
