import Ericksen.PosedCylinderGradient

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Meridian

/-- A scalar factorization of the posed cylinder's full characteristic
pencil, expressed in terms of the two material planar diagonal entries
and the material off-diagonal shear. -/
theorem marked_cylinder_characteristic (d : V) (f : BasedFrame d) (m : MarkedCylinder f.chart) (μ : ℝ) :
    (∏ j, (d j-μ)) = (m.E^2-μ) *
      ((m.A^2*(1+m.K^2)-μ)*(m.A^2*m.M^2-μ)-(m.A^2*m.M*m.K)^2) := by
  rw [marked_cylinder_spatial_pencil f m μ]
  simp [logShearBlock,det_fin_three,mul_apply,Fin.sum_univ_three,one_apply,transpose_apply,
    Matrix.vecHead,Matrix.vecTail]
  ring

/-- Cancel the axial factor before evaluating at the angular diagonal.
This also covers equality of that diagonal with the axial eigenvalue. -/
theorem planar_shear_from_pencil (e α β h u v : ℝ)
    (pencil : ∀ μ : ℝ, (e-μ)*((u-μ)*(v-μ)) = (e-μ)*((α-μ)*(β-μ)-h^2)) :
    h^2 = (β-u)*(v-β) := by
  have cancel (μ : ℝ) (hne : e-μ ≠ 0) := mul_left_cancel₀ hne (pencil μ)
  have p := cancel (e+1) (by ring_nf; norm_num)
  have q := cancel (e+2) (by ring_nf; norm_num)
  linear_combination (e+2-β)*p + (β-e-1)*q

/-- For any choice of the two remaining indices, the squared shear is
the product of their signed distances from the angular diagonal. -/
theorem marked_cylinder_shear_square (d : V) (f : BasedFrame d) (m : MarkedCylinder f.chart)
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (axial : d i=m.E^2) :
    let β := m.A^2*m.M^2
    (m.A^2*m.M*m.K)^2 = (β-d j)*(d k-β) := by
  intro β
  apply planar_shear_from_pencil (m.E^2) (m.A^2*(1+m.K^2)) β _ _ _
  intro μ
  have prod : (∏ t, (d t-μ)) = (d i-μ)*((d j-μ)*(d k-μ)) := by
    have all : ({i,j,k} : Finset (Fin 3)) = Finset.univ := (Finset.card_eq_iff_eq_univ _).mp (by simp [ij,ik,jk])
    rw [←all]
    simp [ij,ik,jk]
  rw [axial] at prod
  rw [←prod]
  exact marked_cylinder_characteristic d f m μ

/-- Equal volume relates the angular diagonal to the absolute angular
and axial scale factors, including simultaneous reversal of their signs. -/
theorem marked_cylinder_angular_scale {c : Chart} (m : MarkedCylinder c) :
    m.A^2*m.M^2 = |m.M| / |m.E| := by
  have nonzero : m.E ≠ 0 := by
    intro h; have v := m.volume; rw [h,mul_zero] at v; norm_num at v
  apply (eq_div_iff (abs_ne_zero.mpr nonzero)).mpr
  have v := congrArg abs m.volume
  simp only [abs_mul,abs_pow,abs_of_pos m.positive,abs_one] at v
  calc
    m.A^2*m.M^2* |m.E| = |m.M| * (m.A^2* |m.M| * |m.E|) := by rw [←sq_abs m.M]; ring
    _ = |m.M| := by rw [v,mul_one]

end
end Ericksen.Plane
