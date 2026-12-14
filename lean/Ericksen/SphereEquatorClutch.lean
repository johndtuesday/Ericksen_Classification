import Ericksen.StereoTangentDisks
import Ericksen.CircleIndexHomotopy

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Frame Phase Cartesian Compatibility CylinderModes
open scoped ComplexConjugate

private theorem den_at_rim {z : ℂ} (rim : ‖z‖=1) : stereoDen z=2 := by
  have h : z.re*z.re + z.im*z.im=1 := by rw [←Complex.normSq_apply,←Complex.sq_norm,rim];norm_num
  unfold stereoDen;nlinarith only [h]

/-- Oppositely traversed disk boundaries parametrize the very same Cartesian equator. -/
theorem stereo_equator_marks {z : ℂ} (rim : ‖z‖=1) :
    stereoMark false z= ![z.re,z.im,0] ∧ stereoMark true (conj z)= ![z.re,z.im,0] := by
  have d:=den_at_rim rim
  have e : stereoDen (conj z)=2:=den_at_rim (by simpa using rim)
  constructor <;> ext i <;> fin_cases i <;> (simp [stereoMark,poleTurn,d,e]; try ring)

/-- On the equator the transition for actual tangent velocities is
multiplication by minus the square of the unit complex coordinate. -/
theorem stereo_equator_transition (A : V → V) {z : ℂ} (rim : ‖z‖=1)
    (tan : dot (stereoMark false z) (A (stereoMark false z))=0) :
    stereoVelocity false A z= -(z^2)*stereoVelocity true A (conj z) := by
  obtain ⟨n,s⟩:=stereo_equator_marks rim
  let a:=A ![z.re,z.im,0]
  have t : z.re*a 0+z.im*a 1=0 := by simpa [n,dot,Fin.sum_univ_three,a] using tan
  have r : z.re*z.re+z.im*z.im=1 := by rw [←Complex.normSq_apply,←Complex.sq_norm,rim];norm_num
  have d:=den_at_rim rim
  have e:=den_at_rim (z:=conj z) (by simpa using rim)
  simp only [stereoVelocity,n,s,d,e,div_self (by norm_num : (2:ℝ)≠0),one_smul]
  change (⟨a 0,a 1⟩:ℂ)-z*(a 2:ℂ)= -(z^2)*((⟨a 0,-a 1⟩:ℂ)-(conj z)*((-(a 2):ℝ):ℂ))
  apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im]
  · linear_combination 2*z.re*t + (-a 0+z.re*a 2)*(r)
  · linear_combination 2*z.im*t + (-a 1+z.im*a 2)*(r)

private theorem reversed_rim (t : ℝ) : circleMap 0 1 (-t)=conj (circleMap 0 1 t) := by
  simp [circleMap_zero,←Complex.exp_conj]

/-- If the south-disk trace has index j, the north-disk trace has index
2-j. Only equatorial tangency is required for the transition. -/
theorem sphere_equator_complement_index (A : V → V)
    (tan : ∀ z : ℂ,‖z‖=1 → dot (stereoMark false z) (A (stereoMark false z))=0)
    (j : ℤ) (h : hasCircleIndex (fun t=>stereoVelocity true A (circleMap 0 1 t)) j) :
    hasCircleIndex (fun t=>stereoVelocity false A (circleMap 0 1 t)) (2-j) := by
  have glue (t : ℝ) := stereo_equator_transition A (z:=circleMap 0 1 t) (by simp) (tan _ (by simp))
  simp_rw [glue,←reversed_rim]
  exact circle_index_product (circle_index_neg circle_index_square_turn) (circle_index_reverse h)

/-- The indices of the two actual boundary readings sum to two when each
is measured with increasing argument in its own stereographic disk. -/
theorem sphere_equator_index_sum (A : V → V)
    (tan : ∀ z : ℂ,‖z‖=1 → dot (stereoMark false z) (A (stereoMark false z))=0)
    (i j : ℤ) (n : hasCircleIndex (fun t=>stereoVelocity false A (circleMap 0 1 t)) i)
    (s : hasCircleIndex (fun t=>stereoVelocity true A (circleMap 0 1 t)) j) : i+j=2 := by
  have eq:=circle_index_unique n (sphere_equator_complement_index A tan j s)
  omega

/-- Every continuous tangent field on the physical unit sphere has a zero.
Relative continuity suffices, and there is no finite-zero or index hypothesis. -/
theorem continuous_tangent_sphere_zero (A : V → V) (c : ContinuousOn A {x | dot x x=1})
    (tan : ∀ x,dot x x=1 → dot x (A x)=0) : ∃ x,dot x x=1 ∧ A x=0 := by
  by_contra! nz
  have idx (s : Bool) := disk_boundary_index_zero (stereoVelocity s A)
    (stereo_velocity_continuous s A c).continuousOn (fun z _ hz=>nz _ (stereo_mark_unit s z)
      ((stereo_velocity_zero_iff s A z (tan _ (stereo_mark_unit s z))).mp hz))
  have sum:=sphere_equator_index_sum A (fun z _=>tan _ (stereo_mark_unit false z)) 0 0 (idx false) (idx true)
  norm_num at sum

/-- The exact finite zero set supplied by the physical saddle theorem is nonempty. -/
theorem director_sphere_has_zero (e : V → V) (Y : Generator 1) (center : Y.field 0=0)
    (an : ∀ x,dot x x=1 → AnalyticAt ℝ e x) :
    ∃ x,dot x x=1 ∧ directorSphereField Y e x=0 := by
  have pos (x : V) (s : dot x x=1) : 0<normRadius x := by simp [normRadius,s]
  exact continuous_tangent_sphere_zero _ (fun x sx=>
    (director_horizontal_analytic Y (an x sx) (pos x sx)).continuousAt.continuousWithinAt)
    (fun x sx=>director_horizontal_radial_pair Y center e (pos x sx))

end
end Ericksen.Plane.Dilation
