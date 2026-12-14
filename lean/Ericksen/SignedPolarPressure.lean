import Ericksen.PolarPressureSweep

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open MeasureTheory

/-- Signed product-cutoff average of the pressure change per unit lifted angle on a finite prism. -/
def polarPressureMean {l h a T b : ℝ} (k : PolarTubeTest l h) (p : PolarPressurePrism l h a T b) : ℝ :=
  polarBoxIntegral l h (fun x=>polarTestWeights k x 0*(p.pressure (a+T,x)-p.pressure (a,x)))/T

/-- The signed pressure average is controlled by undifferentiated component envelopes
alone. The endpoint term costs 2/T. All constants are independent of starting longitude. -/
theorem polar_pressure_envelope {l h a T b X Z W : ℝ} (ord : l≤h) (time : 0<T) (pb : 0<b)
    (k : PolarTubeTest l h) (p : PolarPressurePrism l h a T b) (pW : 0<W)
    (weight : ∀ x∈Icc 1 2 ×ˢ Icc l h,∀ i,|polarTestWeights k x i|≤W)
    (stress : ∀ t∈Icc a (a+T),∀ x∈Icc 1 2 ×ˢ Icc l h,
      |p.angular (t,x)|≤X ∧ |p.radial (t,x)|≤X ∧ |p.axial (t,x)|≤Z) :
    |polarPressureMean k p|≤W*(h-l)*((1+2/T)*X+b*Z) := by
  let K:=polarTestWeights k
  let B:=Icc (1:ℝ) 2 ×ˢ Icc l h
  let I:=Icc a (a+T)
  have ang : a≤a+T:=by linarith
  have lo : a∈I:=left_mem_Icc.mpr ang
  have hi : a+T∈I:=right_mem_Icc.mpr ang
  have ct {f : ℝ×(ℝ×ℝ)→ℝ} (c : ContinuousOn f (I ×ˢ B)) {t : ℝ} (ht : t∈I) :
      ContinuousOn (fun x=>f (t,x)) B:=c.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx=>⟨ht,hx⟩)
  let J (x : ℝ×ℝ):=K x 0*(p.angular (a+T,x)-p.angular (a,x))
  let F (t : ℝ) (x : ℝ×ℝ):=K x 1*p.radial (t,x)-b*K x 2*p.axial (t,x)
  have cJ : ContinuousOn J B:=((polar_test_weight_bounds k).1 0).continuousOn.mul ((ct p.cJ hi).sub (ct p.cJ lo))
  have jump : |polarBoxIntegral l h J|≤W*(X+X)*(h-l):=by
    apply polar_box_bound ord cJ
    intro x hx;dsimp [J];rw [abs_mul]
    apply mul_le_mul (weight x hx 0) _ (abs_nonneg _) pW.le
    exact (abs_sub _ _).trans (add_le_add (stress _ hi x hx).1 (stress _ lo x hx).1)
  have slice (t : ℝ) (ht : t∈I) : |polarBoxIntegral l h (F t)|≤(W*X+b*W*Z)*(h-l):=by
    apply polar_box_bound ord ((((polar_test_weight_bounds k).1 1).continuousOn.mul (ct p.cA ht)).sub
      ((continuousOn_const.mul ((polar_test_weight_bounds k).1 2).continuousOn).mul (ct p.cH ht)))
    intro x hx
    obtain ⟨_,rad,ax⟩:=stress t ht x hx
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos pb]
    exact add_le_add (mul_le_mul (weight x hx 1) rad (abs_nonneg _) pW.le)
      (mul_le_mul (mul_le_mul_of_nonneg_left (weight x hx 2) pb.le) ax (abs_nonneg _) (mul_nonneg pb.le pW.le))
  have avg:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=a+T) (f:=fun t=>polarBoxIntegral l h (F t))
    (C:=(W*X+b*W*Z)*(h-l)) (by intro t ht;rw [uIoc_of_le ang] at ht;exact slice t (Ioc_subset_Icc_self ht))
  rw [Real.norm_eq_abs,add_sub_cancel_left,abs_of_pos time] at avg
  rw [polarPressureMean,abs_div,abs_of_pos time,div_le_iff₀ time,polar_pressure_weak_identity ord time k p]
  apply (abs_add_le ..).trans
  exact (add_le_add jump avg).trans_eq (by field_simp;ring)

/-- With transverse stress of order u^(2α) and axial shear of order u^α, one constant
works for every starting angle, angular length, annulus scale and pressure prism.
The conclusion is the absolute value of a signed average. -/
theorem signed_polar_pressure_rate {l h α M : ℝ} (ord : l≤h) (pa : 0<α) (pM : 0<M)
    (k : PolarTubeTest l h) :
    ∃ C>0,∀ (a T b : ℝ) (p : PolarPressurePrism l h a T b),0<T → 0<b →
      (∀ t∈Icc a (a+T),∀ x∈Icc 1 2 ×ˢ Icc l h,
        |p.angular (t,x)|≤M*(b*x.1)^(2*α) ∧ |p.radial (t,x)|≤M*(b*x.1)^(2*α) ∧ |p.axial (t,x)|≤M*(b*x.1)^α) →
      |polarPressureMean k p|≤C*((1+T⁻¹)*b^(2*α)+b^(1+α)) := by
  obtain ⟨W,pW,weight⟩:=(polar_test_weight_bounds k).2
  let X:=M*(2:ℝ)^(2*α)
  let Z:=M*(2:ℝ)^α
  let s:=W*(h-l)
  have ps : 0≤s:=mul_nonneg pW.le (sub_nonneg.mpr ord)
  have pX : 0<X:=mul_pos pM (Real.rpow_pos_of_pos (by norm_num) _)
  have pZ : 0<Z:=mul_pos pM (Real.rpow_pos_of_pos (by norm_num) _)
  let C:=max 1 (max (2*s*X) (s*Z))
  refine ⟨C,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro a T b p time pb stress
  have pow (r β : ℝ) (hr : r∈Icc 1 2) (pp : 0≤β) : M*(b*r)^β≤(M*2^β)*b^β:=by
    rw [mul_assoc,←Real.mul_rpow (by norm_num : (0:ℝ)≤2) pb.le]
    apply mul_le_mul_of_nonneg_left _ pM.le
    apply Real.rpow_le_rpow (mul_nonneg pb.le (by linarith [hr.1])) _ pp
    nlinarith [mul_le_mul_of_nonneg_left hr.2 pb.le]
  have bounds:=polar_pressure_envelope ord time pb k p pW (X:=X*b^(2*α)) (Z:=Z*b^α) weight
    (by intro t ht x hx;obtain ⟨j,r,z⟩:=stress t ht x hx
        exact ⟨j.trans (pow _ _ hx.1 (by positivity)),r.trans (pow _ _ hx.1 (by positivity)),z.trans (pow _ _ hx.1 pa.le)⟩)
  have c1 : 2*s*X≤C:=(le_max_left ..).trans (le_max_right ..)
  have c2 : s*Z≤C:=(le_max_right ..).trans (le_max_right ..)
  have bb : b^(1+α)=b*b^α:=by rw [Real.rpow_add pb,Real.rpow_one]
  have fac : 1+2/T≤2*(1+T⁻¹):=by rw [div_eq_mul_inv];linarith
  refine bounds.trans ?_
  change s*((1+2/T)*(X*b^(2*α))+b*(Z*b^α))≤_
  rw [bb]
  calc
    _ = (s*X*b^(2*α))*(1+2/T)+(s*Z)*(b*b^α):=by ring
    _ ≤ (s*X*b^(2*α))*(2*(1+T⁻¹))+C*(b*b^α):=add_le_add (mul_le_mul_of_nonneg_left fac (by positivity)) (mul_le_mul_of_nonneg_right c2 (by positivity))
    _ = (2*s*X)*((1+T⁻¹)*b^(2*α))+C*(b*b^α):=by ring
    _ ≤ C*((1+T⁻¹)*b^(2*α))+C*(b*b^α):=add_le_add_right (mul_le_mul_of_nonneg_right c1 (by positivity)) _
    _ = _:=by ring

end
end Ericksen.Plane.Dilation
