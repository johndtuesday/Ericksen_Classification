import Ericksen.PolarPressureSourceAlgebra

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- The single pressure-source coefficient separates by fixed spectrum;
the only variable quantities in the diagonal form are the three twists. -/
def poleTwistSource (d w h : V) : ℝ := -(∑ i,w i*poleSpectrumDerivative d i*(h i)^2)/2

/-- For bounded physical helicities the diagonal pressure-source expression
has an explicit bound at the fixed spectrum, valid on every lifted sheet. -/
theorem pole_twist_source_bound (d w h : V) {K : ℝ} (pK : 0≤K) (bd : ∀ i,|h i|≤K) :
    |poleTwistSource d w h|≤(∑ i,|w i*poleSpectrumDerivative d i|)*K^2/2 := by
  unfold poleTwistSource
  rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum;intro i _
  rw [abs_mul,abs_of_nonneg (sq_nonneg (h i))]
  exact mul_le_mul_of_nonneg_left (by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) pK).mpr (bd i)) (abs_nonneg _)

/-- The paper's dimensional mixed entries yield the forward and inverse
quadratic forms with the two reciprocal stretch weights. -/
theorem pole_mixed_source_lengths (l m : V) (prod : l 0*l 1*l 2=1) :
    let d:=fun i=>(l i)^2;let x:=fun i=>l i*m i
    poleMixedSource 1 x=2*∑ i,(l i)⁻¹*m (Spectrum.nextIndex i)*m (Spectrum.lastIndex i) ∧
    poleMixedSource d x=2*∑ i,l i*m (Spectrum.nextIndex i)*m (Spectrum.lastIndex i) := by
  intro d x
  have one (i) : l i*l (Spectrum.nextIndex i)*l (Spectrum.lastIndex i)=1:=by
    fin_cases i <;> dsimp [Spectrum.nextIndex,Spectrum.lastIndex] <;> linear_combination prod
  have nz (i) : l i≠0:=fun h=>by simpa [h] using one i
  have inv (i) : l (Spectrum.nextIndex i)*l (Spectrum.lastIndex i)=(l i)⁻¹:=by
    field_simp [nz i];linear_combination one i
  constructor <;> unfold poleMixedSource <;> congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
  · change 1*(l _*m _)*(l _*m _)=_
    rw [←inv];ring
  · dsimp only [d,x]
    linear_combination (l i*m (Spectrum.nextIndex i)*m (Spectrum.lastIndex i))*(one i)

/-- The interpolation readings in the pairwise identity are P'(d_i)² h_i².
For a fixed sign convention they are the squared polynomial numerators. -/
theorem pole_interpolation_readings (d x : V) (inj : Function.Injective d) (i : Fin 3) :
    let T:=fun j=>(poleSpectrumDerivative d j*poleMixedTwist d x j)^2
    let j:=Spectrum.nextIndex i;let k:=Spectrum.lastIndex i
    T i-T j=2*(d i-d j)*(d k*poleMixedSource 1 x-poleMixedSource d x) := by
  dsimp only
  rw [pole_clear_mixed_twist d x inj,pole_clear_mixed_twist d x inj]
  exact pole_source_pairwise_differences d x i

end
end Ericksen.Plane.Dilation
