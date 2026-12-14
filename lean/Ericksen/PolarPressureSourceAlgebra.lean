import Ericksen.MarkedPolarPressureTrace

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- The fixed-spectrum coefficient P'(d_i) in the two local pressure sources. -/
def poleSpectrumDerivative (d : V) (i : Fin 3) :=
  (d i-d (Spectrum.nextIndex i))*(d i-d (Spectrum.lastIndex i))

/-- Twist expressed in weighted mixed Hessian entries x_i = l_i m_i. -/
def poleMixedTwist (d x : V) (i : Fin 3) :=
  (x i+x (Spectrum.nextIndex i))/(d i-d (Spectrum.nextIndex i))-
  (x i+x (Spectrum.lastIndex i))/(d i-d (Spectrum.lastIndex i))

/-- The cyclic quadratic source before diagonalization. The reverse law
has weights one; the forward law has weights d. -/
def poleMixedSource (w x : V) : ℝ :=
  2*∑ i,w i*x (Spectrum.nextIndex i)*x (Spectrum.lastIndex i)

/-- The polynomial G_i=P'(d_i)h_i avoids the spectral denominators. -/
def poleTwistNumerator (d x : V) (i : Fin 3) : ℝ :=
  (d i-d (Spectrum.lastIndex i))*(x i+x (Spectrum.nextIndex i))-
  (d i-d (Spectrum.nextIndex i))*(x i+x (Spectrum.lastIndex i))

/-- Clearing the two nonzero gaps gives the displayed twist numerator. -/
theorem pole_clear_mixed_twist (d x : V) (inj : Function.Injective d) (i : Fin 3) :
    poleSpectrumDerivative d i*poleMixedTwist d x i=poleTwistNumerator d x i := by
  have ne₁ : d i-d (Spectrum.nextIndex i)≠0:=sub_ne_zero.mpr (inj.ne (by fin_cases i <;> decide))
  have ne₂ : d i-d (Spectrum.lastIndex i)≠0:=sub_ne_zero.mpr (inj.ne (by fin_cases i <;> decide))
  unfold poleSpectrumDerivative poleMixedTwist poleTwistNumerator
  field_simp [ne₁,ne₂];ring

/-- Pairwise differences of the squared numerators are the differences of
a single quadratic polynomial in d_i, with coefficients fixed by both sources. -/
theorem pole_source_pairwise_differences (d x : V) (i : Fin 3) :
    let j:=Spectrum.nextIndex i;let k:=Spectrum.lastIndex i
    (poleTwistNumerator d x i)^2-(poleTwistNumerator d x j)^2=
      2*(d i-d j)*(d k*poleMixedSource 1 x-poleMixedSource d x) := by
  fin_cases i <;> simp [poleTwistNumerator,poleMixedSource,Spectrum.nextIndex,Spectrum.lastIndex,Fin.sum_univ_three] <;> ring

/-- At every simple spectrum the two cyclic mixed quadratics are exactly
diagonal in the squared twists. These are algebraic identities for arbitrary
weighted mixed entries, independent of their geometric realization. -/
theorem pole_pressure_source_diagonal (d x : V) (inj : Function.Injective d) :
    poleMixedSource 1 x= -(∑ i,poleSpectrumDerivative d i*(poleMixedTwist d x i)^2)/2 ∧
    poleMixedSource d x= -(∑ i,d i*poleSpectrumDerivative d i*(poleMixedTwist d x i)^2)/2 := by
  have h01 : d 0-d 1≠0:=sub_ne_zero.mpr (inj.ne (by decide))
  have h12 : d 1-d 2≠0:=sub_ne_zero.mpr (inj.ne (by decide))
  have h20 : d 2-d 0≠0:=sub_ne_zero.mpr (inj.ne (by decide))
  have h10 : d 1-d 0≠0:=sub_ne_zero.mpr (inj.ne (by decide))
  have h21 : d 2-d 1≠0:=sub_ne_zero.mpr (inj.ne (by decide))
  have h02 : d 0-d 2≠0:=sub_ne_zero.mpr (inj.ne (by decide))
  constructor <;> simp [poleMixedSource,poleSpectrumDerivative,poleMixedTwist,Spectrum.nextIndex,Spectrum.lastIndex,
    Fin.sum_univ_three] <;> field_simp [h01,h12,h20,h10,h21,h02] <;> ring

end
end Ericksen.Plane.Dilation
