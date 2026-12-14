import Ericksen.PolarPressureLaplacianBounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Cartesian Phase Frame Matrix

/-- The interpolation data immediately following equation (1) of §I.6.1. -/
def poleInterpolationData (d h : V) (i : Fin 3) : ℝ := (poleSpectrumDerivative d i * h i)^2

/-- At a simple spectrum, the two Lagrange coefficient sums of the specified
readings are minus twice the corresponding diagonal twist sources. -/
theorem pole_lagrange_source_sums (d h : V) (inj : Function.Injective d) :
    (∑ i, poleInterpolationData d h i / poleSpectrumDerivative d i) = -2*poleTwistSource d 1 h ∧
    (∑ i, d i*poleInterpolationData d h i / poleSpectrumDerivative d i) = -2*poleTwistSource d d h := by
  have nz (i) : poleSpectrumDerivative d i ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> apply inj.ne <;> fin_cases i <;> decide
  have eq (w : V) (i : Fin 3) : w i*poleInterpolationData d h i / poleSpectrumDerivative d i =
      w i*poleSpectrumDerivative d i*(h i)^2 := by unfold poleInterpolationData; field_simp [nz i]; ring
  constructor
  · simp only [poleTwistSource,Pi.one_apply,one_mul]
    rw [show (∑ i,poleInterpolationData d h i / poleSpectrumDerivative d i) =
        ∑ i,poleSpectrumDerivative d i*(h i)^2 from Finset.sum_congr rfl fun i _ => by simpa using eq 1 i]; ring
  · simp only [poleTwistSource,eq]; ring

/-- The displayed pairwise difference after equation (1) holds for the local
physical pressure potentials and the helicities of the marked material directors. -/
theorem physical_pressure_pairwise_interpolation {d : V} (pos : ∀ i, 0 < d i) (inj : Function.Injective d)
    (f : BasedFrame d) (pm pp : V → ℝ)
    (minus : pressureBalances (fun x => (pullMetric (placed f.chart) x).adjugate) pm f.chart.base.coords)
    (plus : pressureBalances (spatialB f.chart) pp f.point) (i : Fin 3) :
    let h := fun s => directorHelicity (poleDirector f s) f.chart.base.coords
    let j := Spectrum.nextIndex i
    let k := Spectrum.lastIndex i
    poleInterpolationData d h i-poleInterpolationData d h j =
      2*(d i-d j)*(d k*shearLaplacian pm f.chart.base.coords-shearLaplacian pp f.point) := by
  intro h j k
  obtain ⟨hm,hp⟩ := physical_paired_twist_pressure_sources pos inj f pm pp minus plus
  rw [hm,hp]
  change poleInterpolationData d h i - poleInterpolationData d h j =
    2*(d i-d j)*(d k*poleTwistSource d 1 h - poleTwistSource d d h)
  dsimp only [j,k]
  fin_cases i <;> simp [poleInterpolationData,poleSpectrumDerivative,poleTwistSource,
    Fin.sum_univ_three,Spectrum.nextIndex,Spectrum.lastIndex] <;> ring

end
end Ericksen.Plane.Dilation
