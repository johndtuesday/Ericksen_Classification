import Ericksen.PolarJetOrders

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes

private theorem sum_labels (v : V) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∑ s,v s = v i+v j+v k := by
  rw [Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | contradiction | (simp only [Fin.isValue,Fin.reduceFinMk] <;> ring)

/-- Elimination of any reference label gives the two spectral gaps in every
entry of the physical inverse stress, locally on the chart. -/
theorem pole_gap_dyad_germ {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∀ᶠ y in 𝓝 f.chart.base.coords, ∀ a b,
      let A := fun s => poleDirector f s y
      poleInverseStress f y a b = (d k)⁻¹*(1:Mat) a b +
        (((d i)⁻¹-(d k)⁻¹)*(A i a*A i b) + ((d j)⁻¹-(d k)⁻¹)*(A j a*A j b)) := by
  filter_upwards [pole_inverse_dyad_germ f pos inj,pole_complete_dyad_germ f pos inj] with y inv full a b A
  have I := full a b
  rw [sum_labels _ i j k ij ik jk] at I
  rw [poleInverseStress,inv,sum_labels _ i j k ij ik jk,←I]
  dsimp only [A]; ring

/-- Each mixed entry of the residual is a sum of two director products, with
one tilt factor per product. The formula applies to both matrix orientations. -/
theorem pole_mixed_residual_germ {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (a : Fin 2) :
    ∀ᶠ y in 𝓝 f.chart.base.coords,
      let A := fun s => poleDirector f s y
      let v := ((d i)⁻¹-(d k)⁻¹)*(A i a.castSucc*A i 2) + ((d j)⁻¹-(d k)⁻¹)*(A j a.castSucc*A j 2)
      poleAngleRemainder f i j k y a.castSucc 2 = v ∧ poleAngleRemainder f i j k y 2 a.castSucc = v := by
  filter_upwards [pole_gap_dyad_germ pos inj f i j k ij ik jk] with y eq
  fin_cases a <;> simp [poleAngleRemainder,planarAngleStress,eq,one_apply,mul_comm]

/-- The axial diagonal differs from the aligned reciprocal stretch by two
squared transverse axial components. This residual is quadratic in tilt. -/
theorem pole_axial_residual_germ {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∀ᶠ y in 𝓝 f.chart.base.coords,
      poleAngleRemainder f i j k y 2 2 =
        ((d j)⁻¹-(d i)⁻¹)*(poleDirector f j y 2)^2 + ((d k)⁻¹-(d i)⁻¹)*(poleDirector f k y 2)^2 := by
  filter_upwards [pole_gap_dyad_germ pos inj f j k i jk ij.symm ik.symm] with y eq
  simp [poleAngleRemainder,planarAngleStress,eq,one_apply,pow_two]

end
end Ericksen.Plane.Dilation
