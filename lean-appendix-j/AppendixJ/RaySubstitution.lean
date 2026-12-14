import AppendixJ.RayReadings

set_option maxHeartbeats 4300000
namespace Ericksen.AppendixJ

/-- The spatial matrix at a stationary state, including both weights
of derivative coordinates. -/
noncomputable def rayMatrix (x : Fin 17 → ℂ) (k : Fin 3 → ℂ) :
    Matrix (Fin 17) (Fin 3) ℂ := Matrix.of fun i j => k j * jetEuler x i

theorem ray_matrix_col (x : Fin 17 → ℂ) (k : Fin 3 → ℂ) (j : Fin 3) :
    (rayMatrix x k).col j = k j • jetEuler x := rfl

theorem cylinder_selected (m : Fin 3) (a b : ℂ) :
    SelectedDerivatives (cylinderState m a b)
      (rayMatrix (cylinderState m a b) (cylinderRates m a b)) := by
  have wt : cylinderWeight = ![1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3] := by
    funext n
    fin_cases n <;> rfl
  fin_cases m <;> simp [SelectedDerivatives,rayMatrix,jetEuler,wt,cylinderRates,
    cylinder_slots_0,cylinder_slots_1,cylinder_slots_2]

theorem cylinder_annihilation (m : Fin 3) (a b : ℂ) (i j : Fin 3) :
    ∑ n, constantCoeff (cylinderState m a b) i j n * cylinderRates m a b n = 0 := by
  fin_cases m <;> fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three,constantCoeff,
    cylinderRates,cylinder_slots_0,cylinder_slots_1,cylinder_slots_2] <;> ring

/-- Check the six Koszul curvature components on every labeled family
for an arbitrary nonsingular diagonal metric. -/
theorem cylinder_flat (m : Fin 3) (a b : ℂ) {A B C : ℂ} (ha : A ≠ 0)
    (hb : B ≠ 0) (_hc : C ≠ 0) :
    StationaryFlat (cylinderState m a b) (cylinderRates m a b) ![A,B,C] := by
  fin_cases m <;> simp [StationaryFlat,stationaryCurvature,constantCurvature,constantGamma,
    constantCoeff,Fin.sum_univ_three,cylinderRates,cylinder_slots_0,cylinder_slots_1,cylinder_slots_2]
  all_goals
    field_simp [ha,hb]
    ring

/-- In the original spatial equations, the selected readings, Jacobi,
both pressure curls, and both curvature blocks hold on every cylinder. -/
theorem cylinder_spatial_coframe (m : Fin 3) (a b : ℂ) {s u : ℂ} (hs : s ≠ 0) (hu : u ≠ 0) :
    SpatialCoframe s u (cylinderState m a b)
      (rayMatrix (cylinderState m a b) (cylinderRates m a b)) := by
  refine ⟨cylinder_selected m a b,?_,?_,?_,?_⟩
  · intro j
    simp only [ray_matrix_col,stationary_coeff_rate]
    fin_cases m <;> fin_cases j <;> simp [constantJacobi,Fin.sum_univ_three,constantCoeff,
      cylinderRates,cylinder_slots_0,cylinder_slots_1,cylinder_slots_2]
  · intro t i j lt
    simp only [ray_matrix_col,stationary_pressure_rate]
    fin_cases i <;> fin_cases j <;> simp at lt
    all_goals fin_cases m <;> fin_cases t <;> simp [constantForce,constantCurl,Fin.sum_univ_three,
      constantCoeff,cylinderRates,cylinder_slots_0,cylinder_slots_1,cylinder_slots_2] <;> ring
  · exact (stationary_flat_iff _ (ray_matrix_col _ _) _).mpr
      (cylinder_flat m a b one_ne_zero one_ne_zero one_ne_zero)
  · exact (stationary_flat_iff _ (ray_matrix_col _ _) _).mpr
      (cylinder_flat m a b hs one_ne_zero hu)

end Ericksen.AppendixJ
