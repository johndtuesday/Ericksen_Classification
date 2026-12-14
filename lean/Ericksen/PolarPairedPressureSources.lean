import Ericksen.PolarCofactorJet
import Ericksen.PolarHelicityHessian

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes

/-- Only complementary mixed Hessian entries survive the trace contraction.
All bending terms with a repeated label disappear before averaging. -/
theorem pole_complementary_contraction {d : V} (f : BasedFrame d) (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) (w : V) :
    (∑ a, ∑ i, ∑ j, w a * (stretchHessian f i j a * stretchHessian f j i a)) =
      poleMixedSource w (physicalMixedEntries f) := by
  have rep (i k) : stretchHessian f i i k = 0 :=
    (stretch_hessian_symmetric f i i k).trans (pole_hessian_repeated f pos inj i k)
  simp only [poleMixedSource, physicalMixedEntries, Fin.sum_univ_three, Spectrum.nextIndex, Spectrum.lastIndex,
    pole_hessian_repeated f pos inj, rep, zero_mul, mul_zero, zero_add, add_zero]
  simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  simp only [stretch_hessian_symmetric f _ 2 1, stretch_hessian_symmetric f _ 2 0,
    stretch_hessian_symmetric f _ 1 0]
  ring

/-- The two pressure quadratics in adjugate derivatives reduce in physical
principal frames to the unit-weighted and stretch-weighted mixed sources. -/
theorem pole_paired_cofactor_mixed {d : V} (f : BasedFrame d) (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) :
    cofactorPressureSource (placed f.chart) f.chart.base.coords = poleMixedSource 1 (physicalMixedEntries f) ∧
    cofactorPressureSource (inverseCoord f.chart) f.point = poleMixedSource d (physicalMixedEntries f) := by
  let x := f.chart.base.coords
  let D := fun i => poleDirector f i x
  let A := fderiv ℝ (placed f.chart) x
  let B := fun i => A (D i)
  let H := stretchHessian f
  have nz (i) := (pos i).ne'
  have grams := marked_director_grams f pos inj
  have u : gram D (fun _ => 1) := grams.1
  have v : gram B d := grams.2
  have one (i a j : Fin 3) (h₁ : i ≠ j) (h₂ : i ≠ a) (h₃ : j ≠ a) : d i * d j * d a = 1 := by
    have vol := based_pressure_volume f
    rw [Fin.prod_univ_three] at vol
    fin_cases i <;> fin_cases a <;> fin_cases j <;> first | contradiction | (simp only [Fin.reduceFinMk, Fin.isValue]; linear_combination vol)
  have zeroRepeat (a i j : Fin 3) (h : i = j ∨ i = a ∨ j = a) : H i j a * H j i a = 0 := by
    have rep (s t) : H s s t = 0 := (stretch_hessian_symmetric f s s t).trans (pole_hessian_repeated f pos inj s t)
    rcases h with e | e | e <;> subst_vars <;> simp only [H, rep, pole_hessian_repeated f pos inj, zero_mul, mul_zero]
  have weights (a i j : Fin 3) :
      (-H i j a / d i * (-H j i a / d j)) / d a = H i j a * H j i a ∧
      H i j a * H j i a / d j / d i = d a * (H i j a * H j i a) := by
    by_cases repeats : i = j ∨ i = a ∨ j = a
    · have z := zeroRepeat a i j repeats
      rcases mul_eq_zero.mp z with z | z <;> simp [z]
    · push_neg at repeats
      have vol := one i a j repeats.1 repeats.2.1 repeats.2.2
      constructor
      · field_simp [nz]; linear_combination -(H i j a * H j i a) * vol
      · field_simp [nz]; linear_combination -(H i j a * H j i a) * vol
  constructor
  · rw [←pole_complementary_contraction f pos inj]
    unfold cofactorPressureSource
    rw [column_trace_in_frames _ _ D B _ _ u v (by simp) nz]
    simp only [div_one, Finset.sum_div, Pi.one_apply, one_mul]
    apply Finset.sum_congr rfl;intro a _
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    change _ = H i j a * H j i a
    rw [show matrixJetReading _ x (D i) (B a) (D j) = _ from pole_material_cofactor_reading f pos inj i a j,
        show matrixJetReading _ x (D j) (B a) (D i) = _ from pole_material_cofactor_reading f pos inj j a i]
    exact (weights a i j).1
  · rw [←pole_complementary_contraction f pos inj]
    unfold cofactorPressureSource
    rw [column_trace_in_frames _ _ B D _ _ v u nz (by simp)]
    simp only [div_one, Finset.sum_div]
    apply Finset.sum_congr rfl;intro a _
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    rw [show matrixJetReading _ f.point (B i) (D a) (B j) = _ from pole_spatial_cofactor_reading f i a j,
        show matrixJetReading _ f.point (B j) (D a) (B i) = _ from pole_spatial_cofactor_reading f j a i]
    exact (weights a i j).2

/-- Equation (1) of §I.6.1 for both actual pressures. Each Laplacian is
taken at its own body's mark. Both right sides use the same measured
material helicities. The pressure witnesses need only satisfy their
respective local equilibrium laws. -/
theorem physical_paired_twist_pressure_sources {d : V} (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) (f : BasedFrame d) (pMinus pPlus : V → ℝ)
    (minus : pressureBalances (fun x => (pullMetric (placed f.chart) x).adjugate) pMinus f.chart.base.coords)
    (plus : pressureBalances (spatialB f.chart) pPlus f.point) :
    let h := fun j => directorHelicity (poleDirector f j) f.chart.base.coords
    shearLaplacian pMinus f.chart.base.coords = poleTwistSource d 1 h ∧
    shearLaplacian pPlus f.point = poleTwistSource d d h := by
  have lap := paired_physical_cofactor_pressures f.chart f.inc.1 pMinus pPlus minus plus
  have mixed := pole_paired_cofactor_mixed f pos inj
  have diag := pole_physical_mixed_diagonal f pos inj
  exact ⟨lap.1.trans (mixed.1.trans diag.1), lap.2.trans (mixed.2.trans diag.2)⟩

end
end Ericksen.Plane.Dilation
