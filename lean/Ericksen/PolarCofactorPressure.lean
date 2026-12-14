import Ericksen.PolarSolenoidalGram
import Ericksen.MarkedPolarTwistControl

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Frame Phase Matrix

/-- The Cartesian quadratic built from the derivatives of the adjugate
Jacobian of the specified map, in the domain coordinates of that map. -/
def cofactorPressureSource (F : V → V) (x : V) : ℝ :=
  columnTraceSquares (fun z => (chartJac F z).adjugate) x

/-- Every adjugate entry of a C³ placement is C² at the point, including
points where its derivative is singular. -/
theorem cofactor_entry_two {F : V → V} {x : V} (h : ContDiffAt ℝ 3 F x) (i a : Fin 3) :
    ContDiffAt ℝ 2 (fun z => (chartJac F z).adjugate i a) x := by
  have reg (s t : Fin 3) : ContDiffAt ℝ 2 (fun z => chartJac F z s t) x :=
    ((contDiffAt_pi.mp h s).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  fin_cases i <;> fin_cases a <;>
    simp only [adjugate_fin_three, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons] <;>
    repeat first | apply ContDiffAt.add | apply ContDiffAt.sub | apply ContDiffAt.neg | apply ContDiffAt.mul | exact reg _ _

/-- On a C³ map germ the pressure law for the adjugate pullback metric
gives an exact quadratic in derivatives of the adjugate Jacobian. -/
theorem pressure_laplacian_cofactor (F : V → V) (p : V → ℝ) {x : V}
    (reg : ContDiffAt ℝ 3 F x) (bal : pressureBalances (fun z => (pullMetric F z).adjugate) p x) :
    shearLaplacian p x = cofactorPressureSource F x := by
  have nearReg := reg.eventually (by norm_num)
  apply solenoidal_gram_pressure _ p
  · exact nearReg.mono fun _ h i a => cofactor_entry_two h i a
  · exact nearReg.mono fun _ h a => cofactor_div_zero (h.of_le (by decide)) a
  · simpa only [pullMetric, adjugate_mul_distrib, ← adjugate_transpose] using bal

/-- For an actual isochoric chart the two pressure Laplacians are quadratic
in derivatives of the forward and inverse adjugates, respectively. Each
pressure is differentiated in the Cartesian coordinates of its own body. -/
theorem paired_physical_cofactor_pressures (c : Chart) (iso : isochoric c) (pMinus pPlus : V → ℝ)
    (minus : pressureBalances (fun x => (pullMetric (placed c) x).adjugate) pMinus c.base.coords)
    (plus : pressureBalances (spatialB c) pPlus (placed c c.base.coords)) :
    shearLaplacian pMinus c.base.coords = cofactorPressureSource (placed c) c.base.coords ∧
    shearLaplacian pPlus (placed c c.base.coords) = cofactorPressureSource (inverseCoord c) (placed c c.base.coords) := by
  have ht := c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)
  have eq : (fun y => (pullMetric (inverseCoord c) y).adjugate) =ᶠ[𝓝 (placed c c.base.coords)] spatialB c := by
    filter_upwards [ht, inverse_strain_germ c iso] with y hy h
    have dy : DifferentiableAt ℝ (inverseCoord c) y :=
      (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by simp)
    change (pullMetric (inverseCoord c) y).adjugate = spatialB c y
    rw [pullMetric, adjugate_mul_distrib, ← adjugate_transpose, chartJac_eq dy]
    exact h.2
  exact ⟨pressure_laplacian_cofactor _ _ ((c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide)) minus,
    pressure_laplacian_cofactor _ _ ((c.smoothInverse.contDiffAt ht).of_le (by decide)) (pressure_of_stress_germ eq plus)⟩

end
end Ericksen.Plane.Dilation
