import Ericksen.PolarQuadraticShellRatio

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- Entrywise distance from the constant axial projector, for the selected
physical stress on every sheet of the chosen cap. -/
def PoleAxisProjectorRate {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (e : ℝ) (i : Fin 3) (s C : ℝ) : Prop :=
  ∀ z : poleSide e,poleSideRadius z≤s →
    let y:=poleUnitLabel z.val
    let A:=materialProjectorStress d (placed (g.frame y).chart) i (tubeLogPosition y)
    ∀ a b : Fin 3,|A a b-basisVector 2 a*basisVector 2 b|≤C*poleSideRadius z

/-- The separate blocks imply the full linear estimate without enlarging
the bound when the cap radius is at most one. -/
theorem pole_blocks_axis_rate {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) {e i s C}
    (pC : 0≤C) (H : PoleProjectorBlocks g e i s C) : PoleAxisProjectorRate g e i s C := by
  intro z hz y A a b
  obtain ⟨tr,ax,mix⟩:=H z hz
  have pr : 0≤poleSideRadius z:=(Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2).le
  have step : C*(poleSideRadius z)^2≤C*poleSideRadius z:=mul_le_mul_of_nonneg_left
    (by rw [pow_two];exact mul_le_of_le_one_right pr (Real.sin_le_one _)) pC
  have h (j k : Fin 2):=(tr j k).trans step
  fin_cases a <;> fin_cases b <;> simp [basisVector] <;>
    first | exact h 0 0 | exact h 0 1 | exact h 1 0 | exact h 1 1 |
            exact (mix 0).1 | exact (mix 0).2 | exact (mix 1).1 | exact (mix 1).2 | exact ax.trans step

/-- One principal label and one cap work for the full axial distance,
the sharper blocks, and the quadratic squared-speed quotient defect. -/
theorem pole_developed_axial_projector_rate {d c q U spinRate S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    {e : ℝ} (pole : e=0 ∨ e=Real.pi) (E : PoleVerifiedPhaseBounds g e) :
    ∃ i s δ B,PoleIsolatedLabel g e i s δ B ∧ ∃ C : ℝ,0≤C ∧ PoleProjectorBlocks g e i s C ∧
      PoleAxisProjectorRate g e i s C ∧ ∃ K : ℝ,0≤K ∧ ∀ z : poleSide e,poleSideRadius z≤s →
        |poleShellRatio g z.val-d i|≤K*(poleSideRadius z)^2 := by
  obtain ⟨i,s,δ,B,label⟩:=pole_fixed_cap_label pos inj g H pole E
  obtain ⟨C,pC,blocks⟩:=pole_selected_projector_blocks pos inj g H label
  exact ⟨i,s,δ,B,label,C,pC,blocks,pole_blocks_axis_rate g pC blocks,pole_selected_ratio_quadratic pos inj g H label⟩

end
end Ericksen.Plane.Dilation
