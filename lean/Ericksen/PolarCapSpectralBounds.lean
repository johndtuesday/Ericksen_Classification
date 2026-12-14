import Ericksen.PolarSpectralPhaseIdentity
import Ericksen.PolarProjectorGap

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- On the quarter-angle cap the chosen pole has the same height sign, and
cylindrical radius is no larger than angular distance. -/
theorem pole_short_cap_coordinates {e : ℝ} (pole : e=0 ∨ e=Real.pi) (z : shellStrip)
    (small : |z.val.1-e|≤1/4) :
    0<Real.cos e*Real.cos z.val.1 ∧ Real.sin z.val.1≤|z.val.1-e| := by
  let t:=|z.val.1-e|
  have trig : Real.sin t=Real.sin z.val.1 ∧ Real.cos t=Real.cos e*Real.cos z.val.1:=by
    rcases pole with rfl|rfl
    · simp [t,abs_of_pos z.property.1.1]
    · simp [t,abs_of_neg (sub_neg.mpr z.property.1.2),neg_sub,Real.sin_pi_sub,Real.cos_pi_sub]
  rw [←trig.1,←trig.2]
  exact ⟨Real.cos_pos_of_mem_Ioo ⟨by dsimp [t];linarith [abs_nonneg (z.val.1-e),Real.pi_pos],by linarith [Real.pi_gt_three]⟩,
    Real.sin_le (abs_nonneg _)⟩

/-- At either signed height the half-radius cap has absolute height at least one half. -/
theorem pole_half_cap_height (z : shellStrip) (small : Real.sin z.val.1≤1/2) : 1/2≤|Real.cos z.val.1| := by
  have p:=Real.sin_pos_of_pos_of_lt_pi z.property.1.1 z.property.1.2
  nlinarith only [Real.sin_sq_add_cos_sq z.val.1,sq_abs (Real.cos z.val.1),abs_nonneg (Real.cos z.val.1),
    (sq_le_sq₀ p.le (by norm_num : 0≤(1/2:ℝ))).mpr small]

/-- The full Cartesian covector bounds its evaluation on any vector whose
coordinate entries are bounded by one. The norm is measured in this ruler. -/
theorem pole_form_unit_reading (L : V→L[ℝ]ℝ) (v : V) (size : ∀ j,|v j|≤1) :
    |L v|≤3*Real.sqrt ((L (basisVector 0))^2+(L (basisVector 1))^2+(L (basisVector 2))^2) := by
  let Q:=(L (basisVector 0))^2+(L (basisVector 1))^2+(L (basisVector 2))^2
  have b (j : Fin 3) : |L (basisVector j)|≤Real.sqrt Q:=by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt (by dsimp [Q];positivity)]
    fin_cases j <;> dsimp [Q] <;> nlinarith only [sq_nonneg (L (basisVector 0)),sq_nonneg (L (basisVector 1)),sq_nonneg (L (basisVector 2))]
  calc
    |L v|=|∑ j,v j*L (basisVector j)|:=by conv_lhs => rw [←basis_sum v,map_sum];simp
    _ ≤ ∑ j,|v j*L (basisVector j)|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3,Real.sqrt Q:=Finset.sum_le_sum fun j _=>by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (size j)).trans (b j)
    _ = _:=by simp [Q]

/-- On the physical half-cap every director has spectral residual bounded
by one constant times radius. The actual director signs can vary freely. -/
theorem pole_cap_spectral_residuals {d c q U spinRate S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) {e : ℝ}
    (E : PoleVerifiedPhaseBounds g e) :
    ∃ B : ℝ,0≤B ∧ ∀ z : poleSide e,poleSideRadius z≤1/2 → ∀ j : Fin 3,
      let f:=g.frame (poleUnitLabel z.val)
      let a:=materialColumns f f.point j
      |d j-poleShellRatio g z.val| * |dot (poleShellSpeeds g z.val).1 a|≤B*poleSideRadius z := by
  obtain ⟨K,pK,energy⟩:=pole_shell_target_energy_bound pos g H
  obtain ⟨C,pC,rate,_⟩:=E.transverse
  obtain ⟨_,_,b⟩:=E.shell.bounded
  let T:=Real.sqrt (5+4*spinRate^2)
  refine ⟨K*(3*(T*C)),by dsimp [T];positivity,?_⟩
  intro z small j f a
  have point:=pole_shell_linear_values g e (fun w=>b w.val) rate z
  have cap:=(pole_full_shell_bound pos g H.source H.target H.ort H.det H.spin H.physical z.val small).trans
    (mul_le_mul_of_nonneg_left point (Real.sqrt_nonneg _))
  have form:=pole_form_unit_reading (poleDevelopedForm g (poleUnitLabel z.val)) a
    (fun k=>pole_ruler_entry_le_one (marked_director_grams f pos inj).1 j k)
  have reading : |poleDevelopedForm g (poleUnitLabel z.val) a|≤3*(T*(C*poleSideRadius z)):=
    form.trans (mul_le_mul_of_nonneg_left cap (by norm_num))
  rw [←abs_mul,pole_shell_spectral_residual pos inj g H _ (abs_pos.mp ((by norm_num : (0:ℝ)<1/2).trans_le (pole_half_cap_height _ small))) j,abs_mul]
  exact (mul_le_mul (energy _) reading (abs_nonneg _) pK).trans_eq (by ring)

end
end Ericksen.Plane.Dilation
