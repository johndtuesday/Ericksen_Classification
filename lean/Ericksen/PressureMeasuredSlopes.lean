import Ericksen.PressureModeDifferentials

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility Matrix
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    {d : V} {G H k l : ℝ} {o : AugmentedIndex → ℝ} {F : D → AugmentedIndex → ℝ} {v : ℝ → D} {I : Set ℝ}

omit [CompleteSpace D] in
/-- Actual spectrum on the positive part of each captured ray fixes its entire
characteristic pencil at every spectral parameter. -/
theorem pressure_fixed_pencil (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s : CapturedPressureStrip d G H k l o F v I) {w : ℝ} (hw : w∈I) (μ : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),(cylindricalMatrix d G (F (r • v w))-μ • (1:Mat)).det=∏ i,(d i-μ) := by
  filter_upwards [s.actual w hw] with r h
  rw [show cylindricalMatrix d G (F (r • v w))=_ from strain_factor ..,frame_pencil_det _ _ (physical_direction_matrix pos inj h)]

/-- At degree two each actual fixed pressure slope supplies four times the
radial stress coefficient plus the axial derivative of the axial stress mode. -/
theorem pressure_slope_coefficient (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s : CapturedPressureStrip d G H k l o F v I) {w : ℝ} (hw : w∈I) (b : Bool) {a e c : ℝ}
    (j : PressureRadialJet (pressureRay F (v w) (meridianStress d G b 1 0)) a e c) :
    4*c+fderiv ℝ ((meridianStress d G b 1 2) ∘ F) 0 (deriv v w)=0 := by
  have dr := pressure_radial_lie_jet s hw (meridian_stress_analytic ..) j
  have dz := pressure_axial_lie_jet s hw (meridian_stress_analytic d G b 1 2 o)
  have force := pressure_jet_add (pressure_jet_add dr dz) (pressure_jet_mul (pressure_jet_const 2) j)
  have gain := pressure_jet_mul (pressure_jet_const (Real.sqrt G)) force
  have eq := pressure_jet_unique gain (pressure_jet_const (if b then l else k)) (by
    filter_upwards [s.actual w hw] with r h; exact actual_meridian_slopes pos inj h b)
  obtain ⟨_,realized⟩ := (s.actual w hw).exists
  obtain ⟨_,src,_,_,_,ns,_,sg,_⟩ := realized
  have pg : 0<G := sg ▸ lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (src.spin i)))
    (fun h => ns (dotProduct_self_eq_zero.mp h.symm))
  apply (mul_eq_zero.mp (show Real.sqrt G*(4*c+fderiv ℝ (meridianStress d G b 1 2 ∘ F) 0 (deriv v w))=0 by
    linear_combination eq.2.2)).resolve_left (Real.sqrt_pos.mpr pg).ne'

/-- The degree-two radial and degree-one axial entries of the inverse stress
are signed minors of the measured forward strain. -/
theorem pressure_adjugate_entries {C : ℝ → Mat} {m n h δ W V X Y T Z : ℝ}
    (j : PressureGramJet C m n h δ W V X Y T Z) :
    PressureRadialJet (fun r => (C r).adjugate 1 0) (-h*δ) 0 (W*V-δ*T-h*Z) ∧
    ∃ B,PressureRadialJet (fun r => (C r).adjugate 1 2) 0 (h*W-m*V) B := by
  obtain ⟨B,rz⟩ := j.rz; obtain ⟨A,tz⟩ := j.tz
  have sym (r) (i k : Fin 3) : C r k i=C r i k := congrArg (fun M : Mat => M i k) (j.symmetric r)
  constructor
  · convert pressure_jet_sub (pressure_jet_mul rz tz) (pressure_jet_mul j.rt j.zz) using 1
    · funext r; simp [adjugate_fin_three,sym r 0 1,sym r 1 2,sym r 0 2]; ring
    all_goals ring
  · have a := pressure_jet_sub (pressure_jet_mul j.rt rz) (pressure_jet_mul j.rr tz)
    refine ⟨h*B-m*A,?_⟩
    convert a using 1
    · funext r; simp [adjugate_fin_three,sym r 0 1,sym r 1 2,sym r 0 2]; ring
    all_goals ring

/-- Both stress slopes as equations on measured Taylor coefficients. The two
directional rates are obtained by evaluating the strain jet on the actual
axial derivative of the amplitude. -/
theorem pressure_both_stress_slopes (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s : CapturedPressureStrip d G H k l o F v I) {w : ℝ} (hw : w∈I)
    {m n h δ W V X Y T Z W' V' X' Y' T' Z' : ℝ}
    (j : PressureGramJet (fun r => cylindricalMatrix d G (F (r • v w))) m n h δ W V X Y T Z)
    (j' : PressureGramJet (fun r => cylindricalMatrix d G (F (r • deriv v w))) m n h δ W' V' X' Y' T' Z') :
    4*T+V'=0 ∧ 4*(W*V-δ*T-h*Z)+(h*W'-m*V')=0 := by
  obtain ⟨_,tz⟩ := j'.tz
  obtain ⟨_,ordinary⟩ := pressure_ray_jet s (deriv v w) (meridian_stress_analytic d G false 1 2 o)
  have axial := (pressure_jet_unique ordinary tz (Eventually.of_forall fun _ => rfl)).2.1
  have forward : PressureRadialJet (pressureRay F (v w) (meridianStress d G false 1 0)) h 0 T := by
    have eq (r : ℝ) := congrArg (fun M : Mat => M 0 1) (j.symmetric r)
    have same : (fun r => cylindricalMatrix d G (F (r • v w)) 0 1)=(pressureRay F (v w) (meridianStress d G false 1 0)) :=
      funext fun r => (eq r).symm
    exact same ▸ j.rt
  obtain ⟨_,inv⟩ := (pressure_adjugate_entries j').2
  obtain ⟨_,back⟩ := pressure_ray_jet s (deriv v w) (meridian_stress_analytic d G true 1 2 o)
  have inverse := (pressure_jet_unique back inv (Eventually.of_forall fun _ => rfl)).2.1
  exact ⟨axial ▸ pressure_slope_coefficient pos inj s hw false forward,
    inverse ▸ pressure_slope_coefficient pos inj s hw true (pressure_adjugate_entries j).1⟩

end
end Ericksen.Plane.CylinderModes
