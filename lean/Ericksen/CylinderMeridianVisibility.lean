import Ericksen.CylinderInvisibleFirstJet

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- At nonzero calibrated coefficient, the joint kernel of the five readings
is preserved by both stationary meridian operators. -/
theorem nonzero_phase_kernel_invariant {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (phase : angularResponseFactor a b h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (u : idealTangent (actualLocus d G H k l) o) (zero : observedDifferential d G H k l o u=0)
    (n : Fin 2) (fixed : stateField d G n o=0) :
    observedDifferential d G H k l o (physicalOperator pos inj G H k l o n fixed u)=0 := by
  fin_cases n
  · have h := mixed_observed_radial pos inj mem block mix rf zf u
    change observedDifferential d G H k l o _=responseGenerator _ (observedDifferential d G H k l o u) at h
    rw [zero] at h; exact h.trans (by simp [responseGenerator])
  · have h := nonzero_phase_axial_action pos inj mem block mix phase rf zf u
    change observedDifferential d G H k l o _=![observedDifferential d G H k l o u 1,0,0,0,0] at h
    rw [zero] at h; exact h.trans (by funext i; fin_cases i <;> rfl)

/-- With nonzero calibrated coefficient, an invisible tangent vector annihilates
every ordered meridian derivative of each physical strain entry, of arbitrary finite order. -/
theorem invisible_meridian_words {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (phase : angularResponseFactor a b h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (i j : Fin 3) (w : List (Fin 2)) (u : idealTangent (actualLocus d G H k l) o)
    (zero : observedDifferential d G H k l o u=0) : fderiv ℝ (stateJet d G (stateStrain d G i j) w) o u.val=0 := by
  induction w generalizing u with
  | nil =>
    exact congrArg (fun N : Mat => N i j) (physical_block_value_kernel pos inj mem u.property block mix
      (congrFun zero 0) (congrFun zero 2) (congrFun zero 3))
  | cons n w ih =>
    have fixed : stateField d G n o=0 := by fin_cases n <;> assumption
    have af : AnalyticAt ℝ (stateJet d G (stateStrain d G i j) w) o := state_jet_analytic d G (scalar_poly_analytic (strainPoly d G i j) o) w
    change fderiv ℝ (lieReading (stateJet d G (stateStrain d G i j) w) (stateField d G n)) o u.val=0
    rw [fixed_lie_derivative af (state_field_analytic d G n o).differentiableAt fixed]
    exact ih _ (nonzero_phase_kernel_invariant pos inj mem block mix phase rf zf u zero n fixed)

/-- Residual detection after first-order strain has been eliminated. Only
orders two and three of a physical tangent jet can obstruct this test. -/
def higherJetVisibility (d : V) (G H k l : ℝ) (o : AugmentedIndex → ℝ) : Prop :=
  ∀ w∈LinearMap.range (tangentStrainJet d G H k l o), w.1.1=0 →
    (∀ row,fderiv ℝ (pressureJetRow G row) (readCartesianState d G o) w=0) → w=0

/-- The previous checkpoint's exact shear-and-detection obligation is
equivalent to detection above order one, for all calibrated phase coefficients. -/
theorem higher_visibility_iff_mixed_tests {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) :
    higherJetVisibility d G H k l o ↔ remainingMixedTests d G H k l o := by
  constructor
  · intro detect
    exact ⟨fun w hw _ rows z => detect w hw (invisible_first_cartesian_jet pos inj mem block mix rf zf hw z) rows,
      mixed_fourth_radial_residual pos inj mem block mix rf zf 0⟩
  · intro tests w hw first rows
    apply tests.1 w hw (congrArg Prod.fst first) rows
    funext i
    exact congrArg (fun j : StrainOne => (![j.1 1 1,j.2 2 1 1,j.1 1 2,j.1 0 2,j.2 0 0 2] : Modes) i) first |>.trans (by fin_cases i <;> rfl)

/-- Under visibility only at orders two and three, axial square-zero holds on
the entire tangent, including the case of zero calibrated phase coefficient. -/
theorem higher_visibility_square_zero {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (detect : higherJetVisibility d G H k l o) :
    let B := physicalOperator pos inj G H k l o 1 zf
    ∀ u,B (B u)=0 := by
  let K := angularResponseFactor a b h
  obtain ⟨vis,act⟩ := (mixed_tests_reduction pos inj mem block mix rf zf).1
    ((higher_visibility_iff_mixed_tests pos inj mem block mix rf zf).1 detect)
  have diag (i : Fin 3) : 0<mixedStrainBlock a b h c i i := by rw [←block]; exact physical_strain_diagonal_pos pos inj mem i
  have full := finite_tests_tangent_modes pos inj G H k l a b c h K (diag 1).ne' (diag 2).ne' o rf zf
    ((cartesian_visibility_iff pos inj mem).2 vis) (fun u => (cartesian_response_iff pos inj G H k l K o rf u).2 (act u))
  exact fun u => (full u).1

end
end Ericksen.Plane.CylinderModes
