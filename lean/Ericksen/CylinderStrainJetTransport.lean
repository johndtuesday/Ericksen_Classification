import Ericksen.CylinderStrainObservables

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Topology Filter Local Phase Frame Cartesian Compatibility

/-- Ordered radial and axial derivatives of any scalar ambient observation. -/
def stateJet (d : V) (G : ℝ) (f : (AugmentedIndex → ℝ) → ℝ) :
    List (Fin 2) → (AugmentedIndex → ℝ) → ℝ
  | [] => f
  | i::w => lieReading (stateJet d G f w) (stateField d G i)

/-- The corresponding ordered r∂r and r∂z derivatives on the physical meridian. -/
def sourceJet (f : P → ℝ) : List (Fin 2) → P → ℝ
  | [] => f
  | i::w => lieReading (sourceJet f w) (meridianInputField i)

/-- Every ordered ambient derivative of an analytic observation is analytic. -/
theorem state_jet_analytic (d : V) (G : ℝ) {f : (AugmentedIndex → ℝ) → ℝ} {x}
    (af : AnalyticAt ℝ f x) (w : List (Fin 2)) : AnalyticAt ℝ (stateJet d G f w) x := by
  induction w with
  | nil => exact af
  | cons i w ih => exact lieReading_analytic ih (state_field_analytic d G i x)

/-- An ordered ambient derivative pulls back to the same physical derivative,
as a neighborhood identity. Only the first-order related-field equations and
local differentiability of the chart are needed, at every length of word. -/
theorem transported_state_jets {d : V} {G : ℝ} (Ξ : P → AugmentedIndex → ℝ) {y : P}
    (patch : ∀ᶠ q in 𝓝 y,DifferentiableAt ℝ Ξ q ∧ ∀ i,
      fderiv ℝ Ξ q (meridianInputField i q)=stateField d G i (Ξ q))
    (f : (AugmentedIndex → ℝ) → ℝ) (af : ∀ x,AnalyticAt ℝ f x) (w : List (Fin 2)) :
    sourceJet (f ∘ Ξ) w =ᶠ[𝓝 y] (stateJet d G f w) ∘ Ξ := by
  induction w with
  | nil => exact Filter.EventuallyEq.rfl
  | cons i w ih =>
    filter_upwards [ih.eventuallyEq_nhds,patch] with q eq data
    change fderiv ℝ (sourceJet (f ∘ Ξ) w) q _=fderiv ℝ (stateJet d G f w) (Ξ q) _
    rw [eq.fderiv_eq,fderiv_comp _ (state_jet_analytic d G (af _) w).differentiableAt data.1,
      ContinuousLinearMap.comp_apply,data.2]

/-- From one actual germ realize all Cartesian cylindrical strain entries and
all their ordered normalized meridian derivatives on the same local patch.
The word length and the two tensor indices are chosen after the patch. -/
theorem germ_strain_jets {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (hy : 0<y 0) (pos : ∀ i,0<d i) (inj : Function.Injective d) (ns : s.spin≠0) (matched : forwardMatch f s t) :
    let G := dot s.spin s.spin
    ∃ (g : P → BasedFrame d) (Ξ : P → AugmentedIndex → ℝ), g y=f ∧ Ξ y=normMark f t (y 0) ∧
      ∀ (i j : Fin 3) (w : List (Fin 2)),
      let physical : P → ℝ := fun q =>
        let J := fderiv ℝ (placed (g q).chart) (g q).chart.base.coords
        let e := physicalDirections (g q) s (q 0)
        dot (J (e i)) (J (e j))
      sourceJet physical w =ᶠ[𝓝 y] (stateJet d G (stateStrain d G i j) w) ∘ Ξ := by
  intro G
  obtain ⟨g,Ξ,base,mark,near⟩ := local_physical_patch f s t y hy pos inj ns matched
  refine ⟨g,Ξ,base,mark,?_⟩
  intro i j w physical
  let F := stateStrain d G i j
  have start : physical =ᶠ[𝓝 y] F ∘ Ξ := by
    filter_upwards [near] with q h
    change _=stateStrain d G i j (Ξ q); rw [h.2.2.1]
    exact (physical_strain_reading _ s t h.1 pos inj h.2.2.2.1 i j).symm
  have cong : sourceJet physical w =ᶠ[𝓝 y] sourceJet (F ∘ Ξ) w := by
    induction w with
    | nil => exact start
    | cons i w ih =>
      filter_upwards [ih.eventuallyEq_nhds] with q e
      exact DFunLike.congr_fun (e.fderiv_eq (𝕜:=ℝ)) _
  apply cong.trans
  exact transported_state_jets Ξ (near.mono fun _ h =>
    ⟨h.2.2.2.2.2.2.1.differentiableAt (by decide),h.2.2.2.2.2.2.2⟩)
    F (scalar_poly_analytic _) w

end
end Ericksen.Plane.CylinderModes
