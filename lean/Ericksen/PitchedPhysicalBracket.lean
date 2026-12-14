import Ericksen.PitchedActualLocus

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility

/-- The normalized radial and axial velocities are each realized by a curve on
the same physical locus, through the specified state. -/
theorem pitched_field_velocity {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈screwLocus d G H k l) (i : Fin 2) :
    realizedVelocity (screwLocus d G H k l) x (screwStateField d G i x) := by
  obtain ⟨y,Ξ,_,mark,near⟩ := actual_screw_state_patch pos inj mem
  let path := meridianTimePath i y
  have base : path 0=y := meridian_time_path_base i y
  have dv : HasDerivAt path (meridianInputField i y) 0 := base ▸ meridian_time_path_derivative i y 0
  have sm := near.self_of_nhds.2.1.differentiableAt (by decide)
  have outer : HasFDerivAt Ξ (fderiv ℝ Ξ y) (path 0) := base.symm ▸ sm.hasFDerivAt
  have jet := outer.comp_hasDerivAt 0 dv
  refine ⟨Ξ ∘ path,by simp [Function.comp_apply,base,mark],?_,?_⟩
  · rw [←mark,←near.self_of_nhds.2.2 i]
    exact jet
  · exact (base ▸ dv.continuousAt.tendsto).eventually (near.mono fun _ h => h.1)

/-- The actual nonlinear bracket identity holds at every physical normalized state
with the fixed data. No parametrization of the full locus and no global meridian are assumed. -/
theorem pitched_state_bracket {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈screwLocus d G H k l) :
    lieReading (screwStateField d G 1) (screwStateField d G 0) x-
      lieReading (screwStateField d G 0) (screwStateField d G 1) x=screwStateField d G 1 x := by
  obtain ⟨y,Ξ,_,mark,near⟩ := actual_screw_state_patch pos inj mem
  let V := screwStateField d G
  have rel (i : Fin 2) := near.mono fun q h => h.2.2 i
  have eq := bracket_of_related_fields Ξ (meridianInputField 0) (meridianInputField 1) (V 0) (V 1) y
    near.self_of_nhds.2.1 (meridianInputField 0).differentiableAt (meridianInputField 1).differentiableAt
    (screw_state_field_analytic d G 0 _).differentiableAt (screw_state_field_analytic d G 1 _).differentiableAt
    (rel 0) (rel 1)
  rw [meridian_input_bracket,near.self_of_nhds.2.2 1,mark] at eq
  exact eq
/-- The normalized radial and axial operators preserve the ideal tangent of the
actual fixed-data locus at a zero of the respective field. -/
theorem pitched_tangent_preserved {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p : AugmentedIndex ⊕ Fin 2 → ℝ} (i : Fin 2) (fixed : screwStateField d G i p=0) :
    ∀ u∈idealTangent (screwLocus d G H k l) p,
      fderiv ℝ (screwStateField d G i) p u∈idealTangent (screwLocus d G H k l) p := by
  apply fixed_field_preserves (screw_state_field_analytic d G i p) fixed
  exact mem_of_superset self_mem_nhdsWithin (fun _ hx => realized_in_tangent (pitched_field_velocity pos inj hx i))

/-- The actual state linearizations, restricted to the full ideal tangent at a fixed point. -/
def pitchedOperator {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G H k l : ℝ) (p : AugmentedIndex ⊕ Fin 2 → ℝ) (i : Fin 2) (fixed : screwStateField d G i p=0) :=
  tangentOperator (screwLocus d G H k l) p (screwStateField d G i) (pitched_tangent_preserved pos inj i fixed)

/-- At a common zero the physical operators satisfy BA-AB=B on the entire
ideal tangent. A radial reading, a global meridian, an immersion, and a family
integrating an arbitrary tangent vector are unnecessary for this conclusion. -/
theorem pitched_operator_bracket {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G H k l : ℝ) (p : AugmentedIndex ⊕ Fin 2 → ℝ) (rf : screwStateField d G 0 p=0) (zf : screwStateField d G 1 p=0) :
    let A := pitchedOperator pos inj G H k l p 0 rf
    let B := pitchedOperator pos inj G H k l p 1 zf
    ∀ u, B (A u)-A (B u)=B u := by
  intro A B u
  apply Subtype.ext
  exact ideal_bracket_at_fixed (screw_state_field_analytic d G 0 p) (screw_state_field_analytic d G 1 p) rf zf
    (mem_of_superset self_mem_nhdsWithin (fun _ hx => pitched_state_bracket pos inj hx)) u.property


/-- On the actual ideal tangent the pitch projection itself detects radial
weight minus one and annihilates the axial response, without a reading
hypothesis for the other twenty slots. -/
theorem pitched_operator_pitch_entries {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (b : Fin 2) (fixed : screwStateField d G b o=0)
    (u : idealTangent (screwLocus d G H k l) o) (i : Fin 2) :
    (pitchedOperator pos inj G H k l o b fixed u).val (.inr i)=
      if b=0 then -u.val (.inr i) else 0 := by
  let F := screwStateField d G b
  have e := (hasFDerivAt_pi'.mp (screw_state_field_analytic d G b o).differentiableAt.hasFDerivAt
    (Sum.inr i)).fderiv
  change fderiv ℝ F o u.val (.inr i)=_
  refine (DFunLike.congr_fun e u.val).symm.trans ?_
  by_cases h : b=0
  · simp only [screwStateField,Sum.elim_inr,if_pos h]
    exact DFunLike.congr_fun ((ContinuousLinearMap.proj (Sum.inr i) :
      (AugmentedIndex ⊕ Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.neg.fderiv) u.val
  · simp [screwStateField,h]

end
end Ericksen.Plane.CylinderModes
