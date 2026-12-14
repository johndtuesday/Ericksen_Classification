import Ericksen.CylinderFlatTangent

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

/-- At every actual stationary mixed block the five physical readings are
injective on the full ideal tangent, with no restriction on the phase coefficient. -/
theorem mixed_five_readings_faithful {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) :
    Function.Injective (observedDifferential d G H k l o) :=
  five_readings_faithful_of_invariant pos inj mem block mix rf zf (mixed_kernel_invariant pos inj mem block mix rf zf)

/-- The physical ideal tangent has real dimension at most five at a stationary mixed cylinder. -/
theorem mixed_tangent_dimension {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) :
    Module.finrank ℝ (idealTangent (actualLocus d G H k l) o)≤5 := by
  simpa [Modes] using LinearMap.finrank_le_finrank_of_injective (mixed_five_readings_faithful pos inj mem block mix rf zf)

/-- The physical fixed-data hypotheses imply the exact higher-order
detection statement archived at Stage 5. -/
theorem physical_higher_jet_visibility {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) : higherJetVisibility d G H k l o := by
  intro w image first _
  obtain ⟨u,rfl⟩ := image
  have flat : jetSamples (tangentStrainJet d G H k l o u)=0 := by
    funext i
    have eq := congrArg (fun j : StrainOne => (![j.1 1 1,j.2 2 1 1,j.1 1 2,j.1 0 2,j.2 0 0 2] : Modes) i) first
    exact eq.trans (by fin_cases i <;> rfl)
  have eq := (tangent_jet_samples pos inj G H k l o u).trans flat
  have zu : u=0 := mixed_five_readings_faithful pos inj mem block mix rf zf (eq.trans (map_zero _).symm)
  rw [zu,map_zero]

/-- The full tangent is a sum of the radial weight spaces −2, −1 and +1.
The axial operator squares to zero and kills both outside weight spaces. -/
theorem physical_mixed_tangent_modes {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) :
    let A := physicalOperator pos inj G H k l o 0 rf
    let B := physicalOperator pos inj G H k l o 1 zf
    ∀ u, B (B u)=0 ∧ (A u=(-2:ℝ) • u ∨ A u=u → B u=0) ∧
      ∃ x y z, u=x+y+z ∧ A x=(-2:ℝ) • x ∧ A y=(-1:ℝ) • y ∧ A z=z := by
  let K := angularResponseFactor a b h
  have diag (i : Fin 3) : 0<mixedStrainBlock a b h c i i := by rw [←block]; exact physical_strain_diagonal_pos pos inj mem i
  apply finite_tests_tangent_modes pos inj G H k l a b c h K (diag 1).ne' (diag 2).ne' o rf zf
  · intro u hz
    apply mixed_five_readings_faithful pos inj mem block mix rf zf
    exact (funext hz).trans (map_zero _).symm
  · intro u; exact (radial_tests_iff pos inj G H k l K o rf u).2 (mixed_observed_radial pos inj mem block mix rf zf u)

/-- The observed axial action has a single possibly nonzero output, even
when the calibrated angular coefficient is zero. -/
theorem mixed_axial_action_all_coefficients {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (u : idealTangent (actualLocus d G H k l) o) :
    let B := physicalOperator pos inj G H k l o 1 zf
    let V := observedDifferential d G H k l o
    V (B u)=![V u 1,0,0,0,0] := by
  intro B V
  obtain ⟨one,_,three,four,five⟩ := mixed_observed_axial pos inj mem block mix rf zf u
  have twice : B (B u)=0 := (physical_mixed_tangent_modes pos inj mem block mix rf zf u).1
  have two : V (B u) 1=0 := by
    have eq : V (B (B u)) 0=V (B u) 1 := (mixed_observed_axial pos inj mem block mix rf zf (B u)).1
    rw [twice,map_zero] at eq; exact eq.symm
  funext i; fin_cases i
  exacts [one,two,three,four,five]

end
end Ericksen.Plane.CylinderModes
