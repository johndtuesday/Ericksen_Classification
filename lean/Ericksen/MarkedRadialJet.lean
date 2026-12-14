import Ericksen.AxialFixedQuotient

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility
local instance : ContinuousSMul ℝ StrainThree := inferInstance

/-- The normalized third-order material strain observed along the actual marked
radial ray, with its axial label and the signed ruler held fixed. -/
def markedRadialJet {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P) (r : ℝ) : StrainThree :=
  readCartesianState d (dot s.spin s.spin) (markedMeridianState f s t y ![r,y 1])

/-- The ordinary radius derivative of the normalized Cartesian jet, with the
physical 1/r factor from the normalized radial field. -/
theorem marked_radial_jet_derivative {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (hy : 0<y 0) (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t) :
    let G := dot s.spin s.spin
    let x := normMark f t (y 0)
    HasDerivAt (markedRadialJet f s t y)
      ((y 0)⁻¹ • fderiv ℝ (readCartesianState d G) x (stateField d G 0 x)) (y 0) := by
  intro G x
  let X := markedMeridianState f s t y
  have pair : (![y 0,y 1] : P)=y := by ext i; fin_cases i <;> rfl
  have base : X ![y 0,y 1]=x := pair ▸ marked_meridian_value f s t y
  obtain ⟨reg,fields⟩ := marked_meridian_push f s t y hy pos inj push
  have dr := (meridian_slice_derivatives X (stateField d G) hy.ne'
    (pair ▸ reg.differentiableAt (by norm_num)) (pair ▸ fields)).1
  have jet := (read_cartesian_analytic d G (X ![y 0,y 1])).differentiableAt.hasFDerivAt.comp_hasDerivAt (y 0) dr
  simpa only [base,map_smul] using jet

/-- At an actual state the measured third-jet differential detects a zero of
either physical field, even if the actual locus is singular. -/
theorem physical_jet_zero_iff {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (i : Fin 2) :
    fderiv ℝ (readCartesianState d G) x (stateField d G i x)=0 ↔ stateField d G i x=0 := by
  constructor
  · intro h
    have left := cartesian_tangent_left_inverse pos inj mem (realized_in_tangent (actual_field_velocity pos inj mem i))
    simpa [h] using left.symm
  · intro h; rw [h,map_zero]

/-- At one positive-radius marked germ, vanishing of the radius derivative of
the material strain jet is equivalent to radial stationarity of its full state. -/
theorem marked_radial_stationarity_iff {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (hy : 0<y 0) (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t)
    {H k l : ℝ} (mem : normMark f t (y 0)∈actualLocus d (dot s.spin s.spin) H k l) :
    deriv (markedRadialJet f s t y) (y 0)=0 ↔ stateField d (dot s.spin s.spin) 0 (normMark f t (y 0))=0 := by
  rw [(marked_radial_jet_derivative f s t y hy pos inj push).deriv,smul_eq_zero]
  simp [hy.ne',physical_jet_zero_iff pos inj mem]

/-- A constant germ of normalized third jets on just the central ray suffices
to certify the full physical radial zero at the mark. -/
theorem radial_fixed_of_constant_jet {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (hy : 0<y 0) (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t)
    {H k l : ℝ} (mem : normMark f t (y 0)∈actualLocus d (dot s.spin s.spin) H k l)
    {J : StrainThree} (constant : markedRadialJet f s t y =ᶠ[𝓝 (y 0)] fun _ => J) :
    stateField d (dot s.spin s.spin) 0 (normMark f t (y 0))=0 := by
  apply (marked_radial_stationarity_iff f s t y hy pos inj push mem).mp
  rw [constant.deriv_eq,deriv_const]

end
end Ericksen.Plane.CylinderModes
