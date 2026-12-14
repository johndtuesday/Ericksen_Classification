import Ericksen.CartesianStressVariation

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- The material strain and its adjugate are symmetric even on the polynomial extension. -/
theorem meridian_stress_symmetric (d : V) (G : ℝ) (b : Bool) (x) :
    (jetStress b (tensorValue d G x)).transpose=jetStress b (tensorValue d G x) := by
  have eq : Matrix.transpose (tensorValue d G x)=tensorValue d G x := by
    change Matrix.transpose (cylindricalMatrix d G x)=cylindricalMatrix d G x
    rw [show cylindricalMatrix d G x=BlockStress.conjugate (directionMatrix G x) (diagonal d) from strain_factor ..]; simp [BlockStress.conjugate,transpose_mul,Matrix.mul_assoc]
  cases b
  · exact eq
  · change (adjugate _).transpose=adjugate _
    rw [adjugate_transpose,eq]

/-- The connection contribution to cylindrical divergence in the radial, angular and axial rows. -/
def stressConnection (d : V) (G : ℝ) (b : Bool) (i : Fin 3) (x : AugmentedIndex → ℝ) :=
  let T := fun a c => meridianStress d G b a c x
  (![T 0 0-T 1 1,2*T 1 0,T 2 0] : V) i

/-- The angular Cartesian derivative supplies the connection term for every row. -/
theorem stress_connection_entry (d : V) (G : ℝ) (b : Bool) (i : Fin 3) (x) :
    turningEntry (jetStress b (tensorValue d G x)) i 1=stressConnection d G b i x := by
  have eq := congrArg (fun M : Mat => M 1 0) (meridian_stress_symmetric d G b x)
  change meridianStress d G b 0 1 x=meridianStress d G b 1 0 x at eq
  let T := meridianStress d G b
  fin_cases i
  · change -T 1 1 x+T 0 0 x=T 0 0 x-T 1 1 x; ring
  · change T 0 1 x+T 1 0 x=2*T 1 0 x; change T 0 1 x=T 1 0 x at eq; rw [eq]; ring
  · change 0+T 2 0 x=T 2 0 x; rw [zero_add]

/-- Each connection component is analytic on ambient state space. -/
theorem stress_connection_analytic (d : V) (G : ℝ) (b : Bool) (i : Fin 3) (x) :
    AnalyticAt ℝ (stressConnection d G b i) x := by
  have a := meridian_stress_analytic d G b
  fin_cases i
  · exact (a 0 0 x).sub (a 1 1 x)
  · exact analyticAt_const.mul (a 1 0 x)
  · exact a 2 0 x

/-- Dimensionless force in the based meridian frame, including the curvature of angular orbits. -/
def meridianForce (d : V) (G : ℝ) (b : Bool) (i : Fin 3) (x : AugmentedIndex → ℝ) :=
  lieReading (meridianStress d G b i 0) (stateField d G 0) x+
    lieReading (meridianStress d G b i 2) (stateField d G 1) x+stressConnection d G b i x

/-- Both force vectors are analytic even away from the physical locus. -/
theorem meridian_force_analytic (d : V) (G : ℝ) (b : Bool) (i : Fin 3) (x) :
    AnalyticAt ℝ (meridianForce d G b i) x :=
  ((lieReading_analytic (meridian_stress_analytic ..) (state_field_analytic ..)).add
    (lieReading_analytic (meridian_stress_analytic ..) (state_field_analytic ..))).add (stress_connection_analytic ..)

/-- For both stresses the normalized cylindrical formula gives exactly the measured Cartesian force. -/
theorem physical_meridian_force {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (b : Bool) (i : Fin 3) :
    forceReading b i (readCartesianState d G x).1.1=meridianForce d G b i x := by
  unfold forceReading meridianForce; rw [Fin.sum_univ_three]
  rw [show (0:Fin 3)=meridianAxis 0 from rfl,stress_meridian_partial pos inj mem,
    show (2:Fin 3)=meridianAxis 1 from rfl,stress_meridian_partial pos inj mem,
    stress_angular_partial pos inj mem,stress_connection_entry]; ring

/-- The two physical angular force equations in normalized meridian variables. -/
theorem actual_meridian_slopes {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (b : Bool) :
    Real.sqrt G*meridianForce d G b 1 x=if b then l else k := by
  rw [←physical_meridian_force pos inj mem]
  cases b <;> exact actual_pressure_jet_rows pos inj mem (.slope _)

end
end Ericksen.Plane.CylinderModes
