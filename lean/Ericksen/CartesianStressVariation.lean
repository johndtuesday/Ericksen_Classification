import Ericksen.MeridianAngularDerivative

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- Fixed linear evaluation of one matrix entry in the marked ruler. -/
def componentMap (i j : Fin 3) : RulerColumns →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)

/-- Polarization of a product of two entries. -/
def entryProductRate (C U : RulerColumns) (i j k l : Fin 3) :=
  U i j*C k l+C i j*U k l

/-- Cartesian differential of an unsigned two-by-two minor. -/
theorem minor_differential (C U : RulerColumns) (a b c d e f g h : Fin 3) :
    fderiv ℝ (fun T : RulerColumns => T a b*T c d-T e f*T g h) C U =
      entryProductRate C U a b c d-entryProductRate C U e f g h := by
  have en (i j : Fin 3) : HasFDerivAt (fun T : RulerColumns => T i j) (componentMap i j) C := (componentMap i j).hasFDerivAt (x:=C)
  rw [((en a b |>.mul (en c d)).sub (en e f |>.mul (en g h))).fderiv]
  simp [componentMap,entryProductRate]; ring

/-- Cartesian differential of a signed two-by-two minor. -/
theorem signed_minor_differential (C U : RulerColumns) (a b c d e f g h : Fin 3) :
    fderiv ℝ (fun T : RulerColumns => -(T a b*T c d)+T e f*T g h) C U =
      -entryProductRate C U a b c d+entryProductRate C U e f g h := by
  have en (i j : Fin 3) : HasFDerivAt (fun T : RulerColumns => T i j) (componentMap i j) C := (componentMap i j).hasFDerivAt (x:=C)
  rw [((en a b |>.mul (en c d)).neg.add (en e f |>.mul (en g h))).fderiv]
  simp [componentMap,entryProductRate]; ring

/-- Both stresses rotate as two-index tensors, including the adjugate at singular matrices. -/
theorem stress_turning_differential (b : Bool) (C : RulerColumns) (i j : Fin 3) :
    fderiv ℝ (fun T => jetStress b T i j) C (turningEntry C)=turningEntry (jetStress b C) i j := by
  cases b
  · exact congrArg (fun F : RulerColumns →L[ℝ] ℝ => F (turningEntry C)) (componentMap i j).fderiv
  · simp only [jetStress,ite_true,adjugate_fin_three]
    fin_cases i <;> fin_cases j <;> simp [turningEntry,minor_differential,signed_minor_differential,entryProductRate] <;> ring

/-- Stress entries as functions on the ambient normalized state space. -/
def meridianStress (d : V) (G : ℝ) (b : Bool) (i j : Fin 3) (x : AugmentedIndex → ℝ) :=
  jetStress b (tensorValue d G x) i j

/-- Polynomial stress readouts are analytic with no rank or positivity condition. -/
theorem meridian_stress_analytic (d : V) (G : ℝ) (b : Bool) (i j : Fin 3) (x) :
    AnalyticAt ℝ (meridianStress d G b i j) x :=
  (jet_stress_analytic b i j _).comp (tensor_value_analytic d G x)

/-- The vector-valued tensor differential evaluates to the matrix of entry differentials. -/
theorem tensor_value_differential (d : V) (G : ℝ) (x v : AugmentedIndex → ℝ) :
    fderiv ℝ (tensorValue d G) x v=matrixVariation (tensorValue d G) x v := by
  funext i j
  exact (DFunLike.congr_fun (((componentMap i j).hasFDerivAt.comp x (tensor_value_analytic d G x).differentiableAt.hasFDerivAt).fderiv) v).symm

/-- At every physical mark the radial and axial Cartesian stress derivatives
are the normalized state-field derivatives, for both constitutive stresses. -/
theorem stress_meridian_partial {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (b : Bool) (i j : Fin 3) (n : Fin 2) :
    jetPartial (fun T => jetStress b T i j) (meridianAxis n) (readCartesianState d G x).1.1=
      lieReading (meridianStress d G b i j) (stateField d G n) x := by
  unfold jetPartial lieReading
  rw [show (readCartesianState d G x).1.1.1=tensorValue d G x from fixed_strain_initial ..]
  change _=fderiv ℝ ((fun T => jetStress b T i j) ∘ tensorValue d G) x _
  rw [fderiv_comp _ (jet_stress_analytic _ _ _ _).differentiableAt (tensor_value_analytic _ _ _).differentiableAt,
    ContinuousLinearMap.comp_apply,tensor_value_differential]
  congr 1
  funext a c
  exact (meridian_strain_is_cartesian pos inj mem n a c).symm

/-- Cartesian angular differentiation of either physical stress equals the
infinitesimal rotation of its two entries in the marked ruler. -/
theorem stress_angular_partial {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (b : Bool) (i j : Fin 3) :
    jetPartial (fun T => jetStress b T i j) 1 (readCartesianState d G x).1.1=
      turningEntry (jetStress b (tensorValue d G x)) i j := by
  unfold jetPartial; rw [show (readCartesianState d G x).1.1.1=tensorValue d G x from fixed_strain_initial ..]
  have ang := funext fun a => funext fun c => actual_turning_entry pos inj mem a c
  rw [ang]; exact stress_turning_differential .. 

end
end Ericksen.Plane.CylinderModes
