import Ericksen.CartesianCylinderTests

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluate the differential of a function of jet entries on the next recorded
Cartesian derivative. The direction is held fixed while taking it. -/
def jetPartial (f : E → F) (i : Fin 3) (j : MaterialJet E) := fderiv ℝ f j.1 (j.2 i)

/-- Each partial reading is analytic wherever the lower-order observable is analytic. -/
theorem jet_partial_analytic [CompleteSpace F] (f : E → F) (i : Fin 3) {j : MaterialJet E}
    (af : AnalyticAt ℝ f j.1) : AnalyticAt ℝ (jetPartial f i) j :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear _).comp
    ((af.fderiv.comp analyticAt_fst).prod (((ContinuousLinearMap.proj i : (Fin 3 → E) →L[ℝ] E).analyticAt _).comp analyticAt_snd))

/-- On measured entries the partial reading equals the ordinary physical partial derivative. -/
theorem jet_partial_chain (f : E → F) (C : V → E) (i : Fin 3) {z : V}
    (af : DifferentiableAt ℝ f (C z)) (dc : DifferentiableAt ℝ C z) :
    jetPartial f i (extendJet (fun a _ => basisVector a) C z) =
      fderiv ℝ (f ∘ C) z (basisVector i) := by
  rw [fderiv_comp _ af dc]; rfl

/-- Either the forward stress or its material adjugate in the fixed Cartesian ruler. -/
def jetStress (inverse : Bool) (C : RulerColumns) : Mat := if inverse then Matrix.adjugate (n:=Fin 3) C else C

/-- Both physical stresses are polynomial in the measured tensor components. -/
theorem jet_stress_analytic (b : Bool) (i j : Fin 3) (C : RulerColumns) :
    AnalyticAt ℝ (fun T => jetStress b T i j) C := by
  have en (a n : Fin 3) : AnalyticAt ℝ (fun T : RulerColumns => T a n) C :=
    ((ContinuousLinearMap.proj n : V →L[ℝ] ℝ).analyticAt _).comp
      ((ContinuousLinearMap.proj a : RulerColumns →L[ℝ] V).analyticAt _)
  cases b
  · exact en i j
  · simp only [jetStress,ite_true,adjugate_fin_three]
    fin_cases i <;> fin_cases j <;> first
      | exact ((en _ _).mul (en _ _)).sub ((en _ _).mul (en _ _))
      | exact ((en _ _).mul (en _ _)).neg.add ((en _ _).mul (en _ _))

/-- Cartesian divergence of either physical stress as a function of the measured first jet. -/
def forceReading (b : Bool) (i : Fin 3) (j : StrainOne) :=
  ∑ a,jetPartial (fun T => jetStress b T i a) a j

/-- Both force readings are analytic on all first jets, including degenerate tensor inputs. -/
theorem force_reading_analytic (b : Bool) (i : Fin 3) (j : StrainOne) : AnalyticAt ℝ (forceReading b i) j :=
  Finset.univ.analyticAt_sum fun a _ => jet_partial_analytic _ a (jet_stress_analytic b i a _)

/-- Computing the force from a measured jet gives Cartesian divergence of the chosen stress. -/
theorem measured_force (b : Bool) (C : V → RulerColumns) {z : V} (dc : DifferentiableAt ℝ C z) (i : Fin 3) :
    forceReading b i (extendJet (fun a _ => basisVector a) C z)=divergence (jetStress b ∘ C) z i := by
  apply Finset.sum_congr rfl; intro a _
  exact jet_partial_chain _ C a (jet_stress_analytic b i a _).differentiableAt dc

/-- The physical third-order readout determines either force slope in normalized angle units. -/
def slopeReading (G : ℝ) (b : Bool) (j : StrainThree) := Real.sqrt G*forceReading b 1 j.1.1

/-- Analyticity of the two slope readouts on the third-jet space. -/
theorem slope_reading_analytic (G : ℝ) (b : Bool) (j : StrainThree) : AnalyticAt ℝ (slopeReading G b) j :=
  analyticAt_const.mul ((force_reading_analytic _ _ _).comp (analyticAt_fst.comp analyticAt_fst))

/-- Antisymmetric derivative of the forward Cartesian force on a measured second jet. -/
def curlReading (i j : Fin 3) (q : StrainTwo) :=
  jetPartial (forceReading false j) i q - jetPartial (forceReading false i) j q

/-- The forward force curl and each of its three derivatives are analytic jet functions. -/
theorem curl_reading_analytic (i j : Fin 3) (q : StrainTwo) : AnalyticAt ℝ (curlReading i j) q :=
  (jet_partial_analytic _ _ (force_reading_analytic _ _ _)).sub
    (jet_partial_analytic _ _ (force_reading_analytic _ _ _))

end
end Ericksen.Plane.CylinderModes
