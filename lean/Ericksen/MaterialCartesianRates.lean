import Ericksen.MaterialJetCalculus

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- Normalized state and the three signed material columns in a fixed Cartesian basis. -/
abbrev MaterialFrameData := Vec 17 × RulerColumns

/-- The principal directional rate of the state and its material ruler. -/
def materialDirectorRate (d : V) (i : Fin 3) (X : MaterialFrameData) : MaterialFrameData :=
  (determining d i X.1,frameRate (fun _ => 1) (brackets X.1) X.2 i)

/-- Material Cartesian direction a in the orthonormal principal frame. -/
def materialRate (d : V) (a : Fin 3) (X : MaterialFrameData) : MaterialFrameData :=
  ∑ i,X.2 i a • materialDirectorRate d i X

/-- The determining circuit and material connection are analytic on ambient data. -/
theorem material_director_analytic (d : V) (i : Fin 3) (X : MaterialFrameData) :
    AnalyticAt ℝ (materialDirectorRate d i) X := by
  have s (n : Fin 17) : AnalyticAt ℝ (fun Y : MaterialFrameData => determining d i Y.1 n) X := by
    let p := Frame.circuit d (geometricRhs d) i n
    have a : AnalyticAt ℝ (fun y : AugmentedIndex → ℝ => MvPolynomial.eval y (MvPolynomial.rename Sum.inl p))
        (Sum.elim X.1 (fun _ => 0)) := scalar_poly_analytic _ _
    have t : AnalyticAt ℝ (fun Y : MaterialFrameData => Sum.elim Y.1 (fun _ : Fin 3 => (0:ℝ))) X := by
      apply AnalyticAt.pi; rintro (j|j)
      · exact ((ContinuousLinearMap.proj j : Vec 17 →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst
      · exact analyticAt_const
    simpa [Function.comp_def,MvPolynomial.eval_rename,p,determining] using a.comp (f := fun Y : MaterialFrameData => Sum.elim Y.1 (fun _ : Fin 3 => (0:ℝ))) t
  have col (j k : Fin 3) : AnalyticAt ℝ (fun Y : MaterialFrameData => Y.2 j k) X :=
    ((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).analyticAt _).comp
      (((ContinuousLinearMap.proj j : RulerColumns →L[ℝ] V).analyticAt _).comp analyticAt_snd)
  apply (AnalyticAt.pi s).prod
  apply AnalyticAt.pi; intro j; apply AnalyticAt.pi; intro b
  apply Finset.univ.analyticAt_sum; intro k _
  have c := (((connectionForm (fun _ => 1) i j k).comp bracketProjection).analyticAt X.1).comp
    (analyticAt_fst : AnalyticAt ℝ (Prod.fst : MaterialFrameData → Vec 17) X)
  exact (show AnalyticAt ℝ (fun Y : MaterialFrameData => gamma (fun _ => 1) (brackets Y.1) i j k) X by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,connectionForm_apply] using c).mul (col k b)

/-- Each of the three material Cartesian fields is analytic without imposing orthogonality. -/
theorem material_rate_analytic (d : V) (a : Fin 3) (X : MaterialFrameData) :
    AnalyticAt ℝ (materialRate d a) X := by
  apply Finset.univ.analyticAt_sum; intro i _
  have sc : AnalyticAt ℝ (fun Y : MaterialFrameData => Y.2 i a) X := ((ContinuousLinearMap.proj a : V →L[ℝ] ℝ).analyticAt _).comp
    (((ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V).analyticAt _).comp analyticAt_snd)

  exact sc.smul (material_director_analytic d i X)

/-- The strain tensor in the fixed material Cartesian basis. -/
def fixedStrain (d : V) (X : MaterialFrameData) : RulerColumns :=
  BlockStress.conjugate (transpose X.2) (diagonal d)

/-- Ambient Cartesian strain is polynomial in the frame entries. -/
theorem fixed_strain_analytic (d : V) (X : MaterialFrameData) :
    AnalyticAt ℝ (fixedStrain d) X := by
  apply AnalyticAt.pi; intro a; apply AnalyticAt.pi; intro b
  simp only [fixedStrain,BlockStress.conjugate,mul_apply,mul_diagonal,transpose_apply,transpose_transpose]
  apply Finset.univ.analyticAt_sum; intro i _
  have col (j k : Fin 3) : AnalyticAt ℝ (fun Y : MaterialFrameData => Y.2 j k) X :=
    ((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).analyticAt _).comp
      (((ContinuousLinearMap.proj j : RulerColumns →L[ℝ] V).analyticAt _).comp analyticAt_snd)
  simpa [diagonal_apply] using ((col i a).mul (analyticAt_const (v:=d i))).mul (col i b)

/-- Principal-frame data at a normalized mark in its fixed cylindrical basis. Subsequent
Cartesian derivatives keep this basis fixed. -/
def materialInitial (G : ℝ) (x : AugmentedIndex → ℝ) : MaterialFrameData :=
  (fun n => x (.inl n),(directionMatrix G x).transpose)

/-- Passing to the based Cartesian ruler is analytic on the ambient state space. -/
theorem material_initial_analytic (G : ℝ) (x : AugmentedIndex → ℝ) :
    AnalyticAt ℝ (materialInitial G) x :=
  (AnalyticAt.pi (fun n => (ContinuousLinearMap.proj (.inl n) :
    (AugmentedIndex → ℝ) →L[ℝ] ℝ).analyticAt x)).prod
    (AnalyticAt.pi (fun j => AnalyticAt.pi (fun a => scalar_poly_analytic (basisPoly G a j) x)))

/-- The order-zero Cartesian observable is the strain already measured in the previous stage. -/
theorem fixed_strain_initial (d : V) (G : ℝ) (x : AugmentedIndex → ℝ) :
    fixedStrain d (materialInitial G x)=tensorValue d G x := by
  exact (strain_factor d G x).symm

/-- Cartesian strain values and ordered derivatives through order three. -/
def cartesianStrainJet (d : V) (X : MaterialFrameData) :=
  extendJet (materialRate d) (extendJet (materialRate d) (extendJet (materialRate d) (fixedStrain d))) X

/-- Third-order Cartesian strain observations are analytic in ambient frame data. -/
theorem cartesian_strain_analytic (d : V) (X : MaterialFrameData) :
    AnalyticAt ℝ (cartesianStrainJet d) X := by
  iterate 3 apply extend_analytic _ _ (fun a => material_rate_analytic d a X)
  exact fixed_strain_analytic d X

end
end Ericksen.Plane.CylinderModes
