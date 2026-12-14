import Ericksen.LiftedDirectorBrackets

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Frame Cartesian Compatibility Set
open scoped ContDiff

private def weightMap (d : V) (a i : Fin 3) : RulerData →L[ℝ] ℝ :=
  (d i)⁻¹ • (ContinuousLinearMap.proj a : V →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

private lemma weight_value (d : V) (a i : Fin 3) (X : RulerData) :
    weightMap d a i X=X.2.1 i a/d i := by simp [weightMap,div_eq_mul_inv,mul_comm]

/-- The moving coefficients in the Cartesian combinations have the negative
Koszul variation of a dual frame, even for arbitrary initial columns. -/
theorem cartesian_weight_rate (d : V) (unit : ∀ i,d i≠0) (a i j : Fin 3) (X : RulerData) :
    (directorRate d i X).2.1 j a/d j= -∑ k,(X.2.1 k a/d k)*gamma d (brackets X.1) i k j := by
  change (∑ k,gamma d (brackets X.1) i j k*X.2.1 k a)/d j=_
  rw [Finset.sum_div,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro k _
  have eq:=(reading_koszul_identities d unit (brackets X.1) i j k).2
  field_simp [unit j,unit k]
  linear_combination X.2.1 k a*eq

/-- Differentiating a Cartesian combination along a principal lifted field gives
the derivative of each director field minus the connection correction. -/
theorem cartesian_director_differential (d : V) (unit : ∀ i,d i≠0) (a i : Fin 3) (X : RulerData) :
    fderiv ℝ (cartesianRate d a) X (directorRate d i X)=
      ∑ j,(X.2.1 j a/d j) • (fderiv ℝ (directorRate d j) X (directorRate d i X)-
         ∑ k,gamma d (brackets X.1) i j k • directorRate d k X) := by
  let L:=directorRate d
  let c:=fun j=>weightMap d a j
  have reg (j : Fin 3):=(directorRate_differential d j X (0:RulerData)).1
  have eq : cartesianRate d a=fun x=>∑ j,c j x • L j x:=by funext x;simp [c,L,weight_value,cartesianRate]
  rw [eq,fderiv_sum (fun j _=>(c j).differentiableAt.smul (reg j)),ContinuousLinearMap.sum_apply]
  have product (j : Fin 3):=((c j).hasFDerivAt.smul (reg j).hasFDerivAt).fderiv
  simp only [L,product]
  simp only [ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.fderiv,c,L,weight_value,
    cartesian_weight_rate d unit,smul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,neg_smul,
    Finset.sum_smul,Finset.smul_sum,smul_smul,Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f:=fun j k=>(X.2.1 k a/d k*gamma d (brackets X.1) i k j) • directorRate d j X)]
  abel

/-- The three fixed Cartesian fields commute on the complete real compatibility
locus. No tangent-space dimension, physical representative or ruler orthogonality
is required for this ambient equality at a singular point. -/
theorem singular_cartesian_commute (d : V) (sp : Spectrum d) (X : RulerData) (real : X.1∈realStates d) (a b : Fin 3) :
    fderiv ℝ (cartesianRate d b) X (cartesianRate d a X)=
      fderiv ℝ (cartesianRate d a) X (cartesianRate d b X) := by
  have unit (i : Fin 3) : d i≠0:=by fin_cases i <;> first | exact sp.unit0 | exact sp.unit1 | exact sp.unit2
  let T:=fun i j=> fderiv ℝ (directorRate d j) X (directorRate d i X)-
        ∑ k,gamma d (brackets X.1) i j k • directorRate d k X
  have symmetric (i j) : T i j=T j i:=by
    have h:=lifted_director_bracket d sp X real i j
    have conn : (∑ k,gamma d (brackets X.1) i j k • directorRate d k X)-
        (∑ k,gamma d (brackets X.1) j i k • directorRate d k X)=
        ∑ k,Frame.coeff (brackets X.1) i j k • directorRate d k X := by
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl;intro k _
      rw [←sub_smul,(reading_koszul_identities d unit (brackets X.1) i j k).1]
    dsimp only [T]
    rw [←conn] at h
    exact sub_eq_sub_iff_add_eq_add.mpr (by calc
      _ = (fderiv ℝ (directorRate d j) X (directorRate d i X)-fderiv ℝ (directorRate d i) X (directorRate d j X))+
        fderiv ℝ (directorRate d i) X (directorRate d j X)+(∑ k,gamma d (brackets X.1) j i k • directorRate d k X) := by abel
      _ = _ := by rw [h];abel)
  have exp (a b : Fin 3) : fderiv ℝ (cartesianRate d b) X (cartesianRate d a X)=
      ∑ i,∑ j,((X.2.1 i a/d i)*(X.2.1 j b/d j)) • T i j := by
    conv_lhs => arg 2;rw [cartesianRate]
    simp only [map_sum,map_smul,cartesian_director_differential d unit,Finset.smul_sum,smul_smul,T]
  rw [exp,exp,Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro i _
  rw [symmetric i j,mul_comm]

end
end Ericksen.Plane.Dilation
