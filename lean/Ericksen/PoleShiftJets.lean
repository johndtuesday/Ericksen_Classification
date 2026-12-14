import Ericksen.PoleSlopeCurvature
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Each measured shifted metric entry and its variation use two fixed
spatial numerators. The shift acts only in the principal denominators. -/
theorem pole_shift_resolvents (L : Fin 3 → V → ℝ) (t : V) (K : PartialHomeomorph V V)
    (i j : Fin 3) (k m : Fin 2) (ε : ℝ) :
    let A:=nullMetricNumerator L K i k.succ m.succ
    let B:=nullMetricNumerator L K j k.succ m.succ
    (fun z=>poleShiftEntry L t i j K k m z ε)=(fun z=>A z*(t i+ε)⁻¹+B z*(t j+ε)⁻¹) ∧
    poleVariationEntry L t i j K k m=(fun z=>A z*(-(t i)⁻¹^2)+B z*(-(t j)⁻¹^2)) := by
  dsimp only
  constructor <;> funext z <;> dsimp only [poleShiftEntry,poleVariationEntry,poleDyad,poleInverseRow,nullMetricNumerator,div_eq_mul_inv] <;> ring

/-- A second spatial partial of a fixed linear combination differentiates
its two analytic numerator fields with the same constant coefficients. -/
theorem pole_linear_second_jet {A B : V → ℝ} {z : V} (a : AnalyticAt ℝ A z) (b : AnalyticAt ℝ B z)
    (u v : ℝ) (k m : Fin 3) :
    pd k (pd m (fun z=>A z*u+B z*v)) z=pd k (pd m A) z*u+pd k (pd m B) z*v := by
  have eq : pd m (fun z=>A z*u+B z*v) =ᶠ[𝓝 z] (fun z=>pd m A z*u+pd m B z*v) :=
    (a.eventually_analyticAt.and b.eventually_analyticAt).mono fun y r=>
      null_constant_linear_jet r.1.differentiableAt r.2.differentiableAt u v m
  exact (pd_congr eq k).trans (null_constant_linear_jet (null_partial_analytic a m).differentiableAt
    (null_partial_analytic b m).differentiableAt u v k)

/-- The physical shift derivative commutes with both spatial derivatives
of every measured metric entry. This calculation uses the explicit pencil
and requires analytic inverse columns at the point in question. -/
theorem pole_shift_second_variation {L : Fin 3 → V → ℝ} {t : V} {K : PartialHomeomorph V V}
    {i j : Fin 3} {z : V} (ai : AnalyticAt ℝ (L i) (K.symm z)) (aj : AnalyticAt ℝ (L j) (K.symm z))
    (back : AnalyticAt ℝ K.symm z) (ni : t i≠0) (nj : t j≠0) (k m : Fin 2) (a b : Fin 3) :
    HasDerivAt (fun ε=>pd a (pd b (fun y=>poleShiftEntry L t i j K k m y ε)) z)
      (pd a (pd b (poleVariationEntry L t i j K k m)) z) 0 := by
  have A:=null_metric_numerator_analytic i k.succ m.succ ai back
  have B:=null_metric_numerator_analytic j k.succ m.succ aj back
  have row:=pole_shift_resolvents L t K i j k m
  simp_rw [(row _).1,(row 0).2,pole_linear_second_jet A B]
  have scalar (s u : ℝ) (nz : s≠0) : HasDerivAt (fun ε=>u*(s+ε)⁻¹) (u*(-s⁻¹^2)) 0 := by
    apply ((((hasDerivAt_id' (0:ℝ)).const_add s).inv (by simpa using nz)).const_mul u).congr_deriv
    simp [div_eq_mul_inv]
  exact (scalar _ _ ni).add (scalar _ _ nj)

/-- The linear second-derivative part of the Cartesian lowered curvature
has the displayed shift derivative on the actual moving chart. -/
theorem pole_shift_curvature_derivative {L : Fin 3 → V → ℝ} {t : V} {K : PartialHomeomorph V V}
    {i j : Fin 3} {z : V} (ai : AnalyticAt ℝ (L i) (K.symm z)) (aj : AnalyticAt ℝ (L j) (K.symm z))
    (back : AnalyticAt ℝ K.symm z) (ni : t i≠0) (nj : t j≠0) :
    let G:=poleShiftEntry L t i j K
    let M:=poleVariationEntry L t i j K
    HasDerivAt (fun ε=>poleCartesianCurvature (fun y=>G 0 0 y ε) (fun y=>G 0 1 y ε) (fun y=>G 1 1 y ε) z)
      (poleCartesianCurvature (M 0 0) (M 0 1) (M 1 1) z) 0 := by
  intro G M
  have jet:=pole_shift_second_variation ai aj back ni nj
  exact ((((jet 0 0 2 2).sub ((jet 0 1 1 2).const_mul 2)).add (jet 1 1 1 1)).neg).div_const 2
end
end Ericksen.OneTwist
