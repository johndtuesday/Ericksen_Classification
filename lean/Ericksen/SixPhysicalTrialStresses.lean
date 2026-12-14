import Ericksen.SixConstitutiveGerms

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The two coefficients of the strain and minus its adjugate in the
half elastic stress for the six real trials of Table 9. -/
def sixTrialWeights (i:Fin 6) (q:Pair) : Pair :=
  let s:=q 0;let t:=q 1;let A:=(s^2-t^2)/2;let D:=s*t
  (![![1,0],![0,1],![s,-t],![t,s],![A,-D],![D,A]]:Fin 6→Pair) i

/-- Differentiate the six constitutive laws in an arbitrary invariant
direction, including the factorial normalizations of both cubic trials. -/
theorem six_trial_directional (i:Fin 6) (q v:Pair) :
    fderiv ℝ (sixTrialEnergy i) q v=sixTrialWeights i q 0*v 0+sixTrialWeights i q 1*v 1 := by
  let X (t:ℝ):=q+t • v
  have x0:X 0=q:=by simp [X]
  have vel:HasDerivAt X v 0:=by simpa [X] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
  have val (j:Fin 2):HasDerivAt (fun t=>X t j) (v j) 0:=((ContinuousLinearMap.proj j : Pair→L[ℝ]ℝ).hasFDerivAt.comp_hasDerivAt 0 vel)
  have law:HasDerivAt (fun t=>sixTrialEnergy i (X t)) (fderiv ℝ (sixTrialEnergy i) q v) 0:=
    ((show HasFDerivAt (sixTrialEnergy i) (fderiv ℝ (sixTrialEnergy i) q) (X 0) from x0.symm ▸ ((six_trial_smooth i).differentiable (by simp) q).hasFDerivAt).comp_hasDerivAt 0 vel)
  apply law.unique
  fin_cases i
  · simpa [sixTrialWeights] using val 0
  · simpa [sixTrialWeights] using val 1
  · convert (((val 0).pow 2).sub ((val 1).pow 2)).div_const 2 using 1;simp [sixTrialWeights,x0,sixTrialEnergy];ring
  · convert (val 0).mul (val 1) using 1;simp [sixTrialWeights,x0,sixTrialEnergy];ring
  · convert (((val 0).pow 3).sub (((val 0).const_mul 3).mul ((val 1).pow 2))).div_const 6 using 1;simp [sixTrialWeights,x0,sixTrialEnergy];ring
  · convert (((((val 0).pow 2).const_mul 3).mul (val 1)).sub ((val 1).pow 3)).div_const 6 using 1;simp [sixTrialWeights,x0,sixTrialEnergy];ring

/-- Each physical trial stress is the specified combination of the actual
spatial strain and its adjugate. This is an identity of the original
constitutive stress operator, valid at every point. -/
theorem six_physical_trial_stress (c:Chart) (i:Fin 6) (y:V) :
    let B:=spatialB c y;let w:=sixTrialWeights i (tracePair B)
    elastic c (sixTrialEnergy i) y=(2*w 0) • B-(2*w 1) • B.adjugate := by
  dsimp only [elastic];rw [six_trial_directional,six_trial_directional];simp [basisVector]
end
end Ericksen.Variable
