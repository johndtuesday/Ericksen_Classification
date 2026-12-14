import Ericksen.PrincipalNetAffineTest
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first error measures the change of the state along the candidate.
The second compares its three log-length derivatives with their values at p. -/
def netTrialError (T : V → E × V) (p v ℓ x : V) : E × V :=
  fderiv ℝ T x (netAffineTrial p v ℓ x) - (0,ℓ)

/-- Cartesian variation of a single column of a determined net. Its two
terms depend linearly on the errors in the state and in the length. -/
theorem net_trial_error_column {T : V → E × V} {B : E → E × V} {x : V} (i : Fin 3)
    (reg : ContDiffAt ℝ 2 T x) (db : DifferentiableAt ℝ B (T x).1)
    (row : ∀ᶠ z in 𝓝 x, fderiv ℝ T z (basisVector i) = Real.exp ((T z).2 i) • B (T z).1)
    (p v ℓ : V) :
    let Z:=netTrialError T p v ℓ
    fderiv ℝ Z x (basisVector i) = Real.exp ((T x).2 i) •
      ((Z x).2 i • B (T x).1 + fderiv ℝ B (T x).1 (Z x).1) := by
  intro Z
  let Y:=netAffineTrial p v ℓ
  let D:=fderiv ℝ T x (Y x)
  let a:=Real.exp ((T x).2 i)
  let b:=B (T x).1
  have dt:=reg.differentiableAt (by decide)
  have dd:=(reg.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have hrow : (fun z=>fderiv ℝ T z (basisVector i)) =ᶠ[𝓝 x] (fun z=>Real.exp ((T z).2 i) • B (T z).1) := row
  have drow:=DFunLike.congr_fun (hrow.fderiv_eq (𝕜:=ℝ)) (Y x)
  have dh := ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp x dt.hasFDerivAt.snd).exp
  have dbb := db.hasFDerivAt.comp x dt.hasFDerivAt.fst
  simp only [Function.comp_def,ContinuousLinearMap.proj_apply] at dh dbb
  rw [(dd.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVector i) x)).fderiv,
    (dh.smul dbb).fderiv] at drow
  change _ + fderiv ℝ (fderiv ℝ T) x (Y x) (basisVector i) =
    _ + _ at drow
  have hess : fderiv ℝ (fderiv ℝ T) x (basisVector i) (Y x) =
      a • fderiv ℝ B (T x).1 D.1 + (a * D.2 i) • b := by
    rw [(reg.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq]
    simpa [D,a,b] using drow
  have dy := net_affine_trial_jet p v ℓ x
  change fderiv ℝ (fun z=> fderiv ℝ T z (Y z) - (0,ℓ)) x _ = _
  rw [((dd.hasFDerivAt.clm_apply dy).sub_const (0,ℓ)).fderiv]
  rw [←dy.fderiv]
  change fderiv ℝ T x (fderiv ℝ Y x (basisVector i)) + fderiv ℝ (fderiv ℝ T) x (basisVector i) (Y x) = _
  rw [show fderiv ℝ Y x (basisVector i) = -ℓ i • basisVector i from net_affine_trial_column p v ℓ x i,map_smul,row.self_of_nhds,hess]
  change -ℓ i • a • b + (a • fderiv ℝ B (T x).1 D.1 + (a*D.2 i) • b) =
    a • ((D.2 i - ℓ i) • b + fderiv ℝ B (T x).1 (D.1-0))
  simp only [sub_zero,smul_add,smul_smul]
  rw [mul_sub,sub_smul,neg_mul,neg_smul,mul_comm (ℓ i) a]
  abel
end
end Ericksen.OneTwist
