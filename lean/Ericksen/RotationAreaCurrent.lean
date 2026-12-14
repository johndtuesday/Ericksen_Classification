import Ericksen.RotationSectionProjection
namespace Ericksen.OneTwist
open Set Filter Topology
noncomputable section

/-- Coordinate directional reading in the parameter plane. -/
def planeReading (v : ℝ × ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ u p v

/-- The two flux components of the pullback of dz/r, with signs chosen
so the divergence is the signed hyperbolic area density. -/
def rotationAreaCurrent (r z : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-planeReading (0,1) z p/r p,planeReading (1,0) z p/r p)

/-- C² height and positive C¹ radius give a C¹ flux on the entire chart. -/
theorem rotation_current_regular (r z : ℝ × ℝ → ℝ) (cr : ContDiff ℝ 1 r) (cz : ContDiff ℝ 2 z)
    (pos : ∀ p,0<r p) : ContDiff ℝ 1 (rotationAreaCurrent r z) := by
  have rd (v : ℝ × ℝ) : ContDiff ℝ 1 (planeReading v z):=
    (cz.fderiv_right (by decide)).clm_apply contDiff_const
  exact ((rd (0,1)).neg.div cr (fun p=>(pos p).ne')).prodMk ((rd (1,0)).div cr (fun p=>(pos p).ne'))

/-- The exterior derivative of the pulled-back primitive. Mixed height
derivatives cancel; the remaining determinant has precisely the factor 1/r². -/
theorem rotation_current_divergence (r z : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (cr : DifferentiableAt ℝ r p) (cz : ContDiffAt ℝ 2 z p) (pos : 0<r p) :
    fderiv ℝ (fun q=>(rotationAreaCurrent r z q).1) p (1,0)+
    fderiv ℝ (fun q=>(rotationAreaCurrent r z q).2) p (0,1)=
    (planeReading (1,0) r p*planeReading (0,1) z p-planeReading (0,1) r p*planeReading (1,0) z p)/r p^2 := by
  have dz:=(cz.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have d (v : ℝ × ℝ) : DifferentiableAt ℝ (planeReading v z) p:=
    ((cz.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have jet (u v : ℝ × ℝ) : fderiv ℝ (planeReading v z) p u=fderiv ℝ (fderiv ℝ z) p u v:=by
    unfold planeReading;rw [fderiv_clm_apply dz (differentiableAt_const _)];simp
  have sym:=cz.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) (1,0) (0,1)
  dsimp only [rotationAreaCurrent,Prod.fst,Prod.snd]
  have divjet (u : ℝ × ℝ → ℝ) (du : DifferentiableAt ℝ u p) :=
    (du.hasFDerivAt.mul ((hasDerivAt_inv pos.ne').comp_hasFDerivAt p cr.hasFDerivAt)).fderiv
  simp only [Function.comp_apply] at divjet
  simp_rw [div_eq_mul_inv]
  rw [divjet (fun q=> -planeReading (0,1) z q) (d _).neg,divjet (planeReading (1,0) z) (d _),fderiv_neg]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.neg_apply,smul_eq_mul,jet]
  unfold planeReading
  rw [sym]
  field_simp;ring
end
end Ericksen.OneTwist
