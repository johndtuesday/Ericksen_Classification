import Ericksen.PrincipalCoverMetric
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- The material point obtained from the two principal clocks and the
common clock in the local diagonal affine velocity chart. -/
def materialCoverMap (o v A z : V) : V :=
  fun i=>o i+principalClockShift (v i) (A i) (principalCoverRead i z)

/-- Each scalar affine displacement is analytic also at zero rate. -/
theorem principal_clock_shift_analytic (a b t : ℝ) : AnalyticAt ℝ (principalClockShift a b) t := by
  change AnalyticAt ℝ (fun s=>principalClockShift a b s) t
  by_cases h : b=0
  · simpa only [principalClockShift,if_pos h] using (analyticAt_const.mul analyticAt_id : AnalyticAt ℝ (fun s : ℝ=>a*s) t)
  · simp only [principalClockShift,if_neg h]
    exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).rexp'.sub analyticAt_const)

/-- The coordinate map from the three-parameter cover to the material
chart is analytic and returns the material mark at the origin. -/
theorem material_cover_regular (o v A : V) :
    (∀ z,AnalyticAt ℝ (materialCoverMap o v A) z) ∧ materialCoverMap o v A 0=o := by
  constructor
  · intro z;apply analyticAt_pi_iff.mpr;intro i
    exact analyticAt_const.add ((principal_clock_shift_analytic (v i) (A i) _).comp ((principalCoverRead i).analyticAt z))
  · ext i;simp [materialCoverMap,principal_clock_shift_zero]

/-- Setting the common time to zero recovers the actual two-clock chart. -/
theorem material_cover_section (o v A : V) (s t : ℝ) :
    materialCoverMap o v A ![s,t,0]=principalClockPoint o v A (s,t) := by
  ext i;fin_cases i <;> simp +decide [materialCoverMap,principalCoverRead,principalClockPoint,basisVector,principal_clock_shift_zero]

/-- The differential of the three-clock map is diagonal in the cover
coframe; each entry is the instantaneous affine coordinate velocity. -/
theorem material_cover_derivative (o v A z h : V) (i : Fin 3) :
    fderiv ℝ (materialCoverMap o v A) z h i =
      (v i+A i*principalClockShift (v i) (A i) (principalCoverRead i z))*principalCoverRead i h := by
  have reg:=(material_cover_regular o v A).1 z
  have scalar:=((principal_clock_shift_derivative (v i) (A i) (principalCoverRead i z)).hasFDerivAt.comp z
    (principalCoverRead i).hasFDerivAt).const_add (o i)
  have eq := (hasFDerivAt_pi'.mp reg.differentiableAt.hasFDerivAt i).unique scalar
  simpa [mul_comm] using DFunLike.congr_fun eq h

/-- On the physical neighborhood the three diagonal velocity factors are
the actual components of the common similarity at the image point. -/
theorem physical_material_cover_derivative {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    let o:=F.base.coords
    let C:=materialCoverMap o (X o) (fun i=>netAxisRate L X γ i o)
    ∀ᶠ z in 𝓝 0,∀ h i,fderiv ℝ C z h i=X (C z) i*principalCoverRead i h := by
  let o:=F.base.coords
  let A:=fun i=>netAxisRate L X γ i o
  let C:=materialCoverMap o (X o) A
  have cont : Tendsto C (𝓝 0) (𝓝 o) := (material_cover_regular o (X o) A).2 ▸
    ((material_cover_regular o (X o) A).1 0).continuousAt.tendsto
  filter_upwards [cont.eventually (physical_common_field_affine inj net law)] with z hz
  intro h i
  rw [material_cover_derivative,hz i]
  simp [C,o,A,materialCoverMap]

/-- Positive marked speeds make the material coordinate differential
injective at the mark, so the parameterization has full rank there. -/
theorem material_cover_injective_at_zero (o v A : V) (nz : ∀ i,v i≠0) :
    Function.Injective (fderiv ℝ (materialCoverMap o v A) 0) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro h zero
  apply principal_cover_separates
  intro i
  have eq:=congrFun zero i
  change fderiv ℝ (materialCoverMap o v A) 0 h i=0 at eq
  rw [material_cover_derivative] at eq
  simpa [principal_clock_shift_zero,nz] using eq
end
end Ericksen.OneTwist
