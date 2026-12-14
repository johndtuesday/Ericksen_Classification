import Ericksen.PitchedPressureJetTests

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- The offset derivative is linear in an affine family of analytic scalar
readings when the parameter is held fixed during spatial differentiation. -/
theorem affine_offset_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : V × E → ℝ) (a : Fin 3) (p : ℝ) (q : V × MaterialJet E)
    (df : DifferentiableAt ℝ f (q.1,q.2.1)) (dg : DifferentiableAt ℝ g (q.1,q.2.1)) :
    offsetPartial (fun z=>f z+p*g z) a q=offsetPartial f a q+p*offsetPartial g a q := by
  unfold offsetPartial
  have der := (df.hasFDerivAt.add (dg.hasFDerivAt.const_smul p)).fderiv
  change fderiv ℝ (fun z=>f z+p*g z) _=_ at der
  rw [der]; rfl

/-- The coefficient of the signed normalized source pitch in each of the
pressure tests. The transverse curl rows have no explicit pitch term. -/
def axialPressureRow : PressureTest → StrainThree → ℝ
  | .slope b,j => forceReading b 2 j.1.1
  | .slopeD b i,j => offsetPartial (fun y : V × StrainOne=>forceReading b 2 y.2) i (0,j.1)
  | .slopeDD b i k,j => offsetPartial (offsetPartial (fun y : V × StrainOne=>forceReading b 2 y.2) i) k (0,j)
  | .curl _ _,_ | .curlD _ _ _,_ => 0

/-- The pitch coefficient in each pressure equation is analytic in the third jet. -/
theorem axial_pressure_row_analytic (row : PressureTest) (j : StrainThree) : AnalyticAt ℝ (axialPressureRow row) j := by
  have A (b : Bool) (q : V × StrainOne) : AnalyticAt ℝ (fun y : V × StrainOne=>forceReading b 2 y.2) q :=
    (force_reading_analytic b 2 q.2).comp analyticAt_snd
  cases row with
  | slope b => exact (force_reading_analytic b 2 _).comp (analyticAt_fst.comp analyticAt_fst)
  | slopeD b i => exact (offset_partial_analytic _ i (A b _)).comp (analyticAt_const.prod analyticAt_fst)
  | slopeDD b i k => exact (offset_partial_analytic _ k (offset_partial_analytic _ i (A b _))).comp (analyticAt_const.prod analyticAt_id)
  | curl | curlD => exact analyticAt_const

/-- The complete nonlinear tests are affine in the explicit screw pitch,
at fixed Cartesian strain jet. This includes both differentiated slope laws. -/
theorem pitched_pressure_row_affine (G p : ℝ) (row : PressureTest) (j : StrainThree) :
    pitchedPressureRow G p row j=pressureJetRow G row j+p*axialPressureRow row j := by
  let g (b : Bool) := fun y : V × StrainOne=>forceReading b 2 y.2
  have ag (b) (q : V × StrainOne) : AnalyticAt ℝ (g b) q := (force_reading_analytic b 2 q.2).comp analyticAt_snd
  have one (b i q) := affine_offset_partial (movingSlope G b) (g b) i p q
    (moving_slope_analytic G b _).differentiableAt (ag b _).differentiableAt
  cases row with
  | slope b => simp [pitchedPressureRow,pressureJetRow,axialPressureRow,slopeReading,pitchedMovingSlope,movingSlope]
  | slopeD b i => exact one b i _
  | slopeDD b i k =>
    have eq : offsetPartial (pitchedMovingSlope G p b) i=fun q=>offsetPartial (movingSlope G b) i q+p*offsetPartial (g b) i q :=
      funext (one b i)
    simp only [pitchedPressureRow,pressureJetRow,axialPressureRow]
    rw [eq]
    exact affine_offset_partial _ _ k p _ (offset_partial_analytic _ _ (moving_slope_analytic G b _)).differentiableAt
      (offset_partial_analytic _ _ (ag b _)).differentiableAt
  | curl | curlD => simp [pitchedPressureRow,pressureJetRow,axialPressureRow]

/-- On the full pitched ideal tangent at a pure cylinder, the first
variation of each ordinary pressure row is exactly minus the source-pitch
variation times its axial coefficient. This differentiates actual identities
and does not require an integrating curve for the tangent vector. -/
theorem pitched_pressure_first_variation {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} (v : AugmentedIndex → ℝ)
    (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) (row : PressureTest) :
    let o := pureCoreInclusion v
    let J := screwCartesianJet d G 1
    fderiv ℝ (pressureJetRow G row) (J o) (fderiv ℝ J o u.val)+u.val (.inr 0)*axialPressureRow row (J o)=0 := by
  intro o J
  let p := (ContinuousLinearMap.proj (Sum.inr 0 : AugmentedIndex ⊕ Fin 2) : E₂₂ →L[ℝ] ℝ)
  have jreg : AnalyticAt ℝ J o := analyticAt_fst.comp (pitched_jet_reading_analytic d G o)
  have a := (pressure_jet_analytic G row (J o)).comp (f:=J) (x:=o) jreg
  have b := (axial_pressure_row_analytic row (J o)).comp (f:=J) (x:=o) jreg
  have eq : (fun x=>pressureJetRow G row (J x)+p x*axialPressureRow row (J x)) =ᶠ[𝓝[screwLocus d G H k l] o] fun _=>pressureJetRhs k l row := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (pitched_pressure_row_affine G _ row _).symm.trans (actual_pitched_pressure_rows pos inj hx row)
  have h := scalar_tangent_identity u.property (a.add ((p.analyticAt o).mul b)) analyticAt_const eq
  rw [fderiv_const] at h
  have der := (a.differentiableAt.hasFDerivAt.add (p.hasFDerivAt.mul b.differentiableAt.hasFDerivAt)).fderiv
  change fderiv ℝ (fun x=>(pressureJetRow G row ∘ J) x + p x*(axialPressureRow row ∘ J) x) o u.val=0 at h
  rw [der] at h
  change fderiv ℝ (pressureJetRow G row ∘ J) o u.val + (p o*fderiv ℝ (axialPressureRow row ∘ J) o u.val +
    axialPressureRow row (J o)*p u.val)=0 at h
  rw [fderiv_comp o (pressure_jet_analytic G row _).differentiableAt jreg.differentiableAt] at h
  simpa only [show p o=0 from rfl,zero_mul,zero_add,mul_comm (axialPressureRow row (J o))] using h

end
end Ericksen.Plane.CylinderModes
