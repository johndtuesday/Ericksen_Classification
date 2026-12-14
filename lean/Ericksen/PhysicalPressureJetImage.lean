import Ericksen.OrbitPressureJets

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

/-- Pressure tests of orders one, two, and three. The last two constructors
test transverse closedness and the derivative of this same equation. -/
inductive PressureTest
  | slope (inverse : Bool)
  | slopeD (inverse : Bool) (i : Fin 3)
  | slopeDD (inverse : Bool) (i j : Fin 3)
  | curl (i j : Fin 3)
  | curlD (i j a : Fin 3)

/-- Scalar equation evaluated on the complete fixed Cartesian tensor jet at the mark. -/
def pressureJetRow (G : ℝ) : PressureTest → StrainThree → ℝ
  | .slope b,j => slopeReading G b j
  | .slopeD b i,j => offsetPartial (movingSlope G b) i (0,j.1)
  | .slopeDD b i k,j => offsetPartial (offsetPartial (movingSlope G b) i) k (0,j)
  | .curl a b,j => curlReading a b j.1
  | .curlD a b i,j => jetPartial (curlReading a b) i j

/-- Fixed slope values for the two undifferentiated laws; every other right hand side is zero. -/
def pressureJetRhs (k l : ℝ) : PressureTest → ℝ
  | .slope b => if b then l else k
  | _ => 0

/-- Every pressure test is real analytic as a function of the ambient Cartesian third jet. -/
theorem pressure_jet_analytic (G : ℝ) (row : PressureTest) (j : StrainThree) :
    AnalyticAt ℝ (pressureJetRow G row) j := by
  cases row with
  | slope b => exact slope_reading_analytic _ _ _
  | slopeD b i => exact (offset_partial_analytic _ _ (moving_slope_analytic _ _ _)).comp (analyticAt_const.prod analyticAt_fst)
  | slopeDD b i k =>
    have F (p : V × StrainTwo) : AnalyticAt ℝ (offsetPartial (movingSlope G b) i) p := offset_partial_analytic _ _ (moving_slope_analytic _ _ _)
    exact (offset_partial_analytic _ _ (F _)).comp (analyticAt_const.prod analyticAt_id)
  | curl a b => exact (curl_reading_analytic _ _ _).comp analyticAt_fst
  | curlD a b i => exact jet_partial_analytic _ _ (curl_reading_analytic _ _ _)

/-- A smooth measured Cartesian strain with a differentiable pressure germ
has vanishing forward force curl on a neighborhood. -/
theorem balanced_curl_germ (C : V → RulerColumns) (p : V → ℝ) {o : V}
    (smooth : ∀ᶠ z in 𝓝 o,ContDiffAt ℝ ∞ C z) (bal : pressureBalances C p o) (i j : Fin 3) :
    let J := extendJet (fun a _ => basisVector a) C
    (fun z => curlReading i j (extendJet (fun a _ => basisVector a) J z)) =ᶠ[𝓝 o] fun _ => 0 := by
  intro J
  have force (a : Fin 3) : forceReading false a ∘ J =ᶠ[𝓝 o] partialD a p := by
    filter_upwards [smooth,bal] with z ds pres
    exact (measured_force false C (ds.differentiableAt (by simp)) a).trans (pres.2 a)
  let L := fun z => ∑ a,forceReading false a (J z) • (ContinuousLinearMap.proj a : V →L[ℝ] ℝ)
  have primitive : ∀ᶠ z in 𝓝 o,HasFDerivAt p (L z) z := by
    filter_upwards [bal,Filter.eventually_all.mpr force] with z hb h
    apply hb.1.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext; intro v
    rw [differential_basis_sum]
    change _=(∑ a,forceReading false a (J z) • (ContinuousLinearMap.proj a : V →L[ℝ] ℝ)) v
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [show forceReading false a (J z)=_ from h a]; rfl
  filter_upwards [smooth,eventually_eventually_nhds.mpr primitive,(force i).eventuallyEq_nhds,(force j).eventuallyEq_nhds] with z sm hp hi hj
  have sj := physical_extend_smooth sm
  have reg : ContDiffAt ℝ 2 p z := contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨_,⟨_,hp,fun _ h => h⟩, ContDiffAt.sum fun a _ =>
      (((force_reading_analytic false a (J z)).contDiffAt.comp z (sj.of_le (by simp))).smul contDiffAt_const)⟩
  have sym := commutes_on_scalar (fun _ => basisVector i) (fun _ => basisVector j) p z
    reg (differentiableAt_const _) (differentiableAt_const _)
  change curlReading i j _=0
  rw [curlReading,jet_partial_chain _ J _ (force_reading_analytic _ _ _).differentiableAt (sj.differentiableAt (by simp)),
      jet_partial_chain _ J _ (force_reading_analytic _ _ _).differentiableAt (sj.differentiableAt (by simp)),hj.fderiv_eq,hi.fderiv_eq]
  simpa [partialD,along,bracket] using sym

/-- The two slopes, their ordered Cartesian derivatives through order two,
the transverse closedness law and all its first derivatives hold on every
actual fixed-data third jet. No stationarity or mixed-cylinder ansatz is used. -/
theorem actual_pressure_jet_rows {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (row : PressureTest) :
    pressureJetRow G row (readCartesianState d G x)=pressureJetRhs k l row := by
  obtain ⟨f,s,t,r,hr,ss,_,hg,_,pure,_,push,rad,fs,is,rfl⟩ := mem
  subst G; subst k; subst l
  let G := dot s.spin s.spin
  let D : Mat := physicalDirections f s r
  let C := placementStrain (cartesianPlacement f r D)
  let J := extendJet (fun a _ => basisVector a) C
  let T := extendJet (fun a _ => basisVector a) J
  have ort := mul_eq_one_comm.mp ((gram_unit_matrix _).mp (physical_directions_gram f s hr ss pure pos inj rad))
  have smooth := normalized_gram_smooth f hr.ne' D
  have sm1 : ∀ᶠ z in 𝓝 (0:V),ContDiffAt ℝ ∞ J z := smooth.mono fun _ h => physical_extend_smooth h
  have sm2 := physical_extend_smooth sm1.self_of_nhds
  have slopes := measured_slope_germ f s t hr ss pure pos inj push rad
  obtain ⟨p,bal⟩ := normalized_forward_pressure f hr.ne' D ort
  have curls := balanced_curl_germ C p smooth bal
  rw [physical_cartesian_reading f s t hr ss pure pos inj push rad]
  cases row with
  | slope b =>
    simpa [pressureJetRow,pressureJetRhs,slopeReading,movingSlope,measuredThirdJet,extendJet,J,G,D,C] using (slopes b).self_of_nhds
  | slopeD b i => exact (constant_offset_jets (movingSlope G b) J _ (moving_slope_analytic _ _) sm1 (slopes b) i i).1
  | slopeDD b i j => exact (constant_offset_jets (movingSlope G b) J _ (moving_slope_analytic _ _) sm1 (slopes b) i j).2
  | curl i j => exact (curls i j).self_of_nhds
  | curlD i j a =>
    change jetPartial (curlReading i j) a (extendJet _ T 0)=0
    rw [jet_partial_chain _ T _ (curl_reading_analytic _ _ _).differentiableAt (sm2.differentiableAt (by simp)),
      show fderiv ℝ (curlReading i j ∘ T) 0 = fderiv ℝ (fun _ : V => (0:ℝ)) 0 from (curls i j).fderiv_eq]; simp

/-- Linearizations of all the physical pressure equations annihilate the
image of the whole ideal tangent in the third jet, even at singular actual states. -/
theorem physical_pressure_jet_kernel {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G H k l : ℝ) (p : AugmentedIndex → ℝ) (row : PressureTest)
    {w} (image : w∈LinearMap.range (tangentStrainJet d G H k l p)) :
    fderiv ℝ (pressureJetRow G row) (readCartesianState d G p) w=0 := by
  obtain ⟨u,rfl⟩ := image
  have af := pressure_jet_analytic G row (readCartesianState d G p)
  have ac := read_cartesian_analytic d G p
  have eq : pressureJetRow G row ∘ readCartesianState d G =ᶠ[𝓝[actualLocus d G H k l] p]
      fun _ => pressureJetRhs k l row := by
    filter_upwards [self_mem_nhdsWithin] with x hx; exact actual_pressure_jet_rows pos inj hx row
  have dz := scalar_tangent_identity u.property (af.comp ac) analyticAt_const eq
  rw [fderiv_comp _ af.differentiableAt ac.differentiableAt] at dz
  simpa [tangentStrainJet] using dz

end
end Ericksen.Plane.CylinderModes
