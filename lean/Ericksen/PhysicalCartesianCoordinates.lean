import Ericksen.MaterialRulerGerm

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- Normalized physical placement with the material Cartesian ruler fixed at
the marked point. Domain coordinates measure lengths in units of r. -/
def cartesianPlacement {d : V} (f : BasedFrame d) (r : ℝ) (D : Mat) (z : V) : V :=
  r⁻¹ • (placed f.chart (f.chart.base.coords+r • Cartesian.linear D.transpose z)-f.point)

/-- The material position recorded by the physical radius ruler, in D coordinates. -/
def materialPosition (D : Mat) : RulerData →L[ℝ] V :=
  (Cartesian.linear D).comp (((ContinuousLinearMap.snd ℝ _ _).comp
    (ContinuousLinearMap.snd ℝ _ _)).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The origin is carried to the marked origin for every radius. -/
theorem cartesian_placement_zero {d : V} (f : BasedFrame d) (r : ℝ) (D : Mat) :
    cartesianPlacement f r D 0=0 := by simp [cartesianPlacement,BasedFrame.point,placed]

/-- The rescaled actual placement is smooth in a neighborhood of the mark. -/
theorem cartesian_placement_smooth {d : V} (f : BasedFrame d) (r : ℝ) (D : Mat) :
    ContDiffAt ℝ 2 (cartesianPlacement f r D) 0 := by
  let P := fun z : V => f.chart.base.coords+r • Cartesian.linear D.transpose z
  have sp : ContDiff ℝ 2 P := contDiff_const.add ((Cartesian.linear D.transpose).contDiff.const_smul r)
  have eq : P 0=f.chart.base.coords := by simp [P]
  have ap : ContDiffAt ℝ 2 (placed f.chart) (P 0) := by
    rw [eq]; exact (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide)
  exact ((ap.comp _ sp.contDiffAt).sub contDiffAt_const).const_smul _

/-- The ruler's recorded material position is the inverse of the normalized
physical placement as a germ, for positive r and an orthonormal fixed basis. -/
theorem material_position_inverse {d : V} (f : BasedFrame d) {r : ℝ} (hr : 0<r)
    (D : Mat) (unit : gram D (fun _ => 1)) :
    (materialPosition D ∘ radiusRulers f r) ∘ cartesianPlacement f r D =ᶠ[𝓝 (0:V)] id := by
  let P := fun z : V => f.chart.base.coords+r • Cartesian.linear D.transpose z
  have cont : Continuous P := continuous_const.add ((Cartesian.linear D.transpose).continuous.const_smul r)
  have near := cont.continuousAt.eventually (f.chart.openSource.mem_nhds
    (show P 0∈f.chart.source by simpa [P] using f.chart.hasBase))
  have inv (z : V) (hz : z∈f.chart.source) : inverseCoord f.chart (placed f.chart z)=z :=
    congrArg Material.coords (f.chart.leftInv z hz)
  have mark : inverseCoord f.chart f.point=f.chart.base.coords := inv _ f.chart.hasBase
  filter_upwards [near] with z hz
  change Cartesian.linear D (r⁻¹ • (inverseCoord f.chart (f.point+r • (r⁻¹ • (placed f.chart (P z)-f.point)))-inverseCoord f.chart f.point))=z
  have cancel (v : V) : f.point+(v-f.point)=v := by abel
  rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,cancel,inv _ hz,mark]
  simp only [P,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hr.ne',one_smul,Cartesian.linear_apply,mulVec_mulVec,
    (gram_unit_matrix D).1 unit,one_mulVec]

/-- Each material Cartesian input changes the recorded material point by
the appropriate Cartesian unit vector. -/
theorem material_input_position {d : V} (D : Mat) (T : V → RulerData) {y : V}
    (law : spatialLaw (cartesianRate d) T y) (unit : ∀ i,d i≠0) (sg : gram (T y).2.1 d)
    (mg : gram (inMaterialRuler D (T y)).2 (fun _ => 1)) (a : Fin 3) :
    fderiv ℝ (materialPosition D ∘ T) y (materialInputs D T a y)=basisVector a := by
  rw [((materialPosition D).hasFDerivAt.comp y (derivative_of_spatialLaw law)).fderiv,
    ContinuousLinearMap.comp_apply,materialInputs,map_sum,map_sum]
  simp only [map_smul,cartesianDifferential_director d unit _ sg]
  let A : Mat := (inMaterialRuler D (T y)).2
  have ort : A.transpose*A=1 := mul_eq_one_comm.mp ((gram_unit_matrix A).1 mg)
  funext b
  change (∑ i,A i a • A i) b=basisVector a b
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simpa [mul_apply,one_apply,basisVector,eq_comm] using congrArg (fun N : Mat => N a b) ort

/-- A derivative with specified preimages of three Cartesian unit vectors
is injective as an endomorphism of three-dimensional space. -/
theorem material_position_injective (L : V →L[ℝ] V) (b : Fin 3 → V) (eq : ∀ a,L (b a)=basisVector a) :
    Function.Injective L := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) rfl).2
  intro v
  refine ⟨∑ a,v a • b a,?_⟩
  change L (∑ a,v a • b a)=v
  simp only [map_sum,map_smul,eq]
  funext i; simp [Finset.sum_apply,basisVector,Pi.smul_apply]

/-- The forward Cartesian derivative carries every fixed material coordinate
axis to the physical input used to prolong the strain. -/
theorem cartesian_placement_inputs {d : V} (f : BasedFrame d) {r : ℝ} (hr : 0<r)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (D : Mat) (ort : gram D (fun _ => 1)) :
    let T := radiusRulers f r
    let P := cartesianPlacement f r D
    ∀ᶠ z in 𝓝 (0:V), DifferentiableAt ℝ P z ∧ ∀ a,fderiv ℝ P z (basisVector a)=materialInputs D T a (P z) := by
  intro T P
  have sm := cartesian_placement_smooth f r D
  have atMark : Tendsto P (𝓝 (0:V)) (𝓝 (0:V)) := by
    simpa only [cartesian_placement_zero] using sm.continuousAt.tendsto
  have dp := sm.eventually (by norm_num)
  filter_upwards [atMark.eventually (physical_ruler_laws f hr pos inj),
    (material_position_inverse f hr D ort).eventuallyEq_nhds,dp] with z h inverse smooth
  obtain ⟨law,sg,mg,_⟩ := h
  have diff : DifferentiableAt ℝ P z := smooth.differentiableAt (by simp)
  have deriv := material_input_position D T law (fun i => (pos i).ne') sg (material_ruler_orthogonal ort _ mg)
  have outer := (materialPosition D).differentiableAt.comp _ law.1
  have chain := inverse.fderiv_eq (𝕜:=ℝ)
  change fderiv ℝ ((materialPosition D ∘ T) ∘ P) z=fderiv ℝ id z at chain
  rw [fderiv_comp _ outer diff,fderiv_id] at chain
  refine ⟨diff,fun a => material_position_injective _ _ deriv ?_⟩
  rw [deriv]; exact DFunLike.congr_fun chain (basisVector a)

end
end Ericksen.Plane.CylinderModes
