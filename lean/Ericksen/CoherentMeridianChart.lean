import Ericksen.CartesianMeridianSection

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- The target section obtained by applying the given deformation to the
affine Cartesian slice in the material ruler. -/
def placedMeridianSlice {d : V} (f : BasedFrame d) (s : Generator 0) (y : P) : P → V :=
  placed f.chart ∘ sourceMeridianSlice f s y

theorem placed_meridian_slice_mark {d : V} (f : BasedFrame d) (s : Generator 0) (y : P) :
    placedMeridianSlice f s y y = f.point := by
  unfold placedMeridianSlice; rw [Function.comp_apply,source_meridian_slice_mark]; rfl

theorem placed_meridian_slice_smooth {d : V} (f : BasedFrame d) (s : Generator 0) (y : P) :
    ContDiffAt ℝ 2 (placedMeridianSlice f s y) y := by
  have c : ContDiffAt ℝ 2 (placed f.chart) (sourceMeridianSlice f s y y) := by
    rw [source_meridian_slice_mark]; exact (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide)
  exact c.comp y (source_meridian_slice_smooth f s y).contDiffAt

/-- The forward deformation takes every material ruler column to the
corresponding target principal vector. -/
theorem placed_material_column {d : V} (f : BasedFrame d) (r : ℝ) (j : Fin 3) :
    fderiv ℝ (placed f.chart) f.chart.base.coords ((radiusRulers f r 0).2.2.1 j) = eigenFrame d f.axes j f.point := by
  let c := f.chart
  have mem := c.mapsTo _ c.hasBase
  have base : inverseCoord c f.point=c.base.coords := congrArg Material.coords (c.leftInv _ c.hasBase)
  have left : placed c ∘ inverseCoord c =ᶠ[𝓝 f.point] id := Filter.mem_of_superset
    (c.openTarget.mem_nhds mem) fun z hz => congrArg Current.coords (c.rightInv _ hz)
  have df := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).differentiableAt (by simp)
  have di := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds mem)).differentiableAt (by simp)
  have chain := left.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (show DifferentiableAt ℝ (placed c) (inverseCoord c f.point) by rw [base]; exact df) di,
    base,fderiv_id] at chain
  rw [radius_material_column]
  have equal := DFunLike.congr_fun chain ((radiusRulers f r 0).2.1 j)
  simpa [radiusRulers,chartReading,c] using equal

theorem placed_meridian_slice_derivative {d : V} (f : BasedFrame d) (s t : Generator 0) (u : V)
    (y : P) (hy : 0 < y 0) (pos : ∀ i,0 < d i) (inj : Function.Injective d)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (vel : s.field f.chart.base.coords=∑ i,u i • (radiusRulers f (y 0) 0).2.2.1 i) (b : Fin 2) :
    let z := (dilation (y 0) f.state,fun k => u k / y 0)
    let v := meridianComponents (dot s.spin s.spin) (Real.sqrt (dot s.spin s.spin)) b z
    fderiv ℝ (placedMeridianSlice f s y) y (chartBasis b) = ∑ i,v i • eigenFrame d f.axes i f.point := by
  intro z v
  let A : Mat := (radiusRulers f (y 0) 0).2.2.1
  let Vb := sourceMeridianDirection s f.chart.base.coords (y 0) (signedRulerVolume A) b
  have eq : A.mulVec Vb = v := physical_meridian_components f s t u (y 0) hy pos inj push vel b
  have coord (i) : rulerCoords (fun _ => 1) A Vb i = v i := by
    rw [←eq]; simp [rulerCoords,mulVec,dotProduct_comm,dotProduct]
    apply Finset.sum_congr rfl; intro j _; ring
  have exp := ruler_expansion (fun _ => 1) A (radius_ruler_mark f hy pos inj).2.1.2.2.1 (fun _ => one_ne_zero) Vb
  simp_rw [coord] at exp
  have diff : DifferentiableAt ℝ (placed f.chart) (sourceMeridianSlice f s y y) := by
    rw [source_meridian_slice_mark]; exact (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by simp)
  rw [placedMeridianSlice,fderiv_comp y diff ((source_meridian_slice_smooth f s y).differentiable (by decide) y),
    ContinuousLinearMap.comp_apply,source_meridian_slice_mark,source_meridian_slice_derivative]
  change fderiv ℝ (placed f.chart) f.chart.base.coords Vb = _
  rw [←exp,map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (congrArg (v i • ·) (placed_material_column f (y 0) i))

/-- A local overlap condition for the raw readings. It asks for equality
of functions near the mark with readings of this one physical chart. -/
def MeridianChartAgreement {d : V} (f : BasedFrame d) (S : P → Vec 17) (u : P → V)
    (s t : Generator 0) (y : P) : Prop :=
  S =ᶠ[𝓝 y] chartMeridianState f ∘ placedMeridianSlice f s y ∧
  u =ᶠ[𝓝 y] chartMeridianVelocity f t ∘ placedMeridianSlice f s y

/-- Agreement with one signed chart gives the two raw coordinate jets and
C² regularity. The only physical matching equation is the rigid-motion germ. -/
theorem chart_agreement_meridian_jets {d : V} (g : P → BasedFrame d) (u : P → V)
    (s t : Generator 0) (y : P) (hy : 0 < y 0) (pos : ∀ i,0 < d i) (inj : Function.Injective d)
    (agree : MeridianChartAgreement (g y) (fun q => (g q).state) u s t y)
    (push : ∀ᶠ x in 𝓝 (g y).chart.base.coords,fderiv ℝ (placed (g y).chart) x (s.field x)=t.field (placed (g y).chart x))
    (vel : s.field (g y).chart.base.coords=∑ i,u y i • (radiusRulers (g y) (y 0) 0).2.2.1 i) :
    let S := fun q => (g q).state
    let Ξ := realAugmentedPoint ∘ rotationReading S u
    let G := dot s.spin s.spin
    ContDiffAt ℝ 2 Ξ y ∧ ∀ b, fderiv ℝ Ξ y (meridianInputField b y) =
      polynomialVelocity (if b = 0 then normalizedRadialPoly d G else normalizedAxialPoly d (Real.sqrt G)) (Ξ y) := by
  intro S Ξ G
  let f := g y
  let h := placedMeridianSlice f s y
  have base : h y = f.point := placed_meridian_slice_mark f s y
  obtain ⟨hs,hu⟩ := chart_meridian_regularity f t pos inj
  have reg := placed_meridian_slice_smooth f s y
  have regS := ((base ▸ hs : ContDiffAt ℝ 2 (chartMeridianState f) (h y)).comp y reg).congr_of_eventuallyEq agree.1
  have regU := ((base ▸ hu : ContDiffAt ℝ 2 (chartMeridianVelocity f t) (h y)).comp y reg).congr_of_eventuallyEq agree.2
  refine ⟨normalized_reading_contDiffAt S u y hy regS regU,?_⟩
  intro b
  let v := meridianComponents G (Real.sqrt G) b (rotationReading S u y)
  have dir : fderiv ℝ h y (chartBasis b) = ∑ i,v i • eigenFrame d f.axes i f.point :=
    placed_meridian_slice_derivative f s t (u y) y hy pos inj push vel b
  have chain {n : ℕ} (F : V → Vec n) (raw : P → Vec n) (hf : ContDiffAt ℝ 2 F f.point) (eq : raw =ᶠ[𝓝 y] F ∘ h) :
      fderiv ℝ raw y (chartBasis b) = ∑ i,v i • fderiv ℝ F f.point (eigenFrame d f.axes i f.point) := by
    rw [eq.fderiv_eq,fderiv_comp y ((base ▸ hf : ContDiffAt ℝ 2 F (h y)).differentiableAt (by decide))
      (reg.differentiableAt (by decide)),ContinuousLinearMap.comp_apply,base,dir,map_sum]
    simp only [map_smul]
  apply normalized_meridian_jets d g u G (Real.sqrt G) b y hy pos inj (regS.differentiableAt (by decide)) (regU.differentiableAt (by decide))
  · intro j
    rw [chain _ S hs agree.1]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg (v i * ·) ((chart_meridian_frame_jets f s t pos inj push i).1 j)
  · intro k
    have val : u y = chartMeridianVelocity f t f.point := by simpa only [Function.comp_apply,placed_meridian_slice_mark] using agree.2.self_of_nhds
    rw [chain _ u hu agree.2]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg (v i * ·) (by
      simpa only [val] using (chart_meridian_frame_jets f s t pos inj push i).2 k)

end
end Ericksen.Plane
