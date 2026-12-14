import Ericksen.FixedMeridianReadings

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- Embed the physical meridian coordinates in the three fixed material
Cartesian coordinates centered at y, using the positive radius as unit. -/
def meridianOffset (y q : P) : V :=
  ∑ b,((y 0)⁻¹ • (q b-y b)) • basisVector (meridianAxis b)

/-- The derivative of the embedding sends each normalized meridian field at
the base to the corresponding unit Cartesian input. -/
theorem meridian_offset_derivative (y : P) (hy : y 0≠0) :
    meridianOffset y y=0 ∧ DifferentiableAt ℝ (meridianOffset y) y ∧
      ∀ b,fderiv ℝ (meridianOffset y) y (meridianInputField b y)=basisVector (meridianAxis b) := by
  let π := fun b => (ContinuousLinearMap.proj b : P →L[ℝ] ℝ)
  have diff := HasFDerivAt.sum (u:=Finset.univ) fun b _ =>
    (((π b).hasFDerivAt (x:=y)).sub_const (y b) |>.const_smul (y 0)⁻¹).smul_const (basisVector (meridianAxis b))
  refine ⟨by simp [meridianOffset],diff.differentiableAt,fun b => ?_⟩
  change fderiv ℝ (fun q : P => ∑ i,((y 0)⁻¹ • (π i q-y i)) • basisVector (meridianAxis i)) y _=_
  rw [diff.fderiv]
  fin_cases b <;> simp [π,meridianInputField,Fin.sum_univ_two,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,Pi.basisFun_apply,Pi.single_apply,hy]

/-- In material coordinates the embedded point is exactly the affine physical slice. -/
theorem source_meridian_offset {d : V} (f : BasedFrame d) (s : Generator 0) (y q : P) (hy : y 0≠0) :
    let D : Mat := physicalDirections f s (y 0)
    f.chart.base.coords+y 0 • Cartesian.linear D.transpose (meridianOffset y q)=sourceMeridianSlice f s y q := by
  intro D
  have col (a : Fin 3) : Cartesian.linear D.transpose (basisVector a)=D a := by
    ext j; simp [Cartesian.linear_apply,mulVec,dotProduct,basisVector]
  unfold meridianOffset sourceMeridianSlice
  rw [map_sum,Finset.smul_sum]; congr 1
  apply Finset.sum_congr rfl; intro b _
  rw [map_smul,col,smul_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ hy,one_mul]
  fin_cases b <;> rfl

/-- In equal length units, the derivative of the normalized placement sends
a unit coordinate to the derivative of the original placement on that ruler column. -/
theorem normalized_placement_column {d : V} (f : BasedFrame d) (D : Mat) {r : ℝ} (hr : r≠0) (z : V)
    (df : DifferentiableAt ℝ (placed f.chart) (f.chart.base.coords+r • Cartesian.linear D.transpose z)) (a : Fin 3) :
    fderiv ℝ (cartesianPlacement f r D) z (basisVector a)=
      fderiv ℝ (placed f.chart) (f.chart.base.coords+r • Cartesian.linear D.transpose z) (D a) := by
  let L := Cartesian.linear D.transpose
  have inner := (L.hasFDerivAt (x:=z)).const_smul r |>.const_add f.chart.base.coords
  have full := ((df.hasFDerivAt.comp z inner).sub_const f.point).const_smul r⁻¹
  have col : L (basisVector a)=D a := by ext j; simp [L,Cartesian.linear_apply,mulVec,dotProduct,basisVector]
  rw [show fderiv ℝ (cartesianPlacement f r D) z=_ from full.fderiv]
  simp [ContinuousLinearMap.comp_apply,col,hr,smul_smul]

/-- The fixed-basis Gram of the normalized placement restricts to the Gram
of the original deformation along the physical meridian, as a germ. -/
theorem meridian_placement_strain {d : V} (f : BasedFrame d) (s : Generator 0) (y : P) (hy : y 0≠0) :
    let D : Mat := physicalDirections f s (y 0)
    let P := cartesianPlacement f (y 0) D
    ∀ᶠ q in 𝓝 y,∀ i j,placementStrain P (meridianOffset y q) i j=
      sourceGram f D (sourceMeridianSlice f s y q) i j := by
  intro D P
  have tend : Tendsto (sourceMeridianSlice f s y) (𝓝 y) (𝓝 f.chart.base.coords) := source_meridian_slice_mark f s y ▸
    (source_meridian_slice_smooth f s y).continuous.continuousAt.tendsto
  filter_upwards [tend.eventually (f.chart.openSource.mem_nhds f.chart.hasBase)] with q h
  have dx := (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds h)).differentiableAt (by simp)
  have col (a : Fin 3) := normalized_placement_column f D hy (meridianOffset y q)
    (by rw [source_meridian_offset f s y q hy]; exact dx) a
  intro i j
  unfold placementStrain sourceGram; rw [col,col,source_meridian_offset f s y q hy]

/-- On the actual matched germ a normalized radial or axial strain derivative
is precisely a first Cartesian component of the based third-order observation. -/
theorem meridian_strain_is_cartesian {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (b : Fin 2) (i j : Fin 3) :
    lieReading (stateStrain d G i j) (stateField d G b) x=(readCartesianState d G x).1.1.2 (meridianAxis b) i j := by
  obtain ⟨f,s,t,r,hr,ss,_,hg,_,pure,_,push,rad,_,_,rfl⟩ := mem
  subst G
  let G := dot s.spin s.spin
  let y : P := ![r,0]
  let D : Mat := physicalDirections f s r
  let P := cartesianPlacement f r D
  let C := placementStrain P
  obtain ⟨Ξ,mark,diff,fields,gram⟩ := fixed_meridian_patch f s t y hr pos inj ss pure push
  have offset := meridian_offset_derivative y hr.ne'
  have both := meridian_placement_strain f s y hr.ne'
  let π := (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V)
  have eq : stateStrain d G i j ∘ Ξ =ᶠ[𝓝 y] (π ∘ C) ∘ meridianOffset y :=
    (gram.and both).mono fun _ h => (h.1 i j).trans (h.2 i j).symm
  have cm := cartesian_placement_smooth f r D
  have reg (a : Fin 3) : DifferentiableAt ℝ (fun z => fderiv ℝ P z (basisVector a)) 0 :=
    (cm.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl |>.clm_apply (differentiableAt_const _)
  have dC : DifferentiableAt ℝ C 0 := by
    apply differentiableAt_pi.mpr; intro a; apply differentiableAt_pi.mpr; intro b'
    change DifferentiableAt ℝ (fun z => ∑ c,fderiv ℝ P z (basisVector a) c * fderiv ℝ P z (basisVector b') c) 0
    exact DifferentiableAt.sum (u:=Finset.univ) fun c _ => (((ContinuousLinearMap.proj c : V →L[ℝ] ℝ).differentiableAt.comp _ (reg a)).mul
      ((ContinuousLinearMap.proj c : V →L[ℝ] ℝ).differentiableAt.comp _ (reg b')))
  have start : DifferentiableAt ℝ (stateStrain d G i j) (Ξ y) := (scalar_poly_analytic (strainPoly d G i j) (Ξ y)).differentiableAt
  have ζ := eq.fderiv_eq (𝕜:=ℝ)
  have dπ : DifferentiableAt ℝ (π ∘ C) (meridianOffset y y) := by rw [offset.1]; exact π.differentiableAt.comp _ dC
  rw [fderiv_comp _ start diff,fderiv_comp _ dπ offset.2.1] at ζ
  have dir := DFunLike.congr_fun ζ (meridianInputField b y)
  simp only [ContinuousLinearMap.comp_apply,fields,offset.2.2,offset.1,mark] at dir
  rw [fderiv_comp _ π.differentiableAt dC,π.fderiv,ContinuousLinearMap.comp_apply] at dir
  rw [physical_cartesian_reading f s t hr ss pure pos inj push rad]
  exact dir

end
end Ericksen.Plane.CylinderModes
