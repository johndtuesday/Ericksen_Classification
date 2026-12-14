import Ericksen.RotationAngularForm
import Ericksen.CylinderAxialSpeedResponse

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- At every point of the based affine meridian patch, the unscaled input
directions are the same two Cartesian ruler vectors. -/
theorem slice_ruler_inputs {d : V} (f : BasedFrame d) (s : Generator 0) (y q : P) (b : Fin 2) :
    fderiv ℝ (sourceMeridianSlice f s y) q (meridianInputField b q)=
      q 0 • physicalDirections f s (y 0) (meridianAxis b) := by
  let v := sourceMeridianDirection s f.chart.base.coords (y 0) (signedRulerVolume (radiusRulers f (y 0) 0).2.2.1)
  have der := (HasFDerivAt.sum (u:=Finset.univ) fun j _ =>
    (((ContinuousLinearMap.proj j : P →L[ℝ] ℝ).hasFDerivAt (x:=q)).sub_const (y j)).smul_const (v j)).const_add f.chart.base.coords
  change fderiv ℝ (fun x : P => f.chart.base.coords + ∑ j,(x j-y j) • v j) q ((q 0) • chartBasis b)=_
  rw [map_smul,show fderiv ℝ (fun x : P => f.chart.base.coords + ∑ j,(x j-y j) • v j) q=_ from der.fderiv]; congr 1
  fin_cases b <;> simp [ContinuousLinearMap.sum_apply,chartBasis,Pi.basisFun_apply,Pi.single_apply,v,physicalDirections,meridianAxis]

/-- The normalized angular covector on the two physical meridian fields in
source-angle units. Its denominator is strictly positive on actual states. -/
def relativeAngle (d : V) (G : ℝ) (b : Fin 2) (x : AugmentedIndex → ℝ) :=
  stateStrain d G 1 (meridianAxis b) x/stateStrain d G 1 1 x

/-- The angular covector is an analytic function of the state at positive angular strain. -/
theorem relative_angle_analytic (d : V) (G : ℝ) (b : Fin 2) {x} (nz : stateStrain d G 1 1 x≠0) :
    AnalyticAt ℝ (relativeAngle d G b) x := (scalar_poly_analytic _ _).div (scalar_poly_analytic _ _) nz

/-- On the flat material meridian, contraction of the actual target angular
form reads the mixed strain divided by the angular diagonal and source speed. -/
theorem meridian_rotation_form {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (hy : 0<y 0) (ss : s.spin≠0) (pure : dot s.spin s.translation=0) (push : forwardMatch f s t)
    (b : Fin 2) :
    let D := physicalDirections f s (y 0)
    let X := sourceMeridianSlice f s y
    let F := placedMeridianSlice f s y
    let ω := Real.sqrt (dot s.spin s.spin)
    ∀ᶠ q in 𝓝 y, ω*rotationForm t F (meridianInputField b) q =
      sourceGram f D (X q) 1 (meridianAxis b)/sourceGram f D (X q) 1 1 := by
  intro D X F ω
  have sg : 0<dot s.spin s.spin := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => ss (dotProduct_self_eq_zero.mp e.symm))
  have src : Tendsto X (𝓝 y) (𝓝 f.chart.base.coords) := source_meridian_slice_mark f s y ▸
    (source_meridian_slice_smooth f s y).continuous.continuousAt.tendsto
  filter_upwards [src.eventually push,src.eventually (f.chart.openSource.mem_nhds f.chart.hasBase),
    (continuousAt_apply (i:=0) (x:=y)).eventually (lt_mem_nhds hy)] with q h m hq
  let L := fderiv ℝ (placed f.chart) (X q)
  have df : DifferentiableAt ℝ (placed f.chart) (X q) := (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds m)).differentiableAt (by simp)
  have col : fderiv ℝ F q (meridianInputField b q)=q 0 • L (D (meridianAxis b)) := by
    change fderiv ℝ (placed f.chart ∘ X) q _=_
    rw [fderiv_comp _ df ((source_meridian_slice_smooth f s y).contDiffAt.differentiableAt (by decide)),
      ContinuousLinearMap.comp_apply,slice_ruler_inputs,map_smul]
  have vel : (ω*q 0) • D 1=s.field (X q) := by
    rw [slice_pure_velocity f s y q hy.ne' sg.ne' pure,←spin_times_angular f s hy.ne' ss,smul_smul]
    congr 1; dsimp [ω]; field_simp [hy.ne']; ring
  have img : (ω*q 0) • L (D 1)=t.field (F q) := by rw [←map_smul,vel]; exact h
  change ω*(dotProduct (t.field (F q)) _/dotProduct (t.field (F q)) (t.field (F q)))=_
  rw [←img,col,smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul,sourceGram]
  change ω*((ω*q 0*(q 0*dotProduct (L (D 1)) (L (D (meridianAxis b)))))/
    (ω*q 0*(ω*q 0*dotProduct (L (D 1)) (L (D 1)))))=_
  by_cases z : dotProduct (L (D 1)) (L (D 1))=0
  · change _=_/dotProduct (L (D 1)) (L (D 1)); simp [z]
  · change _=dotProduct (L (D 1)) (L (D (meridianAxis b)))/dotProduct (L (D 1)) (L (D 1))
    field_simp [z,hq.ne',show ω≠0 from (Real.sqrt_pos.mpr sg).ne']; ring

/-- The actual normalized angular covector satisfies R(angle_z)−Z(angle_r)=angle_z.
The right side is the bracket term of the two normalized source fields. -/
theorem actual_angular_closure {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) :
    lieReading (relativeAngle d G 1) (stateField d G 0) x-
      lieReading (relativeAngle d G 0) (stateField d G 1) x=relativeAngle d G 1 x := by
  have pb := physical_strain_diagonal_pos pos inj mem 1
  obtain ⟨f,s,t,r,hr,ss,_,hg,_,sp,tp,push,_,_,_,mark⟩ := mem
  subst G; subst x
  let G := dot s.spin s.spin
  let x := normMark f t r
  let y : P := ![r,0]
  let F := placedMeridianSlice f s y
  let v := meridianInputField
  let ω := Real.sqrt G
  obtain ⟨Ξ,base,dΞ,fields,gram⟩ := fixed_meridian_patch f s t y hr pos inj ss sp push
  have eq (i : Fin 2) : relativeAngle d G i ∘ Ξ =ᶠ[𝓝 y] fun q => ω*rotationForm t F (v i) q := by
    filter_upwards [gram,meridian_rotation_form f s t y hr ss sp push i] with q h a
    exact (congrArg₂ (·/·) (h 1 (meridianAxis i)) (h 1 1)).trans a.symm
  have sg : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => ss (dotProduct_self_eq_zero.mp e.symm))
  have away : speedSq t (F y)≠0 := by
    rw [show F y=f.point from placed_meridian_slice_mark ..,←physical_speed_reading f s t hr ss pos inj push]
    exact mul_ne_zero (mul_ne_zero sg.ne' (pow_ne_zero _ hr.ne')) pb.ne'
  have dF := placed_meridian_slice_smooth f s y
  have smoothArm (i : Fin 2) : DifferentiableAt ℝ (rotationForm t F (v i)) y := by
    let A := t.field ∘ F; let B := fun q => fderiv ℝ F q (v i q)
    have field : HasFDerivAt t.field t.rotation (F y) := by simpa [Generator.field] using t.rotation.hasFDerivAt.add_const t.translation
    have da : DifferentiableAt ℝ A y := field.differentiableAt.comp _ (dF.differentiableAt (by decide))
    have db : DifferentiableAt ℝ B y := ((dF.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)).clm_apply (v i).differentiableAt
    have num : DifferentiableAt ℝ (fun q => dot (A q) (B q)) y := DifferentiableAt.sum (u:=Finset.univ) fun n _ => (differentiableAt_pi.mp da n).mul (differentiableAt_pi.mp db n)
    have den : DifferentiableAt ℝ (fun q => dot (A q) (A q)) y := DifferentiableAt.sum (u:=Finset.univ) fun n _ => (differentiableAt_pi.mp da n).mul (differentiableAt_pi.mp da n)
    have iv := (hasDerivAt_inv away).comp_hasFDerivAt y den.hasFDerivAt
    simpa only [rotationForm,div_eq_mul_inv] using num.mul iv.differentiableAt
  have rate (i b : Fin 2) : lieReading (relativeAngle d G i) (stateField d G b) x =
      ω*fderiv ℝ (rotationForm t F (v i)) y (v b y) := by
    have h := DFunLike.congr_fun ((eq i).fderiv_eq (𝕜:=ℝ)) (v b y)
    have nz : stateStrain d G 1 1 (Ξ y)≠0 := by rw [base]; exact pb.ne'
    rw [fderiv_comp _ (relative_angle_analytic _ _ _ nz).differentiableAt dΞ,
      fderiv_const_mul (smoothArm i),ContinuousLinearMap.comp_apply,fields,base] at h
    exact h
  have baseEq := (eq 1).self_of_nhds
  change relativeAngle d G 1 (Ξ y)=_ at baseEq; rw [base] at baseEq
  change relativeAngle d G 1 x=_ at baseEq
  change lieReading (relativeAngle d G 1) (stateField d G 0) x-lieReading (relativeAngle d G 0) (stateField d G 1) x=_
  rw [rate,rate,baseEq,←mul_sub]
  congr 1
  have closed := pulled_rotation_closed t tp F (v 0) (v 1) y dF (v 0).differentiableAt (v 1).differentiableAt away
  rw [meridian_input_bracket] at closed
  exact closed

end
end Ericksen.Plane.CylinderModes
