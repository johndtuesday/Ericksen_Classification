import Ericksen.PressureMeridianFluxGerm

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- Cartesian divergence is the sum of the three directional diagonal
entries in any fixed orthonormal cylindrical ruler. -/
theorem pressure_divergence_in_ruler {U : V → V} {x : V} (du : DifferentiableAt ℝ U x)
    (D : Mat) (ort : D.transpose*D=1) :
    vectorDiv U x=∑ i,(D.mulVec (fderiv ℝ U x (D i))) i := by
  change (chartJac U x).trace=_
  rw [chartJac_eq du]
  have tr : (D*jac U x*D.transpose).trace=(jac U x).trace := by rw [trace_mul_cycle,ort,one_mul]
  rw [←tr]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mat_action,mulVec_mulVec]
  rfl

/-- The angular derivative of the material speed current contributes its
radial component divided by the physical source radius. -/
theorem pressure_angular_divergence_entry {d : V} (f : BasedFrame d) (s t : Generator 0)
    {r : ℝ} (hr : 0<r) (ss : s.spin≠0) (sp : dot s.spin s.translation=0) (push : forwardMatch f s t) :
    let D : Mat := physicalDirections f s r
    let U := piolaFlux (placed f.chart) (pressureSpeedGradient t)
    let x := f.chart.base.coords
    r*(D.mulVec (fderiv ℝ U x (D 1))) 1=(D.mulVec (U x)) 0 := by
  intro D U x
  let ω := Real.sqrt (dot s.spin s.spin)
  have wp : 0<ω := Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (s.spin i)))
    (fun e => ss (dotProduct_self_eq_zero.mp e.symm)))
  have eq := pressure_piola_angular_derivative f s t push
  change fderiv ℝ U x (s.field x)=s.rotation (U x) at eq
  rw [←spin_times_angular f s hr.ne' ss,map_smul] at eq
  have skew := s.skew (D 1) (U x)
  rw [show s.rotation (D 1)= -ω • D 0 from (ruler_rotation_columns f s hr.ne' ss sp).2.1,←eq] at skew
  change dotProduct ((-ω) • D 0) (U x)+dotProduct (D 1) ((ω*r) • fderiv ℝ U x (D 1))=0 at skew
  rw [smul_dotProduct,dotProduct_smul] at skew
  simp only [smul_eq_mul] at skew
  apply mul_left_cancel₀ wp.ne'
  change ω*(r*dotProduct (D 1) (fderiv ℝ U x (D 1)))=ω*dotProduct (D 0) (U x)
  linear_combination skew

/-- Differentiate the rebased flux in the physical radial or axial direction.
Only the radial direction differentiates the explicit radius weight. -/
theorem pressure_meridian_flux_derivative {d : V} {G : ℝ} {f : BasedFrame d} {s : Generator 0}
    {y : P} {Ξ : P → AugmentedIndex → ℝ} {U : V → V} (hy : 0<y 0)
    (di : DifferentiableAt ℝ Ξ y) (du : DifferentiableAt ℝ U f.chart.base.coords)
    (fields : ∀ b,fderiv ℝ Ξ y (meridianInputField b y)=stateField d G b (Ξ y))
    (flux : ∀ᶠ q in 𝓝 y,∀ i,G*(q 0)*pressureSpeedFlux d G i (Ξ q)=
      (∏ j,d j)*(Matrix.mulVec (physicalDirections f s (y 0)) (U (sourceMeridianSlice f s y q))) i)
    (b : Fin 2) (i : Fin 3) :
    let D : Mat := physicalDirections f s (y 0)
    G*((if b=0 then pressureSpeedFlux d G i (Ξ y) else 0)+lieReading (pressureSpeedFlux d G i) (stateField d G b) (Ξ y))
      =(∏ j,d j)*(D.mulVec (fderiv ℝ U f.chart.base.coords (D (meridianAxis b)))) i := by
  intro D
  let X := sourceMeridianSlice f s y
  let v := meridianInputField b y
  let P₀ := (ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ)
  let L := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).comp (Cartesian.linear D)
  let g := pressureSpeedFlux d G i
  have atX : X y=f.chart.base.coords := source_meridian_slice_mark ..
  have dx := (source_meridian_slice_smooth f s y).differentiable (by norm_num : 1≤(2:WithTop ℕ∞)) y
  have source : fderiv ℝ X y v=(y 0) • D (meridianAxis b) := by
    change fderiv ℝ X y (y 0 • chartBasis b)=_
    rw [map_smul,source_meridian_slice_derivative]; fin_cases b <;> rfl
  have weight : P₀ v=(if b=0 then y 0 else 0) := by fin_cases b <;> simp [P₀,v,meridianInputField,Pi.basisFun_apply]
  have left := (P₀.hasFDerivAt.const_mul G).mul ((pressure_speed_flux_analytic d G i (Ξ y)).differentiableAt.hasFDerivAt.comp y di.hasFDerivAt)
  have right := (L.hasFDerivAt.comp y (((atX.symm ▸ du).hasFDerivAt).comp y dx.hasFDerivAt)).const_mul (∏ j,d j)
  have eq : (fun q => G*(q 0)*g (Ξ q)) =ᶠ[𝓝 y] fun q => (∏ j,d j)*L (U (X q)) := flux.mono fun q h => h i
  have rate := DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) v
  rw [show fderiv ℝ (fun q => G*(q 0)*g (Ξ q)) y=_ from left.fderiv,
    show fderiv ℝ (fun q => (∏ j,d j)*L (U (X q))) y=_ from right.fderiv] at rate
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    smul_eq_mul,weight,atX,P₀,ContinuousLinearMap.proj_apply] at rate
  change G*y 0*fderiv ℝ g (Ξ y) (fderiv ℝ Ξ y v)+g (Ξ y)*(G*(if b=0 then y 0 else 0))=
    (∏ j,d j)*L (fderiv ℝ U f.chart.base.coords (fderiv ℝ X y v)) at rate
  rw [show fderiv ℝ Ξ y v=_ from fields b,source,map_smul,map_smul] at rate
  simp only [smul_eq_mul] at rate
  change G*((if b=0 then g (Ξ y) else 0)+fderiv ℝ g (Ξ y) (stateField d G b (Ξ y)))= (∏ j,d j)*L (fderiv ℝ U f.chart.base.coords (D (meridianAxis b)))
  apply mul_left_cancel₀ hy.ne'
  split_ifs at * <;> linear_combination rate

/-- On every actual fixed-data state the normalized squared-speed divergence
equals the Euclidean target Laplacian times the fixed strain determinant. -/
theorem actual_meridian_speed_divergence : ActualMeridianSpeedDivergence := by
  intro d pos inj G H k l x mem
  obtain ⟨f,s,t,r,hr,ss,ts,hg,hh,sp,tp,push,rad,_,_,rfl⟩ := mem
  subst G; subst H
  let y : P := ![r,0]
  let D : Mat := physicalDirections f s r
  let U := piolaFlux (placed f.chart) (pressureSpeedGradient t)
  let x := f.chart.base.coords
  let G := dot s.spin s.spin
  let K := ∏ j,d j
  obtain ⟨Ξ,mark,di,fields,flux⟩ := pressure_flux_rebased_patch f s t y hr ss ts sp tp pos inj push rad
  have du := pressure_piola_differentiable _ t f.chart.hasBase
  have read (b : Fin 2) (i : Fin 3) := pressure_meridian_flux_derivative (s:=s) hr di du fields flux b i
  have one := read 0 0; have two := read 1 2
  have ang := pressure_angular_divergence_entry f s t hr ss sp push
  have tr := pressure_divergence_in_ruler du D (mul_eq_one_comm.mp ((gram_unit_matrix _).mp (physical_directions_gram f s hr ss sp pos inj rad)))
  rw [pressure_material_speed_divergence _ f.inc.1,Fin.sum_univ_three] at tr
  have val := flux.self_of_nhds 0
  rw [source_meridian_slice_mark] at val
  let g := pressureSpeedFlux d G
  let R := stateField d G 0; let S := stateField d G 1
  change G*(g 0 (Ξ y)+lieReading (g 0) R (Ξ y))=K*(D.mulVec (fderiv ℝ U x (D 0))) 0 at one
  change G*(0+lieReading (g 2) S (Ξ y))=K*(D.mulVec (fderiv ℝ U x (D 2))) 2 at two
  change G*r*g 0 (Ξ y)=K*(D.mulVec (U x)) 0 at val
  change r*(D.mulVec (fderiv ℝ U x (D 1))) 1=(D.mulVec (U x)) 0 at ang
  have middle : G*g 0 (Ξ y)=K*(D.mulVec (fderiv ℝ U x (D 1))) 1 := by
    apply mul_left_cancel₀ hr.ne'; linear_combination val-K*ang
  change 4*dot t.spin t.spin=(D.mulVec (fderiv ℝ U x (D 0))) 0+(D.mulVec (fderiv ℝ U x (D 1))) 1+(D.mulVec (fderiv ℝ U x (D 2))) 2 at tr
  change Ξ y=normMark f t r at mark
  rw [←mark]
  change G*(2*g 0 (Ξ y)+lieReading (g 0) R (Ξ y)+lieReading (g 2) S (Ξ y))=4*dot t.spin t.spin*K
  linear_combination one+middle+two-K*tr

end
end Ericksen.Plane.CylinderModes
