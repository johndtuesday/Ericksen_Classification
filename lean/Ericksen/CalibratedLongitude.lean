import Ericksen.PhysicalOpenMeridian

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix Meridian

/-- Projection of the zero-longitude meridian section. -/
theorem radius_height_meridian (q : P) : radiusHeight (meridianEmbedding q)=q := by
  ext i; fin_cases i <;> rfl

/-- Derivative of a scaled meridian coordinate on either coordinate vector. -/
theorem scaled_meridian_partial (a : ℝ) (i j : Fin 2) (q : P) :
    partial₂ j (fun u : P => a*u i) q = a*(basisVector j i) := by
  unfold partial₂
  rw [show fderiv ℝ (fun u : P => a*u i) q=_ from
    (((ContinuousLinearMap.proj i : P →L[ℝ] ℝ).hasFDerivAt (x:=q)).const_mul a).fderiv]
  rfl

/-- The cylindrical parameter differential sends simultaneous radial
and height dilation with angular velocity h to Euler plus h rotations. -/
theorem cylinder_euler_column (q : V) (h : ℝ) :
    fderiv ℝ F3.source q ![q 0,h,q 2]=F3.source q+h • (axisRotation 1).field (F3.source q) := by
  rw [←mat_action,F3.source_jac,←mulVec_mulVec,axis_rotation_field]
  ext i; fin_cases i <;> simp [F3.scaleColumns,F3.rotation,F3.source,cyl,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

private theorem cylinder_injective_derivative (q : V) (reg : q 0≠0) : Function.Injective (fderiv ℝ F3.source q) := by
  have det : (jac F3.source q).det≠0 := by
    rw [F3.source_jac,det_mul,F3.rotation_det,one_mul]; simpa [F3.scaleColumns,det_fin_three] using reg
  have mat : (jac F3.source q).mulVec=fderiv ℝ F3.source q := funext (mat_action _ _)
  exact mat ▸ Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))

/-- The physical Euler law on the same meridian section as a calibrated
cylindrical lift determines the logarithmic radial derivative of its longitude. -/
theorem calibrated_phase_euler_at {f : V → V} {ψ : P → ℝ} {q : P} {a b k η : ℝ}
    (rad : a*q 0≠0) (df : DifferentiableAt ℝ f (meridianEmbedding q)) (ds : DifferentiableAt ℝ ψ q)
    (sec : f ∘ meridianEmbedding =ᶠ[𝓝 q] fun u => cyl (a*u 0) (ψ u) (b*u 1))
    (law : fderiv ℝ f (meridianEmbedding q) (meridianEmbedding q)=f (meridianEmbedding q)+η • (axisRotation k).field (f (meridianEmbedding q))) :
    fderiv ℝ ψ q q=k*η := by
  let H := fun u : P => (![a*u 0,ψ u,b*u 1]:V)
  let pr (i : Fin 2) := (ContinuousLinearMap.proj i : P →L[ℝ] ℝ)
  let A : P →L[ℝ] V := ContinuousLinearMap.pi ![a • pr 0,fderiv ℝ ψ q,b • pr 1]
  have dh : HasFDerivAt H A q := by
    apply hasFDerivAt_pi.mpr; intro i; fin_cases i
    exact (pr 0).hasFDerivAt.const_mul a
    exact ds.hasFDerivAt
    exact (pr 1).hasFDerivAt.const_mul b
  have eq : f ∘ meridianEmbedding =ᶠ[𝓝 q] F3.source ∘ H := sec
  have first := DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) q
  rw [fderiv_comp q df meridianEmbedding.differentiableAt, fderiv_comp q ((F3.source_smooth _).differentiableAt le_rfl) dh.differentiableAt,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,meridianEmbedding.fderiv,dh.fderiv,law] at first
  have val : f (meridianEmbedding q)=F3.source (H q) := eq.self_of_nhds
  have rates : η • (axisRotation k).field (F3.source (H q))=(k*η) • (axisRotation 1).field (F3.source (H q)) := by
    simp only [axial_rate_smul,mul_one,mul_comm]
  rw [val,rates,←cylinder_euler_column] at first
  exact congrFun ((cylinder_injective_derivative (H q) rad) first.symm) 1

/-- Once the meridian is linear on a germ, its calibrated lift has a
physical Euler drift and constant residual first-invariant energy. -/
theorem calibrated_local_longitude {d : V} {G : P → P} {k a b : ℝ} {p : P}
    (m : RealizedMeridianMark d G k p) (hp : 0<p 0) (ha : 0<a)
    (scales : ∀ᶠ q in 𝓝 p,G q=![a*q 0,b*q 1]) :
    ∃ ψ : P → ℝ, ContDiffAt ℝ 2 ψ p ∧
      (placed m.frame.chart ∘ F3.source =ᶠ[𝓝 (meridianEmbedding p)]
        quotientPlacement (fun q => a*q 0) (fun q => b*q 1) ψ k 1) ∧
      ∀ᶠ q in 𝓝 p, fderiv ℝ ψ q q=k*m.drift ∧
        (a*q 0)^2*((partial₂ 0 ψ q)^2+(partial₂ 1 ψ q)^2) =
          (diagonal d).trace-a^2-(a*k)^2-b^2 := by
  obtain ⟨_,_,ψ,cs,old⟩ := realized_cylindrical_phase m
  let R := fun q : P => a*q 0
  let Z := fun q : P => b*q 1
  let f := placed m.frame.chart
  let o := meridianEmbedding p
  have sectionMap : Tendsto radiusHeight (𝓝 o) (𝓝 p) := (radius_height_meridian p) ▸ radiusHeight.continuous.continuousAt.tendsto
  have agree : f ∘ F3.source =ᶠ[𝓝 o] quotientPlacement R Z ψ k 1 := by
    filter_upwards [old,sectionMap.eventually scales] with q h v
    have proj : radiusHeight q=![q 0,q 2] := by ext i; fin_cases i <;> rfl
    rw [proj] at v
    simpa [quotientPlacement,R,Z,v] using h
  have sec : f ∘ meridianEmbedding =ᶠ[𝓝 p] fun u => cyl (a*u 0) (ψ u) (b*u 1) := by
    filter_upwards [meridianEmbedding.continuous.continuousAt.eventually agree] with q h
    change f (F3.source (meridianEmbedding q)) = _ at h
    rw [source_meridian_section] at h
    have eta : (![q 0,q 1]:P)=q := by ext i; fin_cases i <;> rfl
    change f (meridianEmbedding q)=cyl (a*q 0) (k*0+1*ψ ![q 0,q 1]) (b*q 1) at h
    simpa only [eta,mul_zero,zero_add,one_mul] using h
  have tr : ∀ᶠ y in 𝓝 m.frame.point,(spatialB m.frame.chart y).trace=(diagonal d).trace := by
    filter_upwards [m.frame.frame] with y h; rw [h.2.2.1]; exact OrbitPair.trace_orthogonal _ _ h.2.1
  have mark : F3.source o=m.frame.chart.base.coords := (source_meridian_section p).trans m.mark.symm
  have fixed := polar_trace_of_spatial_germ (q:=o) hp mark agree tr
  have src : ∀ᶠ z in 𝓝 o,DifferentiableAt ℝ f z := by
    rw [show o=m.frame.chart.base.coords from m.mark.symm]
    filter_upwards [m.frame.chart.openSource.mem_nhds m.frame.chart.hasBase] with z h
    exact (m.frame.chart.smooth.contDiffAt (m.frame.chart.openSource.mem_nhds h)).differentiableAt (by norm_num)
  have law := m.dilation
  rw [m.mark] at law
  refine ⟨ψ,cs,agree,?_⟩
  filter_upwards [cs.eventually (by norm_num),sec.eventuallyEq_nhds,meridianEmbedding.continuous.continuousAt.eventually law,
    meridianEmbedding.continuous.continuousAt.eventually src,meridianEmbedding.continuous.continuousAt.eventually fixed,
    (continuousAt_apply (x:=p) (i:=0)).eventually (lt_mem_nhds hp)] with q csq sect e df ht hr
  have ds := csq.differentiableAt (by norm_num)
  refine ⟨calibrated_phase_euler_at (mul_pos ha hr).ne' df ds sect e,?_⟩
  have base := radius_height_meridian q
  have dR : DifferentiableAt ℝ R (radiusHeight (meridianEmbedding q)) := (differentiableAt_apply _ _).const_mul _
  have dZ : DifferentiableAt ℝ Z (radiusHeight (meridianEmbedding q)) := (differentiableAt_apply _ _).const_mul _
  rw [quotient_trace_reading k 1 dR dZ (base.symm ▸ ds),base] at ht
  simp [traceReading,R,Z,scaled_meridian_partial,basisVector,mul_div_right_comm,hr.ne'] at ht
  linear_combination (norm := ring_nf) ht

end
end Ericksen.Plane
