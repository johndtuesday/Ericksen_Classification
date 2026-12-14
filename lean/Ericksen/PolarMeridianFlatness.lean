import Ericksen.PolarRadiusRates

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm

/-- A coarse radius trace and a derivative vanishing like distance to the
power a imply the improved power 1+a. Values at the missing endpoint are arbitrary. -/
theorem polar_meridian_improvement (H : ℝ→ℝ) {e b a K t θ : ℝ} (pole : e=0 ∨ e=Real.pi)
    (pa : 0<a) (pk : 0≤K) (inside : θ∈Ioo 0 Real.pi) (near : |θ-e|≤t)
    (rows : ∀ u∈Ioo 0 Real.pi,|u-e|≤t → DifferentiableAt ℝ H u ∧
      |deriv H u|≤K*|u-e|^a ∧ |H u-b|≤K*|u-e|^(2*a)) :
    |H θ-b|≤K*|θ-e|^(1+a) := by
  let J:=Ioo 0 Real.pi ∩ uIcc θ e
  have cv : Convex ℝ J:=(convex_Ioo ..).inter (convex_Icc ..)
  have member : θ∈J:=⟨inside,left_mem_uIcc⟩
  have dist (u) (hu : u∈J) : |u-e|≤|θ-e| ∧ |θ-u|≤|θ-e|:=by
    obtain ⟨h₁,h₂⟩:=hu
    rcases pole with h|h
    · rw [h,uIcc_of_ge inside.1.le] at h₂;rw [h];rcases h₂ with ⟨lo,hi⟩
      simp only [sub_zero,abs_of_nonneg lo,abs_of_nonneg inside.1.le,abs_of_nonneg (sub_nonneg.mpr hi)];constructor <;> linarith
    · rw [h,uIcc_of_le inside.2.le] at h₂;rw [h];rcases h₂ with ⟨lo,hi⟩
      simp only [abs_of_nonpos (sub_nonpos.mpr hi),abs_of_nonpos (sub_nonpos.mpr inside.2.le),abs_of_nonpos (sub_nonpos.mpr lo)];constructor <;> linarith
  have endpoint : e∈closure J:=by
    rcases pole with h|h
    · have sub : Ioo 0 θ⊆J:=fun u hu=>⟨⟨hu.1,hu.2.trans inside.2⟩,by
          rw [h,uIcc_of_ge inside.1.le];exact ⟨hu.1.le,hu.2.le⟩⟩
      apply closure_mono sub;rw [closure_Ioo inside.1.ne,h];exact ⟨le_rfl,inside.1.le⟩
    · have sub : Ioo θ Real.pi⊆J:=fun u hu=>⟨⟨inside.1.trans hu.1,hu.2⟩,by
          rw [h,uIcc_of_le inside.2.le];exact ⟨hu.1.le,hu.2.le⟩⟩
      apply closure_mono sub;rw [closure_Ioo inside.2.ne,h];exact ⟨inside.2.le,le_rfl⟩
  have atJ (u) (hu : u∈J):=rows u hu.1 ((dist _ hu).1.trans near)
  let M:=K*|θ-e|^a
  have pm : 0≤M:=mul_nonneg pk (Real.rpow_nonneg (abs_nonneg _) _)
  have lip (u) (hu : u∈J) : |H θ-H u|≤M*|θ-e| := by
    have mv:=cv.norm_image_sub_le_of_norm_hasDerivWithin_le (f':=deriv H)
      (fun v hv=>(atJ _ hv).1.hasDerivAt.hasDerivWithinAt)
      (fun v hv=>show ‖deriv H v‖≤M from (atJ _ hv).2.1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (dist _ hv).1 pa.le) pk)) hu member
    exact mv.trans (mul_le_mul_of_nonneg_left (dist _ hu).2 pm)
  have closed : IsClosed {u : ℝ | |H θ-b|≤M*|θ-e|+K*|u-e|^(2*a)} :=
    isClosed_le continuous_const (continuous_const.add (continuous_const.mul
      ((Real.continuous_rpow_const (by linarith : 0≤2*a)).comp (continuous_id.sub continuous_const).abs)))
  have incl : J⊆{u : ℝ | |H θ-b|≤M*|θ-e|+K*|u-e|^(2*a)}:=by
    intro u hu
    exact (abs_sub_le (H θ) (H u) b).trans (add_le_add (lip u hu) (atJ _ hu).2.2)
  have lim:=closure_minimal incl closed endpoint
  change |H θ-b|≤M*|θ-e|+K*|e-e|^(2*a) at lim
  simp only [sub_self,abs_zero,Real.zero_rpow (show 2*a≠0 by positivity),mul_zero,add_zero] at lim
  rw [Real.rpow_add' (abs_nonneg _) (by linarith : 1+a≠0),Real.rpow_one]
  dsimp only [M] at lim;linarith

/-- The meridional derivative of the squared shell radius is the actual
chart differential applied to a Euclidean-unit tangent, at every lifted label. -/
theorem polar_meridional_radius_read {d} (c : MaterialCircleBand) (p : V) (U : Mat)
    (ort : U.transpose*U=1) (G : shellStrip→V) (z : shellStrip) (f : BasedFrame d)
    (mark : f.chart.base.coords=materialShellMark c.sourceCenter U 1 z)
    (agree : G =ᶠ[𝓝 z] placed f.chart ∘ materialShellMark c.sourceCenter U 1) :
    let w:=U.mulVec (polarDirections z.val.1 z.val.2 1)
    dot w (f.chart.base.coords-c.sourceCenter)=0 ∧ readingLength w=1 ∧
      HasDerivAt (fun θ=>placedRadiusSq id p (materialAngularValue G θ z.val.2))
        (fderiv ℝ (placedRadiusSq (placed f.chart) p) f.chart.base.coords w) z.val.1 := by
  intro w
  have eq : f.chart.base.coords-c.sourceCenter=U.mulVec (polarDirections z.val.1 z.val.2 0):=by simp [mark,materialShellMark,shellPoint]
  have rows:=polar_directions_orthogonal U ort z.val.1 z.val.2
  refine ⟨by rw [eq];simpa [w] using sphere_row_dot rows 1 0,?_,?_⟩
  · have unit : dotProduct w w=1:=by simpa [w] using sphere_row_dot rows 1 1
    simp [readingLength,unit]
  · let F:=placed f.chart
    have df : DifferentiableAt ℝ F f.chart.base.coords:=(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by decide)
    have path:=((Cartesian.linear U).hasFDerivAt.comp_hasDerivAt _ (polar_meridian_jets z.val.1 z.val.2).1).const_add c.sourceCenter
    have hit : f.chart.base.coords=c.sourceCenter+(Cartesian.linear U) (polarDirections z.val.1 z.val.2 0):=by simpa [materialShellMark,shellPoint] using mark
    have jac:=(placed_radius_differentiable p df).hasFDerivAt
    rw [hit] at jac ⊢
    have m:=jac.comp_hasDerivAt _ path
    apply m.congr_of_eventuallyEq
    have same:=material_angular_value_germ _ U 1 z _ agree
    have slice:=(continuousAt_id.tendsto.prodMk_nhds (tendsto_const_nhds (x:=z.val.2))).eventually same
    exact slice.mono fun u hu=>by simpa [placedRadiusSq,shellPoint,Cartesian.linear_apply] using congrArg (fun v=>dot (v-p) (v-p)) hu

/-- On the oriented unit source section a blocked pole has a single principal
stretch, first-order flat squared radius, and the predicted spherical differential.
The exponent is selected at the spectrum before the pole, cover or representatives. -/
theorem nonremovable_spectral_flatness {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (prod : (∏ i,d i)=1) :
    ∃ N : ℕ,1≤N ∧ ∀ (c : MaterialCircleBand) (p : V) (U : Mat) (ω e : ℝ)
      (S : C(shellStrip,AmbientGerm (id : V→V))) (G : shellStrip→V),
      c.spatial.field p=0 → U.transpose*U=1 → U.det=1 → c.material.spin=ω • U.mulVec (basisVector 2) →
      (e=0 ∨ e=Real.pi) → (∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z)) →
      (∀ z (F : V→V),S z∈graph F univ → G =ᶠ[𝓝 z] F ∘ materialShellMark c.sourceCenter U 1) →
      ¬polarCapExtends d c U 1 e S → ∃ i : Fin 3,∃ K>0,∃ η>0,
        polarSpectralRates d c U 1 e S G N i K η ∧ polarDifferentialRate d c p U e S ((N:ℝ)⁻¹) K η ∧
        ∀ z : shellStrip,|z.val.1-e|≤η → |placedRadiusSq id p (G z)-d i|≤K*|z.val.1-e|^(1+(N:ℝ)⁻¹) := by
  obtain ⟨N,pn,rate⟩:=fixed_label_polar_rates pos inj prod
  refine ⟨N,pn,?_⟩;intro c p U ω e S G ctr ort det spin pole phys read obs
  obtain ⟨i,K,pk,η,ph,raw⟩:=rate c U 1 e S G ort zero_lt_one pole phys read obs
  obtain ⟨L,pl,t,pt,th,diff,coarse⟩:=polar_radius_preliminary pos inj c p ctr U ort det spin pole S G phys read obs pn pk ph raw
  let a:=(N:ℝ)⁻¹
  have pa : 0<a:=inv_pos.mpr (by exact_mod_cast (show 0<N by omega))
  refine ⟨i,max K L,pk.trans_le (le_max_left ..),t,pt,?_,?_,?_⟩
  · intro z f m rep s near
    obtain ⟨least,h,j,k⟩:=raw z f m rep (near.trans th)
    exact ⟨least,h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (abs_nonneg _) _)),
      j.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (abs_nonneg _) _)),
      k.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (abs_nonneg _) _))⟩
  · intro z f m rep near w tan unit
    exact (diff z f m rep near w tan unit).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (abs_nonneg _) _))
  · intro z near
    let H:=fun u=>placedRadiusSq id p (materialAngularValue G u z.val.2)
    have eq (x : shellStrip) : materialAngularValue G x.val.1 x.val.2=G x:=by simp [materialAngularValue,dif_pos x.property]
    have est:=polar_meridian_improvement H (b:=d i) pole pa pl.le z.property.1 near (by
      intro u hu hz
      let x : shellStrip:=⟨(u,z.val.2),hu,mem_univ _⟩
      obtain ⟨f,m,_,_,rep⟩:=section_marked_rep c (S x) (phys x).1 (phys x).2
      obtain ⟨tan,unit,mer⟩:=polar_meridional_radius_read c p U ort G x f m (read x _ rep)
      refine ⟨mer.differentiableAt,mer.deriv ▸ diff x f m rep hz _ tan unit,?_⟩
      change |placedRadiusSq id p (materialAngularValue G x.val.1 x.val.2)-d i|≤_
      rw [eq x];exact coarse x hz)
    dsimp only [H] at est;rw [eq z] at est
    exact est.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (abs_nonneg _) _))

end
end Ericksen.Plane.Dilation
