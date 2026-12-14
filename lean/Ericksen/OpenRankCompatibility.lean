import Ericksen.MaterialRankIdentities

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- On a germ of matched pure dilations every nearby adapted positive-radius
ray with nonzero transverse speed derivative has a genuine open regular
rank-two subimage, realized by that deformation with its unique slopes and both rational differential identities.
No nonvanishing of M or of the determinant at the ray is required. -/
theorem matched_rank_compatibility_patch {d : V} (f : BasedFrame d) {k : ℝ} (nk : k≠0)
    (D J : Generator k) (sd : D.spin=0) (sj : J.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=J.field (placed f.chart x)) :
    ∃ p q S U,D.field p=0 ∧ J.field q=0 ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
        let T:=pullMetric (placed f.chart)
        let G:=sphereGram T p r E
        0<angularCovector G 0 → angularCovector G 1=0 → gradientSpeedRate (circleGram T p r E 1)≠0 →
        ∀ V₀ ∈ 𝓝 (0 : ℝ × ℝ),∃ W : Set (ℝ × ℝ),IsOpen W ∧ W.Nonempty ∧ W⊆regularRankValues (diagonal d).trace (diagonal d).adjugate.trace ∧
        ∀ w∈W,sphereRankCompatibility (diagonal d).trace (diagonal d).adjugate.trace S U w.1 w.2 ∧
          ∃ z∈V₀,angularRankMap T p r E z=w ∧ realizesRankSlopes T p r (rankChartFrame E z) (diagonal d).trace (diagonal d).adjugate.trace S U := by
  obtain ⟨p,q,S,U,dp,jq,cr⟩:=matched_regular_rank_identities f nk D J sd sj push
  obtain ⟨p',q',d',j',eu⟩:=pure_dilation_euler_germ f nk D J sd sj push
  obtain ⟨_,_,ud,_⟩:=D.unique_center nk
  obtain ⟨_,_,uj,_⟩:=J.unique_center nk
  have pe:p'=p:=(ud _ d').trans (ud _ dp).symm
  have qe:q'=q:=(uj _ j').trans (uj _ jq).symm
  subst p';subst q'
  let F:=placed f.chart
  let T:=pullMetric F
  let L:=(diagonal d).trace
  let K:=(diagonal d).adjugate.trace
  obtain ⟨N,op,mem,sub,vol⟩:=f.inc.1
  refine ⟨p,q,S,U,dp,jq,?_⟩
  filter_upwards [op.mem_nhds mem,eventually_eventually_nhds.mpr cr,eventually_eventually_nhds.mpr eu] with x hx c e
  rintro r hr E ort rfl
  dsimp only
  intro pos zero nb V₀ Vmem
  let x:=p+r • E 0
  let w:=rankCoordinates T p r E
  let A:=angularRankMap T p r E
  let path:=fun z : ℝ × ℝ=>p+r • rankChartFrame E z 0
  have sx : ContDiffAt ℝ 2 F x := (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds (sub hx))).of_le (by decide)
  have mt (i j) : ContDiffAt ℝ 2 (fun z=>T z i j) x:=(material_gram_smooth _ (sub hx) i j).of_le (by decide)
  have sur : map A (𝓝 0)=𝓝 w:=physical_rank_two_image p q r hr E ort sx mt e pos zero nb
  have sm : Continuous path := by
    change Continuous (fun z : ℝ × ℝ=>p+r • (Real.cos z.2 • (Real.cos z.1 • E 0+Real.sin z.1 • E 1)+Real.sin z.2 • E 2))
    exact continuous_const.add (continuous_const.smul (((Real.continuous_cos.comp continuous_snd).smul (((Real.continuous_cos.comp continuous_fst).smul continuous_const).add ((Real.continuous_sin.comp continuous_fst).smul continuous_const))).add ((Real.continuous_sin.comp continuous_snd).smul continuous_const)))
  have at0 : path 0=x:=by simp [path,x,rankChartFrame,circle_ruler_zero]
  have tend:=sm.continuousAt (x:=0) |>.tendsto
  rw [at0] at tend
  let V₁:=V₀∩{z | ∀ B : Mat,B.transpose*B=1 → path z=p+r • B 0 →
    rankCoordinates T p r B∈regularRankValues L K → sphereRankCompatibility L K S U (rankCoordinates T p r B).1 (rankCoordinates T p r B).2 ∧ realizesRankSlopes T p r B L K S U}
  have mem₁ : V₁∈𝓝 (0 : ℝ × ℝ):=inter_mem Vmem ((tend.eventually c).mono fun z g=>g r hr)
  have interior : w∈interior (A '' V₁) := by
    apply mem_interior_iff_mem_nhds.mpr;rw [←sur]
    exact Filter.image_mem_map mem₁
  have dt : (chartJac F x).det=1:=by rw [chartJac_eq (sx.differentiableAt (by norm_num))];exact vol x hx
  have goodu : w.1≠0:=(positive_spherical_gram p r E ort (sx.differentiableAt (by norm_num)) dt).ne'
  have goods : 0<w.2:=by
    change 0<gradientSquare (sphereGram T p r E)
    change angularCovector (sphereGram T p r E) 1=0 at zero
    simp only [gradientSquare,Fin.sum_univ_two,zero,zero_pow (by decide : 2≠0),add_zero]
    exact sq_pos_of_pos pos
  obtain ⟨W,ow,im,regular,vert⟩:=regular_open_subimage A V₁ L K w.1 w.2 goodu goods interior
  obtain ⟨s,hs⟩:=vert
  refine ⟨W,ow,⟨_,hs⟩,regular,?_⟩
  intro z hz
  obtain ⟨t,ht,eq⟩:=im hz
  have gg : A t∈regularRankValues L K:=eq ▸ regular hz
  have h:=ht.2 _ (circle_ruler_orthogonal _ (circle_ruler_orthogonal E ort 0 t.1) 1 t.2) rfl gg
  change sphereRankCompatibility L K S U (A t).1 (A t).2 ∧ _ at h
  exact ⟨eq ▸ h.1,t,ht.1,eq,h.2⟩

end
end Ericksen.Plane.Dilation
