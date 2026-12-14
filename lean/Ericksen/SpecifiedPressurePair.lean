import Ericksen.RankLaurentExtraction

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- A specified pair of physical Poisson constants with the two pressure
rows on the material germ. The flux uses the same inverse constant. -/
def realizedPressurePair {d : V} (f : BasedFrame d) (p q : V) (S U : ℝ) : Prop :=
  ∀ᶠ x in 𝓝 f.chart.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
    let T:=pullMetric (placed f.chart)
    sphereRadiusLaplacian (placed f.chart) p q r E+6*radiusRatio (placed f.chart) p q r E 0 0=S ∧
    inverseConeFlux T p r E=U ∧ regularFrameSystem T p r E (diagonal d).trace (diagonal d).adjugate.trace S U

/-- Every regular ray satisfies the compatibility identities and realizes
the slopes of the specified pressure laws on the original germ. -/
theorem regular_ray_for_pressure_pair {d : V} (f : BasedFrame d) (p q : V) (S U : ℝ)
    (eu : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (x-p)=placed f.chart x-q)
    (all : realizedPressurePair f p q S U) :
      ∀ᶠ x in 𝓝 f.chart.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
        let T:=pullMetric (placed f.chart)
        let L:=(diagonal d).trace
        let K:=(diagonal d).adjugate.trace
        let w:=rankCoordinates T p r E
        w∈regularRankValues L K → sphereRankCompatibility L K S U w.1 w.2 ∧ realizesRankSlopes T p r E L K S U := by
  let F:=placed f.chart;let T:=pullMetric F;let L:=(diagonal d).trace;let K:=(diagonal d).adjugate.trace
  obtain ⟨N,op,mem,sub,vol⟩:=f.inc.1
  have data : ∀ᶠ z in 𝓝 f.chart.base.coords,ContDiffAt ℝ 3 F z ∧ (T z).det=1 ∧ (T z).trace=L ∧ (T z).adjugate.trace=K := by
    filter_upwards [op.mem_nhds mem,based_material_trace_pair f] with z hz tr
    have rg:=f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds (sub hz))
    have det : (chartJac F z).det=1:=by rw [chartJac_eq (F:=F) (rg.differentiableAt (by simp))];exact vol z hz
    exact ⟨rg.of_le (by decide),by simp [T,pullMetric,det_mul,det],congrArg (fun v : Pair=>v 0) tr,congrArg (fun v : Pair=>v 1) tr⟩
  filter_upwards [eventually_eventually_nhds.mpr data,eventually_eventually_nhds.mpr eu,eventually_eventually_nhds.mpr all] with x met law sys
  intro r hr E ort pt
  dsimp only
  intro good
  have coord:=physical_rank_coordinates T p hr E ort
  change rankCoordinates T p r E=(coneReading T p (p+r • E 0),(coneSpeed T p (p+r • E 0))^2) at coord
  rw [←pt] at coord
  have gr : (coneReading T p x,(coneSpeed T p x)^2)∈regularRankValues L K:=coord ▸ good
  have rr : 0<coneRadius p x:=by rw [pt,(cone_radius_ray p hr E ort).1];exact hr
  have sv : 0<coneSpeed T p x:=by
    have ps : 0<(coneSpeed T p x)^2:=gr.2.1
    have nn : 0≤coneSpeed T p x:=Real.sqrt_nonneg _;nlinarith
  have me:=met.self_of_nhds
  have R:=cone_frame_regular T p x rr sv (cone_pull_metric_regular me.1)
  have obs : ContinuousAt (fun z=>(coneReading T p z,coneSpeed T p z^2)) x:=R.1.continuousAt.prodMk (R.2.2.1.continuousAt.pow 2)
  have gnear:=obs.tendsto.eventually ((regular_rank_values_open L K).mem_nhds gr)
  have near:=((cone_radial_regular p x rr).1.continuousAt.tendsto.eventually (eventually_gt_nhds rr)).and
      (R.2.2.1.continuousAt.tendsto.eventually (eventually_gt_nhds sv))
  have sy (z : V) : (T z).transpose=T z:=by ext;exact pullMetric_symmetric ..
  constructor
  · rw [coord]
    apply rank_compatibility_of_speeds T p x L K S U (materialSphereShear T p) rr sv (cone_pull_metric_regular me.1)
      (material_shear_regular T p x rr sv (cone_pull_metric_regular me.1) gr.1) (sphere_reading_rates p q x rr sv me.1 law) gr
    · filter_upwards [met,sys,near,gnear] with z m h n g
      obtain ⟨ort',pt',_⟩:=cone_frame_orthogonal T p z n.1 n.2
      exact canonical_cramer_equations T p z L K S U n.1 n.2 (cone_pull_metric_regular m.1) g (sy z) m.2.1 m.2.2.1 m.2.2.2
        (h _ n.1 _ ort' pt').2.2
    · apply physical_sphere_bochner p q x S rr sv me.1 law
      exact sys.mono fun z h r hr E oe pe=>(h r hr E oe pe).1
  · apply regular_value_realizes_slopes T p r E ort L K S U good (sy _) (pt ▸ me.2.1) (pt ▸ me.2.2.1) (pt ▸ me.2.2.2)
    intro B ob row
    exact (sys.self_of_nhds r hr B ob (by rw [row];exact pt)).2.2

/-- Every angular neighborhood of an adapted rank-two ray has a regular
open subimage for the supplied physical pressure pair. -/
theorem open_image_for_pressure_pair {d : V} (f : BasedFrame d) (p q : V) (S U : ℝ)
    (eu : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (x-p)=placed f.chart x-q)
    (all : realizedPressurePair f p q S U) :
      ∀ᶠ x in 𝓝 f.chart.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
        let T:=pullMetric (placed f.chart)
        let G:=sphereGram T p r E
        0<angularCovector G 0 → angularCovector G 1=0 → gradientSpeedRate (circleGram T p r E 1)≠0 →
        ∀ V₀ ∈ 𝓝 (0 : ℝ × ℝ),∃ W : Set (ℝ × ℝ),IsOpen W ∧ W.Nonempty ∧ W⊆regularRankValues (diagonal d).trace (diagonal d).adjugate.trace ∧
        ∀ w∈W,sphereRankCompatibility (diagonal d).trace (diagonal d).adjugate.trace S U w.1 w.2 ∧
          ∃ z∈V₀,angularRankMap T p r E z=w ∧ realizesRankSlopes T p r (rankChartFrame E z) (diagonal d).trace (diagonal d).adjugate.trace S U := by
  have cr:=regular_ray_for_pressure_pair f p q S U eu all
  let F:=placed f.chart
  let T:=pullMetric F
  let L:=(diagonal d).trace
  let K:=(diagonal d).adjugate.trace
  obtain ⟨N,op,mem,sub,vol⟩:=f.inc.1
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
