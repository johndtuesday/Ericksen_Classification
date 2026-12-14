import Ericksen.CanonicalPressureSlopes

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- A regular physical ray satisfies the two rational compatibility
equations for the same pressure constants as its realized Cramer slopes. -/
theorem matched_regular_rank_identities {d : V} (f : BasedFrame d) {k : ℝ} (nk : k≠0)
    (D J : Generator k) (sd : D.spin=0) (sj : J.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=J.field (placed f.chart x)) :
    ∃ p q S U,D.field p=0 ∧ J.field q=0 ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
        let T:=pullMetric (placed f.chart)
        let L:=(diagonal d).trace
        let K:=(diagonal d).adjugate.trace
        let w:=rankCoordinates T p r E
        w∈regularRankValues L K → sphereRankCompatibility L K S U w.1 w.2 ∧ realizesRankSlopes T p r E L K S U := by
  obtain ⟨p,q,S,U,dp,jq,_,all⟩:=matched_pure_dilation_system_B f nk D J sd sj push
  obtain ⟨p',q',d',j',eu⟩:=pure_dilation_euler_germ f nk D J sd sj push
  obtain ⟨_,_,ud,_⟩:=D.unique_center nk;obtain ⟨_,_,uj,_⟩:=J.unique_center nk
  have pe:p'=p:=(ud _ d').trans (ud _ dp).symm
  have qe:q'=q:=(uj _ j').trans (uj _ jq).symm
  subst p';subst q'
  let F:=placed f.chart;let T:=pullMetric F;let L:=(diagonal d).trace;let K:=(diagonal d).adjugate.trace
  obtain ⟨N,op,mem,sub,vol⟩:=f.inc.1
  have data : ∀ᶠ z in 𝓝 f.chart.base.coords,ContDiffAt ℝ 3 F z ∧ (T z).det=1 ∧ (T z).trace=L ∧ (T z).adjugate.trace=K := by
    filter_upwards [op.mem_nhds mem,based_material_trace_pair f] with z hz tr
    have rg:=f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds (sub hz))
    have det : (chartJac F z).det=1:=by rw [chartJac_eq (F:=F) (rg.differentiableAt (by simp))];exact vol z hz
    exact ⟨rg.of_le (by decide),by simp [T,pullMetric,det_mul,det],congrArg (fun v : Pair=>v 0) tr,congrArg (fun v : Pair=>v 1) tr⟩
  refine ⟨p,q,S,U,dp,jq,?_⟩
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

end
end Ericksen.Plane.Dilation
