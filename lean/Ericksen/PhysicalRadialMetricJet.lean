import Ericksen.AngularStrainStationarity

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A linear matrix variation annihilates a fixed column in every direction
if it does so on one nonzero common scaling of an orthonormal basis. -/
theorem rank_radial_basis (A : V →L[ℝ] Mat) (E : Mat) (ort : E.transpose*E=1)
    {r : ℝ} (nr : r≠0) (e : V) (rows : ∀ j,(A (r • E j)).mulVec e=0) (h : V) :
    (A h).mulVec e=0 := by
  have z (j) : (A (E j)).mulVec e=0:=by
    have t:=rows j
    rw [map_smul,smul_mulVec_assoc] at t
    exact (smul_eq_zero.mp t).resolve_left nr
  conv_lhs => rw [sphere_row_expansion E ort h]
  simp [map_add,map_smul,add_mulVec,smul_mulVec_assoc,z]

/-- The unscaled Cartesian strain derivative in every direction annihilates
the radial unit vector at a regular physical ray with affine pressure laws. -/
theorem physical_radial_metric_jet {F : V → V} (p q x : V) (L K : ℝ)
    (hr : 0<coneRadius p x) (hv : 0<coneSpeed (pullMetric F) p x)
    (reg : ContDiffAt ℝ 3 F x) (eu : ∀ᶠ z in 𝓝 x,fderiv ℝ F z (z-p)=F z-q)
    (po : materialSpherePoisson F p q (2*L) x)
    (good : (coneReading (pullMetric F) p x,(coneSpeed (pullMetric F) p x)^2)∈regularRankValues L K)
    (vol : (pullMetric F x).det=1) (tr : (pullMetric F x).trace=L) (inv : (pullMetric F x).adjugate.trace=K)
    (sys : regularFrameSystem (pullMetric F) p (coneRadius p x) (coneFrame (pullMetric F) p x) L K (2*L) (2*K)) :
    ∀ h : V,(fderiv ℝ (pullMetric F) x h).mulVec (coneUnit p x)=0 := by
  let T:=pullMetric F;let B:=coneFrame T p x;let r:=coneRadius p x
  obtain ⟨ort,pt,_⟩:=cone_frame_orthogonal T p x hr hv
  have radial : r • B 0=x-p:=by change x=p+r • B 0 at pt;rw [pt];abel
  have tangents:=rank_angular_strain_stationary p q x L K hr hv reg eu po good vol tr inv sys
  apply rank_radial_basis _ B ort hr.ne'
  intro j
  fin_cases j
  · change (fderiv ℝ T x (r • B 0)).mulVec _=0
    rw [radial,rank_tensor_fderiv (pullMetric_diff F (reg.of_le (by decide))),centered_gram_radial (reg.of_le (by decide)) eu,zero_mulVec]
  · exact tangents 0
  · exact tangents 1

/-- Smoothness and the three measured strain invariants on the original
incompressible material neighborhood. -/
theorem rank_material_invariants {d : V} (f : BasedFrame d) :
    let F:=placed f.chart;let T:=pullMetric F
    ∀ᶠ z in 𝓝 f.chart.base.coords,ContDiffAt ℝ 3 F z ∧ (T z).det=1 ∧
      (T z).trace=(diagonal d).trace ∧ (T z).adjugate.trace=(diagonal d).adjugate.trace := by
  intro F T
  obtain ⟨N,op,mem,sub,vol⟩:=f.inc.1
  filter_upwards [op.mem_nhds mem,based_material_trace_pair f] with z hz tr
  have rg:=f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds (sub hz))
  have det : (chartJac F z).det=1:=by rw [chartJac_eq (F:=F) (rg.differentiableAt (by simp))];exact vol z hz
  exact ⟨rg.of_le (by decide),by simp [T,pullMetric,det_mul,det],congrArg (fun v : Pair=>v 0) tr,congrArg (fun v : Pair=>v 1) tr⟩

/-- The Stage 11 radial-jet conclusion on the original material germ.
Any positive radial ruler for a regular value gives the same null column. -/
theorem realized_rank_radial_jet {d : V} (f : BasedFrame d) (p q : V)
    (eu : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (x-p)=placed f.chart x-q)
    (pair : realizedPressurePair f p q (2*(diagonal d).trace) (2*(diagonal d).adjugate.trace)) :
    ∀ᶠ x in 𝓝 f.chart.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
      let T:=pullMetric (placed f.chart)
      rankCoordinates T p r E ∈ regularRankValues (diagonal d).trace (diagonal d).adjugate.trace →
      ∀ h : V,(fderiv ℝ T x h).mulVec (E 0)=0 := by
  let F:=placed f.chart;let T:=pullMetric F;let L:=(diagonal d).trace;let K:=(diagonal d).adjugate.trace
  filter_upwards [rank_material_invariants f,eventually_eventually_nhds.mpr eu,pair] with x data law laws
  intro r hr E ort pt
  dsimp only
  intro good
  have polar:=cone_radius_ray p hr E ort
  have coord:=physical_rank_coordinates T p hr E ort
  dsimp only at coord
  rw [←pt] at polar coord
  have rr : 0<coneRadius p x:=polar.1 ▸ hr
  have g : (coneReading T p x,(coneSpeed T p x)^2)∈regularRankValues L K:=coord ▸ good
  have vv : 0<coneSpeed T p x:=by
    have positive : 0<(coneSpeed T p x)^2:=g.2.1;have nn : 0≤coneSpeed T p x:=Real.sqrt_nonneg _;nlinarith
  obtain ⟨orth,point,_⟩:=cone_frame_orthogonal T p x rr vv
  rw [←polar.2]
  exact physical_radial_metric_jet p q x L K rr vv data.1 law (fun r hr B ob bx=>(laws r hr B ob bx).1)
    g data.2.1 data.2.2.1 data.2.2.2 (laws _ rr _ orth point).2.2

end
end Ericksen.Plane.Dilation
