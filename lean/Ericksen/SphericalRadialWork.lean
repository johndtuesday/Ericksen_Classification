import Ericksen.PhysicalDilationPressures

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

private theorem shifted_entry (h : V → ℝ) (p z v : V) (dh : DifferentiableAt ℝ h (z+p)) :
    fderiv ℝ (fun y=>h (y+p)) z v=fderiv ℝ h (z+p) v := by
  have d: HasFDerivAt (fun y : V=>y+p) (ContinuousLinearMap.id ℝ V) z := (hasFDerivAt_id _).add_const _
  exact DFunLike.congr_fun (dh.hasFDerivAt.comp z d).fderiv v

/-- For a chart carrying the centered Euler germ and the material Gram pressure,
radial pressure work is locally constant about its actual material center. -/
theorem centered_radial_work (c : Chart) (p q : V) {P : V → ℝ}
    (law : ∀ᶠ z in 𝓝 c.base.coords,fderiv ℝ (placed c) z (z-p)=placed c z-q)
    (pressure : pressureBalances (pullMetric (placed c)) P c.base.coords) :
    ∃ k : ℝ,∀ᶠ z in 𝓝 c.base.coords,dot (divergence (pullMetric (placed c)) z) (z-p)=k := by
  let x:=c.base.coords
  let T:=pullMetric (placed c)
  let S:=fun z : V=>T (z+p)
  let w:=fun z=>dot (divergence T z) (z-p)
  have src : ∀ᶠ z in 𝓝 x,z∈c.source:=c.openSource.mem_nhds c.hasBase
  have degree : ∀ᶠ z in 𝓝 x,tensorDirection T z (z-p)=0 := by
    filter_upwards [src,eventually_eventually_nhds.mpr law] with z hz eq
    exact centered_gram_radial ((c.smooth.contDiffAt (c.openSource.mem_nhds hz)).of_le (by decide)) eq
  have reg {z} (hz : z∈c.source) i j : ContDiffAt ℝ 2 (fun y=>T y i j) z :=
    (material_gram_smooth c hz i j).of_le (by decide)
  have forceDiff {z} (hz : z∈c.source) i : DifferentiableAt ℝ (fun y=>divergence T y i) z :=
    DifferentiableAt.sum fun j _=>(((reg hz i j).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have translate {z : V} (hz : z+p∈c.source) : divergence S z=divergence T (z+p) := by
    funext i;apply Finset.sum_congr rfl;intro j _
    exact shifted_entry _ _ _ _ ((reg hz i j).differentiableAt (by norm_num))
  have flat : ∀ᶠ z in 𝓝 x,HasFDerivAt w (0 : V →L[ℝ] ℝ) z := by
    filter_upwards [src,eventually_eventually_nhds.mpr degree,eventually_eventually_nhds.mpr pressure] with z hz wg pb
    let o:=z-p
    have zo : o+p=z := sub_add_cancel .. 
    have th : Tendsto (fun y : V=>y+p) (𝓝 o) (𝓝 z) := zo ▸ (continuous_id.add continuous_const).continuousAt.tendsto
    have src' := th.eventually (c.openSource.mem_nhds hz)
    have df : ∀ i,(fun y=>divergence S y i) =ᶠ[𝓝 o] fun y=>divergence T (y+p) i :=
      fun i=>src'.mono fun y hy=>congrFun (translate hy) i
    have wt : ∀ i j,along id (fun y=>S y i j) =ᶠ[𝓝 o] fun _=>0 := by
      intro i j
      filter_upwards [src',th.eventually wg] with y hy dy
      rw [along,shifted_entry _ _ _ _ ((reg hy i j).differentiableAt (by norm_num))]
      simpa [tensorDirection] using congrArg (fun A : Mat=>A i j) dy
    have closed := Tilt.source_metric_closed_of_pressure c hz pb
    have station := euler_pressure_stationary S (x:=o)
      (fun i j=>((zo.symm ▸ reg hz i j).comp o (contDiffAt_id.add contDiffAt_const))) wt
      (fun i j=>by
        simp only [partialD,(df _).fderiv_eq,shifted_entry _ p o _ (zo.symm ▸ forceDiff hz _),zo]
        exact closed i j)
    have shift : HasFDerivAt (fun y : V=>y-p) (ContinuousLinearMap.id ℝ V) z := (hasFDerivAt_id _).sub_const _
    have h:=station.comp z shift
    apply HasFDerivAt.congr_of_eventuallyEq (by simpa using h)
    filter_upwards [c.openSource.mem_nhds hz] with y hy
    change dot (divergence T y) (y-p)=dot (divergence S (y-p)) (y-p)
    rw [translate (by simpa using hy)];simp
  obtain ⟨r,hr,b⟩:=Metric.mem_nhds_iff.mp flat
  refine ⟨w x,?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (convex_ball x r).isPreconnected
    (fun z hz=>(b hz).differentiableAt.differentiableWithinAt) (fun {z} hz=>(b hz).fderiv) hy (Metric.mem_ball_self hr)

/-- The two geodesic second derivatives of the scalar radius ratio give the
spherical Laplacian. This uses unit angular speed at either physical radius. -/
def sphereRadiusLaplacian (F : V → V) (p q : V) (r : ℝ) (E : Mat) :=
  ∑ a : Fin 2,deriv (deriv (radiusRatio F p q r E a)) 0

private theorem circle_derivative_at (p : V) (r : ℝ) (E : Mat) (a : Fin 2) (t : ℝ) :
    HasDerivAt (coneCircle p r E a.succ) (r • circleParallel E a.succ a.succ t) t := by
  unfold coneCircle
  convert ((((Real.hasDerivAt_cos t).smul_const (E 0)).add ((Real.hasDerivAt_sin t).smul_const (E a.succ))).const_smul r).const_add p using 1
  simp [circleParallel,sub_eq_add_neg,add_comm]

/-- At every regular angle the derivative of the radius ratio is twice the
physical radial-angular Gram component in the transported frame. -/
theorem circle_radius_rate {F : V → V} (p q : V) (r : ℝ) (nr : r≠0) (E : Mat) (a : Fin 2) (t : ℝ)
    (reg : DifferentiableAt ℝ F (coneCircle p r E a.succ t))
    (law : let X:=coneCircle p r E a.succ t
      fderiv ℝ F X (X-p)=F X-q) :
    HasDerivAt (radiusRatio F p q r E a) (2*circleGram (pullMetric F) p r E a t a.succ 0) t := by
  let X:=coneCircle p r E a.succ
  let U:=circleRuler E a t
  let Y:=fun s=>F (X s)-q
  have pos : X t-p=r • U 0 := by simp [X,coneCircle,U,circleRuler]
  have yr : Y t=r • fderiv ℝ F (X t) (U 0) := by rw [show Y t=fderiv ℝ F (X t) (X t-p) from law.symm,pos,map_smul]
  have vel : HasDerivAt Y (r • fderiv ℝ F (X t) (U a.succ)) t := by
    simpa only [map_smul] using ((reg.hasFDerivAt.comp_hasDerivAt t (circle_derivative_at p r E a t)).sub_const q)
  have en (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t vel
  have h := (HasDerivAt.sum (u:=Finset.univ) fun i _=>(en i).mul (en i)).div_const (r^2)
  convert h using 1
  rw [circleGram,conjugate_reading,read_pull_metric reg]
  change 2*dot (fderiv ℝ F (X t) (U a.succ)) (fderiv ℝ F (X t) (U 0))=_
  simp only [Function.comp_apply,ContinuousLinearMap.proj_apply,yr,Pi.smul_apply,smul_eq_mul,dot]
  field_simp [nr];simp only [Fin.sum_univ_three];ring

end
end Ericksen.Plane.Dilation
