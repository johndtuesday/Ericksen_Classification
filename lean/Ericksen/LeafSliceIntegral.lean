import Ericksen.LeafRadialPaths
namespace Ericksen.OneTwist
open Set Filter Topology Metric MeasureTheory Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The radial primitive based on the transverse coordinates of z, with
the time coordinate of the endpoint as a smooth parameter. -/
def leafSlicePotential (b : C(V,V →L[ℝ] ℝ)) (z y : V) : ℝ :=
  (leafPathMean (b.comp (leafRay z y))) (leafHorizontal (y-z))

/-- The integral defines one jointly smooth function of all three coordinates. -/
theorem leaf_slice_smooth (b : C(V,V →L[ℝ] ℝ)) (sm : ContDiff ℝ ∞ b) (cpt : HasCompactSupport b) (z : V) :
    ContDiff ℝ ∞ (leafSlicePotential b z) := by
  have rays : ContDiff ℝ ∞ (leafRay z) := contDiff_const.add (leafRayLinear.contDiff.comp (contDiff_id.sub contDiff_const))
  have post : ContDiff ℝ ∞ (b.comp : Arc V → Arc (V →L[ℝ] ℝ)) :=
    contDiff_infty.mpr fun n=>path_substitution_smooth n b sm cpt
  exact (leafPathMean.contDiff.comp (post.comp rays)).clm_apply (leafHorizontal.contDiff.comp (contDiff_id.sub contDiff_const))

set_option maxHeartbeats 1600000 in
/-- Differentiate the integral in a horizontal direction, retaining the
variation of the form along the moving ray and of the displacement vector. -/
theorem leaf_slice_rate (b : C(V,V →L[ℝ] ℝ)) (sm : ContDiff ℝ ∞ b) (cpt : HasCompactSupport b)
    (z y v : V) (hv : v 0=0) :
    let w:=leafHorizontal (y-z)
    let path:=fun t : ℝ=>y+(t-1) • w
    fderiv ℝ (leafSlicePotential b z) y v=
      ∫ t in (0:ℝ)..1,b (path t) v+t*(fderiv ℝ b (path t) v w) := by
  intro w path
  let ray:=leafRay z y
  let db : C(V,V →L[ℝ] V →L[ℝ] ℝ):=⟨fderiv ℝ b,sm.continuous_fderiv (by simp)⟩
  let D:=(pathLinearAction (I:=UnitTime) (E:=V) (F:=V →L[ℝ] ℝ)) (db.comp ray)
  have dr:=(leaf_ray_calculus z y).1
  have post : HasFDerivAt (b.comp : Arc V → Arc (V →L[ℝ] ℝ)) D ray := path_substitution_derivative b sm cpt ray
  have der := ((leafPathMean (E:=V →L[ℝ] ℝ)).hasFDerivAt.comp y (post.comp y dr)).clm_apply
    (leafHorizontal.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z))
  have val:=DFunLike.congr_fun der.fderiv v
  change fderiv ℝ (leafSlicePotential b z) y v=
    leafPathMean (b.comp ray) (leafHorizontal v)+leafPathMean (D (leafRayLinear v)) w at val
  rw [val,leaf_horizontal_tangent hv]
  let a:=b.comp ray
  let h:=D (leafRayLinear v)
  have intg (p : Arc (V →L[ℝ] ℝ)) : IntervalIntegrable (fun t=>p (clampTime t)) volume 0 1 := (p.continuous.comp (continuous_projIcc (a:=(0:ℝ)) (b:=1) (h:=zero_le_one))).intervalIntegrable (μ:=volume) 0 1
  have scalar (p : Arc (V →L[ℝ] ℝ)) (u : V) : Continuous (fun t=>p (clampTime t) u) :=
    (p.continuous.comp continuous_projIcc).clm_apply continuous_const
  change leafPathMean a v+leafPathMean h w=_
  rw [leaf_path_mean_integral,leaf_path_mean_integral,ContinuousLinearMap.intervalIntegral_apply (intg a),
    ContinuousLinearMap.intervalIntegral_apply (intg h),←intervalIntegral.integral_add ((scalar a v).intervalIntegrable ..) ((scalar h w).intervalIntegrable ..)]
  apply intervalIntegral.integral_congr;intro t ht
  have mem : t∈Icc (0:ℝ) 1 := (uIcc_of_le (show (0:ℝ)≤1 by norm_num)) ▸ ht
  let s : UnitTime:=⟨t,mem⟩
  have clamp : clampTime t=s := projIcc_of_mem zero_le_one mem
  have pt : ray s=path t := (leaf_ray_calculus z y).2 s
  have vel : leafRayLinear v s=t • v := by
    change v+(t-1) • leafHorizontal v=t • v
    rw [leaf_horizontal_tangent hv,sub_smul,one_smul];abel
  change a (clampTime t) v+h (clampTime t) w=_
  rw [clamp];change b (ray s) v+fderiv ℝ b (ray s) (leafRayLinear v s) w=_
  rw [vel,pt,map_smul];rfl

/-- For a form closed on the horizontal planes of a ball, the derivative
of the slice integral agrees with the form on every tangent direction there. -/
theorem leaf_slice_tangent (b : C(V,V →L[ℝ] ℝ)) (sm : ContDiff ℝ ∞ b) (cpt : HasCompactSupport b)
    {r : ℝ} {z y : V} (pr : 0<r) (hy : y∈ball z r)
    (closed : ∀ x∈ball z r,∀ v w : V,v 0=0 → w 0=0 → leafExterior b x v w=0)
    (v : V) (hv : v 0=0) : fderiv ℝ (leafSlicePotential b z) y v=b y v := by
  let w:=leafHorizontal (y-z)
  let path:=fun t : ℝ=>y+(t-1) • w
  have hw : w 0=0 := by change (y 0-z 0)-(y 0-z 0)*basisVector 0 0=0;simp [basisVector]
  let g:=fun t=>b (path t) v+t*(fderiv ℝ b (path t) v w)
  have cont : Continuous path := continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have cg : Continuous g := ((b.continuous.comp cont).clm_apply continuous_const).add
    (continuous_id.mul ((((sm.continuous_fderiv (by simp)).comp cont).clm_apply continuous_const).clm_apply continuous_const))
  have law (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) : HasDerivAt (fun t=>t*(b (path t) v)) (g t) t := by
    have m : t∈Icc (0:ℝ) 1 := (uIcc_of_le (show (0:ℝ)≤1 by norm_num)) ▸ ht
    have pt : leafRay z y ⟨t,m⟩=path t := (leaf_ray_calculus z y).2 _
    have eq := sub_eq_zero.mp (closed _ (pt ▸ leaf_ray_mem_ball pr hy ⟨t,m⟩) w v hw hv)
    have dp : HasDerivAt path w t := by
      simpa [path] using (((hasDerivAt_id t).sub_const 1).smul_const w).const_add y
    have db := (sm.differentiable (by simp) (path t)).hasFDerivAt.comp_hasDerivAt t dp
    have eval := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t db)
    convert (hasDerivAt_id t).mul eval using 1
    change b (path t) v+t*(fderiv ℝ b (path t) v w)=1*b (path t) v+t*(fderiv ℝ b (path t) w v)
    rw [one_mul,eq]
  have integral:=intervalIntegral.integral_eq_sub_of_hasDerivAt law (cg.intervalIntegrable (μ:=volume) 0 1)
  rw [leaf_slice_rate b sm cpt z y v hv]
  change (∫ t in (0:ℝ)..1,g t)=_
  simpa only [path,sub_self,zero_smul,add_zero,one_mul,zero_mul,sub_zero] using integral

/-- The parametric leafwise Poincaré lemma for a local smooth form. The
primitive is jointly smooth even in the free transverse parameter. -/
theorem horizontal_leaf_primitive {a : LeafForm} {z : V} (sm : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ a y)
    (closed : ∀ᶠ y in 𝓝 z,∀ v w : V,v 0=0 → w 0=0 → leafExterior a y v w=0) :
    ∃ X : V → ℝ,ContDiff ℝ ∞ X ∧ ∀ᶠ y in 𝓝 z,∀ v : V,v 0=0 → fderiv ℝ X y v=a y v := by
  obtain ⟨b,sb,cpt,agree⟩:=leaf_form_cutoff sm
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp ((eventually_eventually_nhds.mpr agree).and closed)
  let B : C(V,V →L[ℝ] ℝ):=⟨b,sb.continuous⟩
  refine ⟨leafSlicePotential B z,leaf_slice_smooth B sb cpt z,?_⟩
  filter_upwards [ball_mem_nhds z pr] with y hy
  intro v hv
  apply (leaf_slice_tangent B sb cpt pr hy ?_ v hv).trans
  · exact DFunLike.congr_fun (sub hy).1.self_of_nhds v
  intro x hx u w hu hw
  change fderiv ℝ b x u w-fderiv ℝ b x w u=0
  rw [(show b =ᶠ[𝓝 x] a from (sub hx).1).fderiv_eq];exact (sub hx).2 u w hu hw
end
end Ericksen.OneTwist
