import Ericksen.RadialConeDevelopment
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- A radially invariant uniaxial development has its own fixed Euclidean
center. Its Euler field, radius, and radial metric pairings are measured
for the given development on one neighborhood of the physical mark. -/
theorem cone_development_center {F n : V→V} {x c : V} {t : ℝ}
    (sf : ContDiffAt ℝ 2 F x) (sn : ContDiffAt ℝ 1 n x) (pt : 0<t)
    (g : ∀ᶠ q in 𝓝 x,pullMetric F q=1+(t^2-1) • vecMulVec (n q) (n q) ∧ dot (n q) (q-c)=0 ∧
      dot (n q) (n q)=1 ∧ fderiv ℝ n q (q-c)=0) :
    ∃ c' : V,∀ᶠ q in 𝓝 x,let r:=q-c;let J:=fderiv ℝ F q
      F q-c'=J r ∧ Real.sqrt (dot (F q-c') (F q-c'))=Real.sqrt (dot r r) ∧
        (∀ w : V,dot (F q-c') (J w)=dot r w) ∧ ∀ w : V,fderiv ℝ (fderiv ℝ F) q w r=0 := by
  let C (q : V):=F q-fderiv ℝ F q (q-c)
  have metricTan : ∀ᶠ q in 𝓝 x,pullMetric F q=1+(t^2-1) • vecMulVec (n q) (n q) ∧ dot (n q) (q-c)=0:=g.mono fun _ h=>⟨h.1,h.2.1⟩
  have mixed : ∀ᶠ q in 𝓝 x,∀ w : V,fderiv ℝ (fderiv ℝ F) q w (q-c)=0:=by
    filter_upwards [sf.eventually (by decide),sn.eventually (by decide),g,eventually_eventually_nhds.mpr metricTan] with q rf rn h near
    have inj:=normal_development_injective pt h.2.2.1 (rf.differentiableAt (by decide)) h.1
    exact cone_development_radial_hessian rf (rn.differentiableAt (by decide)) (LinearMap.surjective_of_injective (f:=(fderiv ℝ F q).toLinearMap) inj) near h.2.2.2
  have fixed:=ruling_zero_derivative_constant (f:=C) (by
    filter_upwards [sf.eventually (by decide),mixed] with q rf null
    have dJ:=(rf.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
    have r : HasFDerivAt (fun y : V=>y-c) (ContinuousLinearMap.id ℝ V) q:=(hasFDerivAt_id (𝕜:=ℝ) q).sub_const c
    have zero : fderiv ℝ C q=0:=by
      ext w i
      change fderiv ℝ (fun y=>F y-fderiv ℝ F y (y-c)) q w i=_
      rw [fderiv_sub (rf.differentiableAt (by decide)) (dJ.clm_apply r.differentiableAt),ContinuousLinearMap.sub_apply,fderiv_clm_apply dJ r.differentiableAt]
      simp [r.fderiv,null]
      have h:=congrFun (null w) i;rw [map_sub] at h;change _-_ = (0:ℝ) at h;linarith only [h]
    exact zero ▸ ((rf.differentiableAt (by decide)).sub (dJ.clm_apply r.differentiableAt)).hasFDerivAt)
  refine ⟨C x,?_⟩
  filter_upwards [fixed,sf.eventually (by decide),g,mixed] with q h rf geom mix
  have e : F q-C x=fderiv ℝ F q (q-c):=by change F q-fderiv ℝ F q (q-c)=C x at h;rw [←h];abel
  have pair (w : V) : dot (F q-C x) (fderiv ℝ F q w)=dot (q-c) w:=by
    rw [e,normal_developed_pair (rf.differentiableAt (by decide)) geom.1,geom.2.1];ring
  refine ⟨e,congrArg Real.sqrt ?_,pair,mix⟩
  conv_lhs => rhs;rw [e]
  exact pair _

/-- For a tangent orthonormal angular frame the two images have angular
lengths one and t and are perpendicular to the second radius; the local
statement uses the radius vector at the actual point, without evaluating
the germ on a distant sphere. -/
theorem cone_angular_pair {F : V→V} {T n r : V} {q : V} {t : ℝ} (df : DifferentiableAt ℝ F q)
    (metric : pullMetric F q=1+(t^2-1) • vecMulVec n n) (nt : dot n T=0)
    (tt : dot T T=1) (nn : dot n n=1) (rt : dot r T=0) (rn : dot r n=0) :
    let J:=fderiv ℝ F q
    dot (J T) (J T)=1 ∧ dot (J n) (J n)=t^2 ∧ dot (J n) (J T)=0 ∧ dot (J r) (J T)=0 ∧ dot (J r) (J n)=0 := by
  have p:=normal_developed_pair df metric
  have nr : dot n r=0:=(dotProduct_comm ..).trans rn
  simp only [p,nt,tt,nn,rt,rn,nr];constructor <;> norm_num

end
end Ericksen.Repeated
