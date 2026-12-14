import Ericksen.ClockLocalFlow
namespace Ericksen.Repeated
open Set Metric Filter Topology Ericksen.Local
open scoped ContDiff
noncomputable section

/-- A unit-speed scalar clock increases by signed time, uniformly for nearby
starting points. The integration interval stays in one product neighborhood. -/
theorem clock_flow_reading {Φ : ℝ×V→V} {u : V→ℝ} {b : V→V} {x : V}
    (reg : ContDiffAt ℝ 3 Φ (0,x)) (base : ∀ y,Φ (0,y)=y)
    (ode : ∀ᶠ z in 𝓝 ((0:ℝ),x), HasDerivAt (fun t=>Φ (t,z.2)) (b (Φ z)) z.1)
    (su : ContDiffAt ℝ 4 u x) (unit : ∀ᶠ y in 𝓝 x,fderiv ℝ u y (b y)=1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x),u (Φ z)=u z.2+z.1 := by
  have lim : Tendsto Φ (𝓝 (0,x)) (𝓝 x) := by simpa only [base] using reg.continuousAt.tendsto
  have flat : ∀ᶠ z in 𝓝 ((0:ℝ),x),HasDerivAt (fun t=>u (Φ (t,z.2))-t) 0 z.1 := by
    filter_upwards [ode,lim (su.eventually (by decide)),lim unit] with z d s e
    change ContDiffAt ℝ 4 u (Φ z) at s
    change fderiv ℝ u (Φ z) (b (Φ z))=1 at e
    simpa only [Function.comp_def,e,sub_self] using (((s.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt z.1 d).sub (hasDerivAt_id z.1))
  rw [nhds_prod_eq] at flat
  obtain ⟨T,hT,U,hU,sub⟩:=Filter.mem_prod_iff.mp flat
  obtain ⟨r,hr,small⟩:=Metric.mem_nhds_iff.mp hT
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds 0 hr),
    continuous_snd.continuousAt.preimage_mem_nhds hU] with z ht hy
  have d (t : ℝ) (h : t∈ball 0 r) : HasDerivAt (fun t=>u (Φ (t,z.2))-t) 0 t :=
    sub (Set.mk_mem_prod (small h) hy)
  have eq:=isOpen_ball.is_const_of_deriv_eq_zero (f:=fun t=>u (Φ (t,z.2))-t) (convex_ball _ _).isPreconnected
    (fun t h=>(d t h).differentiableAt.differentiableWithinAt) (fun t h=>(d t h).deriv) ht (mem_ball_self hr)
  simpa only [base,sub_zero,sub_eq_iff_eq_add] using eq

/-- At time zero the full derivative adds the initial velocity to the variation
of the starting point. This computes the derivative of the constructed flow. -/
theorem clock_flow_linearization {Φ : ℝ×V→V} {b : V→V} {x : V}
    (reg : ContDiffAt ℝ 3 Φ (0,x)) (base : ∀ y,Φ (0,y)=y)
    (ode : HasDerivAt (fun t=>Φ (t,x)) (b x) 0) (t : ℝ) (v : V) :
    fderiv ℝ Φ (0,x) (t,v)=t • b x+v := by
  let D:=fderiv ℝ Φ (0,x)
  have d:= (reg.differentiableAt (by decide)).hasFDerivAt
  have tder := d.comp_hasDerivAt 0 ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 x))
  have time : D (1,0)=b x := tder.unique ode
  have vder := d.comp x ((hasFDerivAt_const (0:ℝ) x).prodMk (hasFDerivAt_id x))
  have ider : HasFDerivAt (fun y=>Φ (0,y)) (ContinuousLinearMap.id ℝ V) x := by simpa only [base] using hasFDerivAt_id (𝕜:=ℝ) x
  have space : D (0,v)=v := DFunLike.congr_fun (vder.unique ider) v
  change D (t,v)=_
  rw [show (t,v)=t • ((1:ℝ),(0:V))+(0,v) by simp,map_add,map_smul,time,space]

end
end Ericksen.Repeated
