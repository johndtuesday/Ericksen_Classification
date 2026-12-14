import Ericksen.OffAxisEndpointTest

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix
open scoped unitInterval NNReal
local notation "𝕊" => {x : V // dot x x=1}

/-- Near an off-axis *spatial* point, fixed force slopes give a uniform
physical section radius for all realized inverse germs in the band. The
off-axis circle estimate is applied in the reciprocal ruler. -/
theorem spatial_off_axis_sections {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (p x : V) (cp : Y.field p=0) (off : Y.rotation (x-p)≠0) (sl : ℝ×ℝ) :
    ∃ δ>0,∃ r>0,∀ (e : realizedSphereInverses d D Y) (f : BasedFrame d),realizesSphereInverse D Y e.val f →
      materialSlopePair f D Y=sl → dist e.val.base.val x<δ →
      ∃ S : 𝕊 → realizedSphereInverses d D Y,ContinuousOn S (ball e.val.base r) ∧ S e.val.base=e ∧
        ∀ z∈ball e.val.base r,inverseSphereProjection d D Y (S z)=z := by
  have op : IsOpen {v : V | Y.rotation v ≠ 0}:=isOpen_ne_fun Y.rotation.continuous continuous_const
  obtain ⟨b,pb,inside⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds off)
  let c : MaterialCircleBand:=
    { material:=Y,spatial:=D,sourceCenter:=p,source_zero:=cp,
      band:=closedBall (x-p) (b/2),compact_band:=isCompact_closedBall ..,
      off_axis:=fun _ h=>inside (lt_of_le_of_lt h (half_lt_self pb)),accelerationBound:=0,
      forwardSlope:=sl.2,inverseSlope:=sl.1 }
  obtain ⟨M,pM,bound⟩:=uniform_off_axis_physical_marks (d:=fun i=>(d i)⁻¹) (fun i=>inv_pos.mpr (pos i))
    (fun _ _ eq=>inj (inv_injective eq)) c
  obtain ⟨w,pw,caps⟩:=reciprocal_sphere_cap pos inj
  refine ⟨b/2,half_pos pb,M⁻¹*w,mul_pos (inv_pos.mpr pM) pw,fun e f rep hs near=>?_⟩
  obtain ⟨g,ch,src,_,_,swap,move⟩:=reciprocal_physical_seed pos inj f D Y rep.2.2
  have band : g.chart.base.coords-p∈c.band:=by
    change dist (g.chart.base.coords-p) (x-p)≤b/2
    rw [src,rep.1,dist_sub_right];exact near.le
  have upper:=bound g band (swap.trans (congrArg Prod.swap hs)) move
  exact caps D Y e f rep g ch _ (inv_pos.mpr pM) (by rw [←div_eq_inv_mul,div_le_one pM];exact upper.le)

/-- Even for a merely continuous path, a first missing time can only
occur on the spatial rotation axis. The original chart may start on it. -/
theorem continuous_missing_spatial_axis {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (p : V) (cp : Y.field p=0) (a : realizedSphereInverses d D Y)
    (γ : C(I,𝕊)) (T : I) (pt : 0<T) (miss : ¬∃ e,liftPrefix (inverseSphereProjection d D Y) a γ T e)
    (L : I → realizedSphereInverses d D Y) (ct : ContinuousOn L (Iio T))
    (reach : ∀ t<T,liftPrefix (inverseSphereProjection d D Y) a γ t (L t)) : Y.rotation ((γ T).val-p)=0 := by
  by_contra off
  obtain ⟨b,pb,r,pr,cap⟩:=spatial_off_axis_sections pos inj D Y p _ cp off (inverseSphereSlopes (L 0))
  obtain ⟨δ,pδ,noSec⟩:=missing_time_excludes_sections _ a γ miss r pr
  letI : NeBot (𝓝[<] T):=earlier_time_filter pt
  have earlier : ∀ᶠ t in 𝓝[<] T,t<T:=self_mem_nhdsWithin
  have near : ∀ᶠ t in 𝓝[<] T,(γ t).val∈ball (γ T).val b:=
    ((continuous_subtype_val.comp γ.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ pb)
  have short : ∀ᶠ (t : I) in 𝓝[<] T,(T:ℝ)-(t:ℝ)<δ:=by
    have c : Continuous (fun t : I=>(T:ℝ)-t):=continuous_const.sub continuous_subtype_val
    exact (c.continuousAt (x:=T) |>.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (isOpen_Iio.mem_nhds (by simpa using pδ : (T:ℝ)-T<δ))
  obtain ⟨t,ht,inB,close⟩:=(earlier.and (near.and short)).exists
  obtain ⟨f,h⟩:=(L t).property
  have eq:=lift_prefix_endpoint (p:=inverseSphereProjection d D Y) (reach t ht)
  change (L t).val.base=γ t at eq
  have actual:=cap (L t) f h (preterminal_fixed_slopes pos inj T L ct t ht f h) (eq.symm ▸ inB)
  exact noSec t (L t) ht.le close (reach t ht) actual

/-- Every continuous sphere path avoiding the spatial axis at positive
times lifts from any specified actual germ at its initial point. -/
theorem continuous_off_axis_path_lifts {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (p : V) (cp : Y.field p=0) (a : realizedSphereInverses d D Y)
    (γ : C(I,𝕊)) (start : γ 0=a.val.base) (off : ∀ t : I,0<t → Y.rotation ((γ t).val-p)≠0) :
    ∃ g : C(I,realizedSphereInverses d D Y),g 0=a ∧ inverseSphereProjection d D Y ∘ g=γ := by
  apply (lift_prefix_one _ _ _).mp
  by_contra fail
  let T:=continuationTime (inverseSphereProjection d D Y) a γ
  obtain ⟨pt,att,L,ct,_,all,_⟩:=physical_path_first_obstruction pos inj D Y a γ start fail
  have miss : ¬∃ e,liftPrefix (inverseSphereProjection d D Y) a γ T e:=fun h=>(lt_irrefl T) ((att T).mp h)
  exact off T pt (continuous_missing_spatial_axis pos inj D Y p cp a γ T pt miss L ct (fun t ht=>(all t ht).2.1))

/-- On a simply connected locally path-connected parameter domain, any
continuous map into the off-axis sphere has a unique developed physical
inverse through the specified actual germ. Multiple angular turns are allowed. -/
theorem off_axis_parameter_development {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A] [LocPathConnectedSpace A]
    {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (D Y : Generator 1) (p : V) (cp : Y.field p=0)
    (F : C(A,𝕊)) (off : ∀ x,Y.rotation ((F x).val-p)≠0) (b : A) (a : realizedSphereInverses d D Y)
    (start : a.val.base=F b) :
    ∃! S : C(A,realizedSphereInverses d D Y),S b=a ∧ inverseSphereProjection d D Y ∘ S=F := by
  obtain ⟨loc,sep⟩:=inverse_sphere_local_projection pos inj D Y
  exact based_monodromy_lift _ loc sep F b a start fun γ h=>continuous_off_axis_path_lifts pos inj D Y p cp a
    (F.comp γ) ((congrArg F h).trans start.symm) (fun t _=>off (γ t))
end
end Ericksen.Plane.Dilation
