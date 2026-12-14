import Ericksen.OffAxisEndpointTest

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix
open scoped unitInterval NNReal
local notation "𝕊" => {x : V // dot x x=1}

/-- For a Lipschitz sphere path with a first missing physical time, the
spatial endpoint and the material endpoint both lie on their respective
rotation axes. The material endpoint is noncentral. Neither an angular
cover, a choice of meridian nor a limiting principal frame is assumed. -/
theorem first_missing_paired_axes {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (q : V) (cq : D.field q=0) (cy : Y.field 0=0)
    (a : realizedSphereInverses d D Y) (γ : C(I,𝕊)) (K : ℝ≥0) (lip : LipschitzWith K γ)
    (T : I) (pt : 0<T) (miss : ¬∃ e,liftPrefix (inverseSphereProjection d D Y) a γ T e)
    (L : I → realizedSphereInverses d D Y) (ct : ContinuousOn L (Iio T))
    (reach : ∀ t<T,liftPrefix (inverseSphereProjection d D Y) a γ t (L t))
    (G : I → V) (cg : Continuous G) (readG : ∀ t<T,G t=materialReading (L t)) :
    D.rotation (G T-q)=0 ∧ Y.rotation (γ T).val=0 ∧ G T≠q := by
  letI : NeBot (𝓝[<] T):=earlier_time_filter pt
  have earlier : ∀ᶠ t in 𝓝[<] T,t<T:=self_mem_nhdsWithin
  let f (t : I):=(L t).property.choose
  have rep (t) : realizesSphereInverse D Y (L t).val (f t):=(L t).property.choose_spec
  have mat (t) (ht : t<T) : (f t).chart.base.coords=G t:=(readG t ht).symm
  have space (t) (ht : t<T) : (f t).point=(γ t).val:=(rep t).1.trans (congrArg Subtype.val (lift_prefix_endpoint (p:=inverseSphereProjection d D Y) (reach t ht)))
  have lm : Tendsto (fun t=>(f t).chart.base.coords) (𝓝[<] T) (𝓝 (G T)):=
    (cg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (earlier.mono fun t ht=>(mat t ht).symm)
  have ls : Tendsto (fun t=>(f t).point) (𝓝[<] T) (𝓝 (γ T).val):=
    ((continuous_subtype_val.comp γ.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (earlier.mono fun t ht=>(space t ht).symm)
  choose g chart src im inv swap push using fun t=>reciprocal_physical_seed pos inj (f t) D Y (rep t).2.2
  have revlim : Tendsto (fun t=>(g t).chart.base.coords) (𝓝[<] T) (𝓝 (γ T).val):=ls.congr (fun t=>(src t).symm)
  let ε (t : I):=(K:ℝ)*((T:ℝ)-t)
  have nn : ∀ᶠ t in 𝓝[<] T,0≤ε t:=earlier.mono fun t ht=>mul_nonneg K.coe_nonneg (sub_nonneg.mpr (le_of_lt ht))
  obtain ⟨w,pw,lower⟩:=two_ruler_terminal_escape pos inj
  have esc (t : I) (ht : t<T) := lower D Y a γ K lip T miss t (L t) ht.le (reach t ht) (f t) (rep t)
  let sl:=inverseSphereSlopes (L 0)
  have slopes : ∀ᶠ t in 𝓝[<] T,materialSlopePair (f t) D Y=sl:=
    earlier.mono fun t ht=>preterminal_fixed_slopes pos inj T L ct t ht (f t) (rep t)
  have ma:=bracket_escape_forces_axis pos inj f D Y q _ cq sl slopes (Eventually.of_forall fun t=>(rep t).2.2)
    lm ε (remaining_length_limit K T) nn pw (earlier.mono fun t ht=>(esc t ht).1)
  have sp:=bracket_escape_forces_axis (d:=fun i=>(d i)⁻¹) (fun i=>inv_pos.mpr (pos i))
    (fun _ _ eq=>inj (inv_injective eq)) g Y D 0 _ cy sl.swap
    (slopes.mono fun t ht=>(swap t).trans (congrArg Prod.swap ht)) (Eventually.of_forall push)
    revlim ε (remaining_length_limit K T) nn pw
    (earlier.mono fun t ht=>(esc t ht).2 (g t) (chart t))
  refine ⟨ma,by simpa using sp,?_⟩
  obtain ⟨H,_,size⟩:=proper_matched_radius_bounds d pos D Y
  have low : ‖(γ T).val-0‖≤H*‖G T-q‖:=le_of_tendsto_of_tendsto ((ls.sub_const 0).norm)
    ((lm.sub_const q).norm.const_mul H) (Eventually.of_forall fun t=>(size (f t) q 0 cq cy (rep t).2.2.self_of_nhds).1)
  intro center
  rw [center,sub_self,norm_zero,mul_zero,sub_zero] at low
  have zero:=norm_le_zero_iff.mp low
  have one:=(γ T).property
  rw [zero] at one
  simp [dot] at one

/-- A continuous extension of the material reading has an intrinsic
terminal value independent of how the path was extended. -/
theorem material_endpoint_unique {d : V} {D Y : Generator 1} (L : I → realizedSphereInverses d D Y)
    {T : I} (pt : 0<T) {F G : I → V} (cf : ContinuousAt F T) (cg : ContinuousAt G T)
    (left : ∀ t<T,F t=materialReading (L t)) (right : ∀ t<T,G t=materialReading (L t)) : F T=G T := by
  letI : NeBot (𝓝[<] T):=earlier_time_filter pt
  have earlier : ∀ᶠ t in 𝓝[<] T,t<T:=self_mem_nhdsWithin
  exact tendsto_nhds_unique (cf.tendsto.mono_left nhdsWithin_le_nhds)
    ((cg.tendsto.mono_left nhdsWithin_le_nhds).congr' (earlier.mono fun t ht=>(right t ht).trans (left t ht).symm))
end
end Ericksen.Plane.Dilation
