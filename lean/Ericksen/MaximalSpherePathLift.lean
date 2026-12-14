import Ericksen.FirstContinuationTime
import Ericksen.BasedSpherePathObstruction

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian
open scoped unitInterval
local notation "𝕊" => {x : V // dot x x=1}

/-- For a separated, locally injective projection two lifts from the same
mark have the same endpoint on every common closed initial segment. -/
theorem lift_prefix_unique {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (sep : IsSeparatedMap p) (inj : IsLocallyInjective p)
    {a e f : E} {γ : C(I,X)} {t : I} (he : liftPrefix p a γ t e) (hf : liftPrefix p a γ t f) : e=f := by
  obtain ⟨L,cl,l0,lastL,trL⟩:=he
  obtain ⟨K,ck,k0,lastK,trK⟩:=hf
  have conn : IsPreconnected (Icc (0:I) t):=IsInducing.subtypeVal.isPreconnected_image.mp (by rw [image_subtype_val_Icc];exact isPreconnected_Icc)
  have same:=sep.eqOn_of_comp_eqOn inj conn cl ck (fun u hu=>(trL u hu.2).trans (trK u hu.2).symm)
    (show (0:I)∈Icc 0 t from ⟨le_rfl,bot_le⟩) (l0.trans k0.symm)
  exact lastL.symm.trans ((same (show t∈Icc 0 t from ⟨bot_le,le_rfl⟩)).trans lastK)

/-- All attained prefixes glue into one continuous lift on the half-open
initial interval. For every preterminal time its germ is the unique endpoint
of every lifted prefix to that time. -/
theorem coherent_preterminal_lift {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) (sep : IsSeparatedMap p) (inj : IsLocallyInjective p) (a : E) (γ : C(I,X))
    (start : p a=γ 0) {T : I} (pos : 0<T) (attain : ∀ t<T,∃ e,liftPrefix p a γ t e) :
    ∃ L : I → E,ContinuousOn L (Iio T) ∧ L 0=a ∧ ∀ t<T,
      p (L t)=γ t ∧ liftPrefix p a γ t (L t) ∧ ∀ e,liftPrefix p a γ t e → e=L t := by
  classical
  let L (t : I):=if h : t<T then (attain t h).choose else a
  have good (t) (h : t<T) : liftPrefix p a γ t (L t):=by simp only [L,dif_pos h];exact (attain t h).choose_spec
  refine ⟨L,?_,lift_prefix_unique sep inj (good 0 pos) (lift_prefix_zero _ _ _ start),fun t h=>
    ⟨lift_prefix_endpoint (good t h),good t h,fun _ e=>lift_prefix_unique sep inj e (good t h)⟩⟩
  intro t ht
  change t<T at ht
  obtain ⟨b,tb,bT⟩:=exists_between ht
  obtain ⟨K,ck,st,_,tr⟩:=good b bT
  have same : L =ᶠ[𝓝 t] K:=by
    filter_upwards [isOpen_Iio.mem_nhds tb] with u hu
    exact lift_prefix_unique sep inj (good u (lt_trans hu bT))
      ⟨K,ck.mono (Icc_subset_Icc_right (le_of_lt hu)),st,rfl,fun v hv=>tr v (hv.trans (le_of_lt hu))⟩
  have n : Icc (0:I) b∈𝓝 t:=Filter.mem_of_superset (isOpen_Iio.mem_nhds tb) (fun _ hu=>⟨bot_le,le_of_lt hu⟩)
  exact ((ck.continuousAt n).congr same.symm).continuousWithinAt

/-- A nonliftable physical sphere path has a unique coherent preterminal
lift. Its time set is exactly [0,T), and every representative of its germ
eventually exceeds any fixed bracket budget as time approaches T. -/
theorem physical_path_first_obstruction {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (a : realizedSphereInverses d D Y) (γ : C(I,𝕊)) (start : γ 0=a.val.base)
    (fail : ¬∃ e,liftPrefix (inverseSphereProjection d D Y) a γ 1 e) :
    let p:=inverseSphereProjection d D Y;let T:=continuationTime p a γ
    0<T ∧ (∀ t,(∃ e,liftPrefix p a γ t e) ↔ t<T) ∧
      ∃ L : I → realizedSphereInverses d D Y,ContinuousOn L (Iio T) ∧ L 0=a ∧
        (∀ t<T,p (L t)=γ t ∧ liftPrefix p a γ t (L t) ∧ ∀ e,liftPrefix p a γ t e → e=L t) ∧
        ∀ M : ℝ,∃ δ>0,∀ t<T,(T:ℝ)-t<δ → ∀ f : BasedFrame d,realizesSphereInverse D Y (L t).val f →
          M<‖brackets f.state‖ := by
  intro p T
  have sections (e : realizedSphereInverses d D Y) :
      ∃ r>0,∃ s : 𝕊 → realizedSphereInverses d D Y,ContinuousOn s (ball (p e) r) ∧ s (p e)=e ∧
        ∀ x∈ball (p e) r,p (s x)=x:=by
    obtain ⟨g,rep⟩:=e.property
    obtain ⟨r,pr,cap⟩:=physical_cap_sections pos inj _ (norm_nonneg (brackets g.state))
    exact ⟨r,pr,cap D Y e g rep le_rfl⟩
  obtain ⟨pt,att⟩:=first_missing_time p a γ start.symm sections fail
  obtain ⟨loc,sep⟩:=inverse_sphere_local_projection pos inj D Y
  obtain ⟨L,ct,st,all⟩:=coherent_preterminal_lift p sep loc.isLocallyInjective a γ start.symm pt
    (fun t ht=>(att t).mpr ht)
  refine ⟨pt,att,L,ct,st,all,fun M=>?_⟩
  obtain ⟨r,pr,cap⟩:=physical_cap_sections pos inj (max 0 M) (le_max_left ..)
  have miss : ¬∃ e,liftPrefix p a γ T e:=fun h=>(lt_irrefl T) ((att T).mp h)
  obtain ⟨δ,pδ,away⟩:=missing_time_excludes_sections p a γ miss r pr
  refine ⟨δ,pδ,fun t ht len f hf=>lt_of_not_ge fun hb=>?_⟩
  exact away t (L t) ht.le len (all t ht).2.1 (cap D Y (L t) f hf (hb.trans (le_max_right ..)))
end
end Ericksen.Plane.Dilation
