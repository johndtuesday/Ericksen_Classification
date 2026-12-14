import Ericksen.StereoArcSections

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix CylinderModes ScrewExterior
open scoped unitInterval NNReal
local notation "𝕊" => {x : V // dot x x=1}

/-- For any proper orthogonal ruler carrying the common equatorial mark
to the chart point, full twisting prevents completion of at least one
of the two families of stereographic segment lifts from the given germ. -/
theorem twisting_mark_has_failed_stereo_arc {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (center : Y.field 0=0) (a : realizedSphereInverses d D Y)
    (f : BasedFrame d) (rep : realizesSphereInverse D Y a.val f) (twist : ∀ i,principalTwist f.axes i f.point≠0)
    (U : Mat) (h : U.transpose*U=1) (mark : sphereRulerHomeomorph U h (stereoSphereMap false 1)=a.val.base) :
    ∃ (s : Bool) (z : ℂ),¬∃ e,liftPrefix (inverseSphereProjection d D Y) a (stereoContinuationArc U h s z) 1 e := by
  classical
  by_contra! lifts
  obtain ⟨loc,sep⟩:=inverse_sphere_local_projection pos inj D Y
  obtain ⟨S,cs,right,atA⟩:=stereo_arc_sphere_section _ loc sep a U h mark lifts
  obtain ⟨T,read_⟩:=realized_inverse_sheet_metric d D Y
  obtain ⟨i,zero⟩:=section_physical_twist_exclusion (isolated_both_rulers pos inj).1 pos inj _ T D Y center S cs right
    (fun x=>(S x).property.imp fun g=>read_ (S x) g)
  have van:=zero (inverseSphereProjection d D Y a) f
  rw [atA] at van
  exact twist i (van (read_ a f rep))

/-- Fixed positive simple spectrum gives a single positive escape constant.
Every fully twisting normalized physical mark with the matched unit-rate
generators yields an explicit type of finite-length sphere path, a positive
first missing time, and a unique lift up to that time. At every earlier
time every representative satisfies the reciprocal remaining-time bound. -/
theorem finite_length_sphere_obstruction {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ w>0,∀ (D Y : Generator 1),Y.field 0=0 → ∀ (f : BasedFrame d),dot f.point f.point=1 →
      (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) →
      (∀ i,principalTwist f.axes i f.point≠0) →
      ∃ (a : realizedSphereInverses d D Y) (U : Mat) (h : U.transpose*U=1) (s : Bool) (z : ℂ) (K : ℝ≥0) (T : I),
        let γ:=stereoContinuationArc U h s z;let p:=inverseSphereProjection d D Y
        realizesSphereInverse D Y a.val f ∧ U.det=1 ∧ γ 0=a.val.base ∧ LipschitzWith K γ ∧ 0<T ∧
        (∀ t,(∃ e,liftPrefix p a γ t e) ↔ t<T) ∧
        ∃ L : I → realizedSphereInverses d D Y,ContinuousOn L (Iio T) ∧ L 0=a ∧
          ∀ t<T,p (L t)=γ t ∧ (∀ e,liftPrefix p a γ t e ↔ e=L t) ∧
            ∀ g : BasedFrame d,realizesSphereInverse D Y (L t).val g →
              w≤‖brackets g.state‖*((K:ℝ)*((T:ℝ)-(t:ℝ))) := by
  obtain ⟨w,pw,bound⟩:=missing_time_lipschitz_brackets pos inj
  refine ⟨w,pw,fun D Y center f unit push twist=>?_⟩
  obtain ⟨seed,hf⟩:=physical_inverse_seed pos inj D Y f unit push
  let a : realizedSphereInverses d D Y:=⟨seed,f,hf⟩
  obtain ⟨U,h,det,mark⟩:=stereo_ruler_at_mark a.val.base
  obtain ⟨s,z,fail⟩:=twisting_mark_has_failed_stereo_arc pos inj D Y center a f hf twist U h (mark false)
  let γ:=stereoContinuationArc U h s z
  have start : γ 0=a.val.base:=((stereo_continuation_endpoints U h s z).1).trans (mark s)
  obtain ⟨K,lip⟩:=stereo_continuation_lipschitz U h s z
  let T:=continuationTime (inverseSphereProjection d D Y) a γ
  obtain ⟨pt,att,L,ct,at0,each,_⟩:=physical_path_first_obstruction pos inj D Y a γ start fail
  have missing : ¬∃ e,liftPrefix (inverseSphereProjection d D Y) a γ T e:=fun h=>(lt_irrefl T) ((att T).mp h)
  exact ⟨a,U,h,s,z,K,T,hf,det,start,lip,pt,att,L,ct,at0,fun t ht=>⟨(each t ht).1,
    fun e=>⟨(each t ht).2.2 e,fun eq=>eq ▸ (each t ht).2.1⟩,
    bound D Y a γ K lip T missing t (L t) ht.le (each t ht).2.1⟩⟩
end
end Ericksen.Plane.Dilation
