import Ericksen.AnnularInverseBalls
import Ericksen.FirstContinuationTime
import Ericksen.PhysicalSphereMonodromy
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation Ericksen.Phase.KillingFlow
open scoped ContDiff
noncomputable section
open Metric
open scoped unitInterval

/-- A uniform inverse-section radius along a continuous compact path
rules out a first missing time. Sections are required only at points
over that path, independently of which inverse branch reaches them. -/
theorem full_path_of_inverse_balls {X E : Type*} [PseudoMetricSpace X] [TopologicalSpace E]
    (p : E → X) (γ : C(I,X)) (a : E) (start : p a=γ 0)
    (localSec : ∀ e,∃ r>0,∃ s : X → E,ContinuousOn s (ball (p e) r) ∧ s (p e)=e ∧
      ∀ x∈ball (p e) r,p (s x)=x)
    {r : ℝ} (pr : 0<r) (along : ∀ (t : I) (e : E),p e=γ t → ∃ s : X → E,
      ContinuousOn s (ball (p e) r) ∧ s (p e)=e ∧ ∀ x∈ball (p e) r,p (s x)=x) :
    ∃ L : C(I,E),L 0=a ∧ p ∘ L=γ := by
  apply (lift_prefix_one p a γ).mp
  by_contra fail
  let T:=continuationTime p a γ
  obtain ⟨pt,att⟩:=first_missing_time p a γ start localSec fail
  have miss : ¬∃ e,liftPrefix p a γ T e:=fun h=>(lt_irrefl T) ((att T).mp h)
  obtain ⟨s,ps,forbid⟩:=missing_time_excludes_sections p a γ miss r pr
  have tpos : 0<(T:ℝ):=pt
  let δ:=min ((T:ℝ)/2) (s/2)
  have hδ : 0<δ:=lt_min (half_pos tpos) (half_pos ps)
  have dt : δ≤(T:ℝ)/2:=min_le_left .. 
  have ds : δ≤s/2:=min_le_right ..
  let t : I:=⟨(T:ℝ)-δ,by constructor <;> linarith [T.property.2]⟩
  have tT : t<T:=show (T:ℝ)-δ<T by linarith
  obtain ⟨e,h⟩:=(att t).mpr tT
  exact forbid t e tT.le (by change (T:ℝ)-((T:ℝ)-δ)<s;linarith) h (along t e (lift_prefix_endpoint h))

/-- The radius-weighted derivative bound gives every punctured-space path
a continuous lift through any specified mark, including nonrectifiable paths. -/
theorem annular_development_path_lifts {G : V → V} (an : ∀ z,AnalyticAt ℝ G z)
    (q : V) (away : ∀ z,G z≠q) (rank : ∀ z,Function.Bijective (fderiv ℝ G z)) {c : ℝ} (hc : 0<c)
    (bound : ∀ z h,c*dot (G z-q) (G z-q)*dot h h≤dot (fderiv ℝ G z h) (fderiv ℝ G z h))
    (γ : C(I,{y : V // y≠q})) (a : V) (start : centeredDevelopment G q away a=γ 0) :
    ∃ L : C(I,V),L 0=a ∧ centeredDevelopment G q away ∘ L=γ := by
  let f:=centeredDevelopment G q away
  have loc:=(development_local_homeomorph an rank q away).1
  have sectionAt (e : V) (r : ℝ) (pr : 0<r) (far : 2*r<dist q (G e)) :
      ∃ s : {y : V // y≠q} → V,ContinuousOn s (ball (f e) r) ∧ s (f e)=e ∧
        ∀ y∈ball (f e) r,f (s y)=y := by
    obtain ⟨s,cs,atE,right⟩:=annular_inverse_ball loc e pr (fun y hy=>annular_straight_lift an q rank hc bound e y pr far hy)
    exact ⟨fun y=>s y.val,cs.comp continuous_subtype_val.continuousOn (fun _ hy=>hy),atE,
      fun y hy=>Subtype.ext (right _ hy)⟩
  have ct : Continuous (fun t : I=>dist q (γ t).val):=continuous_const.dist (continuous_subtype_val.comp γ.continuous)
  obtain ⟨t,_,least⟩:=isCompact_univ.exists_isMinOn Set.univ_nonempty ct.continuousOn
  let m:=dist q (γ t).val
  have pm : 0<m:=dist_pos.mpr (Ne.symm (γ t).property)
  refine full_path_of_inverse_balls f γ a start ?_ (r:=m/4) (by positivity) ?_
  · intro e
    have d:=dist_pos.mpr (Ne.symm (away e))
    exact ⟨dist q (G e)/4,by positivity,sectionAt _ _ (by positivity) (by linarith)⟩
  · intro u e ep
    have eq : G e=(γ u).val:=congrArg Subtype.val ep
    apply sectionAt _ _ (by positivity)
    have low : m≤dist q (γ u).val:=least (mem_univ u)
    rw [eq];linarith

/-- A marked analytic local development satisfying the annular derivative
estimate has a continuous inverse on all of punctured three-space. -/
theorem annular_development_homeomorphism {G : V → V} (an : ∀ z,AnalyticAt ℝ G z)
    (q : V) (away : ∀ z,G z≠q) (rank : ∀ z,Function.Bijective (fderiv ℝ G z)) {c : ℝ} (hc : 0<c)
    (bound : ∀ z h,c*dot (G z-q) (G z-q)*dot h h≤dot (fderiv ℝ G z h) (fderiv ℝ G z h)) :
    ∃ H : V ≃ₜ {y : V // y≠q},(H : V → {y : V // y≠q})=centeredDevelopment G q away := by
  let U:={y : V // y≠q}
  let f:=centeredDevelopment G q away
  letI : SimplyConnectedSpace U:=punctured_cartesian_simply_connected q
  letI : LocPathConnectedSpace U:=(show IsOpen {x : V|x≠q} from isOpen_ne).locPathConnectedSpace
  have loc:=(development_local_homeomorph an rank q away).2
  have sep:=T2Space.isSeparatedMap f
  obtain ⟨s,⟨mark,sec⟩,_⟩:=based_monodromy_lift f loc sep (ContinuousMap.id U) (f 0) 0 rfl
    (fun γ st=>annular_development_path_lifts an q away rank hc bound γ 0 st.symm)
  have left : s ∘ f=id:=sep.eq_of_comp_eq loc.isLocallyInjective (s.continuous.comp loc.continuous) continuous_id
    (by funext v;exact congrFun sec (f v)) 0 mark
  exact ⟨{ toFun:=f,invFun:=s,left_inv:=congrFun left,right_inv:=congrFun sec,
           continuous_toFun:=loc.continuous,continuous_invFun:=s.continuous },rfl⟩
end
end Ericksen.OneTwist
