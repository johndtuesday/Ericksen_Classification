import Ericksen.StereoContinuationArcs

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix CylinderModes
open scoped unitInterval ComplexConjugate
local notation "𝕊" => {x : V // dot x x=1}

/-- Lifts of all straight coordinate arcs from the common equatorial mark
produce a single continuous lift of the entire rotated stereographic chart. -/
theorem stereo_arc_chart_lift {E : Type*} [TopologicalSpace E] (p : E → 𝕊)
    (loc : IsLocalHomeomorph p) (sep : IsSeparatedMap p) (a : E)
    (U : Mat) (h : U.transpose*U=1) (s : Bool)
    (along : ∀ z,∃ e,liftPrefix p a (stereoContinuationArc U h s z) 1 e) :
    ∃ A : C(ℂ,E),A 1=a ∧ ∀ z,p (A z)=sphereRulerHomeomorph U h (stereoSphereMap s z) := by
  choose g st tr using fun z=>(lift_prefix_one p a _).mp (along z)
  let H : C(I × ℂ,𝕊):=⟨fun u=>stereoContinuationArc U h s u.2 u.1,
    (sphereRulerHomeomorph U h).continuous.comp ((stereoSphereMap s).continuous.comp
      (continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul (continuous_snd.sub continuous_const))))⟩
  let G (y : I × ℂ):=g y.2 y.1
  have cG : Continuous G:=by
    apply loc.continuous_lift sep H (funext fun y=>congrFun (tr y.2) y.1)
    · rw [show (fun x=>G (0,x))=fun _=>a from funext st];exact continuous_const
    · exact fun z=>(g z).continuous
  have fixed : (g 1 : I → E)=fun _=>a:=by
    apply sep.eq_of_comp_eq loc.isLocallyInjective (g 1).continuous continuous_const _ 0 (st 1)
    have mark:=congrFun (tr 1) 0
    change p (g 1 0)=_ at mark
    rw [st] at mark
    exact funext fun t=>(congrFun (tr 1) t).trans (by simpa [stereoContinuationArc] using mark.symm)
  exact ⟨⟨fun z=>G (1,z),cG.comp (continuous_const.prodMk continuous_id)⟩,congrFun fixed 1,
    fun z=>(congrFun (tr z) 1).trans (stereo_continuation_endpoints U h s z).2⟩

/-- The two lifted coordinate charts agree along the whole equator by
uniqueness from their common point. Gluing the closed hemispheres gives
a global section through that point of the separated local homeomorphism. -/
theorem stereo_arc_sphere_section {E : Type*} [TopologicalSpace E] (p : E → 𝕊)
    (loc : IsLocalHomeomorph p) (sep : IsSeparatedMap p) (a : E)
    (U : Mat) (h : U.transpose*U=1)
    (mark : sphereRulerHomeomorph U h (stereoSphereMap false 1)=p a)
    (along : ∀ s z,∃ e,liftPrefix p a (stereoContinuationArc U h s z) 1 e) :
    ∃ S : 𝕊 → E,Continuous S ∧ (∀ x,p (S x)=x) ∧ S (p a)=a := by
  classical
  choose A start proj using fun s=>stereo_arc_chart_lift p loc sep a U h s (along s)
  have same (z : ℂ) (rim : ‖z‖=1) : A false z=A true (conj z):=by
    let C:=circleMap 0 1
    have rr (t : ℝ) : stereoSphereMap false (C t)=stereoSphereMap true (conj (C t)):=by
      obtain ⟨n,b⟩:=stereo_equator_marks (z:=C t) (by simp [C])
      exact Subtype.ext (n.trans b.symm)
    have eq : (fun t=>A false (C t))=fun t=>A true (conj (C t)):=by
      exact sep.eq_of_comp_eq loc.isLocallyInjective ((A false).continuous.comp (continuous_circleMap 0 1))
        ((A true).continuous.comp (Complex.continuous_conj.comp (continuous_circleMap 0 1)))
        (funext fun t=>(proj _ _).trans ((congrArg _ (rr t)).trans (proj _ _).symm)) 0
        (by simp [C,circleMap,start])
    have mem : z∈range (circleMap 0 1):=by rw [range_circleMap,abs_one];simpa using rim
    obtain ⟨t,rfl⟩:=mem
    exact congrFun eq t
  let u (s : Bool) (x : V):=A s (stereoCoord s x)
  have c (s) : ContinuousOn (u s) (physicalHemisphere s):=fun x hx=>
    (A s).continuous.continuousAt.comp_continuousWithinAt
      ((stereo_coord_smooth_at s x (by linarith only [hx.2])).continuousAt.continuousWithinAt)
  have eq (x : V) (hx : dot x x=1) (zero : x 2=0) : u false x=u true x:=by
    have h0 : stereoHeight false x=0:=zero
    let z:=stereoCoord false x
    have hit : stereoMark false z=x:=stereo_mark_coordinate false x hx h0.ge
    have rim : ‖z‖=1:=(stereo_height_sign false z).2.mp (by rw [hit,h0])
    obtain ⟨n,b⟩:=stereo_equator_marks rim
    have atX : stereoMark true (conj z)=x:=b.trans (n.symm.trans hit)
    change A false z=A true (stereoCoord true x)
    rw [←atX,stereo_coordinate_mark];exact same z rim
  let v (x : V):=if 0≤x 2 then u false x else u true x
  have north : EqOn v (u false) (physicalHemisphere false):=fun x hx=>if_pos hx.2
  have south : EqOn v (u true) (physicalHemisphere true):=by
    intro x hx
    have le : x 2≤0:=by simpa [stereoHeight,poleTurn] using hx.2
    by_cases up : 0≤x 2
    · exact (if_pos up).trans (eq x hx.1 (le_antisymm le up))
    · exact if_neg up
  have cv : ContinuousOn v {x | dot x x=1}:=physical_hemisphere_cover ▸
    ContinuousOn.union_isClosed (physical_hemisphere_closed false) (physical_hemisphere_closed true)
      ((c false).congr north) ((c true).congr south)
  let R:=sphereRulerHomeomorph U h
  have side (s : Bool) (x : 𝕊) (hs : 0≤stereoHeight s x.1) : p (u s x.1)=R x:=
    (proj s _).trans (congrArg R (Subtype.ext (stereo_mark_coordinate s _ x.2 hs)))
  have right (x : 𝕊) : p (v x.1)=R x:=by
    by_cases up : 0≤x.1 2
    · rw [north ⟨x.2,up⟩];exact side false x up
    · have down : 0≤stereoHeight true x.1:=by simpa [stereoHeight,poleTurn] using (le_of_not_ge up)
      rw [south ⟨x.2,down⟩];exact side true x down
  have base : v (stereoMark false 1)=a:=by
    have ht:=congrFun (stereo_equator_marks (z:=(1:ℂ)) (by simp)).1 2
    have mem : stereoMark false 1∈physicalHemisphere false:=⟨stereo_mark_unit _ _,le_of_eq ht.symm⟩
    rw [north mem];change A false (stereoCoord false (stereoMark false 1))=a
    rw [stereo_coordinate_mark,start]
  refine ⟨fun x=>v (R.symm x).1,(continuousOn_iff_continuous_restrict.mp cv).comp R.symm.continuous,
    fun x=>(right _).trans (R.apply_symm_apply x),?_⟩
  rw [←mark];change v (R.symm (R _)).1=a
  rw [R.symm_apply_apply];exact base
end
end Ericksen.Plane.Dilation
