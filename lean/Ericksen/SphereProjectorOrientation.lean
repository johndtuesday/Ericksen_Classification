import Ericksen.HemisphereDirectorSection

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix Phase Frame Cartesian Compatibility Metric

/-- Two continuous hemisphere unit sections of the same line field have
one relative sign on their entire common equator. -/
theorem equatorial_director_sign (P : V → Mat) (g : sphereProjectorGerms P)
    (u : Bool → V → V) (cont : ∀ s,ContinuousOn (u s) (physicalHemisphere s))
    (unit : ∀ s,∀ x∈physicalHemisphere s,dot (u s x) (u s x)=1 ∧ (P x).mulVec (u s x)=u s x) :
    ∃ a : ℝ,(a=1 ∨ a= -1) ∧ ∀ x,dot x x=1 → x 2=0 → u false x=a • u true x := by
  let E:=fun t : ℝ=>stereoMark false (circleMap 0 1 t)
  have cE : Continuous E:=(stereo_mark_continuous false).comp (continuous_circleMap 0 1)
  have unitE (t) : dot (E t) (E t)=1:=stereo_mark_unit _ _
  have eqE (t) : E t 2=0:=congrFun (stereo_equator_marks (z:=circleMap 0 1 t) (by simp)).1 2
  have both (s : Bool) (t) : E t∈physicalHemisphere s:=by
    refine ⟨unitE t,?_⟩;cases s <;> simp [stereoHeight,poleTurn,eqE]
  have c (s) := (cont s).comp_continuous cE (both s)
  let a:=fun t=>dot (u false (E t)) (u true (E t))
  have ca : Continuous a:=(c false).matrix_dotProduct (c true)
  have rel (t) : (a t=1 ∨ a t= -1) ∧ u false (E t)=a t • u true (E t):=
    projector_unit_pair P g _ (unitE t) _ _ (unit false _ (both false t)).1 (unit true _ (both true t)).1
      (unit false _ (both false t)).2 (unit true _ (both true t)).2
  have noCross (b d : ℝ) (hb : a b= -1) (hd : a d=1) : False:=by
    obtain ⟨t,zero⟩:=intermediate_value_univ b d ca (show 0∈Icc (a b) (a d) by rw [hb,hd];constructor <;> norm_num)
    rcases (rel t).1 with h|h <;> linarith only [zero,h]
  have same (t) : a t=a 0:=by
    rcases (rel t).1 with ht|ht <;> rcases (rel 0).1 with hb|hb
    · rw [ht,hb]
    · exact (noCross 0 t hb ht).elim
    · exact (noCross t 0 ht hb).elim
    · rw [ht,hb]
  refine ⟨a 0,(rel 0).1,fun x hx equator=>?_⟩
  have h0 : stereoHeight false x=0:=equator
  let z:=stereoCoord false x
  have hit : stereoMark false z=x:=stereo_mark_coordinate false x hx h0.ge
  have rim : ‖z‖=1:=(stereo_height_sign false z).2.mp (by rw [hit,h0])
  have mem : z∈range (circleMap 0 1):=by rw [range_circleMap,abs_one];simpa using rim
  obtain ⟨t,atZ⟩:=mem
  have atX : E t=x:=by dsimp [E];rw [atZ,hit]
  simpa only [same t,atX] using (rel t).2

/-- Local analytic unit representatives determine a continuous global unit
vector in the image of the physical projector at every unit-sphere point. -/
theorem sphere_projector_unit_section (P : V → Mat) (g : sphereProjectorGerms P) :
    ∃ v : V → V,ContinuousOn v {x | dot x x=1} ∧
      ∀ x,dot x x=1 → dot (v x) (v x)=1 ∧ (P x).mulVec (v x)=v x := by
  choose u c data using hemisphere_unit_director P g
  obtain ⟨a,sign,eq⟩:=equatorial_director_sign P g u c data
  let v:=fun x : V=>if 0≤x 2 then u false x else a • u true x
  have north : EqOn v (u false) (physicalHemisphere false):=fun x hx=>if_pos hx.2
  have south : EqOn v (fun x=>a • u true x) (physicalHemisphere true):=by
    intro x hx
    have le : x 2≤0:=by simpa [stereoHeight,poleTurn] using hx.2
    by_cases up : 0≤x 2
    · exact (if_pos up).trans (eq x hx.1 (le_antisymm le up))
    · exact if_neg up
  have cv:=ContinuousOn.union_isClosed (physical_hemisphere_closed false) (physical_hemisphere_closed true)
    ((c false).congr north) ((continuousOn_const.smul (c true)).congr south)
  refine ⟨v,physical_hemisphere_cover ▸ cv,fun x hx=>?_⟩
  by_cases up : 0≤x 2
  · rw [north ⟨hx,up⟩];exact data false x ⟨hx,up⟩
  · have h : x∈physicalHemisphere true:=⟨hx,by simpa [stereoHeight,poleTurn] using (le_of_not_ge up)⟩
    rw [south h]
    obtain ⟨one,fixed⟩:=data true x h
    constructor
    · rcases sign with rfl|rfl
      · simpa only [one_smul] using one
      · simpa only [neg_one_smul,show dot=dotProduct from rfl,neg_dotProduct_neg] using one
    · rw [mulVec_smul,fixed]

/-- The exact transverse-orientation conclusion needed to remove the sign
input from the analytic sphere lift. -/
theorem sphere_projector_orientation (P : V → Mat) (g : sphereProjectorGerms P) :
    ∃ v : V → V,ContinuousOn v {x | dot x x=1} ∧ ∀ x,dot x x=1 → (P x).mulVec (v x)≠0 := by
  obtain ⟨v,c,unit⟩:=sphere_projector_unit_section P g
  refine ⟨v,c,fun x hx=>?_⟩
  obtain ⟨one,fixed⟩:=unit x hx
  rw [fixed];intro zero;simp [zero,dot] at one

/-- A single ambient director represents the line projector analytically
near every sphere point, with a locally fixed sign relative to every
continuous local unit representative. -/
theorem sphere_analytic_director (P : V → Mat) (g : sphereProjectorGerms P) :
    ∃ E : V → V,∀ x,dot x x=1 →
      (AnalyticAt ℝ E x ∧ ∀ᶠ y in 𝓝 x,dot (E y) (E y)=1 ∧ P y=Tilt.tensor E E y) ∧
      ∀ e : V → V,ContinuousAt e x → (∀ᶠ y in 𝓝 x,dot (e y) (e y)=1 ∧ P y=Tilt.tensor e e y) →
        (E =ᶠ[𝓝 x] e ∨ E =ᶠ[𝓝 x] -e) := by
  obtain ⟨v,c,nz⟩:=sphere_projector_orientation P g
  exact ⟨_,fun x hx=>⟨sphere_analytic_director_of_continuous_orientation P g v c nz x hx,
    fun e=>signed_director_agrees_near P v e x hx c (nz x hx)⟩⟩

end
end Ericksen.Plane.Dilation
