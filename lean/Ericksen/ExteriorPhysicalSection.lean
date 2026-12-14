import Ericksen.ExteriorPhysicalLift

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian AmbientGerm unitInterval

/-- Based, path-independent continuation of the full Cartesian inverse germ on the
whole positive target meridian. Every label has a physical slope-preserving representative. -/
theorem physical_inverse_section {d} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0) {q : V}
    (spin : t.spin≠0) (axis : t.rotation (t.field q)=0) (push : forwardMatch g s t)
    (m : PhysicalMeridian t q g.point) {r : ℝ} (hr : 0≤r) (base : r<m.radius) :
    ∃ S : C(Domain r,AmbientGerm (meridianMark m (r:=r))),
      S (meridianBase m base)=sheet (inverseCoord g.chart) (meridianBase m base) ∧
      (∀ x,(S x).base=x) ∧ (∀ x,PhysicallyRepresented g s t m (S x)) ∧
      ∀ (γ : C(I,Domain r)) (L : C(I,AmbientGerm (meridianMark m (r:=r)))),
        γ 0=meridianBase m base → L 0=S (meridianBase m base) →
        (∀ v,(L v).base=γ v) → ∀ v,L v=S (γ v) := by
  let b:=meridianBase m base
  let e:=sheet (inverseCoord g.chart) b (mark:=meridianMark m)
  let line (x : Domain r) : C(I,Domain r):=⟨fun v=>straight b v x,
    (straight_continuous b).comp (continuous_id.prodMk continuous_const)⟩
  have start (x) : line x 0=b:=straight_start b x
  have finish (x) : line x 1=x:=straight_finish b x
  choose L starts tracks ends using fun x=>physical_path_lift iso pos inj g s t spin axis push m hr base (line x) (start x)
  obtain ⟨S,first,section_,unique⟩:=section_of_straight_lifts AmbientGerm.base
    (base_localHomeomorph (meridianMark_continuous m r)) (base_separated (meridianMark_continuous m r))
    b e (sheet_base _ _) (fun x=>⟨L x,starts x,tracks x⟩)
  refine ⟨S,first,section_,?_,fun γ T hγ hT=>unique γ T hγ (hT.trans first)⟩
  intro x
  have same:=unique (line x) (L x) (start x) (starts x) (tracks x) 1
  rw [finish] at same
  exact same ▸ ends x

/-- An actual analytic chart for the inverse at the original mark, including
when the placement was initially specified by smooth physical data. -/
theorem inverse_analytic_at_mark {d} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) : AnalyticAt ℝ (inverseCoord g.chart) g.point := by
  obtain ⟨b,pb,allFrames⟩:=uniform_inverse_frame_patch d iso pos inj ‖brackets g.state‖ (norm_nonneg _)
  obtain ⟨F⟩:=allFrames g le_rfl
  exact (F.analytic _ (Metric.mem_ball_self pb)).congr F.agrees

/-- Evaluation of the inverse, its Cartesian strain or any other germ-local
observable along a coherent section agrees on a neighborhood with the reading
of each of its actual representatives. -/
theorem local_reading_of_section {X Y : Type*} [TopologicalSpace X] {mark : X → V}
    (S : C(X,AmbientGerm mark)) (sec_ : ∀ x,(S x).base=x)
    (read : (V → V) → V → Y)
    (locality : ∀ (F G : V → V) x,F=ᶠ[𝓝 x] G → read F x=read G x) :
    ∃ f : X → Y, ∀ x F,S x∈graph F univ → f=ᶠ[𝓝 x] fun y=>read F (mark y) := by
  choose R _ eq using fun x=>(S x).analytic
  refine ⟨fun x=>read (R x) (mark x),?_⟩
  intro x F member
  have near:=S.continuous.continuousAt (x:=x) |>.eventually ((graph_open F isOpen_univ).mem_nhds member)
  filter_upwards [near] with y hy
  have agrees:=(Germ.coe_eq.mp ((eq y).symm.trans hy.2))
  rw [sec_] at agrees
  exact locality _ _ _ agrees

/-- One global inverse placement value and one Cartesian strain field on the
meridian agree near every label with the same actual slope-preserving chart.
Agreement at the base uses the original chart. -/
theorem physical_inverse_and_strain {d} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0) {q : V}
    (spin : t.spin≠0) (axis : t.rotation (t.field q)=0) (push : forwardMatch g s t)
    (m : PhysicalMeridian t q g.point) {r : ℝ} (hr : 0≤r) (base : r<m.radius) :
    ∃ f : Domain r → V × Mat,
      f=ᶠ[𝓝 (meridianBase m base)] (fun u=>(inverseCoord g.chart (meridianMark m u),spatialB g.chart (meridianMark m u))) ∧
      ∀ x : Domain r,∃ h : BasedFrame d,h.point=meridianMark m x ∧ forwardMatch h s t ∧
        forceSlope (placed h.chart) s h.chart.base.coords=forceSlope (placed g.chart) s g.chart.base.coords ∧
        forceSlope (inverseCoord h.chart) t h.point=forceSlope (inverseCoord g.chart) t g.point ∧
        f=ᶠ[𝓝 x] (fun u=>(inverseCoord h.chart (meridianMark m u),spatialB h.chart (meridianMark m u))) := by
  obtain ⟨S,first,sec_,reps,_⟩:=physical_inverse_section iso pos inj g s t spin axis push m hr base
  let read (F : V → V) (z : V):= (F z,inverseStrain F z)
  have local_ (F G : V → V) (x : V) (eq : F=ᶠ[𝓝 x] G) : read F x=read G x := by
    have J : jac F x=jac G x:=by unfold jac; rw [eq.fderiv_eq]
    change (F x,inverseStrain F x)=(G x,inverseStrain G x)
    rw [eq.self_of_nhds]
    exact congrArg (fun A : Mat=>(G x,A.adjugate*A.adjugate.transpose)) J
  obtain ⟨f,germs⟩:=local_reading_of_section S sec_ read local_
  have physical (x : Domain r) (h : BasedFrame d) (pt : h.point=meridianMark m x)
      (rep : S x∈graph (inverseCoord h.chart) univ) :
      f=ᶠ[𝓝 x] fun u=>(inverseCoord h.chart (meridianMark m u),spatialB h.chart (meridianMark m u)) := by
    have atMark : ∀ᶠ y in 𝓝 (meridianMark m x),inverseStrain (inverseCoord h.chart) y=spatialB h.chart y := by
      exact (congrArg (fun v : V=>∀ᶠ y in 𝓝 v,inverseStrain (inverseCoord h.chart) y=spatialB h.chart y) pt).mp
        ((inverse_strain_germ h.chart h.inc.1).mono fun _ hv=>hv.2)
    filter_upwards [germs x _ rep,(meridianMark_continuous m r).continuousAt.eventually atMark] with y hy hs
    exact hy.trans (Prod.ext rfl hs)
  let b:=meridianBase m base
  have atBase : AnalyticAt ℝ (inverseCoord g.chart) (meridianMark m b):= by
    rw [meridianMark_base]; exact inverse_analytic_at_mark iso pos inj g
  have original : S b∈graph (inverseCoord g.chart) univ:=first ▸ (sheet_graph _ atBase _ univ).mpr ⟨mem_univ _,EventuallyEq.rfl⟩
  refine ⟨f,physical b g (meridianMark_base m base).symm original,?_⟩
  intro x
  obtain ⟨h,point,H,A,B,member⟩:=reps x
  rw [sec_] at point
  exact ⟨h,point,H,A,B,physical x h point member⟩

end
end Ericksen.Plane.ScrewExterior
