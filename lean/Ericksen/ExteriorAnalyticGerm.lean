import Ericksen.ScrewExteriorContinuation
import Ericksen.CenteredBallGluing
import Mathlib.Topology.Germ

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Filter Set Topology Metric Local Phase

/-- A germ in the full Cartesian target space, based over a label. Equality
therefore retains transverse derivatives which restriction to a meridian loses. -/
structure AmbientGerm {X : Type*} (mark : X → V) where
  base : X
  value : Germ (𝓝 (mark base)) V
  analytic : ∃ F : V → V, AnalyticAt ℝ F (mark base) ∧ value=↑F

namespace AmbientGerm
variable {X : Type*} [TopologicalSpace X] {mark : X → V}

/-- An open chart names a single ambient representative at each of its labels. -/
def graph (F : V → V) (U : Set X) : Set (AmbientGerm mark) :=
  {g | g.base∈U ∧ g.value=↑F}

instance : TopologicalSpace (AmbientGerm mark) :=
  TopologicalSpace.generateFrom {A | ∃ (F : V → V) (U : Set X), IsOpen U ∧ A=graph F U}

theorem graph_open (F : V → V) {U : Set X} (h : IsOpen U) : IsOpen (graph (mark:=mark) F U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨F,U,h,rfl⟩

/-- Values outside the analytic locus play no role in this chart. -/
def sheet (F : V → V) (x : X) : AmbientGerm mark := by
  classical
  exact if h : AnalyticAt ℝ F (mark x) then ⟨x,↑F,F,h,rfl⟩
    else ⟨x,↑(fun _ : V=>(0:V)),_,analyticAt_const,rfl⟩

omit [TopologicalSpace X] in
@[simp] theorem sheet_base (F : V → V) (x : X) : (sheet (mark:=mark) F x).base=x := by
  classical
  unfold sheet; split <;> rfl

omit [TopologicalSpace X] in
theorem sheet_eq (g : AmbientGerm mark) (F : V → V) (an : AnalyticAt ℝ F (mark g.base))
    (eq : g.value=↑F) : sheet F g.base=g := by
  classical
  cases g with
  | mk x v h =>
    change sheet F x=_
    change v=(↑F : Germ (𝓝 (mark x)) V) at eq
    subst v
    rw [sheet,dif_pos an]

omit [TopologicalSpace X] in
theorem sheet_graph (F : V → V) {x : X} (an : AnalyticAt ℝ F (mark x))
    (H : V → V) (U : Set X) :
    sheet (mark:=mark) F x∈graph H U ↔ x∈U ∧ F=ᶠ[𝓝 (mark x)] H := by
  classical
  rw [sheet,dif_pos an]
  exact and_congr_right fun _=>Germ.coe_eq

theorem base_continuous : Continuous (base (mark:=mark)) := by
  apply continuous_def.mpr
  intro U ou
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  obtain ⟨F,_,h⟩:=g.analytic
  exact mem_of_superset ((graph_open (mark:=mark) F ou).mem_nhds ⟨hg,h⟩) (fun _ hm=>hm.1)

theorem sheet_continuousOn (cm : Continuous mark) (F : V → V) :
    ContinuousOn (sheet (mark:=mark) F) {x | AnalyticAt ℝ F (mark x)} := by
  apply continuousOn_iff_continuous_restrict.mpr
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨H,U,ou,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨xu,eq⟩:=(sheet_graph F x.property H U).mp hx
  have near := (cm.comp continuous_subtype_val).continuousAt (x:=x) |>.eventually (eventually_eventually_nhds.mpr eq)
  filter_upwards [near,continuous_subtype_val.continuousAt (x:=x) |>.eventually (ou.mem_nhds xu)] with y hy hu
  exact (sheet_graph F y.property H U).mpr ⟨hu,hy⟩

/-- Local charts of the analytic germ space are restrictions of its projection. -/
theorem base_localHomeomorph (cm : Continuous mark) : IsLocalHomeomorph (base (mark:=mark)) := by
  apply IsLocalHomeomorph.mk
  intro g
  obtain ⟨F,an,eq⟩:=g.analytic
  let U : Set X:={x | AnalyticAt ℝ F (mark x)}
  have ou : IsOpen U:=(isOpen_analyticAt ℝ F).preimage cm
  let chart : PartialHomeomorph (AmbientGerm mark) X :=
    { toFun := base
      invFun := sheet F
      source := graph F U
      target := U
      map_source' := fun _ h=>h.1
      map_target' := fun x h=>(sheet_graph F h F U).mpr ⟨h,EventuallyEq.rfl⟩
      left_inv' := fun _ h=>sheet_eq _ F h.1 h.2
      right_inv' := fun x _=>sheet_base F x
      open_source := graph_open F ou
      open_target := ou
      continuousOn_toFun := base_continuous.continuousOn
      continuousOn_invFun := sheet_continuousOn cm F }
  exact ⟨chart,⟨an,eq⟩,fun _ _=>rfl⟩

/-- The real analytic identity theorem separates unequal ambient germs over the
same label, even when the label map ranges over a lower-dimensional meridian. -/
theorem base_separated (cm : Continuous mark) : IsSeparatedMap (base (mark:=mark)) := by
  rintro ⟨x,v,hv⟩ ⟨y,w,hw⟩ h neq
  change x=y at h
  subst y
  obtain ⟨F,af,vf⟩:=hv
  obtain ⟨G,ag,wg⟩:=hw
  obtain ⟨b,pb,both⟩:=Metric.mem_nhds_iff.mp (af.eventually_analyticAt.and ag.eventually_analyticAt)
  let B:=ball (mark x) b
  let U:=mark ⁻¹' B
  have ou : IsOpen U:=isOpen_ball.preimage cm
  have mx : mark x∈B:=mem_ball_self pb
  refine ⟨graph F U,graph G U,graph_open F ou,graph_open G ou,⟨mx,vf⟩,⟨mx,wg⟩,?_⟩
  apply Set.disjoint_left.mpr
  intro k kf kg
  have same : F=ᶠ[𝓝 (mark k.base)] G:=Germ.coe_eq.mp (kf.2.symm.trans kg.2)
  have regF : AnalyticOnNhd ℝ F B:=fun _ h=>(both h).1
  have regG : AnalyticOnNhd ℝ G B:=fun _ h=>(both h).2
  have onB:=regF.eqOn_of_preconnected_of_eventuallyEq regG (convex_ball _ _).isPreconnected kf.1 same
  have atX : F=ᶠ[𝓝 (mark x)] G:=mem_of_superset (isOpen_ball.mem_nhds mx) (fun _ h=>onB h)
  have vw:=vf.trans (atX.germ_eq.trans wg.symm)
  apply neq
  cases vw
  rfl

end AmbientGerm
end
end Ericksen.Plane.ScrewExterior
