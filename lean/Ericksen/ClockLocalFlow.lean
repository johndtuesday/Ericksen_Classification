import Ericksen.FinitePathSubstitution
import Ericksen.FinitePathResolvent
import Ericksen.ClockIntegralPaths
namespace Ericksen.Repeated
open Set Metric Filter Topology Ericksen.Local Ericksen.Frame Ericksen.Plane
open scoped ContDiff NNReal
noncomputable section

/-- A C³ vector-field germ has a local flow jointly C³ at zero time and the
given starting point. Its signed time derivative is the original field on
a product neighborhood, and its zero-time slice is the identity. -/
theorem clock_local_flow {b : V → V} {x : V} (s : ContDiffAt ℝ 3 b x) :
    ∃ Φ : ℝ×V→V, ContDiffAt ℝ 3 Φ (0,x) ∧ (∀ y,Φ (0,y)=y) ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),x), HasDerivAt (fun t=>Φ (t,z.2)) (b (Φ z)) z.1 := by
  obtain ⟨f,sf,compact,germ⟩:=clock_field_cutoff s
  obtain ⟨G,C,data⟩:=clock_picard_curves sf compact
  let F : C(V,V) := ⟨f,sf.continuous⟩
  let P (p : Arc V) := volterra (F.comp p)
  let arc (z : ℝ×V) := clockArc G (fun y=>(data y).1) z.1 z.2
  have sr : ContDiff ℝ 3 P := volterra.contDiff.comp (finite_path_substitution 3 f sf)
  obtain ⟨H,hs,law⟩:=finite_path_resolvent (k:=3) P (by decide) sr (constantArc x)
  let param (z : ℝ×V) := (z.1,constantArc z.2)
  have par : ContDiff ℝ 3 param := contDiff_fst.prodMk ((constantArc : V →L[ℝ] Arc V).contDiff.comp contDiff_snd)
  let last : UnitTime := ⟨1,by simp⟩
  let eval : Arc V →L[ℝ] V := ContinuousMap.evalCLM ℝ last
  have ans : ContDiffAt ℝ 3 (fun z : ℝ×V=>eval (H (param z))) (0,x) :=
    eval.contDiff.contDiffAt.comp (0,x) (hs.comp (f:=param) (0,x) par.contDiffAt)
  have small : ∀ᶠ z : ℝ×V in 𝓝 (0,x), |z.1|<1 :=
    continuous_fst.abs.continuousAt.eventually_lt continuousAt_const (by simp)
  have tend : Tendsto (fun z : ℝ×V=>(z.1,arc z)) (𝓝 (0,x)) (𝓝 (0,constantArc x)) :=
    continuous_fst.continuousAt.prodMk_nhds (clock_arc_limit _ (fun y t h=>((data y).2.2 t h).2) x)
  let Φ (z : ℝ×V) := G z.2 z.1
  have smooth : ContDiffAt ℝ 3 Φ (0,x) := by
    apply ans.congr_of_eventuallyEq
    filter_upwards [small,tend law] with z ht hz
    have eq:=clock_arc_integral (fun y=>(data y).1) (fun y=>(data y).2.1) F (fun y t h=>((data y).2.2 t h).1) ht z.2
    have sub : arc z-z.1 • P (arc z)=constantArc z.2 := sub_eq_iff_eq_add.mpr eq
    change H (z.1,arc z-z.1 • P (arc z))=arc z at hz
    rw [sub] at hz
    change Φ z=eval (H (z.1,constantArc z.2))
    rw [hz]
    change G z.2 z.1=G z.2 (z.1*1)
    simp
  have zero (y : V) : Φ (0,y)=y := (data y).2.1
  refine ⟨Φ,smooth,zero,?_⟩
  have lim : Tendsto Φ (𝓝 (0,x)) (𝓝 x) := by simpa only [zero] using smooth.continuousAt.tendsto
  filter_upwards [small,lim germ] with z ht hz
  rw [←hz]
  exact ((data z.2).2.2 z.1 ht).1

end
end Ericksen.Repeated
