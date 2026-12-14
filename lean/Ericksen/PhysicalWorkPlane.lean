import Ericksen.WorkPlaneContinuation
import Ericksen.PrincipalMaterialClocks
import Ericksen.PrincipalWorkCharges
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The six ordered works and the three signed physical speeds. -/
def physicalWorkLift (L : Fin 3 → V → ℝ) (X : V → V) (y : V) : Vec 6 × V :=
  (netOrderedWorks L X y,fun i=>netSpeed L X i y)

/-- The coordinate speed matrix agrees entrywise with the actual matrix
from the common metric equations, for either of the two increments. -/
theorem physical_lift_matrix (L : Fin 3 → V → ℝ) (X : V → V) (γ : ℝ) (y : V) (r : Fin 2) :
    workLiftMatrix γ r (netOrderedWorks L X y)=netSpeedMatrix (fun a b=>netSimilarityWork L X a b y) γ r.castSucc := by
  ext i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;> rfl

/-- For either actual component flow, the ordinary derivative of the nine
physical readings is exactly the polynomial work and speed field. -/
theorem physical_work_lift_along_curve {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ (r : Fin 2) (g : ℝ → V) (t : ℝ),g t=y →
      HasDerivAt g (netComponentField X r.castSucc y) t →
      HasDerivAt (fun s=>physicalWorkLift L X (g s)) (workLiftField d γ r (physicalWorkLift L X y)) t := by
  filter_upwards [net.2.2.2,law,physical_autonomous_work_system pos inj net law] with y h rate works
  intro r g t eq tang
  subst y
  have component {a : V → ℝ} (reg : DifferentiableAt ℝ a (g t)) :
      HasDerivAt (fun s=>a (g s)) (along (netComponentField X r.castSucc) a (g t)) t :=
    reg.hasFDerivAt.comp_hasDerivAt _ tang
  have hw (j : Fin 6) : DifferentiableAt ℝ (fun y=>netOrderedWorks L X y j) (g t) := by
    fin_cases j <;> apply net_similarity_work_differentiable h.1 rate.1
  apply HasDerivAt.prodMk
  · apply hasDerivAt_pi.mpr
    intro j
    have hj:=component (hw j)
    fin_cases r
    · change HasDerivAt _ (netFirstWorkField (netWorkLambda d) (netOrderedWorks L X (g t)) j) _
      rw [← (works j).1]
      exact hj
    · change HasDerivAt _ (netSecondWorkField (netWorkLambda d) (netOrderedWorks L X (g t)) j) _
      rw [← (works j).2]
      exact hj
  · apply hasDerivAt_pi.mpr
    intro j
    have c:=component (a:=netSpeed L X j) (((h.1 j).differentiableAt (by decide)).exp.mul (differentiableAt_pi.mp rate.1 j))
    rw [net_similarity_speed_lift (fun i=>(h.1 i).differentiableAt (by decide)) (inv_injective.comp inj) rate,
      ← physical_lift_matrix L X γ (g t) r] at c
    exact c

/-- A local two-clock surface obtained by following the material components
of the common similarity and reading the physical works and speeds. -/
def physicalClockSurface (L : Fin 3 → V → ℝ) (X : V → V) (γ : ℝ) (o : V) (p : ℝ × ℝ) :=
  physicalWorkLift L X (principalClockPoint o (X o) (fun i=>netAxisRate L X γ i o) p)

/-- The actual material surface satisfies both work/lift equations near
zero. Its derivation uses the two physical metrics and a differentiable
common similarity. It has no analytic initial-deformation premise. -/
theorem physical_clock_surface_law {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    ∀ᶠ p in 𝓝 0,workPlaneLaw d γ (physicalClockSurface L X γ F.base.coords) p := by
  let o:=F.base.coords
  let A:=fun i=>netAxisRate L X γ i o
  let C:=principalClockPoint o (X o) A
  filter_upwards [(principal_clock_point_tendsto o (X o) A).eventually
    (physical_work_lift_along_curve pos inj net law),physical_clock_derivatives inj net law] with p h c
  exact ⟨h 0 (fun s=>C (s,p.2)) _ rfl c.1,h 1 (fun t=>C (p.1,t)) _ rfl c.2⟩

/-- The canonical whole-plane extension agrees with the actual material
surface on a real neighborhood and obeys both equations on all of ℝ². -/
theorem physical_work_plane_continuation {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    let S:=workParameterPlane pos inj γ (physicalWorkLift L X F.base.coords)
    S =ᶠ[𝓝 0] physicalClockSurface L X γ F.base.coords ∧ ∀ p,workPlaneLaw d γ S p := by
  have h:=physical_clock_surface_law pos inj net law
  have eq : physicalClockSurface L X γ F.base.coords 0=physicalWorkLift L X F.base.coords := by
    simp only [physicalClockSurface,principal_clock_point_zero]
  exact eq ▸ And.intro (work_parameter_matches_germ pos inj γ _ h) (work_plane_law_everywhere pos inj γ _ h)
end
end Ericksen.OneTwist
