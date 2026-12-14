import Ericksen.WorkBoundaryFlow
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- A zero speed coordinate on a limiting ray is a two-sided minimum
for both complete component flows. Both of its velocity readings vanish. -/
theorem work_boundary_zero_velocity {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (S : ℝ × ℝ → Vec 6 × V) (law : ∀ p,workPlaneLaw d γ S p)
    (positive : ∀ p i,0<(S p).2 i) {z : Vec 6 × V} (limit : z∈closure (range (fun p=>workRayPoint (S p))))
    (i : Fin 3) (zero : z.2 i=0) (r : Fin 2) : ((workLiftMatrix γ r z.1).mulVec z.2) i=0 := by
  let B:=fun t=>(workLiftFlow pos inj γ r (t,z)).2 i
  have minB : IsLocalMin B 0 := Eventually.of_forall fun t=>by
    change (workLiftFlow pos inj γ r (0,z)).2 i≤_
    rw [work_lift_flow_zero,zero]
    exact work_boundary_flow_nonnegative pos inj γ S law positive limit r t i
  have ds : HasDerivAt (fun s=>(workLiftFlow pos inj γ r (s,z)).2) (workLiftField d γ r (workLiftFlow pos inj γ r (0,z))).2 0 := (work_lift_flow_derivative pos inj γ r z 0).snd
  have h:=hasDerivAt_pi.mp ds i
  exact minB.hasDerivAt_eq_zero (by simpa only [work_lift_flow_zero,workLiftField,B] using h)

/-- On any open face of the projective simplex, vanishing of the two
normal velocity readings forces both incoming works at that vertex to
vanish. Each of the three faces is covered with its original labels. -/
theorem work_boundary_open_faces (γ : ℝ) (u : Vec 6) (v : V)
    (rows : ∀ i,v i=0 → ∀ r : Fin 2,((workLiftMatrix γ r u).mulVec v) i=0) :
    (v 0=0 → v 1≠0 → v 2≠0 → u 2=0 ∧ u 4=0) ∧
    (v 1=0 → v 0≠0 → v 2≠0 → u 0=0 ∧ u 5=0) ∧
    (v 2=0 → v 0≠0 → v 1≠0 → u 1=0 ∧ u 3=0) := by
  refine ⟨?_,?_,?_⟩ <;> intro zero ne1 ne2
  · have a:=rows 0 zero 0
    have b:=rows 0 zero 1
    simp [workLiftMatrix,mulVec,dotProduct,Fin.sum_univ_three,zero] at a b
    have c:=b.resolve_right ne1
    exact ⟨c,by simpa [c,ne2] using a⟩
  · have a:=rows 1 zero 0
    have b:=rows 1 zero 1
    simp [workLiftMatrix,mulVec,dotProduct,Fin.sum_univ_three,zero] at a b
    have c:=a.resolve_right ne1
    exact ⟨c,by simpa [c,ne2] using b⟩
  · have a:=rows 2 zero 0
    have b:=rows 2 zero 1
    simp [workLiftMatrix,mulVec,dotProduct,Fin.sum_univ_three,zero,ne1,ne2] at a b
    exact ⟨a,b⟩
end
end Ericksen.OneTwist
