import Ericksen.PhysicalWorkProduct
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Plane.CylinderModes
noncomputable section

/-- Homogeneous speed scaling leaves the six work coordinates fixed. -/
def workLiftScale (c : ℝ) (x : Vec 6 × V) : Vec 6 × V := (x.1,c • x.2)

/-- Normalization by the sum of the three speeds gives the projective
representative used in the boundary test. -/
def workRayPoint (x : Vec 6 × V) := workLiftScale (∑ i,x.2 i)⁻¹ x

/-- Scaling the initial speed commutes with the entire work and lift flow,
including zero scaling and signed time. -/
theorem work_lift_flow_scale {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (r : Fin 2) (x : Vec 6 × V) (c t : ℝ) :
    workLiftFlow pos inj γ r (t,workLiftScale c x)=workLiftScale c (workLiftFlow pos inj γ r (t,x)) := by
  let P:=workLiftFlow pos inj γ r
  have reg : ContDiff ℝ 1 (workLiftField d γ r) := (work_lift_field_smooth d γ r).of_le (by decide)
  apply connected_ode_agreement reg isOpen_univ isPreconnected_univ (s:=0) (mem_univ _)
    (f:=fun v=>P (v,workLiftScale c x)) (g:=fun v=>workLiftScale c (P (v,x))) _ _ _ (mem_univ t)
  · simp [P,work_lift_flow_zero]
  · exact fun v _=>work_lift_flow_derivative pos inj γ r _ v
  · intro v _
    have h:=work_lift_flow_derivative pos inj γ r x v
    have a : HasDerivAt (fun s=>(P (s,x)).1) (workLiftField d γ r (P (v,x))).1 v := h.fst
    have b : HasDerivAt (fun s=>(P (s,x)).2) (workLiftField d γ r (P (v,x))).2 v := h.snd
    have both:=HasDerivAt.prodMk a (HasDerivAt.const_smul c b)
    simpa only [workLiftScale,workLiftField,Matrix.mulVec_smul] using both

/-- A component flow starting at a point of a solution plane agrees for
all signed times with the corresponding translated coordinate slice. -/
theorem work_plane_increment {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (γ : ℝ)
    (S : ℝ × ℝ → Vec 6 × V) (law : ∀ p,workPlaneLaw d γ S p) (p : ℝ × ℝ) (t : ℝ) (r : Fin 2) :
    workLiftFlow pos inj γ r (t,S p)=S (if r=0 then (p.1+t,p.2) else (p.1,p.2+t)) := by
  let Y:=fun v : ℝ=>S (if r=0 then (p.1+v,p.2) else (p.1,p.2+v))
  have reg : ContDiff ℝ 1 (workLiftField d γ r) := (work_lift_field_smooth d γ r).of_le (by decide)
  apply connected_ode_agreement reg isOpen_univ isPreconnected_univ (s:=0) (mem_univ _)
    (f:=fun v=>workLiftFlow pos inj γ r (v,S p)) (g:=Y) _ _ _ (mem_univ t)
  · simp [Y,work_lift_flow_zero]
  · exact fun v _=>work_lift_flow_derivative pos inj γ r _ v
  · intro v _
    fin_cases r
    · simpa [Y] using ((law (p.1+v,p.2)).1.scomp v ((hasDerivAt_id v).const_add p.1))
    · simpa [Y] using ((law (p.1,p.2+v)).2.scomp v ((hasDerivAt_id v).const_add p.2))

/-- Every flow from a limit of normalized work and speed states stays
componentwise nonnegative for both signs of time and both increments. -/
theorem work_boundary_flow_nonnegative {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (S : ℝ × ℝ → Vec 6 × V) (law : ∀ p,workPlaneLaw d γ S p)
    (positive : ∀ p i,0<(S p).2 i) {z : Vec 6 × V} (limit : z∈closure (range (fun p=>workRayPoint (S p))))
    (r : Fin 2) (t : ℝ) (i : Fin 3) : 0≤(workLiftFlow pos inj γ r (t,z)).2 i := by
  have cont : Continuous (fun x : Vec 6 × V=>(workLiftFlow pos inj γ r (t,x)).2 i) :=
    continuous_iff_continuousAt.mpr fun x=>(continuous_apply i).continuousAt.comp (continuousAt_snd.comp
      ((work_lift_flow_analytic pos inj γ r (t,x)).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)))
  apply closure_minimal (t:={x : Vec 6 × V | 0≤(workLiftFlow pos inj γ r (t,x)).2 i}) _ (isClosed_le continuous_const cont) limit
  rintro _ ⟨p,rfl⟩
  change 0≤(workLiftFlow pos inj γ r (t,workLiftScale _ (S p))).2 i
  rw [work_lift_flow_scale,work_plane_increment pos inj γ S law]
  exact (mul_pos (inv_pos.mpr (Finset.sum_pos (fun j _=>positive p j) Finset.univ_nonempty)) (positive _ i)).le
end
end Ericksen.OneTwist
