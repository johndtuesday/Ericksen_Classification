import Ericksen.ProjectiveBoundaryTest
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- Each complete lifted clock preserves all three quadratic charges. -/
theorem work_lift_flow_charges {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (r : Fin 2) (x : Vec 6 × V) (t : ℝ) :
    netWorkCharges (netWorkLambda d) (workLiftFlow pos inj γ r (t,x)).1=netWorkCharges (netWorkLambda d) x.1 := by
  obtain ⟨hq,hj,_,_,_⟩:=net_work_gaps inj
  let U:=fun s=>(workLiftFlow pos inj γ r (s,x)).1
  have sol (s) : HasDerivAt U (workOrbitField d r (U s)) s := (work_lift_flow_derivative pos inj γ r x s).fst
  have h:=net_work_charges_on_interval hq hj (convex_univ : Convex ℝ (univ : Set ℝ)) U
    (fun s _=>by by_cases hr : r=0
                 · exact Or.inl (by simpa only [workOrbitField,if_pos hr] using sol s)
                 · exact Or.inr (by simpa only [workOrbitField,if_neg hr] using sol s)) (mem_univ t) (mem_univ 0)
  simpa only [U,work_lift_flow_zero] using h

/-- All three charges retain their initial values after any ordered pair
of signed clock increments, even for nonphysical initial data. -/
theorem work_parameter_charges {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (x : Vec 6 × V) (p : ℝ × ℝ) :
    netWorkCharges (netWorkLambda d) (workParameterPlane pos inj γ x p).1=netWorkCharges (netWorkLambda d) x.1 :=
  (work_lift_flow_charges pos inj γ 1 _ p.2).trans (work_lift_flow_charges pos inj γ 0 x p.1)

/-- Every limit of the joint work and normalized speeds is on the same
three charge levels as the original state. -/
theorem work_ray_closure_charges {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (x : Vec 6 × V) {z : Vec 6 × V}
    (limit : z∈closure (range (fun p=>workRayPoint (workParameterPlane pos inj γ x p)))) :
    netWorkCharges (netWorkLambda d) z.1=netWorkCharges (netWorkLambda d) x.1 := by
  have ct : Continuous (netWorkCharges (netWorkLambda d)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [netWorkCharges] <;> fun_prop
  apply closure_minimal (t:={y : Vec 6 × V | netWorkCharges (netWorkLambda d) y.1=netWorkCharges (netWorkLambda d) x.1})
    _ (isClosed_eq (ct.comp continuous_fst) continuous_const) limit
  rintro _ ⟨p,rfl⟩;exact work_parameter_charges pos inj γ x p

/-- An incoming fork forces the corresponding charge to vanish. This
implication alone needs no signs, inequalities, or spectral gaps. -/
theorem incoming_fork_zero_charge (q : ℝ) (u : Vec 6) (fork : incomingWorkFork u) :
    ∃ i,netWorkCharges q u i=0 := by
  rcases fork with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact ⟨0,by simp [netWorkCharges,a,b]⟩
  · exact ⟨1,by simp [netWorkCharges,a,b]⟩
  · exact ⟨2,by simp [netWorkCharges,a,b]⟩

/-- If a normalized speed approaches zero on the whole positive solution
plane, at least one charge already vanished at the initial state. -/
theorem boundary_requires_zero_charge {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (γ : ℝ)
    (x : Vec 6 × V) (law : ∀ p,workPlaneLaw d γ (workParameterPlane pos inj γ x) p)
    (positive : ∀ p i,0<(workParameterPlane pos inj γ x p).2 i) {z : Vec 6 × V}
    (limit : z∈closure (range (fun p=>workRayPoint (workParameterPlane pos inj γ x p)))) (boundary : ∃ i,z.2 i=0) :
    ∃ i,netWorkCharges (netWorkLambda d) x.1 i=0 := by
  rw [← work_ray_closure_charges pos inj γ x limit]
  exact incoming_fork_zero_charge _ _ (projective_work_boundary_test pos inj γ _ law positive limit boundary)
end
end Ericksen.OneTwist
