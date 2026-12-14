import Ericksen.WorkBoundaryFaces
namespace Ericksen.OneTwist
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- Each entire lifted flow preserves both spin energies of its initial work. -/
theorem work_lift_flow_energy {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (γ : ℝ)
    (r : Fin 2) (x : Vec 6 × V) (a : V) (ha : a=(fun _=>1) ∨ a=d) (t : ℝ) :
    workOrbitEnergy a (workLiftFlow pos inj γ r (t,x)).1=workOrbitEnergy a x.1 := by
  let P:=fun v=>workLiftFlow pos inj γ r (v,x)
  have deriv (v : ℝ) : HasDerivAt (fun s=>workOrbitEnergy a (P s).1) 0 v := by
    have du : HasDerivAt (fun s=>(P s).1) (workOrbitField d r (P v).1) v :=
      (work_lift_flow_derivative pos inj γ r x v).fst
    have h:=((work_orbit_energy_smooth a).differentiable (by decide) (P v).1).hasFDerivAt.comp_hasDerivAt v du
    simpa only [work_orbit_energy_invariant pos inj r _ a ha] using h
  simpa only [P,work_lift_flow_zero] using
    is_const_of_deriv_eq_zero (fun s=>(deriv s).differentiableAt) (fun s=>(deriv s).deriv) t 0

/-- A single finite bound controls the work over the whole parameter plane
through any initial state, with either sign and any size of both clocks. -/
theorem work_parameter_uniform_bound {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (x : Vec 6 × V) : ∃ R : ℝ,0≤R ∧ ∀ p,‖(workParameterPlane pos inj γ x p).1‖≤R := by
  obtain ⟨R,hR,bound⟩:=work_orbit_energy_level_bound pos inj x.1
  refine ⟨R,hR,fun p=>bound _ ?_ ?_⟩ <;> unfold workParameterPlane
  · exact (work_lift_flow_energy pos inj γ 1 _ _ (Or.inl rfl) _).trans
      (work_lift_flow_energy pos inj γ 0 _ _ (Or.inl rfl) _)
  · exact (work_lift_flow_energy pos inj γ 1 _ _ (Or.inr rfl) _).trans
      (work_lift_flow_energy pos inj γ 0 _ _ (Or.inr rfl) _)

/-- Normalizing three strictly positive speeds gives positive coordinates
with unit sum. Each coordinate is bounded by one. -/
theorem work_ray_simplex (x : Vec 6 × V) (h : ∀ i,0<x.2 i) :
    (∑ i,(workRayPoint x).2 i)=1 ∧ ∀ i,0<(workRayPoint x).2 i ∧ (workRayPoint x).2 i≤1 := by
  have pos:=Finset.sum_pos (s:=Finset.univ) (fun i _=>h i) Finset.univ_nonempty
  have sum1 : (∑ i,(workRayPoint x).2 i)=1 := by
    change (∑ i,(∑ j,x.2 j)⁻¹*x.2 i)=1
    rw [← Finset.mul_sum,inv_mul_cancel₀ pos.ne']
  have hp (i) : 0<(workRayPoint x).2 i := mul_pos (inv_pos.mpr pos) (h i)
  exact ⟨sum1,fun i=>⟨hp i,sum1 ▸ Finset.single_le_sum (fun j _=>(hp j).le) (Finset.mem_univ i)⟩⟩

/-- Compactness of the joint work and projective speed closure. Only the
marked spin energy levels and positivity along the plane are required. -/
theorem work_plane_ray_closure_compact {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (x : Vec 6 × V) (positive : ∀ p i,0<(workParameterPlane pos inj γ x p).2 i) :
    IsCompact (closure (range (fun p=>workRayPoint (workParameterPlane pos inj γ x p)))) := by
  let S:=workParameterPlane pos inj γ x
  obtain ⟨R,_,bd⟩:=work_parameter_uniform_bound pos inj γ x
  apply (isCompact_closedBall (0:Vec 6 × V) (max R 1)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  rintro _ ⟨p,rfl⟩
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  refine ⟨(bd p).trans (le_max_left ..),le_trans ?_ (le_max_right R 1)⟩
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  obtain ⟨hp,h1⟩:=(work_ray_simplex (S p) (positive p)).2 i
  change ‖(workRayPoint (S p)).2 i‖≤1
  rwa [Real.norm_eq_abs,abs_of_pos hp]

/-- Every limit ray still has unit sum and nonnegative coordinates.
In particular its support cannot be empty. -/
theorem work_boundary_simplex (S : ℝ × ℝ → Vec 6 × V) (positive : ∀ p i,0<(S p).2 i)
    {z : Vec 6 × V} (limit : z∈closure (range (fun p=>workRayPoint (S p)))) :
    (∑ i,z.2 i)=1 ∧ ∀ i,0≤z.2 i := by
  constructor
  · apply closure_minimal (t:={x : Vec 6 × V | (∑ i,x.2 i)=1}) _ (isClosed_eq (by fun_prop) continuous_const) limit
    rintro _ ⟨p,rfl⟩;exact (work_ray_simplex _ (positive p)).1
  · intro i
    apply closure_minimal (t:={x : Vec 6 × V | 0≤x.2 i}) _ (isClosed_le continuous_const (by fun_prop)) limit
    rintro _ ⟨p,rfl⟩;exact ((work_ray_simplex _ (positive p)).2 i).1.le
end
end Ericksen.OneTwist
