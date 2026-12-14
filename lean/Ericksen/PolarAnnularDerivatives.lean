import Ericksen.PolarMeasuredRows

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- With an O(radius) bound for the physical components, the same two finite
equations bound all fixed spatial orders of the radius-normalized phase.
The forcing divided by the radius is allowed to stay nonzero. -/
theorem pole_radius_scaled_jets {p : P} {R : ℝ} (pr : 0<R) {b a c F ε a₀ c₀}
    (rows : PolarRawRows (ball p R) b a c F ε a₀ c₀) (pe : ∀ n,0<ε n)
    (nd : normal a₀ c₀≠0) (det : discr (normal a₀ c₀)≠0)
    (linear : ∃ C : ℝ,0≤C ∧ ∀ n x,x∈ball p R → ‖b n x‖≤C*ε n) :
    ∃ N : ℕ,∀ k,UniformJets k (ball p R) (fun n x=>(ε (n+N))⁻¹ • b (n+N) x) := by
  refine polar_amplitude_jets pr rows ε pe pe ?_ nd det ?_
  · exact ⟨1,by rintro _ ⟨n,rfl⟩;exact (div_self (pe n).ne').le⟩
  · obtain ⟨C,pC,bd⟩:=linear;refine ⟨C,pC,?_⟩
    intro n x hx;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pe n)),inv_mul_le_iff₀ (pe n),mul_comm]
    exact bd n x hx

/-- In based Cartesian length coordinates the derivative of the
radius-normalized physical section equals the unscaled physical derivative,
as a continuous linear map. -/
theorem pole_physical_derivative_scale (f : P→P) (o x : P) {δ : ℝ} (nz : δ≠0)
    (reg : DifferentiableAt ℝ f (o+δ • x)) :
    fderiv ℝ (fun z=>δ⁻¹ • f (o+δ • z)) x=fderiv ℝ f (o+δ • x) := by
  have arg:=((hasFDerivAt_id (𝕜:=ℝ) x).const_smul δ).const_add o
  have law:=(reg.hasFDerivAt.comp x arg).const_smul δ⁻¹
  rw [show fderiv ℝ (fun z=>δ⁻¹ • f (o+δ • z)) x=_ from law.fderiv]
  ext u; simp [ContinuousLinearMap.comp_apply,smul_smul,nz]

/-- If the raw measured functions are the physical components in based
Cartesian length coordinates, all first physical derivatives have one bound
on the shrinking balls. Both the scale and the center may vary. -/
theorem pole_annular_physical_derivative {p : P} {R : ℝ} (pr : 0<R) {b a c F ε a₀ c₀}
    (rows : PolarRawRows (ball p R) b a c F ε a₀ c₀) (pe : ∀ n,0<ε n)
    (nd : normal a₀ c₀≠0) (det : discr (normal a₀ c₀)≠0)
    (linear : ∃ C : ℝ,0≤C ∧ ∀ n x,x∈ball p R → ‖b n x‖≤C*ε n)
    (f : ℕ→P→P) (o : ℕ→P)
    (read : ∀ n x,x∈ball p R → b n x=f n (o n+ε n • x))
    (physical : ∀ n x,x∈ball p R → DifferentiableAt ℝ (f n) (o n+ε n • x)) :
    ∃ H : ℝ,0≤H ∧ ∀ᶠ n in atTop,∀ x∈ball p R,‖fderiv ℝ (f n) (o n+ε n • x)‖≤H := by
  obtain ⟨N,j⟩:=pole_radius_scaled_jets pr rows pe nd det linear
  obtain ⟨H,pH,bd⟩:=(j 1).derivative.values
  refine ⟨H,pH,eventually_atTop.mpr ⟨N,?_⟩⟩
  intro n hn x hx
  have eq : (fun w=>(ε n)⁻¹ • b n w) =ᶠ[𝓝 x] fun w=>(ε n)⁻¹ • f n (o n+ε n • w):=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) (fun y hy=>congrArg (fun z : P=>(ε n)⁻¹ • z) (read n y hy))
  rw [←pole_physical_derivative_scale (f n) (o n) x (pe n).ne' (physical n x hx),←eq.fderiv_eq]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm pH
  intro u hu
  have bound:=bd (n-N,⟨u,hu.le⟩) x hx
  simpa only [spatialDerivative,dir,Nat.sub_add_cancel hn] using bound

end
end Ericksen.Plane.Dilation
