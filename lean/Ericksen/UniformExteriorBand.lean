import Ericksen.PhysicalExteriorCapture

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {J : Type*}

def uniformRadialLimit (K : Set J) (z : J → ℝ → E) (o : E) : Prop :=
  ∀ W∈𝓝 o, ∀ᶠ r in atTop, ∀ j∈K,z j r∈W

/-- On a bounded convex set of axial labels the C/r axial derivative estimate
promotes convergence on a single ray to convergence with a common radius. -/
theorem axial_derivative_uniform_limit {K : Set ℝ} (conv : Convex ℝ K) {j₀ : ℝ} (center : j₀∈K)
    {D C : ℝ} (width : ∀ j∈K, ‖j-j₀‖≤D) (nonneg : 0≤C) {z : ℝ → ℝ → E} {o : E}
    (ray : Tendsto (z j₀) atTop (𝓝 o)) (bound : ∀ᶠ r in atTop, ∀ j∈K,
      DifferentiableAt ℝ (fun t => z t r) j ∧ ‖deriv (fun t => z t r) j‖≤C*r⁻¹) :
    uniformRadialLimit K z o := by
  intro W hw
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp hw
  have shrink : Tendsto (fun r : ℝ => C*r⁻¹*D) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using ((tendsto_const_nhds (x:=C)).mul tendsto_inv_atTop_zero).mul_const D
  have half : 0<ε/2 := half_pos pos
  filter_upwards [bound,ray.eventually_mem (Metric.ball_mem_nhds o half),shrink.eventually_lt_const half,
    eventually_gt_atTop (0:ℝ)] with r hr near sm rpos
  intro j hj
  have delta := conv.norm_image_sub_le_of_norm_deriv_le (fun x hx => (hr x hx).1) (fun x hx => (hr x hx).2) center hj
  have ub := delta.trans (mul_le_mul_of_nonneg_left (width j hj) (mul_nonneg nonneg (inv_nonneg.mpr rpos.le)))
  apply ball
  have triangle := dist_triangle (z j r) (z j₀ r) o
  rw [← dist_eq_norm] at ub
  exact lt_of_le_of_lt triangle (by linarith [show dist (z j₀ r) o<ε/2 from near])

/-- Uniform free-field convergence and a common radial ODE tail give one cutoff
for every label. Each label has a unique amplitude pair valid on that whole tail. -/
theorem uniform_exterior_amplitudes {K : Set J} {z : J → ℝ → E} {F : X×Y → E} {R : E → E}
    (Q : X →L[ℝ] X →L[ℝ] Y)
    (lift : trappedRadialLift F R (fun u => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)))
    (lim : uniformRadialLimit K z 0) (ode : ∀ᶠ r in atTop, ∀ j∈K,HasDerivAt (z j) (r⁻¹ • R (z j r)) r) :
    ∃ b : ℝ, 0<b ∧ ∀ j∈K,∃! p : X×Y, ∀ r>b,z j r=F (stableExteriorRay Q p.1 p.2 r) := by
  obtain ⟨W,hw,q,_,_,left,all⟩ := lift univ univ_mem
  obtain ⟨s,start⟩ := eventually_atTop.mp (Real.tendsto_exp_atTop.eventually ((lim W hw).and ode))
  refine ⟨Real.exp s,Real.exp_pos _,?_⟩
  intro j hj
  have tail := lifted_clock_tail (F:=F) (R:=R) (V:=fun u : X×Y => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)) (U:=univ) (W:=W) (q:=q) (z:=z j) (s:=s) all (fun t ht => And.intro ((start t ht).1 j hj) ((start t ht).2 j hj))
  obtain ⟨p,rep⟩ := lifted_tail_amplitudes Q tail
  refine ⟨p,rep,?_⟩
  intro v hv
  exact exterior_chart_amplitudes_unique left Q ((eventually_gt_atTop (Real.exp s)).mono fun r hr => (hv r hr).symm.trans (rep r hr))

/-- Projection to the regular containing chart preserves a uniform limit. Eventual
actual-locus membership gives simultaneous reconstruction and the projected ODE. -/
theorem uniform_actual_projection {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} {o} (C : IdealTangentChart S o)
    {K : Set J} {z : J → ℝ → (ι → ℝ)} {V : (ι → ℝ) → (ι → ℝ)} (lim : uniformRadialLimit K z o)
    (mem : ∀ᶠ r in atTop, ∀ j∈K,z j r∈S)
    (ode : ∀ᶠ r in atTop, ∀ j∈K,HasDerivAt (z j) (r⁻¹ • V (z j r)) r) :
    uniformRadialLimit K (fun j => exteriorProjection C (z j)) 0 ∧
    ∀ᶠ r in atTop, ∀ j∈K, z j r=chartParam C (exteriorProjection C (z j) r) ∧
      HasDerivAt (exteriorProjection C (z j)) (r⁻¹ • chartField C V (exteriorProjection C (z j) r)) r := by
  constructor
  · intro W hw
    have shift : Tendsto (fun x => x-o) (𝓝 o) (𝓝 0) := by simpa using (tendsto_id (x:=𝓝 o)).sub (tendsto_const_nhds (x:=o))
    exact lim _ (shift ((C.project.continuous.tendsto' 0 0 (map_zero _)) hw))
  obtain ⟨W,hw,rec⟩ := eventually_nhdsWithin_iff.mp (projected_chart_actual (C:=C)) |>.exists_mem
  filter_upwards [lim W hw,mem,ode] with r near hm hd
  intro j hj
  have back := rec _ (near j hj) (hm j hj)
  refine ⟨back.symm,?_⟩
  change HasDerivAt (fun t => C.project (z j t-o)) (r⁻¹ • C.project (V (chartParam C (C.project (z j r-o))))) r
  rw [back,← map_smul]
  exact C.project.hasFDerivAt.comp_hasDerivAt r ((hd j hj).sub_const o)
end
end Ericksen.Plane.CylinderModes
