import Ericksen.InwardPressureDirections
import Ericksen.InwardPhysicalAmplitudeLaw

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- On a nonzero fixed line the vector quadratic ODE reduces to a scalar
Riccati equation with constant coefficient equal to the derivative of the
scale at its normalized base value. -/
theorem inward_line_riccati {v : ℝ → D} {σ : ℝ → ℝ} {j : ℝ} {Q : D →L[ℝ] D →L[ℝ] D}
    (av : AnalyticAt ℝ σ j) (one : σ j=1) (nz : v j≠0)
    (rep : ∀ᶠ i in 𝓝 j,v i=σ i • v j) (ode : ∀ᶠ i in 𝓝 j,HasDerivAt v (Q (v i) (v i)) i) :
    Q (v j) (v j)=deriv σ j • v j ∧
    ∀ᶠ i in 𝓝 j,HasDerivAt σ (deriv σ j*(σ i)^2) i := by
  have eq : ∀ᶠ i in 𝓝 j,deriv σ i • v j=(σ i)^2 • Q (v j) (v j) := by
    filter_upwards [rep.eventually_nhds,ode,av.eventually_analyticAt] with i h di ai
    have same := ((ai.differentiableAt.hasDerivAt.smul_const (v j)).congr_of_eventuallyEq h).unique di
    simpa only [h.self_of_nhds,map_smul,ContinuousLinearMap.smul_apply,smul_smul,pow_two] using same
  have fixed : Q (v j) (v j)=deriv σ j • v j := by simpa only [one,one_pow,one_smul] using eq.self_of_nhds.symm
  refine ⟨fixed,?_⟩
  filter_upwards [eq,av.eventually_analyticAt] with i e ai
  rw [fixed,smul_smul,mul_comm] at e
  exact (smul_left_injective ℝ nz e) ▸ ai.differentiableAt.hasDerivAt

/-- The normalized Riccati solution has a reciprocal affine scale on a real
neighborhood. This also includes the constant-scale case. -/
theorem inward_riccati_formula {σ : ℝ → ℝ} {j γ : ℝ} (one : σ j=1)
    (law : ∀ᶠ i in 𝓝 j,HasDerivAt σ (γ*(σ i)^2) i) :
    ∀ᶠ i in 𝓝 j,σ i=(1-γ*(i-j))⁻¹ := by
  let F := fun i => (σ i)⁻¹+γ*(i-j)
  have ne := law.self_of_nhds.continuousAt.eventually_ne (show σ j≠0 by rw [one]; norm_num)
  obtain ⟨b,bp,sub⟩ := Metric.mem_nhds_iff.mp (law.and ne)
  have der i (hi : i∈Metric.ball j b) : HasDerivAt F 0 i := by
    obtain ⟨h,n⟩ := sub hi
    convert (h.inv n).add (((hasDerivAt_id i).sub_const j).const_mul γ) using 1
    field_simp
  filter_upwards [Metric.ball_mem_nhds j bp] with i hi
  have same := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball j b).isPreconnected
    (fun t ht => (der t ht).differentiableAt.differentiableWithinAt) (fun t ht => (der t ht).deriv) hi
    (Metric.mem_ball_self bp)
  have inv : (σ i)⁻¹=1-γ*(i-j) := by
    simpa only [F,one,inv_one,sub_self,mul_zero,add_zero] using eq_sub_of_add_eq same
  rw [←inv,inv_inv]

/-- An injective linear reading of the two physical modes transfers their
pressure cone back to the full unstable amplitude. Around every nonzero value
the amplitude is constant or has the reciprocal affine dependence explicitly. -/
theorem inward_pressure_amplitude_formula {a c p j : ℝ} (ha : 0<a) (hc : 0<c) (hp : p≠0)
    (det : inwardPressureDelta a c p≠0) (T : D →L[ℝ] ℝ×ℝ) (inj : Function.Injective T)
    {v : ℝ → D} {Q : D →L[ℝ] D →L[ℝ] D} (av : AnalyticAt ℝ v j) (nz : v j≠0)
    (ode : ∀ᶠ i in 𝓝 j,HasDerivAt v (Q (v i) (v i)) i)
    (jets : ∀ᶠ i in 𝓝 j,∃ H J E' b',InwardPressureJet a c p (T (v i)).1 (T (v i)).2 H J E' b') :
    ∃ γ : ℝ,Q (v j) (v j)=γ • v j ∧ ∀ᶠ i in 𝓝 j,v i=(1-γ*(i-j))⁻¹ • v j := by
  have cone := jets.mono fun i ⟨_,_,_,_,h⟩ => inward_pressure_elimination h
  have active : T (v j)≠0 := fun h => nz (inj (h.trans T.map_zero.symm))
  obtain ⟨σ,as,one,dir⟩ := inward_binary_direction (inward_pressure_coeffs_nonzero ha hc hp det)
    ((T.analyticAt _).comp av) active cone
  have rep : ∀ᶠ i in 𝓝 j,v i=σ i • v j := dir.mono fun i h => inj (h.trans (T.map_smul _ _).symm)
  obtain ⟨fixed,law⟩ := inward_line_riccati as one nz rep ode
  exact ⟨_,fixed,(rep.and (inward_riccati_formula one law)).mono fun i h => h.1.trans (congrArg (· • v j) h.2)⟩

end
end Ericksen.Plane.CylinderModes
