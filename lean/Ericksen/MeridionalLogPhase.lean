import Ericksen.DependentSpeedMeridian

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase RadialLift
open scoped ContDiff
noncomputable section

/-- Integrate both components of the phase differential. The integration
constant is the value at radius one and height zero. -/
theorem log_phase_from_radial_law {ψ : P → ℝ} {σ : ℝ}
    (reg : DifferentiableOn ℝ ψ {y | 0 < y 0})
    (axial : ∀ y : P, 0 < y 0 → partial₂ 1 ψ y = 0)
    (radial : ∀ r : ℝ, 0 < r → r*partial₂ 0 ψ ![r,0] = σ) :
    ∀ (r z : ℝ), 0 < r → ψ ![r,z] = σ*Real.log r+ψ ![1,0] := by
  let F := fun t : ℝ => ψ ![t,0]-σ*Real.log t
  have d (r : ℝ) (hr : 0 < r) : HasDerivAt F 0 r := by
    have atPoint : DifferentiableAt ℝ ψ ![r,0] := reg.differentiableAt
      ((isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds hr)
    have eq : partial₂ 0 ψ ![r,0]-σ*r⁻¹ = 0 := by
      field_simp
      linear_combination radial r hr
    rw [← eq]
    exact (radial_line_derivative atPoint).sub ((Real.hasDerivAt_log hr.ne').const_mul σ)
  intro r z hr
  have eq := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (f := F)
    (fun t ht => (d t ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (d _ ht).deriv) hr (one_pos : (0 : ℝ) < 1)
  rw [(radial_phase_of_zero_axial_derivative reg axial hr z).1]
  simp [F] at eq
  linarith only [eq]

/-- The actual weighted divergence depends only on the germ of the
normalized mobility. -/
theorem weighted_source_congr {A B : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ} {y : P}
    (eq : A =ᶠ[𝓝 y] B) :
    weightedFluxDivergence A ψ y = weightedFluxDivergence B ψ y := by
  apply Finset.sum_congr rfl
  intro i _
  have same : (fun q : P => (q 0)^3*quotientFlux A ψ i q) =ᶠ[𝓝 y]
      fun q : P => (q 0)^3*quotientFlux B ψ i q := by
    filter_upwards [eq] with q hq
    simp only [quotientFlux,hq]
  rw [same.fderiv_eq]

/-- A constant positive scalar mobility M/r²=v I on the physical
half-plane fixes the logarithmic coefficient to k/(2v), including k=0. -/
theorem log_phase_of_constant_mobility {ψ : P → ℝ} {v C k : ℝ} (hv : 0 < v) (hC : 0 ≤ C)
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (source : ∀ y : P, 0 < y 0 →
      weightedFluxDivergence (scalarQuotientMobility (fun _ => v)) ψ y = k*y 0) :
    ∀ (r z : ℝ), 0 < r → ψ ![r,z] = (k/(2*v))*Real.log r+ψ ![1,0] := by
  let A := scalarQuotientMobility (fun _ => v)
  have smooth (i j : Fin 2) : ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0} := contDiffOn_const
  have symm (y : P) (hy : 0 < y 0) (i j : Fin 2) : A y i j = A y j i ∧ |A y i j| ≤ v := by
    by_cases h : i = j <;> simp [A,scalarQuotientMobility,h,eq_comm,abs_of_pos hv,hv.le]
  have ell (y : P) (hy : 0 < y 0) (w : P) :
      v*(∑ i, w i^2) ≤ ∑ i, ∑ j, w i*A y i j*w j := by
    simp [A,scalarQuotientMobility,Fin.sum_univ_two]
    exact le_of_eq (by ring)
  have law (r z : ℝ) (hr : 0 < r) := invariant_mobility_radial_law
    hv.le hC hv smooth symm ell reg grad source (fun _ _ _ => rfl) hr z
  apply log_phase_from_radial_law (reg.differentiableOn (by norm_num))
  · intro y hy
    have rep : y = ![y 0,y 1] := by ext i; fin_cases i <;> rfl
    exact (congrArg (partial₂ 1 ψ) rep).trans (law (y 0) (y 1) hy).1
  · intro r hr
    have balance := (law r 0 hr).2
    simp [physicalQuotientCurrent,quotientFlux,A,scalarQuotientMobility,Fin.sum_univ_two] at balance
    apply (eq_div_iff (mul_ne_zero (by norm_num) hv.ne')).mpr
    apply mul_left_cancel₀ hr.ne'
    unfold partial₂
    linear_combination 2 * balance

/-- The signed area law and a local speed-dependence patch first give
the radial scale. They then turn the physical forward coefficient T R²/r²
into a constant, so its sourced phase has an explicit logarithmic profile. -/
theorem dependent_speed_log_profile {R Z ψ : P → ℝ} {G T κ B C k : ℝ}
    (g : G ≠ 0) (t : 0 < T) (hC : 0 ≤ C)
    (rr : AnalyticOnNhd ℝ R {y | 0 < y 0})
    (rz : DifferentiableOn ℝ Z {y | 0 < y 0})
    (pos : ∀ y : P, 0 < y 0 → 0 < R y)
    (axis : Tendsto (fun r : ℝ => R ![r,0]) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (bound : ∀ y : P, 0 < y 0 → |partial₂ 0 Z y| ≤ B)
    (area : ∀ y : P, 0 < y 0 →
      κ*R y*(partial₂ 0 R y*partial₂ 1 Z y-partial₂ 1 R y*partial₂ 0 Z y) = y 0)
    {x : P} (hx : 0 < x 0) (patch : ∀ᶠ y in 𝓝 x, orbitSpeedJacobian G T R y = 0)
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (source : ∀ y : P, 0 < y 0 →
      weightedFluxDivergence (scalarQuotientMobility (fun q => T*(R q)^2/(q 0)^2)) ψ y = k*y 0) :
    ∃ a b : ℝ, 0 < a ∧ b ≠ 0 ∧ κ*a^2*b = 1 ∧
      ∀ (r z : ℝ), 0 < r → R ![r,z] = a*r ∧ Z ![r,z] = b*z+Z ![r,0] ∧
        ψ ![r,z] = (k/(2*(T*a^2)))*Real.log r+ψ ![1,0] := by
  obtain ⟨a,b,ha,hb,volume,shape⟩ := meridional_map_of_speed_patch
    g t.ne' rr rz pos axis bound area hx patch
  have law (y : P) (hy : 0 < y 0) : weightedFluxDivergence
      (scalarQuotientMobility (fun _ => T*a^2)) ψ y = k*y 0 := by
    apply Eq.trans (weighted_source_congr ?_) (source y hy)
    have nh : {q : P | 0 < q 0} ∈ 𝓝 y :=
      (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds hy
    filter_upwards [nh] with q hq
    have rep : q = ![q 0,q 1] := by ext i; fin_cases i <;> rfl
    have value := (congrArg R rep).trans (shape _ _ hq).1
    have coeff : T*(R q)^2/(q 0)^2 = T*a^2 := by rw [value]; field_simp; ring
    funext i j
    simp [scalarQuotientMobility,coeff]
  have phase := log_phase_of_constant_mobility (show 0 < T*a^2 by positivity) hC reg grad law
  exact ⟨a,b,ha,hb,volume,fun r z hr => ⟨(shape r z hr).1,(shape r z hr).2,phase r z hr⟩⟩

end
end Ericksen.Plane.Meridian
