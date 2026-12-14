import Ericksen.AxialPhaseRigidity

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- If the axial current is identically zero, integration from the axis
determines the radial current pointwise, without any height symmetry. -/
theorem zero_axial_current_radial_law {J : P → P} {k C : ℝ} (hC : 0 ≤ C)
    (reg : ∀ i, ContDiffOn ℝ 1 (fun y => J y i) {y | 0 < y 0})
    (bound : ∀ y : P, 0 < y 0 → ∀ i, |y 0*J y i| ≤ C*(y 0)^2)
    (source : ∀ y : P, 0 < y 0 →
      (∑ i : Fin 2, fderiv ℝ (fun z : P => z 0*J z i) y (basisVector i)) = k*y 0)
    (zero : ∀ y : P, 0 < y 0 → J y 1 = 0)
    {r : ℝ} (hr : 0 < r) (z : ℝ) : J ![r,z] 0 = k*r/2 := by
  let F := fun t : ℝ => axialFluxDensity J 0 (t,z)
  have cont : Continuous F := (axialFluxDensity_continuous hC reg bound 0).comp
    (continuous_id.prodMk continuous_const)
  have derivAt (t : ℝ) (ht : 0 < t) : HasDerivAt F (k*t) t := by
    let y : P := ![t,z]
    have nh : {q : P | 0 < q 0} ∈ 𝓝 y :=
      (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds ht
    have axial : (fun q : P => q 0*J q 1) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [nh] with q hq
      rw [zero q hq,mul_zero]
    have radial := source y ht
    simp only [Fin.sum_univ_two,axial.fderiv_eq,fderiv_const,ContinuousLinearMap.zero_apply,add_zero] at radial
    have dj := (differentiableAt_apply 0 y).mul (((reg 0).contDiffAt nh).differentiableAt le_rfl)
    have path : HasDerivAt (fun t : ℝ => (![t,z] : P)) (basisVector 0) t := by
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i <;> simp [basisVector] <;> first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _
    change fderiv ℝ (fun q : P => q 0*J q 0) y (basisVector 0) + 0 = k*t at radial
    rw [add_zero] at radial
    rw [← radial]
    apply (dj.hasFDerivAt.comp_hasDerivAt t path).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with u hu
    simp [F,axialFluxDensity,hu,Function.comp_def]
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le cont.continuousOn
    (fun t ht => derivAt t ht.1) ((continuous_const.mul continuous_id).intervalIntegrable _ _)
  simp [F,axialFluxDensity,hr,intervalIntegral.integral_const_mul,integral_id] at ftc
  rw [intervalIntegral.integral_const_mul k (fun t : ℝ => t), integral_id] at ftc
  apply mul_left_cancel₀ hr.ne'
  linarith only [ftc]

/-- The normalized forward mobility in physical coordinates, with scalar
coefficient a=V/r². -/
def scalarQuotientMobility (a : P → ℝ) (y : P) (i j : Fin 2) : ℝ :=
  if i = j then a y else 0

private theorem scalar_row (a ψ : P → ℝ) (i : Fin 2) (y : P) :
    quotientFlux (scalarQuotientMobility a) ψ i y = a y*fderiv ℝ ψ y (basisVector i) := by
  fin_cases i <;> simp [quotientFlux,scalarQuotientMobility,Fin.sum_univ_two]

/-- A vanishing axial derivative makes the phase and its full differential
constant in height at each fixed radius. -/
theorem radial_phase_of_zero_axial_derivative {ψ : P → ℝ}
    (reg : DifferentiableOn ℝ ψ {y | 0 < y 0})
    (zero : ∀ y : P, 0 < y 0 → fderiv ℝ ψ y (basisVector 1) = 0)
    {r : ℝ} (hr : 0 < r) (z : ℝ) :
    ψ ![r,z] = ψ ![r,0] ∧ fderiv ℝ ψ ![r,z] = fderiv ℝ ψ ![r,0] := by
  have values {u : ℝ} (hu : 0 < u) (v : ℝ) : ψ ![u,v] = ψ ![u,0] := by
    have d (w : ℝ) : HasDerivAt (fun t : ℝ => ψ ![u,t]) 0 w := by
      have nh : {q : P | 0 < q 0} ∈ 𝓝 (![u,w] : P) :=
        (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds hu
      have line : HasDerivAt (fun t : ℝ => (![u,t] : P)) (basisVector 1) w := by
        apply hasDerivAt_pi.mpr
        intro i
        fin_cases i <;> simp [basisVector] <;> first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _
      rw [← zero ![u,w] hu]
      exact (reg.differentiableAt nh).hasFDerivAt.comp_hasDerivAt w line
    exact is_const_of_deriv_eq_zero (fun w => (d w).differentiableAt) (fun w => (d w).deriv) v 0
  refine ⟨values hr z,?_⟩
  have nh : {q : P | 0 < q 0} ∈ 𝓝 (![r,0] : P) :=
    (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds hr
  have same : (fun q : P => ψ (q+![0,z])) =ᶠ[𝓝 (![r,0] : P)] ψ := by
    filter_upwards [nh] with q hq
    have rep : q = ![q 0,q 1] := by ext i; fin_cases i <;> rfl
    have shifted : q+![0,z] = ![q 0,q 1+z] := by ext i; fin_cases i <;> simp
    rw [shifted]
    exact (values hq _).trans ((values hq _).symm.trans (congrArg ψ rep.symm))
  have atOrigin : (![r,0]+![0,z] : P) = ![r,z] := by ext i; fin_cases i <;> simp
  simpa only [fderiv_comp_add_right (f := ψ) ![0,z],atOrigin] using same.fderiv_eq (𝕜 := ℝ)

/-- For a globally defined scalar normalized mobility and a nonzero
constant source, height independence of V/r² is equivalent to vanishing
of the axial phase derivative. All invariance hypotheses are global. -/
theorem radial_mobility_iff_zero_axial_phase {a ψ : P → ℝ} {lo H C k : ℝ}
    (hlo : 0 < lo) (hC : 0 ≤ C) (hk : k ≠ 0)
    (ha : ContDiffOn ℝ 1 a {y | 0 < y 0})
    (range : ∀ y : P, 0 < y 0 → lo ≤ a y ∧ a y ≤ H)
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (source : ∀ y : P, 0 < y 0 → weightedFluxDivergence (scalarQuotientMobility a) ψ y = k*y 0) :
    (∀ (r : ℝ), 0 < r → ∀ z : ℝ, a ![r,z] = a ![r,0]) ↔
    (∀ y : P, 0 < y 0 → fderiv ℝ ψ y (basisVector 1) = 0) := by
  let A := scalarQuotientMobility a
  have hH := hlo.le.trans ((range ![1,0] one_pos).1.trans (range ![1,0] one_pos).2)
  have smooth (i j : Fin 2) : ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0} := by
    by_cases h : i = j <;> simp [A,scalarQuotientMobility,h,ha,contDiffOn_const]
  have symm (y : P) (hy : 0 < y 0) (i j : Fin 2) : A y i j = A y j i ∧ |A y i j| ≤ H := by
    by_cases h : i = j <;> simp [A,scalarQuotientMobility,h,Ne.symm,eq_comm,
      abs_of_nonneg (hlo.le.trans (range y hy).1),(range y hy).2,hH]
  have lower (y : P) (hy : 0 < y 0) (v : P) :
      lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j := by
    have m := mul_le_mul_of_nonneg_right (range y hy).1 (add_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1)))
    simp [A,scalarQuotientMobility,Fin.sum_univ_two]
    linarith only [m]
  have rep (y : P) : y = ![y 0,y 1] := by ext i; fin_cases i <;> rfl
  constructor
  · intro flat y hy
    have inv (s : ℝ) (q : P) (hq : 0 < q 0) : A (q+![0,s]) = A q := by
      have shift : q+![0,s] = ![q 0,q 1+s] := by ext i; fin_cases i <;> simp
      have eq := (flat _ hq (q 1+s)).trans ((flat _ hq (q 1)).symm.trans (congrArg a (rep q).symm))
      rw [shift]
      funext i j
      simp only [A,scalarQuotientMobility,eq]
    exact (congrArg (fun q : P => fderiv ℝ ψ q (basisVector 1)) (rep y)).trans
      (invariant_mobility_radial_law hH hC hlo smooth symm lower reg grad source inv hy (y 1)).1
  · intro zero r hr z
    have noAxial (y : P) (hy : 0 < y 0) : physicalQuotientCurrent A ψ y 1 = 0 := by
      simp [physicalQuotientCurrent,A,scalar_row,zero y hy]
    have law (t : ℝ) : r^2*(a ![r,t]*fderiv ℝ ψ ![r,t] (basisVector 0)) = k*r/2 := by
      simpa only [physicalQuotientCurrent,A,scalar_row,Matrix.cons_val_zero] using
        zero_axial_current_radial_law (J := physicalQuotientCurrent A ψ) (C := 2*H*C) (by positivity)
          (physical_current_regular smooth reg) (fun y hy i =>
            physical_current_bound hH hC (fun q hq u v => (symm q hq u v).2) grad hy i)
          (fun y hy => (physical_current_divergence A ψ y).trans (source y hy)) noAxial hr t
    have reference := law 0
    have derivative_ne : fderiv ℝ ψ ![r,0] (basisVector 0) ≠ 0 := by
      intro h
      simp [h] at reference
      exact (div_ne_zero (mul_ne_zero hk hr.ne') (by norm_num : (2 : ℝ) ≠ 0)) reference.symm
    have atZ := law z
    rw [(radial_phase_of_zero_axial_derivative (reg.differentiableOn (by norm_num)) zero hr z).2] at atZ
    exact mul_right_cancel₀ derivative_ne (mul_left_cancel₀ (pow_ne_zero 2 hr.ne') (atZ.trans reference.symm))

end
end Ericksen.Plane.RadialLift
