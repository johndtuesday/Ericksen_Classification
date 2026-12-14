import Ericksen.PlanarSaddleEnergy

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix
local notation "D" => Fin 2 → ℝ
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ

/-- A globally differentiable scalar with a constant linear transport weight
has exponential evolution along the actual matrix orbit. -/
theorem planar_weighted_orbit (L : M) (P : D → ℝ) (μ : ℝ) (reg : Differentiable ℝ P)
    (law : ∀ z,fderiv ℝ P z (L.mulVec z)=μ*P z) (z : D) (s : ℝ) :
    P (planarLinearOrbit L z s)=Real.exp (μ*s)*P z := by
  obtain ⟨start,vel⟩:=planar_orbit_initial_rate L z
  let g:=fun t=>P (planarLinearOrbit L z t)
  have dg (t) : HasDerivAt g (μ*g t) t:=by
    rw [←law];exact (reg _).hasFDerivAt.comp_hasDerivAt t (vel t)
  let F:=fun t=>Real.exp (-(μ*t))*g t
  have flat (t) : HasDerivAt F 0 t:=by
    have d:=((((hasDerivAt_id t).const_mul μ).neg.exp).mul (dg t))
    apply d.congr_deriv;dsimp;ring
  have eq:=is_const_of_deriv_eq_zero (fun t=>(flat t).differentiableAt) (fun t=>(flat t).deriv) s 0
  change F s=F 0 at eq
  simp only [F,g,mul_zero,neg_zero,Real.exp_zero,one_mul,start,Real.exp_neg,inv_one] at eq
  calc
    _ = Real.exp (μ*s)*((Real.exp (μ*s))⁻¹*P (planarLinearOrbit L z s)) := by
      rw [←mul_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne',one_mul]
    _ = _ := by rw [eq]

/-- A nonzero globally differentiable scalar with positive transport weight
forces negative determinant at negative trace. No polynomial form is required. -/
theorem planar_transport_negative_det (L : M) (P : D → ℝ) (μ : ℝ) (tr : L.trace<0)
    (positive : 0<μ) (reg : Differentiable ℝ P) (nonzero : ∃ z,P z≠0)
    (law : ∀ z,fderiv ℝ P z (L.mulVec z)=μ*P z) : L.det<0 := by
  by_contra! det
  obtain ⟨z,hz⟩:=nonzero
  obtain ⟨R,hr,bound⟩:=planar_forward_orbit_bounded L tr det z
  obtain ⟨b,_,maximal⟩:=(isCompact_closedBall (0:D) R).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self hr⟩ reg.continuous.abs.continuousOn
  let s:=(|P b|/|P z|+1)/μ
  have hs : 0≤s:=by dsimp [s];positivity
  have cap := maximal (bound s hs)
  change |P (planarLinearOrbit L z s)|≤|P b| at cap
  rw [planar_weighted_orbit L P μ reg law,abs_mul,abs_of_pos (Real.exp_pos _)] at cap
  have hzpos:=abs_pos.mpr hz
  have expbound:=Real.add_one_le_exp (μ*s)
  have scale : μ*s=|P b|/|P z|+1:=by dsimp [s];field_simp [positive.ne',hzpos.ne'];ring
  rw [scale] at expbound
  have small:=(le_div_iff₀ hzpos).mpr cap
  rw [scale] at small
  linarith only [small,expbound]

/-- The exact two-coordinate polynomial version archived at Stage 18,
including degree zero, degree one, and the singular-matrix alternative. -/
theorem planar_leading_saddle (L : M) (μ : ℝ) (m : ℕ) (c : Fin (m+1) → ℝ) :
    let P:=fun z : D=>∑ j : Fin (m+1), c j*(z 0)^j.val*(z 1)^(m-j.val)
    L.trace<0 → 0<μ → (∃ z,P z≠0) → (∀ z,fderiv ℝ P z (L.mulVec z)=μ*P z) → L.det<0 := by
  intro P tr positive nz law
  apply planar_transport_negative_det L P μ tr positive _ nz law
  exact Differentiable.sum fun i _=>(((differentiable_const (c i)).mul ((differentiable_apply _).pow _)).mul
    ((differentiable_apply _).pow _))

end
end Ericksen.Plane.Dilation
