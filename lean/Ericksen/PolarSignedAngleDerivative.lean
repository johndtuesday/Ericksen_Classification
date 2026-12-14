import Ericksen.PolarSignedHorizontalTrace
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes

/-- Log derivative of the signed-square identity for a unit director.
The axial component is read as a real number embedded in the complex plane. -/
theorem pole_signed_square_derivative {Z a U : P → ℂ} {p : P}
    (dz : DifferentiableAt ℝ Z p) (da : DifferentiableAt ℝ a p) (du : DifferentiableAt ℝ U p)
    (germ : (fun y => Z y*Z y) =ᶠ[𝓝 p] fun y => (1-a y*a y)*U y) :
    2*Z p*poleLogD Z p=(1-a p*a p)*poleLogD U p-2*a p*poleLogD a p*U p := by
  have loc:=(pole_logD_congr germ).self_of_nhds
  have sub : poleLogD (fun y => 1-a y*a y) p= -poleLogD (fun y => a y*a y) p := by
    simp [poleLogD,dir,fderiv_sub (differentiableAt_const (1:ℂ)) (da.mul da)];ring
  rw [pole_logD_mul dz dz,pole_logD_mul ((differentiableAt_const (1:ℂ)).sub (da.mul da)) du,sub,pole_logD_mul da da] at loc
  linear_combination loc

/-- A lower bound on horizontal length transfers the measured doubled-angle
derivative to the signed local director, with a separate axial tilt error. -/
theorem pole_signed_angle_derivative_bound {Z a U : P → ℂ} {p : P}
    (dz : DifferentiableAt ℝ Z p) (da : DifferentiableAt ℝ a p) (du : DifferentiableAt ℝ U p)
    (germ : (fun y => Z y*Z y) =ᶠ[𝓝 p] fun y => (1-a y*a y)*U y)
    (floor : 1≤2*‖Z p‖) (length : ‖1-a p*a p‖≤1) (unit : ‖U p‖=1) :
    ‖poleLogD Z p‖≤‖poleLogD U p‖+2*‖a p‖*‖poleLogD a p‖ := by
  have eq:=pole_signed_square_derivative dz da du germ
  calc
    _ ≤ 2*‖Z p‖*‖poleLogD Z p‖ := le_mul_of_one_le_left (norm_nonneg _) floor
    _ = ‖2*Z p*poleLogD Z p‖ := by simp [norm_mul]
    _ ≤ _ := by
      rw [eq];apply (norm_sub_le ..).trans
      simp only [norm_mul,unit,mul_one,Complex.norm_ofNat]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) length) _

/-- Both coordinate columns of the measured log-plane angle are bounded by
its Fréchet norm; their complex difference costs at most a factor two. -/
theorem pole_logD_opnorm (U : P → ℂ) (p : P) : ‖poleLogD U p‖≤2*‖fderiv ℝ U p‖ := by
  have col (j : Fin 2) : ‖dir (basisVector j) U p‖≤‖fderiv ℝ U p‖ := by
    have one : ‖(basisVector j : P)‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      fun t => by simp [basisVector];split <;> norm_num
    exact ((fderiv ℝ U p).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) one)
  exact (norm_sub_le ..).trans (by rw [norm_mul,Complex.norm_I,one_mul];linarith [col 0,col 1])

/-- The axial scalar on one log plane has log derivative bounded by the
radius times the sum of its two physical horizontal derivative magnitudes. -/
theorem pole_axial_log_derivative {A : V → V} (h : ℝ) (p : P) (d : DifferentiableAt ℝ A (poleHeightMap h p)) :
    let x:=poleHeightMap h p
    ‖poleLogD (fun y => (A (poleHeightMap h y) 2:ℂ)) p‖ ≤ Real.exp (p 0)*
      (|(fderiv ℝ A x (basisVector 0)) 2|+|(fderiv ℝ A x (basisVector 1)) 2|) := by
  intro x
  let L : V →L[ℝ] ℂ:=Complex.ofRealCLM.comp (ContinuousLinearMap.proj 2)
  have df := L.hasFDerivAt.comp x d.hasFDerivAt
  change ‖poleLogD ((L ∘ A) ∘ poleHeightMap h) p‖≤_
  rw [pole_log_cartesian_first h df.differentiableAt,norm_mul,pole_log_factor_norm,one_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold poleHorizontalD
  rw [show fderiv ℝ (L ∘ A) (poleHeightMap h p)=_ from df.fderiv]
  apply (norm_sub_le ..).trans
  simp [L,x,norm_mul]
end
end Ericksen.Plane.Dilation
