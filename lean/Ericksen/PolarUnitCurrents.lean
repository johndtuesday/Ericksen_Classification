import Ericksen.PolarIntegratedAngle

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame
open scoped ComplexConjugate

/-- The real angular velocity read by a coordinate derivative of a unit line
angle. This formula makes sense on the entire angular cover without a phase lift. -/
def poleAngleCurrent (F : P → ℂ) (j : Fin 2) (p : P) : ℝ :=
  (conj (F p)*dir (basisVector j) F p).im

/-- At a twice differentiable angle the two real current components are C¹. -/
theorem pole_current_regular {F : P → ℂ} {p : P} (reg : ContDiffAt ℝ 2 F p) (j : Fin 2) :
    ContDiffAt ℝ 1 (poleAngleCurrent F j) p := by
  have col : ContDiffAt ℝ 1 (dir (basisVector j) F) p :=
    (reg.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const
  exact Complex.imCLM.contDiff.contDiffAt.comp p
    ((Complex.conjCLE.contDiff.contDiffAt.comp p (reg.of_le (by decide : 1≤(2:WithTop ℕ∞)))).mul col)

/-- On a unit-modulus germ each column is the tangent iU times the real
current. Differentiating the unit identity removes the radial component. -/
theorem pole_unit_tangent_column {F : P → ℂ} {p : P} (df : DifferentiableAt ℝ F p)
    (unit : ∀ᶠ y in 𝓝 p,‖F y‖=1) (j : Fin 2) :
    dir (basisVector j) F p=F p*Complex.I*(poleAngleCurrent F j p:ℂ) := by
  let z:=F p
  let v:=dir (basisVector j) F p
  have eq : (fun y => conj (F y)*F y) =ᶠ[𝓝 p] fun _ => (1:ℂ) := by
    filter_upwards [unit] with y hy
    simp [Complex.conj_mul',hy]
  have d := ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p df.hasFDerivAt).mul df.hasFDerivAt)
  have vanish := congrArg (fun A : P →L[ℝ] ℂ => A (basisVector j)) (d.fderiv.symm.trans eq.fderiv_eq)
  have zero : conj z*v+z*conj v=0 := by simpa [z,v,dir,Complex.conjCLE_apply,add_comm] using vanish
  have re : (conj z*v).re=0 := by
    have h:=congrArg Complex.re zero
    simp [Complex.mul_re] at h ⊢
    linarith
  have angle : conj z*v=Complex.I*(poleAngleCurrent F j p:ℂ) := by
    apply Complex.ext
    · simpa using re
    · simp [poleAngleCurrent,z,v]
  have inv : z*conj z=1 := by rw [mul_comm,Complex.conj_mul'];simp [z,unit.self_of_nhds]
  change v=z*Complex.I*(poleAngleCurrent F j p:ℂ)
  rw [mul_assoc,←angle,←mul_assoc,inv,one_mul]

/-- Each unit-angle current has magnitude equal to its column norm and is
bounded by the full operator norm. -/
theorem pole_current_column_bound {F : P → ℂ} {p : P} (df : DifferentiableAt ℝ F p)
    (unit : ∀ᶠ y in 𝓝 p,‖F y‖=1) (j : Fin 2) :
    ‖dir (basisVector j) F p‖=|poleAngleCurrent F j p| ∧ |poleAngleCurrent F j p|≤‖fderiv ℝ F p‖ := by
  have eq : ‖dir (basisVector j) F p‖=|poleAngleCurrent F j p| := by
    rw [pole_unit_tangent_column df unit];simp [norm_mul,unit.self_of_nhds]
  refine ⟨eq,?_⟩
  rw [←eq]
  have bound : ‖(basisVector j : P)‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    fun k => by simp [basisVector];split <;> norm_num
  exact ((fderiv ℝ F p).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) bound)

/-- The two real currents bound the full Fréchet differential in the plane
with its coordinate supremum norm. -/
theorem pole_current_operator_bound {F : P → ℂ} {p : P} (df : DifferentiableAt ℝ F p)
    (unit : ∀ᶠ y in 𝓝 p,‖F y‖=1) : ‖fderiv ℝ F p‖≤|poleAngleCurrent F 0 p|+|poleAngleCurrent F 1 p| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have decomp : v=v 0 • basisVector 0+v 1 • basisVector 1 := by ext j;fin_cases j <;> simp [basisVector]
  calc
    ‖fderiv ℝ F p v‖ = ‖v 0 • dir (basisVector 0) F p+v 1 • dir (basisVector 1) F p‖ := by
      conv_lhs => rw [decomp,map_add,map_smul,map_smul]
      rfl
    _ ≤ _ := by
      apply (norm_add_le ..).trans
      simp only [norm_smul,(pole_current_column_bound df unit _).1,add_mul]
      rw [mul_comm |poleAngleCurrent F 0 p|,mul_comm |poleAngleCurrent F 1 p|]
      exact add_le_add (mul_le_mul_of_nonneg_right (norm_le_pi_norm v 0) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_le_pi_norm v 1) (abs_nonneg _))

end
end Ericksen.Plane.Dilation
