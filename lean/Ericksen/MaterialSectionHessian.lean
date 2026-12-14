import Ericksen.ProperMaterialVelocity

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open private Ericksen.Plane.applied_limit from Ericksen.MovingCurveJets

/-- A third-order uniform bound on the finite sections suffices to pass the
section Hessian to the limit on a moving, convergent label velocity. -/
theorem material_section_hessian {U : Set P} (op : IsOpen U) {f : ℕ → P → V} {F : P → V}
    (jets : UniformJets 3 U f) (values : ∀ y∈U,Tendsto (fun n=>f n y) atTop (𝓝 (F y)))
    {x : P} (hx : x∈U) (smooth : ContDiffAt ℝ 2 F x) {v : ℕ → P} {w : P}
    (vel : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n=>fderiv ℝ (fderiv ℝ (f n)) x (v n) (v n)) atTop (𝓝 (fderiv ℝ (fderiv ℝ F) x w w)) := by
  have part i y (hy : y∈U) : Tendsto (fun n=>dir (basisVector i) (f n) y) atTop (𝓝 (dir (basisVector i) F y)):=
    (ContinuousLinearMap.apply ℝ V (basisVector i : P)).continuous.continuousAt.tendsto.comp
      (derivative_limit_of_jets op jets.lower values hy)
  have col (i : Fin 2) := Ericksen.Plane.applied_limit (derivative_limit_of_jets op (jets.basisPartial i) (part i) hx) vel
  have expand (g : P → V) (u : P) (sm : ContDiffAt ℝ 2 g x) :
      fderiv ℝ (fderiv ℝ g) x u u=u 0 • fderiv ℝ (dir (basisVector 0) g) x u+u 1 • fderiv ℝ (dir (basisVector 1) g) x u := by
    have ev (i : Fin 2) : fderiv ℝ (dir (basisVector i) g) x u=fderiv ℝ (fderiv ℝ g) x u (basisVector i):=by
      have d := (ContinuousLinearMap.apply ℝ V (basisVector i : P)).hasFDerivAt.comp x
        ((sm.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
      exact DFunLike.congr_fun d.fderiv u
    have split : u=u 0 • basisVector 0+u 1 • basisVector 1:=by funext j;fin_cases j <;> simp [basisVector]
    rw [ev,ev,←map_smul,←map_smul,←map_add,←split]
  rw [expand F w smooth]
  exact (((tendsto_pi_nhds.mp vel 0).smul (col 0)).add ((tendsto_pi_nhds.mp vel 1).smul (col 1))).congr
    fun n=>(expand _ _ ((jets.lower.regular n x hx))).symm

/-- Continuous linear readings of a twice differentiable real curve
commute with both derivatives at the mark. -/
theorem material_linear_curve_jets {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (h : ℝ → E) (reg : ContDiffAt ℝ 2 h 0) :
    deriv (L ∘ h) 0=L (deriv h 0) ∧ deriv (deriv (L ∘ h)) 0=L (deriv (deriv h) 0) := by
  have lin : fderiv ℝ L=fun _=>L:=funext fun _=>L.fderiv
  simpa only [lin,fderiv_const,Pi.zero_apply,ContinuousLinearMap.zero_apply,zero_add] using
    (curve_chain_jets L h L.contDiff.contDiffAt reg)

/-- At a based material section the finite three-column Jacobian acts
on a lifted vector by its two section derivatives and its true orbit speed. -/
theorem material_basis_action (S : OrbitSection) (Y : Generator 1) (x : P) (zero : S.position x=0) (b : V) :
    ((properOrbitReading Y S x).axes x).mulVec b=fderiv ℝ S.position x (orbitProjection b)+b 2 • Y.field S.origin := by
  have split : orbitProjection b=b 0 • basisVector 0+b 1 • basisVector 1:=by funext j;fin_cases j <;> simp [orbitProjection,basisVector]
  rw [split,map_add,map_smul,map_smul]
  have v : (properOrbitReading Y S x).velocity x=Y.field S.origin:=by rw [proper_reading_velocity,zero,smul_zero,add_zero]
  funext i
  simp only [mulVec,dotProduct,Fin.sum_univ_three]
  change ( _ * b 0 + _ * b 1 + (properOrbitReading Y S x).velocity x i * b 2)=_
  rw [v]
  simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl
end
end Ericksen.Plane.Dilation
