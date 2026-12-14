import Ericksen.PolarUnitCurrents

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame
open scoped ComplexConjugate
open private Ericksen.Phase.dir2_eval from Ericksen.PhaseEstimates

/-- Differentiating the tangent-column identity separates the quadratic
velocity term and the real derivative of the angular velocity. -/
theorem pole_current_column_jet {F : P → ℂ} {p : P} (reg : ContDiffAt ℝ 2 F p)
    (unit : ∀ᶠ y in 𝓝 p,‖F y‖=1) (k j : Fin 2) :
    dir (basisVector k) (dir (basisVector j) F) p =
      F p*Complex.I*(poleAngleCurrent F k p:ℂ)*Complex.I*(poleAngleCurrent F j p:ℂ)+
      F p*Complex.I*((dir (basisVector k) (poleAngleCurrent F j) p : ℝ):ℂ) := by
  have localEq : dir (basisVector j) F =ᶠ[𝓝 p] fun y => F y*Complex.I*(poleAngleCurrent F j y:ℂ) := by
    filter_upwards [reg.eventually (by decide),unit.eventually_nhds] with y dy uy
    exact pole_unit_tangent_column (dy.differentiableAt (by decide)) uy j
  have dC := Complex.ofRealCLM.hasFDerivAt.comp p ((pole_current_regular reg j).differentiableAt le_rfl).hasFDerivAt
  have d := (((reg.differentiableAt (by decide)).hasFDerivAt.mul_const Complex.I).mul dC)
  have h := congrArg (fun A : P →L[ℝ] ℂ => A (basisVector k)) (localEq.fderiv_eq.trans d.fderiv)
  have col:=pole_unit_tangent_column (reg.differentiableAt (by decide)) unit k
  unfold dir at h col ⊢
  simp at h
  rw [h,col];ring

/-- Mixed symmetry makes the real angular current closed on every unit germ. -/
theorem pole_current_closed {F : P → ℂ} {p : P} (reg : ContDiffAt ℝ 2 F p)
    (unit : ∀ᶠ y in 𝓝 p,‖F y‖=1) :
    dir (basisVector 0) (poleAngleCurrent F 1) p=dir (basisVector 1) (poleAngleCurrent F 0) p := by
  have sym : dir (basisVector 0) (dir (basisVector 1) F) p=dir (basisVector 1) (dir (basisVector 0) F) p := by
    rw [Ericksen.Phase.dir2_eval F _ _ p reg,Ericksen.Phase.dir2_eval F _ _ p reg]
    exact reg.isSymmSndFDerivAt (by norm_num [minSmoothness]) _ _
  rw [pole_current_column_jet reg unit,pole_current_column_jet reg unit] at sym
  have nz : F p≠0 := by intro h;simpa [h] using unit.self_of_nhds
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (mul_ne_zero nz Complex.I_ne_zero)
  linear_combination sym

/-- The first complex log reading factors through the two signed current
components at a unit angle. -/
theorem pole_logD_currents {F : P → ℂ} {p : P} (df : DifferentiableAt ℝ F p)
    (unit : ∀ᶠ y in 𝓝 p,‖F y‖=1) :
    poleLogD F p=F p*((poleAngleCurrent F 1 p:ℂ)+Complex.I*(poleAngleCurrent F 0 p:ℂ)) := by
  unfold poleLogD
  rw [pole_unit_tangent_column df unit,pole_unit_tangent_column df unit];linear_combination
    -(F p*(poleAngleCurrent F 1 p:ℂ)) * Complex.I_sq

/-- The measured forcing supplies both real characteristic equations.
A and B are the radial and angular currents, respectively. -/
theorem pole_current_forcing_equations {F : P → ℂ} {p : P} (reg : ContDiffAt ℝ 2 F p)
    (unit : ∀ᶠ y in 𝓝 p,‖F y‖=1) :
    let A:=poleAngleCurrent F 0
    let B:=poleAngleCurrent F 1
    let Q:=conj (F p)*poleLogForcing F p
    Q.re=(B p)^2-(A p)^2+2*(dir (basisVector 0) B p+B p) ∧
    Q.im=2*A p*B p+dir (basisVector 0) A p-dir (basisVector 1) B p+2*A p := by
  intro A B Q
  let V (y : P) := (B y:ℂ)+Complex.I*(A y:ℂ)
  have df:=reg.differentiableAt (by decide)
  have da := (pole_current_regular reg 0).differentiableAt le_rfl
  have db := (pole_current_regular reg 1).differentiableAt le_rfl
  have dv : DifferentiableAt ℝ V p := (Complex.ofRealCLM.differentiableAt.comp p db).add
    ((Complex.ofRealCLM.differentiableAt.comp p da).const_mul _)
  have germ : (fun y => poleLogD F y+2*F y) =ᶠ[𝓝 p] fun y => F y*(V y+2) := by
    filter_upwards [reg.eventually (by decide),unit.eventually_nhds] with y dy uy
    rw [pole_logD_currents (dy.differentiableAt (by decide)) uy]
    dsimp [V,A,B];ring
  have constD : poleLogD (fun y => V y+2) p=poleLogD V p := by simp [poleLogD,dir]
  have identity : Q=V p*(V p+2)+poleLogD V p := by
    change conj (F p)*poleLogD _ p=_
    rw [(pole_logD_congr germ).self_of_nhds,pole_logD_mul df (dv.add_const 2),constD,pole_logD_currents df unit]
    change conj (F p)*(F p*V p*(V p+2)+F p*poleLogD V p)=_
    calc
      _ = (conj (F p)*F p)*(V p*(V p+2)+poleLogD V p) := by ring
      _ = _ := by simp [Complex.conj_mul',unit.self_of_nhds]
  have closed : dir (basisVector 0) B p=dir (basisVector 1) A p := pole_current_closed reg unit
  change Q.re=_ ∧ Q.im=_
  rw [identity,show poleLogD V p=_ from pole_logD_pair db da]
  simp only [V,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add,sub_zero,closed]
  constructor <;> ring
end
end Ericksen.Plane.Dilation
