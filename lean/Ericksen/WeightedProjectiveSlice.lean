import Ericksen.PhysicalEulerRank
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Meridian Compatibility
open scoped ContDiff

/-- Canonical representative in the positive weighted dilation orbit,
using the absolute value of the nonvanishing selected coordinate. -/
def projectiveSlice (j : Fin 17) (S : Vec 17) : Vec 17 :=
  dilation (Real.exp (-Real.log |S j| / (weight j : ℝ))) S

/-- All seventeen determining-state weights are strictly positive. -/
theorem state_weight_pos (i : Fin 17) : 0 < weight i := by
  fin_cases i <;> decide

private def factor (j i : Fin 17) (x : ℝ) :=
  Real.exp (-((weight i : ℝ)/(weight j : ℝ))*Real.log x)

private theorem component (j i : Fin 17) (S : Vec 17) :
    projectiveSlice j S i=factor j i (S j)*S i := by
  unfold projectiveSlice dilation factor
  rw [Real.log_abs,←Real.exp_nat_mul]
  congr 2
  ring

/-- The selected coordinate has absolute value one and keeps its sign. -/
theorem projective_selected_slot (j : Fin 17) (S : Vec 17) (nz : S j≠0) :
    projectiveSlice j S j=S j/|S j| := by
  rw [component,factor,div_self (by exact_mod_cast (state_weight_pos j).ne'),neg_one_mul,
    Real.exp_neg,Real.exp_log_eq_abs nz,div_eq_inv_mul]

/-- The weighted chart is smooth at every state with nonzero pivot. -/
theorem projective_slice_smooth (j : Fin 17) (S : Vec 17) (nz : S j≠0) :
    ContDiffAt ℝ ∞ (projectiveSlice j) S := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [component,factor]
  let p (a : Fin 17) : Vec 17 →L[ℝ] ℝ := ContinuousLinearMap.proj a
  have hj : ContDiffAt ℝ ∞ (fun x : Vec 17 => Real.log (x j)) S :=
    (Real.contDiffAt_log.mpr nz).comp S (p j).contDiff.contDiffAt
  have q : ContDiffAt ℝ ∞ (fun x : Vec 17 => -((weight i : ℝ)/(weight j : ℝ))*Real.log (x j)) S :=
    contDiffAt_const.mul hj
  exact q.exp.mul (p i).contDiff.contDiffAt

private theorem factor_deriv (j i : Fin 17) {x : ℝ} (nz : x≠0) :
    HasDerivAt (factor j i) (factor j i x * (-((weight i : ℝ)/(weight j : ℝ))*x⁻¹)) x := by
  exact ((Real.hasDerivAt_log nz).const_mul _).exp

/-- The differential on a Cartesian state increment is an invertible
diagonal scaling of the increment minus its Euler component. -/
theorem projective_slice_derivative (j : Fin 17) (S v : Vec 17) (nz : S j≠0) (i : Fin 17) :
    fderiv ℝ (projectiveSlice j) S v i=
      Real.exp (-((weight i : ℝ)/(weight j : ℝ))*Real.log (S j))*
        (v i-(v j/((weight j : ℝ)*S j))*euler S i) := by
  let p (a : Fin 17) := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 17 => ℝ) a)
  have dj := (factor_deriv j i nz).comp_hasFDerivAt S (p j).hasFDerivAt
  have dh := dj.mul (p i).hasFDerivAt
  have di := hasFDerivAt_pi'.mp ((projective_slice_smooth j S nz).differentiableAt (by simp)).hasFDerivAt i
  have eq : (fun x : Vec 17 => projectiveSlice j x i)=(fun x => factor j i (p j x)*p i x) := funext (fun _ => component ..)
  rw [eq] at di
  have h := DFunLike.congr_fun (di.unique dh) v
  change fderiv ℝ (projectiveSlice j) S v i=_ at h
  rw [h]
  simp [p,euler,factor,div_eq_mul_inv]
  ring

/-- The differential of the weighted slice kills exactly the Euler line,
including at negative pivot coordinates. -/
theorem projective_slice_kernel (j : Fin 17) (S : Vec 17) (nz : S j≠0) :
    LinearMap.ker (fderiv ℝ (projectiveSlice j) S).toLinearMap=Submodule.span ℝ {euler S} := by
  ext v
  rw [Submodule.mem_span_singleton]
  change (fderiv ℝ (projectiveSlice j) S v=0) ↔ _
  constructor
  · intro h
    refine ⟨v j/((weight j : ℝ)*S j),?_⟩
    ext i
    have hi := congrFun h i
    rw [projective_slice_derivative j S v nz i] at hi
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (Real.exp_pos _).ne')).symm
  · rintro ⟨a,rfl⟩
    ext i
    rw [projective_slice_derivative j S _ nz]
    change _*((a*euler S i)-((a*((weight j : ℝ)*S j))/((weight j : ℝ)*S j))*euler S i)=0
    rw [mul_div_cancel_right₀ a (mul_ne_zero (by exact_mod_cast (state_weight_pos j).ne') nz)]
    ring

end
end Ericksen.Plane
