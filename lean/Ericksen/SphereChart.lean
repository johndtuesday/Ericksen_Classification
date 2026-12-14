import Ericksen.SphericalStress
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Ericksen.Local.F4
noncomputable section
open Set Filter Topology Matrix Cartesian BlockStress

private abbrev pr (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
def axes (θ φ : ℝ) : Mat := F3.rotation φ *
  !![Real.sin θ, Real.cos θ, 0; 0,0,1; Real.cos θ, -Real.sin θ,0]
def diag3 (a b c : ℝ) : Mat := diagonal ![a,b,c]
def source (q : V) := spherical (q 0) (q 1) (q 2)
def root3 (s : ℝ) := s ^ (1/3 : ℝ)
def radius (e C R : ℝ) := root3 (e*R^3+C)
def current (Q : Mat) (C : ℝ) (q : V) := Q.mulVec (spherical (radius Q.det C (q 0)) (q 1) (q 2))

theorem axes_orth (θ φ : ℝ) : (axes θ φ).transpose * axes θ φ = 1 := by
  unfold axes
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F3.rotation φ).transpose,
    F3.rotation_transpose_mul,one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply,Fin.sum_univ_three,one_apply] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma axes_explicit (θ φ : ℝ) : axes θ φ =
    !![Real.cos φ*Real.sin θ,Real.cos φ*Real.cos θ,-Real.sin φ;
       Real.sin φ*Real.sin θ,Real.sin φ*Real.cos θ,Real.cos φ;
       Real.cos θ,-Real.sin θ,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axes,F3.rotation,mul_apply,Fin.sum_univ_three]

lemma root3_cube {v : ℝ} (hv : 0 ≤ v) : (root3 v)^3 = v := by
  rw [root3, ← Real.rpow_mul_natCast hv]
  norm_num

theorem radius_deriv (e C R : ℝ) (hp : 0 < e*R^3+C) :
    HasDerivAt (radius e C) (e*R^2/(radius e C R)^2) R := by
  have hd := (((hasDerivAt_pow 3 R).const_mul e).add_const C).rpow_const
    (p := (1/3 : ℝ)) (Or.inl hp.ne')
  have eq : (e*R^3+C) ^ ((1/3:ℝ)-1) = ((radius e C R)^2)⁻¹ := by
    rw [radius,root3,← Real.rpow_mul_natCast hp.le,← Real.rpow_neg hp.le]
    congr 1
    norm_num
  convert hd using 1
  simp only [eq]
  ring

private lemma param_deriv (r : ℝ → ℝ) (a : ℝ) (q : V) (dr : HasDerivAt r a (q 0)) :
    let f := fun t : V => spherical (r (t 0)) (t 1) (t 2)
    DifferentiableAt ℝ f q ∧ jac f q =
      axes (q 1) (q 2) * diag3 a (r (q 0)) (r (q 0)*Real.sin (q 1)) := by
  have R := dr.comp_hasFDerivAt q (pr 0).hasFDerivAt
  have S (i : Fin 3) := (Real.hasDerivAt_sin (q i)).comp_hasFDerivAt q (pr i).hasFDerivAt
  have C (i : Fin 3) := (Real.hasDerivAt_cos (q i)).comp_hasFDerivAt q (pr i).hasFDerivAt
  have x := (R.mul (S 1)).mul (C 2)
  have y := (R.mul (S 1)).mul (S 2)
  have z := R.mul (C 1)
  have H : HasFDerivAt (fun t : V => spherical (r (t 0)) (t 1) (t 2))
      (ContinuousLinearMap.pi (![_,_,_] : Fin 3 → (V →L[ℝ] ℝ))) q :=
    hasFDerivAt_pi.mpr fun i => by fin_cases i; exact x; exact y; exact z
  refine ⟨H.differentiableAt,?_⟩
  ext i j
  simp only [jac,H.fderiv,ContinuousLinearMap.pi_apply,axes_explicit,diag3,mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [pr,basisVector] <;> ring

lemma source_diff (q : V) : DifferentiableAt ℝ source q := (param_deriv id 1 q (hasDerivAt_id _)).1

theorem source_jac (q : V) : jac source q =
    axes (q 1) (q 2) * diag3 1 (q 0) (q 0*Real.sin (q 1)) := (param_deriv id 1 q (hasDerivAt_id _)).2

lemma source_unit (q : V) (hR : 0 < q 0) (hs : Real.sin (q 1) ≠ 0) : IsUnit (jac source q) := by
  rw [source_jac]
  have h := axes_orth (q 1) (q 2)
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [det_mul]
  have hd := det_square _ h
  have hn : (axes (q 1) (q 2)).det ≠ 0 := by intro hz; simp [hz] at hd
  apply hn.isUnit.mul
  simp [diag3,det_diagonal,Fin.prod_univ_three,hR.ne',hs]

theorem source_map_nhds (q : V) (hR : 0 < q 0) (hs : Real.sin (q 1) ≠ 0) :
    map source (𝓝 q) = 𝓝 (source q) := by
  have smooth : ContDiffAt ℝ 1 source q := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact ((pr 0).contDiff.contDiffAt.mul (pr 1).contDiff.contDiffAt.sin).mul (pr 2).contDiff.contDiffAt.cos
    · exact ((pr 0).contDiff.contDiffAt.mul (pr 1).contDiff.contDiffAt.sin).mul (pr 2).contDiff.contDiffAt.sin
    · exact (pr 0).contDiff.contDiffAt.mul (pr 1).contDiff.contDiffAt.cos
  apply smooth.hasStrictFDerivAt le_rfl |>.map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  intro y
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (source_unit q hR hs) y
  exact ⟨v,(mat_action _ _ _).symm.trans hv⟩

theorem current_jac (Q : Mat) (C : ℝ) (q : V) (hp : 0 < Q.det*(q 0)^3+C) :
    let r := radius Q.det C (q 0)
    DifferentiableAt ℝ (current Q C) q ∧ jac (current Q C) q =
      Q * (axes (q 1) (q 2) * diag3 (Q.det*(q 0)^2/r^2) r (r*Real.sin (q 1))) := by
  have hd := param_deriv _ _ q (radius_deriv _ _ _ hp)
  have lin : Differentiable ℝ Q.mulVec := by simpa only [← linear_apply] using (linear Q).differentiable
  exact ⟨(lin _).comp q hd.1,(jac_comp _ _ q (lin _) hd.1).trans (by rw [jac_linear,hd.2])⟩

end
end Ericksen.Local.F4
