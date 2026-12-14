import Ericksen.Cartesian
import Ericksen.Mechanics
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Ericksen.Local.F3
noncomputable section
open Set Filter Topology Matrix Cartesian

def rotation (θ : ℝ) : Mat := !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0,0,1]
def scaleColumns (R : ℝ) : Mat := !![1,0,0; 0,R,0; 0,0,1]

theorem rotation_det (θ : ℝ) : (rotation θ).det = 1 := by
  simp [rotation, det_fin_three]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem rotation_transpose_mul (θ : ℝ) : (rotation θ).transpose * rotation θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, mul_apply, Fin.sum_univ_three, one_apply] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

def source (q : V) := cyl (q 0) (q 1) (q 2)
def current (A C k δ a b : ℝ) (q : V) :=
  cyl (Real.sqrt (A*(q 0)^2+C)) (k*q 1+δ*q 2) (a*q 1+b*q 2)

private abbrev pr (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)

theorem cylJac (r φ z : V → ℝ) (q : V) {dr dφ dz : V →L[ℝ] ℝ}
    (hr : HasFDerivAt r dr q) (hp : HasFDerivAt φ dφ q) (hz : HasFDerivAt z dz q) :
    jac (fun x => cyl (r x) (φ x) (z x)) q =
      rotation (φ q) * of (fun i j => (![dr (basisVector j),
        r q * dφ (basisVector j),dz (basisVector j)] : V) i) := by
  have h0 := hr.mul ((Real.hasDerivAt_cos _).comp_hasFDerivAt q hp)
  have h1 := hr.mul ((Real.hasDerivAt_sin _).comp_hasFDerivAt q hp)
  have H : HasFDerivAt (fun x => cyl (r x) (φ x) (z x))
      (ContinuousLinearMap.pi (![_,_,dz] : Fin 3 → (V →L[ℝ] ℝ))) q :=
    hasFDerivAt_pi.mpr (fun i => by fin_cases i; exact h0; exact h1; exact hz)
  ext i j
  simp only [jac, H.fderiv, ContinuousLinearMap.pi_apply]
  fin_cases i <;> simp [rotation, mul_apply, Fin.sum_univ_three] <;> ring

theorem source_jac (q : V) : jac source q = rotation (q 1) * scaleColumns (q 0) := by
  unfold source
  refine (cylJac _ _ _ q ((pr 0).hasFDerivAt) ((pr 1).hasFDerivAt) ((pr 2).hasFDerivAt)).trans ?_
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pr, scaleColumns, basisVector]

theorem current_jac (A C k δ a b : ℝ) (q : V)
    (hR : 0 < q 0) (hv : 0 < A*(q 0)^2+C) :
    jac (current A C k δ a b) q =
    rotation (k*q 1+δ*q 2) * Ericksen.f3Matrix (q 0) (Real.sqrt (A*(q 0)^2+C)) A k δ a b *
      scaleColumns (q 0) := by
  have rad := (Ericksen.f3Radial A C (q 0) hv).comp_hasFDerivAt q (pr 0).hasFDerivAt
  have angle := (((pr 1).hasFDerivAt (x := q)).const_mul k).add ((pr 2).hasFDerivAt.const_mul δ)
  have height := (((pr 1).hasFDerivAt (x := q)).const_mul a).add ((pr 2).hasFDerivAt.const_mul b)
  unfold current
  refine (cylJac _ _ _ q rad angle height).trans ?_
  rw [Matrix.mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pr, scaleColumns, Ericksen.f3Matrix, basisVector, mul_apply, Fin.sum_univ_three,
      hR.ne', mul_comm] <;> field_simp [hR.ne']

theorem source_smooth (q : V) : ContDiffAt ℝ 1 source q := by
  unfold source cyl
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (pr 0).contDiff.contDiffAt.mul ((pr 1).contDiff.contDiffAt.cos)
  · exact (pr 0).contDiff.contDiffAt.mul ((pr 1).contDiff.contDiffAt.sin)
  · exact (pr 2).contDiff.contDiffAt

theorem source_map_nhds (q : V) (hR : 0 < q 0) : map source (𝓝 q) = 𝓝 (source q) := by
  apply (source_smooth q).hasStrictFDerivAt (le_refl _) |>.map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  have hdet : (jac source q).det ≠ 0 := by
    rw [source_jac, det_mul, rotation_det]
    simp [scaleColumns, det_fin_three, hR.ne']
  have sur := Matrix.mulVec_surjective_iff_isUnit.mpr ((jac source q).isUnit_iff_isUnit_det.mpr hdet.isUnit)
  exact fun y => by obtain ⟨v,hv⟩ := sur y; exact ⟨v,(mat_action _ _ _).symm.trans hv⟩

private lemma current_diff (A C k δ a b : ℝ) (q : V) (hv : 0 < A*(q 0)^2+C) :
    DifferentiableAt ℝ (current A C k δ a b) q := by
  have rad := ((Ericksen.f3Radial A C (q 0) hv).comp_hasFDerivAt q (pr 0).hasFDerivAt).differentiableAt
  have angle := (((pr 1).hasFDerivAt (x := q)).const_mul k).add ((pr 2).hasFDerivAt.const_mul δ)
  have height := (((pr 1).hasFDerivAt (x := q)).const_mul a).add ((pr 2).hasFDerivAt.const_mul b)
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact rad.mul angle.differentiableAt.cos
  · exact rad.mul angle.differentiableAt.sin
  · exact height.differentiableAt

/-- Differentiate agreement with the physical placement in both fixed rigid frames. -/
theorem chartGradientInFrames (c : Chart) (g h : Motion) (A C k δ a b : ℝ) (q : V)
    (hx : g.act (source q) ∈ c.source) (hR : 0 < q 0) (hv : 0 < A*(q 0)^2+C)
    (agree : (fun t => (c.place ⟨g.act (source t)⟩).coords) =ᶠ[𝓝 q] h.act ∘ current A C k δ a b) :
    gradient c.place (g.act (source q)) = h.Q * (rotation (k*q 1+δ*q 2) *
      Ericksen.f3Matrix (q 0) (Real.sqrt (A*(q 0)^2+C)) A k δ a b) *
      (rotation (q 1)).transpose * g.Q.transpose := by
  let f := fun x : V => (c.place ⟨x⟩).coords
  have hf := ((c.smooth _ hx).contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have hs := (source_smooth q).differentiableAt le_rfl
  have hg := (g.act_deriv (source q)).differentiableAt
  have eq : jac (f ∘ (g.act ∘ source)) q = jac (h.act ∘ current A C k δ a b) q := by
    ext i j
    exact congrArg (fun L : V →L[ℝ] V => L (basisVector j) i) agree.fderiv_eq
  rw [jac_comp f (g.act ∘ source) q hf (hg.comp q hs), jac_comp g.act source q hg hs,
    jac_comp _ _ _ (h.act_deriv _).differentiableAt (current_diff _ _ _ _ _ _ _ hv),
    g.jac_act, h.jac_act, source_jac, current_jac _ _ _ _ _ _ _ hR hv] at eq
  simp only [← Matrix.mul_assoc, Function.comp_apply] at eq
  have unit : IsUnit (scaleColumns (q 0)) := (scaleColumns _).isUnit_iff_isUnit_det.mpr (by
    simp [scaleColumns, det_fin_three, hR.ne'])
  have e := unit.mul_left_inj.mp eq
  change jac f _ = _
  rw [← Matrix.mul_assoc h.Q, ← e]
  rw [Matrix.mul_assoc (jac f _ * g.Q), mul_eq_one_comm.mpr (rotation_transpose_mul _), mul_one,
    Matrix.mul_assoc, mul_eq_one_comm.mpr g.orthogonal, mul_one]

/-- The local Cartesian inverse and smoothness in Chart identify the two
neighborhood filters under the placement. -/
theorem place_map_nhds (c : Chart) {x : V} (hx : x ∈ c.source) :
    map (fun x : V => (c.place ⟨x⟩).coords) (𝓝 x) = 𝓝 (c.place ⟨x⟩).coords := by
  let f := fun x : V => (c.place ⟨x⟩).coords
  have smooth := (c.smooth x hx).contDiffAt (c.openSource.mem_nhds hx)
  apply smooth.hasStrictFDerivAt (by simp) |>.map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  have det : (jac f x).det ≠ 0 := (c.oriented x hx).ne'
  have sur := Matrix.mulVec_surjective_iff_isUnit.mpr ((jac f x).isUnit_iff_isUnit_det.mpr det.isUnit)
  exact fun y => by obtain ⟨v,hv⟩ := sur y; exact ⟨v,(mat_action _ _ _).symm.trans hv⟩

end
end Ericksen.Local.F3
