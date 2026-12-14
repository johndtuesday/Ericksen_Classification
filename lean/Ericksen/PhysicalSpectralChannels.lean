import Ericksen.SixTestPrincipalProfile

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Every actual principal value measured by a nonzero vector of the
physical spatial strain is positive. This uses the invertible Cartesian
derivative of the original placement. -/
theorem physical_principal_value_positive {c:Chart} {x:V} (hx:x∈c.target) {v:V} (nv:v≠0)
    {a:ℝ} (eig:(spatialB c x).mulVec v=a • v) : 0<a := by
  let J:=gradient c.place (inverseCoord c x)
  have det:J.transpose.det≠0:=by rw [det_transpose];exact (c.oriented _ (c.inverseMapsTo x hx)).ne'
  have nz:J.transpose.mulVec v≠0:=fun h=>nv ((mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr det.isUnit)) (h.trans (mulVec_zero _).symm))
  have nn (w:V):0≤dotProduct w w:=Finset.sum_nonneg fun i _=>mul_self_nonneg _
  have pos:0<dotProduct (J.transpose.mulVec v) (J.transpose.mulVec v):=
    lt_of_le_of_ne (nn _) (fun h=>nz (dotProduct_self_eq_zero.mp h.symm))
  have eq:dotProduct (J.transpose.mulVec v) (J.transpose.mulVec v)=a*dotProduct v v:=calc
    _=dotProduct v ((J*J.transpose).mulVec v):=by rw [←mulVec_mulVec,dotProduct_mulVec v J _,←mulVec_transpose J v]
    _=a*dotProduct v v:=by change dotProduct v ((spatialB c x).mulVec v)=_;rw [eig,dotProduct_smul];rfl
  exact pos_of_mul_pos_left (eq ▸ pos) (nn _)

/-- At unit determinant the adjugate acts reciprocally on a principal
vector. A zero vector is allowed in this identity. -/
theorem reciprocal_principal_reading {B:Mat} {v:V} {a:ℝ} (nz:a≠0) (vol:B.det=1) (eig:B.mulVec v=a • v) :
    B.adjugate.mulVec v=a⁻¹ • v := by
  have eq:=congrArg B.adjugate.mulVec eig
  rw [mulVec_mulVec,adjugate_mul,vol,one_smul,one_mulVec,mulVec_smul] at eq
  calc
    _=a⁻¹ • (a • B.adjugate.mulVec v):=by rw [smul_smul,inv_mul_cancel₀ nz,one_smul]
    _=a⁻¹ • v:=congrArg (fun u:V=>a⁻¹ • u) eq.symm

/-- The two invariant profiles differentiate to actual Cartesian gradient
identities on a neighborhood. Only smoothness at the original profile
value is needed. -/
theorem gradient_of_profile_germ {u t:V→ℝ} {H:ℝ→ℝ} {z:V} (su:ContDiffAt ℝ ∞ u z)
    (sh:ContDiffAt ℝ ∞ H (u z)) (eq:∀ᶠ y in 𝓝 z,t y=H (u y)) :
    ∀ᶠ y in 𝓝 z,invariantGradient t y=deriv H (u y) • invariantGradient u y := by
  have one: (1:WithTop ℕ∞)≤∞:=by decide
  filter_upwards [eventually_eventually_nhds.mpr eq,(su.of_le one).eventually (by decide),
    su.continuousAt.tendsto.eventually ((sh.of_le one).eventually (by decide))] with y loc du dh
  have same:t =ᶠ[𝓝 y] H ∘ u:=loc
  ext i;change fderiv ℝ t y (basisVector i)=_
  rw [same.fderiv_eq,((dh.differentiableAt (by decide)).hasDerivAt.hasFDerivAt.comp y (du.differentiableAt (by decide)).hasFDerivAt).fderiv]
  simp [invariantGradient,pd,mul_comm]
end
end Ericksen.Variable
