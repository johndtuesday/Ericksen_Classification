import Ericksen.NetPoleDevelopments
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Uniform geometric Hessian data on the two selected frame directions. -/
def netPoleHessianZero (L : Fin 3 → V → ℝ) (t : V) (n i j : Fin 3) (y : V) : Prop :=
  ∀ r s : Fin 2,netLeafHessian L t n (![i,j] r) (![i,j] s) y=0

/-- Along each fixed pole leaf the squared lapse gradient is constant on a
neighborhood of the mark. Normal derivatives of this quantity may be nonzero. -/
theorem net_pole_norm_on_leaf {L : Fin 3 → V → ℝ} {t : V} {n i j : Fin 3} {z : V}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ m,m≠n → t m≠0)
    (reg : ∀ᶠ y in 𝓝 z,∀ k,ContDiffAt ℝ ∞ (L k) y)
    (h : ∀ᶠ y in 𝓝 z,netPoleHessianZero L t n i j y) :
    ∀ᶠ x in 𝓝 (0:V),netLapseNorm L t n i j (netSliceMap z i j x)=netLapseNorm L t n i j z := by
  apply net_slice_constant
  filter_upwards [reg,h] with y sm hy
  have d (k) := (net_lapse_form_smooth sm n k).differentiableAt (by decide)
  have flip : netLapseNorm L t n i j=netLapseNorm L t n j i := by funext y; apply add_comm
  exact ⟨((d i).pow 2 |>.const_mul (t i)).add ((d j).pow 2 |>.const_mul (t j)),
    net_lapse_norm_stationary ij ni nj nz sm (hy 0 0) (hy 0 1),
    flip ▸ net_lapse_norm_stationary ij.symm nj ni nz sm (hy 1 1) (hy 1 0)⟩

/-- A nonnull lapse covector produces explicit flat coordinates (lapse,
integrated companion). The resulting metric is constant of the correct
signature. No pole development or parallel chart is supplied as input. -/
theorem net_nonnull_pole_development {L : Fin 3 → V → ℝ} {t : V} {n i j : Fin 3} {z : V}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ m,m≠n → t m≠0)
    (reg : ∀ᶠ y in 𝓝 z,∀ k,ContDiffAt ℝ ∞ (L k) y)
    (h : ∀ᶠ y in 𝓝 z,netPoleHessianZero L t n i j y)
    (nonnull : netLapseNorm L t n i j z≠0) : netAffineLeafDevelopment L t n i j z := by
  let Q := netLapseNorm L t n i j z
  let A := fun y => Q⁻¹*(-t j*(netLapseForm L n j y*netLapse L i y))
  let B := fun y => Q⁻¹*(t i*(netLapseForm L n i y*netLapse L j y))
  have nzQ : Q≠0 := nonnull
  have pi := nz i ni.symm
  have pj := nz j nj.symm
  apply net_leaf_develop_of_companion A B Q⁻¹ 0 (Q/(t i*t j)) (by
    simp [nzQ,pi,pj]) reg
  · filter_upwards [reg,h] with y sm hy
    have a : ContDiffAt ℝ ∞ (fun z=> -t j*(netLapseForm L n j z*netLapse L i z)) y :=
      contDiffAt_const.mul ((net_lapse_form_smooth sm n j).mul (sm i).exp)
    have b : ContDiffAt ℝ ∞ (fun z=> t i*(netLapseForm L n i z*netLapse L j z)) y :=
      contDiffAt_const.mul ((net_lapse_form_smooth sm n i).mul (sm j).exp)
    refine ⟨contDiffAt_const.mul a,contDiffAt_const.mul b,?_⟩
    have h₁ := DFunLike.congr_fun ((b.differentiableAt (by decide)).hasFDerivAt.const_mul Q⁻¹).fderiv (basisVector i)
    have h₂ := DFunLike.congr_fun ((a.differentiableAt (by decide)).hasFDerivAt.const_mul Q⁻¹).fderiv (basisVector j)
    exact h₁.trans ((congrArg (Q⁻¹*·) (net_lapse_companion_closed ij ni nj nz sm hy)).trans h₂.symm)
  · have eq : netLapse L i z*netLapseForm L n i z*B z-netLapse L j z*netLapseForm L n j z*A z=
        netLapse L i z*netLapse L j z := by
      dsimp only [A,B]; field_simp [nzQ]; dsimp only [Q,netLapseNorm]; ring
    rw [eq]; exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
  · filter_upwards [net_pole_norm_on_leaf ij ni nj nz reg h] with x eq
    intro y u v h₁ k
    have norm : t i*(netLapseForm L n i y)^2+t j*(netLapseForm L n j y)^2=Q := eq
    dsimp only [h₁,k,A,B]
    field_simp [nzQ,pi,pj]
    rw [←norm]; ring
end
end Ericksen.OneTwist
