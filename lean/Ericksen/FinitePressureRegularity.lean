import Ericksen.NeoHookeanAnalyticReturn

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Repeated
noncomputable section

/-- The C³ threshold in B.18 suffices for the material pressure to be C².
This theorem applies to arbitrary finite-regularity fields once the measured
pressure gradient is the transpose Jacobian times the Laplacian. -/
theorem finite_material_pressure {F : V→V} {P : V→ℝ} {x : V} (sf : ContDiffAt ℝ 3 F x)
    (law : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ P y ∧
      (fun j=>partialD j P y)=(chartJac F y).transpose.mulVec (placementLaplacian F y)) :
    ContDiffAt ℝ 2 P x := by
  let g:=fun y=>(chartJac F y).transpose.mulVec (placementLaplacian F y)
  have smooth : ContDiffAt ℝ 1 g x:=by
    apply contDiffAt_pi.mpr;intro j
    change ContDiffAt ℝ 1 (fun y=>∑ k : Fin 3,pd j (fun v=>F v k) y*placementLaplacian F y k) x
    apply ContDiffAt.sum;intro k _
    have sk:=(contDiffAt_pi.mp sf) k
    exact ((normal_pd_regular (k:=2) sk j).of_le (by decide)).mul
      (ContDiffAt.sum (s:=Finset.univ) fun i _=>normal_pd_regular (k:=1) (normal_pd_regular (k:=2) sk i) i)
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  refine ⟨fun y=>lower (g y),⟨_,law,fun y h=>?_⟩,lower.contDiff.contDiffAt.comp x smooth⟩
  apply h.1.hasFDerivAt.congr_fderiv
  ext v
  conv_lhs => arg 2;rw [←basis_sum v]
  simp only [map_sum,map_smul,lower_apply,axisForm,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]
  apply Finset.sum_congr rfl;intro i _
  rw [mul_comm];exact congrArg (· * v i) (congrFun h.2 i)

/-- A finite-regularity B.18 solution has all the weighted inputs of the
specialized interior theorem on a smaller ball, including a C² pressure
deduced from the pressure equation rather than assumed separately. -/
theorem finite_analytic_return (interior : mixedInteriorRegularity) {F : V→V} {P : V→ℝ} {x : V}
    (sf : ContDiffAt ℝ 3 F x)
    (eq : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ P y ∧ (chartJac F y).det=1 ∧
      placementLaplacian F y=(chartJac F y).adjugate.transpose.mulVec (fun j=>partialD j P y)) :
    ContDiffAt ℝ 2 P x ∧ AnalyticAt ℝ F x := by
  have sp:=finite_material_pressure sf (eq.mono fun y h=>by
    refine ⟨h.1,?_⟩
    rw [h.2.2,mulVec_mulVec,←transpose_mul,adjugate_mul,h.2.1,one_smul,transpose_one,one_mulVec])
  refine ⟨sp,interior _ _ _ sf sp (eq.mono fun y h=>?_)⟩
  exact Prod.ext (sub_eq_zero.mpr h.2.2) (sub_eq_zero.mpr h.2.1)

end
end Ericksen.Variable
