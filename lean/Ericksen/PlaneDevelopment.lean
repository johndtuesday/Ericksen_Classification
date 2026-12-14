import Ericksen.FixedMetric

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian
open scoped ContDiff

private theorem jac_equiv {H : V → V} {o : V} (regular : (jac H o).det≠0) :
    ∃ A : V ≃L[ℝ] V,(A : V →L[ℝ] V)=fderiv ℝ H o := by
  have unit: IsUnit (jac H o):=(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr regular)
  let D:=fderiv ℝ H o
  have act : (jac H o).mulVec=D := funext (mat_action _ _)
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap ⟨act ▸ Matrix.mulVec_injective_iff_isUnit.mpr unit,
    act ▸ Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩).toContinuousLinearEquiv,rfl⟩

/-- Local Cartesian parameter chart obtained from the actual derivative at the mark. -/
theorem regular_parameters {H : V → V} {o : V} (sm : ContDiffAt ℝ 2 H o) (regular : (jac H o).det≠0) :
    ∃ e : PartialHomeomorph V V,(e : V → V)=H ∧ o∈e.source ∧ ContDiffAt ℝ 2 e.symm (H o) := by
  obtain ⟨A,ha⟩:=jac_equiv regular
  have strict : HasStrictFDerivAt H (A : V →L[ℝ] V) o := ha.symm ▸ sm.hasStrictFDerivAt (by norm_num)
  let e:=strict.toPartialHomeomorph H
  have ho : o∈e.source := strict.mem_toPartialHomeomorph_source
  refine ⟨e,rfl,ho,?_⟩
  change ContDiffAt ℝ 2 e.symm (e o)
  apply e.contDiffAt_symm (e.map_source ho) (f₀':=A) <;> rw [e.left_inv ho]
  · exact strict.hasFDerivAt
  · exact sm

/-- A regular smooth parametrization has a smooth local inverse in its specified partial homeomorphism. -/
theorem inverse_parameter_smooth (e : PartialHomeomorph V V) {x : V} (hx : x∈e.target)
    (sm : ContDiffAt ℝ ∞ e (e.symm x)) (reg : (jac e (e.symm x)).det≠0) :
    ContDiffAt ℝ ∞ e.symm x := by
  obtain ⟨A,hA⟩:=jac_equiv reg
  exact e.contDiffAt_symm hx (f₀':=A) (hA.symm ▸ (sm.differentiableAt (by simp)).hasFDerivAt) sm

/-- Two regular Cartesian developments of the same metric differ by one fixed Euclidean motion on a neighborhood of the parameter mark. -/
theorem developments_rigid (F H : V → V) (o : V) (sF : ContDiffAt ℝ 2 F o) (sH : ContDiffAt ℝ 2 H o)
    (reg : (jac H o).det≠0) (metric : pullMetric F =ᶠ[𝓝 o] pullMetric H) :
    ∃ m : Motion,∀ᶠ x in 𝓝 o,F x=m.act (H x) := by
  obtain ⟨e,coe,ho,si⟩:=regular_parameters sH reg
  have hO : H o∈e.target := coe ▸ e.map_source ho
  have back : e.symm (H o)=o := coe ▸ e.left_inv ho
  have ti : Tendsto e.symm (𝓝 (H o)) (𝓝 o) := by simpa only [back] using si.continuousAt.tendsto
  let G:=F ∘ e.symm
  have sG : ContDiffAt ℝ 2 G (H o) := (back.symm ▸ sF).comp _ si
  have gm : pullMetric G =ᶠ[𝓝 (H o)] fun _ => 1 := by
    filter_upwards [e.open_target.mem_nhds hO,si.eventually (by norm_num),ti.eventually metric,
      ti.eventually (sF.eventually (by norm_num)),ti.eventually (sH.eventually (by norm_num))] with z hz iz matchG fz hz'
    have iz':=iz.differentiableAt (by norm_num); have fz':=fz.differentiableAt (by norm_num); have dh:=hz'.differentiableAt (by norm_num)
    have ident : H ∘ e.symm =ᶠ[𝓝 z] id := Filter.mem_of_superset (e.open_target.mem_nhds hz) fun t ht => coe ▸ e.right_inv ht
    have jacId : jac (H ∘ e.symm) z=1 := by
      ext i j; simp [jac,ident.fderiv_eq,fderiv_id,basisVector,one_apply,eq_comm]
    rw [jac_comp _ _ _ dh iz'] at jacId
    have metric' : (jac F (e.symm z)).transpose*jac F (e.symm z)=(jac H (e.symm z)).transpose*jac H (e.symm z) := by
      simpa only [pullMetric,chartJac_eq fz',chartJac_eq dh] using matchG
    rw [pullMetric,chartJac_eq (fz'.comp z iz'),show jac G z=_ from jac_comp _ _ _ fz' iz',transpose_mul]
    calc
      _ = (jac e.symm z).transpose*((jac F (e.symm z)).transpose*jac F (e.symm z))*jac e.symm z := by simp only [Matrix.mul_assoc]
      _ = (jac H (e.symm z)*jac e.symm z).transpose*(jac H (e.symm z)*jac e.symm z) := by rw [metric',transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [jacId,transpose_one,one_mul]
  obtain ⟨m,agree⟩:=rigid_of_unit_gram sG gm
  refine ⟨m,?_⟩
  filter_upwards [sH.continuousAt.tendsto.eventually agree,e.open_source.mem_nhds ho] with x eq hx
  change F (e.symm (H x))=m.act (H x) at eq
  rwa [show e.symm (H x)=x from coe ▸ e.left_inv hx] at eq

end
end Ericksen.Plane
