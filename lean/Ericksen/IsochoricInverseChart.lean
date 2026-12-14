import Ericksen.TangentStrain
namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Local Phase Cartesian Matrix
open scoped ContDiff

theorem chart_of_analytic_inverse {U : Set V} (op : IsOpen U) (F : V → V) (an : AnalyticOnNhd ℝ F U)
    (vol : ∀ y∈U,(jac F y).det=1) {y : V} (hy : y∈U) :
    ∃ c : Chart, (c.place c.base).coords=y ∧ c.base.coords=F y ∧ c.target⊆U ∧ inverseCoord c=F ∧
      (∀ x∈c.source,(gradient c.place x).det=1) ∧
      (∀ z∈c.target, gradient c.place (F z)=(jac F z).adjugate) ∧ AnalyticOnNhd ℝ (placed c) c.source := by
  have eqv (z) (hz : z∈U) : ∃ A : V ≃L[ℝ] V, (A : V →L[ℝ] V)=fderiv ℝ F z := by
    have dm : IsUnit (jac F z) := (isUnit_iff_isUnit_det _).mpr ((vol z hz).symm ▸ isUnit_one)
    let L := fderiv ℝ F z
    have act : (jac F z).mulVec=L := funext (mat_action _ _)
    exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨act ▸ Matrix.mulVec_injective_iff_isUnit.mpr dm,
      act ▸ Matrix.mulVec_surjective_iff_isUnit.mpr dm⟩).toContinuousLinearEquiv,rfl⟩
  obtain ⟨A,ha⟩ := eqv y hy
  have strict : HasStrictFDerivAt F (A : V →L[ℝ] V) y := ha.symm ▸ (an y hy).hasStrictFDerivAt
  let e := (strict.toPartialHomeomorph F).restrOpen U op
  have coe : (e : V → V)=F := rfl
  have mark : y∈e.source := ⟨strict.mem_toPartialHomeomorph_source,hy⟩
  have sub : e.source⊆U := fun _ h => h.2
  have fa (x) (hx : x∈e.target) : AnalyticAt ℝ e.symm x := by
    have h := sub (e.map_target hx)
    obtain ⟨B,hb⟩ := eqv _ h
    exact e.analyticAt_symm hx (an _ h) (i := B) hb.symm
  have inv (z) (hz : z∈e.source) : jac e.symm (F z)=(jac F z).adjugate := by
    apply forward_eq_adjugate _ (vol _ (sub hz))
    apply jac_mul_of_inverse_germ _ _ (fa _ (e.map_source hz)).differentiableAt (an _ (sub hz)).differentiableAt
    exact Filter.mem_of_superset (e.open_source.mem_nhds hz) (fun w hw => e.left_inv hw)
  have orientation (x) (hx : x∈e.target) : (jac e.symm x).det=1 := by
    have z := e.map_target hx
    have h := congrArg Matrix.det (inv _ z)
    rw [show F (e.symm x)=x from e.right_inv hx,Matrix.det_adjugate,vol _ (sub z),one_pow] at h
    exact h
  let c : Chart := {
    source := e.target, target := e.source, openSource := e.open_target, openTarget := e.open_source,
    base := ⟨F y⟩, hasBase := e.map_source mark, place := fun x => ⟨e.symm x.coords⟩,
    inverse := fun z => ⟨F z.coords⟩, mapsTo := fun _ hx => e.map_target hx,
    inverseMapsTo := fun _ hz => e.map_source hz,
    leftInv := fun _ hx => congrArg Material.mk (e.right_inv hx),
    rightInv := fun _ hz => congrArg Current.mk (e.left_inv hz),
    smooth := fun x hx => (fa x hx).contDiffAt.contDiffWithinAt,
    smoothInverse := fun z hz => (an z (sub hz)).contDiffAt.contDiffWithinAt,
    oriented := fun x hx => (orientation x hx).symm ▸ zero_lt_one }
  exact ⟨c,e.left_inv mark,rfl,sub,rfl,orientation,inv,fa⟩

theorem incompressible_of_fixed_pair_pressures (c : Chart) (iso : isochoric c) {k : Pair}
    (pair : ∀ᶠ z in 𝓝 (c.place c.base).coords, tracePair (spatialB c z)=k) {p q : V → ℝ}
    (hp : pressureBalances (spatialB c) p (c.place c.base).coords)
    (hq : pressureBalances (fun z => (spatialB c z).adjugate) q (c.place c.base).coords) : incompressible c := by
  refine ⟨iso,?_⟩; intro Ω W _ hk _
  let a := 2*fderiv ℝ W k (basisVector 0)
  let b := 2*fderiv ℝ W k (basisVector 1)
  have target := c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)
  refine ⟨fun z => a*p z-b*q z,BlockStress.near_of_eventually c.openTarget (c.mapsTo _ c.hasBase) ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr pair,hp,hq,target] with y eq pp qq hy
  change (fun z => tracePair (spatialB c z)) =ᶠ[𝓝 y] (fun _ => k) at eq
  have reg := strain_entries_smooth c y hy
  have read : tracePair (spatialB c y)=tracePair (spatialB c (c.place c.base).coords) := eq.self_of_nhds.trans pair.self_of_nhds.symm
  have ok : tracePair (spatialB c y)∈Ω := by rw [read]; exact hk
  refine ⟨ok,(pp.1.const_mul a).sub (qq.1.const_mul b),?_⟩
  intro i
  have deriv (j) : fderiv ℝ (fun z => elastic c W z i j) y (basisVector j)=
      a*fderiv ℝ (fun z => spatialB c z i j) y (basisVector j)-b*fderiv ℝ (fun z => (spatialB c z).adjugate i j) y (basisVector j) := by
    have e : (fun z => elastic c W z i j) =ᶠ[𝓝 y] (fun z => a*spatialB c z i j - b*(spatialB c z).adjugate i j) := by
      filter_upwards [eq] with z hz; simp [elastic,hz,a,b]
    rw [e.fderiv_eq]
    have d1 := ((reg i j).1.differentiableAt (by simp)).hasFDerivAt.const_mul a
    have d2 := ((reg i j).2.differentiableAt (by simp)).hasFDerivAt.const_mul b
    rw [(d1.sub d2).fderiv]; rfl
  change (∑ j, fderiv ℝ _ y (basisVector j))=_
  simp_rw [deriv]; rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  change a*divergence _ y i-b*divergence _ y i=_
  rw [pp.2 i,qq.2 i,((pp.1.hasFDerivAt.const_mul a).sub (qq.1.hasFDerivAt.const_mul b)).fderiv]; rfl
end
end Ericksen.Frame
