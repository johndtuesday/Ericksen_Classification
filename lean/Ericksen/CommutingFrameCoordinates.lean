import Ericksen.ClosedMovingCoframe

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Frame Ericksen.Plane Ericksen.OneTwist
open scoped ContDiff
noncomputable section

/-- A smooth commuting frame gives centered smooth coordinates with
smooth inverse. The original frame, of either orientation, goes to the
three specified Cartesian unit vectors on a common open germ. -/
theorem commuting_frame_coordinates {E : Fin 3 → V → V} {z : V}
    (sm : ∀ i,ContDiffAt ℝ ∞ (E i) z) (live : (movingFrameMatrix E z).det≠0)
    (comm : ∀ᶠ y in 𝓝 z,∀ i j,Ericksen.Compatibility.bracket (E i) (E j) y=0) :
    ∃ e : PartialHomeomorph V V,z∈e.source ∧ e z=0 ∧
      ContDiffAt ℝ ∞ (e : V→V) z ∧ ContDiffAt ℝ ∞ (e.symm : V→V) 0 ∧
      ∀ᶠ y in 𝓝 z,∀ i,fderiv ℝ (e : V→V) y (E i y)=basisVector i := by
  obtain ⟨p,base,sp,dp⟩:=commuting_coframe_potentials sm live comm
  let g (y : V) : V:=fun i=>p i y
  have sg : ContDiffAt ℝ ∞ g z:=contDiffAt_pi.mpr sp
  have zero : g z=0:=funext base
  have derivs : ∀ᶠ y in 𝓝 z,HasFDerivAt g (frameSynthesis E y).inverse y := by
    filter_upwards [dp] with y h
    exact hasFDerivAt_pi'.mpr h
  have read : ∀ᶠ y in 𝓝 z,∀ i,fderiv ℝ g y (E i y)=basisVector i := by
    filter_upwards [derivs,frame_nonsingular_near (fun i=>(sm i).continuousAt) live] with y h nonsing
    intro i;rw [h.fderiv];exact (frame_synthesis_invertible nonsing).inverse_apply_eq.mpr (frame_synthesis_column E y i).symm
  obtain ⟨D,eq⟩:=frame_synthesis_invertible live
  have deriv : HasFDerivAt g (D.symm : V→L[ℝ]V) z := by
    simpa only [←eq,ContinuousLinearMap.inverse_equiv] using derivs.self_of_nhds
  have strict : HasStrictFDerivAt g (D.symm : V→L[ℝ]V) z := deriv.fderiv ▸ sg.hasStrictFDerivAt (by simp)
  let e:=strict.toPartialHomeomorph g
  have mem : z∈e.source:=strict.mem_toPartialHomeomorph_source
  refine ⟨e,mem,zero,sg,?_,read⟩
  have target : e z∈e.target:=e.map_source mem
  have back:=e.left_inv mem
  rw [←zero]
  exact e.contDiffAt_symm target (f₀':=D.symm) (back.symm ▸ deriv) (back.symm ▸ sg)

/-- If a smooth coordinate change sends two fields to constant vectors,
their Cartesian Lie bracket vanishes at every nearby regular point. -/
theorem coordinate_fields_commute {e : PartialHomeomorph V V} {E : Fin 3→V→V} {z : V}
    (mem : z∈e.source) (sm : ContDiffAt ℝ 2 (e : V→V) z) (inv : ContDiffAt ℝ 1 (e.symm : V→V) (e z))
    (reg : ∀ i,ContDiffAt ℝ 1 (E i) z)
    (read : ∀ᶠ y in 𝓝 z,∀ i,fderiv ℝ (e : V→V) y (E i y)=basisVector i) :
    ∀ᶠ y in 𝓝 z,∀ i j,Ericksen.Compatibility.bracket (E i) (E j) y=0 := by
  have left : (e.symm : V→V) ∘ (e : V→V) =ᶠ[𝓝 z] id :=
    Filter.mem_of_superset (e.open_source.mem_nhds mem) fun _ h=>e.left_inv h
  have nonsing : (jac e z).det≠0 := by
    have eq:=left.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp z (inv.differentiableAt le_rfl) (sm.differentiableAt (by decide)),fderiv_id] at eq
    have inj : Function.Injective (fderiv ℝ (e : V→V) z) := fun x y h=>by
      have a:=DFunLike.congr_fun eq x;have b:=DFunLike.congr_fun eq y
      exact a.symm.trans ((congrArg (fderiv ℝ (e.symm : V→V) (e z)) h).trans b)
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp (by simpa only [Function.Injective,mat_action] using inj)))
  filter_upwards [sm.eventually (by decide),placement_gradient_regular_near (sm.of_le (by decide)) nonsing,
    eventually_all.mpr (fun i=>(reg i).eventually (by decide)),eventually_eventually_nhds.mpr read]
    with y se ny dE h
  intro i j
  have eq (k : Fin 3) : placementTangent e (E k) =ᶠ[𝓝 y] fun _=>basisVector k := h.mono fun _ h=>h k
  have vanish (k : Fin 3) : fderiv ℝ (placementTangent e (E k)) y=0 := by rw [(eq k).fderiv_eq,fderiv_const];rfl
  have tors:=placement_torsion_free (X:=(e : V→V)) (U:=E i) (W:=E j) se ny
    ((dE i).differentiableAt le_rfl) ((dE j).differentiableAt le_rfl)
  simpa only [placementCovariant,vanish,ContinuousLinearMap.zero_apply,mulVec_zero,sub_zero] using tors.symm

end
end Ericksen.Variable
