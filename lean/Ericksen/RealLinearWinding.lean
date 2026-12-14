import Ericksen.PlanarIndexCoordinateChange

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric

/-- The local winding of the identity in the standard oriented plane. -/
theorem planar_identity_winding : planarLocalIndex id 0 1 := by
  refine ⟨1,zero_lt_one,fun r hr _=>?_⟩
  simpa using circle_index_centered_power 0 r hr 1

/-- A real linear coordinate isomorphism and its inverse have reciprocal
integer windings. In particular the sign is always plus or minus one. -/
theorem planar_equiv_winding (L : ℂ ≃L[ℝ] ℂ) :
    ∃ j : ℤ,(j=1 ∨ j= -1) ∧ planarLocalIndex L 0 j := by
  have existsW (B : ℂ ≃L[ℝ] ℂ) : ∃ j : ℤ,planarLocalIndex B 0 j :=
    (punctured_disk_index B 0 1 zero_lt_one B.continuous.continuousOn
      (fun z _ nz=>fun hz=>nz (B.injective (hz.trans (map_zero B).symm)))).exists
  obtain ⟨j,hj⟩:=existsW L
  obtain ⟨k,hk⟩:=existsW L.symm
  have combined:=planar_index_composition (map_zero L) L.continuous.continuousAt hk
    (by simpa only [sub_zero] using hj) ⟨1,zero_lt_one,L.symm.continuous.continuousOn⟩
  have unit : j*k=1:=planar_local_index_unique (by simpa [Function.comp_def] using combined) planar_identity_winding
  exact ⟨j,Int.eq_one_or_neg_one_of_mul_eq_one unit,hj⟩

/-- A bound in the source norm gives strict relative error in the output
norm of an arbitrary real linear coordinate isomorphism. -/
theorem planar_equiv_error_lt (L : ℂ ≃L[ℝ] ℂ) {v u : ℂ} (nv : v≠0)
    (err : ‖u‖≤(‖L.symm.toContinuousLinearMap‖+2)⁻¹*‖v‖) : ‖u‖<‖L v‖ := by
  let C:=‖L.symm.toContinuousLinearMap‖
  have lo : ‖v‖≤C*‖L v‖:=by simpa [C] using L.symm.toContinuousLinearMap.le_opNorm (L v)
  have pos : 0<C+2:=by dsimp [C];positivity
  have non : 0<‖L v‖:=norm_pos_iff.mpr (fun h=>nv (L.injective (h.trans (map_zero L).symm)))
  apply err.trans_lt
  change (C+2)⁻¹*‖v‖<‖L v‖
  rw [←div_eq_inv_mul,div_lt_iff₀ pos];nlinarith only [lo,non]

/-- The displacement of a differentiable coordinate change has the same
winding as its invertible real derivative at the mark. -/
theorem planar_displacement_winding {φ : ℂ → ℂ} (L : ℂ ≃L[ℝ] ℂ) {j : ℤ}
    (der : HasFDerivAt φ L.toContinuousLinearMap 0)
    (reg : ∀ᶠ z in 𝓝 (0:ℂ),ContinuousAt φ z) (idx : planarLocalIndex L 0 j) :
    planarLocalIndex (fun z=>φ z-φ 0) 0 j := by
  apply planar_index_relative_error idx 1 one_ne_zero (reg.mono fun _ h=>h.sub continuousAt_const)
  have est:=der.isLittleO.bound (show 0<(‖L.symm.toContinuousLinearMap‖+2)⁻¹ by positivity)
  filter_upwards [est] with z h
  intro nz
  simp only [one_mul]
  exact planar_equiv_error_lt L nz (by simpa using h)

/-- Every eventually continuous field which is nonzero off its mark
in a neighborhood has a uniquely determined local winding. -/
theorem local_winding_of_punctured_germ (G : ℂ → ℂ) (p : ℂ)
    (reg : ∀ᶠ z in 𝓝 p,ContinuousAt G z) (nz : ∀ᶠ z in 𝓝 p,z≠p → G z≠0) :
    ∃! k : ℤ,planarLocalIndex G p k := by
  obtain ⟨R,pos,near⟩:=Metric.mem_nhds_iff.mp (reg.and nz)
  exact punctured_disk_index G p R pos (fun z hz=>(near hz.1).1.continuousWithinAt) (fun z hz=>(near hz).2)

end
end Ericksen.Plane.Dilation
