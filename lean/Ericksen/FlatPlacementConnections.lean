import Ericksen.PlacementKoszulUniqueness

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

open Ericksen.Local.Cartesian Ericksen.Compatibility

/-- Riemann curvature of the actual pullback connection on three material
vector fields, including the correction for their Lie bracket. -/
def placementRiemann (X U V₁ W : V→V) (z : V) : V :=
  placementCovariant X (fun y=>placementCovariant X W y (V₁ y)) z (U z)-
    placementCovariant X (fun y=>placementCovariant X W y (U y)) z (V₁ z)-
    placementCovariant X W z (bracket U V₁ z)

/-- Commutation of twice differentiating a Cartesian vector reading
along two differentiable fields produces exactly their bracket. -/
theorem cartesian_field_commutator {F U V₁ : V→V} {z : V} (sf : ContDiffAt ℝ 2 F z)
    (su : DifferentiableAt ℝ U z) (sv : DifferentiableAt ℝ V₁ z) :
    fderiv ℝ (fun y=>fderiv ℝ F y (V₁ y)) z (U z)-
      fderiv ℝ (fun y=>fderiv ℝ F y (U y)) z (V₁ z)=fderiv ℝ F z (bracket U V₁ z) := by
  have d:=(sf.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  rw [(d.hasFDerivAt.clm_apply sv.hasFDerivAt).fderiv,(d.hasFDerivAt.clm_apply su.hasFDerivAt).fderiv]
  change _+fderiv ℝ (fderiv ℝ F) z (U z) (V₁ z)-(_+fderiv ℝ (fderiv ℝ F) z (V₁ z) (U z))=_
  unfold bracket;rw [map_sub,sf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) (U z) (V₁ z)]
  abel

/-- The Riemann curvature of the pullback Euclidean connection vanishes
on all material fields at every regular mark of a C³ placement. No
diagonal metric, chosen moving frame, or flatness hypothesis is needed. -/
theorem placement_curvature_zero {X U V₁ W : V→V} {z : V} (sx : ContDiffAt ℝ 3 X z)
    (live : (jac X z).det≠0) (su : DifferentiableAt ℝ U z) (sv : DifferentiableAt ℝ V₁ z)
    (sw : ContDiffAt ℝ 2 W z) : placementRiemann X U V₁ W z=0 := by
  let G:=placementTangent X W
  have sg : ContDiffAt ℝ 2 G z := (sx.fderiv_right (by decide)).clm_apply sw
  have near:=placement_gradient_regular_near (sx.of_le (by decide)) live
  have lift (S : V→V) : placementTangent X (fun y=>placementCovariant X W y (S y)) =ᶠ[𝓝 z]
      fun y=>fderiv ℝ G y (S y) := near.mono fun y hy=>develop_placement_covariant hy W (S y)
  have inj:=Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr live))
  apply inj
  rw [mat_action,mat_action,map_zero]
  unfold placementRiemann
  rw [map_sub,map_sub,develop_placement_covariant live,develop_placement_covariant live,develop_placement_covariant live,
    (lift V₁).fderiv_eq,(lift U).fderiv_eq,cartesian_field_commutator sg su sv,sub_self]

/-- Proposition 6.1 on a Cartesian material chart. For the reference
identity and for the actual placement, the Levi-Civita conditions have
a unique solution and the resulting Riemann curvature vanishes.
The same result identifies the physical derivative in the inverse
spatial chart at the marked particle. -/
theorem two_flat_placement_connections {X : V→V} {z : V} (sx : ContDiffAt ℝ 3 X z)
    (live : (jac X z).det≠0) :
    (∀ Z∈({id,X} : Set (V→V)),PlacementConnectionConditions Z z (placementCorrection Z z) ∧
      (∃! A,PlacementConnectionConditions Z z A) ∧ ∀ U V₁ W : V→V,DifferentiableAt ℝ U z →
      DifferentiableAt ℝ V₁ z → ContDiffAt ℝ 2 W z → placementRiemann Z U V₁ W z=0) ∧
    ∀ W : V→V,DifferentiableAt ℝ W z → ∃ e : PartialHomeomorph V V,(e : V→V)=X ∧ z∈e.source ∧
      ∀ u,placementCovariant X W z u=(jac X z)⁻¹.mulVec
        (fderiv ℝ (placementTangent X W ∘ e.symm) (X z) (fderiv ℝ X z u)) := by
  refine ⟨?_,fun _ dw=>placement_spatial_connection (sx.of_le (by decide)) live dw⟩
  intro Z hz
  have ref : jac (id : V→V) z=1 := by
    ext i j;simp [jac,fderiv_id,basisVector,Matrix.one_apply,eq_comm]
  have reg : ContDiffAt ℝ 3 Z z ∧ (jac Z z).det≠0 := by
    rcases hz with (rfl|h)
    · exact ⟨contDiffAt_id,by rw [ref,det_one];norm_num⟩
    · rw [Set.mem_singleton_iff] at h;exact h ▸ ⟨sx,live⟩
  exact ⟨placement_correction_conditions (reg.1.of_le (by decide)) reg.2,
    placement_levi_civita_unique (reg.1.of_le (by decide)) reg.2,
    fun _ _ _ du dv dw=>placement_curvature_zero reg.1 reg.2 du dv dw⟩

end
end Ericksen.Variable
