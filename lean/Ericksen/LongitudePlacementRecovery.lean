import Ericksen.CenteredMeridianDescent
import Ericksen.HalfPlanePolarLift

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian Compatibility

/-- Two placements with the same infinitesimal signed angular law agree
on the whole parameter germ once they agree on its zero-longitude section.
The squared length of their difference has zero longitudinal derivative. -/
theorem longitude_agreement_of_rotating_fields {A B : V → V} {p : P} {k : ℝ}
    (laws : ∀ᶠ q in 𝓝 (meridianEmbedding p),
      DifferentiableAt ℝ A q ∧ DifferentiableAt ℝ B q ∧
      fderiv ℝ A q (basisVector 1)=(axisRotation k).field (A q) ∧
      fderiv ℝ B q (basisVector 1)=(axisRotation k).field (B q))
    (slice : A ∘ meridianEmbedding =ᶠ[𝓝 p] B ∘ meridianEmbedding) :
    A =ᶠ[𝓝 (meridianEmbedding p)] B := by
  let D := fun q => A q-B q
  let g := fun q => dot (D q) (D q)
  have flat : ∀ᶠ q in 𝓝 (meridianEmbedding p),DifferentiableAt ℝ g q ∧ fderiv ℝ g q (basisVector 1)=0 := by
    filter_upwards [laws] with q h
    obtain ⟨a,b,ca,cb⟩ := h
    have diff : DifferentiableAt ℝ D q := a.sub b
    have rot : fderiv ℝ D q (basisVector 1)=(axisRotation k).field (D q) := by
      rw [show fderiv ℝ D q=_ from (a.hasFDerivAt.sub b.hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.sub_apply,ca,cb,axis_rotation_field]
      ext i; fin_cases i <;> simp [D] <;> ring
    refine ⟨DifferentiableAt.sum fun i _ => (differentiableAt_pi.mp diff i).mul (differentiableAt_pi.mp diff i),?_⟩
    have dg := Tilt.dot_derivative (fun _ => basisVector 1) D D diff diff
    change fderiv ℝ g q (basisVector 1)=dot (fderiv ℝ D q (basisVector 1)) (D q)+dot (D q) (fderiv ℝ D q (basisVector 1)) at dg
    rw [dg,rot,axis_rotation_field]
    simp [dot,dotProduct,Fin.sum_univ_three]; ring
  have desc := longitude_section_descent g flat
  have home : radiusHeight (meridianEmbedding p)=p := by ext i; fin_cases i <;> rfl
  have pull : Tendsto radiusHeight (𝓝 (meridianEmbedding p)) (𝓝 p) := by
    simpa only [home] using radiusHeight.continuous.continuousAt (x:=meridianEmbedding p) |>.tendsto
  filter_upwards [desc,pull.eventually slice] with q eq same
  change A (meridianEmbedding (radiusHeight q))=B (meridianEmbedding (radiusHeight q)) at same
  have zero : dot (D q) (D q)=0 := by simpa [g,D,same,dot] using eq
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp zero)

/-- The signed source and target rotation fields in Cartesian coordinates
give the longitude derivative of the actual placement in polar parameters. -/
theorem matched_polar_angular_column {F : V → V} {q : V} {w v : ℝ} (hw : w≠0)
    (diff : DifferentiableAt ℝ F (F3.source q))
    (rot : fderiv ℝ F (F3.source q) ((axisRotation w).field (F3.source q))=
      (axisRotation v).field (F (F3.source q))) :
    fderiv ℝ (F ∘ F3.source) q (basisVector 1)=(axisRotation (v/w)).field (F (F3.source q)) := by
  have scale (s a : ℝ) (x : V) : a • (axisRotation s).field x=(axisRotation (a*s)).field x := by
    rw [axis_rotation_field,axis_rotation_field]
    ext i; fin_cases i <;> simp <;> ring
  rw [fderiv_comp q diff ((F3.source_smooth q).differentiableAt le_rfl),ContinuousLinearMap.comp_apply,
    cylindrical_longitude_column,←inv_mul_cancel₀ hw,←scale,map_smul,rot,scale,div_eq_inv_mul]

/-- Local differentiability of the three meridian functions gives
differentiability of the three-dimensional polar placement at the mark. -/
theorem quotient_placement_differentiable {q : V} {R Z ψ : P → ℝ} {κ v : ℝ}
    (a : DifferentiableAt ℝ R (radiusHeight q)) (b : DifferentiableAt ℝ Z (radiusHeight q))
    (c : DifferentiableAt ℝ ψ (radiusHeight q)) :
    DifferentiableAt ℝ (quotientPlacement R Z ψ κ v) q := by
  let Y (x : V) : V := ![R (radiusHeight x),κ*x 1+v*ψ (radiusHeight x),Z (radiusHeight x)]
  have dY : DifferentiableAt ℝ Y q := by
    apply differentiableAt_pi.mpr; intro i; fin_cases i
    · exact a.comp q radiusHeight.differentiableAt
    · exact ((differentiableAt_const κ).mul (ContinuousLinearMap.proj (1:Fin 3) : V →L[ℝ] ℝ).differentiableAt).add
        ((differentiableAt_const v).mul (c.comp q radiusHeight.differentiableAt))
    · exact b.comp q radiusHeight.differentiableAt
  have eq : quotientPlacement R Z ψ κ v=F3.source ∘ Y := by
    funext x
    have h : radiusHeight x=![x 0,x 2] := by ext i;fin_cases i <;> rfl
    simp [Y,F3.source,quotientPlacement,h]
  rw [eq]; exact ((F3.source_smooth _).differentiableAt le_rfl).comp q dY

/-- The physical angular intertwining law propagates measured Cartesian
slice data to quotient-placement agreement on a real three-dimensional
neighborhood. Only the source rate must be nonzero. -/
theorem matched_axis_quotient_agreement {F : V → V} {p : P} {w v : ℝ} {R Z ψ : P → ℝ} (hw : w≠0)
    (physical : ∀ᶠ y in 𝓝 (meridianEmbedding p), DifferentiableAt ℝ F y ∧
      fderiv ℝ F y ((axisRotation w).field y)=(axisRotation v).field (F y))
    (reg : ∀ᶠ y in 𝓝 p,DifferentiableAt ℝ R y ∧ DifferentiableAt ℝ Z y ∧ DifferentiableAt ℝ ψ y)
    (slice : F ∘ meridianEmbedding =ᶠ[𝓝 p] fun y => cyl (R y) (v*ψ y) (Z y)) :
    F ∘ F3.source =ᶠ[𝓝 (meridianEmbedding p)] quotientPlacement R Z ψ (v/w) v := by
  let o := meridianEmbedding p
  have home : radiusHeight o=p := by ext i; fin_cases i <;> rfl
  have pull : Tendsto radiusHeight (𝓝 o) (𝓝 p) := by
    simpa only [home] using radiusHeight.continuous.continuousAt (x:=o) |>.tendsto
  have src : Tendsto F3.source (𝓝 o) (𝓝 o) := by
    simpa only [o,source_meridian_section] using (F3.source_smooth o).continuousAt.tendsto
  apply longitude_agreement_of_rotating_fields (k:=v/w)
  · filter_upwards [pull.eventually reg,src.eventually physical] with q h z
    obtain ⟨a,b,c⟩ := h
    exact ⟨z.1.comp q ((F3.source_smooth q).differentiableAt le_rfl),quotient_placement_differentiable a b c,
      matched_polar_angular_column hw z.1 z.2,quotient_angular_column _ _ a b c⟩
  · filter_upwards [slice] with x hx
    change F (F3.source (meridianEmbedding x))=quotientPlacement R Z ψ (v/w) v (meridianEmbedding x)
    rw [source_meridian_section]
    change F (meridianEmbedding x)=cyl (R x) (v*ψ x) (Z x) at hx
    rw [hx]
    have u : (![x 0,x 1]:P)=x := by ext i;fin_cases i <;> rfl
    simp [quotientPlacement,meridianEmbedding,u]

end
end Ericksen.Plane.CylinderModes
