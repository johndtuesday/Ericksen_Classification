import Ericksen.PhysicalMaterialDirector
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
noncomputable section

/-- The determinant of a three-dimensional axial tensor about an arbitrary
vector includes the squared director length in its simple eigenvalue. -/
theorem axial_tensor_determinant (a b : ℝ) (m : V) :
    (axialTensor a b m).det=a^2*(a+b*dot m m) := by
  simp [Matrix.det_fin_three,axialTensor,dot,Fin.sum_univ_three];ring

/-- Positive orientation and the measured physical strain force the inverse
Jacobian to equal one near the mark. No separate determinant datum is needed. -/
theorem repeated_patch_inverse_volume {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    ∀ᶠ y in 𝓝 z,(jac (inverseCoord c) y).det=1 := by
  obtain ⟨hz,_,_,_,law⟩:=patch
  filter_upwards [c.openTarget.mem_nhds hz,law] with y hy h
  let J:=jac (inverseCoord c) y
  let F:=jac (placed c) (inverseCoord c y)
  have pp : 0<F.det := c.oriented _ (c.inverseMapsTo _ hy)
  have aux : F*F.transpose=axialTensor (u y) ((u y)⁻¹^2-u y) (m y) := h.2.2.2.2.1
  have e:=congrArg Matrix.det aux
  rw [det_mul,det_transpose,axial_tensor_determinant,h.2.2.1,mul_one] at e
  have norm : (u y)^2*(u y+((u y)⁻¹^2-u y))=1 := by field_simp [h.1.ne'] <;> ring
  rw [norm] at e
  have one : F.det=1 := by nlinarith
  have inv : F*J=1 := chart_forward_inverse_matrix c hy
  have d:=congrArg Matrix.det inv
  rwa [det_mul,one,one_mul,det_one] at d

/-- All B.9 material director identities from the original physical
repeated-normal data, with unit volume derived from the spectrum. -/
theorem repeated_patch_material_director {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    let y:=inverseCoord c z
    let U:=u ∘ placed c;let M:=materialLevelDirector c u m
    let q:=(p (u z)-1)/((u z)⁻¹^2-u z)
    dot (M y) (M y)=1 ∧ fderiv ℝ U y (M y)=0 ∧ vectorDiv M y=0 ∧
    fderiv ℝ M y (M y)=(q-(u z)⁻¹) • invariantGradient U y ∧
    dot (M y) (directorCurl M y)=(u z)^2*dot (m z) (directorCurl m z) :=
  physical_material_director patch (repeated_patch_inverse_volume patch)
end
end Ericksen.Variable
