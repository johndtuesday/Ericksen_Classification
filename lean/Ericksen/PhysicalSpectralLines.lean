import Ericksen.SimpleCylinderDirectors
import Ericksen.PrincipalShapeSeeds
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A unit-line projector sends a Cartesian test vector to its measured
component in the line. -/
theorem line_projector_column (m v : V) : (axialTensor 0 1 m).mulVec v = dot m v • m := by
  ext i
  simp [axialTensor,dot,mulVec,dotProduct,Fin.sum_univ_three]
  ring

/-- A smooth, pointwise Euclidean line projector has one smooth unit section
through the mark, including where a particular Cartesian entry vanishes. -/
theorem smooth_line_projector_section {P : V → Mat} {z : V}
    (reg : ∀ i j, ContDiffAt ℝ ∞ (fun x => P x i j) z)
    (meas : ∀ᶠ x in 𝓝 z, ∃ e : V, dot e e = 1 ∧ P x = axialTensor 0 1 e) :
    ∃ m : V → V, ContDiffAt ℝ ∞ m z ∧ ∀ᶠ x in 𝓝 z, dot (m x) (m x) = 1 ∧ P x = axialTensor 0 1 (m x) := by
  obtain ⟨e,ee,base⟩ := meas.self_of_nhds
  let F := fun x => (P x).mulVec e
  have sf : ContDiffAt ℝ ∞ F z := contDiffAt_pi.mpr fun i =>
    ContDiffAt.sum (s := Finset.univ) fun j _ => (reg i j).mul (contDiffAt_const (c := e j))
  have live : F z ≠ 0 := by
    change (P z).mulVec e ≠ 0
    rw [base,line_projector_column,ee,one_smul]
    intro zero
    rw [zero] at ee
    simp [dot] at ee
  obtain ⟨m,sm,line⟩ := smooth_unit_reading sf live
  refine ⟨m,sm,?_⟩
  filter_upwards [meas,line] with x obs unit
  obtain ⟨v,vv,pv⟩ := obs
  obtain ⟨mm,a,_,amp⟩ := unit
  let b := a * dot v e
  change m x = a • (P x).mulVec e at amp
  rw [pv,line_projector_column,smul_smul] at amp
  change m x = b • v at amp
  have norm := mm
  rw [amp] at norm
  change dotProduct (b • v) (b • v) = 1 at norm
  rw [smul_dotProduct,dotProduct_smul] at norm
  change b*(b*dot v v) = 1 at norm
  rw [vv,mul_one] at norm
  refine ⟨mm,?_⟩
  rw [pv,amp]
  ext i j
  simp only [axialTensor,ite_self,zero_add,one_mul,Pi.smul_apply,smul_eq_mul]
  linear_combination (norm := ring) -(v i * v j) * norm

/-- Recover a smooth tangent eigenline from the actual projector entries,
pointwise rank one, and the measured normal eigenline, at any nonnormal label. -/
theorem measured_tangent_section {u : V → ℝ} {d : Fin 3 → ℝ → ℝ} {P : Fin 3 → V → Mat}
    {p q : ℝ → ℝ} {z : V} (patch : simpleNormalSpectralBalance u d P p q z) {i : Fin 3} (hi : i ≠ 0)
    (reg : ∀ j k, ContDiffAt ℝ ∞ (fun x => P i x j k) z)
    (meas : ∀ᶠ x in 𝓝 z, ∃ e : V, dot e e = 1 ∧ P i x = axialTensor 0 1 e) :
    ∃ m : V → V, ContDiffAt ℝ ∞ m z ∧ ∀ᶠ x in 𝓝 z, P i x = axialTensor 0 1 (m x) ∧
      dot (m x) (m x) = 1 ∧ dot (m x) (increasingLevelNormal u x) = 0 := by
  obtain ⟨m,sm,unit⟩ := smooth_line_projector_section reg meas
  obtain ⟨_,_,normal⟩ := regular_gradient_normalization patch.1 patch.2.1
  refine ⟨m,sm,?_⟩
  filter_upwards [patch.2.2.2,unit,normal] with x obs h nx
  have col := obs.2.2.2.2.2.1 i
  rw [if_neg hi,h.2,line_projector_column,nx.2.1] at col
  have live : m x ≠ 0 := fun fail => by have e := h.1; rw [fail] at e; simp [dot] at e
  have per := (smul_eq_zero.mp col).resolve_right live
  change dotProduct (m x) (_ • _) = 0 at per
  rw [dotProduct_smul] at per
  exact ⟨h.2,h.1,(mul_eq_zero.mp per).resolve_left nx.1.ne'⟩

/-- Conjugation by the derivative of a Euclidean motion carries an actual
director projector back to its value at the starting particle. -/
theorem motion_projector_pullback (φ : Motion) (m : V) :
    φ.Q.transpose * axialTensor 0 1 (φ.Q.mulVec m) * φ.Q = axialTensor 0 1 m := by
  have pair (v w : V) : dot v ((φ.Q.transpose * axialTensor 0 1 (φ.Q.mulVec m) * φ.Q).mulVec w) =
      dot v ((axialTensor 0 1 m).mulVec w) := by
    rw [←mulVec_mulVec,←mulVec_mulVec,line_projector_column,line_projector_column,motion_column_pair]
    rw [mulVec_smul,mulVec_mulVec,φ.orthogonal,one_mulVec]
  ext i j
  simpa [dot,basisVector,mulVec,dotProduct] using pair (basisVector i) (basisVector j)
end
end Ericksen.Variable
