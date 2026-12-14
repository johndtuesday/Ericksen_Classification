import Ericksen.PlacedMeridianScales
import Ericksen.RelatedFieldBracket

namespace Ericksen.Plane
noncomputable section
open Filter Topology Local Phase Frame Compatibility Cartesian Matrix

/-- The affine derivative of a Cartesian similarity generator. -/
theorem similarity_field_derivative {a : ℝ} (D : Generator a) (x : V) :
    HasFDerivAt D.field (a • ContinuousLinearMap.id ℝ V+D.rotation) x :=
  (a • ContinuousLinearMap.id ℝ V+D.rotation).hasFDerivAt.add_const D.translation

/-- Spin and translation of the mixed bracket in the convention DY(D) − DD(Y). -/
def similarityKillingBracket {a : ℝ} (D : Generator a) (Y : Generator 0) : KillingData :=
  (crossProduct Y.spin D.spin, Y.rotation D.translation-D.rotation Y.translation-a • Y.translation)

/-- The commutator of a Euclidean similarity with a Killing field is
itself a Killing field. The dilation contributes to its translation. -/
theorem similarity_killing_bracket_field {a : ℝ} (D : Generator a) (Y : Generator 0) (z : V) :
    (similarityKillingBracket D Y).field z=bracket D.field Y.field z := by
  simp only [similarityKillingBracket,KillingData.field,bracket,(similarity_field_derivative D z).fderiv,
    (similarity_field_derivative Y z).fderiv,zero_smul,zero_add,Generator.field,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_add,map_smul,
    smul_add,D.rotation_eq_cross,Y.rotation_eq_cross]
  rw [leibniz_cross Y.spin D.spin z]; abel

/-- Translation and spin of Euclidean Killing data are determined by
the field on any open germ, including a germ centered on the axis. -/
theorem killing_data_from_germ {p q : KillingData} {x : V} (eq : p.field =ᶠ[𝓝 x] q.field) : p=q := by
  have d := (p.field_derivative x).fderiv.symm.trans ((eq.fderiv_eq (𝕜:=ℝ)).trans (q.field_derivative x).fderiv)
  have col (j i : Fin 3) := congrFun (DFunLike.congr_fun d (basisVector j)) i
  have spin : p.1=q.1 := by
    ext i; fin_cases i
    · simpa [crossProduct,basisVector] using col 1 2
    · simpa [crossProduct,basisVector] using col 2 0
    · simpa [crossProduct,basisVector] using col 0 1
  exact Prod.ext spin (add_left_cancel (show crossProduct q.1 x+p.2=crossProduct q.1 x+q.2 by
    simpa only [KillingData.field,spin] using eq.self_of_nhds))

theorem rotation_nonzero_iff_spin {a : ℝ} (Y : Generator a) : Y.rotation≠0 ↔ Y.spin≠0 := by
  constructor
  · intro n h; apply n; ext z i; simp [Y.rotation_eq_cross,h]
  · intro n h; apply n; simp [Generator.spin,h]

/-- Orthogonality to the Killing spin eliminates every nonzero real
eigenvalue in the mixed bracket when the Killing spin is nonzero. -/
theorem mixed_bracket_scalar_zero {a : ℝ} (D : Generator a) (Y : Generator 0) {μ : ℝ}
    (spin : Y.spin≠0) (e : similarityKillingBracket D Y=μ • Y.data) :
    μ=0 ∧ similarityKillingBracket D Y=0 := by
  have eq : crossProduct Y.spin D.spin=μ • Y.spin := congrArg Prod.fst e
  have h := dot_self_cross Y.spin D.spin
  rw [eq,dotProduct_smul,smul_eq_mul] at h
  have zero := (mul_eq_zero.mp h).resolve_right (fun v => spin (dotProduct_self_eq_zero.mp v))
  exact ⟨zero,by simpa only [zero,zero_smul] using e⟩

/-- A scalar-bracket identity on a real neighborhood of a nonzero
rotation forces zero scalar and commutation on all of Cartesian space. -/
theorem similarity_commutes_with_rotation {a : ℝ} (D : Generator a) (Y : Generator 0) {μ : ℝ} {x : V}
    (spin : Y.rotation≠0) (law : ∀ᶠ z in 𝓝 x,bracket D.field Y.field z=μ • Y.field z) :
    μ=0 ∧ ∀ z : V,bracket D.field Y.field z=0 := by
  have e : (similarityKillingBracket D Y).field =ᶠ[𝓝 x] (μ • Y.data).field := by
    filter_upwards [law] with z hz
    rw [similarity_killing_bracket_field,hz,←Y.data_field]
    simp [KillingData.field,LinearMap.smul_apply,smul_add]
  obtain ⟨zero,br⟩ := mixed_bracket_scalar_zero D Y ((rotation_nonzero_iff_spin Y).mp spin) (killing_data_from_germ e)
  exact ⟨zero,fun z => by rw [←similarity_killing_bracket_field,br]; simp [KillingData.field]⟩

end
end Ericksen.Plane
