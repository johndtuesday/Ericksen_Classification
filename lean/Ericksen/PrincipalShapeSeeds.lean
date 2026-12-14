import Ericksen.UmbilicTraceCriterion
import Ericksen.PrincipalFrameCodazzi
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Repeated Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The discriminant of a symmetric shape endomorphism on a Euclidean
tangent plane is nonnegative, including when its rank is one. -/
theorem tangential_discriminant_nonneg {J : Mat} {n : V} (sym : J.transpose = J)
    (unit : dot n n = 1) (kill : J.mulVec n = 0) :
    0 ≤ 2*(J*J).trace - J.trace^2 := by
  obtain ⟨ds, size, _⟩ := tangential_trace_variance sym unit kill
  let D := J - (J.trace/2) • ((1 : Mat) - vecMulVec n n)
  have positive : 0 ≤ (D*D).trace := by
    change 0 ≤ ∑ i, ∑ j, D i j * D j i
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    have eq : D j i = D i j := congrFun (congrFun ds i) j
    rw [eq]
    exact mul_self_nonneg _
  change (D*D).trace = _ at size
  linarith

/-- The Cartesian cubic identity for a singular three-dimensional endomorphism.
Its scalar coefficients are the two measured traces. -/
theorem singular_shape_cubic (J : Mat) (singular : J.det = 0) :
    J*(J*J) - J.trace • (J*J) + ((J.trace^2 - (J*J).trace)/2) • J = 0 := by
  have cubic : J*(J*J) - J.trace • (J*J) + ((J.trace^2 - (J*J).trace)/2) • J = J.det • (1:Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_three, Fin.sum_univ_three] <;> ring
  simpa only [singular, zero_smul] using cubic

/-- A polynomial in the measured shape operator supplies an eigenvector column
at a nonzero simple tangent root. At least one such column survives at the mark. -/
theorem simple_shape_seed {J : Mat} {k l : ℝ} (singular : J.det = 0)
    (trace : J.trace = k+l) (square : (J*J).trace = k^2+l^2) (nk : k ≠ 0) (gap : k ≠ l) :
    let E := J*J - l • J
    J*E = k • E ∧ ∃ i : Fin 3, E.mulVec (basisVector i) ≠ 0 := by
  intro E
  have c := singular_shape_cubic J singular
  rw [trace,square,show ((k+l)^2-(k^2+l^2))/2=k*l by ring] at c
  constructor
  · change J*(J*J-l • J) = k • (J*J-l • J)
    rw [mul_sub,Matrix.mul_smul,smul_sub,smul_smul]
    linear_combination (norm := module) c
  · have tr : E.trace = k*(k-l) := by
      change (J*J-l • J).trace = _
      rw [trace_sub,trace_smul,trace,square]; change _ - l*(k+l) = _; ring
    by_contra! zero
    have e : E = 0 := by
      ext i j
      simpa [basisVector,Matrix.mulVec,dotProduct] using congrFun (zero j) i
    rw [e,trace_zero] at tr
    exact (mul_ne_zero nk (sub_ne_zero.mpr gap)) tr.symm

/-- Locally normalize any smooth nonzero vector reading in the measured
Cartesian metric. The scaling is positive throughout a neighborhood. -/
theorem smooth_unit_reading {F : V → V} {z : V} (sf : ContDiffAt ℝ ∞ F z) (nz : F z ≠ 0) :
    ∃ A : V → V, ContDiffAt ℝ ∞ A z ∧ ∀ᶠ x in 𝓝 z,
      dot (A x) (A x) = 1 ∧ ∃ a : ℝ, 0 < a ∧ A x = a • F x := by
  let h := fun x => dot (F x) (F x)
  have sh : ContDiffAt ℝ ∞ h z := (lower.contDiff.contDiffAt.comp z sf).clm_apply sf
  have pos : 0 < h z := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    fun e => nz (dotProduct_self_eq_zero.mp e.symm)
  let a := fun x => (Real.sqrt (h x))⁻¹
  have sa : ContDiffAt ℝ ∞ a z := (sh.sqrt pos.ne').inv (Real.sqrt_pos.mpr pos).ne'
  refine ⟨fun x => a x • F x, sa.smul sf, ?_⟩
  filter_upwards [sh.continuousAt.eventually (Ioi_mem_nhds pos)] with x hx
  have hp : 0 < h x := hx
  refine ⟨?_, a x, inv_pos.mpr (Real.sqrt_pos.mpr hp), rfl⟩
  change dotProduct (_ • _) (_ • _) = 1
  rw [smul_dotProduct,dotProduct_smul]
  change (Real.sqrt (h x))⁻¹*((Real.sqrt (h x))⁻¹*h x)=1
  rw [←Real.sq_sqrt hp.le]
  field_simp [(Real.sqrt_pos.mpr hp).ne']
end
end Ericksen.Variable
