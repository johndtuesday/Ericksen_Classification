import Ericksen.MeasuredFormCurvatures

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Coefficient of minus the linear term of the two-dimensional fundamental
form pencil. Dividing by twice the first determinant gives mean curvature. -/
def surfaceTraceCoefficient (g b : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  g 0 0*b 1 1+g 1 1*b 0 0-g 0 1*b 1 0-g 1 0*b 0 1

/-- The pointwise mean and Gaussian curvature equations, written without
division. Positivity of the metric determinant follows from immersion rank. -/
def SurfaceCurvatureInvariants (g b : Matrix (Fin 2) (Fin 2) ℝ) (H K : ℝ) : Prop :=
  surfaceTraceCoefficient g b=2*H*g.det ∧ b.det=K*g.det

/-- The first and second form determinants and their mixed coefficient
give the complete quadratic pencil, without any symmetry hypothesis. -/
theorem surface_pencil_coefficients (g b : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) :
    (b-r • g).det=b.det-r*surfaceTraceCoefficient g b+r^2*g.det := by
  simp [surfaceTraceCoefficient,det_fin_two];ring

/-- Mean and Gaussian readings agree exactly with the coefficients of the
characteristic identity at every real parameter. -/
theorem surface_invariants_iff {g b : Matrix (Fin 2) (Fin 2) ℝ} {H K : ℝ} :
    SurfaceCurvatureInvariants g b H K ↔ ∀ r : ℝ,(b-r • g).det=g.det*(r^2-2*H*r+K) := by
  constructor
  · rintro ⟨tr,det⟩ r;rw [surface_pencil_coefficients,tr,det];ring
  · intro h
    have det : b.det=K*g.det := by simpa [mul_comm] using h 0
    have q:=h 1;rw [surface_pencil_coefficients,det] at q
    exact ⟨by linarith,det⟩

/-- The physical symmetry of the second form forces H²−K to be nonnegative.
The calculation moves to orthonormal tangents, where four times that
quantity is the squared diagonal difference plus four times the squared
off-diagonal entry. -/
theorem surface_invariant_discriminant {D E : P→L[ℝ]V} {H K : ℝ} (rank : Function.Injective D)
    (sym : (surfacePairMatrix (-E) D).transpose=surfacePairMatrix (-E) D)
    (data : SurfaceCurvatureInvariants (surfacePairMatrix D D) (surfacePairMatrix (-E) D) H K) :
    0≤H^2-K := by
  have v : (basisVector 0 : P)≠0 := by intro h;simpa [basisVector] using congrFun h 0
  obtain ⟨w,_,_,_,unit⟩:=surface_adapted_tangents D rank v
  let W:=surfaceColumns w
  let g:=surfacePairMatrix D D
  let b:=surfacePairMatrix (-E) D
  let B:=W.transpose*b*W
  obtain ⟨met,scale⟩:=surface_metric_congruence unit
  have bp (r : ℝ) : (B-r • 1).det=1*(r^2-2*H*r+K) := by
    have q:=surface_pencil_congruence g b W r
    change (B-r • (W.transpose*g*W)).det=_ at q
    rw [met,surface_invariants_iff.mp data r] at q
    exact q.trans (by linear_combination (r^2-2*H*r+K)*scale)
  have bd : SurfaceCurvatureInvariants 1 B H K := surface_invariants_iff.mpr (fun r=>by simpa using bp r)
  have tr:=bd.1;have det:=bd.2
  simp [surfaceTraceCoefficient,Matrix.one_apply] at tr
  rw [det_one,mul_one,det_fin_two] at det
  have bs : B.transpose=B := by unfold B;rw [transpose_mul,transpose_mul,transpose_transpose,show b.transpose=b from sym,Matrix.mul_assoc]
  have off : B 1 0=B 0 1:=congrFun (congrFun bs 0) 1
  rw [off] at det
  nlinarith [sq_nonneg (B 0 0-B 1 1),sq_nonneg (B 0 1),congrArg (fun x : ℝ=>x^2) tr]

/-- The ordered curvature pair obtained from mean and Gaussian curvature.
At zero discriminant both entries are the same real number. -/
def surfaceCurvatureRoots (H K : ℝ) : Fin 2→ℝ := ![H-Real.sqrt (H^2-K),H+Real.sqrt (H^2-K)]

/-- Mean and Gaussian measurements and self-adjointness at a regular mark
produce both characteristic roots, with multiplicity. -/
theorem surface_roots_of_invariants {D E : P→L[ℝ]V} {H K : ℝ} (rank : Function.Injective D)
    (sym : (surfacePairMatrix (-E) D).transpose=surfacePairMatrix (-E) D)
    (data : SurfaceCurvatureInvariants (surfacePairMatrix D D) (surfacePairMatrix (-E) D) H K) :
    SurfaceFormRoots D E (surfaceCurvatureRoots H K) := by
  have pos:=surface_invariant_discriminant rank sym data
  intro r;rw [surface_invariants_iff.mp data r]
  change _=_*(H-Real.sqrt (H^2-K)-r)*(H+Real.sqrt (H^2-K)-r)
  linear_combination (surfacePairMatrix D D).det*(Real.sq_sqrt pos)

end
end Ericksen.Variable
