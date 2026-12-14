import Ericksen.FrameDevelopment
import Ericksen.BlockStress

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology MvPolynomial Local Compatibility Matrix Cartesian
open scoped ContDiff

/-- Read the three ordered brackets in the actual orthogonal frame. -/
def measured (e : Fin 3 → V → V) (d : Vec 3) (y : V) (s : Fin 9) : ℝ :=
  let pk := unpack (m := 3) (n := 3) s
  dot (bracket (e (lo pk.1)) (e (hi pk.1)) y) (e pk.2 y) / d pk.2

theorem measured_smooth (e : Fin 3 → V → V) (d : Vec 3) (z : V)
    (he : ∀ i, ContDiffAt ℝ ∞ (e i) z) (s : Fin 9) :
    ContDiffAt ℝ ∞ (fun y => measured e d y s) z := by
  have b (i j : Fin 3) : ContDiffAt ℝ ∞ (bracket (e i) (e j)) z :=
    (((he j).fderiv_right (m := ∞) (by simp)).clm_apply (he i)).sub
      (((he i).fderiv_right (m := ∞) (by simp)).clm_apply (he j))
  dsimp only [measured,dot]
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro m _
  exact (((ContinuousLinearMap.proj m : V →L[ℝ] ℝ).contDiff.contDiffAt).comp z (b _ _)).mul
    (((ContinuousLinearMap.proj m : V →L[ℝ] ℝ).contDiff.contDiffAt).comp z (he _))

theorem measured_brackets (e : Fin 3 → V → V) (d : Vec 3) (hd : ∀ i, d i ≠ 0) (z : V)
    (g : gram (fun i a => e i z a) d) (i j : Fin 3) :
    bracket (e i) (e j) z = ∑ k, coeff (measured e d z) i j k • e k z := by
  have pos (p : Fin 3) : bracket (e (lo p)) (e (hi p)) z =
      ∑ k, measured e d z (idx p k) • e k z := by
    let u := bracket (e (lo p)) (e (hi p)) z
    apply sub_eq_zero.mp
    apply (basis_tests g hd).2
    intro k
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
      dot_combination g]
    simp [measured,dot,hd]
  have rev (p : Fin 3) : bracket (e (hi p)) (e (lo p)) z =
      ∑ k, -measured e d z (idx p k) • e k z := by
    rw [show bracket (e (hi p)) (e (lo p)) z = -bracket (e (lo p)) (e (hi p)) z by simp [bracket],pos]
    simp [Finset.sum_neg_distrib]
  fin_cases i <;> fin_cases j
  · simp [coeff,bracket]
  · exact pos 0
  · exact pos 1
  · exact rev 0
  · simp [coeff,bracket]
  · exact pos 2
  · exact rev 1
  · exact rev 2
  · simp [coeff,bracket]

/-- The unnormalized pushed material frame in current Cartesian coordinates. -/
def eigenFrame (d : Vec 3) (U : V → Mat) (i : Fin 3) (y : V) (a : Fin 3) :=
  U y a i * Real.sqrt (d i)

def inverseCoord (c : Chart) (y : V) : V := (c.inverse ⟨y⟩).coords

private lemma inverseJac (c : Chart) {y : V} (hy : y ∈ c.target) :
    jac (inverseCoord c) y * gradient c.place (inverseCoord c y) = 1 := by
  let χ := fun x : V => (c.place ⟨x⟩).coords
  let ψ := inverseCoord c
  have hf : DifferentiableAt ℝ χ (ψ y) :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds (c.inverseMapsTo y hy))).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ ψ y := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by simp)
  have eq : χ ∘ ψ =ᶠ[𝓝 y] id :=
    Filter.mem_of_superset (c.openTarget.mem_nhds hy) (fun z hz => congrArg Current.coords (c.rightInv z hz))
  apply mul_eq_one_comm.mp
  change jac χ (ψ y) * jac ψ y = 1
  rw [← jac_comp χ ψ y hf hg]
  ext a i
  simp [jac,eq.fderiv_eq,basisVector,Matrix.one_apply,eq_comm]

private lemma gram_matrix (M : Mat) (d : Vec 3) (eq : M.transpose*M = diagonal d) :
    gram (fun i a => M a i) d := by
  intro i j
  simpa [mul_apply,diagonal_apply] using congrArg (fun K : Mat => K i j) eq

/-- For a true smooth inverse chart the two developments of the current
frame have Gram matrices I and diag(d), respectively. -/
theorem chart_grams (c : Chart) (d : Vec 3) (hd : ∀ i, 0 < d i) (U : V → Mat)
    {y : V} (hy : y ∈ c.target) (ort : (U y).transpose * U y = 1)
    (spec : spatialB c y = BlockStress.conjugate (U y) (diagonal d)) :
    gram (fun i a => eigenFrame d U i y a) d ∧
    gram (fun i a => velocity (eigenFrame d U) (fun b z => inverseCoord c z b) i a y) (fun _ => 1) := by
  let D : Mat := diagonal (fun i => Real.sqrt (d i))
  let M := U y * D
  let A := jac (inverseCoord c) y
  let F := gradient c.place (inverseCoord c y)
  have col (i a) : M a i = eigenFrame d U i y a := by simp [M,D,Matrix.mul_diagonal,eigenFrame]
  have dt : D.transpose = D := diagonal_transpose _
  have sq : D*D = diagonal d := by
    rw [show D*D=diagonal (fun i => Real.sqrt (d i)*Real.sqrt (d i)) from diagonal_mul_diagonal _ _]
    exact congrArg (fun v : Vec 3 => diagonal v) (funext fun i => Real.mul_self_sqrt (hd i).le)
  have metric : M.transpose * M = diagonal d := by
    rw [show M.transpose = D*(U y).transpose by rw [show M = _ from rfl,transpose_mul,dt]]
    change _ * (U y * D) = _
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (U y).transpose,ort,one_mul,sq]
  have gramB : M*M.transpose = F*F.transpose := by
    change _ = spatialB c y
    rw [spec]
    simp only [M,transpose_mul,dt,BlockStress.conjugate]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc D,sq,Matrix.mul_assoc]
  have af : A*F=1 := inverseJac c hy
  have inv : (A*M)*(A*M).transpose = 1 := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc M,gramB,← Matrix.mul_assoc A,
      ← Matrix.mul_assoc,af,one_mul,← transpose_mul,af,transpose_one]
  have dg := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by simp)
  have src (i b) : (A*M) b i = velocity (eigenFrame d U) (fun l z => inverseCoord c z l) i b y := by
    change A.mulVec (fun j => M j i) b = _
    simp_rw [col]
    rw [show A = jac (inverseCoord c) y from rfl,mat_action]
    have eq := ((ContinuousLinearMap.proj b : V →L[ℝ] ℝ).hasFDerivAt.comp y dg.hasFDerivAt).fderiv
    exact (congrArg (fun L : V →L[ℝ] ℝ => L (eigenFrame d U i y)) eq).symm
  refine ⟨?_,?_⟩
  · simpa only [col] using gram_matrix M d metric
  · have g := gram_matrix (A*M) (fun _ => 1) (by simpa using mul_eq_one_comm.mp inv)
    simpa only [src] using g

end
end Ericksen.Frame
