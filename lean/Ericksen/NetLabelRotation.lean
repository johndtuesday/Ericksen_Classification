import Ericksen.PhysicalNetZeroPair
import Ericksen.SourceRigidChart

namespace Ericksen.OneTwist
open Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Compatibility Ericksen.OrbitPair
noncomputable section

/-- Column i selects old label σ i. -/
def netLabelMatrix (σ : Equiv.Perm (Fin 3)) : Mat := fun j i => if j=σ i then 1 else 0

/-- The three permuted coordinate columns are orthonormal. -/
theorem net_label_unit (σ : Equiv.Perm (Fin 3)) : (netLabelMatrix σ).transpose * netLabelMatrix σ = 1 := by
  ext i j
  by_cases h : i=j <;> simp [Matrix.mul_apply,netLabelMatrix,Matrix.one_apply,h,Ne.symm]

/-- The uniform orientation correction has square one, for every permutation. -/
theorem net_label_sign_square (σ : Equiv.Perm (Fin 3)) : (netLabelMatrix σ).det*(netLabelMatrix σ).det=1 := by
  simpa [det_mul] using congrArg Matrix.det (net_label_unit σ)

/-- Proper, origin-preserving rigid motion implementing any labeling. -/
def netLabelPose (σ : Equiv.Perm (Fin 3)) : SourcePose where
  Q := (netLabelMatrix σ).det • netLabelMatrix σ
  shift := 0
  unit := by rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,net_label_unit,smul_smul,net_label_sign_square,one_smul]
  proper := by
    rw [det_smul,Fintype.card_fin]
    have h:=net_label_sign_square σ
    calc _ = ((netLabelMatrix σ).det*(netLabelMatrix σ).det)^2 := by ring
         _ = 1 := by rw [h,one_pow]

/-- Right multiplication gives the signed old column with its original physical components. -/
theorem net_label_column (σ : Equiv.Perm (Fin 3)) (A : Mat) (j i : Fin 3) :
    (A*(netLabelPose σ).Q) j i=(netLabelMatrix σ).det*A j (σ i) := by
  simp [netLabelPose,Matrix.mul_apply,netLabelMatrix,Matrix.smul_apply,mul_ite,mul_comm]

/-- In old coordinate σ i the rotated tangent has component ε xᵢ. -/
theorem net_label_component (σ : Equiv.Perm (Fin 3)) (x : V) (i : Fin 3) :
    (netLabelPose σ).Q.mulVec x (σ i)=(netLabelMatrix σ).det*x i := by
  simp [netLabelPose,Matrix.mulVec,dotProduct,netLabelMatrix,Matrix.smul_apply,ite_mul,mul_ite]

/-- The relabeling acts on the coordinate basis with the same sign as on the eigenframe. -/
theorem net_label_basis (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (netLabelPose σ).Q.mulVec (basisVector i)=(netLabelMatrix σ).det • basisVector (σ i) := by
  ext j
  obtain ⟨k,rfl⟩:=σ.surjective j
  simp [net_label_component,basisVector]

/-- Relabeling diagonal entries and their eigenvectors together preserves the spatial tensor. -/
theorem net_label_spectrum (σ : Equiv.Perm (Fin 3)) (d : V) :
    (netLabelPose σ).Q * diagonal (d ∘ σ) * (netLabelPose σ).Q.transpose=diagonal d := by
  have h : (netLabelPose σ).Q * diagonal (d ∘ σ)=diagonal d * (netLabelPose σ).Q := by
    ext j i
    simp only [mul_diagonal,diagonal_mul,Function.comp_apply]
    by_cases e : j=σ i
    · rw [e,mul_comm]
    · simp [netLabelPose,netLabelMatrix,e]
  rw [h,Matrix.mul_assoc,mul_eq_one_comm.mp (netLabelPose σ).unit,mul_one]
end
end Ericksen.OneTwist
