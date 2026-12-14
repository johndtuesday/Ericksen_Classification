import Ericksen.CompleteSpectralFrame
import Ericksen.MeasuredDoubleDirector

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- In any orthonormal frame beginning with the axial director, the
axial tensor has the two stated principal values. -/
theorem axial_tensor_diagonal {Q : Mat} (ort : Q.transpose*Q=1) (a e : ℝ) :
    BlockStress.conjugate Q (axialTensor a (e-a) (Q 0))=diagonal ![e,a,a] := by
  have basis := frame_dyad_sum Q (fun _=>1)
  simp [BlockStress.conjugate,diagonal_one,ort,Fin.sum_univ_three] at basis
  have form : axialTensor a (e-a) (Q 0)= BlockStress.conjugate Q.transpose (diagonal ![e,a,a]) := by
    rw [axial_tensor_split,frame_dyad_sum]
    rw [basis]
    simp [Fin.sum_univ_three,Matrix.cons_val_two,smul_add,sub_smul]
    abel
  rw [form]; simp only [BlockStress.conjugate,transpose_transpose,Matrix.mul_assoc]
  have ot:=mul_eq_one_comm.mp ort
  rw [←Matrix.mul_assoc Q Q.transpose,ot,one_mul,mul_one]

/-- An eigenvector with the repeated eigenvalue of an axial tensor is
tangent to its simple director. The eigenvalue gap is the only divisor. -/
theorem repeated_vector_tangent {m e : ℝ} {n v : V} (gap : e≠m) (unit : dot n n=1)
    (eig : (axialTensor m (e-m) n).mulVec v=m • v) : dot n v=0 := by
  rw [axial_tensor_split,add_mulVec,smul_mulVec_assoc,smul_mulVec_assoc,one_mulVec,line_projector_column,smul_smul] at eig
  have h : ((e-m)*dot n v) • n=0 := add_right_inj (m • v) |>.mp (eig.trans (add_zero _).symm)
  have nz : n≠0 := fun eq=>by rw [eq] at unit; simp [dot] at unit
  exact (mul_eq_zero.mp ((smul_eq_zero.mp h).resolve_right nz)).resolve_left (sub_ne_zero.mpr gap)

/-- Construct smooth rank-one projectors for the normal-simple,
tangential-double branch. The arbitrary tangent basis has no effect on
the reconstructed physical strain or inverse ruler. -/
theorem double_tangent_projectors {c : Chart} {z : V} {m : V→ℝ} {n : V→V}
    (sn : ContDiffAt ℝ ∞ n z) (law : ∀ᶠ y in 𝓝 z,dot (n y) (n y)=1 ∧
      spatialB c y=axialTensor (m y) ((m y)⁻¹^2-m y) (n y)) :
    ∃ P : Fin 3→V→Mat, (∀ i j k,ContDiffAt ℝ ∞ (fun y=>P i y j k) z) ∧
      ∀ᶠ y in 𝓝 z,∃ Q : Mat,Q.transpose*Q=1 ∧
        BlockStress.conjugate Q (spatialB c y)=diagonal ![(m y)⁻¹^2,m y,m y] ∧ ∀ i,P i y=axialTensor 0 1 (Q i) := by
  obtain ⟨b,last,sm,fr⟩:=complete_unit_spectral_frame sn (law.mono fun _ h=>h.1)
  let σ:=Equiv.swap (0:Fin 3) 2
  let Q:=fun (y : V) (i : Fin 3)=>b (σ i) y
  have zero (y : V) : Q y 0=n y := by simp [Q,σ,last]
  let P:=fun i y=>axialTensor 0 1 (Q y i)
  refine ⟨P,?_,?_⟩
  · intro i j k
    have a:=contDiffAt_pi.mp (sm (σ i)) j
    have b':=contDiffAt_pi.mp (sm (σ i)) k
    simpa [P,Q,axialTensor] using a.mul b'
  filter_upwards [law,fr] with y h gram'
  have gramQ : gram (Q y) (fun _=>1) := by
    intro i j; simpa [Q,σ.injective.eq_iff] using gram' (σ i) (σ j)
  have orth:=mul_eq_one_comm.mp ((CylinderModes.gram_unit_matrix _).mp gramQ)
  refine ⟨Q y,orth,?_,fun _=>rfl⟩
  rw [h.2,←zero y]
  exact axial_tensor_diagonal orth _ _

end
end Ericksen.Variable
