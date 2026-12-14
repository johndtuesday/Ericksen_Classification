import Ericksen.DoubleSpectrumRecovery
import Ericksen.SimplePhysicalSpectralAssembly

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

open Ericksen.Repeated

/-- The axial tensor written as the sum of its isotropic part and
its rank-one director increment. -/
theorem axial_tensor_split (a b : ℝ) (n : V) : axialTensor a b n=a • (1:Mat)+b • axialTensor 0 1 n := by
  ext i j; by_cases h : i=j <;> simp [axialTensor,Matrix.one_apply,h] <;> ring

/-- A variable double spectrum supplies a smooth simple director and
the actual axial strain, using the normalized affine projector at the
original mark. Both eigenvalues may vary. -/
theorem measured_double_director {c : Chart} {z : V} (hz : z∈c.target) {m : V→ℝ}
    (sm : ContDiffAt ℝ ∞ m z) (pos : 0<m z) (sep : m z≠(m z)⁻¹^2)
    (law : ∀ᶠ y in 𝓝 z,∃ Q : Mat,Q.transpose*Q=1 ∧
      BlockStress.conjugate Q (spatialB c y)=diagonal ![m y,m y,(m y)⁻¹^2]) :
    ∃ n : V→V,ContDiffAt ℝ ∞ n z ∧ ∀ᶠ y in 𝓝 z, dot (n y) (n y)=1 ∧
      spatialB c y=axialTensor (m y) ((m y)⁻¹^2-m y) (n y) := by
  let e:=fun y=>(m y)⁻¹^2
  let P:=fun y=>simpleLineProjector (m y) (e y) (spatialB c y)
  have se : ContDiffAt ℝ ∞ e z := (sm.inv pos.ne').pow 2
  have gap:=sub_ne_zero.mpr sep.symm
  have near := (se.sub sm).continuousAt.eventually_ne gap
  have reg (i j : Fin 3) : ContDiffAt ℝ ∞ (fun y=>P y i j) z :=
    (((se.sub sm).inv gap).mul (strain_entries_smooth c z hz i j).1).add
      (((((se.sub sm).inv gap).neg).mul sm).mul contDiffAt_const)
  obtain ⟨n,sn,unit⟩:=smooth_line_projector_section reg (by
    filter_upwards [law,near] with y ⟨Q,oq,d⟩ hg
    have h:=restore_frame_diagonal oq d
    refine ⟨Q 2,(principal_frame_row oq d 2).1,?_⟩
    change simpleLineProjector (m y) (e y) (spatialB c y)=_
    rw [h, simple_projector_dyad (sub_ne_zero.mp hg).symm (by simpa using mul_eq_one_comm.mp oq)]
    ext i j; simp [axialTensor,vecMulVec])
  refine ⟨n,sn,?_⟩
  filter_upwards [unit,near] with y h gap'
  refine ⟨h.1,?_⟩
  rw [axial_tensor_split,←h.2]
  exact reconstruct_line_strain _ _ (sub_ne_zero.mp gap').symm _

/-- Each eigenvalue read against a nonzero strain eigenvector belongs to
the actual diagonal spectrum. -/
theorem eigenvalue_in_principal_frame {B Q : Mat} {d : V} {n : V} {a : ℝ}
    (orth : Q.transpose*Q=1) (diag : BlockStress.conjugate Q B=diagonal d)
    (nv : n≠0) (eig : B.mulVec n=a • n) : ∃ i,d i=a := by
  have non : Q.mulVec n≠0 := by
    intro eq; apply nv; have h:=congrArg Q.transpose.mulVec eq
    simpa only [mulVec_mulVec,orth,one_mulVec,mulVec_zero] using h
  obtain ⟨i,ni⟩ : ∃ i,Q.mulVec n i≠0 := by by_contra! h;exact non (funext h)
  have row : (diagonal d).mulVec (Q.mulVec n)=a • Q.mulVec n := by
    rw [←diag,mulVec_mulVec]; simp only [BlockStress.conjugate,Matrix.mul_assoc,orth,mul_one]
    rw [←mulVec_mulVec,eig,mulVec_smul]
  refine ⟨i,mul_right_cancel₀ ni ?_⟩
  simpa only [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] using congrFun row i

/-- Two separated continuous candidate eigenvalues cannot exchange roles
on the germ of a continuous normal principal reading. -/
theorem separated_normal_choice {a m e : V→ℝ} {z : V}
    (ca : ContinuousAt a z) (cm : ContinuousAt m z) (ce : ContinuousAt e z) (sep : m z≠e z)
    (law : ∀ᶠ y in 𝓝 z, a y=m y ∨ a y=e y) :
    (∀ᶠ y in 𝓝 z, a y=m y) ∨ ∀ᶠ y in 𝓝 z, a y=e y := by
  rcases law.self_of_nhds with hm|he
  · left
    have nz:= (ca.sub ce).eventually_ne (sub_ne_zero.mpr (hm ▸ sep : a z≠e z))
    exact (law.and nz).mono fun _ h=>h.1.resolve_right (sub_ne_zero.mp h.2)
  · right
    have nz:= (ca.sub cm).eventually_ne (sub_ne_zero.mpr (he ▸ sep.symm : a z≠m z))
    exact (law.and nz).mono fun _ h=>h.1.resolve_left (sub_ne_zero.mp h.2)

end
end Ericksen.Variable
