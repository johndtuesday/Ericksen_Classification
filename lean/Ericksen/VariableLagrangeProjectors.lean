import Ericksen.PrincipalFrameProjectors

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The Cartesian interpolation projectors remain smooth when their
three distinct principal values vary smoothly with one scalar. -/
theorem variable_projector_entries {c : Chart} {z : V} (hz : z∈c.target) {u : V→ℝ}
    (su : ContDiffAt ℝ ∞ u z) (d : ℝ→V) (sd : ∀ i,ContDiffAt ℝ ∞ (fun t=>d t i) (u z))
    (inj : Function.Injective (d (u z))) (i j k : Fin 3) :
    ContDiffAt ℝ ∞ (fun y=>Spectrum.projector c (d (u y)) i y j k) z := by
  let m:=Spectrum.nextIndex i
  let n:=Spectrum.lastIndex i
  have sm (l : Fin 3) : ContDiffAt ℝ ∞ (fun y=>d (u y) l) z := (sd l).comp _ su
  have gm : i≠m := by fin_cases i <;> decide
  have gn : i≠n := by fin_cases i <;> decide
  have den := ((sm i).sub (sm m)).mul ((sm i).sub (sm n))
  have nz := mul_ne_zero (sub_ne_zero.mpr (inj.ne gm)) (sub_ne_zero.mpr (inj.ne gn))
  obtain ⟨sa,sb⟩ := strain_entries_smooth c z hz j k
  exact ((((sm i).div den nz).mul sa).add ((contDiffAt_const.div den nz).mul sb)).add
    (((((sm i).mul ((sm m).add (sm n))).neg).div den nz).mul contDiffAt_const)

/-- At a physical principal frame the variable interpolation projector
is the Euclidean line projector of its actual row. -/
theorem variable_projector_measured {c : Chart} {y : V} {d : V} (inj : Function.Injective d)
    {Q : Mat} (orth : Q.transpose*Q=1) (diag : BlockStress.conjugate Q (spatialB c y)=diagonal d) (i : Fin 3) :
    Spectrum.projector c d i y=axialTensor 0 1 (Q i) := by
  rw [Spectrum.projector_eq c d inj i y Q.transpose (by simpa using mul_eq_one_comm.mp orth) (restore_frame_diagonal orth diag),
    frame_dyad_sum]
  simp [basisVector,Finset.sum_ite_eq',Finset.sum_ite_eq,ite_smul]

end
end Ericksen.Variable
