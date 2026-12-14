import Ericksen.CylinderPrincipalRuler
import Ericksen.ExteriorPrincipalLines

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility ScrewExterior MvPolynomial

/-- At any simple spectral tensor the manuscript's interpolation polynomial
selects the indicated column projector, including in the rotating cylindrical ruler. -/
theorem spectral_filter (d : V) (inj : Function.Injective d) (Q : Mat) (unit : Q.transpose*Q=1) (i : Fin 3) :
    principalProjector d (BlockStress.conjugate Q (diagonal d)) i =
      BlockStress.conjugate Q (diagonal (basisVector i)) := by
  let j := Spectrum.nextIndex i
  let k := Spectrum.lastIndex i
  let L := (d i-d j)*(d i-d k)
  have nz : L≠0 := mul_ne_zero (sub_ne_zero.mpr (inj.ne (by fin_cases i <;> decide : i≠j)))
    (sub_ne_zero.mpr (inj.ne (by fin_cases i <;> decide : i≠k)))
  have adj : (diagonal d).adjugate=diagonal (fun n => d (Spectrum.nextIndex n)*d (Spectrum.lastIndex n)) := by
    rw [adjugate_fin_three]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [Spectrum.nextIndex,Spectrum.lastIndex,diagonal_apply,mul_comm]
  have select : (d i/L) • diagonal d+(1/L) • (diagonal d).adjugate+
      (-(d i*(d j+d k))/L) • (1:Mat)=diagonal (basisVector i) := by
    rw [adj]; ext m n
    by_cases eq : m=n
    · subst n
      simp only [smul_apply,add_apply,diagonal_apply_eq,one_apply_eq,smul_eq_mul,mul_one]
      field_simp [nz]
      fin_cases i <;> fin_cases m <;> simp +decide [basisVector,L,j,k,Spectrum.nextIndex,Spectrum.lastIndex] <;> ring
    · simp [diagonal_apply,one_apply,eq]
  rw [←select,principalProjector,BlockStress.adjugate_conj _ _ unit]
  simp [BlockStress.conjugate,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    mul_eq_one_comm.mpr unit,L,j,k]

/-- For an anchor v the projected vector is its signed component times the
chosen principal column. -/
theorem filtered_anchor (d : V) (inj : Function.Injective d) (Q : Mat) (unit : Q.transpose*Q=1)
    (i : Fin 3) (v : V) :
    (principalProjector d (BlockStress.conjugate Q (diagonal d)) i).mulVec v =
      dotProduct (Q.transpose i) v • Q.transpose i := by
  rw [spectral_filter d inj Q unit i]
  ext a
  simp [BlockStress.conjugate,mulVec,Matrix.mul_apply,dotProduct,diagonal_apply,basisVector,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,mul_comm,mul_left_comm]

/-- Normalize the projected anchor using its own quadratic reading. This
chooses the local principal sign agreeing with the marked column. -/
def recoverColumn (d : V) (C : Mat) (i : Fin 3) (v : V) : V :=
  let w := (principalProjector d C i).mulVec v
  (Real.sqrt (dotProduct v w))⁻¹ • w

/-- The recovered principal column has the prescribed sign on its open hemisphere. -/
theorem recover_on_hemisphere (d : V) (inj : Function.Injective d) (Q : Mat) (unit : Q.transpose*Q=1)
    (i : Fin 3) (v : V) (hemi : 0<dotProduct (Q.transpose i) v) :
    recoverColumn d (BlockStress.conjugate Q (diagonal d)) i v=Q.transpose i := by
  rw [recoverColumn,filtered_anchor d inj Q unit]
  rw [dotProduct_smul,dotProduct_comm v,smul_eq_mul,←sq,Real.sqrt_sq hemi.le,smul_smul,inv_mul_cancel₀ hemi.ne',one_smul]

/-- The column decoder is analytic in the Cartesian tensor wherever its
quadratic anchor reading is positive, regardless of nearby multiplicities. -/
theorem recover_column_analytic (d : V) (i : Fin 3) (v : V) (C : Mat)
    (positive : 0<dotProduct v ((principalProjector d C i).mulVec v)) :
    AnalyticAt ℝ (fun M : Fin 3 → V => recoverColumn d M i v) C := by
  have entry (a b : Fin 3) : AnalyticAt ℝ (fun M : Fin 3 → V => M a b) C :=
    ((ContinuousLinearMap.proj b : V →L[ℝ] ℝ).analyticAt _).comp ((ContinuousLinearMap.proj a : (Fin 3 → V) →L[ℝ] V).analyticAt _)
  have adj (a b : Fin 3) : AnalyticAt ℝ (fun M : Fin 3 → V => Matrix.adjugate M a b) C := by
    simp_rw [adjugate_fin_three]; fin_cases a <;> fin_cases b <;>
      first | exact ((entry _ _).mul (entry _ _)).sub ((entry _ _).mul (entry _ _))
            | exact ((entry _ _).mul (entry _ _)).neg.add ((entry _ _).mul (entry _ _))
  have pr (a b : Fin 3) : AnalyticAt ℝ (fun M : Fin 3 → V => principalProjector d M i a b) C :=
    ((analyticAt_const.mul (entry a b)).add (analyticAt_const.mul (adj a b))).add analyticAt_const
  have vec (a : Fin 3) : AnalyticAt ℝ (fun M : Fin 3 → V => (principalProjector d M i).mulVec v a) C :=
    Finset.univ.analyticAt_sum (fun j _ => (pr a j).mul analyticAt_const)
  have quad : AnalyticAt ℝ (fun M : Fin 3 → V => dotProduct v ((principalProjector d M i).mulVec v)) C :=
    Finset.univ.analyticAt_sum (fun j _ => analyticAt_const.mul (vec j))
  apply AnalyticAt.pi; intro j
  exact ((positive_sqrt_analytic quad positive).inv (Real.sqrt_pos.mpr positive).ne').mul (vec j)

/-- The relative tensor value reconstructs all three normalized orbit velocity
components in the marked spectral sign chart. -/
theorem recovered_velocity {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (i : Fin 3) (v : V)
    (hemi : 0<dotProduct ((directionMatrix G x).transpose i) v) :
    Real.sqrt G * recoverColumn d (fun a b => stateStrain d G a b x) i v 1=x (.inr i) := by
  have unit := physical_direction_matrix pos inj mem
  rw [strain_factor,recover_on_hemisphere d inj _ unit i v hemi]
  obtain ⟨f,s,t,r,hr,ss,_,sg,_,_,_,_,_,_,_,rfl⟩ := mem
  have pg : 0<G := sg ▸ lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => mul_self_nonneg (s.spin j)))
    (fun eq => ss (dotProduct_self_eq_zero.mp eq.symm))
  change Real.sqrt G*eval (normMark f t r) (basisPoly G 1 i)=_
  simp [basisPoly,normMark,(Real.sqrt_pos.mpr pg).ne',←mul_assoc]

end
end Ericksen.Plane.CylinderModes
