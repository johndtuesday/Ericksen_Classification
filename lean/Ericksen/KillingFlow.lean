import Ericksen.AdaptedOrbit
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace Ericksen.Phase
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

namespace KillingFlow

abbrev H := V × ℝ

/-- The homogeneous-coordinate infinitesimal generator (v,r) ↦ (Ωv+r a,0). -/
def liftGen (g : Generator 0) : H →L[ℝ] H :=
  ((g.rotation.comp (ContinuousLinearMap.fst ℝ V ℝ))+
    (ContinuousLinearMap.snd ℝ V ℝ).smulRight g.translation).prod 0

def evolution (g : Generator 0) (t : ℝ) : H →L[ℝ] H := NormedSpace.exp ℝ (t • liftGen g)
def act (g : Generator 0) (t : ℝ) (v : V) := (evolution g t (v,1)).1
def linearPart (g : Generator 0) (t : ℝ) : V →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ V ℝ).comp ((evolution g t).comp (ContinuousLinearMap.inl ℝ V ℝ))

theorem evolution_zero (g : Generator 0) : evolution g 0=1 := by
  simp [evolution,NormedSpace.exp_zero]

theorem evolution_add (g : Generator 0) (t u : ℝ) :
    evolution g (t+u)=evolution g t * evolution g u := by
  rw [evolution,add_smul,NormedSpace.exp_add_of_commute ((Commute.refl (liftGen g)).smul_left t |>.smul_right u)]
  rfl

private theorem trajectory (g : Generator 0) (t : ℝ) (w : H) :
    HasDerivAt (fun r => evolution g r w) (liftGen g (evolution g t w)) t := by
  exact ((ContinuousLinearMap.apply ℝ H w).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (liftGen g) t))

theorem height (g : Generator 0) (t : ℝ) (w : H) : (evolution g t w).2=w.2 := by
  have d (r) : HasDerivAt (fun u => (evolution g u w).2) 0 r :=
    (ContinuousLinearMap.snd ℝ V ℝ).hasFDerivAt.comp_hasDerivAt r (trajectory g r w)
  simpa [evolution_zero] using is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt) (fun r => (d r).deriv) t 0

theorem act_time (g : Generator 0) (t : ℝ) (v : V) :
    HasDerivAt (fun u => act g u v) (g.field (act g t v)) t := by
  have e := (ContinuousLinearMap.fst ℝ V ℝ).hasFDerivAt.comp_hasDerivAt t (trajectory g t (v,1))
  simpa [act,liftGen,height,Generator.field] using e

theorem rotate_time (g : Generator 0) (t : ℝ) (v : V) :
    HasDerivAt (fun u => linearPart g u v) (g.rotation (linearPart g t v)) t := by
  have e := (ContinuousLinearMap.fst ℝ V ℝ).hasFDerivAt.comp_hasDerivAt t (trajectory g t (v,0))
  simpa [linearPart,liftGen,height] using e

theorem velocity_transport (g : Generator 0) (t : ℝ) (v : V) :
    g.field (act g t v)=linearPart g t (g.field v) := by
  have right := (ContinuousLinearMap.fst ℝ V ℝ).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.apply ℝ H ((v,1) : H)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const (liftGen g) t))
  apply (act_time g t v).unique
  change HasDerivAt (fun r => act g r v) ((evolution g t) (liftGen g (v,1))).1 t at right
  simpa [linearPart,liftGen,Generator.field] using right

theorem act_zero (g : Generator 0) (v : V) : act g 0 v=v := by simp [act,evolution_zero]
theorem rotation_zero (g : Generator 0) (v : V) : linearPart g 0 v=v := by simp [linearPart,evolution_zero]

theorem act_add (g : Generator 0) (t u : ℝ) (v : V) : act g (t+u) v=act g t (act g u v) := by
  have eq : evolution g u (v,1)=(act g u v,1) := Prod.ext rfl (height g u (v,1))
  change (evolution g (t+u) (v,1)).1=_
  rw [evolution_add,ContinuousLinearMap.mul_apply,eq]; rfl

theorem rotation_add (g : Generator 0) (t u : ℝ) (v : V) :
    linearPart g (t+u) v=linearPart g t (linearPart g u v) := by
  have eq : evolution g u (v,0)=(linearPart g u v,0) := Prod.ext rfl (height g u (v,0))
  change (evolution g (t+u) (v,0)).1=_
  rw [evolution_add,ContinuousLinearMap.mul_apply,eq]; rfl

theorem dot_preserved (g : Generator 0) (t : ℝ) (v w : V) :
    dot (linearPart g t v) (linearPart g t w)=dot v w := by
  have d (r) : HasDerivAt (fun u => dot (linearPart g u v) (linearPart g u w)) 0 r := by
    have coord (z : V) (j : Fin 3) := (ContinuousLinearMap.proj (R := ℝ) j : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r (rotate_time g r z)
    have sum := HasDerivAt.sum (u := Finset.univ) (fun j _ => (coord v j).mul (coord w j))
    convert sum using 1
    change 0 = ∑ j, (_*_+_*_)
    simpa only [dot,Finset.sum_add_distrib] using (g.skew (linearPart g r v) (linearPart g r w)).symm
  simpa only [rotation_zero] using is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt) (fun r => (d r).deriv) t 0

def rotationMatrix (g : Generator 0) (t : ℝ) : Mat := fun i j => linearPart g t (basisVector j) i

theorem matrix_action (g : Generator 0) (t : ℝ) (v : V) : (rotationMatrix g t).mulVec v=linearPart g t v := by
  conv_rhs => rw [← Cartesian.basis_sum v,map_sum]
  funext i; simp [mulVec,dotProduct,rotationMatrix,Finset.sum_apply,mul_comm]

theorem orthogonal (g : Generator 0) (t : ℝ) : (rotationMatrix g t).transpose*rotationMatrix g t=1 := by
  ext i j; change dot (linearPart g t (basisVector i)) (linearPart g t (basisVector j))=_
  rw [dot_preserved]; simp [dot,basisVector,Matrix.one_apply,eq_comm]

theorem rotation_det (g : Generator 0) (t : ℝ) : (rotationMatrix g t).det=1 := by
  let Q := rotationMatrix g (t/2)
  have sq : rotationMatrix g t=Q*Q := by
    ext i j
    change linearPart g t (basisVector j) i=_
    conv_lhs => rw [show t=t/2+t/2 by ring,rotation_add,← matrix_action]
    rfl
  have d := congrArg Matrix.det (orthogonal g (t/2))
  rw [sq,det_mul]
  simpa only [det_mul,det_transpose,det_one] using d

theorem smooth (g : Generator 0) (n : ℕ) : ContDiff ℝ n (evolution g) := by
  apply contDiff_iff_contDiffAt.mpr; intro t
  exact (NormedSpace.exp_analytic _).contDiffAt.comp t (contDiffAt_id.smul contDiffAt_const)

end KillingFlow
end
end Ericksen.Phase
