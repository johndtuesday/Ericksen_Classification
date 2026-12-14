import Ericksen.MixedRotatingColumn
import Ericksen.NonprincipalColumnGerm

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- The Gram matrix measured in the transported Cartesian basis. -/
def axialOrbitMetric (g : Generator 0) (T : V → Mat) (x : V) (t : ℝ) : Mat :=
  (rotationMatrix g t).transpose*T (act g t x)*rotationMatrix g t

/-- The transported Cartesian reading is the orbit Gram with identity initial ruler. -/
theorem axial_metric_reading (g : Generator 0) (T : V → Mat) (x : V) :
    axialOrbitMetric g T x=orbitGramReading g T 1 x := by
  funext t
  rw [orbitGramReading,(orbit_ruler_matrix g 1 (by simp) t).1]
  simp [axialOrbitMetric,BlockStress.conjugate]

/-- At time zero the moving reading is exactly the physical tensor. -/
theorem axial_metric_zero (g : Generator 0) (T : V → Mat) (x : V) :
    axialOrbitMetric g T x 0=T x := by
  have r : rotationMatrix g 0=1:=by ext i j;simp [rotationMatrix,rotation_zero,basisVector,Matrix.one_apply,eq_comm]
  simp [axialOrbitMetric,r,act_zero]

/-- Orthogonal transport preserves symmetry, the two trace readings, and
the determinant of a symmetric physical tensor. -/
theorem axial_metric_invariants (g : Generator 0) (T : V → Mat) (x : V) (t : ℝ)
    (sym : (T (act g t x)).transpose=T (act g t x)) :
    let C:=axialOrbitMetric g T x t;let M:=T (act g t x)
    C.transpose=C ∧ tracePair C=tracePair M ∧ C.det=M.det := by
  intro C M
  let R:=rotationMatrix g t
  have unit : R.transpose.transpose*R.transpose=1:=by
    rw [transpose_transpose];exact mul_eq_one_comm.mp (orthogonal _ _)
  refine ⟨?_,?_,?_⟩
  · change (R.transpose*_ *R).transpose=_
    simp only [transpose_mul,transpose_transpose,sym,Matrix.mul_assoc,C,axialOrbitMetric,R]
  · simpa only [C,axialOrbitMetric,BlockStress.conjugate,transpose_transpose] using
      BlockStress.pair_conj R.transpose M unit
  · simp [C,axialOrbitMetric,det_mul,det_transpose,rotation_det,M]

/-- A nonprincipal fixed column in the transported frame gives constancy of
the entire Gram along a two-sided orbit germ. The varying physical tensor
needs continuity at the mark and constant invariants locally. -/
theorem axial_metric_germ (g : Generator 0) (T : V → Mat) (x u : V)
    (ct : ContinuousAt T x) (np : ¬∃ a : ℝ,(T x).mulVec u=a • u)
    (invs : ∀ᶠ y in 𝓝 x,(T y).transpose=T y ∧ tracePair (T y)=tracePair (T x) ∧ (T y).det=(T x).det)
    (col : ∀ᶠ t in 𝓝 (0:ℝ),(axialOrbitMetric g T x t).mulVec u=(T x).mulVec u) :
    axialOrbitMetric g T x =ᶠ[𝓝 0] fun _=>T x := by
  let C:=axialOrbitMetric g T x
  have eq : C 0=T x:=axial_metric_zero .. 
  have tend : Tendsto (fun t=>act g t x) (𝓝 0) (𝓝 x):=by simpa only [act_zero] using (act_time g 0 x).continuousAt.tendsto
  have cont : ContinuousAt C 0:=by rw [show C=orbitGramReading g T 1 x from axial_metric_reading ..];exact orbit_gram_continuous g T 1 x ct
  rw [←eq] at np ⊢
  apply nonprincipal_arc_constant C u cont np
  filter_upwards [tend.eventually invs,col] with t met c
  obtain ⟨s,tp,de⟩:=axial_metric_invariants g T x t met.1
  exact ⟨s,c.trans (congrArg (fun m : Mat=>m.mulVec u) eq.symm),tp.trans (met.2.1.trans (congrArg tracePair eq.symm)),de.trans (met.2.2.trans (congrArg Matrix.det eq.symm))⟩

/-- Constancy of a transported Cartesian Gram forces the Lie derivative
of the actual pullback metric to vanish. -/
theorem axial_metric_kills {G : V → V} (g : Generator 0) (x : V) (reg : ContDiffAt ℝ 3 G x)
    (fixed : axialOrbitMetric g (pullMetric G) x =ᶠ[𝓝 0] fun _=>(pullMetric G) x) :
    Tilt.kills (Tilt.derivativeMetric G) g.field x := by
  apply orbit_strain_kills g x 1 (by simp) reg
  rw [←axial_metric_reading,axial_metric_zero]
  exact fixed

end
end Ericksen.Plane.Dilation
