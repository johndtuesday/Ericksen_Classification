import Ericksen.SixPhysicalTrialStresses

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Constant linear combinations of finitely many balanced stress germs
have the corresponding linear combination of pressures. Stress entries
need only be differentiable on a neighborhood of the mark. -/
theorem combine_pressure_germs {n:ℕ} (T:Fin n→V→Mat) (p:Fin n→V→ℝ) (a:Fin n→ℝ) {z:V}
    (reg:∀ᶠ y in 𝓝 z,∀ l i j,DifferentiableAt ℝ (fun x=>T l x i j) y)
    (bal:∀ l,pressureBalances (T l) (p l) z) :
    pressureBalances (fun x=>∑ l,a l • T l x) (fun x=>∑ l,a l*p l x) z := by
  filter_upwards [reg,Filter.eventually_all.mpr bal] with y sm eq
  have ds (l:Fin n):DifferentiableAt ℝ (fun x=>a l*p l x) y:=(eq l).1.const_mul _
  refine ⟨DifferentiableAt.sum (fun l _=>ds l),?_⟩
  intro i
  have entry (j:Fin 3): (fun x=>(∑ l,a l • T l x) i j)=(fun x=>∑ l,a l*T l x i j):=by
    funext x;simp [Matrix.sum_apply]
  have col (j:Fin 3): fderiv ℝ (fun x=>(∑ l,a l • T l x) i j) y (basisVector j)=
      ∑ l,a l*fderiv ℝ (fun x=>T l x i j) y (basisVector j):=by
    rw [entry,fderiv_sum (fun l _=>(sm l i j).const_mul (a l)),ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl;intro l _;rw [fderiv_const_mul (sm l i j)];rfl
  unfold divergence;rw [fderiv_sum (fun l _=>ds l),ContinuousLinearMap.sum_apply]
  simp only [col];rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro l _
  rw [←Finset.mul_sum,fderiv_const_mul (eq l).1]
  exact congrArg (a l * ·) ((eq l).2 i)

/-- Center the two cubic stresses at an arbitrary pair of invariant
values. The five lower-degree coefficients are constants chosen separately
for the real and imaginary stress. -/
def cubicCenterCoefficients (imag:Bool) (s t:ℝ) : Fin 6→ℝ :=
  if imag then ![s*t,(s^2-t^2)/2,-t,-s,0,1]
  else ![(s^2-t^2)/2,-s*t,-s,t,1,0]

/-- The translated cubic half stresses have exactly the real and imaginary
quadratic weights in the centered invariant increments. -/
theorem centered_stress_identity (c:Chart) (z y:V) (imag:Bool) :
    let q:=tracePair (spatialB c z);let b:=tracePair (spatialB c y)
    let u:=b 0-q 0;let v:=b 1-q 1;let B:=spatialB c y
    (∑ l,cubicCenterCoefficients imag (q 0) (q 1) l • elastic c (sixTrialEnergy l) y)=
      if imag then (2*(u*v)) • B-(u^2-v^2) • B.adjugate
      else (u^2-v^2) • B+(2*(u*v)) • B.adjugate := by
  intro q b u v B
  ext i j;cases imag <;>
    simp [Fin.sum_univ_succ,cubicCenterCoefficients,six_physical_trial_stress,sixTrialWeights,u,v,B,b,q,Matrix.add_apply,Matrix.sub_apply] <;> ring

/-- Each centered cubic stress has its own physical pressure germ, formed
from the six original pressures. The centering values are those of the
actual particle at which the equations will be differentiated. -/
theorem centered_cubic_pressure {c:Chart} {z:V} (hz:z∈c.target) (imag:Bool) {p:Fin 6→V→ℝ}
    (bal:∀ i,pressureBalances (elastic c (sixTrialEnergy i)) (p i) z) :
    let q:=tracePair (spatialB c z)
    ∃ P:V→ℝ,pressureBalances (fun y=>
      let b:=tracePair (spatialB c y);let u:=b 0-q 0;let v:=b 1-q 1;let B:=spatialB c y
      if imag then (2*(u*v)) • B-(u^2-v^2) • B.adjugate else (u^2-v^2) • B+(2*(u*v)) • B.adjugate) P z := by
  intro q
  let a:=cubicCenterCoefficients imag (q 0) (q 1)
  have reg:∀ᶠ y in 𝓝 z,∀ l i j,DifferentiableAt ℝ (fun x=>elastic c (sixTrialEnergy l) x i j) y:=by
    filter_upwards [c.openTarget.mem_nhds hz] with y hy l i j
    have I:=tracePair_smooth c y hy
    have dd (k:Fin 2):ContDiffAt ℝ ∞ (fun x=>fderiv ℝ (sixTrialEnergy l) (tracePair (spatialB c x)) (basisVector k)) y:=
      ((((six_trial_smooth l).contDiffAt.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=basisVector k)))).comp y I
    have sa:=strain_entries_smooth c y hy i j
    exact (((contDiffAt_const.mul (dd 0)).mul sa.1).sub ((contDiffAt_const.mul (dd 1)).mul sa.2)).differentiableAt (by simp)
  have combined:=combine_pressure_germs (fun l=>elastic c (sixTrialEnergy l)) p a reg bal
  have eq:=funext fun y=>centered_stress_identity c z y imag
  exact ⟨_,eq ▸ combined⟩
end
end Ericksen.Variable
