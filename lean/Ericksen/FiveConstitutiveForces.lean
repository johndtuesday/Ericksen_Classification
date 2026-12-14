import Ericksen.EnergyPlaneJet
import Ericksen.FiniteAnalyticChart

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The five signed vector channels of equation (9.2). The second and
fifth include the signs multiplying the inverse-strain contributions. -/
def fiveForceFields (T S : V→Mat) (I : V→Pair) : Fin 5→V→V :=
  let u:=invariantGradient (fun y=>I y 0)
  let v:=invariantGradient (fun y=>I y 1)
  ![divergence T,fun y=> -divergence S y,fun y=>(T y).mulVec (u y),
    fun y=>(T y).mulVec (v y)-(S y).mulVec (u y),fun y=> -(S y).mulVec (v y)]

/-- Half elastic stress in the two constitutive arguments. The signed
coefficient of the second tensor matches the manuscript. -/
def constitutiveHalfStress (T S : V→Mat) (I : V→Pair) (W : Pair→ℝ) (y : V) : Mat :=
  energyPartial 0 W (I y) • T y + (-(energyPartial 1 W (I y))) • S y

/-- Equation (9.2) before taking curl. Only first derivatives of the
tensor fields and invariants and second derivatives of the energy are
required at the specified point. -/
theorem five_force_expansion {T S : V→Mat} {I : V→Pair} {W : Pair→ℝ} {y : V}
    (dt : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) y)
    (ds : ∀ i j,DifferentiableAt ℝ (fun z=>S z i j) y)
    (di : DifferentiableAt ℝ I y) (sw : ContDiffAt ℝ 2 W (I y)) :
    divergence (constitutiveHalfStress T S I W) y =
      ∑ k : Fin 5,nineEnergyJet W (k.castLE (by decide)) (I y) • fiveForceFields T S I k y := by
  let a:=energyPartial 0 W ∘ I
  let b:=energyPartial 1 W ∘ I
  have d (i : Fin 2) := (energy_partial_regular (n:=1) sw i).differentiableAt le_rfl
  have db : DifferentiableAt ℝ b y := (d 1).comp y di
  have neg : invariantGradient (fun z=> -b z) y= -invariantGradient b y := by
    ext j; change fderiv ℝ (-b) y (basisVector j)=_;rw [show fderiv ℝ (-b) y= -fderiv ℝ b y from fderiv_neg];rfl
  have h:=two_weight_divergence (a:=a) (b:=fun z=> -b z) ((d 0).comp y di) db.neg dt ds
  change divergence (fun z=>a z • T z+-b z • S z) y=_
  rw [h,neg,strain_pair_chain (d 0) di,strain_pair_chain (d 1) di,energy_partials_commute sw 0 1]
  ext i
  simp [a,b,nineEnergyJet,fiveForceFields,Fin.sum_univ_succ,Matrix.mulVec,dotProduct,Finset.mul_sum,
    Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib,Pi.smul_apply,smul_eq_mul,mul_add,sub_mul,mul_sub]
  ring

/-- C² tensor components and invariants make all five force fields
continuously differentiable at the mark. -/
theorem five_force_fields_one {T S : V→Mat} {I : V→Pair} {y : V}
    (t : ∀ i j,ContDiffAt ℝ 2 (fun z=>T z i j) y)
    (s : ∀ i j,ContDiffAt ℝ 2 (fun z=>S z i j) y) (di : ContDiffAt ℝ 2 I y) (k : Fin 5) :
    ContDiffAt ℝ 1 (fiveForceFields T S I k) y := by
  have div {A : V→Mat} (a : ∀ i j,ContDiffAt ℝ 2 (fun z=>A z i j) y) : ContDiffAt ℝ 1 (divergence A) y :=
    contDiffAt_pi.mpr fun i=>ContDiffAt.sum (s:=Finset.univ) fun j _=>((a i j).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const
  have prod {A : V→Mat} (a : ∀ i j,ContDiffAt ℝ 2 (fun z=>A z i j) y) (q : Fin 2) :
      ContDiffAt ℝ 1 (fun z=>(A z).mulVec (invariantGradient (fun u=>I u q) z)) y :=
    contDiffAt_pi.mpr fun i=>ContDiffAt.sum (s:=Finset.univ) fun j _=>((a i j).of_le (by decide)).mul
      (((contDiffAt_pi.mp di q).fderiv_right (m:=1) (by decide)).clm_apply (contDiffAt_const (c:=basisVector j)))
  fin_cases k
  · exact div t
  · exact (div s).neg
  · exact prod t 0
  · exact (prod t 1).sub (prod s 0)
  · exact (prod s 1).neg

end
end Ericksen.Variable
