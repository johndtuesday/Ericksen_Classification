import Ericksen.PairedLeafEvolution
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- Positive lapse-normalized time column of a Euclidean development,
with both horizontal shift components removed. -/
def developedLeafNormal (f : V → V) (P Q : V → ℝ) (lapse : ℝ) (z : V) : V :=
  lapse⁻¹ • (pd 0 f z-P z • pd 1 f z-Q z • pd 2 f z)

/-- Second fundamental form in the positive-normal convention of D.1,
measured using actual first and second derivatives of the placement. -/
def developedLeafShape (f : V → V) (P Q : V → ℝ) (lapse : ℝ) (z : V) (i j : Fin 2) : ℝ :=
  -dot (pd i.succ (pd j.succ f) z) (developedLeafNormal f P Q lapse z)

/-- The corrected time column is a unit normal orthogonal to both
horizontal coordinate columns of the actual immersion. -/
theorem developed_leaf_unit_normal {f : V → V} {u v P Q : V → ℝ} {w : V} {z : V}
    (h0 : 0<w 0)
    (met : ∀ S T,Tilt.derivativeMetric f z S T=fullLeafMetric u v P Q w z S T) :
    let n:=developedLeafNormal f P Q (Real.sqrt (w 0)*Real.exp (u z)) z
    dot n n=1 ∧ dot n (pd 1 f z)=0 ∧ dot n (pd 2 f z)=0 := by
  let H : V:=basisVector 0-P z • basisVector 1-Q z • basisVector 2
  have act : fderiv ℝ f z H=pd 0 f z-P z • pd 1 f z-Q z • pd 2 f z := by simp [H,pd]
  have hm : H 1+P z*H 0=0 ∧ H 2+Q z*H 0=0 ∧ H 0=1 := by simp [H,basisVector]
  have ht:=met H H
  have hx:=met H (basisVector 1)
  have hy:=met H (basisVector 2)
  simp only [Tilt.derivativeMetric,fullLeafMetric,hm.1,hm.2.1,hm.2.2,one_mul,mul_one,mul_zero,zero_mul,add_zero] at ht hx hy
  have nz:=mul_ne_zero (Real.sqrt_pos.mpr h0).ne' (Real.exp_ne_zero (u z))
  have sq : (Real.sqrt (w 0))^2=w 0:=Real.sq_sqrt h0.le
  dsimp only [developedLeafNormal]
  rw [←act]
  change dotProduct _ _=1 ∧ dotProduct _ _=0 ∧ dotProduct _ _=0
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
  change dotProduct _ _=_ at ht
  rw [ht]
  simp only [pd]
  change dotProduct _ _=_ at hx hy
  rw [hx,hy]
  have ha : H 1+P z=0 := by simp [H,basisVector]
  have hb : H 2+Q z=0 := by simp [H,basisVector]
  simp [basisVector,ha,hb];rw [two_mul,Real.exp_add];field_simp [nz];linear_combination -((Real.exp (u z))^2)*sq

/-- Reading the first-kind metric rows against the corrected time
column gives all three entries of the physical shape tensor. -/
theorem developed_leaf_shape_rows {f : V → V} {u v P Q : V → ℝ} {w : V} {z : V}
    (sf : ContDiffAt ℝ ∞ f z) (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z)
    (sp : ContDiffAt ℝ 2 P z) (sq : ContDiffAt ℝ 2 Q z) (px : pd 1 P z=0) (qy : pd 2 Q z=0)
    (met : ∀ᶠ y in 𝓝 z,∀ S T,Tilt.derivativeMetric f y S T=fullLeafMetric u v P Q w y S T) (n : ℝ) (nz : n≠0) :
    let C:=w 1*Real.exp (-(2*u z+2*v z))
    let B:=w 2*Real.exp (2*v z)
    let K:=developedLeafShape f P Q n z
    n*K 0 0=C*(-leafDrift P Q u z-leafDrift P Q v z) ∧
      n*K 1 1=B*leafDrift P Q v z ∧
      2*n*K 0 1= -(C*pd 2 P z+B*pd 1 Q z) := by
  let jet:=pairedShearJet (w 0*Real.exp (2*u z)) (w 1*Real.exp (-(2*u z+2*v z))) (w 2*Real.exp (2*v z))
    (leafJet u z) (leafJet v z) (leafJet P z) (leafJet Q z)
  have first (i j k : Fin 3) : 2*dot (pd i (pd j f) z) (pd k f z)=leafFirstKind jet i j k := by
    have entry (m n : Fin 3) : leafJet (metricEntry f m n) z=jet m n :=
      (leaf_jet_congr (met.mono fun _ h=>h (basisVector m) (basisVector n))).trans (paired_metric_two_jet su sv sp sq w m n)
    rw [metric_first_kind sf];unfold leafFirstKind
    rw [←entry j k,←entry i k,←entry i j];rfl
  have shape (i j : Fin 2) :
      2*n*developedLeafShape f P Q n z i j= -leafFirstKind jet i.succ j.succ 0+
      P z*leafFirstKind jet i.succ j.succ 1+Q z*leafFirstKind jet i.succ j.succ 2 := by
    rw [←first,←first,←first]
    simp only [developedLeafShape,developedLeafNormal,dot,Fin.sum_univ_three,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    field_simp [nz];ring
  have xx:=shape 0 0
  have yy:=shape 1 1
  have xy:=shape 0 1
  simp [jet,leafFirstKind,pairedShearJet,LeafJet.plus,LeafJet.times,LeafJet.const,LeafJet.scale,LeafJet.exponential,
    leafJet,px,qy] at xx yy xy
  simp only [neg_add_rev] at *
  dsimp only [leafDrift]
  refine ⟨?_,?_,?_⟩
  · linear_combination xx/2
  · linear_combination yy/2
  · linear_combination xy

end
end Ericksen.OneTwist
