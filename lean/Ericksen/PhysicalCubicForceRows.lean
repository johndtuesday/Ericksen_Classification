import Ericksen.CenteredForceSymmetry

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The normalized derivative of a centered cubic elastic force. Its two
matrix arguments encode the real or imaginary trial. -/
def cubicForceRow (s t:V) (B C:Mat) : Mat :=
  vecMulVec s (B.mulVec s)-vecMulVec t (B.mulVec t)+vecMulVec s (C.mulVec t)+vecMulVec t (C.mulVec s)

/-- A pressure for a centered cubic stress forces symmetry of its
first-gradient row. This calculation works in the original Cartesian frame. -/
theorem cubic_force_row_symmetric {u v:V→ℝ} {B C:V→Mat} {z:V}
    (su:ContDiffAt ℝ ∞ u z) (sv:ContDiffAt ℝ ∞ v z) (sb:∀ i j,ContDiffAt ℝ ∞ (fun y=>B y i j) z)
    (sc:∀ i j,ContDiffAt ℝ ∞ (fun y=>C y i j) z) (zero:u z=0 ∧ v z=0) {p:V→ℝ}
    (bal:pressureBalances (fun y=>(u y^2-v y^2) • B y+(2*(u y*v y)) • C y) p z) :
    (cubicForceRow (invariantGradient u z) (invariantGradient v z) (B z) (C z)).transpose=
      cubicForceRow (invariantGradient u z) (invariantGradient v z) (B z) (C z) := by
  let a:Fin 4→V→ℝ:=![u,v,u,u]
  let b:Fin 4→V→ℝ:=![u,v,v,v]
  let M:Fin 4→V→Mat:=![B,fun x=> -B x,C,C]
  have eq: (fun y=>∑ l,(a l y*b l y) • M l y)=(fun y=>(u y^2-v y^2) • B y+(2*(u y*v y)) • C y):=by
    funext y;ext i j;simp [a,b,M,Fin.sum_univ_succ];ring
  have rows:=centered_force_symmetry a b M (fun l=>by fin_cases l <;> first | exact su | exact sv)
    (fun l=>by fin_cases l <;> first | exact su | exact sv) (fun l i j=>by fin_cases l <;> first | exact sb i j | exact sc i j | exact (sb i j).neg)
    (fun l=>by fin_cases l <;> constructor <;> first | exact zero.1 | exact zero.2) (eq.symm ▸ bal)
  ext k i;have sym:=rows i k
  simp [Fin.sum_univ_succ,a,b,M,neg_mulVec] at sym
  simp only [transpose_apply,cubicForceRow,Matrix.add_apply,Matrix.sub_apply,vecMulVec_apply]
  change _=_ at sym
  unfold invariantGradient at *;linear_combination sym/2

/-- Both cubics in Theorem 9.4 give symmetric first-gradient tensors at
the actual particle from its six local trial pressures. The coefficient
fields and all pressure derivatives have been eliminated. -/
theorem physical_centered_cubic_rows {c:Chart} {z:V} (hz:z∈c.target) {p:Fin 6→V→ℝ}
    (bal:∀ i,pressureBalances (elastic c (sixTrialEnergy i)) (p i) z) :
    let B:=spatialB c z;let s:=invariantGradient (fun y=>tracePair (spatialB c y) 0) z
    let t:=invariantGradient (fun y=>tracePair (spatialB c y) 1) z
    (cubicForceRow s t B B.adjugate).transpose=cubicForceRow s t B B.adjugate ∧
      (cubicForceRow s t (-B.adjugate) B).transpose=cubicForceRow s t (-B.adjugate) B := by
  let I:=fun (i:Fin 2) y=>tracePair (spatialB c y) i
  let f (i:Fin 2) (y:V):=I i y-I i z
  have sm (i:Fin 2):ContDiffAt ℝ ∞ (I i) z:=(contDiffAt_pi.mp (tracePair_smooth c z hz)) i
  have df (i:Fin 2):ContDiffAt ℝ ∞ (f i) z:=(sm i).sub contDiffAt_const
  have grad (i:Fin 2):invariantGradient (f i) z=invariantGradient (I i) z:=by
    ext j;change fderiv ℝ (fun y=>I i y-I i z) z (basisVector j)=_
    rw [((sm i).differentiableAt (by simp)).hasFDerivAt.sub_const (I i z) |>.fderiv];rfl
  have zero:f 0 z=0 ∧ f 1 z=0:=⟨sub_self _,sub_self _⟩
  obtain ⟨P,realRow⟩:=centered_cubic_pressure hz false bal
  obtain ⟨H,imagRow⟩:=centered_cubic_pressure hz true bal
  have realEq:=cubic_force_row_symmetric (df 0) (df 1) (fun i j=>(strain_entries_smooth c z hz i j).1) (fun i j=>(strain_entries_smooth c z hz i j).2) zero realRow
  have eq : (fun y=>(f 0 y^2-f 1 y^2) • (-(spatialB c y).adjugate)+(2*(f 0 y*f 1 y)) • spatialB c y)=
    (fun y=>(2*(f 0 y*f 1 y)) • spatialB c y-(f 0 y^2-f 1 y^2) • (spatialB c y).adjugate):=by
    funext y;rw [smul_neg];abel
  have alt:pressureBalances _ H z:=eq.symm ▸ (show pressureBalances (fun y=>(2*(f 0 y*f 1 y)) • spatialB c y-(f 0 y^2-f 1 y^2) • (spatialB c y).adjugate) H z from imagRow)
  have imagEq:=cubic_force_row_symmetric (B:=fun y=> -(spatialB c y).adjugate) (df 0) (df 1) (fun i j=>(strain_entries_smooth c z hz i j).2.neg)
    (fun i j=>(strain_entries_smooth c z hz i j).1) zero alt
  rw [grad,grad] at realEq imagEq
  exact ⟨realEq,imagEq⟩
end
end Ericksen.Variable
