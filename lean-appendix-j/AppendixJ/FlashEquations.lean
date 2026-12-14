import AppendixJ.FlashVelocity
import AppendixJ.FlashResidual

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

variable {s u : ℝ} {a : ℂ} (b : Place s u a)
include b

theorem lower_eq :
    Expr.realize a ∘ lowerPart =
      lower (labelRatio (ascending s u)) (forceAt (ascending s u) bx qx) tx := by
  funext j
  simp only [Function.comp_apply,lowerPart,Expr.realize,negOne_read,neg_one_smul,fromSymbol b,
    middle_eq b,sub_eq_add_neg,lower,curlRows,symbolCurl]
  have e := congrFun (force_eq b) (lowerIndex j)
  simp only [Function.comp_apply] at e
  rw [e]
  rfl

theorem tests_eq :
    Expr.realize a ∘ tests = rows (ascending s u) := by
  rw [tests,map_join,lower_eq b]
  refine congrArg (Fin.append _) ?_
  funext i
  rw [Function.comp_apply,Expr.realize,fromResidual b,crossed b]
  simp only [upper_eq b]

theorem initial_eq : Expr.realize a ∘ initial = seeds (ascending s u) := by
  exact congrArg (· ∘ seedIndex) (tests_eq b)

theorem comm_eq : Expr.realize a ∘ comm = commutators (ascending s u) := by
  funext n
  let z := (finProdFinEquiv (m := 3) (n := 2)).symm n
  have fe (i j) := congrFun (last_eq b i) j
  have ce := congrFun (cross_eq (a:=a) finalField z.1) z.2
  simp only [last_eq b] at ce
  simp only [Function.comp_apply] at ce fe
  change (Expr.save (.sub (.sub (spatialStep (left z.1) (finalField (right z.1) z.2))
    (spatialStep (right z.1) (finalField (left z.1) z.2))) (cross finalField z.1 z.2))).realize a =
    defect (ascending s u) (left z.1) (right z.1) (tx z.2)
  simp only [Expr.realize,negOne_read,neg_one_smul,ce,step_eq b,fe,transport,
    defect,Normal.dir_t,sub_eq_add_neg]

theorem derived_eq {n : ℕ} (v : Fin n → Expr) :
    Expr.realize a ∘ derived v = derivatives (ascending s u) (Expr.realize a ∘ v) := by
  funext i
  simp only [Function.comp_apply,derived,derivatives,step_eq b]

theorem next_eq : Expr.realize a ∘ nextRows = added (ascending s u) := by
  rw [nextRows,map_join,comm_eq b,derived_eq b,initial_eq b]; rfl
theorem short_eq : Expr.realize a ∘ short = firstList (ascending s u) := by
  rw [short,map_join,initial_eq b,next_eq b]; rfl

/-- All 700 identities in the ambient polynomial ring, before cuts. -/
theorem equation_eq : Expr.realize a ∘ equation = ambient (ascending s u) := by
  rw [equation,map_join,short_eq b,derived_eq b,next_eq b]; rfl

end
end Ericksen.AppendixJ.Collision
