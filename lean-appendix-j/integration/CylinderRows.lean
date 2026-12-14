import AppendixJ.CylinderParameters
import Ericksen.FramePatch

namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Compatibility MvPolynomial

/-- Direction-major array of the 27 bracket derivatives when the scale
at the point is t and the three scale rates are k. -/
def cylinderJet (m : Fin 3) (a b t : ℝ) (s : Fin 27) :=
  t^2 * cylinderRates m a b (unpack (m := 3) (n := 9) s).1 *
    cylinderBrackets m a b (unpack (m := 3) (n := 9) s).2

/-- The six chosen first derivatives are precisely the six q slots of the paper. -/
theorem cylinder_q_selection (m : Fin 3) (a b : ℝ) (j : Fin 6) :
    cylinderRates m a b (unpack (m := 3) (n := 9) (qSlot j)).1 *
      cylinderBrackets m a b (unpack (m := 3) (n := 9) (qSlot j)).2 = cylinderFirst m a b j := by
  fin_cases m <;> fin_cases j <;> first | rfl | change _ * (0 : ℝ) = 0; exact mul_zero _ | change 0 * _ = (0 : ℝ); exact zero_mul _

/-- The derivatives of q in the two distinguished higher slots both vanish. -/
theorem cylinder_tau_selection (m : Fin 3) (a b : ℝ) (j : Fin 2) :
    cylinderRates m a b (unpack (m := 3) (n := 6) (tSlot j)).1 *
      cylinderFirst m a b (unpack (m := 3) (n := 6) (tSlot j)).2 = 0 := by
  fin_cases m <;> fin_cases j <;> first | change _ * (0 : ℝ) = 0; exact mul_zero _ | change 0 * _ = (0 : ℝ); exact zero_mul _

/-- Contracting a bracket with the scale covector gives zero for every pair. -/
theorem cylinder_rate_bracket (m : Fin 3) (a b : ℝ) (p : Fin 3) :
    ∑ j, cylinderBrackets m a b (idx p j) * cylinderRates m a b j = 0 := by
  fin_cases m <;> fin_cases p <;> simp [Fin.sum_univ_three,idx,finProdFinEquiv,cylinderBrackets,cylinderRates] <;> ring

private theorem evalBracket (x : Vec 9) (i j k : Fin 3) :
    eval x (Frame.coeff X i j k) = Frame.coeff x i j k := by
  fin_cases i <;> fin_cases j <;> simp [Frame.coeff]

private theorem evalConnection (x : Vec 9) (w : Vec 3) (i j k : Fin 3) :
    eval x (gamma w X i j k) = gamma w x i j k := by
  simp [gamma,Algebra.smul_def,evalBracket]

private theorem evalPressure (z : Vec 9) (a : Fin 2) (j : Fin 3) :
    eval z (force X a j) = force z a j := by fin_cases a <;> fin_cases j <;> simp [force]

/-- Evaluate the manuscript's 21 ordered right-hand sides before testing a
jet. This keeps the two metric blocks and the two pressure rows in their original order. -/
theorem coframe_rhs_value (d : Vec 3) (x : Vec 9) :
    (fun j => eval x (geometricRhs d j)) =
      orderRows d (fun l => -∑ n, (Frame.coeff x 1 2 n * Frame.coeff x 0 n l +
        Frame.coeff x 2 0 n * Frame.coeff x 1 n l + Frame.coeff x 0 1 n * Frame.coeff x 2 n l))
        (fun w i j k l => -∑ n, (gamma w x j k n * gamma w x i n l -
          gamma w x i k n * gamma w x j n l - Frame.coeff x i j n * gamma w x n k l))
        (fun a i j => ∑ n, Frame.coeff x i j n * force x a n) := by
  funext j
  unfold geometricRhs
  induction j using @Fin.addCases 3 18 with
  | left j => simp [orderRows,evalBracket]
  | right j =>
    induction j using @Fin.addCases 6 12 with
    | left j => obtain ⟨i,h,k,l,eq⟩ : ∃ i h k l, curvatureSlots j = (i,h,k,l) := by
                  obtain ⟨i,h,k,l⟩ := curvatureSlots j; exact ⟨_,_,_,_,rfl⟩
                simp [orderRows,eq,evalConnection,evalBracket]
    | right j =>
      induction j using @Fin.addCases 6 6 with
      | left j => obtain ⟨i,h,k,l,eq⟩ : ∃ i h k l, curvatureSlots j = (i,h,k,l) := by
                    obtain ⟨i,h,k,l⟩ := curvatureSlots j; exact ⟨_,_,_,_,rfl⟩
                  simp [orderRows,eq,evalConnection,evalBracket]
      | right j => simp only [orderRows,Fin.append_right,map_sum,map_mul,evalBracket,evalPressure]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
/-- All original first equations hold on the three two-parameter jets,
at every real scale and every simple spectrum. Both diagonal rulers enter. -/
theorem cylinder_raw_rows (m : Fin 3) (a b t : ℝ) (d : Vec 3) (spec : Spectrum d) :
    principal d (cylinderJet m a b t) =
      fun j => eval (t • cylinderBrackets m a b) (geometricRhs d j) := by
  rw [coframe_rhs_value]
  simp only [principal,cylinderJet,unpack_idx]
  funext j
  induction j using @Fin.addCases 3 18 with
  | left j =>
    simp only [orderRows,Fin.append_left]
    fin_cases m <;> fin_cases j <;>
      simp [Fin.sum_univ_three,Frame.coeff,cylinderBrackets,cylinderRates,idx,finProdFinEquiv,smul_eq_mul]
  | right j =>
    induction j using @Fin.addCases 6 12 with
    | left j =>
      simp only [orderRows,Fin.append_right,Fin.append_left]
      fin_cases m <;> fin_cases j <;>
        simp +decide [curvatureSlots,Fin.sum_univ_three,Frame.coeff,gamma,cylinderBrackets,cylinderRates,
          idx,finProdFinEquiv,smul_eq_mul] <;> ring
    | right j =>
      induction j using @Fin.addCases 6 6 with
      | left j =>
        simp only [orderRows,Fin.append_right,Fin.append_left]
        fin_cases m <;> fin_cases j <;>
          simp +decide [curvatureSlots,Fin.sum_univ_three,Frame.coeff,gamma,cylinderBrackets,cylinderRates,
            idx,finProdFinEquiv,smul_eq_mul] <;> field_simp [spec.unit0,spec.unit1,spec.unit2] <;> ring
      | right j =>
        obtain ⟨⟨u,p⟩,rfl⟩ := (finProdFinEquiv (m := 2) (n := 3)).surjective j
        have slots : unpack (m := 2) (n := 3) (finProdFinEquiv (u,p)) = (u,p) := unpack_idx u p
        simp only [orderRows,Fin.append_right,slots]
        fin_cases m <;> fin_cases u <;> fin_cases p <;>
          simp +decide [force,lo,hi,finProdFinEquiv,idx,
            Fin.sum_univ_three,Frame.coeff,cylinderRates,cylinderBrackets,smul_eq_mul] <;> ring

end Ericksen.AppendixJ.Integration
