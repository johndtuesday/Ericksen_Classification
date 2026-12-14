import AppendixJ.ThirdVariation
import AppendixJ.PolarSpan
import AppendixJ.PolarCorrection

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Polar
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ

variable (a : ℂ) (z : V)

/-- The differential and its next two homogeneous terms read the
translated polynomial on a formal line. No tangency assumption is used. -/
theorem taylor (f : P) :
    sample 0 z (translated a f) = atC a f ∧
    sample 1 z (translated a f) = varC a z f ∧
    sample 2 z (translated a f) = quad a z f ∧
    sample 3 z (translated a f) = cube a z f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [translated,sample,ray,atC,varC,quad_C,cube_C]
  | add p q hp hq =>
    simp only [translated,map_add,sample_add] at *
    simp only [hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hq.1,hq.2.1,hq.2.2.1,hq.2.2.2,and_self]
  | mul_X p i hp =>
    have e : translated a (p*X i) = translated a p * X i +
        C (cylinderPoint a i) * translated a p := by
      simp [translated,mul_add,add_mul,mul_comm]
    rw [e]
    simp only [sample_add,sample_scale,sample_X 2,sample_X 1,sample_X 0,
      hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,map_mul,at_X,var_mul,var_X,quad_mul,quad_X,
      cube_mul,cube_X,mul_zero,add_zero,zero_add]
    rw [degree_zero,map_mul,eval_X,Pi.zero_apply,mul_zero]
    refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem sample_cut {v : V} (h0 : v 0 = 0) (h1 : v 1 = 0) (h4 : v 4 = 0)
    (n : ℕ) (f : P) : sample n v (bind₁ cutVar f) = sample n v f := by
  have e : ray v ∘ cutVar = fun i => Polynomial.C (v i) * Polynomial.X := by
    funext i
    dsimp [Function.comp,cutVar]
    split_ifs with h
    · rcases h with rfl|rfl|rfl <;> simp [h0,h1,h4]
    · simp [ray]
  rw [sample,ray_bind,e]
  rfl

/-- The cubic coefficient after the displacement zτ + wτ². -/
def curved (a : ℂ) (z w : V) (f : P) :=
  cube a z f + polar (fun v => quad a v f) z w

def reading (s u : ℝ) (a : ℂ) (z w : V) (k : Fin 214) :=
  curved a z w (firstList (metric s u) k)

theorem correction {s u : ℝ} (w : V) (i : Fin 214)
    (hz : z 0 = 0 ∧ z 1 = 0 ∧ z 4 = 0)
    (hw : w 0 = 0 ∧ w 1 = 0 ∧ w 4 = 0) :
    let f := corrected s u a (Polar.w s u a) i
    sample 3 z f + cross f z w = reading s u a z w i -
      ∑ k, Polar.w s u a i k * reading s u a z w (selected k) := by
  have e : (z+w) 0 = 0 ∧ (z+w) 1 = 0 ∧ (z+w) 4 = 0 := by
    simp [hz.1,hz.2.1,hz.2.2,hw.1,hw.2.1,hw.2.2]
  simp only [corrected,cross,sample_cut hz.1 hz.2.1 hz.2.2,
    sample_cut hw.1 hw.2.1 hw.2.2,sample_cut e.1 e.2.1 e.2.2,sample_sub,
    sample_sum,sample_scale,raw,show ascending s u = metric s u from rfl,
    fun v p => (taylor a v p).2.2.1,fun v p => (taylor a v p).2.2.2,
    reading,curved,polar,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

end
end Ericksen.AppendixJ.Third
