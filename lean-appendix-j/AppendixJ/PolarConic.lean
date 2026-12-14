import AppendixJ.PolarReadings
import AppendixJ.PencilBound
namespace Ericksen.AppendixJ.Polar
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ

variable {s u : ℝ} {a : ℂ}

def correctedBlock (s u : ℝ) (a : ℂ) (v : Fin 214 → F) :=
  corrected s u a (Pencil.correctedWeights s u a v)

def conicRow (s u : ℝ) (a : ℂ) := correctedBlock s u a (w s u a) 55
def restriction (c : Chart s u a) := bind₁ (graph c) (conicRow s u a)

theorem ambient_conic (c : Chart s u a) : conicRow s u a ∈ Section.vars 17 ^ 2 := by
  obtain ⟨_,h,_⟩ := Pencil.obtain55 (w s u a) c
  exact h.1

theorem conic_order (c : Chart s u a) : restriction c ∈ Section.vars 7 ^ 2 := by
  simpa only [aeval_eq_bind₁] using order_eval (approximation c).center (ambient_conic c)

theorem conic_reading (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0) (x t : ℂ) :
    sample 2 (collisionPlane a x t) (restriction c) =
      (lead s u a*headCoeff s u a)*
        (x^2+Angle.conicB s u (a^2)*x*t+Angle.conicC s u (a^2)*t^2) := by
  obtain ⟨q,h,e⟩ := Pencil.obtain55 (w s u a) c
  have ch : agrees (tangent s u a) (conicRow s u a) 2 q := h
  have eq := RingHom.mem_ker.mp (Pivot.on_plane a x t e)
  rw [map_sub,sub_eq_zero] at eq
  rw [restriction,tangent_agreement (tangent_hom s u a) (approximation c).center
    (centered s u a) (approximation c).close ch.1,← tangent_sample (tangent_hom s u a),
    read_congr ch.2.2,read_homogeneous ch.2.1,eq,conic c d]

theorem untouched (s u : ℝ) (a : ℂ) (v : Fin 214 → F) :
    correctedBlock s u a v ∘ cubicIndices = corrected s u a v ∘ cubicIndices := by
  funext i
  have h : Pencil.correctedWeights s u a v (cubicIndices i) = v (cubicIndices i) := by
    fin_cases i <;> rfl
  simp only [Function.comp_apply,correctedBlock,corrected,h]

theorem decompose (s u : ℝ) (a : ℂ) (v : Fin 214 → F) (b : Fin 6 → ℂ) (l n : ℂ) :
    combine (correctedBlock s u a v) b l n =
    relation (corrected s u a v ∘ cubicIndices) b - (C l*X 2+C n*X 15)*conicRow s u a := by
  have h : Pencil.correctedWeights s u a v 55 =
      Pencil.correctedWeights s u a (w s u a) 55 := rfl
  have hz : correctedBlock s u a v 55 = conicRow s u a := by
    simp only [conicRow,correctedBlock,corrected,h]
  rw [← untouched,← hz]
  rfl

theorem pull (c : Chart s u a) (p : P) (l n : ℂ) :
    bind₁ (graph c) (p-(C l*X 2+C n*X 15)*conicRow s u a) =
      bind₁ (graph c) p - (C l*X 0+C n*X 6)*restriction c := by
  have x : graph c 2 = X 0 := congrFun (approximation c).free 0
  have t : graph c 15 = X 6 := congrFun (approximation c).free 6
  simp only [map_sub,map_mul,map_add,bind₁_C_right,bind₁_X_right,x,t,restriction]

theorem replace_corrections (c : Chart s u a) (v : Fin 214 → F) (b : Fin 6 → ℂ) (l n : ℂ)
    (h : combine (correctedBlock s u a v) b l n ∈ Section.vars 17 ^ 2) :
    combine (correctedBlock s u a v) b l n =
    relation (six s u a) b - (C l*X 2+C n*X 15)*conicRow s u a := by
  rw [decompose] at h ⊢
  have t := (Section.vars 17 ^ 2).add_mem h
    (Ideal.pow_le_pow_right (show 2 ≤ 3 by decide) (higher_multiple (ambient_conic c) l n 2 15))
  rw [sub_add_cancel] at t
  exact congrArg (fun p => p - (C l*X 2+C n*X 15)*conicRow s u a)
    (stable c v (w s u a) b t (relation_order (six_order c) b))

end
end Ericksen.AppendixJ.Polar
