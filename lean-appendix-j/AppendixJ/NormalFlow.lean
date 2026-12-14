import AppendixJ.NormalGradient

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

def flow (d : D3) (i : Fin 3) (v : Fin 2 → P) :=
  mkDerivation ℂ (point (labelJet d bx qx i) (second d bx qx tx i) v)

theorem flow_b (d : D3) (i : Fin 3) (v : Fin 2 → P) (k) :
    flow d i v (bx k) = labelJet d bx qx i k := by simp [flow,point,bx]

theorem flow_q (d : D3) (i : Fin 3) (v : Fin 2 → P) (k) :
    flow d i v (qx k) = second d bx qx tx i k := by simp [flow,point,qx]

theorem flow_top (d : D3) (i k) : top d bx qx (second d bx qx tx) i k =
    flow d i 0 (forceAt d bx qx k) := by
  have hb : flow d i 0 ∘ bx = labelJet d bx qx i := funext (flow_b d i 0)
  have hq : flow d i 0 ∘ qx = second d bx qx tx i := funext (flow_q d i 0)
  rw [top,← hb,← hq,← map_join,diff_chain,eval_forcing]

variable {s u a : ℂ} (spec : Angle.Simple s u) (f : Force s u a)
    (z : V) (i : Fin 3)
include f

theorem flow_radial {v : Fin 2 → P} (hv : ∀ k, atC a (v k) = 0) :
    radial a (rate a i) (flow (metric s u) i v) := by
  intro j
  rw [flow,mkDerivation_X]
  induction j using @Fin.addCases 15 2 with
  | right k =>
    rw [point,Fin.append_right,hv]
    fin_cases k <;> simp [cylinderPoint,cylinderPolynomials]
  | left j =>
    rw [point,Fin.append_left]
    induction j using @Fin.addCases 9 6 with
    | left j =>
      rw [Fin.append_left,bracket_base]
      fin_cases j <;> fin_cases i <;>
        simp [bracketBase,rate,cylinderPoint,cylinderPolynomials,weight_value]
      all_goals ring
    | right j =>
      rw [Fin.append_right,gradient_base f]
      fin_cases j <;> fin_cases i <;>
        simp [gradientBase,rate,cylinderPoint,cylinderPolynomials,weight_value]
      all_goals ring

include spec in
theorem flow_turn (v : Fin 2 → P) :
    transverse a (rate a i) (flow (metric s u) i v) z =
      turn s u a z i (varC a z ∘ v) := by
  funext j
  rw [transverse,flow,mkDerivation_X]
  have e : varC a z ∘ labelJet (metric s u) bx qx i = bracketLin s u a z i :=
    funext (bracket_lin spec a z i)
  have g : varC a z ∘ second (metric s u) bx qx tx i = gradientLin s u a z i :=
    funext (gradient_lin spec z f i)
  rw [point,← Function.comp_apply (f := varC a z),map_join,map_join,e,g]
  fin_cases j <;> rfl

theorem top_base (k) :
    atC a (top (metric s u) bx qx (second (metric s u) bx qx tx) i k) =
      rate a i * 3 * forceBase a k := by
  rw [flow_top,(split_radial a 0 (flow_radial f i (v := 0) (by simp)) (grade_r _ k)).1,
    force_base f]

include spec in
theorem top_lin (k) :
    varC a z (top (metric s u) bx qx (second (metric s u) bx qx tx) i k) =
      rate a i * 3 * forceLin s u a z k + forceLin s u a (turn s u a z i 0) k := by
  have zz : varC a z ∘ (0 : Fin 2 → P) = 0 := by ext; simp
  rw [flow_top,(split_radial a z (flow_radial f i (v := 0) (by simp)) (grade_r _ k)).2,
    flow_turn spec f,zz,f,f]

end
end Ericksen.AppendixJ.Normal
