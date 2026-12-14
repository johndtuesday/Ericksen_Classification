import AppendixJ.MinusGraph
import AppendixJ.SweepIdeal

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Section Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
local notation "P" => MvPolynomial (Fin 17) ℂ

def ideal (on : Bool) (a : ℂ) (F : Fin 214 → P) :=
  movingIdeal a F (Minus.layout on)

def fibre (a : ℂ) (g : P) := bind₁ normal (translated a g)

theorem at_angle (a t : ℂ) (g : P) :
    freeze t (bind₁ (chart a) g) = fibre (a+t) g := by
  rw [freeze,bind₁_bind₁,fibre,translated,bind₁_bind₁]
  refine congrArg (fun w : Fin 17 → P => bind₁ w g) ?_
  funext i
  fin_cases i <;> simp [normal,chart,cylinderPoint,cylinderPolynomials]
  all_goals ring

variable (on : Bool) (a p : ℂ) (F : Fin 214 → P) (i : Fin 214)

theorem row_mem : bind₁ (chart a) (F i) ∈ ideal on a F := by
  apply (show Ideal.span (Set.range (bind₁ (chart a) ∘ F)) ≤ ideal on a F from le_sup_left)
  exact Ideal.subset_span ⟨i,rfl⟩

theorem raw_lift : Lift (ideal on a F) (fun t => fibre (a+t) (F i)) := by
  simpa only [at_angle] using lift_mem (row_mem on a F i)

/-- Substitute the varying coefficient a + X₀ in the ambient ideal first.
Its image on each fibre is precisely the correction at that angle. -/
theorem corrected_lift :
    Lift (ideal on a F) (fun t => fibre (a+t) (adjust (a+t) p F i)) := by
  let R := bind₁ (chart a) ∘ F
  let g := adjust (C a + X 0 : P) (C p) R i
  have all (j) : R j ∈ ideal on a F := row_mem on a F j
  have h : g ∈ ideal on a F := by
    simp only [g,adjust,smul_eq_mul]
    split_ifs <;> repeat' first | apply Ideal.sub_mem | apply Ideal.add_mem | apply Ideal.mul_mem_left | apply all
  have e (t : ℂ) : freeze t g = fibre (a+t) (adjust (a+t) p F i) := by
    have lift (j : Fin 214) : freeze t (R j) = fibre (a+t) (F j) := at_angle _ _ _
    have x : freeze t (C p) = C p := bind₁_C_right _ _


    simp only [g,adjust,smul_eq_mul]
    split_ifs <;> simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,lift,x,
      show freeze t (C a) = C a from bind₁_C_right _ _,freeze_X] <;>
      simp [fibre,translated,smul_eq_C_mul,map_ofNat]
  simpa only [e] using lift_mem h

theorem central {K : Ideal P} {g : ℂ → P} {a : ℂ} {d : ℕ}
    (l : Lift K (fun t => fibre (a+t) (g (a+t))))
    (high : ∀ b, translated b (g b) ∈ vars 17^d) :
    aeval normal (translated a (g a)) ∈ K ⊔ vars 17 * transverse^d := by
  have r := l.central (d := d) (Eventually.of_forall fun t => by
    rw [fibre,← aeval_eq_bind₁]
    exact order_eval (fun i => transverse_le (normal_mem i)) (high _))
  simpa only [fibre,add_zero,transverse_eq,aeval_eq_bind₁] using r

end
end Ericksen.AppendixJ.Minus
