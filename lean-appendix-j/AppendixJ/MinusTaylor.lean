import AppendixJ.MinusProfile
import AppendixJ.MinusLift
import AppendixJ.QuadTaylor

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Section Sweep Quadratic
open Normal (atC varC)
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u a : ℂ} {i : Fin 214}

/-- Expand in all seventeen variables. The section still has its fourth
coordinate, which enters rows 0, 7, 18, and 79. -/
theorem first_order {f l : P} (zero : atC a f = 0)
    (read : ∀ z, eval z l = varC a z f) : translated a f - l ∈ vars 17^2 := by
  obtain ⟨g,q,E⟩ := expand a (Z := X) variable_mem (isHomogeneous_X ℂ) f
  have e : g = l := by
    apply MvPolynomial.funext
    intro z
    have h : (eval z) ∘ (X : Fin 17 → P) = z := by ext; simp
    rw [E.linear,h,read]
  have h : vars 17^3 ≤ vars 17^2 := Ideal.pow_le_pow_right (by decide)
  have t := (vars 17^2).add_mem (h E.error) E.small
  rw [sub_add_cancel,pull,← aeval_eq_bind₁,aeval_X_left,AlgHom.id_apply,zero,map_zero,sub_zero,e] at t
  exact t

theorem flat_order {f : P} (h : Flat a f) : translated a f ∈ vars 17^2 := by
  simpa using first_order (l := 0) h.1 (by simp [h.2])

theorem constant_order {f : P} (zero : atC a f = 0) : translated a f ∈ vars 17 := by
  have k := no_constant (translated a f)
  have eq : MvPolynomial.constantCoeff (translated a f) = atC a f := by
    clear k zero
    unfold translated
    induction f using MvPolynomial.induction_on with
    | C r => simp [Normal.atC]
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
    | mul_X p j hp => simp [hp,Normal.at_X]
  simpa only [eq,zero,map_zero,sub_zero] using k

def corrected (s u a : ℂ) (i : Fin 214) := adjust a (Pivot.ratio s u) (source s u) i

theorem adjust_congr (a p : ℂ) {x y : Fin 214 → ℂ} (i : Fin 214) (hi : used i)
    (e : ∀ j, used j → x j = y j) : adjust a p x i = adjust a p y i := by
  have r0 := e 0 (Or.inl (by simp [pivot]))
  have r7 := e 7 (Or.inl (by simp [pivot]))
  have r40 := e 40 (Or.inl (by simp [pivot]))
  have r44 := e 44 (Or.inl (by simp [pivot]))
  have r52 := e 52 (Or.inr (Or.inl rfl))
  have r192 := e 192 (Or.inl (by simp [pivot]))
  simp only [adjust,e i hi,r0,r7,r40,r44,r52,r192]

theorem begins (spec : Angle.Simple s u) (t : First s u) (a : ℂ) (j : Fin 22) :
    Flat a (corrected s u a (index j)) := by
  have sel : used (index j) := Or.inr (Or.inr ⟨j,rfl⟩)
  constructor
  · change (atC a).toLinearMap (adjust _ _ _ _) = _
    rw [adjust_map,adjust_congr _ _ _ sel (x := (atC a).toLinearMap ∘ source s u) (y := fun _ => 0)
      (fun k hk => (t a k hk).1)]
    simp [adjust]
  · intro z
    rw [corrected,adjust_map,adjust_congr _ _ _ sel (x := varC a z ∘ source s u) (y := diff s u a z)
      (fun k hk => (t a k hk).2 z)]
    exact cancel _ _ _ _ (coordinates spec).hp _ _ (allowed j).1 (allowed j).2

end
end Ericksen.AppendixJ.Minus
