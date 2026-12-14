import AppendixJ.LabelGeneration

namespace Ericksen.AppendixJ
noncomputable section
set_option maxHeartbeats 1400000
open MvPolynomial
local notation "T" => Polynomial.X (R := ℂ)
variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)

/-- An entire weighted ray, with its three spatial actions on functions. -/
def LabelFrame.orbit (b : Fin 9 → ℂ) (r : Fin 3 → ℂ) : Prop :=
  ∃ χ : A →ₐ[ℂ] Polynomial ℂ,
    (∀ j, χ (F.b j) = T * Polynomial.C (b j)) ∧
    ∀ i f, χ (F.D i f) = Polynomial.C (r i) * T^2 * Polynomial.derivative' (χ f)

variable {b : Fin 9 → ℂ} {r : Fin 3 → ℂ}

theorem LabelFrame.orbit_change (rev : Bool) (h : F.orbit b r) :
    (F.change rev).orbit (changeNine rev b) (r ∘ changeAxis rev) := by
  obtain ⟨χ,hb,hd⟩ := h
  refine ⟨χ,?_,fun i => hd (changeAxis rev i)⟩
  intro j
  change (χ.toLinearMap.toAddMonoidHom ∘ changeNine rev F.b) j = _
  rw [changeNine_map,show χ.toLinearMap.toAddMonoidHom ∘ F.b = _ from funext hb]
  cases rev <;> fin_cases j <;> simp [changeNine,planarNine,reverseNine]

def rateSix (b : Fin 9 → ℂ) (r : Fin 3 → ℂ) := selectSix fun i j => r i * b j

def rateSlots (b : Fin 9 → ℂ) (r : Fin 3 → ℂ) : Fin 17 → ℂ :=
  Fin.append (Fin.append b (rateSix b r)) ![2*r 2*rateSix b r 0,2*r 2*rateSix b r 4]

theorem LabelFrame.orbit_readings {χ : A →ₐ[ℂ] Polynomial ℂ}
    (hb : ∀ j, χ (F.b j) = T * Polynomial.C (b j))
    (hd : ∀ i f, χ (F.D i f) = Polynomial.C (r i) * T^2 * Polynomial.derivative' (χ f))
    (k : Fin 17) : χ (F.slots k) = T ^ cylinderWeight k * Polynomial.C (rateSlots b r k) := by
  have db (i j) : χ (F.D i (F.b j)) = T^2 * Polynomial.C (r i * b j) := by
    rw [hd,hb,map_mul Polynomial.C]
    change _ * Polynomial.derivative _ = _
    rw [Polynomial.derivative_mul,Polynomial.derivative_X,Polynomial.derivative_C]
    ring
  have q (l) : χ (F.q l) = T^2 * Polynomial.C (rateSix b r l) := by
    fin_cases l <;> exact db _ _
  have dq (l) : χ (F.D 2 (F.q l)) = T^3 * Polynomial.C (2*r 2*rateSix b r l) := by
    rw [hd,q,map_mul Polynomial.C,map_mul Polynomial.C,map_ofNat Polynomial.C]
    change _ * Polynomial.derivative _ = _
    rw [Polynomial.derivative_mul,Polynomial.derivative_X_pow,Polynomial.derivative_C]
    norm_num
    rw [map_ofNat Polynomial.C]
    ring
  induction k using @Fin.addCases 15 2
  · rename_i j
    induction j using @Fin.addCases 9 6
    · rename_i n
      simpa only [slots,cylinderWeight,rateSlots,Fin.append_left,pow_one] using hb n
    · rename_i n
      simpa only [slots,cylinderWeight,rateSlots,Fin.append_left,Fin.append_right] using q n
  · rename_i j
    fin_cases j
    · exact dq 0
    · exact dq 4

theorem LabelFrame.orbit_point (h : F.orbit b r) (t : ℂ) :
    (fun k => t ^ cylinderWeight k * rateSlots b r k) ∈ zeroLocus F.relations := by
  obtain ⟨χ,hb,hd⟩ := h
  have e : (Polynomial.aeval t).comp χ ∘ F.slots =
      (fun k => t ^ cylinderWeight k * rateSlots b r k) := by
    funext k
    simp only [Function.comp_apply,AlgHom.comp_apply,F.orbit_readings hb hd]
    simp [Polynomial.coe_aeval_eq_eval]
    exact mul_comm _ _
  exact e ▸ F.at_point ((Polynomial.aeval t).comp χ)

end
end Ericksen.AppendixJ
