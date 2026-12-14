import AppendixJ.RadixPolar

namespace Ericksen.AppendixJ.Radix
open MvPolynomial Jet
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

local notation "P" n => MvPolynomial (Fin n) ℂ

/-- The linearized forcing at a constant coframe. -/
def reaction (d : Fin 3 → ℂ) (b x : Fin 9 → ℂ) (y : Fin 6 → ℂ) (a : Fin 27) :=
  let p := (pairAt a).1
  let k := (pairAt a).2
  let Y := velocity d b x y
  polar d b (Y (left p)) (labelIndex (right p) k) -
    polar d b (Y (right p)) (labelIndex (left p) k) -
    transport b Y p k

variable {n : ℕ} {z : Fin n → ℂ} {L : (P n) →ₗ[ℂ] ℂ} {d : Fin 3 → ℂ}
  {b : Fin 9 → ℂ}

/-- Both copies of the inner derivative are evaluated before taking
the variation. Terms involving a derivative of a coefficient disappear
because they multiply the unperturbed velocity. -/
theorem ProductAt.forcing_rule (hL : ProductAt z L) (a : Fin 9 → P n) (q : Fin 6 → P n)
    (hb : aeval z ∘ a = b) (hq : aeval z ∘ q = 0) (still : labelJet d b 0 = 0) :
    L ∘ forceAt d a q = reaction d b (L ∘ a) (L ∘ q) := by
  have zero (i k) : aeval z (labelJet d a q i k) = 0 := by
    rw [map_jet,hb,hq,still]
    rfl
  funext j
  simp only [Function.comp_apply,forceAt,map_sub,hL.inner _ _ _ (zero _),
    hL.bracket _ _ zero,hL.first,hb,mixed,reaction]

theorem at_forcing (still : labelJet d b 0 = 0) (x : Fin 9 → ℂ) (y : Fin 6 → ℂ)
    (j : Fin 27) :
    diff (Fin.append b (0 : Fin 6 → ℂ)) (Fin.append x y) (forcing d j) =
      reaction d b x y j := by
  let a := fun i : Fin 9 => (X (Fin.castAdd 6 i) : P 15)
  let q := fun i : Fin 6 => (X (Fin.natAdd 9 i) : P 15)
  let w := Fin.append b (0 : Fin 6 → ℂ)
  let L := along w (Fin.append x y)
  have hb : aeval (R := ℂ) w ∘ a = b := by funext i; simp [w,a]
  have hq : aeval (R := ℂ) w ∘ q = 0 := by funext i; simp [w,q]
  have dx : L ∘ a = x := by funext i; simp [L,a,along_apply]
  have dy : L ∘ q = y := by funext i; simp [L,q,along_apply]
  have r := (along_product w (Fin.append x y)).forcing_rule a q hb hq still
  rw [dx,dy] at r
  exact congrFun r j

end
end Ericksen.AppendixJ.Radix
