import AppendixJ.QuadExtra
import AppendixJ.QuadRestriction
import AppendixJ.QuadSquare

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ
variable {s u : ℝ} {a : ℂ}

theorem entries (c : Chart s u a) : ∀ i, Entry s u a i := by
  intro i
  fin_cases i
  · exact entry (i:=0) (at28 c.spec a)
      (transfer (basic_read _ _) c.spec 3 1 (by decide) (motion1 (a:=a) c.spec))
      fun Y K l t => match0 _ _ Y K l t c.nz
  · exact entry (i:=1) (at41 c) (read_extra c)
      fun Y K l t => match1 _ _ Y K l t c.nz c.m
  · exact entry (i:=2) (at76 c.spec a) (read_mid c)
      fun Y K l t => match2 _ _ Y K l t c.nz
  · exact entry (i:=3) (at109 c.spec a)
      (transfer (read_mid c) c.spec 4 0 (by decide) (motion0 (a:=a) c.spec))
      fun Y K l t => match3 _ _ Y K l t c.nz c.m
  · exact entry (i:=4) (at110 c.spec a)
      (transfer (read_mid c) c.spec 4 1 (by decide) (motion1 (a:=a) c.spec))
      fun Y K l t => match4 _ _ Y K l t c.nz

/-- Six quadratic parts of the actual equations. Only the comparison
with the named five forms takes place modulo the first coordinate. -/
theorem six (c : Chart s u a) :
    ∃ g : Fin 5 → Poly 7,
      agrees (tangent s u a) (corrected s u a 0 156) 2 (C (firstFactor s u a)*X 5^2) ∧
      (∀ i, agrees (tangent s u a) (corrected s u a 0 (five i)) 2 (g i)) ∧
      ∀ i, g i - C (multiples a i)*middle a (gap s u) i ∈ Ideal.span {X 5} := by
  choose g h d using entries c
  exact ⟨g,row156 c,h,d⟩

end
end Ericksen.AppendixJ.Quadratic
