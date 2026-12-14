import AppendixJ.TiltPowers
import AppendixJ.PencilForms

namespace Ericksen.AppendixJ.Pencil
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 3000000
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

/-- The two gap coordinates give all the denominators needed by the
second variation. Neither of the two signed angle factors occurs here. -/
structure Data (s u m p : ℂ) : Prop where
  spec : Angle.Simple s u
  em : gap s u = m
  ep : ratio s u = p
  eh : Pivot.scale s u = (m+1)/m
  den : s-u = (p-m)/(m*(m+1))
  bm : u-1 = (p-m)/(m+1)
  dm : s-1 = (p-m)/m
  es : s = p/m
  eu : u = (p+1)/(m+1)
  hm : m ≠ 0
  hp : p ≠ 0
  jm : m+1 ≠ 0
  jp : p+1 ≠ 0
  hd : p-m ≠ 0

theorem coordinates (c : Chart s u a) : Data s u (gap s u) (ratio s u) := by
  have en : s-u ≠ 0 := sub_ne_zero.mpr c.spec.su
  have b : u-1 ≠ 0 := sub_ne_zero.mpr c.spec.u1
  have sn : s-1 ≠ 0 := sub_ne_zero.mpr c.spec.s1
  have g : gap s u+1 = (s-1)/(s-u) := by unfold gap; field_simp
  have j : gap s u+1 ≠ 0 := g.symm ▸ div_ne_zero sn en
  have e : ratio s u+1 = u*(gap s u+1) := by unfold ratio gap; field_simp; ring
  have v : ratio s u-gap s u = (s-1)*gap s u := by unfold ratio; ring
  refine ⟨c.spec,rfl,rfl,?_,?_,?_,?_,?_,?_,c.m,c.p,j,?_,?_⟩
  · rw [g]; unfold gap Pivot.scale; field_simp
  · rw [v,g]; unfold gap; field_simp; ring
  · rw [v,g]; unfold gap; field_simp
  · rw [v,mul_div_cancel_right₀ _ c.m]
  · exact (mul_div_cancel_right₀ _ c.m).symm
  · rw [e,mul_div_cancel_right₀ _ j]
  · rw [e]; exact mul_ne_zero c.spec.u0 j
  · rw [v]; exact mul_ne_zero sn c.m


theorem regular (c : Chart s u a) : Regular (gap s u) (ratio s u) a :=
  ⟨c.m,c.p,(coordinates c).jm,(coordinates c).jp,c.nz,c.plus⟩

end
end Ericksen.AppendixJ.Pencil
