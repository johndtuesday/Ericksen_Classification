import AppendixJ.PolarReadings
import AppendixJ.PolarVector

namespace Ericksen.AppendixJ.Polar
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000

/-- Common factor in the two readings after clearing a²D². -/
def gain (s u a : ℂ) :=
  -144*(u-1)^2*(s-u)*(Angle.gp s u).eval (a^2)*(Angle.alt s u).eval (a^2)*
    (Angle.J s u).eval (a^2)

def divisor (s u a : ℂ) := a^2*(Angle.D s u).eval (a^2)^2

def slopeDen (s u a : ℂ) := u*(s-1)*a^2*(Angle.L s u).eval (a^2)

variable {s u a : ℂ}

theorem factors (spec : Angle.Simple s u) (reg : Angle.regular s u (a^2))
    (alt : (Angle.alt s u).eval (a^2) ≠ 0) :
    gain s u a ≠ 0 ∧ divisor s u a ≠ 0 ∧ slopeDen s u a ≠ 0 := by
  obtain ⟨an,gp,_,_,dn,jn,ln⟩ := Angle.regular_iff.mp reg
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have ne := sub_ne_zero.mpr spec.su
  have hu := spec.u0
  have na : a ≠ 0 := fun h => an (by rw [h]; norm_num)
  unfold gain divisor slopeDen
  refine ⟨?_,?_,?_⟩ <;>
    simp only [ne_eq,mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),na,sn,un,ne,hu,
      gp,alt,dn,jn,ln] <;> norm_num

theorem from_pair (spec : Angle.Simple s u) (reg : Angle.regular s u (a^2))
    (alt : (Angle.alt s u).eval (a^2) ≠ 0) {U V : ℂ}
    (x : divisor s u a*U = gain s u a*slopeDen s u a)
    (y : divisor s u a*V = gain s u a*Angle.N s u (a^2)) :
    U ≠ 0 ∧ V = Angle.slope s u (a^2)*U := by
  obtain ⟨gn,dn,hn⟩ := factors spec reg alt
  have nz := x.symm ▸ mul_ne_zero gn hn
  refine ⟨(mul_ne_zero_iff.mp nz).2,mul_left_cancel₀ dn ?_⟩
  change _ = _ * (Angle.N s u (a^2)/slopeDen s u a * U)
  rw [y,mul_left_comm,x,mul_left_comm,div_mul_cancel₀ _ hn]

variable {s u : ℝ}

/-- A sufficient list of 30 scalar equalities. None involves a choice
of coefficients, a nonvanishing minor, or the expansion of a cubic
in all seven variables. -/
def Pairings (s u : ℝ) (a : ℂ) : Prop :=
  ∀ c : Pivot.Chart s u a,
    let R := readings c
    let b := proposed s u a
    let B := Angle.conicB s u (a^2)
    let D := Angle.conicC s u (a^2)
    (∀ i j, i ≤ j → pairing b (R.square (probe i j)) = 0) ∧
    divisor s u a*(R.total b).amplitude B D = gain s u a*slopeDen s u a ∧
    divisor s u a*(R.total b).last B D = gain s u a*Angle.N s u (a^2)

theorem from_explicit (reg : Angle.regular s u (a^2))
    (alt : (Angle.alt s u).eval (a^2) ≠ 0) (data : Pairings s u a) : Test s u a := by
  intro c
  obtain ⟨h,u1,u2⟩ := data c
  exact (succeeds_iff _ _ _ _).mpr ⟨proposed s u a,h,from_pair c.spec reg alt u1 u2⟩

end
end Ericksen.AppendixJ.Polar
