import AppendixJ.PolarBinary

namespace Ericksen.AppendixJ.Polar
noncomputable section

/-- Write the restriction of an unnormalized relation as a linear
multiple of x² + Bxt + Ct² and a remainder divisible by t². -/
def Binary.second (g : Binary) (B : ℂ) := g.xxt - B*g.xxx
def Binary.amplitude (g : Binary) (B C : ℂ) := g.xtt - C*g.xxx - B*g.second B
def Binary.last (g : Binary) (B C : ℂ) := g.ttt - C*g.second B

def Binary.usable (g : Binary) (B C k : ℂ) : Prop :=
  g.amplitude B C ≠ 0 ∧ g.last B C = k*g.amplitude B C

theorem division (g : Binary) (B C x t : ℂ) :
    g.value x t - (g.xxx*x+g.second B*t)*(x^2+B*x*t+C*t^2) =
      t^2*(g.amplitude B C*x+g.last B C*t) := by
  unfold Binary.value Binary.amplitude Binary.last Binary.second
  ring

/-- In a successful test the scalar and the subtracted linear form
are forced. In particular a zero cubic cannot pass the test. -/
theorem forced (g : Binary) (B C k L b l n : ℂ)
    (e : ∀ x t, b*g.value x t - (l*x+n*t)*L*(x^2+B*x*t+C*t^2) = t^2*(x+k*t)) :
    l*L=b*g.xxx ∧ n*L=b*g.second B ∧ b*g.amplitude B C=1 ∧ b*g.last B C=k := by
  let p : Binary := ⟨b*g.xxx-l*L,b*g.xxt-(n*L+B*l*L),
    b*g.xtt-(C*l*L+B*n*L),b*g.ttt-C*n*L⟩
  have eq : p = ⟨0,0,1,k⟩ := by
    apply unique
    intro x t
    simp only [p,Binary.value]
    have h := e x t
    unfold Binary.value at h
    linear_combination h
  have hx := congrArg Binary.xxx eq
  have hy := congrArg Binary.xxt eq
  have hz := congrArg Binary.xtt eq
  have ht := congrArg Binary.ttt eq
  simp only [p] at hx hy hz ht
  have u : l*L = b*g.xxx := by linear_combination -hx
  have v : n*L = b*g.second B := by unfold Binary.second; linear_combination -hy - B*u
  refine ⟨u,v,?_,?_⟩
  · unfold Binary.amplitude
    linear_combination hz + C*u + B*v
  · unfold Binary.last
    linear_combination ht + C*v

theorem usable_of_reduction (g : Binary) (B C k L b l n : ℂ)
    (e : ∀ x t, b*g.value x t - (l*x+n*t)*L*(x^2+B*x*t+C*t^2) = t^2*(x+k*t)) :
    g.usable B C k := by
  obtain ⟨_,_,u,v⟩ := forced g B C k L b l n e
  have hn := mul_ne_zero_iff.mp (u ▸ one_ne_zero : b*g.amplitude B C ≠ 0)
  refine ⟨hn.2,mul_left_cancel₀ hn.1 ?_⟩
  rw [v,mul_left_comm,u,mul_one]

theorem reduce (g : Binary) {B C k L : ℂ} (nz : L ≠ 0) (h : g.usable B C k) (x t : ℂ) :
    (g.amplitude B C)⁻¹*g.value x t -
    ((g.amplitude B C)⁻¹*g.xxx/L*x+(g.amplitude B C)⁻¹*g.second B/L*t)*L*
      (x^2+B*x*t+C*t^2) = t^2*(x+k*t) := by
  have move (p z : ℂ) : p/L*z*L = p*z := by rw [mul_right_comm,div_mul_cancel₀ _ nz]
  rw [add_mul,move,move]
  have d := division g B C x t
  rw [h.2] at d
  linear_combination (g.amplitude B C)⁻¹*d +
    (t^2*(x+k*t))*inv_mul_cancel₀ h.1

theorem criterion (g : Binary) {B C k L : ℂ} (nz : L ≠ 0) :
    g.usable B C k ↔ ∃ b l n : ℂ, ∀ x t, b*g.value x t -
      (l*x+n*t)*L*(x^2+B*x*t+C*t^2) = t^2*(x+k*t) := by
  constructor
  · intro h
    exact ⟨_,_,_,reduce g nz h⟩
  · rintro ⟨b,l,n,e⟩
    exact usable_of_reduction g B C k L b l n e

end
end Ericksen.AppendixJ.Polar
