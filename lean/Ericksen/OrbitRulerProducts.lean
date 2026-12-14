import Ericksen.OrbitQuotientCalculus

namespace Ericksen.OneTwist
open Ericksen.Phase Filter Topology
noncomputable section

/-- The three entries of Hess(B)/B in the orbit labels for the metric
s exp(2u) dt² + h exp(−2u−2v) dx², where B = exp v. The diagonal
entries are divided by their respective metric coefficients. -/
def orbitRuler (s h : ℝ) (u v : P → ℝ) (z : P) (gain : ℝ) : Prop :=
  let ut := partial₂ 0 u z; let ux := partial₂ 1 u z
  let vt := partial₂ 0 v z; let vx := partial₂ 1 v z
  let time := Real.exp (-2*u z); let space := Real.exp (2*u z+2*v z)
  time*(partial₂ 0 (partial₂ 0 v) z+vt^2-ut*vt)/s + space*(ux*vx)/h = gain ∧
  space*(partial₂ 1 (partial₂ 1 v) z+vx^2+(ux+vx)*vx)/h - time*((ut+vt)*vt)/s = gain ∧
  partial₂ 0 (partial₂ 1 v) z = ux*vt-(ut+2*vt)*vx

/-- The two distinct constant ruler rescalings eliminate the shared second
derivatives. The product-one spectral condition is used before division by the gap. -/
theorem eliminate_rulers {d₁ d₂ d₃ T X M L S : ℝ} (h₁ : d₁ ≠ 0) (h₃ : d₃ ≠ 0)
    (gap : d₃-d₁ ≠ 0) (volume : d₃*d₁*d₂=1)
    (t : T+M=S) (x : X-L=S) (th : T/d₃+M/d₁=d₂^2*S)
    (xh : X/d₁-L/d₃=d₂^2*S) :
    M = (d₂-d₁)/(d₃-d₁)*S ∧ L = (d₂-d₃)/(d₃-d₁)*S := by
  field_simp [h₁,h₃] at th xh
  constructor
  · field_simp [gap]
    linear_combination th - d₁*t + d₂*S*volume
  · field_simp [gap]
    linear_combination xh - d₃*x + d₂*S*volume

/-- Pointwise paired quotient Hessians yield both signed products of log
derivatives, with one constant G in the scalar screw law. -/
theorem orbit_ruler_products {d₁ d₂ d₃ G : ℝ} {u v : P → ℝ} {z : P}
    (h₁ : d₁ ≠ 0) (h₃ : d₃ ≠ 0) (gap : d₃-d₁ ≠ 0) (volume : d₃*d₁*d₂=1)
    (g : orbitRuler 1 1 u v z (G^2/4*Real.exp (-4*v z)))
    (h : orbitRuler d₃ d₁ u v z (d₂^2*(G^2/4*Real.exp (-4*v z)))) :
    partial₂ 1 u z * partial₂ 1 v z =
      ((d₂-d₁)/(d₃-d₁)*(G^2/4))*Real.exp (-2*u z-6*v z) ∧
    (partial₂ 0 u z + partial₂ 0 v z)*partial₂ 0 v z =
      ((d₂-d₃)/(d₃-d₁)*(G^2/4))*Real.exp (2*u z-4*v z) := by
  obtain ⟨t,x,_⟩ := g
  obtain ⟨tt,xx,_⟩ := h
  simp only [div_one] at t x
  obtain ⟨first,second⟩ := eliminate_rulers h₁ h₃ gap volume t x tt xx
  constructor
  · apply mul_left_cancel₀ (Real.exp_ne_zero (2*u z+2*v z))
    rw [first]
    rw [show -2*u z-6*v z = -4*v z + -(2*u z+2*v z) by ring, Real.exp_add (-4*v z) (-(2*u z+2*v z)), Real.exp_neg]
    field_simp; ring
  · apply mul_left_cancel₀ (Real.exp_ne_zero (-2*u z))
    rw [second]
    rw [show 2*u z-4*v z = -4*v z + -(-2*u z) by ring, Real.exp_add, Real.exp_neg (-2*u z)]
    field_simp; ring

end
end Ericksen.OneTwist
