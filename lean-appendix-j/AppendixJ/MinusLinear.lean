import AppendixJ.MinusListed

namespace Ericksen.AppendixJ.Minus
open MvPolynomial
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000

def pivot (i : Fin 214) : Prop :=
  i = 0 ∨ i = 7 ∨ i = 18 ∨ i = 40 ∨ i = 44 ∨ i = 192

/-- Before either pair of cuts. Here m is the gap, h the scale factor,
p the ratio, and v its inverse. The central angle satisfies p a² = 1. -/
def slope {B : Type} [CommRing B] (a m h p v : B) (z : Fin 17 → B) (i : Fin 214) : B :=
  let w := p*a^2
  let F := a^2*z 3 + a*z 6 + a*z 10 + m*(z 7 + z 11 + a*z 4)
  let A := z 10 - 3*a*z 11 - z 15
  let H := -2*(p+1)*(a*h*z 16+(w-1)*(a*z 14+v*z 12))
  match i.val with
  | 0 => -4*F
  | 7 => 2*a*(2*A-4*a*z 12+2*z 14-h*z 16)-8*F
  | 18 => 4*(4*a*F+m*(A-z 14))
  | 40 => 2*(a*(w+3)*z 8 - v*(3*w+1)*z 5-a*h*z 13)
  | 44 => -2*(p+1)*(a*h*z 13+(w-1)*(a*z 8+v*z 5))
  | 192 => H
  | 52 => 6*a*h*z 16-2*a*(3*w+7)*z 14+2*v*(11*w+1)*z 12-4*a*A
  | 79 => -2*(12*F+3*a*h*z 16+2*a*(2*w-3)*z 14+12*a^2*z 12-10*a*A)
  | 56 => -(p+1)*v*(a*h*(w+1)*z 13+2*(w-1)*(a^2*z 5+a*z 8))
  | 178 => a*h*(w-5)*z 13+2*v*(w^2-6*w-3)*z 5+16*a*z 8
  | 179 => h*(5*w-1)*v*z 13-2*(3*w^2+6*w-1)*v*z 8+16*a^3*z 5
  | 213 => v*H
  | _ => 0

/-- Clear the five corrections while the angle still varies. Each
coefficient is polynomial, including those multiplying row 52. -/
def adjust {B : Type} [CommRing B] {M : Type} [AddCommGroup M] [Module B M]
    (a p : B) (f : Fin 214 → M) (i : Fin 214) : M :=
  let w := p*a^2
  if i = 56 then (4*p*(w+1)) • f i - ((p+1)*(w-1)^2) • f 40 - (w^2+6*w+1) • f 44
  else if i = 79 then ((p+1)*(5*w+3)) • f i + (16*(2*w+1)*(p+1)) • f 0 -
    ((31*w+17)*(p+1)) • f 7 - (2*(w-1)) • f 192 - (2*(3*w+1)*(p+1)) • f 52
  else if i = 178 then (4*(p+1)*(w+1)) • f i + ((w^2-6*w-11)*(p+1)) • f 40 +
    (w-1)^2 • f 44
  else if i = 179 then (4*a*p*(p+1)*(w+1)) • f i + ((11*w^2+6*w-1)*(p+1)) • f 40 -
    (w-1)^2 • f 44
  else if i = 213 then p • f i - f 192
  else f i

theorem adjust_map {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (g : M →ₗ[ℂ] N) (a p : ℂ) (f : Fin 214 → M) (i : Fin 214) :
    g (adjust a p f i) = adjust a p (g ∘ f) i := by
  unfold adjust
  split_ifs <;> simp

theorem cancel (a m h p : ℂ) (hp : p ≠ 0) (z : Fin 17 → ℂ) (i : Fin 214)
    (hi : ¬ pivot i) (hi' : i ≠ 52) :
    adjust a p (slope a m h p p⁻¹ z) i = 0 := by
  by_cases e : i = 56 ∨ i = 79 ∨ i = 178 ∨ i = 179 ∨ i = 213
  · rcases e with rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) [adjust,slope] <;>
      field_simp <;> ring
  simp only [pivot,not_or] at hi e
  obtain ⟨e0,e7,e18,e40,e44,e192⟩ := hi
  obtain ⟨e56,e79,e178,e179,e213⟩ := e
  simp only [adjust,e56,e79,e178,e179,e213,↓reduceIte,slope]
  split <;> first | rfl | omega

end
end Ericksen.AppendixJ.Minus
