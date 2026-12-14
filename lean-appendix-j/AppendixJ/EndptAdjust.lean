import AppendixJ.EndptTable

/-! Nine of the forty rows have a first variation. We clear their
coefficients while the mixing parameter a is still free. The other
thirty-one rows enter unchanged. Here m = (u-1)/(s-u) and p = s m. -/
namespace Ericksen.AppendixJ.Ends
open MvPolynomial
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def adjust {B : Type} [CommRing B] {M : Type} [AddCommGroup M] [Module B M]
    (a m p : B) (f : Fin 214 → M) (i : Fin 214) : M :=
  let w := p*a^2
  let D := 5*w^2+10*w+1
  match i.val with
  | 44 => (m*D) • f i + (m*(p+1)*(w-1)^2) • f 40 -
      (2*a*p*(m+1)*(w+1)) • f 55
  | 51 => (p*m*D) • f i + (m*(p+1)*(w-1)^2) • f 40 -
      (2*a*p*(m+1)*(w+1)) • f 55
  | 56 => (2*m*D) • f i - (2*m*a^2*(p+1)*(w-1)^2) • f 40 -
      (a*(m+1)*(w^2+6*w+1)) • f 55
  | 113 => f i - (17*m) • f 7 + (3*m) • f 79 + (12*m+8*a^2) • f 0 +
      (7*a) • f 18 - (4*m) • f 52
  | 178 => (2*m*(p+1)*D) • f i - (2*m*(p+1)*(-w^3+5*w^2+25*w+3)) • f 40 +
      (a*p*(m+1)*(w-1)^2) • f 55
  | 179 => (2*m*(p+1)*D) • f i + (4*m*(p+1)*a*(7*w^2+10*w-1)) • f 40 -
      ((m+1)*(w-1)^2) • f 55
  | 190 => (2*m*D) • f i - (2*m*(p+1)*(w^3-5*w^2+7*w-3)) • f 40 -
      (a*p*(m+1)*(w^2+18*w+13)) • f 55
  | 192 => (2*(w-1)) • f i + ((p+1)*(31*w+17)) • f 7 -
      ((p+1)*(5*w+3)) • f 79 - (16*(p+1)*(2*w+1)) • f 0 +
      (2*(p+1)*(3*w+1)) • f 52
  | 212 => (2*m*p*D) • f i - (4*m*a*(p+1)*(w-1)^2) • f 40 +
      ((m+1)*(13*w^2+18*w+1)) • f 55
  | _ => f i

theorem adjust_map {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (g : M →ₗ[ℂ] N) (a m p : ℂ) (f : Fin 214 → M) (i : Fin 214) :
    g (adjust a m p f i) = adjust a m p (g ∘ f) i := by
  simp only [adjust]
  split <;> simp

def factor (m p : ℂ) (i : Fin 214) : ℂ :=
  match i.val with
  | 44 => m
  | 51 => p*m
  | 56 => 2*m
  | 178 => 2*m*(p+1)
  | 179 => 2*m*(p+1)
  | 190 => 2*m
  | 192 => -2
  | 212 => 2*m*p
  | _ => 1

theorem factor_ne {m p : ℂ} (hm : m ≠ 0) (hp : p ≠ 0) (jp : p+1 ≠ 0) (i : Fin 214) :
    factor m p i ≠ 0 := by
  unfold factor
  split <;> simp [hm,hp,jp]

end
end Ericksen.AppendixJ.Ends
