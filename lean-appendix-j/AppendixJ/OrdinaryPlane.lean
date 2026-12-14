import AppendixJ.FixedSpectrum
import AppendixJ.CollisionDimension

namespace Ericksen.AppendixJ
open MvPolynomial IsLocalRing
set_option maxHeartbeats 1400000

/-- On the independent section z₄ = 0 the retained readings are
z₂,z₆,z₇,z₉,z₁₁,z₁₃,z₁₅. The two last tilt equations use this order.
The five square reductions may be certified in any working order. -/
noncomputable def independentReadings (a : ℂ) : Fin 5 → MvPolynomial (Fin 7) ℂ :=
  ![X 5,X 3,X 4 + C (1/(2*a))*X 6,X 2 - C (1/(2*a))*X 6,X 1]

theorem independent_plane {a : ℂ} {Q : Set (MvPolynomial (Fin 7) ℂ)}
    (powers : ∃ e : Equiv.Perm (Fin 5),
      PowerWitness Q (independentReadings a ∘ e) (fun _ => 2))
    (v : Fin 7 → ℂ) (zero : ∀ p ∈ Q, eval v p = 0) :
    v = collisionPlane a (v 0) (v 6) := by
  obtain ⟨e,h⟩ := powers
  have z (i) : eval v (independentReadings a i) = 0 := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
      readings_vanish h v zero (e.symm i)
  have h5 : v 5 = 0 := by simpa [independentReadings] using z 0
  have h3 : v 3 = 0 := by simpa [independentReadings] using z 1
  have h1 : v 1 = 0 := by simpa [independentReadings] using z 4
  have h4 : v 4 = -(1/(2*a)*v 6) := eq_neg_of_add_eq_zero_left
    (by simpa [independentReadings] using z 2)
  have h2 : v 2 = 1/(2*a)*v 6 := sub_eq_zero.mp
    (by simpa [independentReadings] using z 3)
  funext i
  fin_cases i <;> simp [collisionPlane,h1,h2,h3,h4,h5]

def TiltIdentities (U : FixedAngleInput) (a : ℂ) (Q : Set (MvPolynomial (Fin 7) ℂ))
    (f g : MvPolynomial (Fin 7) ℂ) : Prop :=
  (∃ e : Equiv.Perm (Fin 5), PowerWitness Q (independentReadings a ∘ e) (fun _ => 2)) ∧
  (∀ x t, eval (collisionPlane a x t) f = x^2 + U.B a*x*t + U.C a*t^2) ∧
  ∀ x t, eval (collisionPlane a x t) g = t^2*(x+U.k a*t)

def TiltIsolation (U : FixedAngleInput) (a : ℂ) : Prop :=
  ∀ x t : ℂ, x^2 + U.B a*x*t + U.C a*t^2 = 0 →
    t^2*(x+U.k a*t) = 0 → x = 0 ∧ t = 0

theorem independent_no_direction {U : FixedAngleInput} {a : ℂ} (isolated : TiltIsolation U a)
    {Q : Set (MvPolynomial (Fin 7) ℂ)} {f g : MvPolynomial (Fin 7) ℂ}
    (cert : TiltIdentities U a Q f g) (v : Fin 7 → ℂ)
    (zero : ∀ p ∈ Q ∪ {f,g}, eval v p = 0) : v = 0 := by
  obtain ⟨sq,hf,hg⟩ := cert
  have plane := independent_plane sq v (fun _ hp => zero _ (Or.inl hp))
  have q := zero f (by simp)
  have c := zero g (by simp)
  rw [plane,hf] at q
  rw [plane,hg] at c
  obtain ⟨x,t⟩ := isolated _ _ q c
  rw [plane,x,t]
  funext i
  fin_cases i <;> simp [collisionPlane]

end Ericksen.AppendixJ
