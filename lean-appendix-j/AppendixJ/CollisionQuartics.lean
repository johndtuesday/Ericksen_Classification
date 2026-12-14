import AppendixJ.SectionRows
import AppendixJ.ExceptionalCharts

namespace Ericksen.AppendixJ
open IsLocalRing MvPolynomial

/-- At the positive-sign collision the angle is fixed. With the pivot
normalized, only z₄ is cut in the remaining fifteen slots. The second
measurement records the already imposed equation z₀ = 0. -/
def collisionSlots : SlotPartition 7 7 :=
  ⟨![3,5,8,10,12,14,16], ![2,6,7,9,11,13,15],
    ⟨4,0,0⟩, ⟨0,0,0⟩, by decide, by decide, by decide⟩

/-- In the certificate's free order, the last two forms are z₇ + z₁₁
and z₁₁ + z₁₅/(2a). -/
noncomputable def collisionReadings (a : ℂ) : Fin 5 → MvPolynomial (Fin 7) ℂ :=
  ![X 1, X 3, X 5, X 2 + X 4, X 4 + C (1/(2*a)) * X 6]

noncomputable def collisionPlane (a x t : ℂ) : Fin 7 → ℂ :=
  ![x,0,1/(2*a)*t,0,-(1/(2*a)*t),0,t]

theorem collision_plane_of_squares (a : ℂ) (Q : Set (MvPolynomial (Fin 7) ℂ))
    (powers : PowerWitness Q (collisionReadings a) (fun _ => 2))
    (v : Fin 7 → ℂ) (zero : ∀ p ∈ Q, eval v p = 0) :
    v = collisionPlane a (v 0) (v 6) := by
  have h := readings_vanish powers v zero
  have v1 : v 1 = 0 := by simpa [collisionReadings] using h 0
  have v3 : v 3 = 0 := by simpa [collisionReadings] using h 1
  have v5 : v 5 = 0 := by simpa [collisionReadings] using h 2
  have v4 : v 4 = -(1/(2*a)*v 6) := eq_neg_of_add_eq_zero_left
    (by simpa [collisionReadings] using h 4)
  have v2 : v 2 = -v 4 := eq_neg_of_add_eq_zero_left
    (by simpa [collisionReadings] using h 3)
  funext i
  fin_cases i <;> simp [collisionPlane,v1,v3,v5,v2,v4]

/-- The factor of x⁴ cannot have a pole or a zero when u is positive
and u a² = -1. Other certificate denominators are separate obligations. -/
theorem collision_coefficient_ne_zero {u : ℝ} (hu : 0 < u) {a : ℂ}
    (ua : (u : ℂ)*a^2 = -1) : a^4 / (84*a^4 - 1325*a^2 + 84) ≠ 0 := by
  have ha : a ≠ 0 := by intro h; simp [h] at ua
  apply div_ne_zero (pow_ne_zero _ ha)
  intro bad
  have nonzero : (84 : ℂ) + 1325*(u : ℂ) + 84*(u : ℂ)^2 ≠ 0 := by
    exact_mod_cast (show 0 < 84 + 1325*u + 84*u^2 by positivity).ne'
  apply nonzero
  linear_combination (u : ℂ)^2 * bad - (84*((u : ℂ)*a^2-1)-1325*(u : ℂ)) * ua

/-- The mixed quartic selects an axis. Only the restriction of each
remaining quartic to its own axis is needed. -/
theorem collision_axes_zero {x t k : ℂ} (hk : k ≠ 0) (mixed : x^2*t^2 = 0)
    (first : t = 0 → k*x^4 = 0) (second : x = 0 → t^4 = 0) : x = 0 ∧ t = 0 := by
  by_cases hx : x = 0
  · exact ⟨hx, pow_eq_zero (second hx)⟩
  have ht := pow_eq_zero ((mul_eq_zero.mp mixed).resolve_left (pow_ne_zero _ hx))
  exact ⟨pow_eq_zero ((mul_eq_zero.mp (first ht)).resolve_left hk),ht⟩

/-- Coefficient identities supplied by the fixed-angle computation.
The degree-four equations live on the full seven-dimensional tangent
space. Their values are specified here only on the required subspaces. -/
def CollisionIdentities (a : ℂ) (Q : Set (MvPolynomial (Fin 7) ℂ))
    (f g k : MvPolynomial (Fin 7) ℂ) : Prop :=
  PowerWitness Q (collisionReadings a) (fun _ => 2) ∧
  (∀ x t, eval (collisionPlane a x t) f = x^2*t^2) ∧
  (∀ x, eval (collisionPlane a x 0) g = a^4 / (84*a^4-1325*a^2+84)*x^4) ∧
  (∀ t, eval (collisionPlane a 0 t) k = t^4)

theorem collision_no_direction {u : ℝ} (hu : 0 < u) {a : ℂ} (ua : (u : ℂ)*a^2 = -1)
    {Q : Set (MvPolynomial (Fin 7) ℂ)} {f g k : MvPolynomial (Fin 7) ℂ}
    (cert : CollisionIdentities a Q f g k) (v : Fin 7 → ℂ)
    (zero : ∀ p ∈ Q ∪ {f,g,k}, eval v p = 0) : v = 0 := by
  obtain ⟨powers, mixed, first, second⟩ := cert
  have plane := collision_plane_of_squares a Q powers v (fun p hp => zero p (Or.inl hp))
  have hf := zero f (by simp)
  have hg := zero g (by simp)
  have hk := zero k (by simp)
  rw [plane, mixed] at hf
  rw [plane] at hg hk
  obtain ⟨hx,ht⟩ := collision_axes_zero (collision_coefficient_ne_zero hu ua) hf
    (fun ht => by rw [ht, first] at hg; exact hg)
    (fun hx => by rw [hx, second] at hk; exact hk)
  rw [plane, hx, ht]
  funext i
  fin_cases i <;> simp [collisionPlane]

end Ericksen.AppendixJ
