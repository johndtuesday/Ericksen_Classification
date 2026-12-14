import AppendixJ.PolarArc

namespace Ericksen.AppendixJ.Polar
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 1500000
variable {n m : ℕ} {p : Poly n} {Z L : Fin n → Poly m}
local notation "T" => (Polynomial.X : Polynomial ℂ)
local notation "atZero" => Ideal.span ({T} : Set (Polynomial ℂ))

theorem ray_linear {q : Poly m} (h : q.IsHomogeneous 1) (y : Fin m → ℂ) :
    ray y q = Polynomial.C (eval y q)*T := by rw [ray_homogeneous h,pow_one]

theorem tangent_sample (lin : ∀ i, (L i).IsHomogeneous 1) (y : Fin m → ℂ)
    (d : ℕ) (f : Poly n) :
    sample d y (bind₁ L f) = sample d (eval y ∘ L) f := by
  have e : ray y ∘ L = fun i => Polynomial.C ((eval y ∘ L) i)*T :=
    funext fun i => ray_linear (lin i) y
  rw [sample,ray_bind,e]; rfl

theorem first_only {q : Poly m} (h : q.IsHomogeneous 1) (y : Fin m → ℂ) :
    sample 2 y q = 0 := by
  simp [sample,ray_linear h,Polynomial.coeff_C_mul_X]

theorem tangent_agreement (lin : ∀ i, (L i).IsHomogeneous 1)
    (hz : ∀ i, Z i ∈ vars m) (hl : ∀ i, L i ∈ vars m)
    (near : ∀ i, Z i - L i ∈ vars m ^ 2)
    (hp : p ∈ vars n ^ 2) (y : Fin m → ℂ) :
    sample 2 y (bind₁ Z p) = sample 2 (eval y ∘ L) p := by
  rw [← tangent_sample lin]
  apply read_congr
  simpa only [aeval_eq_bind₁] using quadratic_gain hz hl near hp

/-- The quadratic coefficient of each graph coordinate in direction y. -/
def bend (Z : Fin n → Poly m) (y : Fin m → ℂ) := fun i => sample 2 y (Z i)

theorem second_agreement (lin : ∀ i, (L i).IsHomogeneous 1)
    (near : ∀ i, Z i - L i ∈ vars m ^ 2) (y : Fin m → ℂ) (i : Fin n) :
    (ray y ∘ Z) i - arc (eval y ∘ L) (bend Z y) i ∈ atZero ^ 3 := by
  obtain ⟨q,hq,h,e⟩ := leading (near i)
  have near' := ray_order h y
  rw [map_sub,map_sub,ray_linear (lin i),ray_homogeneous hq,e,sample_sub,
      first_only (lin i),sub_zero,sub_sub] at near'
  exact near'

/-- A graph known to order two suffices. The linear terms must
already have been removed on the ambient cut. -/
theorem graph_third (lin : ∀ i, (L i).IsHomogeneous 1)
    (hz : ∀ i, Z i ∈ vars m) (near : ∀ i, Z i - L i ∈ vars m ^ 2)
    (hp : p ∈ vars n ^ 2) (y : Fin m → ℂ) :
    sample 3 y (bind₁ Z p) =
      sample 3 (eval y ∘ L) p + cross p (eval y ∘ L) (bend Z y) := by
  have e (i) : (ray y ∘ Z) i ∈ atZero := by
    simpa only [Function.comp_apply,pow_one] using
      ray_order (d:=1) (show Z i ∈ vars m ^ 1 by simpa using hz i) y
  have h := quadratic_gain e (arc_center _ _) (second_agreement lin near y) hp
  rw [sample,ray_bind,← arc_third _ _ hp]
  exact low h

/-- Only the second coefficient of the conic row is needed to
compute the effect of a linear multiple of that row. -/
theorem remove_multiple {f g : Poly m} (y : Fin m → ℂ)
    (b l n : ℂ) (i j : Fin m) :
    sample 3 y (C b*f - (C l*X i+C n*X j)*g) =
    b*sample 3 y f - (l*y i+n*y j)*sample 2 y g := by
  rw [add_mul,mul_assoc,mul_assoc, mul_comm (X i) g,mul_comm (X j) g,
    sample_sub,sample_scale,sample_add,sample_scale,sample_scale,sample_X 2,sample_X 2]
  ring

end
end Ericksen.AppendixJ.Polar
