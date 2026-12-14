import AppendixJ.PolarDirections
import AppendixJ.HomogeneousRows

namespace Ericksen.AppendixJ.Polar
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 1600000
variable {n m d : ℕ} {p : Poly n}
local notation "V" => Fin n → ℂ
local notation "U" => Polynomial ℂ
local notation "T" => (Polynomial.X : U)
local notation "atZero" => Ideal.span ({T} : Set U)

theorem ray_homogeneous (h : p.IsHomogeneous d) (y : V) :
    ray y p = Polynomial.C (eval y p) * T^d := by
  let v := Polynomial.C ∘ y
  have e : eval₂Hom Polynomial.C v = Polynomial.C.comp (eval y) := by ext <;> simp [v]
  have t : (fun i => Polynomial.C (y i) * T) = fun i => T*v i := by
    funext i; exact mul_comm _ _
  rw [ray,t]
  change eval₂Hom Polynomial.C (fun i => T*v i) p = _
  rw [homogeneous_row_scale _ h,e,RingHom.comp_apply,mul_comm]

theorem read_homogeneous (h : p.IsHomogeneous d) (y : V) :
    sample d y p = eval y p := by
  simp [sample,ray_homogeneous h,Polynomial.coeff_C_mul]

theorem read_congr {q : Poly n} (e : p-q ∈ vars n ^ (d+1)) (y : V) :
    sample d y p = sample d y q := by
  rw [← sub_eq_zero,← sample_sub]
  exact invisible e y

theorem ray_order (h : p ∈ vars n ^ d) (y : V) :
    ray y p ∈ atZero ^ d := by
  apply order_eval _ h
  intro i
  exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)

theorem ray_bind (Z : Fin n → Poly m) (y : Fin m → ℂ) (p : Poly n) :
    ray y (bind₁ Z p) = aeval (ray y ∘ Z) p := by
  simp only [ray,aeval_bind₁,Function.comp_def]

theorem low {p q : U} (h : p-q ∈ atZero ^ (d+1)) :
    p.coeff d = q.coeff d := by
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,Polynomial.X_pow_dvd_iff] at h
  simpa [sub_eq_zero] using h d (Nat.lt_succ_self _)

/-- The path with velocity v and quadratic coefficient w. -/
def arc (v w : V) (i : Fin n) : U :=
  Polynomial.C (v i)*T + Polynomial.C (w i)*T^2

theorem arc_center (v w : V) (i : Fin n) : arc v w i ∈ atZero := by
  apply Ideal.add_mem
  · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
  · rw [pow_two,← mul_assoc]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)

theorem arc_near (v w : V) (i : Fin n) :
    arc v w i - Polynomial.C (v i)*T ∈ atZero ^ 2 := by
  rw [arc,add_sub_cancel_left,Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)

theorem arc_linear (v w : V) (p : Poly n) :
    (aeval (arc v w) p).coeff 1 = sample 1 v p := by
  exact low (polynomial_readings_congr _ _ _ (arc_near v w) p)

theorem arc_constant (v w : V) (p : Poly n) :
    (aeval (arc v w) p).coeff 0 = eval 0 p := by
  rw [← degree_zero v p]
  exact low (polynomial_readings_congr _ _ _
    (fun i => Ideal.pow_le_pow_right (I := atZero) (show 0+1 ≤ 2 by decide) (arc_near v w i)) p)

theorem arc_product (v w : V) (p : Poly n) (i : Fin n) (d : ℕ) :
    (aeval (arc v w) (p * X i)).coeff (d+2) =
      v i * (aeval (arc v w) p).coeff (d+1) + w i * (aeval (arc v w) p).coeff d := by
  rw [map_mul,aeval_X,arc,mul_add,← mul_assoc,← mul_assoc,Polynomial.coeff_add,
    Polynomial.coeff_mul_X,Polynomial.coeff_mul_X_pow]
  simp only [mul_comm _ (Polynomial.C _),Polynomial.coeff_C_mul]

theorem arc_second (v w : V) (h : p ∈ vars n) :
    (aeval (arc v w) p).coeff 2 = sample 2 v p + sample 1 w p := by
  refine peel (d:=0) (fun q => (aeval (arc v w) q).coeff 2 = sample 2 v q + sample 1 w q)
    ?_ ?_ (by simp [sample]) (by simpa using h)
  · intro f g hf hg
    rw [map_add,Polynomial.coeff_add,sample_add,sample_add,hf,hg]; ring
  · intro f _ i
    rw [arc_product v w f i 0,arc_linear,arc_constant,sample_X 1,sample_X 0,degree_zero]

/-- The two contributions are the cubic on the tangent line and
the derivative of the quadratic in the direction of the graph correction. -/
theorem arc_third (v w : V) (h : p ∈ vars n ^ 2) :
    (aeval (arc v w) p).coeff 3 = sample 3 v p + cross p v w := by
  refine peel (d:=1) (fun q => (aeval (arc v w) q).coeff 3 = sample 3 v q + cross q v w)
    ?_ ?_ (by simp [sample,cross]) h
  · intro f g hf hg
    rw [map_add,Polynomial.coeff_add,sample_add,cross_add,hf,hg]; ring
  · intro f hf i
    rw [pow_one] at hf
    rw [arc_product v w f i 1,arc_second v w hf,arc_linear,sample_X 2,cross_product hf]
    ring

end
end Ericksen.AppendixJ.Polar
