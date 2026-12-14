import AppendixJ.SweepFiltration

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {B : Type} [CommRing B] [Algebra ℂ B]
  {M N K : Ideal B} {n : ℕ} {x y : Fin n → B}

omit [Algebra ℂ B] in
/-- Multiplication by one further normal factor turns the error in
the tangent graph into the error required by the relative test. -/
theorem product {r s : B} (hr : r ∈ K ⊔ M*N) (hs : s ∈ N) :
    r*s ∈ K ⊔ M*N^2 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hr
  rw [add_mul,pow_two,← mul_assoc]
  exact Submodule.mem_sup.mpr ⟨_,K.mul_mem_right s hu,_,Ideal.mul_mem_mul hv hs,rfl⟩

theorem gain (hx : ∀ i, x i ∈ N) (hy : ∀ i, y i ∈ N)
    (diff : ∀ i, x i - y i ∈ K ⊔ M*N) {p : Poly n} (hp : p ∈ vars n ^ 2) :
    aeval x p - aeval y p ∈ K ⊔ M*N^2 := by
  rw [pow_two] at hp
  refine Submodule.smul_induction_on (I := vars n) (N := vars n)
    (p := fun q => aeval x q - aeval y q ∈ K ⊔ M*N^2) hp ?_ ?_
  · intro f hf g hg
    change aeval x (f*g) - aeval y (f*g) ∈ _
    rw [map_mul,map_mul]
    have a := product (polynomial_readings_congr _ _ _ diff f) (centered_eval hx hg)
    have b := product (polynomial_readings_congr _ _ _ diff g) (centered_eval hy hf)
    convert (K ⊔ M*N^2).add_mem a b using 1
    ring
  · intro f g hf hg
    rw [map_add,map_add,add_sub_add_comm]
    exact Ideal.add_mem _ hf hg

/-- The cubic remainder in the free variables and the quadratic change
of graph are discarded for different reasons. -/
theorem on_graph {m : ℕ} (T : Fin n → Poly m)
    (center : ∀ i, T i ∈ vars m) {v : Fin m → B}
    (incl : N ≤ M) (hx : ∀ i, x i ∈ N) (hv : ∀ i, v i ∈ N)
    (diff : ∀ i, x i - aeval v (T i) ∈ K ⊔ M*N)
    {p : Poly n} {q : Poly m} (high : p ∈ vars n^2)
    (zero : aeval x p ∈ K ⊔ M*N^2)
    (value : bind₁ T p - q ∈ vars m^3) : aeval v q ∈ K ⊔ M*N^2 := by
  let I := K ⊔ M*N^2
  have h := gain hx (fun i => centered_eval hv (center i)) diff high
  have c := order_eval hv value
  have small : N^3 ≤ I := by
    rw [show (3:ℕ) = 2+1 from rfl,pow_succ']
    exact (mul_le_mul' incl le_rfl).trans le_sup_right
  rw [map_sub,aeval_bind₁] at c
  have r := I.sub_mem (I.sub_mem zero h) (small c)
  rwa [sub_sub_cancel,sub_sub_cancel] at r

end
end Ericksen.AppendixJ.Sweep
