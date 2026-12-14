import AppendixJ.BranchBound

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ

variable {B F : Type} [CommRing B] [Field F] [Algebra B F] (Q : Ideal B)

/-- A fraction with numerator in Q and denominator outside Q. -/
def VanishesAbove (x : F) : Prop :=
  ∃ a b : B, a ∉ Q ∧ b ∈ Q ∧ algebraMap B F a * x = algebraMap B F b

variable [hq : Q.IsPrime]

theorem vanishes_sum {ι : Type} (s : Finset ι) (x : ι → F)
    (h : ∀ i, VanishesAbove Q (x i)) : VanishesAbove Q (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,0,(Ideal.ne_top_iff_one Q).mp hq.ne_top,Q.zero_mem,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,b,ha,hb,e⟩ := h i
    obtain ⟨c,d,hc,hd,k⟩ := ih
    refine ⟨a*c,c*b+a*d,fun bad => (hq.mem_or_mem bad).elim ha hc,
      Q.add_mem (Q.mul_mem_left c hb) (Q.mul_mem_left a hd),?_⟩
    rw [Finset.sum_insert hi,map_mul,map_add,map_mul,map_mul]
    linear_combination (algebraMap B F c)*e + (algebraMap B F a)*k

theorem vanishes_contract (inj : Function.Injective (algebraMap B F))
    (x : F) (hx : VanishesAbove Q x) {a b : B}
    (h : algebraMap B F a * x = algebraMap B F b) : b ∈ Q := by
  obtain ⟨c,d,hc,hd,e⟩ := hx
  have eq : c*b = a*d := by
    apply inj
    rw [map_mul,map_mul,← h,← e,mul_left_comm]
  exact (hq.mem_or_mem (show c*b ∈ Q by rw [eq]; exact Q.mul_mem_left a hd)).resolve_left hc

section
variable {R E K : Type} [CommRing R] [Field E] [Field K]
  [Algebra R E] [Algebra E K] [Algebra R K] [IsScalarTower R E K]
  [Algebra E F] [Algebra R F] [IsScalarTower R E F]

/-- Restrict an embedding over E to the integral closures of R. -/
noncomputable def integralEmbedding (σ : K →ₐ[E] F) :
    integralClosure R K →+* integralClosure R F where
  toFun b := ⟨σ b,IsIntegral.map σ b.property⟩
  map_one' := Subtype.ext (map_one σ)
  map_zero' := Subtype.ext (map_zero σ)
  map_add' _ _ := Subtype.ext (map_add σ _ _)
  map_mul' _ _ := Subtype.ext (map_mul σ _ _)

theorem integralEmbedding_base (σ : K →ₐ[E] F) (x : R) :
    integralEmbedding (R := R) σ (algebraMap R (integralClosure R K) x) =
      algebraMap R (integralClosure R F) x := by
  apply Subtype.ext
  change σ (algebraMap R K x) = algebraMap R F x
  rw [IsScalarTower.algebraMap_apply R E K,σ.commutes,IsScalarTower.algebraMap_apply R E F]

theorem vanishes_embedding (σ : K →ₐ[E] F) (H : Ideal (integralClosure R F)) {x : K}
    (h : VanishesAbove (H.comap (integralEmbedding σ)) x) : VanishesAbove H (σ x) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  refine ⟨integralEmbedding σ a,integralEmbedding σ b,ha,hb,?_⟩
  change σ (a : K) * σ x = σ (b : K)
  rw [← map_mul]; exact congrArg σ e

end
end Ericksen.AppendixJ
