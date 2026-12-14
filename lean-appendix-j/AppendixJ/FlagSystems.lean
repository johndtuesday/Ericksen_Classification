import AppendixJ.ThreeQuotients
import AppendixJ.TwistCutoff
import AppendixJ.TwistGrowth

namespace Ericksen.AppendixJ
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] [Algebra ℂ K]

def kernelTest (v : Fin 3 → K) (a : K) : TwistSystem K where
  holds t x := v ⬝ᵥ x = t*a
  zero := by simp
  add := by
    intro s t x y e f
    rw [dotProduct_add,e,f,add_mul]
  scale := by
    intro c t x e
    rw [dotProduct_smul,smul_eq_mul,e,mul_assoc]

def dilationTest (v p : Fin 3 → K) : TwistSystem K where
  holds t x := v ⬝ᵥ x = 0 ∧ p ⬝ᵥ x = t
  zero := by simp
  add := by
    rintro s t x y ⟨h,k⟩ ⟨e,f⟩
    simp only [dotProduct_add,h,k,e,f,add_zero,and_self]
  scale := by
    rintro c t x ⟨h,k⟩
    simp only [dotProduct_smul,h,k,smul_zero,smul_eq_mul,mul_zero,and_self]

noncomputable def motionSpace (a : Fin 3 → K) := Submodule.span ℂ (Set.range a)

theorem motionSpace_finite (a : Fin 3 → K) : (motionSpace a).FG :=
  Submodule.fg_span (Set.finite_range a)

theorem kernel_image (T : Submodule ℂ K) (v : Fin 3 → K) {t : K} :
    t ∈ (kernelTest v 1).lifts T ↔ ∃ x : Fin 3 → K, (∀ i, x i ∈ T) ∧ v ⬝ᵥ x = t := by
  change (∃ x, (∀ i, x i ∈ T) ∧ v ⬝ᵥ x = t*1) ↔ _
  rw [mul_one]

/-- Lifts for the three motion coordinates give lifts for their
entire span, including arbitrary linear combinations of products. -/
theorem kernel_span (T U : Submodule ℂ K) (v a : Fin 3 → K)
    (lift : ∀ i, U ≤ (kernelTest v (a i)).lifts T) :
    U * motionSpace a ≤ (kernelTest v 1).lifts T := by
  refine Submodule.mul_le.mpr ?_
  intro t ht x hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact (kernel_image T v).mpr (lift i ht)
  | zero => simp
  | add z w _ _ hz hw =>
    rw [mul_add]
    exact Submodule.add_mem _ hz hw
  | smul c z _ ih =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c ih

theorem motion_lift {a v p q : Fin 3 → K} (hv : v ⬝ᵥ a = 0) (hp : p ⬝ᵥ a = 0)
    (hq : q ⬝ᵥ a = 1) {W T : Submodule ℂ K} (mul : W * motionSpace a ≤ T) :
    ∀ t ∈ W, ∃ x : Fin 3 → K, (∀ i, x i ∈ T) ∧
      v ⬝ᵥ x = 0 ∧ p ⬝ᵥ x = 0 ∧ q ⬝ᵥ x = t := by
  intro t ht
  refine ⟨t • a,fun i => mul (Submodule.mul_mem_mul ht
    (Submodule.subset_span (Set.mem_range_self i))),?_⟩
  simp [dotProduct_smul,hv,hp,hq]

end Ericksen.AppendixJ
