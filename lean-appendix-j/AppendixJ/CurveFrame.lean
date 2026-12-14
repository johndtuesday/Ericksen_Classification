import AppendixJ.CurveRegular
import Mathlib.RingTheory.Derivation.Lie

namespace Ericksen.AppendixJ
set_option maxHeartbeats 1400000
open Matrix

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- In a rational scale chart a field acts on a reading of weight n
by Dᵢf + n hᵢ f. D acts on the base field and h records the derivative
of the chosen scale. The two bracket rows are its actions on functions
of weight zero and on the chosen scale coordinate. -/
structure CurveFrame (K : Type*) [Field K] [Algebra ℂ K] where
  D : Fin 3 → Derivation ℂ K K
  h : Fin 3 → K
  b : Fin 3 → Fin 3 → Fin 3 → K
  skew : ∀ i j k, b i j k = -b j i k
  horizontal : ∀ i j (f : K), D i (D j f) - D j (D i f) +
    h i * D j f - h j * D i f = ∑ k, b i j k * D k f
  vertical : ∀ i j, D i (h j) - D j (h i) = ∑ k, b i j k * h k

variable (F : CurveFrame K)

/-- Coefficients killing all weight-zero functions and having prescribed
vertical component. Values zero and one give the two distinguished lifts. -/
structure VerticalTriple (z : Fin 3 → K) (a : K) : Prop where
  base : ∀ f, ∑ i, z i * F.D i f = 0
  scale : ∑ i, z i * F.h i = a

def KernelBasis (v : Fin 3 → K) : Prop :=
  v ≠ 0 ∧ VerticalTriple F v 0 ∧ ∀ z, VerticalTriple F z 0 → ∃ t : K, z = t • v

def frameDerivative (i : Fin 3) (z : Fin 3 → K) (k : Fin 3) : K :=
  F.D i (z k) + ∑ j, z j * F.b i j k

/-- Differentiate F_z = a E for a constant a, allowing z to vary.
The term a eᵢ compensates for [Fᵢ,E] = −Fᵢ. -/
def verticalCorrection (i : Fin 3) (z : Fin 3 → K) (a : K) : Fin 3 → K :=
  frameDerivative F i z - F.h i • z + a • (Pi.single i 1 : Fin 3 → K)

variable {F} {v p z : Fin 3 → K} {a : K}

theorem corrected_vertical (H : VerticalTriple F z a) (constant : ∀ i, F.D i a = 0)
    (i : Fin 3) : VerticalTriple F (verticalCorrection F i z a) 0 := by
  constructor
  · intro f
    have d := congrArg (F.D i) (H.base f)
    simp only [map_sum,Derivation.leibniz,smul_eq_mul,map_zero] at d
    have br (j) := F.horizontal i j f
    have sum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun j _ => congrArg (fun t => z j*t) (br j))
    simp only [verticalCorrection,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      frameDerivative,add_mul,sub_mul,Finset.sum_mul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Pi.single_apply,ite_mul,mul_ite,zero_mul,mul_zero,mul_one,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp only [Fin.sum_univ_three] at d sum ⊢
    have b := H.base (F.D i f)
    have e := H.scale
    simp only [Fin.sum_univ_three] at b e
    linear_combination d - sum - b - F.D i f * e
  · have d := congrArg (F.D i) H.scale
    simp only [map_sum,Derivation.leibniz,smul_eq_mul,constant] at d
    have sum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun j _ => congrArg (fun t => z j*t) (F.vertical i j))
    simp only [verticalCorrection,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      frameDerivative,add_mul,sub_mul,Finset.sum_mul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Pi.single_apply,ite_mul,mul_ite,zero_mul,mul_zero,mul_one,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have b := H.base (F.h i)
    have e := H.scale
    simp only [Fin.sum_univ_three] at b d sum e ⊢
    linear_combination d - sum - b - F.h i * e

theorem kernel_transport (H : KernelBasis F v) :
    ∃ μ : Fin 3 → K, ∀ i, frameDerivative F i v = μ i • v := by
  have one (i) : ∃ t : K, frameDerivative F i v = t • v := by
    obtain ⟨t,ht⟩ := H.2.2 _ (corrected_vertical H.2.1 (fun j => map_zero _) i)
    refine ⟨t+F.h i,?_⟩
    simp only [verticalCorrection,zero_smul,add_zero] at ht
    rw [add_smul,← ht,sub_add_cancel]
  exact Classical.skolem.mp one

end Ericksen.AppendixJ
