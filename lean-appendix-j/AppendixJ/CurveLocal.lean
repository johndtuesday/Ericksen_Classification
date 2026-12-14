import AppendixJ.CurveCharts
import AppendixJ.CurveForms

namespace Ericksen.AppendixJ
variable {K X : Type*} [Field K] {a b v : Fin 3 → K} {O : Subring K} {i j k : Fin 3}

/-- With the omitted entry normalized to one, a unit minor makes
both remaining entries of the Killing generator regular. -/
theorem pivot_regular_kernel (P : CurvePivot O a b i j k)
    (ha : v ⬝ᵥ a = 0) (hb : v ⬝ᵥ b = 0) (nk : v k ≠ 0) (n : Fin 3) :
    v n / v k ∈ O := by
  rw [dotProduct,pivot_sum P] at ha hb
  let Δ := a i*b j-a j*b i
  have nz : Δ ≠ 0 := P.nz
  have x : v i / v k = Δ⁻¹ * (a j*b k-a k*b j) := by
    field_simp [nk,nz]
    dsimp [Δ]
    linear_combination b j*ha-a j*hb
  have y : v j / v k = Δ⁻¹ * (a k*b i-a i*b k) := by
    field_simp [nk,nz]
    dsimp [Δ]
    linear_combination a i*hb-b i*ha
  rcases P.cover n with rfl|rfl|rfl
  · rw [x]
    exact O.mul_mem P.unit (O.sub_mem (O.mul_mem (P.row₁ _) (P.row₂ _))
      (O.mul_mem (P.row₁ _) (P.row₂ _)))
  · rw [y]
    exact O.mul_mem P.unit (O.sub_mem (O.mul_mem (P.row₁ _) (P.row₂ _))
      (O.mul_mem (P.row₁ _) (P.row₂ _)))
  · rw [div_self nk]
    exact O.one_mem

variable [Algebra ℂ K] {D : CurveOrders K X} {L : CurveLines D}
variable {F : CurveFrame K} {μ : Fin 3 → K}

/-- Regularity of the weight-one bracket
entries, in the local scale frames on the curve. -/
structure RegularSpatial (L : CurveLines D) (F : CurveFrame K) : Prop where
  bracket : ∀ x i j k, L.scaleFrame x * F.b i j k ∈ D.regular x

def logRow (F : CurveFrame K) (u : K) (i : Fin 3) := F.D i u / u

theorem log_row_vertical {z : Fin 3 → K} {r : K} (lift : VerticalTriple F z r)
    (u : K) : z ⬝ᵥ logRow F u = 0 := by
  simp only [logRow,dotProduct,← mul_div_assoc,← Finset.sum_div,lift.base,zero_div]

/-- The transport form for the normalized kernel generator is regular.
This is the local step behind the residue of the meromorphic frame. -/
theorem local_transport_regular (charts : MovingCharts L F v) (sp : RegularSpatial L F)
    (kill : VerticalTriple F v 0) (trans : ∀ i, frameDerivative F i v = μ i • v)
    (x : X) (i : Fin 3) :
    L.scaleFrame x * (μ i - logRow F (L.kernelFrame x) i) ∈ D.regular x := by
  obtain ⟨f,l,m,k,P,e⟩ := charts x
  obtain ⟨a,b⟩ := chart_values kill (L.scaleFrame x) f
  rw [mul_zero] at b
  have nk : v k ≠ 0 := e ▸ L.killing.nz x
  have reg := pivot_regular_kernel P a b nk
  have h := congrFun (trans i) k
  simp only [frameDerivative,Pi.smul_apply,smul_eq_mul] at h
  rw [e,logRow,show μ i - F.D i (v k) / v k = (∑ j, v j * F.b i j k) / v k by
    field_simp [nk]; linear_combination -h,Finset.sum_div,Finset.mul_sum]
  apply (D.regular x).sum_mem
  intro j _
  rw [show L.scaleFrame x * (v j * F.b i j k / v k) =
    (v j / v k) * (L.scaleFrame x * F.b i j k) by ring]
  exact (D.regular x).mul_mem (reg j) (sp.bracket x i j k)

theorem local_scale_regular (charts : MovingCharts L F v) (x : X) (i : Fin 3) :
    L.scaleFrame x * (F.h i - logRow F (L.scaleFrame x) i) ∈ D.regular x := by
  obtain ⟨f,l,m,k,P,_⟩ := charts x
  rw [logRow,mul_sub,mul_div_cancel₀ _ (L.scale.nz x)]
  exact P.row₂ i

end Ericksen.AppendixJ
