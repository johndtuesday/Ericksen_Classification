import AppendixJ.CurvePivot
import AppendixJ.CurveObstruction

namespace Ericksen.AppendixJ

variable {K X : Type*} [Field K] [Algebra ℂ K]
variable (F : CurveFrame K)

/-- Local horizontal row on a base function and vertical row on a
regular scale coordinate. If the meromorphic scale is s times the
regular frame, these are s Dᵢ f and s hᵢ − Dᵢ s, respectively. -/
def baseRow (s f : K) (i : Fin 3) := s * F.D i f

def localScaleRow (s : K) (i : Fin 3) := s * F.h i - F.D i s

variable {F} {v p : Fin 3 → K} {a : K} {D : CurveOrders K X}

theorem chart_values (H : VerticalTriple F v a) (s f : K) :
    v ⬝ᵥ baseRow F s f = 0 ∧ v ⬝ᵥ localScaleRow F s = s*a := by
  simp only [baseRow,localScaleRow,dotProduct,mul_sub,Finset.sum_sub_distrib,
    mul_left_comm (v _) s,← Finset.mul_sum,H.base,H.scale,mul_zero,sub_zero,and_self]

/-- The geometric input at each place is a local rank-two minor.
Choose the local kernel frame by setting its omitted coordinate to
one. Then the meromorphic frame coefficient is precisely v k. -/
def MovingCharts (C : CurveLines D) (F : CurveFrame K) (v : Fin 3 → K) : Prop :=
  ∀ x, ∃ f i j k, CurvePivot (D.regular x) (baseRow F (C.scaleFrame x) f)
    (localScaleRow F (C.scaleFrame x)) i j k ∧ C.kernelFrame x = v k

variable {C : CurveLines D}

theorem chart_kernel_primitive (charts : MovingCharts C F v) :
    PrimitiveKernel D C.kernelFrame v := by
  intro x
  obtain ⟨f,i,j,k,_,e⟩ := charts x
  refine ⟨k,e ▸ C.killing.nz x,?_⟩
  rw [← e,div_self (C.killing.nz x),inv_one]
  exact ⟨(D.regular x).one_mem,(D.regular x).one_mem⟩

theorem chart_euler_lifts (charts : MovingCharts C F v) (kill : VerticalTriple F v 0)
    (nv : v ≠ 0) (lift : VerticalTriple F p 1) : LocalEulerLifts D C.scaleFrame p v := by
  intro x
  obtain ⟨f,i,j,k,P,_⟩ := charts x
  obtain ⟨h,g⟩ := chart_values kill (C.scaleFrame x) f
  obtain ⟨a,b⟩ := chart_values lift (C.scaleFrame x) f
  rw [mul_zero] at g
  rw [mul_one] at b
  exact pivot_regular_lift P h g nv a b (C.scale.nz x)

/-- One chart suffices over the field to identify the entire kernel.
Positive degree ensures there is a place at which to take a chart. -/
theorem chart_kernel_basis (charts : MovingCharts C F v) (kill : VerticalTriple F v 0) :
    KernelBasis F v := by
  have ne : C.places.Nonempty := by
    by_contra n
    have z := C.scale.degree
    rw [Finset.not_nonempty_iff_eq_empty.mp n,Finset.sum_empty] at z
    exact C.positive.ne z
  obtain ⟨x,_⟩ := ne
  obtain ⟨f,i,j,k,P,e⟩ := charts x
  have nk : v k ≠ 0 := e ▸ C.killing.nz x
  refine ⟨fun h => nk (congrFun h k),kill,?_⟩
  intro z hz
  let t := z k / v k
  obtain ⟨h,g⟩ := chart_values kill (C.scaleFrame x) f
  obtain ⟨l,m⟩ := chart_values hz (C.scaleFrame x) f
  rw [mul_zero] at g m
  refine ⟨t,sub_eq_zero.mp (pivot_kernel_coordinate P ?_ ?_ ?_)⟩
  · rw [sub_dotProduct,smul_dotProduct,l,h,smul_zero,sub_self]
  · rw [sub_dotProduct,smul_dotProduct,m,g,smul_zero,sub_self]
  · simp [t,nk]

end Ericksen.AppendixJ
