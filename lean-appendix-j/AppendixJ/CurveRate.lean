import AppendixJ.CurveResidues

namespace Ericksen.AppendixJ
variable {K X : Type*} [Field K] [Algebra ℂ K] {D : CurveOrders K X}
variable {L : CurveLines D} {F : CurveFrame K} {p v μ : Fin 3 → K}

/-- Assemble (C1)–(C4). No rate, prescribed sum for the transport
form, or choice of constant Killing coefficients is assumed. -/
theorem transport_degree_data (R : CurveResidues L F p v)
    (charts : MovingCharts L F v) (sp : RegularSpatial L F) (jac : FrameJacobi F)
    (lift : VerticalTriple F p 1) (kill : VerticalTriple F v 0)
    (trans : ∀ i, frameDerivative F i v = μ i • v) :
    ∃ C : CurveDegreeData D, C.toCurveLines = L ∧ p ⬝ᵥ μ = algebraMap ℂ K C.rate := by
  have ker := chart_kernel_basis charts kill
  obtain ⟨r,h⟩ := R.constants _ (transport_rate_constant jac ker lift trans)
  have s := basic_residue_sum R charts lift kill h (transport_horizontal ker trans) L.killing
    (local_transport_regular charts sp kill trans)
  exact ⟨⟨L,r,s⟩,rfl,h⟩

theorem transport_nonresonance (R : CurveResidues L F p v)
    (charts : MovingCharts L F v) (sp : RegularSpatial L F) (jac : FrameJacobi F)
    (lift : VerticalTriple F p 1) (kill : VerticalTriple F v 0)
    (trans : ∀ i, frameDerivative F i v = μ i • v) : CenterRate (p ⬝ᵥ μ) := by
  obtain ⟨C,_,eq⟩ := transport_degree_data R charts sp jac lift kill trans
  rw [eq]
  exact curve_center_rate C

theorem rate_lift_independent (ker : KernelBasis F v)
    (trans : ∀ i, frameDerivative F i v = μ i • v) (p : Fin 3 → K) (t : K) :
    (p+t • v) ⬝ᵥ μ = p ⬝ᵥ μ := by
  rw [add_dotProduct,smul_dotProduct,transport_horizontal ker trans,smul_zero,add_zero]

end Ericksen.AppendixJ
