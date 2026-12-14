import AppendixJ.RayEquations

set_option maxHeartbeats 2400000
namespace Ericksen.AppendixJ

variable {s u A B C : ℂ} {x : Fin 17 → ℂ} {k : Fin 3 → ℂ}

/-- Put the mixed curvature entries into cyclic order. The correction
to the middle entry is the differential Jacobi identity, with its
scale term. The only denominators cleared are the three metric units. -/
theorem ray_curvature_rows (h : StationarySystem s u x k)
    (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (flat : StationaryFlat x k ![A,B,C]) :
    RayFlat (readConstant x) (k 0) (k 1) (k 2) A B C := by
  have jac : constantJacobi x 1 + k 0*x 7 - k 1*x 4 + k 2*x 1 = 0 := by
    have hj := h.jacobi 1
    have hr := h.rate 2 0
    simp [constantJacobi,stationaryCoeff,constantCoeff,Fin.sum_univ_three] at hj hr ⊢
    linear_combination hj - hr
  obtain ⟨a,b,c,d,e,f⟩ := flat
  obtain ⟨g,l,m,n,o,p⟩ := constant_curvature_numerators x ha hb hc
  simp only [stationaryCurvature] at a b c d e f
  have h0 : raySection (readConstant x) (k 0) (k 1) (k 2) A B C =
      4*A*B*stationaryCurvature x k ![A,B,C] 1 2 2 1 := by
    rw [raySection,← m]
    simp [stationaryCurvature,constantGamma,constantCoeff,readConstant]
    field_simp [ha,hb,hc]; ring
  have h1 : raySection (turnBracket (readConstant x)) (k 1) (k 2) (k 0) B C A =
      4*A*B*stationaryCurvature x k ![A,B,C] 0 2 2 0 := by
    rw [raySection,← l]
    simp [stationaryCurvature,constantGamma,constantCoeff,readConstant,turnBracket]
    field_simp [ha,hb,hc]; ring
  have h2 : raySection (turnBracket (turnBracket (readConstant x))) (k 2) (k 0) (k 1) C A B =
      4*A*C*stationaryCurvature x k ![A,B,C] 0 1 1 0 := by
    rw [raySection,← g]
    simp [stationaryCurvature,constantGamma,constantCoeff,readConstant,turnBracket]
    field_simp [ha,hb,hc]; ring
  have h3 : rayMixed (readConstant x) (k 0) (k 1) (k 2) A B C =
      2*A*stationaryCurvature x k ![A,B,C] 0 1 2 0 := by
    rw [rayMixed,← n]
    simp [stationaryCurvature,constantGamma,constantCoeff,readConstant]
    field_simp [ha,hb,hc]; ring
  have h4 : rayMixed (turnBracket (readConstant x)) (k 1) (k 2) (k 0) B C A =
      -2*B*stationaryCurvature x k ![A,B,C] 0 1 2 1 := by
    rw [rayMixed,sub_eq_iff_eq_add.mp o.symm]
    simp [stationaryCurvature,constantGamma,constantCoeff,readConstant,turnBracket]
    field_simp [ha,hb,hc]
    linear_combination 4*B^2*jac
  have h5 : rayMixed (turnBracket (turnBracket (readConstant x))) (k 2) (k 0) (k 1) C A B =
      -2*C*stationaryCurvature x k ![A,B,C] 0 2 1 2 := by
    rw [rayMixed,← p]
    simp [stationaryCurvature,constantGamma,constantCoeff,readConstant,turnBracket]
    field_simp [ha,hb,hc]; ring
  simp only [stationaryCurvature,a,b,c,d,e,f,mul_zero] at h0 h1 h2 h3 h4 h5
  exact ⟨h0,h1,h2,h3,h4,h5⟩

/-- The trace of the adjoint action is a third character by Jacobi.
The pressure of the last principal projector is minus the first two. -/
theorem stationary_to_ray (spec : SimpleRuler s 1 u) (h : StationarySystem s u x k) :
    RaySystem (readConstant x) (k 0) (k 1) (k 2) s 1 u := by
  have r0 := h.derived 1 2
  have r1 := h.derived 2 0
  have r2 := h.derived 0 1
  have j0 := h.jacobi 0
  have j1 := h.jacobi 1
  have j2 := h.jacobi 2
  have a0 := h.forces 0 1 2
  have a1 := h.forces 0 2 0
  have a2 := h.forces 0 0 1
  have b0 := h.forces 1 1 2
  have b1 := h.forces 1 2 0
  have b2 := h.forces 1 0 1
  simp [Fin.sum_univ_three,stationaryCoeff,constantCoeff,constantForce] at r0 r1 r2 j0 j1 j2 a0 a1 a2 b0 b1 b2
  refine ⟨?_,?_,?_,?_,?_,?_,ray_curvature_rows h one_ne_zero one_ne_zero one_ne_zero h.first,
    ray_curvature_rows h spec.a spec.b spec.c h.second⟩
  · by_contra! z
    apply h.nonzero
    funext n
    fin_cases n
    exact z.1
    exact z.2.1
    exact z.2.2
  · constructor <;> simp only [readConstant]
    · linear_combination r0
    · linear_combination r1
    · linear_combination r2
  · constructor <;> simp only [readConstant]
    · linear_combination -j0
    · linear_combination -j1
    · linear_combination -j2
  · constructor <;> simp only [readConstant]
    · linear_combination a0
    · linear_combination a1
    · linear_combination a2
  · constructor <;> simp only [readConstant]
    · linear_combination b0
    · linear_combination b1
    · linear_combination b2
  · constructor <;> simp only [readConstant]
    · linear_combination -a0-b0
    · linear_combination -a1-b1
    · linear_combination -a2-b2

end Ericksen.AppendixJ
