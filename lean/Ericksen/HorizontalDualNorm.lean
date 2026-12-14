import Ericksen.MarkedAmplitude

namespace Ericksen.Phase
noncomputable section
open Matrix Local Frame

/-- If an invertible Cartesian basis has the orbit Gram matrix and the three
readings of a covector are (b₀,b₁,0), its Euclidean squared norm is the
quadratic form of the inverse horizontal metric on the two section readings. -/
theorem horizontal_dual_square (A : Mat) (K : Sym) (U : ℝ) (α b : P) (l : V)
    (unit : IsUnit A) (gram : A.transpose*A=orbitGram K U α) (nd : discr K≠0)
    (readings : A.transpose.mulVec l=![b 0,b 1,0]) :
    dot l l=quad (inverseForm K) b := by
  obtain ⟨w,hw⟩:=Matrix.mulVec_surjective_iff_isUnit.mpr unit l
  have test:=readings
  rw [←hw,mulVec_mulVec,gram] at test
  have h₀:=congrFun test 0; have h₁:=congrFun test 1; have h₂:=congrFun test 2
  simp [orbitGram,mulVec,dotProduct,Fin.sum_univ_three] at h₀ h₁ h₂
  have f : K 0*w 0+K 1*w 1=b 0:=by linear_combination h₀-α 0*h₂
  have g : K 1*w 0+K 2*w 1=b 1:=by linear_combination h₁-α 1*h₂
  have v₀ : w 0*discr K=K 2*b 0-K 1*b 1:=by unfold discr; linear_combination K 2*f-K 1*g
  have v₁ : w 1*discr K=K 0*b 1-K 1*b 0:=by unfold discr; linear_combination K 0*g-K 1*f
  have coord : dot l l=b 0*w 0+b 1*w 1:=by
    change dotProduct l l=_
    conv_lhs => rhs; rw [←hw]
    rw [dotProduct_mulVec,←mulVec_transpose,readings]
    simp [dotProduct,Fin.sum_univ_three]
  rw [coord,(eq_div_iff nd).mpr v₀,(eq_div_iff nd).mpr v₁]
  simp [quad,inverseForm]; ring

/-- The Jacobian of the finite orbit chart has the same metric at every
orbital time above a given label. -/
theorem flow_chart_gram (s : OrbitSection) (z : V)
    (reg : DifferentiableAt ℝ s.position (orbitProjection z)) (speed : s.speed (orbitProjection z)≠0) :
    let J:=chartJac s.flowChart z
    J.transpose*J=orbitGram (s.metric (orbitProjection z)) (s.speed (orbitProjection z))
      (s.connection (orbitProjection z)) := by
  dsimp only
  rw [flow_chart_jac s z reg,transpose_mul,←Matrix.mul_assoc,Matrix.mul_assoc (s.axes _).transpose,
    KillingFlow.orthogonal,mul_one,axes_gram s _ speed]

end
end Ericksen.Phase
